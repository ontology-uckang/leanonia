import argparse
import json
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path

import rdflib
from rdflib import RDF, XSD, BNode, URIRef

rdflib.NORMALIZE_LITERALS = False

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = [ROOT / "examples/library/library.ttl", ROOT / "examples/caffeine/caffeine.ttl"]
GEN_DELIMS = tuple(":/?#[]@")
UNNUMBERED = {"@id": "_:"}


class Shared:
    def __init__(self, node):
        self.node = node


def single(values):
    return values[0] if len(values) == 1 else values


def ordered(values):
    keys = [json.dumps(value, ensure_ascii=False, default=lambda shared: UNNUMBERED)
            for value in values]
    order = sorted(range(len(values)), key=keys.__getitem__)
    for a, b in zip(order, order[1:]):
        if keys[a] == keys[b] and json.dumps(UNNUMBERED) in keys[a]:
            raise ValueError(f"two values {keys[a]} differ only in the shared blank nodes they "
                             "refer to, so neither their order nor their numbers are fixed")
    return [values[i] for i in order]


class Writer:
    def __init__(self, graph):
        self.graph = graph
        self.prefixes = {prefix: str(namespace) for prefix, namespace in sorted(graph.namespaces())}
        self.references = Counter(graph.objects())
        self.labels = {}
        self.pending = deque()
        self.written = set()

    def iri(self, iri):
        names = [f"{prefix}:{iri[len(namespace):]}" for prefix, namespace in self.prefixes.items()
                 if iri.startswith(namespace) and namespace.endswith(GEN_DELIMS)]
        return min(names, key=lambda name: (len(name), name), default=str(iri))

    def value(self, term):
        if isinstance(term, URIRef):
            return {"@id": self.iri(term)}
        if isinstance(term, BNode):
            return self.properties(term) if self.references[term] == 1 else Shared(term)
        if term.language:
            return {"@value": str(term), "@language": term.language}
        if term.datatype in (None, XSD.string):
            return str(term)
        return {"@value": str(term), "@type": self.iri(term.datatype)}

    def properties(self, subject):
        self.written.add(subject)
        types = sorted(self.iri(o) for o in self.graph.objects(subject, RDF.type)
                       if isinstance(o, URIRef))
        values = defaultdict(list)
        for predicate, o in self.graph.predicate_objects(subject):
            if predicate != RDF.type or not isinstance(o, URIRef):
                values[self.iri(predicate)].append(self.value(o))
        node = {"@type": single(types)} if types else {}
        for key in sorted(values):
            node[key] = single(ordered(values[key]))
        return node

    def numbered(self, shape):
        if isinstance(shape, Shared):
            if shape.node not in self.labels:
                self.labels[shape.node] = f"_:b{len(self.labels) + 1}"
                self.pending.append({"@id": self.labels[shape.node],
                                     **self.properties(shape.node)})
            return {"@id": self.labels[shape.node]}
        if isinstance(shape, dict):
            return {key: self.numbered(value) for key, value in shape.items()}
        if isinstance(shape, list):
            return [self.numbered(value) for value in shape]
        return shape

    def document(self):
        subjects = set(self.graph.subjects())
        named = sorted((s for s in subjects if isinstance(s, URIRef)),
                       key=lambda s: (self.references[s], self.iri(s)))
        self.pending.extend({"@id": self.iri(s), **self.properties(s)} for s in named)
        self.pending.extend(ordered([self.properties(s) for s in subjects
                                     if isinstance(s, BNode) and not self.references[s]]))
        nodes = []
        while self.pending:
            nodes.append(self.numbered(self.pending.popleft()))
        if subjects - self.written:
            raise ValueError(f"{len(subjects - self.written)} blank nodes refer to one another "
                             "in a cycle that no other node refers to")
        return {"@context": self.prefixes, "@graph": nodes}


def jsonld(graph):
    return json.dumps(Writer(graph).document(), ensure_ascii=False, indent=2) + "\n"


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Write each Turtle file as JSON-LD next to it (<name>.jsonld). The @context "
                    "holds the prefixes the Turtle file declares, and IRIs are written with them. "
                    "Typed literals keep their lexical form as a string @value. Node objects "
                    "follow rdflib's Turtle order (fewest references first, then @id), values "
                    "are sorted, a blank node referred to once is nested where it is referred "
                    "to, and other blank nodes are numbered _:b1, _:b2, ... in the order they "
                    "first appear.")
    parser.add_argument("turtle", nargs="*", type=Path, default=EXAMPLES,
                        help="Turtle files (default: the library and caffeine example data)")
    args = parser.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")
    for path in args.turtle:
        graph = rdflib.Graph(bind_namespaces="none").parse(path, format="turtle")
        out = path.with_suffix(".jsonld")
        out.write_bytes(jsonld(graph).encode("utf-8"))
        print(f"{out}: {len(graph)} triples")
    return 0


if __name__ == "__main__":
    sys.exit(main())
