"""Inspect the three exported types without importing the project or evaluating proofs."""
from array import array
import json
import mmap
from pathlib import Path
import re
import sys


TARGETS = {
    "TwoSieve.lower_sieve_4210",
    "TwoSieve.two_class_cover_4210",
    "TwoSieve.martin_4210",
}


def index(stream):
    names = [""]
    offsets = array("Q")
    targets = {}
    expr_id = re.compile(rb'[\{,]"ie":(\d+)[,}]')
    while True:
        start = stream.tell()
        line = stream.readline()
        if not line:
            break
        if line.startswith(b'{"in":'):
            record = json.loads(line)
            assert record["in"] == len(names)
            part = record.get("str", record.get("num"))
            prefix = names[part["pre"]]
            suffix = str(part.get("str", part.get("i")))
            names.append(f"{prefix}.{suffix}" if prefix else suffix)
        elif line.startswith(b'{"thm":'):
            entry = json.loads(line)["thm"]
            name = names[entry["name"]]
            if name in TARGETS:
                assert name not in targets
                targets[name] = entry
        elif b'"ie":' in line:
            match = expr_id.search(line)
            assert match and int(match[1]) == len(offsets)
            offsets.append(start)
    assert set(targets) == TARGETS
    return names, offsets, targets


def read_expression(stream, offsets, root):
    todo = [root]
    nodes = {}
    while todo:
        node = todo.pop()
        if node in nodes:
            continue
        stream.seek(offsets[node])
        record = json.loads(stream.readline())
        assert record.pop("ie") == node
        (kind, value), = record.items()
        nodes[node] = kind, value
        if kind == "app":
            todo.extend([value["fn"], value["arg"]])
        elif kind in {"lam", "forallE", "letE"}:
            todo.extend([value["body"], value["type"]])
            if kind == "letE":
                todo.append(value["value"])
        elif kind == "proj":
            todo.append(value["struct"])
        elif kind not in {"const", "natVal", "bvar", "sort", "strVal"}:
            raise ValueError(kind)
    return nodes


def references(names, nodes):
    constants = {names[value["name"]] for kind, value in nodes.values() if kind == "const"}
    return {name for name in constants if name.startswith("TwoSieve.")}


def check_fractions(names, nodes, main):
    def application(index):
        arguments = []
        kind, expr = nodes[index]
        while kind == "app":
            arguments.append(expr["arg"])
            kind, expr = nodes[expr["fn"]]
        head = names[expr["name"]] if kind == "const" else None
        return head, arguments[::-1]

    def numeral(index):
        head, args = application(index)
        assert head == "OfNat.ofNat" and application(args[0]) == ("Real", [])
        kind, digits = nodes[args[1]]
        assert kind == "natVal"
        return int(digits)

    fractions = {}
    exponents = []
    for index in nodes:
        head, args = application(index)
        if len(args) != 6:
            continue
        if head == "HDiv.hDiv":
            fractions[index] = numeral(args[4]), numeral(args[5])
        elif head == "HPow.hPow":
            exponents.append(args[5])
    assert [fractions[i] for i in exponents] == [(421, 100)]
    expected = {(421, 100), (1, 50000)} if main else {(421, 100)}
    assert set(fractions.values()) == expected
    return sorted(expected)


def main(path):
    with path.open("rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as stream:
        names, offsets, targets = index(stream)
        for name, entry in targets.items():
            statement = read_expression(stream, offsets, entry["type"])
            constants = references(names, statement)
            proof = references(names, read_expression(stream, offsets, entry["value"]))
            fractions = check_fractions(names, statement, name == "TwoSieve.lower_sieve_4210")
            print(name, "fractions", fractions, "type", sorted(constants), "proof", sorted(proof))
            if name == "TwoSieve.lower_sieve_4210":
                assert {"TwoSieve.Grid.table_bound", "TwoSieve.Grid.qTable_spec",
                        "TwoSieve.law_exists", "TwoSieve.lower_sieve_of_le"} <= proof
                assert "TwoSieve.Balanced" in constants and "TwoSieve.remainder" in constants
            else:
                assert "TwoSieve.lower_sieve_4210" in proof
                if name == "TwoSieve.two_class_cover_4210":
                    assert not constants
                else:
                    assert constants == {"TwoSieve.Martin.Admissible"}


if __name__ == "__main__":
    main(Path(sys.argv[1]))
