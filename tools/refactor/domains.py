"""Inventory src/**/*.bend from the repository root, including tests and contracts.

A candidate spans four or more code lines and has no recognized reference to
other local declarations or imports outside the shared pools. A duplicate
matches tokens across files after stripping comments, replacing the declared
name and resolving imported aliases and local names. Keep binders, quantities,
literals, types and body tokens. These are lexical leads for review. They do
not model scope, semantic equivalence, law strength, or runtime costs.
"""

import argparse
import collections
import csv
import hashlib
import posixpath
import re
import sys
from pathlib import Path


DECL = re.compile(r"^(def|type|law) ([\w.]+)", re.M)
IMPORT = re.compile(r"^import (\S+) as (\w+)", re.M)
CTOR = re.compile(r"^  ([\w.]+)\{", re.M)
TOKEN = re.compile(r'''"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|\#[^\n]*|[\w.]+|\S''')
POOLS = ("src/Shared/", "src/Targets/shared/")
FIELDS = ("files", "lines", "non_ws_chars", "types", "laws", "proof_defs",
          "spec_defs", "other_defs", "candidates", "repeated")


def category(path, kind):
    if kind != "def":
        return kind + "s"
    if "proofs" in path.parts or path.stem in ("proof", "proofs"):
        return "proof_defs"
    if path.stem == "spec" or path.stem.endswith("_spec"):
        return "spec_defs"
    return "other_defs"


def declarations(path, text):
    imports = {alias: posixpath.normpath(path.parent / target)
               for target, alias in IMPORT.findall(text)}
    starts = list(DECL.finditer(text))
    local = {match[2] for match in starts}
    blocks = []
    for index, match in enumerate(starts):
        end = starts[index + 1].start() if index + 1 < len(starts) else len(text)
        block = text[match.start():end]
        if match[1] == "type":
            local.update(CTOR.findall(block))
        blocks.append(block)

    line = text[:starts[0].start()].count("\n") + 1 if starts else 1
    for match, block in zip(starts, blocks):
        kind, name = match.groups()
        independent = not str(path).startswith(POOLS)
        tokens = []
        references = set()
        for token in TOKEN.findall(block):
            if token.startswith("#"):
                continue
            alias, dot, field = token.partition(".")
            if token == name:
                token = "<self>"
            elif token in local:
                independent = False
                token = f"{path}:{token}"
                references.add(token)
            elif dot and alias in imports:
                target = imports[alias]
                independent &= target.startswith(POOLS)
                token = f"{target}:{field}"
                references.add(token)
            tokens.append(token)
        size = sum(bool(s.strip()) and not s.lstrip().startswith("#") for s in block.splitlines())
        signature = hashlib.sha256("\0".join(tokens).encode()).digest()
        yield category(path, kind), name, line, size, independent and size >= 4, signature, references
        line += block.count("\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("view", choices=["directories", "files", "candidates", "duplicates", "laws"],
                        default="directories", nargs="?")
    args = parser.parse_args()
    out = csv.writer(sys.stdout, lineterminator="\n")
    counts = collections.defaultdict(collections.Counter)
    groups = collections.defaultdict(list)
    labels = ("path", "line", "kind", "name", "code_lines")
    if args.view == "candidates":
        out.writerow(labels)
    if args.view == "laws":
        out.writerow((*labels, "direct_references"))
    for path in sorted(Path("src").rglob("*.bend")):
        text = path.read_text()
        row = counts[path if args.view == "files" else path.parent]
        row.update(files=1, lines=len(text.splitlines()), non_ws_chars=len("".join(text.split())))
        for kind, name, line, size, candidate, signature, references in declarations(path, text):
            row[kind] += 1
            item = (path, line, kind, name, size)
            if args.view == "laws":
                if kind == "laws":
                    out.writerow((*item, " ".join(sorted(references))))
                continue
            groups[signature].append(item)
            if candidate:
                row["candidates"] += 1
                if args.view == "candidates":
                    out.writerow(item)

    if args.view == "duplicates":
        out.writerow(("group", *labels))
    for signature, items in groups.items():
        if len({item[0] for item in items}) < 2:
            continue
        for item in items:
            path = item[0]
            counts[path if args.view == "files" else path.parent]["repeated"] += 1
            if args.view == "duplicates":
                out.writerow((signature.hex()[:16], *item))
    if args.view in ("directories", "files"):
        out.writerow(("path", *FIELDS))
        for path, row in counts.items():
            out.writerow((path, *(row[key] for key in FIELDS)))


if __name__ == "__main__":
    main()
