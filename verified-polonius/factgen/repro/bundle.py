"""bundle.py OUT.vpb FACTS.txt..: turns the readable form of facts into a bundle (docs/FORMAT.md)."""
import re, struct, sys

RELATIONS = """loan_issued_at universal_region cfg_edge loan_killed_at subset_base loan_invalidated_at
var_used_at var_defined_at var_dropped_at use_of_var_derefs_origin drop_of_var_derefs_origin child_path
path_is_var path_assigned_at_base path_moved_at_base path_accessed_at_base known_placeholder_subset
placeholder subset_everywhere""".split()
COUNTS = "points origins loans vars paths".split()

functions, current = [], None
for path in sys.argv[2:]:
    for line in open(path):
        line = line.split("#")[0].strip()
        if line.startswith("function"):
            _, name, *counts = line.split()
            counts = dict(c.split("=") for c in counts)
            current = (name, [int(counts[c]) for c in COUNTS], {r: [] for r in RELATIONS})
        elif line == "end":
            functions.append(current)
        elif line:
            relation, row = re.fullmatch(r"(\w+)\((.*)\)", line).groups()
            current[2][relation].append([int(x) for x in row.split(",")])

compact = any(tables["subset_everywhere"] for _, _, tables in functions)
if not compact:
    RELATIONS.pop()
out = struct.pack("<2I", 0x32425056 if compact else 0x31425056, len(functions))
for name, counts, tables in functions:
    name = name.encode()
    out += struct.pack("<I", len(name)) + name + b"\0" * (-len(name) % 4) + struct.pack("<5I", *counts)
    for relation in RELATIONS:
        rows = tables[relation]
        out += struct.pack("<I", len(rows)) + b"".join(struct.pack(f"<{len(r)}I", *r) for r in rows)
open(sys.argv[1], "wb").write(out)
