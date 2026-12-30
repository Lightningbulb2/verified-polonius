"""placeholders.py BUNDLE.vpb..: can Hybrid's gap show up on these facts?

It cannot if every universal region has a `placeholder` loan that belongs to no other origin."""
import collections, mmap, struct, sys

ARITY = [3, 1, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
total = with_universal = 0
suspicious = []
for path in sys.argv[1:]:
    with open(path, "rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as b:
        magic, n = struct.unpack_from("<2I", b, 0)
        # the compact form has one table of pairs more
        arities = {0x31425056: ARITY, 0x32425056: [*ARITY, 2]}[magic]
        at = 8
        for _ in range(n):
            length = struct.unpack_from("<I", b, at)[0]
            name = b[at + 4:at + 4 + length].decode()
            at += 4 + (length + 3) // 4 * 4 + 20
            for i, arity in enumerate(arities):
                rows = struct.unpack_from("<I", b, at)[0]
                if i == 1:
                    universal = set(struct.unpack_from(f"<{rows}I", b, at + 4))
                if i == 17:
                    words = struct.unpack_from(f"<{2 * rows}I", b, at + 4)
                    placeholder = set(zip(words[::2], words[1::2]))
                at += 4 + 4 * arity * rows
            owners = collections.Counter(loan for _, loan in placeholder)
            own = {origin for origin, loan in placeholder if owners[loan] == 1}
            total += 1
            with_universal += bool(universal)
            if not universal <= own:
                suspicious.append(name)
print(f"{total} functions, {with_universal} with universal regions; "
      f"{len(suspicious)} with a universal region that has no placeholder loan of its own")
for name in suspicious[:5]:
    print(" ", name)
