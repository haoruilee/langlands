import pathlib, re, sys
root=pathlib.Path('.')
roots=[root,root/'.lake/packages/TauCeti']
seen=set(); math=set()
def follow(mod):
    if mod in seen: return
    seen.add(mod)
    if mod.startswith('Mathlib.'):
        math.add(mod); return
    rel=pathlib.Path(mod.replace('.','/')+'.lean')
    for base in roots:
        p=base/rel
        if p.is_file():
            s=p.read_text()
            # Strip nested block comments sufficiently for import lines.
            s=re.sub(r'/\-.*?\-/', '', s, flags=re.S)
            for line in s.splitlines():
                m=re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)',line)
                if m: follow(m.group(1))
            return
for m in sys.argv[1:]: follow(m)
print('\n'.join(sorted(math)))
print(f'{len(seen)} project/TauCeti/mathlib imports; {len(math)} direct Mathlib modules',file=sys.stderr)
