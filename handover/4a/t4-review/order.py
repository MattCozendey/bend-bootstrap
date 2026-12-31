import re,sys,io,contextlib
g={'__name__':'x'}; repo=sys.argv[1]; sys.argv=['x',repo,'HEAD']
with contextlib.redirect_stdout(io.StringIO()):
    try: exec(compile(open('model-compare.py',encoding='utf8').read(),'m','exec'),g)
    except SystemExit: pass
def affected(side,root,base):
    b=side.below(root); defs=[i for i in b if not side.raw(i).startswith('type')]
    calls={i:[j for j in dict.fromkeys(side.owner(x) for l in side.lines(i) for x in l if isinstance(x,tuple))] for i in b}
    up={p for p in base if p in b}
    while True:
        n={i for i in defs if i not in up and set(calls[i])&up}
        if not n: break
        up|=n
    out=[]; seen=set()
    def go(i):
        if i in seen: return
        seen.add(i)
        for j in calls[i]:
            if j in up: go(j)
        out.append(i)
    go(root); return out
if __name__=='__main__':
    B=g['B']; run=sys.argv[0]
    for i in affected(B,('src/Targets/Spirv/Model/impl.bend','Spirv.run'),g['PROVEN']):
        if i not in g['PROVEN']: print('##',i[0].split('/')[-1]); print(B.raw(i))
