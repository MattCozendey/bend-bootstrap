# A copy of the source below some files, without templates and open laws that nothing concrete uses. For a diagnosis only.
import bendlib as B,re,collections,sys,os,shutil
out=sys.argv[1]; rs=sys.argv[2:]
fs=B.load(); R=B.ROOT+'/'
def closure(rs):
    s=set(); t=list(rs)
    while t:
        p=t.pop()
        if p in s or p not in fs: continue
        s.add(p); t+=list(fs[p].imports.values())
    return s
tm=set(); laws=set(); use=collections.defaultdict(set); fills={}
for p in fs:
    for n,(k,a,b) in fs[p].defs.items():
        t=fs[p].text[a:b]
        if k=='law': laws.add((p,n))
        elif k=='def' and re.match(r'def [\w.]+\(\s*~',t): tm.add((p,n))
        for m in B.TOK.finditer(t):
            q,r,z=B.resolve(fs,fs[p],m.group())
            if q in fs and r in fs[q].defs and (q,r)!=(p,n): use[(q,r)].add((p,n))
        if k=='def' and '.' in n and n.split('.')[0] in fs[p].imports:
            q=fs[p].imports[n.split('.')[0]]; r=n.split('.',1)[1]
            if q in fs and r in fs[q].defs and fs[q].defs[r][0]=='law': fills[(q,r)]=(p,n)
roots=[R+r for r in rs]
while 1:
    s=closure(roots)
    conc=lambda u: u not in tm and u not in laws
    live={(p,n) for p in s for n in fs[p].defs if conc((p,n))}
    todo=True
    while todo:
        new={x for x in tm|laws if x[0] in s and x not in live and any(u in live for u in use[x])}
        todo=bool(new); live|=new
    need={fills[l][0] for l in live&laws if l in fills and fills[l][0] not in s}
    nofill=[l for l in live&laws if l not in fills]
    if not need: break
    roots+=sorted(need)
dead=[(p,n) for p in s for n in fs[p].defs if (p,n) not in live]
# a fill of a law that stays open below: keep the law when its fill is here
keep={l for l in laws if l[0] in s and l in fills and fills[l][0] in s}
while 1:
    new={x for x in tm|laws if x[0] in s and x not in live and x not in keep and any(u in keep for u in use[x])}
    if not new: break
    keep|=new
dead=[x for x in dead if x not in keep]
print(len(s),'files',sum(len(fs[p].text) for p in s)/2**20,'MB; roots',len(roots),'dead',len(dead),'laws dead',sum(x in laws for x in dead),'no fill',nofill[:5])
shutil.rmtree(out,ignore_errors=True)
by=collections.defaultdict(list)
for p,n in dead: by[p].append(fs[p].defs[n][1:])
for p in s:
    t=fs[p].text
    for a,b in sorted(by[p],reverse=True): t=t[:a]+t[b:]
    q=out+'/src/'+p[len(R):]; os.makedirs(os.path.dirname(q),exist_ok=True); open(q,'w',encoding='utf8',newline='').write(t)
open(out+'/src/zz_root.bend','w',encoding='utf8',newline='').write('# Root of one check.\n\nimport Base\n'+''.join(f'import ./{p[len(R):]} as R{i}\n' for i,p in enumerate(roots))+'\ndef main() -> Nat:\n  0n\n')
shutil.copytree(R+'solver_contract',out+'/src/solver_contract')
