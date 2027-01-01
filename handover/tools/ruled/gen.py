# Writes src/Targets/Spirv/Link/proofs/ruled_*.bend from the files beside them: python3 handover/tools/ruled/gen.py, from the root. Run it again when one of MODS changes.
# They are the lemmas on the steps of an instruction once more, for the steps of Machine/proofs/host/rule.bend: steps that keep a rule. fix.py says what is not the same.
import re,os,sys
D='src/Targets/Spirv/Link/proofs/'
MODS=['decode','decode_answers','decode_pages','decode_arrays','ops_base','host_step','step','exp','exp_wits','control','grow','cells','ins_step','lead','ins','ins_hop','ins_walk','ins_turns']
INS=('ins','ins_hop','ins_walk','ins_turns') # these take the rule of the run of Native, nr
exec(open('handover/tools/ruled/native.py').read())
SURE='src/Targets/Spirv/Machine/proofs/host/sure.bend'
def read(n):
    s=open(D+n+'.bend').read(); imps=[]; defs={}; order=[]
    for m in re.finditer(r'(?m)^import (\S+) as (\S+)$',s): imps.append((m[1],m[2]))
    for p in re.split(r'(?m)^(?=def |type )',s)[1:]:
        p=re.split(r'(?m)^#',p)[0].rstrip()+'\n'
        k=re.match(r'(?:def|type) ([\w.]+)',p)[1]; defs[k]=p; order.append(k)
    return imps,defs,order
def path(p): return os.path.normpath(D+p) if p.startswith('.') else p
R={m:read(m) for m in MODS}
CON={m:{c for k in R[m][2] if R[m][1][k].startswith('type ') for c in re.findall(r'(?m)^  ([A-Z][\w.]*)\{',R[m][1][k])} for m in MODS}
exec(open('handover/tools/ruled/fix.py').read())
ORIG={(m,k) for m in MODS for k in R[m][2]}
exec(open('handover/tools/ruled/cell.py').read())
AL={m:{a:path(p) for p,a in R[m][0]} for m in MODS}
TOK=re.compile(r'(?<![\w.])[A-Za-z_][\w]*(?:\.\w+)*')
exec(open('handover/tools/ruled/touch.py').read())
MOF={os.path.normpath(D+m+'.bend'):m for m in MODS}
AW='src/Targets/Spirv/Machine/proofs/host/awake.bend'; AC='src/Targets/Spirv/Machine/proofs/host/act.bend'
AWS=('going','going.first','going.read','going.counts','ending','looks','Looked','Takes') # what host/rule.bend has of host/awake.bend, for steps that keep the rule
def deps(m,k):
    out={('!','touch')} if touches(m,k) else set(); code=R[m][1][k]
    if (m,k) in KEEP: return out
    for w in set(TOK.findall(code)):
        a,_,r=w.partition('.')
        if a in AL[m] and r:
            q=AL[m][a]
            if q==SURE: out.add(('!',r))
            elif q in MOF: out.add((MOF[q],r))
            elif q in NAT and r in NAT[q]: out.add(('!','Steps'))
            elif q==AW and r in AWS: out.add(('!',r))
            elif q==AC and r in('over','Served'): out.add(('!',r))
        elif w in R[m][1] and w!=k: out.add((m,w))
    return out
G={(m,k):deps(m,k) for m in MODS for k in R[m][2]}
T={('!',x) for x in('touch','Steps','Step','over','Served')+AWS}
T|={('ins_walk','Code'),('step','Advance'),('ins_turns','Way'),('ins_turns','Fails'),('ins_turns','Lost'),('grow','TurnQ'),('grow','ask.turn')}|{(m,k) for m in INS if m in R for k in R[m][2] if re.search(NT,R[m][1][k])}|{(m,k) for m in MODS for k in R[m][2] if (m,k) not in ORIG}
go=True
while go:
    go=False
    for x,d in G.items():
        if x not in T and d&T: T.add(x); go=True
S=set(); st=list(ROOTS)
while st:
    x=st.pop()
    if x in S or x not in T or x[0]=='!': continue
    if x not in G: sys.exit('no such def: '+str(x))
    S.add(x); st+=list(deps_of(x) if x in HAND else G[x])
def copy(m,k):
    if (m,k) in HAND: p=HAND[(m,k)]
    else: p=R[m][1][k]
    p=touch_text(m,k,change(m,k,p))
    if m in INS: p=ins_text(m,k,p)
    p=PRE.get((m,k),lambda x:x)(p)
    PAR='nr' if m in INS else 'ru'; TY='Ck.Rule' if m in INS else 'Qr.Rule'; HOST={'ins':'Host(nr)'}.get(m,'Iq.Host(nr)') if m in INS else 'ru'
    def f(w):
        t=w[1]; a,_,r=t.partition('.'); o=w[2]
        if a in AL[m] and r:
            q=AL[m][a]
            if q in MOF and (MOF[q],r) in S: return a+'q.'+r+(o+('nr' if MOF[q] in INS else HOST)+', ' if o else '')
            if q in NAT and r in NAT[q] and o: return a+'c.'+r+'(nr, '
            if q==SURE and r not in('Steps','Step'): return 'Sl0.'+r+o
            if q==SURE and o: return t+o+HOST+', '
            return t+o
        if t in CON[m] and p[w.end():w.end()+1]=='{': return 'Own.'+t+o
        if t in R[m][1] and (m,t) in S and o: return t+o+(f'+{PAR}: {TY}, ' if p[:w.start()].endswith('def ') else PAR+', ')
        if t in R[m][1] and (m,t) not in S and not re.search(r'(?<![\w])[+-]$',p[:w.start()]) : return 'Own.'+t+o
        return t+o
    p=re.sub(r'(?<![\w.])([A-Za-z_]\w*(?:\.\w+)*)(\(?)',f,p)
    for a,q in AL[m].items():
        if q==AW: p=re.sub(r'\b'+a+r'\.(going\.first|going\.read|going\.counts|going|ending|looks|Looked|Takes)\(',lambda w:'Qr.'+w[1].replace('going.read','going.pages').replace('going.counts','going.arrays')+'(ru, ',p)
        if q==AC: p=re.sub(r'\b'+a+r'\.(over|Served)\(',r'Qr.\1(ru, ',p)
    if re.search({'ins':r'fix|jump|goto','ins_hop':r'fix|goto','ins_walk':''}.get(m,'^$'),k): # the hop of a jump asks nothing
        # these three come only to a function without a mark
        p=p.replace('Nt.Fun.find(','Ck.Plain.find(nr, ').replace('Nt.Fun.named(','Ck.Plain.named(nr, ')
        def whole(t):
            a=args(t,t.index('('))[0]; n=len(a)-1; e='prog_env(' in t # one argument more before the last
            if a[n]!='hfind': return t
            return t[:t.rindex('hfind')]+'Cat.found(nr, Own.Env.fs(ev), '+a[n-4-e]+', Nt.Fun{'+', '.join(a[n-3-e:n-e])+'}, hfind))'
        p=calls(p,r'(?<![\w.])(?:Own|I)\.(?:lookup\.prog_env|fn\.bound\.find)\(',whole)
        if m!='ins': p=p.replace('Cat.found(nr, Own.','Cat.found(nr, I.')
    return POST.get((m,k),lambda x:x)(overs(p))
n=0
for m in MODS:
    ks=[k for k in R[m][2] if (m,k) in S]
    if not ks: continue
    body='\n'.join(copy(m,k) for k in ks)
    if m=='ins': body=INS_HEAD+body
    imps=[]
    for p,a in R[m][0]:
        q=path(p)
        if q==SURE: imps.append('import '+p.replace('sure.bend','rule.bend')+' as '+a)
        else: imps.append(f'import {p} as {a}')
        if q in NAT: imps.append(f"import {p.replace('/proofs/','/proofs/checked_')} as {a}c")
        if q in MOF and re.search(r'(?<![\w.])'+a+r'q\.',body): imps.append(f'import ./ruled_{MOF[q]}.bend as {a}q')
    imps+=['import ../../../../Compiler/Native/proofs/checked_at.bend as Cat','import ../../Machine/proofs/host/rule.bend as Qr','import ../../Machine/proofs/host/quiet.bend as Qu','import ../../Machine/proofs/host/cell.bend as Qc','import ../../Machine/proofs/host/sure.bend as Sl0','import ../../Machine/proofs/host/awake.bend as Aw0','import ./ruled_ops.bend as Qo','import ../../../../Compiler/Native/proofs/checked.bend as Ck','import ../../../../Compiler/Native/proofs/checked_plain.bend as Cp','import ../../Machine/proofs/may.bend as My','import ../../Machine/proofs/turn_memory.bend as Mt','import ../../Machine/proofs/may_memory.bend as Mz','import ../../Machine/proofs/op_memory.bend as Mo','import ./touch.bend as Tz','import ../../Machine/proofs/host/kept.bend as Kt','import ./ruled_host_step.bend as Hsq']
    if re.search(r'(?<![\w.])Own\.',body): imps.append(f'import ./{m}.bend as Own')
    imps=[l for i,l in enumerate(imps) if l not in imps[:i]]
    imps=[l for l in imps if l=='import Base' or re.search(r'(?<![\w.])'+re.escape(l.split(' as ')[-1])+r'\.',body)]
    t=f'import Base\n'+'\n'.join(imps)+f'\n\n# Generated from {m}.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)\n\n'+body
    open(D+f'ruled_{m}.bend','w').write(t); n+=t.count('\n')
    print(m,len(ks),'defs',t.count('\n'),'lines')
print(n,'lines')
