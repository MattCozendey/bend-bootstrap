import sys
exec(open('handover/inside/gen.py').read().split("warn=[]")[0])
f=SP+'sim_block.bend'; imp,d=defs[f]
pat=re.compile(r'(?<![\w.])([A-Za-z_]\w*(?:\.\w+)*)')
names=['block.got','block.named','block.goes','block.by','block.all']
used={}; body=[]
W='Fl.Way.frame{}'
for n in names:
    t=re.sub(r'(?m)[ \t]*#.*$','',d[n]).rstrip()+'\n'
    t=t.replace('+w: Fl.Way, ','')
    if n=='block.got':
        i=t.index('    case Tuple{+u, Tuple{+e, Inr'); 
        goal=re.search(r'-> (Ss\.Ends\(.*\)):\n',t)[1]
        t=t[:i]+'''    case Tuple{_, Tuple{_, Inr{Tuple{+t, Tuple{_, Tuple{eb, _}}}}}}:
      K.ff('''+goal+''', Equal.cong(Fl.Way, Bool, Way.is_run, w, Fl.Way.run{}, start.way(t, f, w, Fl.Val.length(vs), c, eb)))
'''
    if n=='block.by':
        i=t.index('      other.eq('); j=t.index('    case Inr{Inr{Tuple{+f0')
        goal=re.search(r'-> (Ss\.Ends\(.*\)):\n',t)[1]
        t=t[:i]+'      K.ff('+goal+', Equal.cong(Fl.Way, Bool, z => Is.frame(z), Fl.Way.fun{d}, w, Equal.sym(Fl.Way, w, Fl.Way.fun{d}, ew)))\n'+t[j:]
    out=[]; i=0
    loc=binders(t)-{'w'}
    for m in pat.finditer(t):
        w=m[1]; out.append(t[i:m.start()]); i=m.end(); h=w.split('.')[0]; r=w
        if m.start()==4: pass
        elif w=='w': r=W
        elif w in d and w not in loc:
            if w in names: pass
            elif w=='block.plain': r='B9.block.plain'; used['B9']=OUT+'sim_block.bend'
            else: 
                assert (f,w) not in bad,(n,w); r='Own9.'+w; used['Own9']=f
        elif h in imp and '.' in w:
            if w in('Ss.Ends',): r='Ss9.Ends'; used['Ss9']=OUT+'sim_spec.bend'
            else: used[h]=imp[h]
        out.append(r)
    out.append(t[i:]); s=''.join(out)
    s='\n'.join(l.replace('names, Fl.Way.frame{}, vs','names, vs',1) if re.match(r'\s+block\.(got|named|goes|by)\(',l) else l for l in s.split('\n'))
    body.append(s)
head='''# The proof of Frame.hop
# ======================
#
# As sim_block.bend of Select/proofs from block.got on, for a block of kind frame: its function is never the one of Array.new. The code of the block is
# the copy in inside/sim_block.bend, where Flow stays in the block.

import Base
'''
u=dict(used); u['H']='src/Targets/Spirv/Build/proofs/lanes_hop.bend'
u.setdefault('K',imp['K'])
O='src/Targets/Spirv/Build/proofs/'
for a,g in u.items():
    p=os.path.relpath(g,O); head+=f'import {p if p.startswith(".") else "./"+p} as {a}\n'
head+='''
def Is.frame(w: Fl.Way) -> Bool:
  match w:
    case Fl.Way.frame{}:
      True{}
    case _:
      False{}

'''
tail='''
def hop() -> H.Frame.hop():
  +x => +fine => +f => +v => +vs => +fs => +good => +h => +live => +ws => +holds => +asks => +o => +names => +suits => +n =>
    block.all(x, h, fine, f, Fl.Val.con{v, vs}, fs, good, live, ws, holds, asks, o, names, suits, n)
'''
open(O+'lanes_hop_proof.bend','w').write(head+'\n'.join(body)+tail)
