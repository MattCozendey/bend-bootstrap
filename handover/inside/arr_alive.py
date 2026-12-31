# makes src/Compiler/Runtime/proofs/arr_alive.bend from arr_hold.bend: the lemmas that ask for Live, with Alive of gc_alive.bend. Run it from the root of the repo
import re
R='src/Compiler/Runtime/proofs/'
s=open(R+'arr_hold.bend').read()
heads=[(m[1],m.start()) for m in re.finditer(r'^def ([A-Za-z.0-9]+)\(',s,re.M)]
def get(name):
    k=[i for i,(n,_) in enumerate(heads) if n==name]; assert len(k)==1,(name,len(k))
    a=heads[k[0]][1]; b=heads[k[0]+1][1] if k[0]+1<len(heads) else len(s)
    t=s[a:b]; return re.sub(r'(\n#[^\n]*|\n)+$','\n',t)
own=['load.item','load.raw','load','Cell.made','low.hp','cell.back','dir.put','cell.raw','cell.each','cell','up.raw','up.listed','up.holds']
allnames={n for n,_ in heads}
out=[]
for n in own:
    t=get(n)
    t=t.replace('+fine: Sp.Layout.fine(y)','+fine: Al.Fine(y)').replace('Hp.Live(','Al.Alive(').replace('Hp.Cell.made(','Al.Cell.made(')
    t=re.sub(r'Hp\.(cell|load|up\.holds)\(',r'Al.\1(',t)
    t=t.replace('Gce.low.of(y, fine, r, new, old, Gwr.live.fit(y, q, max, r, g, new, old, live))','Al.low.of(y, Al.Top(g), fine, r, new, old, Al.fit(y, q, max, r, g, new, old, live))')
    f=lambda m: m[0] if m[1] in own or m[1] not in allnames else 'Ah.'+m[0]
    t='\n'.join(re.sub(r'(?<![A-Za-z0-9_.])([A-Za-z][A-Za-z.0-9_]*)(?=\()',f,l) for l in t.split('\n'))
    out.append(t.rstrip('\n'))
head='''# arrays: the heap of a block that runs, for a program and for a lane
# ==================================================================
#
# The lemmas of arr_hold.bend that ask for Live, with Alive of gc_alive.bend. handover/inside/arr_alive.py makes this file.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_mem.bend as Mm
import ./gc_alive.bend as Al
import ./arr_spec.bend as A
import ./arr_hold.bend as Ah

'''
open(R+'arr_alive.bend','w').write(head+'\n\n'.join(out)+'\n')
