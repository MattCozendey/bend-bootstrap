# writes Build/proofs/lanes_owner_real.bend; from the repo root
import re
P='src/Targets/Spirv/Build/proofs/lanes_owner_real.bend'
s=open('src/Targets/Spirv/Build/proofs/lanes_owner_done.bend').read()
ps=re.search(r"def Premises\((.*?)\) -> Data:",s).group(1)
names=[p.split(":")[0].strip().lstrip("+") for p in re.split(r", (?=\+)",ps)]
v={"vs":"Vs()","bs":"Re.Bs()","v":"Re.V(0n)","two":"8n","m":"4","cl":"3","t2":"12","u0":"3","fl":"12","fh":"0","w":"4","b":"False{}","f":"1n","k":"1n","rd":"0","lt":"0","r0":"S.Bytes(Re.Id())","p0":"1","fr":"0","fx":"0","rp":"1","sp":"0","ep":"1","xs":"Nil{}","wb":"65536","a":"64n","o0":"Re.Lo(Re.Count())","o1":"Re.Lo(Re.Kept())","wt":"Ar.Num{Re.Lo(Re.Frame())}","po":"Ar.Num{1}","sa":"1114112","x":"0"}
val=[v.get(n,"0") for n in names]
def tup(n,end="Unit{}"): return "({==}, "*n+end+")"*n
FINE="(({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{}))))))"
rd=lambda i,x: f"Re.reads({i}, {x}, {{==}})"
told="".join("(%s, "%t for t in ["Inr{{==}}"]+["Inl{{==}}"]*6)+"Inl{{==}}"+")"*7
words="Unit{}"
ws=[(448,"S.Bytes(Re.Id())"),(449,"1")]+[(450+i,"0") for i in range(14)]
for i,x in reversed(ws): words=f"(({rd(i,x)}, {{==}}), {words})"
lo=f"(({{==}}, {{==}}), ({{==}}, ({tup(10)}, (Re.view(0n, {{==}}), ({rd(433,4)}, ({rd(484,3)}, (Inl{{{{==}}}}, ((0, ({rd(507,0)}, {{==}})), Re.answered()))))))))"
po=f"(({{==}}, ({tup(9)}, ({rd(491,0)}, {words}))), ({told}, {lo}))"
prem=f"({po}, ({tup(6)}, (({rd(431,1)}, Inl{{({rd(493,65536)}, Inl{{{{==}}}})}}), (({{==}}, ({{==}}, {{==}})), (({FINE}, (({rd(54,8192)}, {{==}}), (({{==}}, {{==}}), (({{==}}, {{==}}), (({{==}}, {{==}}), (({rd(449,1)}, {{==}}), Unit{{}})))))), ({rd(40,1114112)}, ({{==}}, {{==}})))))))"
out='''import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_state.bend as S
import ./lanes_real_offer.bend as Re
import ./lanes_owner_done.bend as Do

# The first lane decides, on the real state with an offer
# =======================================================
#
# All premises of ./lanes_owner_done.bend hold together: the memory of ./lanes_real_offer.bend, with 4 lanes. The one entry of the first lane is an offer that the lane 1 works on. The board said 12 pages, 3 of full pieces, and that the lanes 2
# and 3 are free; the board of the first lane has no new offer.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Two(), 8}, L.Known{G.On(), 1}, L.Known{G.Stage(), 9}, L.Known{Ma.Run(), 1}, L.Known{G.Mode(), 4}, L.Known{G.Piece(), Pt.Piece.of(3)}, L.Known{G.Ent(), 1}, L.Known{G.Fc(), 1}, L.Known{G.Ripe(), 1}, L.Known{G.T2(), 12}, L.Known{G.U0(), 3}, L.Known{G.FL(), 12}, L.Known{G.Vars(), 4}], Sr.Zeros(90n))

'''
out+=f"def premises() -> Do.Premises({', '.join(val)}):\n  {prem}\n\ndef decides() -> Do.Goal({', '.join(val)}):\n  Do.done(){''.join('(%s)'%x for x in val)}(premises())\n"
open(P,'w').write(out)
