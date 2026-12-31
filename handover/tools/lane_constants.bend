import Base
import ../../src/Targets/Spirv/Machine/group.bend as G
import ../../src/Targets/Spirv/Machine/impl.bend as Ma
import ../../src/Targets/Spirv/Shader/impl.bend as Sh
import ../../src/Targets/Spirv/Shader/proofs/tree.bend as Tt
import ../../src/Targets/Spirv/Shader/proofs/facts.bend as F
import ../../src/Targets/Spirv/Shader/proofs/shader.bend as S
import ../../src/Targets/Spirv/Machine/proofs/checks.bend as Ck
import ../../src/Targets/Spirv/Build/impl.bend as Bu
import ../../src/Targets/Spirv/Model/shared/shared/tree.bend as Tr

def Ks.of(i: Sh.Ids) -> List<&2, U32>:
  match i:
    case Sh.Ids{ks, _}:
      ks

def vars.of(s: Sh.Shader) -> U32:
  match s:
    case Sh.Shader{n, _, _, _, _}:
      n

def Ok(s: Sh.Shader, +f: F.Fix, +l: U32) -> Bool:
  match s:
    case Sh.Shader{_, +a, +t, +b, +c}:
      S.Shader.ok(a, t, b, c, f, l)

def Bit(b: Bool) -> U32:
  Bool.pick(U32, b, 1, 0)

def Out(+s: Sh.Shader) -> List<&2, U32>:
  +ids = Tt.Shader.ids(s)
  +n = U32.add(vars.of(s), 2)
  +id = Sh.Ids.var(ids, n)
  +f = Ck.Fix0(ids, U32.add(id, 1), S.Made.ss(U32.to_nat(n), Ck.First()))
  Con{vars.of(s), Con{id, Con{Bit(Ok(s, f, U32.add(id, 5))), Con{Bit(Ck.Fresh.u(Ck.Shader.labels(s, U32.add(id, 5)), Tr.Tree.none{})), Con{U32.from_nat(List.length(&2, U32, Sh.Dispatch.words(s))), Con{U32.from_nat(List.length(&2, U32, Ks.of(ids))), Ks.of(ids)}}}}}}

def main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Nil{}:
      Bu.Words.bytes(Out(G.Wait.shader()), Nil{})
    case _:
      Bu.Words.bytes(Out(G.Group.shader()), Nil{})
