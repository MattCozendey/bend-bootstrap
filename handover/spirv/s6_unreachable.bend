import Base
import ../../src/Compiler/Build/impl.bend as Bd
import ../../src/Compiler/Native/impl.bend as Nt
import ../../src/Targets/shared/backend.bend as Be
import ../../src/Targets/shared/build.bend as Tb
import ../../src/Targets/Spirv/Build/impl.bend as C
import ../../src/Targets/Spirv/Code/impl.bend as Cd
import ../../src/Targets/Spirv/Link/edit.bend as Ed
import ../../src/Targets/Spirv/Link/host.bend as J
import ../../src/Targets/Spirv/Link/impl.bend as Lk
import ../../src/Targets/Spirv/Link/relocate.bend as Rl
import ../../src/Shared/bittree.bend as Bt

def B() -> Data:
  List<&2, Cd.Body>

def H(+x: U32) -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, C.U32.bytes(x, Nil{})}

# n functions of the home h from the number u on, each of a few words
def Funs(n: Nat, +h: Nt.Home, +u: Nat) -> List<&2, Nt.Fun>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{Nt.Fun{Nt.Home.fn(h, u), 2n, Nt.Ins.ret{Nt.Exp.imm{Nt.Status.memory()}}}, Funs(m, h, 1n+u)}

def Rt() -> Ed.Runtime:
  Ed.Runtime.with(Ed.Runtime.own(Lk.Box{}, Bd.Own{}), Tb.Status.funs(Nt.Status.memory()))

def A() -> B():
  C.Obj.of(Funs(3n, H(1), 0n))

# one function that needs more locals than Locals.few
def Wide() -> B():
  C.Obj.of([Nt.Fun{Nt.Home.fn(H(3), 0n), 70000n, Nt.Ins.ret{Nt.Exp.imm{Nt.Status.memory()}}}])

def Big() -> B():
  C.Obj.of(Funs(20000n, H(2), 0n))

def Say(+o: Be.LinkOut<Ed.Linked, Ed.Patch>, h: J.Host, name: String) -> String:
  match o:
    case Be.LinkOut{ps, Ed.Linked{pl, _, _, _, _, _, _}, _, ok}:
      String.append(name, String.append(Bool.pick(String, ok, " fits, pieces ", " no fit, pieces "), String.append(Nat.show(Ed.Places.count(pl)),
        String.append(", host words ", String.append(Nat.show(List.length(&2, U32, J.Host.code(J.Host.applies(ps, h)))), "\n")))))

def Out.linked(o: Be.LinkOut<Ed.Linked, Ed.Patch>) -> Ed.Linked:
  match o:
    case Be.LinkOut{_, l, _, _}:
      l

def Out.patches(o: Be.LinkOut<Ed.Linked, Ed.Patch>) -> List<&2, Ed.Patch>:
  match o:
    case Be.LinkOut{ps, _, _, _}:
      ps

def None.host() -> J.Host:
  J.Host{Nil{}, Nil{}, Bt.BitTree.none{}, 0n}

def main() -> IO(Unit):
  +rt = Rt()
  +a = A()
  +b = Big()
  +w = Wide()
  +o1 = Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), rt, [Be.Edit{H(1), None{}, Some{a}}, Be.Edit{H(2), None{}, Some{b}}], C.Locals.few())
  +h1 = J.Host.applies(Out.patches(o1), None.host())
  +o2 = Ed.Linked.step(Out.linked(o1), rt, [Be.Edit{H(2), Some{b}, None{}}, Be.Edit{H(3), None{}, Some{w}}], C.Locals.few())
  # the same homes from nothing, and what S6 compares: the bytes of the fresh program
  +fe : List<&2, Be.Edit<B()>> = [Be.Edit{H(1), None{}, Some{a}}, Be.Edit{H(3), None{}, Some{w}}]
  +fresh = C.Bodies.bytes.of(Lk.Box{}, Rl.Objects.first(fe, List.append(&2, Cd.Body, Ed.Runtime.rt(rt), Ed.Runtime.start(rt))), C.Locals.few())
  IO.print(String.append(Say(o1, None.host(), "turn 1:"), String.append(Say(o2, h1, "turn 2:"), String.append("fresh bytes are some: ", String.append(Bool.show(Maybe.is_some(&2, List<&2, Word(8n)>, fresh)), "\n")))))
