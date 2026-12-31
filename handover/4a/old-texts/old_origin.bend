import Base
import ../../../src/Book/impl.bend as Bk
import ../../../src/Compiler/Names/impl.bend as Nm
import ../../../src/Compiler/Native/impl.bend as Nt
import ../../../src/Compiler/Runtime/impl.bend as Rt
import ../../../src/Targets/Wasm/Object/impl.bend as Ob
import ../../../src/Targets/Wasm/Link/impl.bend as Lk
import ../../../src/Targets/Wasm/Link/numbers.bend as Nu
import ../../../src/Compiler/Build/impl.bend as Bd
import ../../../src/Targets/Wasm/Build/impl.bend as Bui
import ../../../src/Targets/shared/walk.bend as Wk
import ../../../src/Targets/Wasm/Build/spec.bend as Sp

# the program Out.obj of main took no type; it is the one of the shared walk at the object of WASM
def Out.obj(o: Wk.Out<Ob.Obj>) -> Ob.Obj:
  Wk.Out.obj(Ob.Obj, o)

def Def.obj(kn: Bd.Known, s: Nt.Side, d: Maybe<&2, Bk.Def>) -> Maybe<&2, Ob.Obj>:
  match d:
    case Some{+d0}:
      Some{Out.obj(Bui.Known.out(kn, s, d0))}
    case None{}:
      None{}

def Made.obj(m: Sp.Made, h: Nt.Home, ds: Nm.Trie<Bk.Def>) -> Maybe<&2, Ob.Obj>:
  match m h:
    case Sp.Made.book{kn} Nt.Home.def{s, k}:
      Def.obj(kn, s, Nm.Trie.get(Bk.Def, k, ds))
    case _ _:
      None{}

def Parts.are_made(ps: List<&2, Nu.Part>, -m: Sp.Made, -ds: Nm.Trie<Bk.Def>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nu.Part{h, o}, rest}:
      Sigma<&2, &2, {Made.obj(m, h, ds) == Some{o} : Maybe<&2, Ob.Obj>}, _ => Parts.are_made(rest, m, ds)>

law every_function_has_the_right_origin:
  for +n: Nat
  for +ds: List<&2, Bk.Def>
  exs c: Sp.Tried
  exs ps: List<&2, Nu.Part>
  Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs()))}]) == True{} : Bool} &
    Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs())), ps)), Con{Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs()))}, ps}) &
    {Sp.Module.functions(Bui.Book.build(Ob.Obj.of(Rt.Runtime.funs()), n, ds)) ==
      Some{Sp.Linked.functions(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs())), ps), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(Rt.Runtime.funs())), ps)} : Maybe<&2, List<&2, Sp.Function>>}
