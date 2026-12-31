import Base
import ../../../src/Book/impl.bend as Bk
import ../../../src/Compiler/Names/impl.bend as Nm
import ../../../src/Compiler/Native/impl.bend as Nt
import ../../../src/Compiler/Runtime/impl.bend as Rt
import ../../../src/Compiler/Build/impl.bend as Bd
import ../../../src/Targets/Wasm/Object/impl.bend as Ob
import ../../../src/Targets/Wasm/Link/numbers.bend as Nu
import ../../../src/Targets/Wasm/Build/impl.bend as Bui
import ../../../src/Targets/Wasm/Build/spec.bend as Sp
import ../../../src/Targets/Wasm/Build/proofs/walk_orig.bend as _Filled
import ./old_origin.bend as L

# law 7 of main from law 7 of the branch, for every n and ds, and back. There is no bound on the number of a function

def def.obj(kn: Bd.Known, s: Nt.Side, d: Maybe<&2, Bk.Def>) -> {Sp.Def.obj(kn, s, d) == L.Def.obj(kn, s, d) : Maybe<&2, Ob.Obj>}:
  match d:
    case Some{_}: {==}
    case None{}: {==}

def made.obj(m: Sp.Made, h: Nt.Home, ds: Nm.Trie<Bk.Def>) -> {Sp.Made.obj(m, h, ds) == L.Made.obj(m, h, ds) : Maybe<&2, Ob.Obj>}:
  match m h:
    case Sp.Made.book{kn} Nt.Home.def{s, k}: def.obj(kn, s, Nm.Trie.get(Bk.Def, k, ds))
    case Sp.Made.book{_} Nt.Home.rt{}: {==}
    case Sp.Made.none{} Nt.Home.def{_, _}: {==}
    case Sp.Made.none{} Nt.Home.rt{}: {==}

def are_made(ps: List<&2, Nu.Part>, +m: Sp.Made, +ds: Nm.Trie<Bk.Def>, h: Sp.Parts.are_made(ps, m, ds)) -> L.Parts.are_made(ps, m, ds):
  match ps h:
    case Nil{} h: h
    case Con{Nu.Part{+x, +o}, rest} Tuple{e, r}:
      Tuple{(%made.obj(m, x, ds) : {_ == Some{o} : Maybe<&2, Ob.Obj>}; e), are_made(rest, m, ds, r)}

def back(ps: List<&2, Nu.Part>, +m: Sp.Made, +ds: Nm.Trie<Bk.Def>, h: L.Parts.are_made(ps, m, ds)) -> Sp.Parts.are_made(ps, m, ds):
  match ps h:
    case Nil{} h: h
    case Con{Nu.Part{+x, +o}, rest} Tuple{e, r}:
      Tuple{(%Equal.sym(Maybe<&2, Ob.Obj>, Sp.Made.obj(m, x, ds), L.Made.obj(m, x, ds), made.obj(m, x, ds)) : {_ == Some{o} : Maybe<&2, Ob.Obj>}; e), back(rest, m, ds, r)}

# each way for any runtime rs, in the words of the law
def to_old(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, h: & c: Sp.Tried -> & ps: List<&2, Nu.Part> ->
  Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}]) == True{} : Bool} &
    Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)), Con{Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}, ps}) &
    {Sp.Module.functions(Bui.Book.build(Ob.Obj.of(rs), n, ds)) ==
      Some{Sp.Linked.functions(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)} : Maybe<&2, List<&2, Sp.Function>>}) -> & c: Sp.Tried -> & ps: List<&2, Nu.Part> ->
  L.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}]) == True{} : Bool} &
    Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)), Con{Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}, ps}) &
    {Sp.Module.functions(Bui.Book.build(Ob.Obj.of(rs), n, ds)) ==
      Some{Sp.Linked.functions(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)} : Maybe<&2, List<&2, Sp.Function>>}:
  (+c, (+ps, (a, (b, (d, e))))) = h
  (c, (ps, (are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds), a), (b, (d, e)))))

def to_new(+rs: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, h: & c: Sp.Tried -> & ps: List<&2, Nu.Part> ->
  L.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}]) == True{} : Bool} &
    Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)), Con{Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}, ps}) &
    {Sp.Module.functions(Bui.Book.build(Ob.Obj.of(rs), n, ds)) ==
      Some{Sp.Linked.functions(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)} : Maybe<&2, List<&2, Sp.Function>>}) -> & c: Sp.Tried -> & ps: List<&2, Nu.Part> ->
  Sp.Parts.are_made(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds)) &
    {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}]) == True{} : Bool} &
    Sp.Slots.are_of(Nu.Linked.slots(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)), Con{Nu.Part{Nt.Home.rt{}, Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs))}, ps}) &
    {Sp.Module.functions(Bui.Book.build(Ob.Obj.of(rs), n, ds)) ==
      Some{Sp.Linked.functions(Nu.Parts.linked(Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps), Sp.Made.own(Sp.Tried.made(c, n, ds), Ob.Obj.of(rs)), ps)} : Maybe<&2, List<&2, Sp.Function>>}:
  (+c, (+ps, (a, (b, (d, e))))) = h
  (c, (ps, (back(ps, Sp.Tried.made(c, n, ds), Bd.Defs.of(ds), a), (b, (d, e)))))

# LAW: that of main, word for word, for every book
def L.every_function_has_the_right_origin(n, ds):
  to_old(Rt.Runtime.funs(), n, ds, Sp.every_function_has_the_right_origin(n, ds))
