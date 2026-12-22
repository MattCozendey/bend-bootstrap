# Link: each function of a program is one of its homes
# ====================================================
#
# The linker keeps the functions in a tree of pages, some of them without a place, and those
# of the runtime apart. Each of them is the function of its number in the object of its home.
# So no old function stays at its number, and none has the wrong home.

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_sorted.bend as S
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_state.bend as St
import ./num_cells.bend as C
import ./num_made.bend as Mk
import ./num_new.bend as Nw

def Homes() -> Data:
  List<&2, Nb.Part>

def Fns() -> Data:
  List<&2, Lk.Func>

# Known functions
# ---------------

# each function of ss is one of the homes ps, or there is none
def Slots.known(ss: List<&2, Nb.Slot>, -ps: List<&2, Nb.Part>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Nb.Slot.empty{}, rest}:
      Slots.known(rest, ps)
    case Con{Nb.Slot.fn{h, u, b}, rest}:
      K.P2(Sigma<&2, &2, Ob.Obj, o => K.P2({Nb.Parts.find(ps, h) == Some{o} : Maybe<&2, Ob.Obj>}, {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>})>, Slots.known(rest, ps))

# f is the function of its number in the object that ps has for its home
def Known(-ps: Homes(), +f: Lk.Func) -> Data:
  Sigma<&2, &2, Ob.Obj, o => K.P2({Nb.Parts.find(ps, F.H(f)) == Some{o} : Maybe<&2, Ob.Obj>}, {List.get(&2, Ob.Body, Lk.Obj.bodies(o), F.U(f)) == Some{F.B(f)} : Maybe<&2, Ob.Body>})>

def slots.of(ss: List<&2, Lk.Slot>, +r: List<&2, Nb.Slot>, -ps: Homes(), h: C.Slots.All(ss, f => Known(ps, f)), g: Slots.known(r, ps)) -> Slots.known(Nb.Slots.of(ss, r), ps):
  match ss:
    case Nil{}:
      g
    case Con{Lk.Slot.free{}, +rest}:
      (_, b) = h
      slots.of(rest, r, ps, b, g)
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, _, _, _}}, +rest}:
      (a, b) = h
      (a, slots.of(rest, r, ps, b, g))

# p holds of each function in the parts ps
def Parts.All(ps: List<&2, Lk.Part>, -p: Lk.Func -> Data) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Lk.Part{_, _, ss}, rest}:
      K.P2(C.Slots.All(ss, p), Parts.All(rest, p))

def parts.of(ps: List<&2, Lk.Part>, -qs: Homes(), h: Parts.All(ps, f => Known(qs, f))) -> Slots.known(Nb.Parts.slots(ps), qs):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      (a, b) = h
      slots.of(ss, Nb.Parts.slots(rest), qs, a, parts.of(rest, qs, b))

def slots.all(fs: Fns(), +r: List<&2, Lk.Slot>, -p: Lk.Func -> Data, h: S.All(Lk.Func, fs, p), g: C.Slots.All(r, p)) -> C.Slots.All(Lk.Funcs.slots(fs, r), p):
  match fs:
    case Nil{}:
      g
    case Con{_, +rest}:
      (a, b) = h
      (a, slots.all(rest, r, p, b, g))

def free.all(n: Nat, +r: List<&2, Lk.Slot>, -p: Lk.Func -> Data, g: C.Slots.All(r, p)) -> C.Slots.All(Lk.Slots.free(n, r), p):
  match n:
    case 0n:
      g
    case 1n+m:
      (Unit{}, free.all(m, r, p, g))

# The runtime
# -----------

def Tail(bs: List<&2, Ob.Body>) -> List<&2, Ob.Body>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# bs without its first n
def Past(bs: List<&2, Ob.Body>, n: Nat) -> List<&2, Ob.Body>:
  match n:
    case 0n:
      bs
    case 1n+m:
      Tail(Past(bs, m))

def past.nil(n: Nat) -> {Past(Nil{}, n) == Nil{} : List<&2, Ob.Body>}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      %Equal.sym(List<&2, Ob.Body>, Past(Nil{}, m), Nil{}, past.nil(m)) : {Tail(_) == Nil{} : List<&2, Ob.Body>}
      {==}

def past.con(n: Nat, +b: Ob.Body, +r: List<&2, Ob.Body>) -> {Past(Con{b, r}, 1n+n) == Past(r, n) : List<&2, Ob.Body>}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      Equal.cong(List<&2, Ob.Body>, List<&2, Ob.Body>, l => Tail(l), Past(Con{b, r}, 1n+m), Past(r, m), past.con(m, b, r))

def First(bs: List<&2, Ob.Body>) -> Maybe<&2, Ob.Body>:
  match bs:
    case Nil{}:
      None{}
    case Con{b, _}:
      Some{b}

def past.get(bs: List<&2, Ob.Body>, n: Nat) -> {List.get(&2, Ob.Body, bs, n) == First(Past(bs, n)) : Maybe<&2, Ob.Body>}:
  match bs n:
    case Nil{} +m:
      %Equal.sym(List<&2, Ob.Body>, Past(Nil{}, m), Nil{}, past.nil(m)) : {None{} == First(_) : Maybe<&2, Ob.Body>}
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+b, +rest} 1n++m:
      %Equal.sym(List<&2, Ob.Body>, Past(Con{b, rest}, 1n+m), Past(rest, m), past.con(m, b, rest)) : {List.get(&2, Ob.Body, rest, m) == First(_) : Maybe<&2, Ob.Body>}
      past.get(rest, m)

# the functions of the runtime from the number n on
def own.all(bs: List<&2, Ob.Body>, +n: Nat, +rt: Ob.Obj, +ps: Homes(), +e: {Past(Lk.Obj.bodies(rt), n) == bs : List<&2, Ob.Body>}) -> S.All(Lk.Func, F.Fns.of(bs, Nt.Home.rt{}, n, Nil{}), f => Known(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, f)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      ((rt, ({==}, Equal.trans(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Lk.Obj.bodies(rt), n), First(Past(Lk.Obj.bodies(rt), n)), Some{b}, past.get(Lk.Obj.bodies(rt), n),
        Equal.cong(List<&2, Ob.Body>, Maybe<&2, Ob.Body>, l => First(l), Past(Lk.Obj.bodies(rt), n), Con{b, rest}, e)))),
        own.all(rest, 1n+n, rt, ps, Equal.cong(List<&2, Ob.Body>, List<&2, Ob.Body>, l => Tail(l), Past(Lk.Obj.bodies(rt), n), Con{b, rest}, e)))

def runtime.all(+rt: Ob.Obj, +ps: Homes()) -> C.Slots.All(Lk.Runtime.slots(rt), f => Known(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, f)):
  slots.all(Lk.Home.funcs(Nt.Home.rt{}, rt, Nil{}), Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{}), f => Known(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, f),
    (%Equal.sym(Fns(), Lk.Home.funcs(Nt.Home.rt{}, rt, Nil{}), F.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), F.home.funcs(Nt.Home.rt{}, rt, Nil{})) : S.All(Lk.Func, _, f => Known(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, f));
     own.all(Lk.Obj.bodies(rt), 0n, rt, ps, {==})),
    free.all(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{}, f => Known(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, f), Unit{}))
