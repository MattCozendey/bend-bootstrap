# The compile server: the patches of a step
# =========================================
#
# Each function that a step sends is one of an object of the program, or the function for a
# free number. So it says how many bytes it has, when those of the objects do (turn.sized).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/object.bend as Oj
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Build/proofs/walk_codes.bend as Cd
import ../../../Targets/Wasm/Build/proofs/walk_sound.bend as Wl
import ../../../Shared/proofs/kit.bend as K
import ../../../Incremental/Engine/impl.bend as En
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/host_step.bend as Hs
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/link_laws.bend as Li
import ./parts.bend as P
# the proofs of the laws that are used here
import ../../../Incremental/Engine/proofs/turn_homes.bend as Th
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

# Lists of patches
# ----------------

def free.if(same: Bool, t: Lk.Slot, +i: U32, +r: P.Patches(), h: P.All.sized(r)) -> P.All.sized(Lk.Slot.free.if(same, t, i, r)):
  match same t:
    case False{} Lk.Slot.free{}:
      ({==}, h)
    case False{} Lk.Slot.fn{_}:
      h
    case True{} Lk.Slot.free{}:
      h
    case True{} Lk.Slot.fn{_}:
      h

def frees(ss: List<&2, Lk.Slot>, ts: List<&2, Lk.Slot>, +i: U32, +r: P.Patches(), h: P.All.sized(r)) -> P.All.sized(Lk.Slots.frees(ss, ts, i, r)):
  match ss ts:
    case Nil{} Nil{}:
      h
    case Con{_, _} Nil{}:
      h
    case Nil{} Con{+t, +more}:
      free.if(False{}, t, i, Lk.Slots.frees(Nil{}, more, U32.inc(i), r), frees(Nil{}, more, U32.inc(i), r, h))
    case Con{+s, +rest} Con{+t, +more}:
      free.if(Lk.Slot.was_free(s), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), frees(rest, more, U32.inc(i), r, h))

def part.if(same: Bool, +ss: List<&2, Lk.Slot>, q: Lk.Part, +n: Lk.Naming, +r: P.Patches(), h: P.All.sized(r)) -> P.All.sized(Lk.Part.patch.if(same, ss, q, n, r)):
  match same q:
    case True{} Lk.Part{_, _, _}:
      h
    case False{} Lk.Part{+j, +i, +ts}:
      (Unit{}, frees(ss, ts, i, r, h))

def part(ss: Maybe<&2, List<&2, Lk.Slot>>, +q: Lk.Part, +n: Lk.Naming, +r: P.Patches(), h: P.All.sized(r)) -> P.All.sized(Lk.Part.patch(ss, q, n, r)):
  match ss:
    case Some{+s}:
      part.if(Lk.Slots.are_same(s, Lk.Part.slots(q)), s, q, n, r, h)
    case None{}:
      part.if(False{}, Nil{}, q, n, r, h)

def page(ts: Maybe<&2, List<&2, Lk.Slot>>, +ss: Maybe<&2, List<&2, Lk.Slot>>, +j: U32, +i: U32, +n: Lk.Naming, +r: P.Patches(), h: P.All.sized(r)) -> P.All.sized(Lk.Page.patch(ts, ss, j, i, n, r)):
  match ts:
    case Some{+s}:
      part(ss, Lk.Part{j, i, s}, n, r, h)
    case None{}:
      h

def pages(d: Nat, +t: Lk.Pages, +u: Lk.Pages, cs: Lk.Changes, +a: U32, +y: Lk.Layout, +n: Lk.Naming, +r: P.Patches(), h: P.All.sized(r)) -> P.All.sized(Lk.Pages.patches(d, t, u, cs, a, y, n, r)):
  match d cs:
    case 0n Lk.Changes.none{}:
      h
    case 1n++_ Lk.Changes.none{}:
      h
    case 0n Lk.Changes.page{_}:
      page(Lk.Pages.slots(u), Lk.Pages.slots(t), U32.inc(a), Lk.Layout.at(y, a), n, r, h)
    case 0n Lk.Changes.node{_, _}:
      page(Lk.Pages.slots(u), Lk.Pages.slots(t), U32.inc(a), Lk.Layout.at(y, a), n, r, h)
    case 1n++e Lk.Changes.page{+c}:
      pages(e, Lk.Pages.lo(t), Lk.Pages.lo(u), Lk.Changes.none{}, a, y, n, Lk.Pages.patches(e, Lk.Pages.hi(t), Lk.Pages.hi(u), Lk.Changes.none{}, U32.add(a, U32.shln(1, e)), y, n, r), pages(e, Lk.Pages.hi(t), Lk.Pages.hi(u), Lk.Changes.none{}, U32.add(a, U32.shln(1, e)), y, n, r, h))
    case 1n++e Lk.Changes.node{+lo, +hi}:
      pages(e, Lk.Pages.lo(t), Lk.Pages.lo(u), lo, a, y, n, Lk.Pages.patches(e, Lk.Pages.hi(t), Lk.Pages.hi(u), hi, U32.add(a, U32.shln(1, e)), y, n, r), pages(e, Lk.Pages.hi(t), Lk.Pages.hi(u), hi, U32.add(a, U32.shln(1, e)), y, n, r, h))

def start.if(same: Bool, s: Lk.Sum, +n: Nat, +r: P.Patches(), h: P.All.sized(r)) -> P.All.sized(Lk.Start.patch(same, s, n, r)):
  match same s:
    case True{} Lk.Sum{_, _, _, _, _, _, _}:
      h
    case False{} Lk.Sum{_, _, _, _, _, _, _}:
      (Unit{}, h)

def heads(t: Lk.Total, +n: Nat, +p: U32, +k: Nat, +a: Nat, +r: P.Patches(), h: P.All.sized(r)) -> P.All.sized(Lk.Heads.patches(t, n, p, k, a, r)):
  match t:
    case Lk.Total{Lk.Sum{_, _, _, _, _, _, _}, _}:
      (Unit{}, (Unit{}, (Unit{}, (Unit{}, h))))

# The functions of a home
# -----------------------

def body.if(same: Bool, +i: U32, +b: Ob.Body, +t: Ob.Rows, +r: P.Patches(), z: Cd.Sized(b), h: P.All.sized(r)) -> P.All.sized(Lk.Body.patch(same, i, b, t, r)):
  match same:
    case True{}:
      h
    case False{}:
      (z, h)

def bodies(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>, +u: Nat, +ns: Lk.Numbers, +ms: Lk.Numbers, +t: Ob.Rows, +s: Ob.Rows, +r: P.Patches(), z: Wl.Bodies.sized(bs), h: P.All.sized(r)) -> P.All.sized(Lk.Bodies.patches(bs, cs, u, ns, ms, t, s, r)):
  match bs cs:
    case Nil{} Nil{}:
      h
    case Nil{} Con{_, _}:
      h
    case Con{+b, +rest} Nil{}:
      (x, y) = z
      (x, bodies(rest, Nil{}, 1n+u, ns, ms, t, s, r, y, h))
    case Con{+b, +rest} Con{+c, +more}:
      (x, y) = z
      body.if(Lk.Same.if(U32.is_eq(Lk.Numbers.at(ns, u), Lk.Numbers.at(ms, u)), q => Lk.Body.same(b, c, t, s)), Lk.Numbers.at(ns, u), b, t, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r), x, bodies(rest, more, 1n+u, ns, ms, t, s, r, y, h))

def Code.sized(c: Lk.Code) -> Data:
  match c:
    case Lk.Code{bs, _, _}:
      Wl.Bodies.sized(bs)

def code(c: Lk.Code, d: Lk.Code, +r: P.Patches(), z: Code.sized(c), h: P.All.sized(r)) -> P.All.sized(Lk.Code.patches(c, d, r)):
  match c d:
    case Lk.Code{+bs, +ns, +t} Lk.Code{+cs, +ms, +s}:
      bodies(bs, cs, 0n, ns, ms, t, s, r, z, h)

# The homes of a program
# ----------------------

def Obj.sized(o: Ob.Obj) -> Data:
  Wl.Bodies.sized(Lk.Obj.bodies(o))

def Reg.sized(g: G.Reg(Ob.Obj)) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Pt.Part{_, o}, rest}:
      K.P2(Obj.sized(o), Reg.sized(rest))

def get.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, +rest: G.Reg(Ob.Obj), e: {G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, q}, x => G.Find(Ob.Obj, rest, h))) == Some{o} : Maybe<&2, Ob.Obj>}, z: Obj.sized(q), ih: {G.Get(Ob.Obj, rest, h) == Some{o} : Maybe<&2, Ob.Obj>} -> Obj.sized(o)) -> Obj.sized(o):
  match c:
    case LT{}:
      K.none.some(Ob.Obj, Obj.sized(o), o, e)
    case EQ{}:
      %K.some.inj(Ob.Obj, q, o, e) : Obj.sized(_)
      z
    case GT{}:
      ih(e)

# FACT: an object of some homes with sized objects is one
def get.sized(g: G.Reg(Ob.Obj), +h: Nt.Home, +o: Ob.Obj, z: Reg.sized(g), e: {G.Get(Ob.Obj, g, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> Obj.sized(o):
  match g:
    case Nil{}:
      K.none.some(Ob.Obj, Obj.sized(o), o, e)
    case Con{Pt.Part{+i, +q}, +rest}:
      (a, b) = z
      get.if(Hm.Home.cmp(h, i), h, i, q, o, rest, e, a, x => get.sized(rest, h, o, b, x))

def member.sized(m: Maybe<&2, Lk.Member>, +l: Lk.Linked, +g: G.Reg(Ob.Obj), +h: Nt.Home, +z: Reg.sized(g), e: {Lk.Member.obj(m) == G.Get(Ob.Obj, g, h) : Maybe<&2, Ob.Obj>}) -> Code.sized(Lk.Member.code(m, l)):
  match m:
    case Some{Lk.Member{+o, +ns}}:
      get.sized(g, h, o, z, Equal.sym(Maybe<&2, Ob.Obj>, Some{o}, G.Get(Ob.Obj, g, h), e))
    case None{}:
      Unit{}

# the turn t after the turns us; its runtime and its homes are sized
def Fine(+t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj)) -> Data:
  K.P2(Li.Comes(t, us), K.P2(Obj.sized(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t)), Reg.sized(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}))))

def home.sized(h: Nt.Home, +t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +f: Fine(t, us)) -> Code.sized(Lk.Home.code(h, Tn.Turns.linked(Con{t, us}))):
  match h:
    case Nt.Home.rt{}:
      (_, x) = f
      (a, _) = x
      %Equal.sym(Ob.Obj, Lk.Linked.runtime(Tn.Turns.linked(Con{t, us})), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Li.the_turns_runtime(t, us)) : Obj.sized(_)
      a
    case Nt.Home.def{+s, +k}:
      (+c, x) = f
      (_, b) = x
      member.sized(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(Tn.Turns.linked(Con{t, us}))), Tn.Turns.linked(Con{t, us}), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}), Nt.Home.def{s, k}, b, Li.the_turns_objects(t, us, c, Nt.Home.def{s, k}, {==}))

def homes(hs: List<&2, Nt.Home>, +o: Lk.Linked, +t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +f: Fine(t, us)) -> P.All.sized(Lk.Homes.patches(hs, o, Tn.Turns.linked(Con{t, us}), Nil{})):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      code(Lk.Home.code(h, Tn.Turns.linked(Con{t, us})), Lk.Home.code(h, o), Lk.Homes.patches(rest, o, Tn.Turns.linked(Con{t, us}), Nil{}), home.sized(h, t, us, f), homes(rest, o, t, us, f))

def Step.old(s: Lk.Step) -> Lk.Linked:
  match s:
    case Lk.Step{o, _, _, _, _}:
      o

def step(s: Lk.Step, +hs: List<&2, Nt.Home>, z: P.All.sized(Lk.Homes.patches(Con{Nt.Home.rt{}, hs}, Step.old(s), Lk.Step.linked(s), Nil{}))) -> P.All.sized(Lk.Step.patches(s, hs)):
  match s:
    case Lk.Step{+o, +l, _, _, +cs}:
      +r = Lk.Homes.patches(Con{Nt.Home.rt{}, hs}, o, l, Nil{})
      +n = Lk.Linked.naming(l)
      +q = Lk.Linked.over(l)
      +a = Lk.Part.patch(Lk.Part.old(Lk.Linked.over(o), q), q, n, r)
      +b = Lk.Pages.patches(Lk.Pages.depth(), Lk.Linked.pages(o), Lk.Linked.pages(l), cs, 0, Lk.Linked.layout(l), n, a)
      +c = Lk.Part.patch(Hs.Old.starts(o), Lk.Linked.first(l), n, b)
      +tt = Lk.Linked.total(l)
      heads(tt, Lk.Linked.size(l), U32.inc(U32.inc(Lk.Linked.width(l))), Lk.Linked.funcs(l), Lk.Linked.alloc(l), Lk.Start.patch(Lk.Start.is_same(Hs.Old.sum(o), Lk.Total.sum(tt), Lk.Linked.size(o), Lk.Linked.size(l)), Lk.Total.sum(tt), Lk.Linked.size(l), c), start.if(Lk.Start.is_same(Hs.Old.sum(o), Lk.Total.sum(tt), Lk.Linked.size(o), Lk.Linked.size(l)), Lk.Total.sum(tt), Lk.Linked.size(l), c, part(Hs.Old.starts(o), Lk.Linked.first(l), n, b, pages(Lk.Pages.depth(), Lk.Linked.pages(o), Lk.Linked.pages(l), cs, 0, Lk.Linked.layout(l), n, a, part(Lk.Part.old(Lk.Linked.over(o), q), q, n, r, z)))))

# FACT: the patches of a turn
def turn.sized(+t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +f: Fine(t, us)) -> P.All.sized(Tn.Turn.patches(t, us)):
  +hs = En.Step.homes(Tn.Turn.step(t, us), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t))
  step(Tn.Turn.step(t, us), hs, homes(Con{Nt.Home.rt{}, hs}, Step.old(Tn.Turn.step(t, us)), t, us, f))
