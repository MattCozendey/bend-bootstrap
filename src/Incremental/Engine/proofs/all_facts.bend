# The engine: the program after any turns
# =======================================
#
# The program has as many functions as its homes, each of them in its page, and with the
# number of its slot. One step keeps this, and each turn is one step (all_way.bend).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_func.bend as F
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_hash.bend as Hs
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Compiler/Wasm/Link/proofs/num_count.bend as Co
import ../../../Compiler/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Compiler/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Compiler/Wasm/Link/proofs/num_new.bend as Nw
import ../../../Compiler/Wasm/Link/proofs/num_step.bend as Sp
import ../../../Compiler/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Compiler/Wasm/Link/proofs/num_pages.bend as Pa
import ../../../Compiler/Wasm/Link/proofs/num_members.bend as Mb
import ../../../Shared/proofs/num.bend as N
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_homes.bend as Th
import ./all_on.bend as On
import ./all_way.bend as Wa
import ../../../Shared/proofs/kit.bend as K
import ./prog_test.bend as Sprog_t

def homes.is(+t: Tn.Turn, +ts: Tn.Turns()) -> {G.Reg.edits(Tn.Turn.edits(t), Tn.Turns.homes(ts)) == Tn.Turns.homes(Con{t, ts}) : G.Reg()}:
  {==}

# The number of functions
# -----------------------

def step.count(+o: Lk.Linked, +g: G.Reg(), +rt: Ob.Obj, +es: On.Edits(), +deep: Nat, +gi: G.Is(g), f: E.Fair(es, g), e: {Lk.Linked.count(o) == Sa.Count(g) : Nat}) -> {Lk.Linked.count(On.On(o, rt, es, deep)) == Sa.Count(G.Reg.edits(es, g)) : Nat}:
  %Co.edits.count(es, g, Lk.Linked.count(o), gi, f, e) : {Lk.Linked.count(On.On(o, rt, es, deep)) == _ : Nat}
  On.count(o, rt, es, deep)

def way.count(+deep: Nat, +o: Lk.Linked, +g: G.Reg(), +rt: Ob.Obj, +es: On.Edits(), +l: Lk.Linked, w: On.Way(deep, o, g, rt, es, l), +gi: G.Is(g), f: E.Fair(es, g), e: {Lk.Linked.count(o) == Sa.Count(g) : Nat}) -> {Lk.Linked.count(l) == Sa.Count(G.Reg.edits(es, g)) : Nat}:
  match w:
    case Inl{v}:
      (_, el) = v
      %Equal.sym(Lk.Linked, l, On.On(o, rt, es, deep), el) : {Lk.Linked.count(_) == Sa.Count(G.Reg.edits(es, g)) : Nat}
      step.count(o, g, rt, es, deep, gi, f, e)
    case Inr{v}:
      (+fs, h1) = v
      (el2, h2) = h1
      (f2, eg) = h2
      %Equal.sym(Lk.Linked, l, On.On(Lk.Linked.empty(), rt, fs, deep), el2) : {Lk.Linked.count(_) == Sa.Count(G.Reg.edits(es, g)) : Nat}
      %eg : {Lk.Linked.count(On.On(Lk.Linked.empty(), rt, fs, deep)) == Sa.Count(_) : Nat}
      step.count(Lk.Linked.empty(), Nil{}, rt, fs, deep, Unit{}, f2, {==})

def turn.count(+t: Tn.Turn, +ts: Tn.Turns(), +c: La.Comes(t, ts), e: {Lk.Linked.count(Tn.Turns.linked(ts)) == Sa.Count(Tn.Turns.homes(ts)) : Nat}) -> {Lk.Linked.count(Tn.Turns.linked(Con{t, ts})) == Sa.Count(Tn.Turns.homes(Con{t, ts})) : Nat}:
  %homes.is(t, ts) : {Lk.Linked.count(Tn.Turns.linked(Con{t, ts})) == Sa.Count(_) : Nat}
  way.count(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Tn.Turns.linked(Con{t, ts}), Wa.way(t, ts, c), Sprog_t.turns.is(ts), Th.comes.fair(t, ts, c), e)

# FACT
def turns.count(ts: Tn.Turns(), +r: Tn.Right(ts)) -> {Lk.Linked.count(Tn.Turns.linked(ts)) == Sa.Count(Tn.Turns.homes(ts)) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      turn.count(t, rest, Th.right.comes(t, rest, r), turns.count(rest, Th.right.rest(t, rest, r)))

# Pages
# -----

def few.edited(+o: Lk.Linked, +rt: Ob.Obj, +es: On.Edits(), +deep: Nat, h: K.Yes(N.fits(27n, Lk.Linked.count(On.On(o, rt, es, deep))))) -> K.Yes(N.fits(27n, Lk.Linked.count(Lk.Linked.edited(o, rt, es)))):
  %Nw.step.count(o, Lk.Linked.edited(o, rt, es), es, deep) : K.Yes(N.fits(27n, _))
  h

def way.paged(+deep: Nat, +o: Lk.Linked, +g: G.Reg(), +rt: Ob.Obj, +es: On.Edits(), +l: Lk.Linked, w: On.Way(deep, o, g, rt, es, l), +dp: Hs.Deep(deep), +gi: G.Is(g), +f: E.Fair(es, g), +p: Sa.Paged(deep, g, o), few: K.Yes(N.fits(27n, Lk.Linked.count(l)))) -> Sa.Paged(deep, G.Reg.edits(es, g), l):
  match w:
    case Inl{v}:
      (st, +el) = v
      %Equal.sym(Lk.Linked, l, On.On(o, rt, es, deep), el) : Sa.Paged(deep, G.Reg.edits(es, g), _)
      Sp.step.paged(o, deep, rt, es, g, dp, gi, f, st, p, few.edited(o, rt, es, deep, (%el : K.Yes(N.fits(27n, Lk.Linked.count(_))); few)))
    case Inr{v}:
      (+fs, h1) = v
      (+el2, h2) = h1
      (+f2, eg) = h2
      +t1 = Lk.Linked.empty()
      %Equal.sym(Lk.Linked, l, On.On(t1, rt, fs, deep), el2) : Sa.Paged(deep, G.Reg.edits(es, g), _)
      %eg : Sa.Paged(deep, _, On.On(t1, rt, fs, deep))
      Sp.step.paged(t1, deep, rt, fs, Nil{}, dp, Unit{}, f2, Mk.empty.starts(rt, fs), Sp.empty.paged(deep), few.edited(t1, rt, fs, deep, (%el2 : K.Yes(N.fits(27n, Lk.Linked.count(_))); few)))

def turn.paged(+t: Tn.Turn, +ts: Tn.Turns(), +c: La.Comes(t, ts), p: Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(ts), Tn.Turns.linked(ts)), few: K.Yes(N.fits(27n, Lk.Linked.count(Tn.Turns.linked(Con{t, ts}))))) ->
  Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(Con{t, ts}), Tn.Turns.linked(Con{t, ts})):
  %homes.is(t, ts) : Sa.Paged(Lk.Pages.depth(), _, Tn.Turns.linked(Con{t, ts}))
  way.paged(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Tn.Turns.linked(Con{t, ts}), Wa.way(t, ts, c), Hs.deep(), Sprog_t.turns.is(ts), Th.comes.fair(t, ts, c), p, few)

# FACT
def turns.paged(ts: Tn.Turns(), +r: Tn.Right(ts)) -> Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(ts), Tn.Turns.linked(ts)):
  match ts:
    case Nil{}:
      %{{==} : {Nil{} == Tn.Turns.homes(ts) : G.Reg()}} : Sa.Paged(Lk.Pages.depth(), _, Tn.Turns.linked(ts))
      %{{==} : {Lk.Linked.empty() == Tn.Turns.linked(ts) : Lk.Linked}} : Sa.Paged(Lk.Pages.depth(), Nil{}, _)
      Sp.empty.paged(Lk.Pages.depth())
    case Con{+t, +rest}:
      turn.paged(t, rest, Th.right.comes(t, rest, r), turns.paged(rest, Th.right.rest(t, rest, r)), Fi.fits.count(Tn.Turns.linked(ts), Th.right.fits(t, rest, r)))

# Numbers
# -------

# each function of the home h has the number of its slot in the program l
def Right(+deep: Nat, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {Me.Num(Lk.Linked.members(l), h, u) == Mb.Number(Mb.Nums(deep, l, F.Fn(h, u, b))) : U32}

def turn.num(+t: Tn.Turn, +ts: Tn.Turns(), +c: La.Comes(t, ts), +h: Nt.Home, +u: Nat, +b: Ob.Body, +d: Ol.Def(h), +hu: Ol.Fits(u), +so: K.Yes(N.fits(27n, Lk.Linked.count(Tn.Turns.linked(ts)))), on: Right(Lk.Pages.depth(), Tn.Turns.linked(ts), h, u, b),
  few: K.Yes(N.fits(27n, Lk.Linked.count(Tn.Turns.linked(Con{t, ts}))))) -> Right(Lk.Pages.depth(), Tn.Turns.linked(Con{t, ts}), h, u, b):
  +t4 = Tn.Turn.edits(t)
  +t3 = Tn.Turns.linked(ts)
  -t2 = Tn.Turns.linked(Con{t, ts})
  +t1 = Tn.Turn.runtime(t)
  {\{Inl: \{Tuple: st => +el => (%Equal.sym(Lk.Linked, t2, On.On(t3, t1, t4, Lk.Pages.depth()), el) : Right(Lk.Pages.depth(), _, h, u, b); Mb.step.num(t3, Lk.Pages.depth(), t1, t4, Tn.Turns.homes(ts), h, u, b, Hs.deep(), d, hu, Sprog_t.turns.is(ts), Th.comes.fair(t, ts, c), st, turns.paged(ts, Th.comes.right(t, ts, c)), so, few.edited(t3, t1, t4, Lk.Pages.depth(), (%el : K.Yes(N.fits(27n, Lk.Linked.count(_))); few)), Th.turns.its(ts, h, d, Th.comes.right(t, ts, c)), on)); \{}}; \{Inr: \{Tuple: +fs => \{Tuple: +el2 => \{Tuple: f2 => _ => (%Equal.sym(Lk.Linked, t2, On.On(Lk.Linked.empty(), t1, fs, Lk.Pages.depth()), el2) : Right(Lk.Pages.depth(), _, h, u, b); Mb.step.num(Lk.Linked.empty(), Lk.Pages.depth(), t1, fs, Nil{}, h, u, b, Hs.deep(), d, hu, Unit{}, f2, Mk.empty.starts(t1, fs), Sp.empty.paged(Lk.Pages.depth()), {==}, few.edited(Lk.Linked.empty(), t1, fs, Lk.Pages.depth(), (%el2 : K.Yes(N.fits(27n, Lk.Linked.count(_))); few)), Mb.empty.obj(h), Mb.empty.num(Lk.Pages.depth(), h, u, b, Hs.deep()))); \{}}; \{}}; \{}}; \{}}} : @w2: On.Way(Lk.Pages.depth(), t3, Tn.Turns.homes(ts), t1, t4, t2) -> Right(Lk.Pages.depth(), t2, h, u, b)}(Wa.way(t, ts, c))

def turns.few(ts: Tn.Turns(), r: Tn.Right(ts)) -> K.Yes(N.fits(27n, Lk.Linked.count(Tn.Turns.linked(ts)))):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      Fi.fits.count(Tn.Turns.linked(ts), Th.right.fits(t, rest, r))

# FACT
def turns.num(ts: Tn.Turns(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +d: Ol.Def(h), +hu: Ol.Fits(u), +r: Tn.Right(ts)) -> Right(Lk.Pages.depth(), Tn.Turns.linked(ts), h, u, b):
  match ts:
    case Nil{}:
      %{{==} : {Lk.Linked.empty() == Tn.Turns.linked(ts) : Lk.Linked}} : Right(Lk.Pages.depth(), _, h, u, b)
      Mb.empty.num(Lk.Pages.depth(), h, u, b, Hs.deep())
    case Con{+t, +rest}:
      turn.num(t, rest, Th.right.comes(t, rest, r), h, u, b, d, hu, turns.few(rest, Th.right.rest(t, rest, r)), turns.num(rest, h, u, b, d, hu, Th.right.rest(t, rest, r)), turns.few(ts, r))

# FACT: so the linker's table and the places in the module agree
def number.is(+l: Lk.Linked, +g: G.Reg(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +d: Ol.Def(h), p: Sa.Paged(Lk.Pages.depth(), g, l), n: Right(Lk.Pages.depth(), l, h, u, b)) -> {Nb.Num.fn(l, h, u) == Sa.Where(l, F.Fn(h, u, b)) : U32}:
  +z = F.Fn(h, u, b)
  %Mb.num.of(h, l, u, d) : {_ == Sa.Where(l, z) : U32}
  %Mb.nums.where(l, z, Mb.def.not.rt(h, d), Pa.right.good(Lk.Pages.depth(), g, Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.pages(l), Sp.paged.right(Lk.Pages.depth(), g, l, p))) : {Me.Num(Lk.Linked.members(l), h, u) == _ : U32}
  n
