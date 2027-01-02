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

def homes.is(+t: Tn.Turn, +ts: Tn.Turns()) -> {G.Reg.edits(Tn.Turn.edits(t), Tn.Turns.homes(ts)) == Tn.Turns.homes(Con{t, ts}) : G.Reg()}:
  {==}

# The number of functions
# -----------------------

def step.count(+o: Lk.Linked, +g: G.Reg(), +rt: Ob.Obj, +es: On.Edits(), +deep: Nat, +gi: G.Is(g), f: E.Fair(es, g), e: {Lk.Linked.count(o) == Sa.Count(g) : Nat}) -> {Lk.Linked.count(On.On(o, rt, es, deep)) == Sa.Count(G.Reg.edits(es, g)) : Nat}:
  Equal.trans(Nat, Lk.Linked.count(On.On(o, rt, es, deep)), Lk.Edits.count(es, Lk.Linked.count(o)), Sa.Count(G.Reg.edits(es, g)), On.count(o, rt, es, deep), Co.edits.count(es, g, Lk.Linked.count(o), gi, f, e))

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
  way.count(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Tn.Turns.linked(Con{t, ts}), Wa.way(t, ts, c), Th.turns.is(ts), Th.comes.fair(t, ts, c), e)

# FACT
def turns.count(ts: Tn.Turns(), +r: Tn.Right(ts)) -> {Lk.Linked.count(Tn.Turns.linked(ts)) == Sa.Count(Tn.Turns.homes(ts)) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      turn.count(t, rest, Th.right.comes(t, rest, r), turns.count(rest, Th.right.rest(t, rest, r)))

# Pages
# -----

def few.edited(+o: Lk.Linked, +rt: Ob.Obj, +es: On.Edits(), +deep: Nat, h: {N.fits(27n, Lk.Linked.count(On.On(o, rt, es, deep))) == True{} : Bool}) -> {N.fits(27n, Lk.Linked.count(Lk.Linked.edited(o, rt, es))) == True{} : Bool}:
  %Nw.step.count(o, Lk.Linked.edited(o, rt, es), es, deep) : {N.fits(27n, _) == True{} : Bool}
  h

def way.paged(+deep: Nat, +o: Lk.Linked, +g: G.Reg(), +rt: Ob.Obj, +es: On.Edits(), +l: Lk.Linked, w: On.Way(deep, o, g, rt, es, l), +dp: Hs.Deep(deep), +gi: G.Is(g), +f: E.Fair(es, g), +p: Sa.Paged(deep, g, o), few: {N.fits(27n, Lk.Linked.count(l)) == True{} : Bool}) -> Sa.Paged(deep, G.Reg.edits(es, g), l):
  match w:
    case Inl{v}:
      (st, +el) = v
      %Equal.sym(Lk.Linked, l, On.On(o, rt, es, deep), el) : Sa.Paged(deep, G.Reg.edits(es, g), _)
      Sp.step.paged(o, deep, rt, es, g, dp, gi, f, st, p, few.edited(o, rt, es, deep, (%el : {N.fits(27n, Lk.Linked.count(_)) == True{} : Bool}; few)))
    case Inr{v}:
      (+fs, h1) = v
      (+el2, h2) = h1
      (+f2, eg) = h2
      %Equal.sym(Lk.Linked, l, On.On(Lk.Linked.empty(), rt, fs, deep), el2) : Sa.Paged(deep, G.Reg.edits(es, g), _)
      %eg : Sa.Paged(deep, _, On.On(Lk.Linked.empty(), rt, fs, deep))
      Sp.step.paged(Lk.Linked.empty(), deep, rt, fs, Nil{}, dp, Unit{}, f2, Mk.empty.starts(rt, fs), Sp.empty.paged(deep), few.edited(Lk.Linked.empty(), rt, fs, deep, (%el2 : {N.fits(27n, Lk.Linked.count(_)) == True{} : Bool}; few)))

def turn.paged(+t: Tn.Turn, +ts: Tn.Turns(), +c: La.Comes(t, ts), p: Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(ts), Tn.Turns.linked(ts)), few: {N.fits(27n, Lk.Linked.count(Tn.Turns.linked(Con{t, ts}))) == True{} : Bool}) ->
  Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(Con{t, ts}), Tn.Turns.linked(Con{t, ts})):
  %homes.is(t, ts) : Sa.Paged(Lk.Pages.depth(), _, Tn.Turns.linked(Con{t, ts}))
  way.paged(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Tn.Turns.linked(Con{t, ts}), Wa.way(t, ts, c), Hs.deep(), Th.turns.is(ts), Th.comes.fair(t, ts, c), p, few)

def paged.nil(+deep: Nat, +g: G.Reg(), +l: Lk.Linked, eg: {Nil{} == g : G.Reg()}, el: {Lk.Linked.empty() == l : Lk.Linked}) -> Sa.Paged(deep, g, l):
  %eg : Sa.Paged(deep, _, l)
  %el : Sa.Paged(deep, Nil{}, _)
  Sp.empty.paged(deep)

# FACT
def turns.paged(ts: Tn.Turns(), +r: Tn.Right(ts)) -> Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(ts), Tn.Turns.linked(ts)):
  match ts:
    case Nil{}:
      paged.nil(Lk.Pages.depth(), Tn.Turns.homes(ts), Tn.Turns.linked(ts), {==}, {==})
    case Con{+t, +rest}:
      turn.paged(t, rest, Th.right.comes(t, rest, r), turns.paged(rest, Th.right.rest(t, rest, r)), Fi.fits.count(Tn.Turns.linked(ts), Th.right.fits(t, rest, r)))

# Numbers
# -------

# each function of the home h has the number of its slot in the program l
def Right(+deep: Nat, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {Me.Num(Lk.Linked.members(l), h, u) == Mb.Number(Mb.Nums(deep, l, F.Fn(h, u, b))) : U32}

def turn.num(+t: Tn.Turn, +ts: Tn.Turns(), +c: La.Comes(t, ts), +h: Nt.Home, +u: Nat, +b: Ob.Body, +d: Ol.Def(h), +hu: Ol.Fits(u), +so: {N.fits(27n, Lk.Linked.count(Tn.Turns.linked(ts))) == True{} : Bool}, on: Right(Lk.Pages.depth(), Tn.Turns.linked(ts), h, u, b),
  few: {N.fits(27n, Lk.Linked.count(Tn.Turns.linked(Con{t, ts}))) == True{} : Bool}) -> Right(Lk.Pages.depth(), Tn.Turns.linked(Con{t, ts}), h, u, b):
  {\{Inl: \{Tuple: st => +el => (%Equal.sym(Lk.Linked, Tn.Turns.linked(Con{t, ts}), On.On(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Lk.Pages.depth()), el) : Right(Lk.Pages.depth(), _, h, u, b); Mb.step.num(Tn.Turns.linked(ts), Lk.Pages.depth(), Tn.Turn.runtime(t), Tn.Turn.edits(t), Tn.Turns.homes(ts), h, u, b, Hs.deep(), d, hu, Th.turns.is(ts), Th.comes.fair(t, ts, c), st, turns.paged(ts, Th.comes.right(t, ts, c)), so, few.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Lk.Pages.depth(), (%el : {N.fits(27n, Lk.Linked.count(_)) == True{} : Bool}; few)), Th.turns.its(ts, h, d, Th.comes.right(t, ts, c)), on)); \{}}; \{Inr: \{Tuple: +fs => \{Tuple: +el2 => \{Tuple: +f2 => _ => (%Equal.sym(Lk.Linked, Tn.Turns.linked(Con{t, ts}), On.On(Lk.Linked.empty(), Tn.Turn.runtime(t), fs, Lk.Pages.depth()), el2) : Right(Lk.Pages.depth(), _, h, u, b); Mb.step.num(Lk.Linked.empty(), Lk.Pages.depth(), Tn.Turn.runtime(t), fs, Nil{}, h, u, b, Hs.deep(), d, hu, Unit{}, f2, Mk.empty.starts(Tn.Turn.runtime(t), fs), Sp.empty.paged(Lk.Pages.depth()), {==}, few.edited(Lk.Linked.empty(), Tn.Turn.runtime(t), fs, Lk.Pages.depth(), (%el2 : {N.fits(27n, Lk.Linked.count(_)) == True{} : Bool}; few)), Mb.empty.obj(h), Mb.empty.num(Lk.Pages.depth(), h, u, b, Hs.deep()))); \{}}; \{}}; \{}}; \{}}} : @w2: On.Way(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Tn.Turns.linked(Con{t, ts})) -> Right(Lk.Pages.depth(), Tn.Turns.linked(Con{t, ts}), h, u, b)}(Wa.way(t, ts, c))

def turns.few(ts: Tn.Turns(), r: Tn.Right(ts)) -> {N.fits(27n, Lk.Linked.count(Tn.Turns.linked(ts))) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      Fi.fits.count(Tn.Turns.linked(ts), Th.right.fits(t, rest, r))

def num.nil(+deep: Nat, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body, +dp: Hs.Deep(deep), el: {Lk.Linked.empty() == l : Lk.Linked}) -> Right(deep, l, h, u, b):
  %el : Right(deep, _, h, u, b)
  Mb.empty.num(deep, h, u, b, dp)

# FACT
def turns.num(ts: Tn.Turns(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +d: Ol.Def(h), +hu: Ol.Fits(u), +r: Tn.Right(ts)) -> Right(Lk.Pages.depth(), Tn.Turns.linked(ts), h, u, b):
  match ts:
    case Nil{}:
      num.nil(Lk.Pages.depth(), Tn.Turns.linked(ts), h, u, b, Hs.deep(), {==})
    case Con{+t, +rest}:
      turn.num(t, rest, Th.right.comes(t, rest, r), h, u, b, d, hu, turns.few(rest, Th.right.rest(t, rest, r)), turns.num(rest, h, u, b, d, hu, Th.right.rest(t, rest, r)), turns.few(ts, r))

# FACT: so the linker's table and the places in the module agree
def number.is(+l: Lk.Linked, +g: G.Reg(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +d: Ol.Def(h), p: Sa.Paged(Lk.Pages.depth(), g, l), n: Right(Lk.Pages.depth(), l, h, u, b)) -> {Nb.Num.fn(l, h, u) == Sa.Where(l, F.Fn(h, u, b)) : U32}:
  +z = F.Fn(h, u, b)
  %Mb.num.of(h, l, u, d) : {_ == Sa.Where(l, z) : U32}
  Equal.trans(U32, Me.Num(Lk.Linked.members(l), h, u), Mb.Number(Mb.Nums(Lk.Pages.depth(), l, z)), Sa.Where(l, z), n,
    Mb.nums.where(l, z, Mb.def.not.rt(h, d), Pa.right.good(Lk.Pages.depth(), g, Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.pages(l), Sp.paged.right(Lk.Pages.depth(), g, l, p))))
