# The engine: the program after any turns
# =======================================
#
# The program has as many functions as its homes, each of them in its page, and with the
# number of its slot. One step keeps this, and each turn is one step (all_way.bend).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_func.bend as F
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_hash.bend as Hs
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Link/proofs/num_count.bend as Co
import ../../../Targets/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Targets/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Targets/Wasm/Link/proofs/num_new.bend as Nw
import ../../../Targets/Wasm/Link/proofs/num_step.bend as Sp
import ../../../Targets/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Targets/Wasm/Link/proofs/num_pages.bend as Pa
import ../../../Targets/Wasm/Link/proofs/num_members.bend as Mb
import ../../../Shared/proofs/num.bend as N
import ./turns.bend as Tn
import ./laws.bend as La
import ./link_laws.bend as Li
import ./turn_homes.bend as Th
import ./all_on.bend as On
import ./all_way.bend as Wa
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

def homes.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {G.Reg.edits(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)) == Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}) : G.Reg(Ob.Obj)}:
  {==}

# The number of functions
# -----------------------

def step.count(+o: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +es: On.Edits(), +deep: Nat, +gi: G.Is(Ob.Obj, g), f: Tu.Fair(Ob.Obj, es, g), e: {Lk.Linked.count(o) == Sa.Count(g) : Nat}) -> {Lk.Linked.count(On.On(o, rt, es, deep)) == Sa.Count(G.Reg.edits(Ob.Obj, es, g)) : Nat}:
  Equal.trans(Nat, Lk.Linked.count(On.On(o, rt, es, deep)), Lk.Edits.count(es, Lk.Linked.count(o)), Sa.Count(G.Reg.edits(Ob.Obj, es, g)), On.count(o, rt, es, deep), Co.edits.count(es, g, Lk.Linked.count(o), gi, f, e))

def new.count(+deep: Nat, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +l: Lk.Linked, n: On.New(deep, g, rt, l)) -> {Lk.Linked.count(l) == Sa.Count(g) : Nat}:
  (+fs, h1) = n
  (el, h2) = h1
  (f, eg) = h2
  %Equal.sym(Lk.Linked, l, On.On(Lk.Linked.empty(), rt, fs, deep), el) : {Lk.Linked.count(_) == Sa.Count(g) : Nat}
  %eg : {Lk.Linked.count(On.On(Lk.Linked.empty(), rt, fs, deep)) == Sa.Count(_) : Nat}
  step.count(Lk.Linked.empty(), Nil{}, rt, fs, deep, Unit{}, f, {==})

def way.count(+deep: Nat, +o: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +es: On.Edits(), +l: Lk.Linked, w: On.Way(deep, o, g, rt, es, l), +gi: G.Is(Ob.Obj, g), f: Tu.Fair(Ob.Obj, es, g), e: {Lk.Linked.count(o) == Sa.Count(g) : Nat}) -> {Lk.Linked.count(l) == Sa.Count(G.Reg.edits(Ob.Obj, es, g)) : Nat}:
  match w:
    case Inl{v}:
      (_, el) = v
      %Equal.sym(Lk.Linked, l, On.On(o, rt, es, deep), el) : {Lk.Linked.count(_) == Sa.Count(G.Reg.edits(Ob.Obj, es, g)) : Nat}
      step.count(o, g, rt, es, deep, gi, f, e)
    case Inr{v}:
      new.count(deep, G.Reg.edits(Ob.Obj, es, g), rt, l, v)

def turn.count(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts), e: {Lk.Linked.count(Tn.Turns.linked(ts)) == Sa.Count(Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)) : Nat}) -> {Lk.Linked.count(Tn.Turns.linked(Con{t, ts})) == Sa.Count(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})) : Nat}:
  %homes.is(t, ts) : {Lk.Linked.count(Tn.Turns.linked(Con{t, ts})) == Sa.Count(_) : Nat}
  way.count(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.linked(Con{t, ts}), Wa.way(t, ts, c), Th.turns.is(ts), Th.comes.fair(t, ts, c), e)

# FACT
def turns.count(ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(ts)) -> {Lk.Linked.count(Tn.Turns.linked(ts)) == Sa.Count(Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      turn.count(t, rest, Th.right.comes(t, rest, r), turns.count(rest, Th.right.rest(t, rest, r)))

# Pages
# -----

def few.edited(+o: Lk.Linked, +rt: Ob.Obj, +es: On.Edits(), +deep: Nat, h: {N.fits(Nu.n27(), Lk.Linked.count(On.On(o, rt, es, deep))) == True{} : Bool}) -> {N.fits(Nu.n27(), Lk.Linked.count(Lk.Linked.edited(o, rt, es))) == True{} : Bool}:
  %Nw.step.count(o, Lk.Linked.edited(o, rt, es), es, deep) : {N.fits(Nu.n27(), _) == True{} : Bool}
  h

def new.paged(+deep: Nat, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +l: Lk.Linked, n: On.New(deep, g, rt, l), +dp: Hs.Deep(deep), few: {N.fits(Nu.n27(), Lk.Linked.count(l)) == True{} : Bool}) -> Sa.Paged(deep, g, l):
  (+fs, h1) = n
  (+el, h2) = h1
  (+f, eg) = h2
  %Equal.sym(Lk.Linked, l, On.On(Lk.Linked.empty(), rt, fs, deep), el) : Sa.Paged(deep, g, _)
  %eg : Sa.Paged(deep, _, On.On(Lk.Linked.empty(), rt, fs, deep))
  Sp.step.paged(Lk.Linked.empty(), deep, rt, fs, Nil{}, dp, Unit{}, f, Mk.empty.starts(rt, fs), Sp.empty.paged(deep), few.edited(Lk.Linked.empty(), rt, fs, deep, (%el : {N.fits(Nu.n27(), Lk.Linked.count(_)) == True{} : Bool}; few)))

def way.paged(+deep: Nat, +o: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +es: On.Edits(), +l: Lk.Linked, w: On.Way(deep, o, g, rt, es, l), +dp: Hs.Deep(deep), +gi: G.Is(Ob.Obj, g), +f: Tu.Fair(Ob.Obj, es, g), +p: Sa.Paged(deep, g, o), few: {N.fits(Nu.n27(), Lk.Linked.count(l)) == True{} : Bool}) -> Sa.Paged(deep, G.Reg.edits(Ob.Obj, es, g), l):
  match w:
    case Inl{v}:
      (st, +el) = v
      %Equal.sym(Lk.Linked, l, On.On(o, rt, es, deep), el) : Sa.Paged(deep, G.Reg.edits(Ob.Obj, es, g), _)
      Sp.step.paged(o, deep, rt, es, g, dp, gi, f, st, p, few.edited(o, rt, es, deep, (%el : {N.fits(Nu.n27(), Lk.Linked.count(_)) == True{} : Bool}; few)))
    case Inr{v}:
      new.paged(deep, G.Reg.edits(Ob.Obj, es, g), rt, l, v, dp, few)

def turn.paged(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts), p: Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turns.linked(ts)), few: {N.fits(Nu.n27(), Lk.Linked.count(Tn.Turns.linked(Con{t, ts}))) == True{} : Bool}) ->
  Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})):
  %homes.is(t, ts) : Sa.Paged(Lk.Pages.depth(), _, Tn.Turns.linked(Con{t, ts}))
  way.paged(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.linked(Con{t, ts}), Wa.way(t, ts, c), Hs.deep(), Th.turns.is(ts), Th.comes.fair(t, ts, c), p, few)

def paged.nil(+deep: Nat, +g: G.Reg(Ob.Obj), +l: Lk.Linked, eg: {Nil{} == g : G.Reg(Ob.Obj)}, el: {Lk.Linked.empty() == l : Lk.Linked}) -> Sa.Paged(deep, g, l):
  %eg : Sa.Paged(deep, _, l)
  %el : Sa.Paged(deep, Nil{}, _)
  Sp.empty.paged(deep)

# FACT
def turns.paged(ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(ts)) -> Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turns.linked(ts)):
  match ts:
    case Nil{}:
      paged.nil(Lk.Pages.depth(), Tn.Turns.homes(Ob.Obj, Ob.Obj, Nil{}), Tn.Turns.linked(Nil{}), {==}, {==})
    case Con{+t, +rest}:
      turn.paged(t, rest, Th.right.comes(t, rest, r), turns.paged(rest, Th.right.rest(t, rest, r)), Fi.fits.count(Tn.Turns.linked(Con{t, rest}), Th.right.fits(t, rest, r)))

# Numbers
# -------

# each function of the home h has the number of its slot in the program l
def Right(+deep: Nat, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {Me.Num(Lk.Linked.members(l), h, u) == Mb.Number(Mb.Nums(deep, l, F.Fn(h, u, b))) : U32}

def new.num(+deep: Nat, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +l: Lk.Linked, n: On.New(deep, g, rt, l), +h: Nt.Home, +u: Nat, +b: Ob.Body, +dp: Hs.Deep(deep), +d: Ol.Def(h), +hu: Ol.Fits(u), few: {N.fits(Nu.n27(), Lk.Linked.count(l)) == True{} : Bool}) -> Right(deep, l, h, u, b):
  (+fs, h1) = n
  (+el, h2) = h1
  (+f, _) = h2
  %Equal.sym(Lk.Linked, l, On.On(Lk.Linked.empty(), rt, fs, deep), el) : Right(deep, _, h, u, b)
  Mb.step.num(Lk.Linked.empty(), deep, rt, fs, Nil{}, h, u, b, dp, d, hu, Unit{}, f, Mk.empty.starts(rt, fs), Sp.empty.paged(deep), {==}, few.edited(Lk.Linked.empty(), rt, fs, deep, (%el : {N.fits(Nu.n27(), Lk.Linked.count(_)) == True{} : Bool}; few)), Mb.empty.obj(h), Mb.empty.num(deep, h, u, b, dp))

def way.num(+deep: Nat, +o: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +es: On.Edits(), +l: Lk.Linked, w: On.Way(deep, o, g, rt, es, l), +h: Nt.Home, +u: Nat, +b: Ob.Body, +dp: Hs.Deep(deep), +d: Ol.Def(h), +hu: Ol.Fits(u), +gi: G.Is(Ob.Obj, g), +f: Tu.Fair(Ob.Obj, es, g),
  +p: Sa.Paged(deep, g, o), +so: {N.fits(Nu.n27(), Lk.Linked.count(o)) == True{} : Bool}, +oo: {Me.Its(Lk.Linked.members(o), h) == G.Get(Ob.Obj, g, h) : Maybe<&2, Ob.Obj>}, +on: Right(deep, o, h, u, b), few: {N.fits(Nu.n27(), Lk.Linked.count(l)) == True{} : Bool}) -> Right(deep, l, h, u, b):
  match w:
    case Inl{v}:
      (st, +el) = v
      %Equal.sym(Lk.Linked, l, On.On(o, rt, es, deep), el) : Right(deep, _, h, u, b)
      Mb.step.num(o, deep, rt, es, g, h, u, b, dp, d, hu, gi, f, st, p, so, few.edited(o, rt, es, deep, (%el : {N.fits(Nu.n27(), Lk.Linked.count(_)) == True{} : Bool}; few)), oo, on)
    case Inr{v}:
      new.num(deep, G.Reg.edits(Ob.Obj, es, g), rt, l, v, h, u, b, dp, d, hu, few)

def turn.num(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts), +h: Nt.Home, +u: Nat, +b: Ob.Body, +d: Ol.Def(h), +hu: Ol.Fits(u), +so: {N.fits(Nu.n27(), Lk.Linked.count(Tn.Turns.linked(ts))) == True{} : Bool}, on: Right(Lk.Pages.depth(), Tn.Turns.linked(ts), h, u, b),
  few: {N.fits(Nu.n27(), Lk.Linked.count(Tn.Turns.linked(Con{t, ts}))) == True{} : Bool}) -> Right(Lk.Pages.depth(), Tn.Turns.linked(Con{t, ts}), h, u, b):
  way.num(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.linked(Con{t, ts}), Wa.way(t, ts, c), h, u, b, Hs.deep(), d, hu, Th.turns.is(ts), Th.comes.fair(t, ts, c), turns.paged(ts, Th.comes.right(t, ts, c)), so, Th.turns.its(ts, h, d, Th.comes.right(t, ts, c)), on, few)

def turns.few(ts: Tn.Turns(Ob.Obj, Ob.Obj), r: Tn.Right(ts)) -> {N.fits(Nu.n27(), Lk.Linked.count(Tn.Turns.linked(ts))) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      Fi.fits.count(Tn.Turns.linked(Con{t, rest}), Th.right.fits(t, rest, r))

def num.nil(+deep: Nat, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body, +dp: Hs.Deep(deep), el: {Lk.Linked.empty() == l : Lk.Linked}) -> Right(deep, l, h, u, b):
  %el : Right(deep, _, h, u, b)
  Mb.empty.num(deep, h, u, b, dp)

# FACT
def turns.num(ts: Tn.Turns(Ob.Obj, Ob.Obj), +h: Nt.Home, +u: Nat, +b: Ob.Body, +d: Ol.Def(h), +hu: Ol.Fits(u), +r: Tn.Right(ts)) -> Right(Lk.Pages.depth(), Tn.Turns.linked(ts), h, u, b):
  match ts:
    case Nil{}:
      num.nil(Lk.Pages.depth(), Tn.Turns.linked(Nil{}), h, u, b, Hs.deep(), {==})
    case Con{+t, +rest}:
      turn.num(t, rest, Th.right.comes(t, rest, r), h, u, b, d, hu, turns.few(rest, Th.right.rest(t, rest, r)), turns.num(rest, h, u, b, d, hu, Th.right.rest(t, rest, r)), turns.few(Con{t, rest}, r))

def right.is(+deep: Nat, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body, n: Right(deep, l, h, u, b)) -> {Me.Num(Lk.Linked.members(l), h, u) == Mb.Number(Mb.Nums(deep, l, F.Fn(h, u, b))) : U32}:
  n

# FACT: so the linker's table and the places in the module agree
def number.is(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +b: Ob.Body, +d: Ol.Def(h), p: Sa.Paged(Lk.Pages.depth(), g, l), n: Right(Lk.Pages.depth(), l, h, u, b)) -> {Nb.Num.fn(l, h, u) == Sa.Where(l, F.Fn(h, u, b)) : U32}:
  +z = F.Fn(h, u, b)
  %Mb.num.of(h, l, u, d) : {_ == Sa.Where(l, z) : U32}
  Equal.trans(U32, Me.Num(Lk.Linked.members(l), h, u), Mb.Number(Mb.Nums(Lk.Pages.depth(), l, z)), Sa.Where(l, z), right.is(Lk.Pages.depth(), l, h, u, b, n),
    Mb.nums.where(l, z, Mb.def.not.rt(h, d), Pa.right.good(Lk.Pages.depth(), g, Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.pages(l), Sp.paged.right(Lk.Pages.depth(), g, l, p))))
