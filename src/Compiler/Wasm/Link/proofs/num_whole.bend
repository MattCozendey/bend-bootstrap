# Link: all parts of a program
# ============================
#
# The runtime, the pages, and the functions without a place: their numbers follow each
# other from 0 on, and what the linker says of them all is right. deep: how deep the tree
# of the pages is; g: the homes of the program l.

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_first.bend as Fi
import ./num_sorted.bend as S
import ./num_tree.bend as R
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_state.bend as St
import ./num_cells.bend as C
import ./num_hash.bend as Hs
import ./num_long.bend as Lo
import ./num_bytes.bend as B
import ./num_slots.bend as L
import ./num_parts.bend as P
import ./num_tiles.bend as Ti
import ./num_many.bend as Mn
import ./num_known.bend as Kn
import ./num_module.bend as M
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/lin.bend as L1
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/limits.bend as Lim
import ./terms.bend as Te

# how many numbers the runtime has
def End(+l: Lk.Linked) -> Nat:
  Lk.Runtime.end(Lk.Linked.runtime(l))

# a page has 2^W numbers
def W(+l: Lk.Linked) -> Nat:
  Lk.Form.places(Lk.Linked.form(l))

# how many pages there are
def Wide(+l: Lk.Linked) -> Nat:
  U32.to_nat(Lk.Linked.width(l))

def Tail(+deep: Nat, +l: Lk.Linked) -> P.Ps():
  P.Of(deep, Lk.Linked.pages(l), 0n, P.Lay(End(l), W(l)), [Lk.Linked.over(l)])

def All(+deep: Nat, +l: Lk.Linked) -> P.Ps():
  Con{Lk.Linked.first(l), Tail(deep, l)}

def Good(+deep: Nat, +l: Lk.Linked) -> Data:
  R.Good(deep, Wide(l), 0n, P.Lay(End(l), W(l)), deep, Lk.Linked.pages(l))

# The runtime
# -----------

def slots.len(fs: R.Fns(), +r: L.Ss()) -> {L.Len(Lk.Funcs.slots(fs, r)) == Nat.add(Ti.Fl(fs), L.Len(r)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %slots.len(rest, r) : {1n+L.Len(Lk.Funcs.slots(rest, r)) == 1n+_ : Nat}
      {==}

def slots.fill(fs: R.Fns(), +r: L.Ss()) -> {L.Fill(Lk.Funcs.slots(fs, r)) == Nat.add(Ti.Fl(fs), L.Fill(r)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %slots.fill(rest, r) : {1n+L.Fill(Lk.Funcs.slots(rest, r)) == 1n+_ : Nat}
      {==}

def free.len(n: Nat, +r: L.Ss()) -> {L.Len(Lk.Slots.free(n, r)) == Nat.add(n, L.Len(r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %free.len(p, r) : {1n+L.Len(Lk.Slots.free(p, r)) == 1n+_ : Nat}
      {==}

def free.fill(n: Nat, +r: L.Ss()) -> {L.Fill(Lk.Slots.free(n, r)) == L.Fill(r) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      free.fill(p, r)

def Own(+rt: Ob.Obj) -> R.Fns():
  Lk.Home.funcs(Nt.Home.rt{}, rt, Nil{})

def own.len(+rt: Ob.Obj) -> {Ti.Fl(Own(rt)) == Lk.Obj.count(rt) : Nat}:
  %Equal.sym(R.Fns(), Own(rt), F.of.bodies(rt), F.home.funcs(Nt.Home.rt{}, rt, Nil{})) : {Ti.Fl(_) == Lk.Obj.count(rt) : Nat}
  %E.count.len(rt) : {Ti.Fl(F.of.bodies(rt)) == _ : Nat}
  %K.add.zero(List.length(&2, Ob.Body, Lk.Obj.bodies(rt))) : {Ti.Fl(F.of.bodies(rt)) == _ : Nat}
  Mn.fns.len(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{})

# FACT
def runtime.len(+rt: Ob.Obj) -> {L.Len(Lk.Runtime.slots(rt)) == Lk.Runtime.end(rt) : Nat}:
  +n = Lk.Obj.count(rt)
  +m = Lk.Runtime.free(n)
  +t1 = Lk.Slots.free(m, Nil{})
  %Equal.sym(Nat, L.Len(Lk.Runtime.slots(rt)), Nat.add(Ti.Fl(Own(rt)), L.Len(t1)), slots.len(Own(rt), t1)) : {_ == Nat.add(n, m) : Nat}
  %Equal.sym(Nat, Ti.Fl(Own(rt)), n, own.len(rt)) : {Nat.add(_, L.Len(t1)) == Nat.add(n, m) : Nat}
  %Equal.sym(Nat, L.Len(t1), m, (%K.add.zero(m) : {L.Len(t1) == _ : Nat}; free.len(m, Nil{}))) : {Nat.add(n, _) == Nat.add(n, m) : Nat}
  {==}

# One after the other
# -------------------

# there are places for all pages
def Fits(+deep: Nat, +l: Lk.Linked) -> Data:
  K.Yes(Nat.is_le(Wide(l), R.Two(deep)))

def num.is(+deep: Nat, +l: Lk.Linked, h: Fits(deep, l)) -> {Ti.Num(deep, Wide(l)) == Wide(l) : Nat}:
  A1.min.is(Wide(l), R.Two(deep), h)

# FACT: the numbers of the parts follow each other from 0 on
def chain(+deep: Nat, +l: Lk.Linked, +dp: Hs.Deep(deep), g: Good(deep, l), +h: Fits(deep, l)) -> P.Chain(All(deep, l), 0n):
  ({==},
    (%Equal.sym(Nat, L.Len(Te.slots.runtime(l)), End(l), runtime.len(Lk.Linked.runtime(l))) : P.Chain(Tail(deep, l), _);
     (%{(%Equal.sym(Nat, Q.times2(W(l), 0n), 0n, Dou.times2.zero(W(l))) : {Nat.add(End(l), _) == End(l) : Nat}; K.add.zero(End(l))) : {P.At(End(l), W(l), 0n) == End(l) : Nat}} : P.Chain(Tail(deep, l), _);
      Ti.chain(deep, Wide(l), 0n, End(l), W(l), deep, Lk.Linked.pages(l), [Lk.Linked.over(l)], K.le.pred(deep, 32n, Hs.deep.few(deep, dp)), g,
        ((%Equal.sym(Nat, Ti.Num(deep, Wide(l)), Wide(l), num.is(deep, l, h)) : {Lk.Layout.at(P.Lay(End(l), W(l)), Lk.Linked.width(l)) == Su.U(P.At(End(l), W(l), _)) : U32}; (%U3.back(Lk.Linked.width(l)) : {Lk.Layout.at(P.Lay(End(l), W(l)), _) == Su.U(P.At(End(l), W(l), Wide(l))) : U32}; P.lay.at(End(l), W(l), Wide(l)))), Unit{})))))

# How many there are
# ------------------

def fin.lt(b: Bool, c: Cmp, h: K.Yes(Cmp.is_lt(c))) -> K.Yes(Cmp.is_lt(Word.cmp.fin(b, False{}, c))):
  match b c:
    case _ EQ{}:
      K.ff(K.Yes(Cmp.is_lt(Word.cmp.fin(b, False{}, c))), h)
    case _ GT{}:
      K.ff(K.Yes(Cmp.is_lt(Word.cmp.fin(b, False{}, c))), h)
    case True{} LT{}:
      {==}
    case False{} LT{}:
      {==}

# what fits in w bits is less than 2^w
def fits.two(w: Nat, +n: Nat, +h: K.Yes(N.fits(w, n))) -> K.Yes(Nat.is_lt(n, R.Two(w))):
  match w:
    case 0n:
      %K.eq.nat(0n, n, h) : K.Yes(Nat.is_lt(_, R.Two(0n)))
      {==}
    case 1n++p:
      +m = Q.half(n)
      +b = Q.odd(n)
      %Q.halves(n) : K.Yes(Nat.is_lt(_, R.Two(1n+p)))
      %Q.times2.out(p, 1n) : K.Yes(Nat.is_lt(Q.bit(b, m), _))
      %Q.cmp.bit(b, False{}, m, R.Two(p)) : K.Yes(Cmp.is_lt(_))
      fin.lt(b, Nat.cmp(m, R.Two(p)), fits.two(p, m, Q.fits.half(n, p, h)))

def few.at(+deep: Nat, +l: Lk.Linked, e: {21n == deep : Nat}, h: K.Yes(N.fits(21n, Wide(l)))) -> Fits(deep, l):
  K.lt.weak(Wide(l), R.Two(deep), fits.two(deep, Wide(l), (%e : K.Yes(N.fits(_, Wide(l))); h)))

# FACT: a program that fits has few pages
def few(+l: Lk.Linked, h: K.Yes(Lk.Linked.fits(l))) -> Fits(Lk.Pages.depth(), l):
  few.at(Lk.Pages.depth(), l, {==}, Fi.fits.width(l, h))

def pages.len(+l: Lk.Linked) -> {Nat.mul(Wide(l), Lk.Pages.half(W(l))) == Q.times2(W(l), Wide(l)) : Nat}:
  %Dou.mul.times2(W(l), Wide(l)) : {Nat.mul(Wide(l), Lk.Pages.half(W(l))) == _ : Nat}
  %R.half.two(W(l), (+n2 = U32.from_nat(Lk.Linked.count(l)); By.bool(U32.is_zero(U32.shrn(n2, 21n)), b => K.Yes(Nat.is_le(1n+Lk.Form.places(Lk.Form.pick(b, n2)), 32n)), {==}, {==}))) : {Nat.mul(Wide(l), Lk.Pages.half(W(l))) == Nat.mul(Wide(l), _) : Nat}
  {==}

def Over(+l: Lk.Linked) -> L.Ss():
  Lk.Funcs.slots(Lk.Pages.over(Lk.Linked.pages(l), Nil{}), Nil{})

# FACT: how many numbers there are
def size(+deep: Nat, +l: Lk.Linked, +dp: Hs.Deep(deep), +g: Good(deep, l), +h: Fits(deep, l)) -> {Lk.Linked.size(l) == P.Total(All(deep, l)) : Nat}:
  +k = L.Len(Over(l))
  %Equal.sym(Nat, L.Len(Te.slots.runtime(l)), End(l), runtime.len(Lk.Linked.runtime(l))) : {Lk.Linked.size(l) == Nat.add(_, P.Total(Tail(deep, l))) : Nat}
  %Equal.sym(Nat, P.Total(Tail(deep, l)), Nat.add(Q.times2(W(l), Ti.Num(deep, Wide(l))), Nat.add(k, 0n)),
    Ti.total(deep, Wide(l), 0n, End(l), W(l), deep, Lk.Linked.pages(l), [Lk.Linked.over(l)], K.le.pred(deep, 32n, Hs.deep.few(deep, dp)), g)) : {Lk.Linked.size(l) == Nat.add(End(l), _) : Nat}
  %Equal.sym(Nat, Ti.Num(deep, Wide(l)), Wide(l), num.is(deep, l, h)) : {Lk.Linked.size(l) == Nat.add(End(l), Nat.add(Q.times2(W(l), _), Nat.add(k, 0n))) : Nat}
  %pages.len(l) : {Lk.Linked.size(l) == Nat.add(End(l), Nat.add(_, Nat.add(k, 0n))) : Nat}
  %Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : {Lk.Linked.size(l) == Nat.add(End(l), Nat.add(Nat.mul(Wide(l), Lk.Pages.half(W(l))), _)) : Nat}
  {==}

# FACT: the sum of the whole program, but for the names
def sum(+deep: Nat, +l: Lk.Linked, +g: Good(deep, l)) -> {P.Core.sum(l) == P.Sum(All(deep, l)) : Lk.Sum}:
  +a = Lk.Slots.sum(Te.slots.runtime(l), 0)
  +b = Lk.Pages.sum(Lk.Linked.pages(l))
  +c = Lk.Part.sum(Lk.Linked.over(l))
  +y = P.Lay(End(l), W(l))
  %Equal.sym(Lk.Sum, P.Sum(Tail(deep, l)), P.Plus(P.Core(b), P.Plus(c, P.Zero())), Ti.sum(deep, Wide(l), 0n, y, deep, Lk.Linked.pages(l), [Lk.Linked.over(l)], g)) : {P.Core.sum(l) == P.Plus(a, _) : Lk.Sum}
  %Equal.sym(Lk.Sum, P.Plus(c, P.Zero()), P.Core(c), P.plus.zero(c)) : {P.Core.sum(l) == P.Plus(a, P.Plus(P.Core(b), _)) : Lk.Sum}
  %P.core.add(b, c) : {P.Core.sum(l) == P.Plus(a, _) : Lk.Sum}
  %{\{Lk.Sum: _ => _ => _ => _ => _ => _ => _ => \{Lk.Sum: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}} : @a2: Lk.Sum -> @b2: Lk.Sum -> {P.Plus(P.Core(a2), b2) == P.Plus(a2, b2) : Lk.Sum}}(a, P.Core(Lk.Sum.add(b, c))) : {P.Core.sum(l) == _ : Lk.Sum}
  P.core.add(a, Lk.Sum.add(b, c))
# Functions
# ---------


def fns.own(fs: R.Fns(), -deep: Nat, -g: G.Reg(), -b: U32, -p: Nat, h: S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f))) -> S.All(Lk.Func, fs, f => F.Own(f)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (a, r) = h
      ({\{Tuple: a2 => _ => a2; \{}} : @h2: St.Its(deep, g, b, p, f) -> F.Own(f)}(a), fns.own(rest, deep, g, b, p, r))

def tree.own(d: Nat, t: Lk.Pages, +n: Nat, +a: Nat, +z: Nat, +y: Lk.Layout, +deep: Nat, +b: U32, -g: G.Reg(), good: R.Good(d, n, a, y, deep, t), sound: St.Sound(d, deep, g, b, z, t)) -> Kn.Tree.All(d, t, f => F.Own(f)):
  match d t:
    case 0n +t0:
      (_, h) = sound
      Kn.leaf.all(n, t0, U32.from_nat(a), y, deep, f => F.Own(f), good, fns.own(Lk.Pages.funcs(t0), deep, g, b, z, h))
    case 1n++e Lk.Pages.none{}:
      Unit{}
    case 1n++e Lk.Pages.page{+s, +q}:
      (e1, _) = good
      K.ft(Kn.Tree.All(1n+e, t, f => F.Own(f)), (%e1 : {Kn.Pages.is_page(t) == Kn.Pages.is_page(_) : Bool}; {==}))
    case 1n++e Lk.Pages.node{_, +lo, +hi}:
      (_, (gl, gh)) = good
      (sl, sh) = sound
      (tree.own(e, lo, n, a, z, y, deep, b, g, gl, sl), tree.own(e, hi, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), Nat.add(z, R.Two(e)), y, deep, b, g, gh, sh))

def home.own(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat) -> S.All(Lk.Func, F.Fns.of(bs, h, n, Nil{}), f => F.Own(f)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      (F.own(h, n, b), home.own(rest, h, 1n+n))

def runtime.own(+rt: Ob.Obj) -> C.Slots.All(Lk.Runtime.slots(rt), f => F.Own(f)):
  Kn.slots.all(Own(rt), Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{}), f => F.Own(f),
    (%Equal.sym(R.Fns(), Own(rt), F.of.bodies(rt), F.home.funcs(Nt.Home.rt{}, rt, Nil{})) : S.All(Lk.Func, _, f => F.Own(f)); home.own(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n)),
    Kn.free.all(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{}, f => F.Own(f), Unit{}))

def each.of(ps: P.Ps(), -p: Lk.Func -> Data, h: Kn.Parts.All(ps, p)) -> P.Each(ps, ss => C.Slots.All(ss, p)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Lk.Part{_, _, _}, +rest}:
      (a, b) = h
      (a, each.of(rest, p, b))

# FACT
def owned(+deep: Nat, -g: G.Reg(), +l: Lk.Linked, good: Good(deep, l), s: St.Sound(deep, deep, g, Lk.Linked.width(l), 0n, Lk.Linked.pages(l))) -> P.Owned(All(deep, l)):
  +t1 = Lk.Linked.pages(l)
  +t = {tree.own(deep, t1, Wide(l), 0n, 0n, P.Lay(End(l), W(l)), deep, Lk.Linked.width(l), g, good, s) : Kn.Tree.All(deep, t1, f => F.Own(f))}
  each.of(All(deep, l), f => F.Own(f), (runtime.own(Lk.Linked.runtime(l)), Kn.parts.all(deep, t1, Su.U(0n), P.Lay(End(l), W(l)), [Lk.Linked.over(l)], f => F.Own(f), t,
    (Kn.slots.all(Lk.Pages.over(t1, Nil{}), Nil{}, f => F.Own(f), Kn.over.all(deep, t1, Nil{}, f => F.Own(f), t, Unit{}), Unit{}), Unit{}))))

# Names
# -----

def Ns(+deep: Nat, +l: Lk.Linked) -> L.Ns():
  Nb.Parts.slots(All(deep, l))

# FACT: the names of the whole program
def names.if(full: Bool, +deep: Nat, +l: Lk.Linked, +c: P.Chain(All(deep, l), 0n), o: P.Owned(All(deep, l))) -> {Lk.Parts.names(All(deep, l), Lk.Naming.if(full, Lk.Linked.members(l)), Nil{}) == Nb.Slots.named.if(full, Ns(deep, l), l) : B.Bs()}:
  match full:
    case True{}:
      %K.app.nil(Word(8n), Nb.Slots.names(Ns(deep, l), 0)) : {Lk.Parts.names(All(deep, l), Lk.Naming.full{}, Nil{}) == _ : B.Bs()}
      P.names(All(deep, l), 0n, Nil{}, c, o)
    case False{}:
      %K.app.nil(Word(8n), Nb.Slots.short(Ns(deep, l), 0, l)) : {Lk.Parts.names(All(deep, l), Lk.Naming.short{Lk.Linked.members(l)}, Nil{}) == _ : B.Bs()}
      P.short(All(deep, l), 0n, l, Nil{}, c, o)

def rt.size(ss: L.Ss(), +i: U32, +ms: Lk.Homes<Lk.Member>, h: C.Slots.All(ss, f => {F.H(f) == Nt.Home.rt{} : Nt.Home})) -> {Lk.Slots.short.size(ss, i, ms) == L.Exact(ss, i) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, b) = h
      rt.size(rest, U32.inc(i), ms, b)
    case Con{Lk.Slot.fn{Lk.Func{_, +j, +u, +a, _, +m, _, _}}, +rest}:
      (e, b) = h
      -t2 = Nat.add(Lk.Uleb.room(i), Lk.Sized.room(m))
      -t1 = Nat.add(Nat.add(Lk.Uleb.room(i), Lk.Short.size(Lk.Short.digits(j, u, a, ms), m)), Lk.Slots.short.size(rest, U32.inc(i), ms))
      %rt.size(rest, U32.inc(i), ms, b) : {t1 == Nat.add(t2, _) : Nat}
      %{\{Nt.Home.rt: \{Zero: e2 => {==}; \{Succ: _ => e2 => {==}; \{}}}; \{Nt.Home.def: +s => +k => v => e2 => K.ff({Nat.add(Lk.Uleb.room(i), Lk.Short.size(Lk.Short.digits(Nt.Home.def{s, k}, v, a, ms), m)) == t2 : Nat}, (%e2 : {Bool.not(E.Def.is(Nt.Home.def{s, k})) == Bool.not(E.Def.is(_)) : Bool}; {==})); \{}}} : @h2: Nt.Home -> @u2: Nat -> @e2: {h2 == Nt.Home.rt{} : Nt.Home} -> {Nat.add(Lk.Uleb.room(i), Lk.Short.size(Lk.Short.digits(h2, u2, a, ms), m)) == t2 : Nat}}(j, u, e) : {t1 == Nat.add(_, Lk.Slots.short.size(rest, U32.inc(i), ms)) : Nat}
      {==}

def home.is(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat) -> S.All(Lk.Func, F.Fns.of(bs, h, n, Nil{}), f => {F.H(f) == h : Nt.Home}):
  match bs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      ({==}, home.is(rest, h, 1n+n))

def runtime.home(+rt: Ob.Obj) -> C.Slots.All(Lk.Runtime.slots(rt), f => {F.H(f) == Nt.Home.rt{} : Nt.Home}):
  Kn.slots.all(Own(rt), Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{}), f => {F.H(f) == Nt.Home.rt{} : Nt.Home},
    (%Equal.sym(R.Fns(), Own(rt), F.of.bodies(rt), F.home.funcs(Nt.Home.rt{}, rt, Nil{})) : S.All(Lk.Func, _, f => {F.H(f) == Nt.Home.rt{} : Nt.Home}); home.is(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n)),
    Kn.free.all(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{}, f => {F.H(f) == Nt.Home.rt{} : Nt.Home}, Unit{}))

# FACT: up to 2^26, the sum of the homes has the size of their full names
def long.defs(+deep: Nat, +l: Lk.Linked, +g: Good(deep, l)) -> {Ti.Long(Lk.Linked.defs(l)) == Lk.Long.of(P.Exact(Tail(deep, l))) : U32}:
  -t1 = Ti.Long(Lk.Linked.defs(l))
  +t = Lk.Linked.pages(l)
  +y = P.Lay(End(l), W(l))
  +i = Lk.Layout.at(Lk.Linked.layout(l), Lk.Linked.width(l))
  +u = P.Exact(P.Of(deep, t, 0n, y, Nil{}))
  +v = L.Exact(Over(l), i)
  %Equal.sym(Nat, P.Exact(Tail(deep, l)), Nat.add(u, Nat.add(v, 0n)), Ti.exact(deep, Wide(l), 0n, y, deep, t, [Lk.Linked.over(l)], g)) : {t1 == Lk.Long.of(_) : U32}
  %Equal.sym(Nat, Nat.add(v, 0n), v, K.add.zero(v)) : {t1 == Lk.Long.of(Nat.add(u, _)) : U32}
  %Lo.add(u, v) : {t1 == _ : U32}
  %Ti.long(deep, Wide(l), 0n, y, deep, t, g) : {t1 == Lk.Long.add(_, Lk.Long.of(v)) : U32}
  %L.names.long(Over(l), i) : {t1 == Lk.Long.add(Ti.Long(Lk.Pages.sum(t)), _) : U32}
  Ti.long.add(Lk.Pages.sum(t), Lk.Part.sum(Lk.Linked.over(l)))

def sum.names(s: Lk.Sum, +l: Lk.Linked) -> {Lk.Sum.names(True{}, s, l) == U32.to_nat(Ti.Long(s)) : Nat}:
  match s:
    case Lk.Sum{_, _, _, _, _, _, _}:
      {==}

def full.few(s: Lk.Sum, h: K.Yes(Lk.Sum.is_full(s))) -> K.Yes(U32.is_lt(Ti.Long(s), 67108864)):
  match s:
    case Lk.Sum{+z, _, _, +m, _, _, _}:
      K.and.l(U32.is_lt(m, 67108864), U32.is_le(U32.shrn(m, 3n), U32.add(131072, U32.from_nat(z))), h)

# FACT: the linker knows how many bytes all names have
def names.size(full: Bool, +deep: Nat, +l: Lk.Linked, +c: P.Chain(All(deep, l), 0n), o: P.Owned(All(deep, l)), +g: Good(deep, l), +e: {Lk.Sum.is_full(Lk.Linked.defs(l)) == full : Bool}, +tl: {Lk.Linked.tail(l) == Tail(deep, l) : P.Ps()}) ->
  {Nat.add(Lk.Slots.short.size(Te.slots.runtime(l), 0, Lk.Linked.members(l)), Lk.Sum.names(full, Lk.Linked.defs(l), l)) == Sd.Name.len(Nb.Slots.named.if(full, Ns(deep, l), l)) : Nat}:
  match full:
    case True{}:
      +t1 = Lk.Linked.defs(l)
      +ss = Te.slots.runtime(l)
      +ms = Lk.Linked.members(l)
      +n = P.Exact(Tail(deep, l))
      %Equal.sym(Nat, Sd.Name.len(Nb.Slots.names(Ns(deep, l), Su.U(0n))), P.Exact(All(deep, l)), P.names.size(All(deep, l), 0n, c, o)) : {Nat.add(Lk.Slots.short.size(ss, 0, ms), Lk.Sum.names(full, t1, l)) == _ : Nat}
      %Equal.sym(Nat, Lk.Slots.short.size(ss, 0, ms), L.Exact(ss, 0), rt.size(ss, 0, ms, runtime.home(Lk.Linked.runtime(l)))) : {Nat.add(_, Lk.Sum.names(full, t1, l)) == Nat.add(L.Exact(ss, 0), n) : Nat}
      %Equal.sym(Nat, Lk.Sum.names(full, t1, l), n,
        Equal.trans(Nat, Lk.Sum.names(full, t1, l), U32.to_nat(Ti.Long(t1)), n, sum.names(t1, l),
          (%Equal.sym(U32, Ti.Long(t1), Lk.Long.of(n), long.defs(deep, l, g)) : {U32.to_nat(_) == n : Nat};
           By.bool.of(Lo.Few(n), b => {U32.to_nat(Lk.Long.of(n)) == n : Nat}, +hb => (%Equal.sym(U32, Lk.Long.of(n), Su.U(n), Lo.few(n, hb)) : {U32.to_nat(_) == n : Nat}; U3.to.from(n, Lim.fits(n, Lo.fits.few(n, hb)))), hb => K.ff({U32.to_nat(Lk.Long.of(n)) == n : Nat}, (%Lo.many(n, hb) : K.Yes(U32.is_lt(_, 67108864)); (%long.defs(deep, l, g) : {U32.is_lt(_, 67108864) == full : Bool}; full.few(t1, e)))))))) : {Nat.add(L.Exact(ss, 0), _) == Nat.add(L.Exact(ss, 0), n) : Nat}
      {==}
    case False{}:
      +ss = Te.slots.runtime(l)
      +ms = Lk.Linked.members(l)
      %Equal.sym(Nat, Sd.Name.len(Nb.Slots.short(Ns(deep, l), Su.U(0n), l)), Lk.Parts.short.size(All(deep, l), ms), P.short.size(All(deep, l), 0n, l, c, o)) : {Nat.add(Lk.Slots.short.size(ss, 0, ms), Lk.Sum.names(full, Lk.Linked.defs(l), l)) == _ : Nat}
      %Equal.sym(P.Ps(), Lk.Linked.tail(l), Tail(deep, l), tl) : {Nat.add(Lk.Slots.short.size(ss, 0, ms), Lk.Parts.short.size(_, ms)) == Nat.add(Lk.Slots.short.size(ss, 0, ms), Lk.Parts.short.size(Tail(deep, l), ms)) : Nat}
      {==}

# The module
# ----------

# what the linker says of the parts: all that their module needs
def Facts(+deep: Nat, +g: G.Reg(), +l: Lk.Linked) -> Data:
  K.P2(P.Chain(All(deep, l), 0n), K.P2(P.Owned(All(deep, l)), K.P2({P.Core.sum(l) == P.Sizes(Ns(deep, l), P.Total(All(deep, l)), 0n) : Lk.Sum},
    K.P2({Lk.Linked.size(l) == P.Total(All(deep, l)) : Nat}, K.P2({Lk.Linked.funcs(l) == P.Fill(All(deep, l)) : Nat},
      {M.Names(Lk.Linked.total(l)) == Sd.Name.len(Nb.Slots.named(Ns(deep, l), l)) : Nat})))))

# the fact three times. The list is a variable here: where it has a first part the type of the fact
# has a lambda in it that the Lean kernel gives no type, so no + parameter has that type
def owned.more(+ps: P.Ps(), +o: P.Owned(ps)) -> K.P2(P.Owned(ps), K.P2(P.Owned(ps), P.Owned(ps))):
  (o, (o, o))

def facts.go(+deep: Nat, +g: G.Reg(), +l: Lk.Linked, +gi: G.Is(g), +dp: Hs.Deep(deep), +h: Fits(deep, l), +tl: {Lk.Linked.tail(l) == Tail(deep, l) : P.Ps()},
  +ec: {Lk.Linked.count(l) == St.Count(g) : Nat}, +good: Good(deep, l), +s: St.Sound(deep, deep, g, Lk.Linked.width(l), 0n, Lk.Linked.pages(l)), +w: St.Whole(g, deep, Lk.Linked.width(l), Lk.Linked.pages(l)), oo: K.P2(P.Owned(All(deep, l)), K.P2(P.Owned(All(deep, l)), P.Owned(All(deep, l))))) -> Facts(deep, g, l):
  (o1, o4) = oo
  (o2, o3) = o4
  +t3 = Lk.Linked.pages(l)
  -t2 = Nat.add(L.Fill(Over(l)), 0n)
  +c = chain(deep, l, dp, good, h)
  (c, (o1, (Equal.trans(Lk.Sum, P.Core.sum(l), P.Sum(All(deep, l)), P.Sizes(Ns(deep, l), P.Total(All(deep, l)), 0n), sum(deep, l, good), P.sizes(All(deep, l), 0n, c, o2)),
    (size(deep, l, dp, good, h), ((+t = t3; +t1 = Ti.Flat(deep, t); +m = Ti.Fl(Ti.Plain(t)); -t5 = Nat.add(St.Count(g), m); +rt = Lk.Linked.runtime(l); +o = {[Lk.Linked.over(l)] : P.Ps()}; %Equal.sym(Nat, L.Fill(Lk.Runtime.slots(rt)), Lk.Obj.count(rt), (+m = Lk.Runtime.free(Lk.Obj.count(rt)); +t4 = Lk.Slots.free(m, Nil{}); Equal.trans(Nat, L.Fill(Lk.Runtime.slots(rt)), Nat.add(Ti.Fl(Own(rt)), L.Fill(t4)), Lk.Obj.count(rt), slots.fill(Own(rt), t4), (%Equal.sym(Nat, L.Fill(t4), 0n, free.fill(m, Nil{})) : {Nat.add(Ti.Fl(Own(rt)), _) == Lk.Obj.count(rt) : Nat}; (%own.len(rt) : {Nat.add(Ti.Fl(Own(rt)), 0n) == _ : Nat}; K.add.zero(Ti.Fl(Own(rt)))))))) : {Lk.Linked.funcs(l) == Nat.add(_, P.Fill(Tail(deep, l))) : Nat}; %Equal.sym(Nat, P.Fill(Tail(deep, l)), St.Count(g), L1.cancel(m, P.Fill(Tail(deep, l)), St.Count(g), Equal.trans(Nat, Nat.add(P.Fill(Tail(deep, l)), m), Nat.add(Ti.Fl(t1), P.Fill(o)), t5, Ti.fill(deep, Wide(l), 0n, P.Lay(End(l), W(l)), deep, t, o, good), (%Equal.sym(Nat, Ti.Fl(t1), St.Count(g), (%Mn.funcs.len(g) : {Mn.Len(t1) == _ : Nat}; Mn.perm(t1, Mn.Funcs(g), Mn.once.all(t1, deep, g, Lk.Linked.width(l), t, gi, dp, s, w, Mn.flat.now(deep, deep, g, Lk.Linked.width(l), 0n, t, s)), Mn.once.all(Mn.Funcs(g), deep, g, Lk.Linked.width(l), t, gi, dp, s, w, Mn.all.now(g, gi))))) : {Nat.add(_, P.Fill(o)) == t5 : Nat}; %Equal.sym(Nat, P.Fill(o), m, (+os = Lk.Pages.over(t3, Nil{}); +t = Ti.Plain(t3); %Equal.trans(R.Fns(), os, Ti.Then(t, Nil{}), t, Ti.over(deep, Wide(l), 0n, P.Lay(End(l), W(l)), deep, t3, Nil{}, good), K.app.nil(Lk.Func, t)) : {t2 == Ti.Fl(_) : Nat}; %K.add.zero(Ti.Fl(os)) : {t2 == _ : Nat}; %slots.fill(os, Nil{}) : {t2 == _ : Nat}; K.add.zero(L.Fill(Over(l))))) : {Nat.add(St.Count(g), _) == t5 : Nat}; {==})))) : {Lk.Linked.funcs(l) == Nat.add(Lk.Obj.count(rt), _) : Nat}; %ec : {Lk.Linked.funcs(l) == Nat.add(Lk.Obj.count(rt), _) : Nat}; {==}), names.size(Lk.Linked.is_full(l), deep, l, c, o3, good, {==}, tl))))))

def facts.of(+deep: Nat, +g: G.Reg(), +l: Lk.Linked, +gi: G.Is(g), +dp: Hs.Deep(deep), +h: Fits(deep, l), +tl: {Lk.Linked.tail(l) == Tail(deep, l) : P.Ps()},
  +ec: {Lk.Linked.count(l) == St.Count(g) : Nat}, +good: Good(deep, l), +s: St.Sound(deep, deep, g, Lk.Linked.width(l), 0n, Lk.Linked.pages(l)), +w: St.Whole(g, deep, Lk.Linked.width(l), Lk.Linked.pages(l))) -> Facts(deep, g, l):
  facts.go(deep, g, l, gi, dp, h, tl, ec, good, s, w, owned.more(All(deep, l), owned(deep, g, l, good, s)))

# FACT
def facts(+deep: Nat, +g: G.Reg(), +l: Lk.Linked, +gi: G.Is(g), +dp: Hs.Deep(deep), +h: Fits(deep, l), +tl: {Lk.Linked.tail(l) == Tail(deep, l) : P.Ps()}, p: St.Paged(deep, g, l)) -> Facts(deep, g, l):
  (ec, q) = p
  (good, r) = q
  (s, w) = r
  facts.of(deep, g, l, gi, dp, h, tl, ec, good, s, w)
