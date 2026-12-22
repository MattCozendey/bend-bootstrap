# Link: all parts of a program
# ============================
#
# The runtime, the pages, and the functions without a place: their numbers follow each
# other from 0 on, and what the linker says of them all is right. deep: how deep the tree
# of the pages is; g: the homes of the program l.

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/access.bend as A
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_nat.bend as T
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
      Equal.cong(Nat, Nat, n => 1n+n, L.Len(Lk.Funcs.slots(rest, r)), Nat.add(Ti.Fl(rest), L.Len(r)), slots.len(rest, r))

def slots.fill(fs: R.Fns(), +r: L.Ss()) -> {L.Fill(Lk.Funcs.slots(fs, r)) == Nat.add(Ti.Fl(fs), L.Fill(r)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, L.Fill(Lk.Funcs.slots(rest, r)), Nat.add(Ti.Fl(rest), L.Fill(r)), slots.fill(rest, r))

def free.len(n: Nat, +r: L.Ss()) -> {L.Len(Lk.Slots.free(n, r)) == Nat.add(n, L.Len(r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, m => 1n+m, L.Len(Lk.Slots.free(p, r)), Nat.add(p, L.Len(r)), free.len(p, r))

def free.fill(n: Nat, +r: L.Ss()) -> {L.Fill(Lk.Slots.free(n, r)) == L.Fill(r) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      free.fill(p, r)

def Own(+rt: Ob.Obj) -> R.Fns():
  Lk.Home.funcs(Nt.Home.rt{}, rt, Nil{})

def own.len(+rt: Ob.Obj) -> {Ti.Fl(Own(rt)) == Lk.Obj.count(rt) : Nat}:
  %Equal.sym(R.Fns(), Own(rt), F.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), F.home.funcs(Nt.Home.rt{}, rt, Nil{})) : {Ti.Fl(_) == Lk.Obj.count(rt) : Nat}
  Equal.trans(Nat, Ti.Fl(F.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{})), Nat.add(List.length(&2, Ob.Body, Lk.Obj.bodies(rt)), 0n), Lk.Obj.count(rt), Mn.fns.len(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}),
    Equal.trans(Nat, Nat.add(List.length(&2, Ob.Body, Lk.Obj.bodies(rt)), 0n), List.length(&2, Ob.Body, Lk.Obj.bodies(rt)), Lk.Obj.count(rt), K.add.zero(List.length(&2, Ob.Body, Lk.Obj.bodies(rt))), E.count.len(rt)))

# FACT
def runtime.len(+rt: Ob.Obj) -> {L.Len(Lk.Runtime.slots(rt)) == Lk.Runtime.end(rt) : Nat}:
  +n = Lk.Obj.count(rt)
  +m = Lk.Runtime.free(n)
  %Equal.sym(Nat, L.Len(Lk.Runtime.slots(rt)), Nat.add(Ti.Fl(Own(rt)), L.Len(Lk.Slots.free(m, Nil{}))), slots.len(Own(rt), Lk.Slots.free(m, Nil{}))) : {_ == Nat.add(n, m) : Nat}
  %Equal.sym(Nat, Ti.Fl(Own(rt)), n, own.len(rt)) : {Nat.add(_, L.Len(Lk.Slots.free(m, Nil{}))) == Nat.add(n, m) : Nat}
  %Equal.sym(Nat, L.Len(Lk.Slots.free(m, Nil{})), m, Equal.trans(Nat, L.Len(Lk.Slots.free(m, Nil{})), Nat.add(m, 0n), m, free.len(m, Nil{}), K.add.zero(m))) : {Nat.add(n, _) == Nat.add(n, m) : Nat}
  {==}

# FACT
def runtime.fill(+rt: Ob.Obj) -> {L.Fill(Lk.Runtime.slots(rt)) == Lk.Obj.count(rt) : Nat}:
  +m = Lk.Runtime.free(Lk.Obj.count(rt))
  Equal.trans(Nat, L.Fill(Lk.Runtime.slots(rt)), Nat.add(Ti.Fl(Own(rt)), L.Fill(Lk.Slots.free(m, Nil{}))), Lk.Obj.count(rt), slots.fill(Own(rt), Lk.Slots.free(m, Nil{})),
    (%Equal.sym(Nat, L.Fill(Lk.Slots.free(m, Nil{})), 0n, free.fill(m, Nil{})) : {Nat.add(Ti.Fl(Own(rt)), _) == Lk.Obj.count(rt) : Nat};
     Equal.trans(Nat, Nat.add(Ti.Fl(Own(rt)), 0n), Ti.Fl(Own(rt)), Lk.Obj.count(rt), K.add.zero(Ti.Fl(Own(rt))), own.len(rt))))

# One after the other
# -------------------

def min.small(n: Nat, z: Nat, h: {Nat.is_le(n, z) == True{} : Bool}) -> {Nat.min(n, z) == n : Nat}:
  match n z:
    case 0n _:
      {==}
    case 1n+m 0n:
      K.ff({0n == 1n+m : Nat}, h)
    case 1n+m 1n+y:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.min(m, y), m, min.small(m, y, h))

# there are places for all pages
def Fits(+deep: Nat, +l: Lk.Linked) -> Data:
  {Nat.is_le(Wide(l), R.Two(deep)) == True{} : Bool}

def num.is(+deep: Nat, +l: Lk.Linked, h: Fits(deep, l)) -> {Ti.Num(deep, Wide(l)) == Wide(l) : Nat}:
  min.small(Wide(l), R.Two(deep), h)

def at.zero(+r: Nat, +w: Nat) -> {P.At(r, w, 0n) == r : Nat}:
  %Equal.sym(Nat, Q.times2(w, 0n), 0n, Ti.times2.zero(w)) : {Nat.add(r, _) == r : Nat}
  K.add.zero(r)

def over.at(+l: Lk.Linked) -> {Lk.Layout.at(P.Lay(End(l), W(l)), Lk.Linked.width(l)) == L.U(P.At(End(l), W(l), Wide(l))) : U32}:
  %T.from.to(Lk.Linked.width(l)) : {Lk.Layout.at(P.Lay(End(l), W(l)), _) == L.U(P.At(End(l), W(l), Wide(l))) : U32}
  P.lay.at(End(l), W(l), Wide(l))

# FACT: the numbers of the parts follow each other from 0 on
def chain(+deep: Nat, +l: Lk.Linked, +dp: Hs.Deep(deep), g: Good(deep, l), +h: Fits(deep, l)) -> P.Chain(All(deep, l), 0n):
  ({==},
    (%Equal.sym(Nat, L.Len(Lk.Runtime.slots(Lk.Linked.runtime(l))), End(l), runtime.len(Lk.Linked.runtime(l))) : P.Chain(Tail(deep, l), _);
     (%at.zero(End(l), W(l)) : P.Chain(Tail(deep, l), _);
      Ti.chain(deep, Wide(l), 0n, End(l), W(l), deep, Lk.Linked.pages(l), [Lk.Linked.over(l)], R.le.pred(deep, 32n, Hs.deep.few(deep, dp)), g,
        ((%Equal.sym(Nat, Ti.Num(deep, Wide(l)), Wide(l), num.is(deep, l, h)) : {Lk.Layout.at(P.Lay(End(l), W(l)), Lk.Linked.width(l)) == L.U(P.At(End(l), W(l), _)) : U32}; over.at(l)), Unit{})))))

# How many there are
# ------------------

def fin.lt(b: Bool, c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(b, False{}, c)) == True{} : Bool}:
  match b c:
    case _ EQ{}:
      K.ff({Cmp.is_lt(Word.cmp.fin(b, False{}, EQ{})) == True{} : Bool}, h)
    case _ GT{}:
      K.ff({Cmp.is_lt(Word.cmp.fin(b, False{}, GT{})) == True{} : Bool}, h)
    case True{} LT{}:
      {==}
    case False{} LT{}:
      {==}

# what fits in w bits is less than 2^w
def fits.two(w: Nat, +n: Nat, +h: {N.fits(w, n) == True{} : Bool}) -> {Nat.is_lt(n, R.Two(w)) == True{} : Bool}:
  match w:
    case 0n:
      %K.eq.nat(0n, n, h) : {Nat.is_lt(_, R.Two(0n)) == True{} : Bool}
      {==}
    case 1n++p:
      +m = Q.half(n)
      +b = Q.odd(n)
      %Q.halves(n) : {Nat.is_lt(_, R.Two(1n+p)) == True{} : Bool}
      %Q.times2.out(p, 1n) : {Nat.is_lt(Q.bit(b, m), _) == True{} : Bool}
      %Q.cmp.bit(b, False{}, m, R.Two(p)) : {Cmp.is_lt(_) == True{} : Bool}
      fin.lt(b, Nat.cmp(m, R.Two(p)), fits.two(p, m, Q.fits.half(n, p, h)))

def few.at(+deep: Nat, +l: Lk.Linked, e: {21n == deep : Nat}, h: {N.fits(21n, Wide(l)) == True{} : Bool}) -> Fits(deep, l):
  K.lt.weak(Wide(l), R.Two(deep), fits.two(deep, Wide(l), (%e : {N.fits(_, Wide(l)) == True{} : Bool}; h)))

# FACT: a program that fits has few pages
def few(+l: Lk.Linked, h: {Lk.Linked.fits(l) == True{} : Bool}) -> Fits(Lk.Pages.depth(), l):
  few.at(Lk.Pages.depth(), l, {==}, Fi.fits.width(l, h))

def places.if(a: Bool, b: Bool, c: Bool, +n: U32) -> {Nat.is_le(1n+Lk.Form.places(Lk.Form.pick(a, b, c, n)), 32n) == True{} : Bool}:
  match a b c:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def places(+l: Lk.Linked) -> {Nat.is_le(1n+W(l), 32n) == True{} : Bool}:
  +n = U32.from_nat(Lk.Linked.count(l))
  places.if(U32.is_lt(n, 217), U32.is_lt(n, 433), U32.is_lt(n, 865), n)

def pages.len(+l: Lk.Linked) -> {Nat.mul(Wide(l), Lk.Pages.half(W(l))) == Q.times2(W(l), Wide(l)) : Nat}:
  Equal.trans(Nat, Nat.mul(Wide(l), Lk.Pages.half(W(l))), Nat.mul(Wide(l), R.Two(W(l))), Q.times2(W(l), Wide(l)),
    Equal.cong(Nat, Nat, n => Nat.mul(Wide(l), n), Lk.Pages.half(W(l)), R.Two(W(l)), R.half.two(W(l), places(l))), A.mul.times2(W(l), Wide(l)))

def Over(+l: Lk.Linked) -> L.Ss():
  Lk.Funcs.slots(Lk.Pages.over(Lk.Linked.pages(l), Nil{}), Nil{})

# FACT: how many numbers there are
def size(+deep: Nat, +l: Lk.Linked, +dp: Hs.Deep(deep), +g: Good(deep, l), +h: Fits(deep, l)) -> {Lk.Linked.size(l) == P.Total(All(deep, l)) : Nat}:
  +k = L.Len(Over(l))
  %Equal.sym(Nat, L.Len(Lk.Runtime.slots(Lk.Linked.runtime(l))), End(l), runtime.len(Lk.Linked.runtime(l))) : {Lk.Linked.size(l) == Nat.add(_, P.Total(Tail(deep, l))) : Nat}
  %Equal.sym(Nat, P.Total(Tail(deep, l)), Nat.add(Q.times2(W(l), Ti.Num(deep, Wide(l))), Nat.add(k, 0n)),
    Ti.total(deep, Wide(l), 0n, End(l), W(l), deep, Lk.Linked.pages(l), [Lk.Linked.over(l)], R.le.pred(deep, 32n, Hs.deep.few(deep, dp)), g)) : {Lk.Linked.size(l) == Nat.add(End(l), _) : Nat}
  %Equal.sym(Nat, Ti.Num(deep, Wide(l)), Wide(l), num.is(deep, l, h)) : {Lk.Linked.size(l) == Nat.add(End(l), Nat.add(Q.times2(W(l), _), Nat.add(k, 0n))) : Nat}
  %pages.len(l) : {Lk.Linked.size(l) == Nat.add(End(l), Nat.add(_, Nat.add(k, 0n))) : Nat}
  %Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : {Lk.Linked.size(l) == Nat.add(End(l), Nat.add(Nat.mul(Wide(l), Lk.Pages.half(W(l))), _)) : Nat}
  {==}

# Sums
# ----

def plus.core(a: Lk.Sum, b: Lk.Sum) -> {P.Plus(P.Core(a), b) == P.Plus(a, b) : Lk.Sum}:
  match a b:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

# FACT: the sum of the whole program, but for the names
def sum(+deep: Nat, +l: Lk.Linked, +g: Good(deep, l)) -> {P.Core(Lk.Total.sum(Lk.Linked.total(l))) == P.Sum(All(deep, l)) : Lk.Sum}:
  +a = Lk.Slots.sum(Lk.Runtime.slots(Lk.Linked.runtime(l)), 0)
  +b = Lk.Pages.sum(Lk.Linked.pages(l))
  +c = Lk.Part.sum(Lk.Linked.over(l))
  +y = P.Lay(End(l), W(l))
  %Equal.sym(Lk.Sum, P.Sum(Tail(deep, l)), P.Plus(P.Core(b), P.Plus(c, P.Zero())), Ti.sum(deep, Wide(l), 0n, y, deep, Lk.Linked.pages(l), [Lk.Linked.over(l)], g)) : {P.Core(Lk.Total.sum(Lk.Linked.total(l))) == P.Plus(a, _) : Lk.Sum}
  %Equal.sym(Lk.Sum, P.Plus(c, P.Zero()), P.Core(c), P.plus.zero(c)) : {P.Core(Lk.Total.sum(Lk.Linked.total(l))) == P.Plus(a, P.Plus(P.Core(b), _)) : Lk.Sum}
  %P.core.add(b, c) : {P.Core(Lk.Total.sum(Lk.Linked.total(l))) == P.Plus(a, _) : Lk.Sum}
  %plus.core(a, P.Core(Lk.Sum.add(b, c))) : {P.Core(Lk.Total.sum(Lk.Linked.total(l))) == _ : Lk.Sum}
  P.core.add(a, Lk.Sum.add(b, c))

# Functions
# ---------

def add.cancel(+k: Nat, +a: Nat, +b: Nat, h: {Nat.add(a, k) == Nat.add(b, k) : Nat}) -> {a == b : Nat}:
  Equal.trans(Nat, a, Nat.sub(Nat.add(k, a), k), b, Equal.sym(Nat, Nat.sub(Nat.add(k, a), k), a, K.sub.add(k, a)),
    Equal.trans(Nat, Nat.sub(Nat.add(k, a), k), Nat.sub(Nat.add(k, b), k), b,
      Equal.cong(Nat, Nat, x => Nat.sub(x, k), Nat.add(k, a), Nat.add(k, b), Equal.trans(Nat, Nat.add(k, a), Nat.add(a, k), Nat.add(k, b), K.add.comm(k, a), Equal.trans(Nat, Nat.add(a, k), Nat.add(b, k), Nat.add(k, b), h, K.add.comm(b, k)))),
      K.sub.add(k, b)))

def over.fill(+deep: Nat, +l: Lk.Linked, +g: Good(deep, l)) -> {P.Fill([Lk.Linked.over(l)]) == Ti.Fl(Ti.Plain(Lk.Linked.pages(l))) : Nat}:
  +os = Lk.Pages.over(Lk.Linked.pages(l), Nil{})
  +t = Ti.Plain(Lk.Linked.pages(l))
  Equal.trans(Nat, Nat.add(L.Fill(Over(l)), 0n), L.Fill(Over(l)), Ti.Fl(t), K.add.zero(L.Fill(Over(l))),
    Equal.trans(Nat, L.Fill(Over(l)), Nat.add(Ti.Fl(os), 0n), Ti.Fl(t), slots.fill(os, Nil{}),
      Equal.trans(Nat, Nat.add(Ti.Fl(os), 0n), Ti.Fl(os), Ti.Fl(t), K.add.zero(Ti.Fl(os)),
        Equal.cong(R.Fns(), Nat, x => Ti.Fl(x), os, t, Equal.trans(R.Fns(), os, Ti.Then(t, Nil{}), t, Ti.over(deep, Wide(l), 0n, P.Lay(End(l), W(l)), deep, Lk.Linked.pages(l), Nil{}, g), K.app.nil(Lk.Func, t))))))

# FACT: how many functions there are
def fill(+deep: Nat, +g: G.Reg(), +l: Lk.Linked, +gi: G.Is(g), +dp: Hs.Deep(deep), +ec: {Lk.Linked.count(l) == St.Count(g) : Nat}, +good: Good(deep, l), +s: St.Sound(deep, deep, g, Lk.Linked.width(l), 0n, Lk.Linked.pages(l)), +w: St.Whole(g, deep, Lk.Linked.width(l), Lk.Linked.pages(l))) ->
  {Lk.Linked.funcs(l) == P.Fill(All(deep, l)) : Nat}:
  +t = Lk.Linked.pages(l)
  +m = Ti.Fl(Ti.Plain(t))
  +rt = Lk.Linked.runtime(l)
  +o = [Lk.Linked.over(l)]
  %Equal.sym(Nat, L.Fill(Lk.Runtime.slots(rt)), Lk.Obj.count(rt), runtime.fill(rt)) : {Lk.Linked.funcs(l) == Nat.add(_, P.Fill(Tail(deep, l))) : Nat}
  %Equal.sym(Nat, P.Fill(Tail(deep, l)), St.Count(g), add.cancel(m, P.Fill(Tail(deep, l)), St.Count(g),
      Equal.trans(Nat, Nat.add(P.Fill(Tail(deep, l)), m), Nat.add(Ti.Fl(Ti.Flat(deep, t)), P.Fill(o)), Nat.add(St.Count(g), m), Ti.fill(deep, Wide(l), 0n, P.Lay(End(l), W(l)), deep, t, o, good),
        (%Equal.sym(Nat, Ti.Fl(Ti.Flat(deep, t)), St.Count(g), Mn.count(deep, g, Lk.Linked.width(l), t, gi, dp, s, w)) : {Nat.add(_, P.Fill(o)) == Nat.add(St.Count(g), m) : Nat};
         %Equal.sym(Nat, P.Fill(o), m, over.fill(deep, l, good)) : {Nat.add(St.Count(g), _) == Nat.add(St.Count(g), m) : Nat}; {==})))) :
    {Lk.Linked.funcs(l) == Nat.add(Lk.Obj.count(rt), _) : Nat}
  %ec : {Lk.Linked.funcs(l) == Nat.add(Lk.Obj.count(rt), _) : Nat}
  {==}

# Each function has the fields that its home gives it
# ---------------------------------------------------

def its.own(-deep: Nat, -g: G.Reg(), -b: U32, -p: Nat, -f: Lk.Func, h: St.Its(deep, g, b, p, f)) -> F.Own(f):
  (a, _) = h
  a

def fns.own(fs: R.Fns(), -deep: Nat, -g: G.Reg(), -b: U32, -p: Nat, h: S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f))) -> S.All(Lk.Func, fs, f => F.Own(f)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (a, r) = h
      (its.own(deep, g, b, p, f, a), fns.own(rest, deep, g, b, p, r))

def tree.own(d: Nat, t: Lk.Pages, +n: Nat, +a: Nat, +z: Nat, +y: Lk.Layout, +deep: Nat, +b: U32, -g: G.Reg(), good: R.Good(d, n, a, y, deep, t), sound: St.Sound(d, deep, g, b, z, t)) -> Kn.Tree.All(d, t, f => F.Own(f)):
  match d t:
    case 0n +t0:
      (_, h) = sound
      Kn.leaf.all(n, t0, U32.from_nat(a), y, deep, f => F.Own(f), good, fns.own(Lk.Pages.funcs(t0), deep, g, b, z, h))
    case 1n++e Lk.Pages.none{}:
      Unit{}
    case 1n++e Lk.Pages.page{+s, +q}:
      (e1, _) = good
      K.ft(Kn.Tree.All(1n+e, Lk.Pages.page{s, q}, f => F.Own(f)), Equal.cong(Lk.Pages, Bool, x => Kn.Pages.is_page(x), Lk.Pages.page{s, q}, Lk.Pages.none{}, e1))
    case 1n++e Lk.Pages.node{+s, +lo, +hi}:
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
    (%Equal.sym(R.Fns(), Own(rt), F.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), F.home.funcs(Nt.Home.rt{}, rt, Nil{})) : S.All(Lk.Func, _, f => F.Own(f)); home.own(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n)),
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
  +t = {tree.own(deep, Lk.Linked.pages(l), Wide(l), 0n, 0n, P.Lay(End(l), W(l)), deep, Lk.Linked.width(l), g, good, s) : Kn.Tree.All(deep, Lk.Linked.pages(l), f => F.Own(f))}
  each.of(All(deep, l), f => F.Own(f), (runtime.own(Lk.Linked.runtime(l)), Kn.parts.all(deep, Lk.Linked.pages(l), L.U(0n), P.Lay(End(l), W(l)), [Lk.Linked.over(l)], f => F.Own(f), t,
    (Kn.slots.all(Lk.Pages.over(Lk.Linked.pages(l), Nil{}), Nil{}, f => F.Own(f), Kn.over.all(deep, Lk.Linked.pages(l), Nil{}, f => F.Own(f), t, Unit{}), Unit{}), Unit{}))))
