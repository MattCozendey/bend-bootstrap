# Link: the places of one page
# ============================
#
# A function that gets a place takes one free slot, and no other slot changes (Into). So
# each function of a page is once in its slots or once among those without a place, and
# nothing else is there.

import Base
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ./num_order.bend as O
import ./num_sorted.bend as S
import ./num_func.bend as F
import ./num_state.bend as St
import ./num_tree.bend as R

def Slots() -> Data:
  List<&2, Lk.Slot>

def Fns() -> Data:
  List<&2, Lk.Func>

# One place more
# --------------

# ys is xs with f in one of its free slots
def Into(-f: Lk.Func, xs: Slots(), ys: Slots()) -> Data:
  match xs ys:
    case Con{+x, +xr} Con{+y, +yr}:
      Either<&2, &2, K.P2({x == y : Lk.Slot}, Into(f, xr, yr)), K.P2({x == Lk.Slot.free{} : Lk.Slot}, K.P2({y == Lk.Slot.fn{f} : Lk.Slot}, {xr == yr : Slots()}))>
    case _ _:
      Empty

# the same slots before
def into.slots(n: Nat, t: Lk.Cells, +xs: Slots(), +ys: Slots(), -f: Lk.Func, h: Into(f, xs, ys)) -> Into(f, Lk.Cells.slots(n, t, xs), Lk.Cells.slots(n, t, ys)):
  match n t:
    case 0n Lk.Cells.free{}:
      Inl{({==}, h)}
    case 0n Lk.Cells.fn{_}:
      Inl{({==}, h)}
    case 0n Lk.Cells.node{_, _, _}:
      Inl{({==}, h)}
    case 1n++p Lk.Cells.free{}:
      into.slots(p, Lk.Cells.free{}, Lk.Cells.slots(p, Lk.Cells.free{}, xs), Lk.Cells.slots(p, Lk.Cells.free{}, ys), f, into.slots(p, Lk.Cells.free{}, xs, ys, f, h))
    case 1n++p Lk.Cells.fn{_}:
      into.slots(p, Lk.Cells.free{}, Lk.Cells.slots(p, Lk.Cells.free{}, xs), Lk.Cells.slots(p, Lk.Cells.free{}, ys), f, into.slots(p, Lk.Cells.free{}, xs, ys, f, h))
    case 1n++p Lk.Cells.node{_, lo, +hi}:
      into.slots(p, lo, Lk.Cells.slots(p, hi, xs), Lk.Cells.slots(p, hi, ys), f, into.slots(p, hi, xs, ys, f, h))

# what a put into a half says
def Puts(+n: Nat, +t: Lk.Cells, +f: Lk.Func, +r: Slots(), m: Maybe<&2, Lk.Cells>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{u}:
      Into(f, Lk.Cells.slots(n, t, r), Lk.Cells.slots(n, u, r))

def puts.hi(+p: Nat, +lo: Lk.Cells, +hi: Lk.Cells, +f: Lk.Func, +r: Slots(), m: Maybe<&2, Lk.Cells>, h: Puts(p, hi, f, r, m)) -> Puts(1n+p, Lk.Cells.node{False{}, lo, hi}, f, r, Lk.Cells.hi(lo, m)):
  match m:
    case None{}:
      Unit{}
    case Some{+u}:
      into.slots(p, lo, Lk.Cells.slots(p, hi, r), Lk.Cells.slots(p, u, r), f, h)

def puts.lo(+p: Nat, +lo: Lk.Cells, +hi: Lk.Cells, +f: Lk.Func, +r: Slots(), a: Maybe<&2, Lk.Cells>, b: Maybe<&2, Lk.Cells>, h: Puts(p, lo, f, Lk.Cells.slots(p, hi, r), a), g: Puts(p, hi, f, r, b)) ->
  Puts(1n+p, Lk.Cells.node{False{}, lo, hi}, f, r, Lk.Cells.lo(a, lo, hi, x => b)):
  match a:
    case None{}:
      puts.hi(p, lo, hi, f, r, b, g)
    case Some{_}:
      h

def puts.go(first: Bool, +p: Nat, +lo: Lk.Cells, +hi: Lk.Cells, +f: Lk.Func, +r: Slots(), a: Maybe<&2, Lk.Cells>, b: Maybe<&2, Lk.Cells>, c: Maybe<&2, Lk.Cells>,
  h: Puts(p, lo, f, Lk.Cells.slots(p, hi, r), a), g: Puts(p, hi, f, r, b), e: Puts(p, hi, f, r, c)) ->
  Puts(1n+p, Lk.Cells.node{False{}, lo, hi}, f, r, Lk.Cells.go(first, lo, hi, x => a, x => b, x => c)):
  match first:
    case True{}:
      puts.lo(p, lo, hi, f, r, a, b, h, g)
    case False{}:
      puts.hi(p, lo, hi, f, r, c, e)

# a free page is two free halves
def puts.free(+p: Nat, +f: Lk.Func, +r: Slots(), m: Maybe<&2, Lk.Cells>, h: Puts(1n+p, Lk.Cells.node{False{}, Lk.Cells.free{}, Lk.Cells.free{}}, f, r, m)) -> Puts(1n+p, Lk.Cells.free{}, f, r, m):
  match m:
    case None{}:
      Unit{}
    case Some{_}:
      h

# FACT: t with f has f in one of its free slots
def puts(n: Nat, t: Lk.Cells, +c: U32, +f: Lk.Func, +r: Slots()) -> Puts(n, t, f, r, Lk.Cells.put(n, t, c, f)):
  match n t:
    case 0n Lk.Cells.free{}:
      Inr{({==}, ({==}, {==}))}
    case 0n Lk.Cells.fn{_}:
      Unit{}
    case 0n Lk.Cells.node{_, _, _}:
      Unit{}
    case 1n++p Lk.Cells.free{}:
      puts.free(p, f, r, Lk.Cells.put(1n+p, Lk.Cells.free{}, c, f),
        puts.go(Lk.Bit.is_low(c, p), p, Lk.Cells.free{}, Lk.Cells.free{}, f, r, Lk.Cells.put(p, Lk.Cells.free{}, c, f), Lk.Cells.put(p, Lk.Cells.free{}, 0, f), Lk.Cells.put(p, Lk.Cells.free{}, c, f),
          puts(p, Lk.Cells.free{}, c, f, Lk.Cells.slots(p, Lk.Cells.free{}, r)), puts(p, Lk.Cells.free{}, 0, f, r), puts(p, Lk.Cells.free{}, c, f, r)))
    case 1n++p Lk.Cells.fn{_}:
      Unit{}
    case 1n++p Lk.Cells.node{True{}, _, _}:
      Unit{}
    case 1n++p Lk.Cells.node{False{}, +lo, +hi}:
      puts.go(Lk.Bit.is_low(c, p), p, lo, hi, f, r, Lk.Cells.put(p, lo, c, f), Lk.Cells.put(p, hi, 0, f), Lk.Cells.put(p, hi, c, f),
        puts(p, lo, c, f, Lk.Cells.slots(p, hi, r)), puts(p, hi, 0, f, r), puts(p, hi, c, f, r))

# The functions one by one
# ------------------------

# f finds a place, or it does not
def Step(+f: Lk.Func, +rest: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns(), +g: Lk.Page) -> Data:
  Either<&2, &2, Sigma<&2, &2, Lk.Cells, t => K.P2(Into(f, Lk.Cells.slots(w, cs, Nil{}), Lk.Cells.slots(w, t, Nil{})), {g == Lk.Page.lay(rest, w, fs, t, os) : Lk.Page})>, {g == Lk.Page.lay(rest, w, fs, cs, Con{f, os}) : Lk.Page}>

def step.if(a: Maybe<&2, Lk.Cells>, b: Maybe<&2, Lk.Cells>, +f: Lk.Func, +rest: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns(), h: Puts(w, cs, f, Nil{}, a), g: Puts(w, cs, f, Nil{}, b)) ->
  Step(f, rest, w, fs, cs, os, Lk.Page.put(Lk.Cells.or(a, u => b), cs, os, f, t => ps => Lk.Page.lay(rest, w, fs, t, ps))):
  match a b:
    case Some{+t} _:
      Inl{(t, (h, {==}))}
    case None{} Some{+t}:
      Inl{(t, (g, {==}))}
    case None{} None{}:
      Inr{{==}}

def step(+f: Lk.Func, +rest: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns()) -> Step(f, rest, w, fs, cs, os, Lk.Page.lay(Con{f, rest}, w, fs, cs, os)):
  step.if(Lk.Cells.put(w, cs, Lk.Func.x(f), f), Lk.Cells.put(w, cs, 0, f), f, rest, w, fs, cs, os, puts(w, cs, Lk.Func.x(f), f, Nil{}), puts(w, cs, 0, f, Nil{}))

# How often a function is there
# -----------------------------

def Hit(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      1n+n
    case False{}:
      n

def hit.swap(a: Bool, b: Bool, -n: Nat) -> {Hit(a, Hit(b, n)) == Hit(b, Hit(a, n)) : Nat}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def hit.add(b: Bool, -n: Nat, -m: Nat) -> {Nat.add(Hit(b, n), m) == Hit(b, Nat.add(n, m)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def add.hit(b: Bool, +n: Nat, +m: Nat) -> {Nat.add(n, Hit(b, m)) == Hit(b, Nat.add(n, m)) : Nat}:
  match b:
    case True{}:
      K.add.succ(n, m)
    case False{}:
      {==}

def Slots.times(ss: Slots(), +z: Lk.Func) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{s, rest}:
      Hit(St.Slot.is(s, z), Slots.times(rest, z))

def Fns.times(fs: Fns(), +z: Lk.Func) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Fns.times(rest, z))

def into.times(xs: Slots(), ys: Slots(), +f: Lk.Func, +z: Lk.Func, h: Into(f, xs, ys)) -> {Slots.times(ys, z) == Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(xs, z)) : Nat}:
  match xs ys:
    case Nil{} _:
      Empty.absurd({Slots.times(ys, z) == Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), 0n) : Nat}, h)
    case Con{+x, +xr} Nil{}:
      Empty.absurd({0n == Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(Con{x, xr}, z)) : Nat}, h)
    case Con{+x, +xr} Con{+y, +yr}:
      match h:
        case Inl{v}:
          (e, i) = v
          %e : {Slots.times(Con{_, yr}, z) == Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(Con{x, xr}, z)) : Nat}
          Equal.trans(Nat, Hit(St.Slot.is(x, z), Slots.times(yr, z)), Hit(St.Slot.is(x, z), Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(xr, z))), Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Hit(St.Slot.is(x, z), Slots.times(xr, z))),
            Equal.cong(Nat, Nat, n => Hit(St.Slot.is(x, z), n), Slots.times(yr, z), Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(xr, z)), into.times(xr, yr, f, z, i)), hit.swap(St.Slot.is(x, z), Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(xr, z)))
        case Inr{v}:
          (e, r) = v
          (g, q) = r
          %Equal.sym(Lk.Slot, x, Lk.Slot.free{}, e) : {Slots.times(Con{y, yr}, z) == Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(Con{_, xr}, z)) : Nat}
          %Equal.sym(Lk.Slot, y, Lk.Slot.fn{f}, g) : {Slots.times(Con{_, yr}, z) == Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(Con{Lk.Slot.free{}, xr}, z)) : Nat}
          %q : {Slots.times(Con{Lk.Slot.fn{f}, _}, z) == Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(Con{Lk.Slot.free{}, xr}, z)) : Nat}
          {==}

# the functions of a page that is being filled: those in it, those without a place, and
# those that wait
def Sum3(+ss: Slots(), +os: Fns(), +gs: Fns(), +z: Lk.Func) -> Nat:
  Nat.add(Slots.times(ss, z), Nat.add(Fns.times(os, z), Fns.times(gs, z)))

def Page.times(+p: Lk.Page, +z: Lk.Func) -> Nat:
  Nat.add(Slots.times(Lk.Page.slots(p), z), Fns.times(Lk.Page.over(p), z))

# one that waits gets a place
def sum.slot(b: Bool, +n: Nat, +o: Nat, +m: Nat) -> {Nat.add(Hit(b, n), Nat.add(o, m)) == Nat.add(n, Nat.add(o, Hit(b, m))) : Nat}:
  match b:
    case True{}:
      %Equal.sym(Nat, Nat.add(o, 1n+m), 1n+Nat.add(o, m), K.add.succ(o, m)) : {1n+Nat.add(n, Nat.add(o, m)) == Nat.add(n, _) : Nat}
      Equal.sym(Nat, Nat.add(n, 1n+Nat.add(o, m)), 1n+Nat.add(n, Nat.add(o, m)), K.add.succ(n, Nat.add(o, m)))
    case False{}:
      {==}

# or it finds none
def sum.over(b: Bool, +n: Nat, +o: Nat, +m: Nat) -> {Nat.add(n, Nat.add(Hit(b, o), m)) == Nat.add(n, Nat.add(o, Hit(b, m))) : Nat}:
  match b:
    case True{}:
      %Equal.sym(Nat, Nat.add(o, 1n+m), 1n+Nat.add(o, m), K.add.succ(o, m)) : {Nat.add(n, 1n+Nat.add(o, m)) == Nat.add(n, _) : Nat}
      {==}
    case False{}:
      {==}

def lay.times.if(+f: Lk.Func, +rest: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns(), +g: Lk.Page, +z: Lk.Func, h: Step(f, rest, w, fs, cs, os, g),
  ih: @+t: Lk.Cells -> @+ps: Fns() -> {Page.times(Lk.Page.lay(rest, w, fs, t, ps), z) == Sum3(Lk.Cells.slots(w, t, Nil{}), ps, rest, z) : Nat}) -> {Page.times(g, z) == Sum3(Lk.Cells.slots(w, cs, Nil{}), os, Con{f, rest}, z) : Nat}:
  match h:
    case Inl{v}:
      (+t, r) = v
      (i, e) = r
      %Equal.sym(Lk.Page, g, Lk.Page.lay(rest, w, fs, t, os), e) : {Page.times(_, z) == Sum3(Lk.Cells.slots(w, cs, Nil{}), os, Con{f, rest}, z) : Nat}
      Equal.trans(Nat, Page.times(Lk.Page.lay(rest, w, fs, t, os), z), Sum3(Lk.Cells.slots(w, t, Nil{}), os, rest, z), Sum3(Lk.Cells.slots(w, cs, Nil{}), os, Con{f, rest}, z), ih(t, os),
        (%Equal.sym(Nat, Slots.times(Lk.Cells.slots(w, t, Nil{}), z), Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(Lk.Cells.slots(w, cs, Nil{}), z)), into.times(Lk.Cells.slots(w, cs, Nil{}), Lk.Cells.slots(w, t, Nil{}), f, z, i)) :
            {Nat.add(_, Nat.add(Fns.times(os, z), Fns.times(rest, z))) == Sum3(Lk.Cells.slots(w, cs, Nil{}), os, Con{f, rest}, z) : Nat};
         sum.slot(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(Lk.Cells.slots(w, cs, Nil{}), z), Fns.times(os, z), Fns.times(rest, z))))
    case Inr{e}:
      %Equal.sym(Lk.Page, g, Lk.Page.lay(rest, w, fs, cs, Con{f, os}), e) : {Page.times(_, z) == Sum3(Lk.Cells.slots(w, cs, Nil{}), os, Con{f, rest}, z) : Nat}
      Equal.trans(Nat, Page.times(Lk.Page.lay(rest, w, fs, cs, Con{f, os}), z), Sum3(Lk.Cells.slots(w, cs, Nil{}), Con{f, os}, rest, z), Sum3(Lk.Cells.slots(w, cs, Nil{}), os, Con{f, rest}, z), ih(cs, Con{f, os}),
        sum.over(Cmp.is_eq(Lk.Func.cmp(z, f)), Slots.times(Lk.Cells.slots(w, cs, Nil{}), z), Fns.times(os, z), Fns.times(rest, z)))

def lay.times(gs: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns(), +z: Lk.Func) -> {Page.times(Lk.Page.lay(gs, w, fs, cs, os), z) == Sum3(Lk.Cells.slots(w, cs, Nil{}), os, gs, z) : Nat}:
  match gs:
    case Nil{}:
      Equal.cong(Nat, Nat, n => Nat.add(Slots.times(Lk.Cells.slots(w, cs, Nil{}), z), n), Fns.times(os, z), Nat.add(Fns.times(os, z), 0n), Equal.sym(Nat, Nat.add(Fns.times(os, z), 0n), Fns.times(os, z), K.add.zero(Fns.times(os, z))))
    case Con{+f, +rest}:
      lay.times.if(f, rest, w, fs, cs, os, Lk.Page.lay(Con{f, rest}, w, fs, cs, os), z, step(f, rest, w, fs, cs, os), t => ps => lay.times(rest, w, fs, t, ps, z))

def free.times(n: Nat, +r: Slots(), +z: Lk.Func) -> {Slots.times(Lk.Cells.slots(n, Lk.Cells.free{}, r), z) == Slots.times(r, z) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, Slots.times(Lk.Cells.slots(p, Lk.Cells.free{}, Lk.Cells.slots(p, Lk.Cells.free{}, r)), z), Slots.times(Lk.Cells.slots(p, Lk.Cells.free{}, r), z), Slots.times(r, z), free.times(p, Lk.Cells.slots(p, Lk.Cells.free{}, r), z), free.times(p, r, z))

# FACT: a function is as often in its page, or without a place, as it is in the list
def page.once(+fs: Fns(), +w: Nat, +z: Lk.Func) -> {Nat.add(Slots.times(Lk.Page.slots(Lk.Page.of(fs, w)), z), Fns.times(Lk.Page.over(Lk.Page.of(fs, w)), z)) == Fns.times(fs, z) : Nat}:
  Equal.trans(Nat, Page.times(Lk.Page.lay(fs, w, fs, Lk.Cells.free{}, Nil{}), z), Sum3(Lk.Cells.slots(w, Lk.Cells.free{}, Nil{}), Nil{}, fs, z), Fns.times(fs, z), lay.times(fs, w, fs, Lk.Cells.free{}, Nil{}, z),
    Equal.cong(Nat, Nat, n => Nat.add(n, Fns.times(fs, z)), Slots.times(Lk.Cells.slots(w, Lk.Cells.free{}, Nil{}), z), 0n, free.times(w, Nil{}, z)))

# Sorted lists
# ------------

def times.lt(fs: Fns(), +z: Lk.Func, h: S.All(Lk.Func, fs, f => {Lk.Func.cmp(z, f) == LT{} : Cmp})) -> {Fns.times(fs, z) == 0n : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      (e, r) = h
      %Equal.sym(Cmp, Lk.Func.cmp(z, f), LT{}, e) : {Hit(Cmp.is_eq(_), Fns.times(rest, z)) == 0n : Nat}
      times.lt(rest, z, r)

def One(m: Maybe<&2, Lk.Func>) -> Nat:
  match m:
    case Some{_}:
      1n
    case None{}:
      0n

# c: how z compares with f, the first of a list in order
def sorted.if(c: Cmp, +f: Lk.Func, +rest: Fns(), +z: Lk.Func, +ec: {Lk.Func.cmp(z, f) == c : Cmp}, +lo: S.Low(~Lk.Func, ~Lk.Func.cmp, f, rest), +ir: S.Is(~Lk.Func, ~Lk.Func.cmp, rest),
  ih: {Fns.times(rest, z) == One(Lk.Sorted.find(~Lk.Func, ~Lk.Func.cmp, rest, z)) : Nat}) ->
  {Hit(Cmp.is_eq(c), Fns.times(rest, z)) == One(Lk.Sorted.find.if(Lk.Func, c, f, u => Lk.Sorted.find(~Lk.Func, ~Lk.Func.cmp, rest, z))) : Nat}:
  match c:
    case LT{}:
      times.lt(rest, z, S.lows(~Lk.Func, ~Lk.Func.cmp, ~F.trans, rest, z, S.low.trans(~Lk.Func, ~Lk.Func.cmp, ~F.trans, rest, f, z, lo, ec), ir))
    case EQ{}:
      Equal.cong(Nat, Nat, n => 1n+n, Fns.times(rest, z), 0n, times.lt(rest, z, S.lows(~Lk.Func, ~Lk.Func.cmp, ~F.trans, rest, z, S.low.eq(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.same, rest, f, z, lo, ec), ir)))
    case GT{}:
      ih

# FACT: in a list in order a function is once or not at all
def sorted.times(fs: Fns(), +z: Lk.Func, h: S.Is(~Lk.Func, ~Lk.Func.cmp, fs)) -> {Fns.times(fs, z) == One(Lk.Sorted.find(~Lk.Func, ~Lk.Func.cmp, fs, z)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      (lo, +ir) = h
      sorted.if(Lk.Func.cmp(z, f), f, rest, z, {==}, lo, ir, sorted.times(rest, z, ir))

# How many places there are
# -------------------------

def slots.len.two(+p: Nat, +lo: Lk.Cells, +hi: Lk.Cells, +r: Slots(), a: {List.length(&2, Lk.Slot, Lk.Cells.slots(p, lo, Lk.Cells.slots(p, hi, r))) == Nat.add(R.Two(p), List.length(&2, Lk.Slot, Lk.Cells.slots(p, hi, r))) : Nat},
  b: {List.length(&2, Lk.Slot, Lk.Cells.slots(p, hi, r)) == Nat.add(R.Two(p), List.length(&2, Lk.Slot, r)) : Nat}) -> {List.length(&2, Lk.Slot, Lk.Cells.slots(p, lo, Lk.Cells.slots(p, hi, r))) == Nat.add(R.Two(1n+p), List.length(&2, Lk.Slot, r)) : Nat}:
  %Equal.sym(Nat, R.Two(1n+p), Nat.add(R.Two(p), R.Two(p)), R.two.step(p)) : {List.length(&2, Lk.Slot, Lk.Cells.slots(p, lo, Lk.Cells.slots(p, hi, r))) == Nat.add(_, List.length(&2, Lk.Slot, r)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(R.Two(p), R.Two(p)), List.length(&2, Lk.Slot, r)), Nat.add(R.Two(p), Nat.add(R.Two(p), List.length(&2, Lk.Slot, r))), K.add.assoc(R.Two(p), R.Two(p), List.length(&2, Lk.Slot, r))) :
    {List.length(&2, Lk.Slot, Lk.Cells.slots(p, lo, Lk.Cells.slots(p, hi, r))) == _ : Nat}
  %b : {List.length(&2, Lk.Slot, Lk.Cells.slots(p, lo, Lk.Cells.slots(p, hi, r))) == Nat.add(R.Two(p), _) : Nat}
  a

# FACT: a page of the size n has 2^n places
def slots.len(n: Nat, t: Lk.Cells, +r: Slots()) -> {List.length(&2, Lk.Slot, Lk.Cells.slots(n, t, r)) == Nat.add(R.Two(n), List.length(&2, Lk.Slot, r)) : Nat}:
  match n t:
    case 0n Lk.Cells.free{}:
      {==}
    case 0n Lk.Cells.fn{_}:
      {==}
    case 0n Lk.Cells.node{_, _, _}:
      {==}
    case 1n++p Lk.Cells.free{}:
      slots.len.two(p, Lk.Cells.free{}, Lk.Cells.free{}, r, slots.len(p, Lk.Cells.free{}, Lk.Cells.slots(p, Lk.Cells.free{}, r)), slots.len(p, Lk.Cells.free{}, r))
    case 1n++p Lk.Cells.fn{_}:
      slots.len.two(p, Lk.Cells.free{}, Lk.Cells.free{}, r, slots.len(p, Lk.Cells.free{}, Lk.Cells.slots(p, Lk.Cells.free{}, r)), slots.len(p, Lk.Cells.free{}, r))
    case 1n++p Lk.Cells.node{_, +lo, +hi}:
      slots.len.two(p, lo, hi, r, slots.len(p, lo, Lk.Cells.slots(p, hi, r)), slots.len(p, hi, r))

def lay.len.if(+f: Lk.Func, +rest: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns(), +g: Lk.Page, h: Step(f, rest, w, fs, cs, os, g),
  ih: @+t: Lk.Cells -> @+ps: Fns() -> {List.length(&2, Lk.Slot, Lk.Page.slots(Lk.Page.lay(rest, w, fs, t, ps))) == R.Two(w) : Nat}) -> {List.length(&2, Lk.Slot, Lk.Page.slots(g)) == R.Two(w) : Nat}:
  match h:
    case Inl{v}:
      (+t, r) = v
      (_, e) = r
      %Equal.sym(Lk.Page, g, Lk.Page.lay(rest, w, fs, t, os), e) : {List.length(&2, Lk.Slot, Lk.Page.slots(_)) == R.Two(w) : Nat}
      ih(t, os)
    case Inr{e}:
      %Equal.sym(Lk.Page, g, Lk.Page.lay(rest, w, fs, cs, Con{f, os}), e) : {List.length(&2, Lk.Slot, Lk.Page.slots(_)) == R.Two(w) : Nat}
      ih(cs, Con{f, os})

def lay.len(gs: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns()) -> {List.length(&2, Lk.Slot, Lk.Page.slots(Lk.Page.lay(gs, w, fs, cs, os))) == R.Two(w) : Nat}:
  match gs:
    case Nil{}:
      Equal.trans(Nat, List.length(&2, Lk.Slot, Lk.Cells.slots(w, cs, Nil{})), Nat.add(R.Two(w), 0n), R.Two(w), slots.len(w, cs, Nil{}), K.add.zero(R.Two(w)))
    case Con{+f, +rest}:
      lay.len.if(f, rest, w, fs, cs, os, Lk.Page.lay(Con{f, rest}, w, fs, cs, os), step(f, rest, w, fs, cs, os), t => ps => lay.len(rest, w, fs, t, ps))

# FACT: a page has as many slots as its form says
def page.len(+fs: Fns(), +w: Nat) -> {List.length(&2, Lk.Slot, Lk.Page.slots(Lk.Page.of(fs, w))) == R.Two(w) : Nat}:
  lay.len(fs, w, fs, Lk.Cells.free{}, Nil{})

# What holds of each function
# ---------------------------

def Slot.Holds(s: Lk.Slot, p: Lk.Func -> Data) -> Data:
  match s:
    case Lk.Slot.free{}:
      Unit
    case Lk.Slot.fn{f}:
      p(f)

# p holds of each function in ss
def Slots.All(ss: Slots(), -p: Lk.Func -> Data) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2(Slot.Holds(s, p), Slots.All(rest, p))

def into.all(xs: Slots(), ys: Slots(), -f: Lk.Func, -p: Lk.Func -> Data, h: Into(f, xs, ys), a: p(f), b: Slots.All(xs, p)) -> Slots.All(ys, p):
  match xs ys:
    case Nil{} _:
      Empty.absurd(Slots.All(ys, p), h)
    case Con{_, _} Nil{}:
      Unit{}
    case Con{+x, +xr} Con{+y, +yr}:
      match h:
        case Inl{v}:
          (e, i) = v
          (b1, b2) = b
          ((%e : Slot.Holds(_, p); b1), into.all(xr, yr, f, p, i, a, b2))
        case Inr{v}:
          (_, r) = v
          (g, q) = r
          (_, b2) = b
          ((%Equal.sym(Lk.Slot, y, Lk.Slot.fn{f}, g) : Slot.Holds(_, p); a), (%q : Slots.All(_, p); b2))

def free.all(n: Nat, +r: Slots(), -p: Lk.Func -> Data, h: Slots.All(r, p)) -> Slots.All(Lk.Cells.slots(n, Lk.Cells.free{}, r), p):
  match n:
    case 0n:
      (Unit{}, h)
    case 1n++m:
      free.all(m, Lk.Cells.slots(m, Lk.Cells.free{}, r), p, free.all(m, r, p, h))

# p holds of each function of a page, and of each one without a place
def Page.All(g: Lk.Page, -p: Lk.Func -> Data) -> Data:
  match g:
    case Lk.Page{_, ss, os}:
      K.P2(Slots.All(ss, p), S.All(Lk.Func, os, p))

def lay.all.if(+f: Lk.Func, +rest: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns(), +g: Lk.Page, -p: Lk.Func -> Data, h: Step(f, rest, w, fs, cs, os, g),
  a: p(f), +b: Slots.All(Lk.Cells.slots(w, cs, Nil{}), p), +c: S.All(Lk.Func, os, p),
  ih: @+t: Lk.Cells -> @+ps: Fns() -> Slots.All(Lk.Cells.slots(w, t, Nil{}), p) -> S.All(Lk.Func, ps, p) -> Page.All(Lk.Page.lay(rest, w, fs, t, ps), p)) -> Page.All(g, p):
  match h:
    case Inl{v}:
      (+t, r) = v
      (i, e) = r
      %Equal.sym(Lk.Page, g, Lk.Page.lay(rest, w, fs, t, os), e) : Page.All(_, p)
      ih(t, os, into.all(Lk.Cells.slots(w, cs, Nil{}), Lk.Cells.slots(w, t, Nil{}), f, p, i, a, b), c)
    case Inr{e}:
      %Equal.sym(Lk.Page, g, Lk.Page.lay(rest, w, fs, cs, Con{f, os}), e) : Page.All(_, p)
      ih(cs, Con{f, os}, b, (a, c))

def lay.all(gs: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns(), -p: Lk.Func -> Data, h: S.All(Lk.Func, gs, p), b: Slots.All(Lk.Cells.slots(w, cs, Nil{}), p), c: S.All(Lk.Func, os, p)) -> Page.All(Lk.Page.lay(gs, w, fs, cs, os), p):
  match gs:
    case Nil{}:
      (b, c)
    case Con{+f, +rest}:
      (a, +r) = h
      lay.all.if(f, rest, w, fs, cs, os, Lk.Page.lay(Con{f, rest}, w, fs, cs, os), p, step(f, rest, w, fs, cs, os), a, b, c, t => ps => x => y => lay.all(rest, w, fs, t, ps, p, r, x, y))

# FACT: what holds of all functions holds of those of the page
def page.all(+fs: Fns(), +w: Nat, -p: Lk.Func -> Data, h: S.All(Lk.Func, fs, p)) -> Page.All(Lk.Page.of(fs, w), p):
  lay.all(fs, w, fs, Lk.Cells.free{}, Nil{}, p, h, free.all(w, Nil{}, p, Unit{}), Unit{})
