# Drive: what the World says of the blocks is true
# ================================================
#
# Laws place.fits and recall.fits. The hashes only say where a memo is: what a memo says
# is compared as a whole.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Naive/proofs/kit.bend as K
import ../impl.bend as Dr
import ./rel.bend as R
import ./run_spec.bend as W
import ./name_eq.bend as Q
import ./world_eq.bend as Eq
import ./world_grows.bend as G
import ./code_kit.bend as Ki

# Memos
# -----

# what the memos say of the blocks td stays true with the new ones
def memo.more(m: Dr.Memo, +new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +d: R.True(W.Todos.go_down(List.append(&2, Dr.Todo, new, td), u, lo)), h: W.Memo.fits(m, td)) -> W.Memo.fits(m, List.append(&2, Dr.Todo, new, td)):
  match m:
    case Dr.Memo.raw{s}:
      Unit{}
    case Dr.Memo.tpl{t, u1}:
      match u1:
        case None{}:
          Unit{}
        case Some{value}:
          G.find.append(new, td, u, lo, value, t, d, h)

def memos.more(ms: Dr.Memos, +new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +d: R.True(W.Todos.go_down(List.append(&2, Dr.Todo, new, td), u, lo)), h: W.Memos.fit(ms, td)) -> W.Memos.fit(ms, List.append(&2, Dr.Todo, new, td)):
  match ms:
    case Dr.Memos.none{}:
      Unit{}
    case Dr.Memos.node{h1, m, lo1, hi}:
      {\{Tuple: h11 => h2 => {\{Tuple: h21 => h22 => Tuple{memo.more(m, new, td, u, lo, d, h11), Tuple{memos.more(lo1, new, td, u, lo, d, h21), memos.more(hi, new, td, u, lo, d, h22)}}} : R.P2(W.Memos.fit(lo1, td), W.Memos.fit(hi, td)) -> W.Memos.fit(Dr.Memos.node{h1, m, lo1, hi}, List.append(&2, Dr.Todo, new, td))}(h2)} : W.Memos.fit(Dr.Memos.node{h1, m, lo1, hi}, td) -> W.Memos.fit(Dr.Memos.node{h1, m, lo1, hi}, List.append(&2, Dr.Todo, new, td))}(h)

def plain.more(pl: Maybe<&2, Nat>, +t: Dr.Tpl, +new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +d: R.True(W.Todos.go_down(List.append(&2, Dr.Todo, new, td), u, lo)), h: W.Plain.fits(pl, td, t)) ->
  W.Plain.fits(pl, List.append(&2, Dr.Todo, new, td), t):
  match pl:
    case None{}:
      Unit{}
    case Some{value}:
      G.find.append(new, td, u, lo, value, Dr.Tpl.plain(t), d, h)

def add.if(z: Bool, -i: U32, -n: Dr.Memo, -lo: Dr.Memos, -hi: Dr.Memos, -lo2: Dr.Memos, -hi2: Dr.Memos, -td: List<&2, Dr.Todo>, a: W.Memo.fits(n, td), b: W.Memos.fit(lo, td), c: W.Memos.fit(hi, td), b2: W.Memos.fit(lo2, td), c2: W.Memos.fit(hi2, td)) ->
  W.Memos.fit(Dr.Bit.pick(~Dr.Memos, z, y => Dr.Memos.node{i, n, lo2, hi}, y => Dr.Memos.node{i, n, lo, hi2}), td):
  match z:
    case False{}:
      Tuple{a, Tuple{b, c2}}
    case True{}:
      Tuple{a, Tuple{b2, c}}

def memos.add(ms: Dr.Memos, +b: U32, +h: U32, +m: Dr.Memo, -td: List<&2, Dr.Todo>, f: W.Memos.fit(ms, td), +k: W.Memo.fits(m, td)) -> W.Memos.fit(Dr.Memos.add(ms, b, h, m), td):
  match ms:
    case Dr.Memos.none{}:
      (k, (Unit{}, Unit{}))
    case Dr.Memos.node{+i, +n, +lo, +hi}:
      (fn, q) = f
      Ki.p2.use(W.Memos.fit(lo, td), W.Memos.fit(hi, td), W.Memos.fit(Dr.Memos.add(Dr.Memos.node{i, n, lo, hi}, b, h, m), td), q,
        fl => fh => add.if(Dr.Bit.is_zero(b), i, n, lo, hi, Dr.Memos.add(lo, U32.shr(b), h, m), Dr.Memos.add(hi, U32.shr(b), h, m), td, fn, fl, fh, memos.add(lo, U32.shr(b), h, m, td, fl, k), memos.add(hi, U32.shr(b), h, m, td, fh, k)))

# Looks
# -----

def Num.fits(u: Maybe<&2, Nat>, -td: List<&2, Dr.Todo>, -t: Dr.Tpl) -> Data:
  match u:
    case Some{n}:
      {W.Todos.find(td, n) == Some{t} : Maybe<&2, Dr.Tpl>}
    case None{}:
      Unit

# what the memos say of the template t is true
def Hit.fits(h: Dr.Hit, -td: List<&2, Dr.Todo>, -t: Dr.Tpl) -> Data:
  match h:
    case Dr.Hit.at{u}:
      {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>}
    case _:
      Unit

def memo.num(m: Dr.Memo, +t: Dr.Tpl, -td: List<&2, Dr.Todo>, h: R.True(Dr.Memo.is(m, t)), f: W.Memo.fits(m, td)) -> Num.fits(Dr.Memo.num(m), td, t):
  match m:
    case Dr.Memo.raw{_}:
      Unit{}
    case Dr.Memo.tpl{+t2, None{}}:
      Unit{}
    case Dr.Memo.tpl{+t2, Some{+n}}:
      %Eq.tpl.eq(t2, t, h) : {W.Todos.find(td, n) == Some{_} : Maybe<&2, Dr.Tpl>}
      f

def hit.or(h: Dr.Hit, -td: List<&2, Dr.Todo>, -t: Dr.Tpl, f: Hit.fits(h, td, t)) -> Hit.fits(Dr.Hit.or(h), td, t):
  match h:
    case Dr.Hit.none{}:
      Unit{}
    case Dr.Hit.open{}:
      Unit{}
    case Dr.Hit.at{u}:
      f

def hit.pick(same: Bool, u: Maybe<&2, Nat>, +r: Dr.Hit, -td: List<&2, Dr.Todo>, -t: Dr.Tpl, k: @e: R.True(same) -> Num.fits(u, td, t), f: Hit.fits(r, td, t)) -> Hit.fits(Dr.Hit.pick(same, u, x => r), td, t):
  match same:
    case False{}:
      f
    case True{}:
      match u:
        case None{}:
          hit.or(r, td, t, f)
        case Some{value}:
          k({==})

def find.if(z: Bool, -l: Dr.Hit, -r: Dr.Hit, -td: List<&2, Dr.Todo>, -t: Dr.Tpl, a: Hit.fits(l, td, t), b: Hit.fits(r, td, t)) -> Hit.fits(Dr.Bit.pick(~Dr.Hit, z, y => l, y => r), td, t):
  match z:
    case False{}:
      b
    case True{}:
      a

def memos.find(ms: Dr.Memos, +b: U32, +h: U32, +t: Dr.Tpl, -td: List<&2, Dr.Todo>, f: W.Memos.fit(ms, td)) -> Hit.fits(Dr.Memos.find(ms, b, h, t), td, t):
  match ms:
    case Dr.Memos.none{}:
      Unit{}
    case Dr.Memos.node{+i, +m, +lo, +hi}:
      (fm, q) = f
      (fl, fh) = q
      hit.pick(Dr.Bool.all(U32.is_eq(i, h), x => Dr.Memo.is(m, t)), Dr.Memo.num(m), Dr.Bit.pick(~Dr.Hit, Dr.Bit.is_zero(b), y => Dr.Memos.find(lo, U32.shr(b), h, t), y => Dr.Memos.find(hi, U32.shr(b), h, t)), td, t,
        e => memo.num(m, t, td, Q.all.r(U32.is_eq(i, h), x => Dr.Memo.is(m, t), e), fm),
        find.if(Dr.Bit.is_zero(b), Dr.Memos.find(lo, U32.shr(b), h, t), Dr.Memos.find(hi, U32.shr(b), h, t), td, t, memos.find(lo, U32.shr(b), h, t, td, fl), memos.find(hi, U32.shr(b), h, t, td, fh)))

# Numbers of templates
# --------------------

# the block u of r has the template h; t: the template of the block at hand; w0: the
# world before
def Placed.fits(r: Dr.Placed, -h: Dr.Tpl, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Placed{u, w}:
      R.P3(W.World.fits(w, t, lo), W.World.grows(w0, w), {W.Todos.find(W.World.todos(w), u) == Some{h} : Maybe<&2, Dr.Tpl>})

def world.find(w: Dr.World, +h: Dr.Tpl, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Hit.fits(Dr.World.find(w, h), W.World.todos(w), h):
  match w:
    case Dr.World{u, ms, td, z, pl}:
      match f:
        case Tuple{fst, snd}:
          match snd:
            case Tuple{fst1, snd1}:
              memos.find(ms, Dr.Tpl.hash(h), Dr.Tpl.hash(h), h, td, fst1)

def nat.same.g1(
  +n: Nat,
  +x: Cmp,
  +hx: {x == Nat.cmp(n, n) : Cmp}) ->
  {Cmp.is_eq(x) == True{} : Bool}:
  match n:
    case 0n:
      %Equal.sym(Cmp, x, EQ{}, hx) :
        {Cmp.is_eq(_) == True{} : Bool}
      {==}
    case 1n+np:
      nat.same.g1(np, x, hx)

def nat.same(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  +n = n
  nat.same.g1(n, Nat.cmp(n, n), {==})

# w gets the block u of the template h
def new.of(+u: Nat, +ms: Dr.Memos, +td: List<&2, Dr.Todo>, +z: Nat, +pl: Maybe<&2, Nat>, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, +d: R.True(W.Todos.go_down(Con{Dr.Todo{u, h}, td}, 1n+u, lo)), +e: {W.Todos.find(Con{Dr.Todo{u, h}, td}, u) == Some{h} : Maybe<&2, Dr.Tpl>},
  m: W.Memos.fit(ms, td), p: W.Plain.fits(pl, td, t)) -> Placed.fits(Dr.World.new(Dr.World{u, ms, td, z, pl}, h), h, t, lo, Dr.World{u, ms, td, z, pl}):
  ((d, (memos.add(ms, Dr.Tpl.hash(h), Dr.Tpl.hash(h), Dr.Memo.tpl{h, Some{u}}, Con{Dr.Todo{u, h}, td}, memos.more(ms, [Dr.Todo{u, h}], td, 1n+u, lo, d, m), e), plain.more(pl, t, [Dr.Todo{u, h}], td, 1n+u, lo, d, p))), (([Dr.Todo{u, h}], {==}), e))

def world.new(w: Dr.World, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, f: W.World.fits(w, t, lo)) -> Placed.fits(Dr.World.new(w, h), h, t, lo, w):
  match w:
    case Dr.World{+u, +ms, +td, +z, +pl}:
      (d, q) = f
      (m, p) = q
      new.of(u, ms, td, z, pl, h, t, lo, K.and.i(Nat.is_eq(u, u), W.Todos.go_down(td, u, lo), nat.same(u), d),
        (%Equal.sym(Bool, Nat.is_eq(u, u), True{}, nat.same(u)) : {W.Todos.find.if(_, h, y => W.Todos.find(td, u)) == Some{h} : Maybe<&2, Dr.Tpl>}; {==}), m, p)

def place.of(i: Dr.Hit, +w: Dr.World, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, f: W.World.fits(w, t, lo), k: Hit.fits(i, W.World.todos(w), h)) -> Placed.fits(Dr.World.place.of(i, w, h), h, t, lo, w):
  match i:
    case Dr.Hit.at{+u}:
      (f, (G.grows.refl(w), k))
    case Dr.Hit.none{}:
      world.new(w, h, t, lo, f)
    case Dr.Hit.open{}:
      world.new(w, h, t, lo, f)

def place.go(+w: Dr.World, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, +f: W.World.fits(w, t, lo)) -> Placed.fits(Dr.World.place(w, h), h, t, lo, w):
  place.of(Dr.World.find(w, h), w, h, t, lo, f, world.find(w, h, t, lo, f))

# Shared states
# -------------

# r has the blocks of the world w0
def Acted.same(r: Dr.Acted, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Acted{_, w}:
      R.P2(W.World.fits(w, t, lo), {W.World.todos(w) == W.World.todos(w0) : List<&2, Dr.Todo>})

def world.memo(w: Dr.World, +h: U32, +m: Dr.Memo, -a: Dr.Act, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo), k: W.Memo.fits(m, W.World.todos(w))) -> Acted.same(Dr.Acted{a, Dr.World.memo(w, h, m)}, t, lo, w):
  match w:
    case Dr.World{u, ms, td, z, pl}:
      {\{Tuple: f1 => f2 => {\{Tuple: f21 => f22 => Tuple{Tuple{f1, Tuple{memos.add(ms, h, h, m, td, f21, k), f22}}, {==}}} : R.P2(W.Memos.fit(ms, td), W.Plain.fits(pl, td, t)) -> Acted.same(Dr.Acted{a, Dr.World.memo(Dr.World{u, ms, td, z, pl}, h, m)}, t, lo, Dr.World{u, ms, td, z, pl})}(f2)} : W.World.fits(Dr.World{u, ms, td, z, pl}, t, lo) -> Acted.same(Dr.Acted{a, Dr.World.memo(Dr.World{u, ms, td, z, pl}, h, m)}, t, lo, Dr.World{u, ms, td, z, pl})}(f)

def recall.hit(i: Dr.Hit, +s: Dr.St, +t1: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.hit(i, s, t1, as, w), t, lo, w):
  match i:
    case Dr.Hit.none{}:
      world.memo(w, Dr.Tpl.hash(t1), Dr.Memo.tpl{t1, None{}}, Dr.Act.step{Dr.St.shared(s, False{})}, t, lo, f, Unit{})
    case Dr.Hit.open{}:
      (f, {==})
    case Dr.Hit.at{_}:
      (f, {==})

def recall.if(few: Bool, +s: Dr.St, +t1: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.if(few, s, t1, as, w), t, lo, w):
  match few:
    case True{}:
      recall.hit(Dr.World.find(w, t1), s, t1, as, w, t, lo, f)
    case False{}:
      (f, {==})

def recall.made(m: Dr.Made, +s: Dr.St, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.made(m, s, w), t, lo, w):
  match m:
    case Dr.Made.ok{+t1, +as}:
      recall.if(Nat.is_le(List.length(&2, Fl.Atom, as), Dr.Jump.limit()), s, t1, as, w, t, lo, f)
    case Dr.Made.miss{_, _}:
      (f, {==})
    case Dr.Made.no{}:
      (f, {==})

def recall.of(there: Bool, +s: Dr.St, +r: Dr.St, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.of(there, s, r, w), t, lo, w):
  match there:
    case False{}:
      world.memo(w, Dr.St.hash(r), Dr.Memo.raw{r}, Dr.Act.step{Dr.St.shared(s, False{})}, t, lo, f, Unit{})
    case True{}:
      recall.made(Dr.St.made(r), s, w, t, lo, f)

def recall.go(+s: Dr.St, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.World.recall(s, w), t, lo, w):
  recall.of(Dr.World.has(w, Dr.St.hash(Dr.St.topped(s))), s, Dr.St.topped(s), w, t, lo, f)

# The laws
# --------

def W.place.fits(w, h, t, lo, f, u, w2, e):
  %e : Placed.fits(_, h, t, lo, w)
  place.go(w, h, t, lo, f)

def W.recall.fits(s, w, t, lo, f, a, w2, e):
  %e : Acted.same(_, t, lo, w)
  recall.go(s, w, t, lo, f)
