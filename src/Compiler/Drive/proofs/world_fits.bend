# Drive: what the World says of the blocks is true
# ================================================
#
# Laws place.fits and recall.fits. The hashes only say where a memo is: what a memo says
# is compared as a whole.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../Flow/impl.bend as Fl
import ../../Naive/proofs/kit.bend as K
import ../impl.bend as Dr
import ./rel.bend as R
import ./run_spec.bend as W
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

def list.more(ms: List<&2, Dr.Memo>, +new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +d: R.True(W.Todos.go_down(List.append(&2, Dr.Todo, new, td), u, lo)), h: W.Memo.fit(ms, td)) -> W.Memo.fit(ms, List.append(&2, Dr.Todo, new, td)):
  match ms:
    case Nil{}:
      Unit{}
    case Con{m, rest}:
      (a, b) = h
      (memo.more(m, new, td, u, lo, d, a), list.more(rest, new, td, u, lo, d, b))

def memos.more(ms: Dr.Memos, +new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +d: R.True(W.Todos.go_down(List.append(&2, Dr.Todo, new, td), u, lo)), h: W.Memos.fit(ms, td)) -> W.Memos.fit(ms, List.append(&2, Dr.Todo, new, td)):
  match ms:
    case Dr.Memos.none{}:
      Unit{}
    case Dr.Memos.node{_, ms0, l, r}:
      (a, q) = h
      (b, c) = q
      (list.more(ms0, new, td, u, lo, d, a), (memos.more(l, new, td, u, lo, d, b), memos.more(r, new, td, u, lo, d, c)))
    case Dr.Memos.more{_, eq, l, r}:
      (a, q) = h
      (b, c) = q
      (memos.more(eq, new, td, u, lo, d, a), (memos.more(l, new, td, u, lo, d, b), memos.more(r, new, td, u, lo, d, c)))

def plain.more(pl: Maybe<&2, Nat>, +t: Dr.Tpl, +new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +d: R.True(W.Todos.go_down(List.append(&2, Dr.Todo, new, td), u, lo)), h: W.Plain.fits(pl, td, t)) ->
  W.Plain.fits(pl, List.append(&2, Dr.Todo, new, td), t):
  match pl:
    case None{}:
      Unit{}
    case Some{value}:
      G.find.append(new, td, u, lo, value, Dr.Tpl.plain(t), d, h)

def pick.fit(z: Bool, -a: Dr.Memos, -b: Dr.Memos, -td: List<&2, Dr.Todo>, x: W.Memos.fit(a, td), y: W.Memos.fit(b, td)) -> W.Memos.fit(Dr.Bit.pick(~Dr.Memos, z, u => a, u => b), td):
  match z:
    case False{}:
      y
    case True{}:
      x

def memos.put(ms: Dr.Memos, +b: U32, +h: U32, +m: Dr.Memo, -td: List<&2, Dr.Todo>, f: W.Memos.fit(ms, td), +k: W.Memo.fits(m, td)) -> W.Memos.fit(Dr.Memos.put(ms, b, h, m), td):
  match ms:
    case Dr.Memos.none{}:
      ((k, Unit{}), (Unit{}, Unit{}))
    case Dr.Memos.node{+i, +ms0, +lo, +hi}:
      Ki.p3.use(W.Memo.fit(ms0, td), W.Memos.fit(lo, td), W.Memos.fit(hi, td), W.Memos.fit(Dr.Memos.put(Dr.Memos.node{i, ms0, lo, hi}, b, h, m), td), f, fn => fl => fh =>
        pick.fit(U32.is_eq(i, h), Dr.Memos.node{i, Con{m, ms0}, lo, hi},
          Dr.Bit.pick(~Dr.Memos, Dr.Bit.is_zero(b), y => Dr.Memos.node{i, ms0, Dr.Memos.put(lo, U32.shr(b), h, m), hi}, y => Dr.Memos.node{i, ms0, lo, Dr.Memos.put(hi, U32.shr(b), h, m)}), td,
          ((k, fn), (fl, fh)),
          pick.fit(Dr.Bit.is_zero(b), Dr.Memos.node{i, ms0, Dr.Memos.put(lo, U32.shr(b), h, m), hi}, Dr.Memos.node{i, ms0, lo, Dr.Memos.put(hi, U32.shr(b), h, m)}, td,
            (fn, (memos.put(lo, U32.shr(b), h, m, td, fl, k), fh)), (fn, (fl, memos.put(hi, U32.shr(b), h, m, td, fh, k))))))
    case Dr.Memos.more{_, _, _, _}:
      ((k, Unit{}), (Unit{}, Unit{}))

def memos.split(ms: List<&2, Dr.Memo>, +n: Nat, -td: List<&2, Dr.Todo>, f: W.Memo.fit(ms, td)) -> W.Memos.fit(Dr.Memos.split(ms, n), td):
  match ms:
    case Nil{}:
      Unit{}
    case Con{+m, +rest}:
      Ki.p2.use(W.Memo.fits(m, td), W.Memo.fit(rest, td), W.Memos.fit(Dr.Memos.split(Con{m, rest}, n), td), f,
        k => g => memos.put(Dr.Memos.split(rest, n), Dr.Read.hash(Dr.Memo.read(m, n)), Dr.Read.hash(Dr.Memo.read(m, n)), m, td, memos.split(rest, n, td, g), k))

def memos.join(few: Bool, -h: U32, +n: Nat, +ms: List<&2, Dr.Memo>, +m: Dr.Memo, -lo: Dr.Memos, -hi: Dr.Memos, -td: List<&2, Dr.Todo>, k: W.Memo.fits(m, td), a: W.Memo.fit(ms, td), b: W.Memos.fit(lo, td), c: W.Memos.fit(hi, td)) ->
  W.Memos.fit(Dr.Memos.join(few, h, n, ms, m, lo, hi), td):
  match few:
    case True{}:
      ((k, a), (b, c))
    case False{}:
      (memos.split(Con{m, ms}, n, td, (k, a)), (b, c))

def memos.add(~limits: Cfg.Limits, ms: Dr.Memos, +b: U32, +r: Dr.Read, +n: Nat, +m: Dr.Memo, -td: List<&2, Dr.Todo>, f: W.Memos.fit(ms, td), +k: W.Memo.fits(m, td)) -> W.Memos.fit(Dr.Memos.add(~limits, ms, b, r, n, m), td):
  match ms:
    case Dr.Memos.none{}:
      ((k, Unit{}), (Unit{}, Unit{}))
    case Dr.Memos.node{+i, +ms0, +lo, +hi}:
      Ki.p3.use(W.Memo.fit(ms0, td), W.Memos.fit(lo, td), W.Memos.fit(hi, td), W.Memos.fit(Dr.Memos.add(~limits, Dr.Memos.node{i, ms0, lo, hi}, b, r, n, m), td), f, fn => fl => fh =>
        pick.fit(U32.is_eq(i, Dr.Read.hash(r)), Dr.Memos.join(Bool.or(Dr.Read.is_all(r), Nat.is_lt(List.length(&2, Dr.Memo, ms0), Cfg.limit(~Dr.Memos.limit(limits)))), i, n, ms0, m, lo, hi),
          Dr.Bit.pick(~Dr.Memos, Dr.Bit.is_zero(b), y => Dr.Memos.node{i, ms0, Dr.Memos.add(~limits, lo, U32.shr(b), r, n, m), hi}, y => Dr.Memos.node{i, ms0, lo, Dr.Memos.add(~limits, hi, U32.shr(b), r, n, m)}), td,
          memos.join(Bool.or(Dr.Read.is_all(r), Nat.is_lt(List.length(&2, Dr.Memo, ms0), Cfg.limit(~Dr.Memos.limit(limits)))), i, n, ms0, m, lo, hi, td, k, fn, fl, fh),
          pick.fit(Dr.Bit.is_zero(b), Dr.Memos.node{i, ms0, Dr.Memos.add(~limits, lo, U32.shr(b), r, n, m), hi}, Dr.Memos.node{i, ms0, lo, Dr.Memos.add(~limits, hi, U32.shr(b), r, n, m)}, td,
            (fn, (memos.add(~limits, lo, U32.shr(b), r, n, m, td, fl, k), fh)), (fn, (fl, memos.add(~limits, hi, U32.shr(b), r, n, m, td, fh, k))))))
    case Dr.Memos.more{+i, +eq, +lo, +hi}:
      Ki.p3.use(W.Memos.fit(eq, td), W.Memos.fit(lo, td), W.Memos.fit(hi, td), W.Memos.fit(Dr.Memos.add(~limits, Dr.Memos.more{i, eq, lo, hi}, b, r, n, m), td), f, fn => fl => fh =>
        pick.fit(U32.is_eq(i, Dr.Read.hash(r)), Dr.Memos.more{i, Dr.Memos.add(~limits, eq, Dr.Read.hash(Dr.Memo.read(m, n)), Dr.Memo.read(m, n), Nat.mul(4n, n), m), lo, hi},
          Dr.Bit.pick(~Dr.Memos, Dr.Bit.is_zero(b), y => Dr.Memos.more{i, eq, Dr.Memos.add(~limits, lo, U32.shr(b), r, n, m), hi}, y => Dr.Memos.more{i, eq, lo, Dr.Memos.add(~limits, hi, U32.shr(b), r, n, m)}), td,
          (memos.add(~limits, eq, Dr.Read.hash(Dr.Memo.read(m, n)), Dr.Memo.read(m, n), Nat.mul(4n, n), m, td, fn, k), (fl, fh)),
          pick.fit(Dr.Bit.is_zero(b), Dr.Memos.more{i, eq, Dr.Memos.add(~limits, lo, U32.shr(b), r, n, m), hi}, Dr.Memos.more{i, eq, lo, Dr.Memos.add(~limits, hi, U32.shr(b), r, n, m)}, td,
            (fn, (memos.add(~limits, lo, U32.shr(b), r, n, m, td, fl, k), fh)), (fn, (fl, memos.add(~limits, hi, U32.shr(b), r, n, m, td, fh, k))))))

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

def memo.num(~limits: Cfg.Limits, m: Dr.Memo, +t: Dr.Tpl, -td: List<&2, Dr.Todo>, h: R.True(Dr.Memo.is(~limits, m, t)), f: W.Memo.fits(m, td)) -> Num.fits(Dr.Memo.num(m), td, t):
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

def list.find(~limits: Cfg.Limits, ms: List<&2, Dr.Memo>, +t: Dr.Tpl, -td: List<&2, Dr.Todo>, f: W.Memo.fit(ms, td)) -> Hit.fits(Dr.Memo.find(~limits, ms, t), td, t):
  match ms:
    case Nil{}:
      Unit{}
    case Con{+m, +rest}:
      (a, b) = f
      hit.pick(Dr.Memo.is(~limits, m, t), Dr.Memo.num(m), Dr.Memo.find(~limits, rest, t), td, t, e => memo.num(~limits, m, t, td, e, a), list.find(~limits, rest, t, td, b))

def memos.find(~limits: Cfg.Limits, ms: Dr.Memos, +b: U32, +h: U32, +n: Nat, +t: Dr.Tpl, -td: List<&2, Dr.Todo>, f: W.Memos.fit(ms, td)) -> Hit.fits(Dr.Memos.find(~limits, ms, b, h, n, t), td, t):
  match ms:
    case Dr.Memos.none{}:
      Unit{}
    case Dr.Memos.node{+i, +ms0, +lo, +hi}:
      (fm, q) = f
      (fl, fh) = q
      find.if(U32.is_eq(i, h), Dr.Memo.find(~limits, ms0, t), Dr.Bit.pick(~Dr.Hit, Dr.Bit.is_zero(b), y => Dr.Memos.find(~limits, lo, U32.shr(b), h, n, t), y => Dr.Memos.find(~limits, hi, U32.shr(b), h, n, t)), td, t,
        list.find(~limits, ms0, t, td, fm),
        find.if(Dr.Bit.is_zero(b), Dr.Memos.find(~limits, lo, U32.shr(b), h, n, t), Dr.Memos.find(~limits, hi, U32.shr(b), h, n, t), td, t, memos.find(~limits, lo, U32.shr(b), h, n, t, td, fl), memos.find(~limits, hi, U32.shr(b), h, n, t, td, fh)))
    case Dr.Memos.more{+i, +eq, +lo, +hi}:
      (fm, q) = f
      (fl, fh) = q
      find.if(U32.is_eq(i, h), Dr.Memos.find(~limits, eq, Dr.Read.hash(Dr.Tpl.read(t, n)), Dr.Read.hash(Dr.Tpl.read(t, n)), Nat.mul(4n, n), t),
        Dr.Bit.pick(~Dr.Hit, Dr.Bit.is_zero(b), y => Dr.Memos.find(~limits, lo, U32.shr(b), h, n, t), y => Dr.Memos.find(~limits, hi, U32.shr(b), h, n, t)), td, t,
        memos.find(~limits, eq, Dr.Read.hash(Dr.Tpl.read(t, n)), Dr.Read.hash(Dr.Tpl.read(t, n)), Nat.mul(4n, n), t, td, fm),
        find.if(Dr.Bit.is_zero(b), Dr.Memos.find(~limits, lo, U32.shr(b), h, n, t), Dr.Memos.find(~limits, hi, U32.shr(b), h, n, t), td, t, memos.find(~limits, lo, U32.shr(b), h, n, t, td, fl), memos.find(~limits, hi, U32.shr(b), h, n, t, td, fh)))

# Numbers of templates
# --------------------

# the block u of r has the template h; t: the template of the block at hand; w0: the
# world before
def Placed.fits(r: Dr.Placed, -h: Dr.Tpl, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Placed{u, w}:
      R.P3(W.World.fits(w, t, lo), W.World.grows(w0, w), {W.Todos.find(W.World.todos(w), u) == Some{h} : Maybe<&2, Dr.Tpl>})

def world.find(~limits: Cfg.Limits, w: Dr.World, +h: Dr.Tpl, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Hit.fits(Dr.World.find(~limits, w, h), W.World.todos(w), h):
  match w:
    case Dr.World{u, ms, td, z, pl}:
      match f:
        case Tuple{fst, snd}:
          match snd:
            case Tuple{fst1, snd1}:
              memos.find(~limits, ms, Dr.Tpl.hash(h), Dr.Tpl.hash(h), Cfg.limit(~Dr.Read.first(limits)), h, td, fst1)

# w gets the block u of the template h
def new.of(~limits: Cfg.Limits, +u: Nat, +ms: Dr.Memos, +td: List<&2, Dr.Todo>, +z: Nat, +pl: Maybe<&2, Nat>, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, +d: R.True(W.Todos.go_down(Con{Dr.Todo{u, h}, td}, 1n+u, lo)), +e: {W.Todos.find(Con{Dr.Todo{u, h}, td}, u) == Some{h} : Maybe<&2, Dr.Tpl>},
  m: W.Memos.fit(ms, td), p: W.Plain.fits(pl, td, t)) -> Placed.fits(Dr.World.new(~limits, Dr.World{u, ms, td, z, pl}, h), h, t, lo, Dr.World{u, ms, td, z, pl}):
  ((d, (memos.add(~limits, ms, Dr.Tpl.hash(h), Dr.Read{Dr.Tpl.hash(h), False{}}, Cfg.limit(~Dr.Read.first(limits)), Dr.Memo.tpl{h, Some{u}}, Con{Dr.Todo{u, h}, td}, memos.more(ms, [Dr.Todo{u, h}], td, 1n+u, lo, d, m), e), plain.more(pl, t, [Dr.Todo{u, h}], td, 1n+u, lo, d, p))), (([Dr.Todo{u, h}], {==}), e))

def world.new(~limits: Cfg.Limits, w: Dr.World, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, f: W.World.fits(w, t, lo)) -> Placed.fits(Dr.World.new(~limits, w, h), h, t, lo, w):
  match w:
    case Dr.World{+u, +ms, +td, +z, +pl}:
      (d, q) = f
      (m, p) = q
      new.of(~limits, u, ms, td, z, pl, h, t, lo, K.and.i(Nat.is_eq(u, u), W.Todos.go_down(td, u, lo), Kt.eq.refl(u), d),
        (%Equal.sym(Bool, Nat.is_eq(u, u), True{}, Kt.eq.refl(u)) : {W.Todos.find.if(_, h, y => W.Todos.find(td, u)) == Some{h} : Maybe<&2, Dr.Tpl>}; {==}), m, p)

def place.of(~limits: Cfg.Limits, i: Dr.Hit, +w: Dr.World, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, f: W.World.fits(w, t, lo), k: Hit.fits(i, W.World.todos(w), h)) -> Placed.fits(Dr.World.place.of(~limits, i, w, h), h, t, lo, w):
  match i:
    case Dr.Hit.at{+u}:
      (f, (G.grows.refl(w), k))
    case Dr.Hit.none{}:
      world.new(~limits, w, h, t, lo, f)
    case Dr.Hit.open{}:
      world.new(~limits, w, h, t, lo, f)

def place.go(~limits: Cfg.Limits, +w: Dr.World, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, +f: W.World.fits(w, t, lo)) -> Placed.fits(Dr.World.place(~limits, w, h), h, t, lo, w):
  place.of(~limits, Dr.World.find(~limits, w, h), w, h, t, lo, f, world.find(~limits, w, h, t, lo, f))

# Shared states
# -------------

# r has the blocks of the world w0
def Acted.same(r: Dr.Acted, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Acted{_, w}:
      R.P2(W.World.fits(w, t, lo), {W.World.todos(w) == W.World.todos(w0) : List<&2, Dr.Todo>})

def world.memo(~limits: Cfg.Limits, w: Dr.World, +h: U32, +m: Dr.Memo, -a: Dr.Act, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo), k: W.Memo.fits(m, W.World.todos(w))) -> Acted.same(Dr.Acted{a, Dr.World.memo(~limits, w, h, m)}, t, lo, w):
  match w:
    case Dr.World{u, ms, td, z, pl}:
      {\{Tuple: f1 => f2 => {\{Tuple: f21 => f22 => Tuple{Tuple{f1, Tuple{memos.add(~limits, ms, h, Dr.Read{h, False{}}, Cfg.limit(~Dr.Read.first(limits)), m, td, f21, k), f22}}, {==}}} : R.P2(W.Memos.fit(ms, td), W.Plain.fits(pl, td, t)) -> Acted.same(Dr.Acted{a, Dr.World.memo(~limits, Dr.World{u, ms, td, z, pl}, h, m)}, t, lo, Dr.World{u, ms, td, z, pl})}(f2)} : W.World.fits(Dr.World{u, ms, td, z, pl}, t, lo) -> Acted.same(Dr.Acted{a, Dr.World.memo(~limits, Dr.World{u, ms, td, z, pl}, h, m)}, t, lo, Dr.World{u, ms, td, z, pl})}(f)

def go.same(~limits: Cfg.Limits, copy: Bool, +s: Dr.St, +t1: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.go(~limits, copy, s, t1, as, w), t, lo, w):
  match copy:
    case True{}:
      (f, {==})
    case False{}:
      (f, {==})

def recall.hit(~limits: Cfg.Limits, i: Dr.Hit, +s: Dr.St, +t1: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.hit(~limits, i, s, t1, as, w), t, lo, w):
  match i:
    case Dr.Hit.none{}:
      world.memo(~limits, w, Dr.Tpl.hash(t1), Dr.Memo.tpl{t1, None{}}, Dr.Act.step{Dr.St.shared(s, False{})}, t, lo, f, Unit{})
    case Dr.Hit.open{}:
      go.same(~limits, Dr.Recall.copies(~limits, s, w), s, t1, as, w, t, lo, f)
    case Dr.Hit.at{_}:
      go.same(~limits, Dr.Recall.copies(~limits, s, w), s, t1, as, w, t, lo, f)

def boxes.same(~limits: Cfg.Limits, copy: Bool, +s: Dr.St, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.boxes(~limits, copy, s, w), t, lo, w):
  match copy:
    case True{}:
      (f, {==})
    case False{}:
      (f, {==})

def recall.box(~limits: Cfg.Limits, i: Dr.Hit, +s: Dr.St, +t1: Dr.Tpl, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.box(~limits, i, s, t1, w), t, lo, w):
  match i:
    case Dr.Hit.none{}:
      world.memo(~limits, w, Dr.Tpl.hash(t1), Dr.Memo.tpl{t1, None{}}, Dr.Act.step{Dr.St.shared(s, False{})}, t, lo, f, Unit{})
    case Dr.Hit.open{}:
      boxes.same(~limits, Dr.Recall.copies(~limits, s, w), s, w, t, lo, f)
    case Dr.Hit.at{_}:
      boxes.same(~limits, Dr.Recall.copies(~limits, s, w), s, w, t, lo, f)

def recall.if(~limits: Cfg.Limits, few: Bool, +s: Dr.St, +t1: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.if(~limits, few, s, t1, as, w), t, lo, w):
  match few:
    case True{}:
      recall.hit(~limits, Dr.World.find(~limits, w, t1), s, t1, as, w, t, lo, f)
    case False{}:
      recall.box(~limits, Dr.World.find(~limits, w, t1), s, t1, w, t, lo, f)

def recall.made(~limits: Cfg.Limits, m: Dr.Made, +s: Dr.St, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.made(~limits, m, s, w), t, lo, w):
  match m:
    case Dr.Made.ok{+t1, +as}:
      recall.if(~limits, Nat.is_le(List.length(&2, Fl.Atom, as), Cfg.limit(~Dr.Jump.limit(limits))), s, t1, as, w, t, lo, f)
    case Dr.Made.miss{_, _}:
      (f, {==})
    case Dr.Made.no{}:
      (f, {==})

def recall.of(~limits: Cfg.Limits, there: Bool, +s: Dr.St, +r: Dr.St, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.of(~limits, there, s, r, w), t, lo, w):
  match there:
    case False{}:
      world.memo(~limits, w, Dr.St.hash(r), Dr.Memo.raw{r}, Dr.Act.step{Dr.St.shared(s, False{})}, t, lo, f, Unit{})
    case True{}:
      recall.made(~limits, Dr.St.made(~limits, r), s, w, t, lo, f)

def recall.go(~limits: Cfg.Limits, +s: Dr.St, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.World.recall(~limits, s, w), t, lo, w):
  recall.of(~limits, Dr.World.has(w, Dr.St.hash(Dr.St.topped(~limits, s))), s, Dr.St.topped(~limits, s), w, t, lo, f)

# The laws
# --------

def W.place.fits(limits, w, h, t, lo, f, u, w2, e):
  %e : Placed.fits(_, h, t, lo, w)
  place.go(~limits, w, h, t, lo, f)

def W.recall.fits(limits, s, w, t, lo, f, a, w2, e):
  %e : Acted.same(_, t, lo, w)
  recall.go(~limits, s, w, t, lo, f)
