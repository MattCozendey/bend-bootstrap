# Drive: what the World says of the blocks is true
# ================================================
#
# Laws place.fits and recall.fits. The hashes only say where a memo is: what a memo says
# is compared as a whole.

import Base
import ../../Flow/impl.bend as Fl
import ../../Naive/proofs/kit.bend as K
import ../impl.bend as Dr
import ./rel.bend as R
import ./run_spec.bend as W
import ./world_eq.bend as Eq
import ./world_grows.bend as G
import ./code_kit.bend as Ki
import ../../../Shared/proofs/split.bend as By

# Memos
# -----

# what the memos say of the blocks td stays true with the new ones

def list.more(ms: List<&2, Dr.Memo>, +new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, +d: R.True(W.Todos.go_down(List.append(&2, Dr.Todo, new, td), u, lo)), h: W.Memo.fit(ms, td)) -> W.Memo.fit(ms, List.append(&2, Dr.Todo, new, td)):
  match ms:
    case Nil{}:
      Unit{}
    case Con{m, rest}:
      (a, b) = h
      ({\{Dr.Memo.raw: _ => h2 => Unit{}; \{Dr.Memo.tpl: t => \{None: h2 => Unit{}; \{Some: value => h2 => G.find.append(new, td, u, lo, value, t, d, h2); \{}}}; \{}}} : @m2: Dr.Memo -> @h2: W.Memo.fits(m2, td) -> W.Memo.fits(m2, List.append(&2, Dr.Todo, new, td))}(m, a), list.more(rest, new, td, u, lo, d, b))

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
      Ki.p3.use(W.Memo.fit(ms0, td), W.Memos.fit(lo, td), W.Memos.fit(hi, td), W.Memos.fit(Dr.Memos.put(ms, b, h, m), td), f, fn => fl => fh =>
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
      Ki.p2.use(W.Memo.fits(m, td), W.Memo.fit(rest, td), W.Memos.fit(Dr.Memos.split(ms, n), td), f,
        k => g => memos.put(Dr.Memos.split(rest, n), Dr.Read.hash(Dr.Memo.read(m, n)), Dr.Read.hash(Dr.Memo.read(m, n)), m, td, memos.split(rest, n, td, g), k))

def memos.add(ms: Dr.Memos, +b: U32, +r: Dr.Read, +n: Nat, +m: Dr.Memo, -td: List<&2, Dr.Todo>, f: W.Memos.fit(ms, td), +k: W.Memo.fits(m, td)) -> W.Memos.fit(Dr.Memos.add(ms, b, r, n, m), td):
  match ms:
    case Dr.Memos.none{}:
      ((k, Unit{}), (Unit{}, Unit{}))
    case Dr.Memos.node{+i, +ms0, +lo, +hi}:
      Ki.p3.use(W.Memo.fit(ms0, td), W.Memos.fit(lo, td), W.Memos.fit(hi, td), W.Memos.fit(Dr.Memos.add(ms, b, r, n, m), td), f, fn => fl => fh =>
        pick.fit(U32.is_eq(i, Dr.Read.hash(r)), Dr.Memos.join(Bool.or(Dr.Read.is_all(r), Nat.is_lt(List.length(&2, Dr.Memo, ms0), Dr.Memos.limit())), i, n, ms0, m, lo, hi),
          Dr.Bit.pick(~Dr.Memos, Dr.Bit.is_zero(b), y => Dr.Memos.node{i, ms0, Dr.Memos.add(lo, U32.shr(b), r, n, m), hi}, y => Dr.Memos.node{i, ms0, lo, Dr.Memos.add(hi, U32.shr(b), r, n, m)}), td,
          By.bool(Bool.or(Dr.Read.is_all(r), Nat.is_lt(List.length(&2, Dr.Memo, ms0), Dr.Memos.limit())), few => W.Memos.fit(Dr.Memos.join(few, i, n, ms0, m, lo, hi), td), ((k, fn), (fl, fh)), (memos.split(Con{m, ms0}, n, td, (k, fn)), (fl, fh))),
          pick.fit(Dr.Bit.is_zero(b), Dr.Memos.node{i, ms0, Dr.Memos.add(lo, U32.shr(b), r, n, m), hi}, Dr.Memos.node{i, ms0, lo, Dr.Memos.add(hi, U32.shr(b), r, n, m)}, td,
            (fn, (memos.add(lo, U32.shr(b), r, n, m, td, fl, k), fh)), (fn, (fl, memos.add(hi, U32.shr(b), r, n, m, td, fh, k))))))
    case Dr.Memos.more{+i, +eq, +lo, +hi}:
      Ki.p3.use(W.Memos.fit(eq, td), W.Memos.fit(lo, td), W.Memos.fit(hi, td), W.Memos.fit(Dr.Memos.add(ms, b, r, n, m), td), f, fn => fl => fh =>
        pick.fit(U32.is_eq(i, Dr.Read.hash(r)), Dr.Memos.more{i, Dr.Memos.add(eq, Dr.Read.hash(Dr.Memo.read(m, n)), Dr.Memo.read(m, n), Nat.mul(4n, n), m), lo, hi},
          Dr.Bit.pick(~Dr.Memos, Dr.Bit.is_zero(b), y => Dr.Memos.more{i, eq, Dr.Memos.add(lo, U32.shr(b), r, n, m), hi}, y => Dr.Memos.more{i, eq, lo, Dr.Memos.add(hi, U32.shr(b), r, n, m)}), td,
          (memos.add(eq, Dr.Read.hash(Dr.Memo.read(m, n)), Dr.Memo.read(m, n), Nat.mul(4n, n), m, td, fn, k), (fl, fh)),
          pick.fit(Dr.Bit.is_zero(b), Dr.Memos.more{i, eq, Dr.Memos.add(lo, U32.shr(b), r, n, m), hi}, Dr.Memos.more{i, eq, lo, Dr.Memos.add(hi, U32.shr(b), r, n, m)}, td,
            (fn, (memos.add(lo, U32.shr(b), r, n, m, td, fl, k), fh)), (fn, (fl, memos.add(hi, U32.shr(b), r, n, m, td, fh, k))))))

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
    case Dr.Memo.tpl{_, None{}}:
      Unit{}
    case Dr.Memo.tpl{+t2, Some{+n}}:
      %Eq.tpl.eq(t2, t, h) : {W.Todos.find(td, n) == Some{_} : Maybe<&2, Dr.Tpl>}
      f

def find.if(z: Bool, -l: Dr.Hit, -r: Dr.Hit, -td: List<&2, Dr.Todo>, -t: Dr.Tpl, a: Hit.fits(l, td, t), b: Hit.fits(r, td, t)) -> Hit.fits(Dr.Bit.pick(~Dr.Hit, z, y => l, y => r), td, t):
  match z:
    case False{}:
      b
    case True{}:
      a

def list.find(ms: List<&2, Dr.Memo>, +t: Dr.Tpl, -td: List<&2, Dr.Todo>, f: W.Memo.fit(ms, td)) -> Hit.fits(Dr.Memo.find(ms, t), td, t):
  match ms:
    case Nil{}:
      Unit{}
    case Con{+m, +rest}:
      (a, b) = f
      {\{False: u2 => +r2 => k2 => f2 => f2; \{True: \{None: \{Dr.Hit.none: k2 => f2 => Unit{}; \{Dr.Hit.open: k2 => f2 => Unit{}; \{Dr.Hit.at: _ => k2 => f2 => f2; \{}}}}; \{Some: _ => +r2 => k2 => f2 => k2({==}); \{}}}; \{}}} : @same2: Bool -> @u2: Maybe<&2, Nat> -> @+r2: Dr.Hit -> @k2: (@e2: R.True(same2) -> Num.fits(u2, td, t)) -> @f2: Hit.fits(r2, td, t) -> Hit.fits(Dr.Hit.pick(same2, u2, x => r2), td, t)}(Dr.Memo.is(m, t), Dr.Memo.num(m), Dr.Memo.find(rest, t), e => memo.num(m, t, td, e, a), list.find(rest, t, td, b))

def memos.find(ms: Dr.Memos, +b: U32, +h: U32, +n: Nat, +t: Dr.Tpl, -td: List<&2, Dr.Todo>, f: W.Memos.fit(ms, td)) -> Hit.fits(Dr.Memos.find(ms, b, h, n, t), td, t):
  match ms:
    case Dr.Memos.none{}:
      Unit{}
    case Dr.Memos.node{+i, +ms0, +lo, +hi}:
      (fm, q) = f
      (fl, fh) = q
      find.if(U32.is_eq(i, h), Dr.Memo.find(ms0, t), Dr.Bit.pick(~Dr.Hit, Dr.Bit.is_zero(b), y => Dr.Memos.find(lo, U32.shr(b), h, n, t), y => Dr.Memos.find(hi, U32.shr(b), h, n, t)), td, t,
        list.find(ms0, t, td, fm),
        find.if(Dr.Bit.is_zero(b), Dr.Memos.find(lo, U32.shr(b), h, n, t), Dr.Memos.find(hi, U32.shr(b), h, n, t), td, t, memos.find(lo, U32.shr(b), h, n, t, td, fl), memos.find(hi, U32.shr(b), h, n, t, td, fh)))
    case Dr.Memos.more{+i, +eq, +lo, +hi}:
      (fm, q) = f
      (fl, fh) = q
      find.if(U32.is_eq(i, h), Dr.Memos.find(eq, Dr.Read.hash(Dr.Tpl.read(t, n)), Dr.Read.hash(Dr.Tpl.read(t, n)), Nat.mul(4n, n), t),
        Dr.Bit.pick(~Dr.Hit, Dr.Bit.is_zero(b), y => Dr.Memos.find(lo, U32.shr(b), h, n, t), y => Dr.Memos.find(hi, U32.shr(b), h, n, t)), td, t,
        memos.find(eq, Dr.Read.hash(Dr.Tpl.read(t, n)), Dr.Read.hash(Dr.Tpl.read(t, n)), Nat.mul(4n, n), t, td, fm),
        find.if(Dr.Bit.is_zero(b), Dr.Memos.find(lo, U32.shr(b), h, n, t), Dr.Memos.find(hi, U32.shr(b), h, n, t), td, t, memos.find(lo, U32.shr(b), h, n, t, td, fl), memos.find(hi, U32.shr(b), h, n, t, td, fh)))

# Numbers of templates
# --------------------

# the block u of r has the template h; t: the template of the block at hand; w0: the
# world before
def Placed.fits(r: Dr.Placed, -h: Dr.Tpl, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Placed{u, w}:
      R.P3(W.World.fits(w, t, lo), W.World.grows(w0, w), {W.Todos.find(W.World.todos(w), u) == Some{h} : Maybe<&2, Dr.Tpl>})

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

def world.new(w: Dr.World, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, f: W.World.fits(w, t, lo)) -> Placed.fits(Dr.World.new(w, h), h, t, lo, w):
  match w:
    case Dr.World{+u, +ms, +td, +z, +pl}:
      (+d, q) = f
      (m, p) = q
      ((K.and.i(Nat.is_eq(u, u), W.Todos.go_down(td, u, lo), nat.same(u), d), (memos.add(ms, Dr.Tpl.hash(h), Dr.Read{Dr.Tpl.hash(h), False{}}, Dr.Read.first(), Dr.Memo.tpl{h, Some{u}}, Con{Dr.Todo{u, h}, td}, memos.more(ms, [Dr.Todo{u, h}], td, 1n+u, lo, K.and.i(Nat.is_eq(u, u), W.Todos.go_down(td, u, lo), nat.same(u), d), m), (%Equal.sym(Bool, Nat.is_eq(u, u), True{}, nat.same(u)) : {W.Todos.find.if(_, h, y => W.Todos.find(td, u)) == Some{h} : Maybe<&2, Dr.Tpl>}; {==})), By.maybe(Nat, pl, pl2 => @h2: W.Plain.fits(pl2, td, t) -> W.Plain.fits(pl2, List.append(&2, Dr.Todo, [Dr.Todo{u, h}], td), t), h2 => Unit{}, value => h2 => G.find.append([Dr.Todo{u, h}], td, 1n+u, lo, value, Dr.Tpl.plain(t), K.and.i(Nat.is_eq(u, u), W.Todos.go_down(td, u, lo), nat.same(u), d), h2))(p))), (([Dr.Todo{u, h}], {==}), (%Equal.sym(Bool, Nat.is_eq(u, u), True{}, nat.same(u)) : {W.Todos.find.if(_, h, y => W.Todos.find(td, u)) == Some{h} : Maybe<&2, Dr.Tpl>}; {==})))

def place.go(+w: Dr.World, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, +f: W.World.fits(w, t, lo)) -> Placed.fits(Dr.World.place(w, h), h, t, lo, w):
  {\{Dr.Hit.at: _ => k2 => (f, (G.grows.refl(w), k2)); \{Dr.Hit.none: k2 => world.new(w, h, t, lo, f); \{Dr.Hit.open: k2 => world.new(w, h, t, lo, f); \{}}}} : @i2: Dr.Hit -> @k2: Hit.fits(i2, W.World.todos(w), h) -> Placed.fits(Dr.World.place.of(i2, w, h), h, t, lo, w)}(Dr.World.find(w, h), {\{Dr.World: _ => ms => td => _ => _ => \{Tuple: _ => \{Tuple: fst1 => _ => memos.find(ms, Dr.Tpl.hash(h), Dr.Tpl.hash(h), Dr.Read.first(), h, td, fst1); \{}}; \{}}; \{}} : @w2: Dr.World -> @f2: W.World.fits(w2, t, lo) -> Hit.fits(Dr.World.find(w2, h), W.World.todos(w2), h)}(w, f))

# Shared states
# -------------

# r has the blocks of the world w0
def Acted.same(r: Dr.Acted, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Acted{_, w}:
      R.P2(W.World.fits(w, t, lo), {W.World.todos(w) == W.World.todos(w0) : List<&2, Dr.Todo>})

def world.memo(w: Dr.World, +h: U32, +m: Dr.Memo, -a: Dr.Act, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo), k: W.Memo.fits(m, W.World.todos(w))) -> Acted.same(Dr.Acted{a, Dr.World.memo(w, h, m)}, t, lo, w):
  match w:
    case Dr.World{_, ms, td, _, pl}:
      {\{Tuple: f1 => f2 => {\{Tuple: f21 => f22 => Tuple{Tuple{f1, Tuple{memos.add(ms, h, Dr.Read{h, False{}}, Dr.Read.first(), m, td, f21, k), f22}}, {==}}} : R.P2(W.Memos.fit(ms, td), W.Plain.fits(pl, td, t)) -> Acted.same(Dr.Acted{a, Dr.World.memo(w, h, m)}, t, lo, w)}(f2)} : W.World.fits(w, t, lo) -> Acted.same(Dr.Acted{a, Dr.World.memo(w, h, m)}, t, lo, w)}(f)

def go.same(copy: Bool, +s: Dr.St, +t1: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.go(copy, s, t1, as, w), t, lo, w):
  match copy:
    case True{}:
      (f, {==})
    case False{}:
      (f, {==})

def boxes.same(copy: Bool, +s: Dr.St, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Acted.same(Dr.Recall.boxes(copy, s, w), t, lo, w):
  match copy:
    case True{}:
      (f, {==})
    case False{}:
      (f, {==})

def recall.go(+s: Dr.St, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, +f: W.World.fits(w, t, lo)) -> Acted.same(Dr.World.recall(s, w), t, lo, w):
  By.bool(Dr.World.has(w, Dr.St.hash(Dr.St.topped(s))), there => Acted.same(Dr.Recall.of(there, s, Dr.St.topped(s), w), t, lo, w), {\{Dr.Made.ok: +t1 => +as => By.bool(Nat.is_le(List.length(&2, Fl.Atom, as), Dr.Jump.limit()), few => Acted.same(Dr.Recall.if(few, s, t1, as, w), t, lo, w), {\{Dr.Hit.none: world.memo(w, Dr.Tpl.hash(t1), Dr.Memo.tpl{t1, None{}}, Dr.Act.step{Dr.St.shared(s, False{})}, t, lo, f, Unit{}); \{Dr.Hit.open: go.same(Dr.Recall.copies(s, w), s, t1, as, w, t, lo, f); \{Dr.Hit.at: _ => go.same(Dr.Recall.copies(s, w), s, t1, as, w, t, lo, f); \{}}}} : @i2: Dr.Hit -> Acted.same(Dr.Recall.hit(i2, s, t1, as, w), t, lo, w)}(Dr.World.find(w, t1)), {\{Dr.Hit.none: world.memo(w, Dr.Tpl.hash(t1), Dr.Memo.tpl{t1, None{}}, Dr.Act.step{Dr.St.shared(s, False{})}, t, lo, f, Unit{}); \{Dr.Hit.open: boxes.same(Dr.Recall.copies(s, w), s, w, t, lo, f); \{Dr.Hit.at: _ => boxes.same(Dr.Recall.copies(s, w), s, w, t, lo, f); \{}}}} : @i3: Dr.Hit -> Acted.same(Dr.Recall.box(i3, s, t1, w), t, lo, w)}(Dr.World.find(w, t1))); \{Dr.Made.miss: _ => _ => (f, {==}); \{Dr.Made.no: (f, {==}); \{}}}} : @m2: Dr.Made -> Acted.same(Dr.Recall.made(m2, s, w), t, lo, w)}(Dr.St.made(Dr.St.topped(s))), world.memo(w, Dr.St.hash(Dr.St.topped(s)), Dr.Memo.raw{Dr.St.topped(s)}, Dr.Act.step{Dr.St.shared(s, False{})}, t, lo, f, Unit{}))

# The laws
# --------

def W.place.fits(w, h, t, lo, f, u, w2, e):
  %e : Placed.fits(_, h, t, lo, w)
  place.go(w, h, t, lo, f)

def W.recall.fits(s, w, t, lo, f, a, w2, e):
  %e : Acted.same(_, t, lo, w)
  recall.go(s, w, t, lo, f)
