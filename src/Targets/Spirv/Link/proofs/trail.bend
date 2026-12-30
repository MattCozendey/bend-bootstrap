# Slot histories of an incremental link
# =====================================
#
# A resize can move old addresses. When shifted stays false, every write either
# keeps the layout or appends a new name. Record that distinction at the point
# where the runtime decides it, including the bound on each overwritten slot.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/place_laws.bend as La
import ../../../shared/proofs/place_names.bend as Pn
import ../../../shared/label.bend as Lb
import ../../../shared/backend.bend as Be
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../edit.bend as Ed
import ./edit.bend as J

# The index is stable across resizes
# ----------------------------------

type Index<-ks: Nm.Trie<Nat>, -c: Nat> is Data:
  Index.empty{keys: {Nm.Trie.empty{} == ks : Nm.Trie<Nat>}, count: {0n == c : Nat}}
  Index.add{old: Nm.Trie<Nat>, i: Nat, k: Pn.Key(), prev: Index<old, i>,
    keys: {Nm.Trie.set(Nat, k, Some{i}, old) == ks : Nm.Trie<Nat>}, count: {1n+i == c : Nat}}

def below.add(b: Bool, +ks: Nm.Trie<Nat>, +c: Nat, +k: Pn.Key(), +j: Pn.Key(),
  e: {Sd.Name.is_eq(k, j) == b : Bool}, h: Pn.Below(Nm.Trie.get(Nat, k, ks), c)) ->
  Pn.Below(Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{c}, ks)), 1n+c):
  match b:
    case True{}:
      %Equal.sym(Pn.Key(), k, j, Np.name.eq(k, j, e)) : Pn.Below(Nm.Trie.get(Nat, _, Nm.Trie.set(Nat, j, Some{c}, ks)), 1n+c)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, j, Nm.Trie.set(Nat, j, Some{c}, ks)), Some{c}, Np.get.same(Nat, j, Some{c}, ks)) : Pn.Below(_, 1n+c)
      Pn.lt.next(c)
    case False{}:
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{c}, ks)), Nm.Trie.get(Nat, k, ks), Np.get.other(Nat, k, j, Some{c}, ks, e)) : Pn.Below(_, 1n+c)
      Pn.below.more(Nm.Trie.get(Nat, k, ks), c, h)

def index.below(-ks: Nm.Trie<Nat>, -c: Nat, +k: Pn.Key(), h: Index<ks, c>) ->
  Pn.Below(Nm.Trie.get(Nat, k, ks), c):
  match h:
    case Index.empty{e, f}:
      %e : Pn.Below(Nm.Trie.get(Nat, k, _), c)
      %f : Pn.Below(Nm.Trie.get(Nat, k, Nm.Trie.empty{}), _)
      Unit{}
    case Index.add{+old, +i, +j, prev, e, f}:
      %e : Pn.Below(Nm.Trie.get(Nat, k, _), c)
      %f : Pn.Below(Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{i}, old)), _)
      below.add(Sd.Name.is_eq(k, j), old, i, k, j, {==}, index.below(old, i, k, prev))

def Indexed(p: Pl.Places) -> Data:
  match p:
    case Pl.Places{ks, +t}: K.P2(La.Ok(t), Index<ks, Pl.Sums.count(t)>)

def indexed.none() -> Indexed(Pl.Places.none()):
  (Unit{}, Index.empty{{==}, {==}})

def indexed.below(p: Pl.Places, +k: Pn.Key(), h: Indexed(p)) ->
  Pn.Below(Ed.Places.slot(p, k), Ed.Places.count(p)):
  match p h:
    case Pl.Places{ks, t} Tuple{_, w}: index.below(ks, Pl.Sums.count(t), k, w)

def indexed.add(p: Pl.Places, +k: Pn.Key(), +n: U32, h: Indexed(p)) ->
  Indexed(Pl.Places.add(p, k, n)):
  match p h:
    case Pl.Places{+ks, +t} Tuple{+ok, w}:
      (La.ok.add(t, n, ok), Index.add{ks, Pl.Sums.count(t), k, w, {==}, Equal.sym(Nat, Pl.Sums.count(Pl.Sums.add(t, n)), 1n+Pl.Sums.count(t), Pn.len.add(t, n, ok))})

def indexed.resize(same: Bool, p: Pl.Places, +j: Nat, +n: U32, h: Indexed(p)) ->
  Indexed(Ed.Places.resize(same, p, j, n)):
  match same:
    case True{}: h
    case False{}:
      match p h:
        case Pl.Places{ks, +t} Tuple{+ok, w}:
          +u = Pl.Sums.set(t, j, n)
          +g = La.ok.set(t, j, n, ok)
          +e = Pn.sized.count(t, u, j, n, ok, g, La.set.is(t, j, n, ok))
          (g, (%Equal.sym(Nat, Pl.Sums.count(u), Pl.Sums.count(t), e) : Index<ks, _>; w))

def count.add(p: Pl.Places, +k: Pn.Key(), +n: U32, h: Indexed(p)) ->
  {Ed.Places.count(Pl.Places.add(p, k, n)) == 1n+Ed.Places.count(p) : Nat}:
  match p h:
    case Pl.Places{_, +t} Tuple{ok, _}: Pn.len.add(t, n, ok)

# Only fixed writes and appends survive the shift check
# -----------------------------------------------------

type Slots is Data:
  Slots{places: Pl.Places, bodies: Ed.Bodies.Tree(), dirty: List<&2, Nat>}

type Trail<-old: Slots, -now: Slots> is Data:
  Trail.init{p: Pl.Places, t: Ed.Bodies.Tree(), start: {Slots{p, t, Nil{}} == old : Slots}, end: {Slots{p, t, Nil{}} == now : Slots}}
  Trail.write{p: Pl.Places, t: Ed.Bodies.Tree(), js: List<&2, Nat>, j: Nat, b: Maybe<&2, Cd.Body>,
    prev: Trail<old, Slots{p, t, js}>, bound: {Nat.is_lt(j, Ed.Places.count(p)) == True{} : Bool},
    end: {Slots{p, Ed.Bodies.set(t, j, b), Con{j, js}} == now : Slots}}
  Trail.append{p: Pl.Places, t: Ed.Bodies.Tree(), js: List<&2, Nat>, k: Pn.Key(), n: U32, b: Cd.Body,
    prev: Trail<old, Slots{p, t, js}>, valid: Indexed(p), absent: {Ed.Places.slot(p, k) == None{} : Maybe<&2, Nat>},
    end: {Slots{Pl.Places.add(p, k, n), Ed.Bodies.set(t, Ed.Places.count(p), Some{b}), Con{Ed.Places.count(p), js}} == now : Slots}}

def History(-old: Slots, shifted: Bool, -s: Slots) -> Data:
  match shifted:
    case True{}: Unit
    case False{}: Trail<old, s>

def Valid(-old: Slots, d: Ed.Delta) -> Data:
  match d:
    case Ed.Delta{+p, _, t, shifted, js}: K.P2(Indexed(p), History(old, shifted, Slots{p, t, js}))

def valid.init(+p: Pl.Places, l: Lb.Labels, +t: Ed.Bodies.Tree(), h: Indexed(p)) ->
  Valid(Slots{p, t, Nil{}}, Ed.Delta.init(p, l, t)):
  (h, Trail.init{p, t, {==}, {==}})

def history.write(-old: Slots, shifted: Bool, same: Bool, removed: Bool, +p: Pl.Places, +t: Ed.Bodies.Tree(),
  +js: List<&2, Nat>, +j: Nat, +b: Maybe<&2, Cd.Body>, h: History(old, shifted, Slots{p, t, js}), hj: {Nat.is_lt(j, Ed.Places.count(p)) == True{} : Bool}) ->
  History(old, shifted || Bool.not(same) || removed, Slots{Ed.Places.resize(same, p, j, Ed.Body.size(b)), Ed.Bodies.set(t, j, b), Con{j, js}}):
  match shifted same removed:
    case False{} True{} False{}: Trail.write{p, t, js, j, b, h, hj, {==}}
    case False{} True{} True{}: Unit{}
    case False{} False{} _: Unit{}
    case True{} _ _: Unit{}

def valid.write(-old: Slots, +p: Pl.Places, l: Lb.Labels, +t: Ed.Bodies.Tree(), +shifted: Bool, +js: List<&2, Nat>,
  +j: Nat, +b: Maybe<&2, Cd.Body>, h: Valid(old, Ed.Delta{p, l, t, shifted, js}), hj: {Nat.is_lt(j, Ed.Places.count(p)) == True{} : Bool}) ->
  Valid(old, Ed.Delta.write(j, b, Ed.Delta{p, l, t, shifted, js})):
  match h:
    case Tuple{idx, prev}:
      +before = Ed.Bodies.get(t, j)
      +same = U32.is_eq(Ed.Body.size(before), Ed.Body.size(b))
      +removed = Maybe.is_some(&2, Cd.Body, before) && Maybe.is_none(&2, Cd.Body, b)
      (indexed.resize(same, p, j, Ed.Body.size(b), idx), history.write(old, shifted, same, removed, p, t, js, j, b, prev, hj))

def history.append(-old: Slots, shifted: Bool, +p: Pl.Places, +t: Ed.Bodies.Tree(), +js: List<&2, Nat>, +k: Pn.Key(),
  +n: U32, +b: Cd.Body, h: History(old, shifted, Slots{p, t, js}), idx: Indexed(p), e: {Ed.Places.slot(p, k) == None{} : Maybe<&2, Nat>}) ->
  History(old, shifted, Slots{Pl.Places.add(p, k, n), Ed.Bodies.set(t, Ed.Places.count(p), Some{b}), Con{Ed.Places.count(p), js}}):
  match shifted:
    case True{}: Unit{}
    case False{}: Trail.append{p, t, js, k, n, b, h, idx, e, {==}}

def valid.put.at(-old: Slots, +p: Pl.Places, +l: Lb.Labels, +t: Ed.Bodies.Tree(), +shifted: Bool, +js: List<&2, Nat>,
  i: Maybe<&2, Nat>, +k: Pn.Key(), +b: Cd.Body, +n: U32, e: {Ed.Places.slot(p, k) == i : Maybe<&2, Nat>},
  +h: Valid(old, Ed.Delta{p, l, t, shifted, js}), hi: Pn.Below(i, Ed.Places.count(p))) ->
  Valid(old, Ed.Delta.put.at(i, k, b, n, Ed.Delta{p, l, t, shifted, js})):
  match i:
    case Some{+j}: valid.write(old, p, l, t, shifted, js, j, Some{b}, h, hi)
    case None{}:
      match h:
        case Tuple{+idx, prev}:
          (indexed.add(p, k, n, idx), history.append(old, shifted, p, t, js, k, n, b, prev, idx, e))

def valid.put(-old: Slots, b: Cd.Body, d: Ed.Delta, +h: Valid(old, d)) -> Valid(old, Ed.Delta.put.body(b, d)):
  match b d:
    case Cd.Body{+f, +a, +n, +ws} Ed.Delta{+p, +l, +t, +shifted, +js}:
      match h:
        case Tuple{+idx, prev}:
          +k = Lk.Fn.key(f)
          valid.put.at(old, p, Lk.Labels.words(ws, l), t, shifted, js, Ed.Places.slot(p, k), k, Cd.Body{f, a, n, ws}, n, {==}, (idx, prev), indexed.below(p, k, idx))

def valid.drop.at(-old: Slots, +p: Pl.Places, +l: Lb.Labels, +t: Ed.Bodies.Tree(), +shifted: Bool, +js: List<&2, Nat>,
  i: Maybe<&2, Nat>, h: Valid(old, Ed.Delta{p, l, t, shifted, js}), hi: Pn.Below(i, Ed.Places.count(p))) ->
  Valid(old, Ed.Delta.drop.at(i, Ed.Delta{p, l, t, shifted, js})):
  match i:
    case Some{+j}: valid.write(old, p, l, t, shifted, js, j, None{}, h, hi)
    case None{}: h

def valid.drop(-old: Slots, b: Cd.Body, d: Ed.Delta, h: Valid(old, d)) -> Valid(old, Ed.Delta.drop.body(b, d)):
  match b d h:
    case Cd.Body{+f, _, _, +ws} Ed.Delta{+p, +l, +t, +shifted, +js} Tuple{+idx, prev}:
      +k = Lk.Fn.key(f)
      valid.drop.at(old, p, Ed.Labels.words.less(ws, l), t, shifted, js, Ed.Places.slot(p, k), (idx, prev), indexed.below(p, k, idx))

def valid.puts(-old: Slots, bs: List<&2, Cd.Body>, +d: Ed.Delta, h: Valid(old, d)) -> Valid(old, Ed.Delta.put.bodies(bs, d)):
  match bs:
    case Nil{}: h
    case Con{+b, +rest}: valid.puts(old, rest, Ed.Delta.put.body(b, d), valid.put(old, b, d, h))

def valid.drops(-old: Slots, bs: List<&2, Cd.Body>, +d: Ed.Delta, h: Valid(old, d)) -> Valid(old, Ed.Delta.drop.bodies(bs, d)):
  match bs:
    case Nil{}: h
    case Con{+b, +rest}: valid.drops(old, rest, Ed.Delta.drop.body(b, d), valid.drop(old, b, d, h))

def valid.clear(-old: Slots, same: Bool, +bs: List<&2, Cd.Body>, d: Ed.Delta, h: Valid(old, d)) -> Valid(old, Ed.Delta.clear(same, bs, d)):
  match same:
    case True{}:
      match d:
        case Ed.Delta{_, _, _, _, _}: h
    case False{}: valid.drops(old, bs, d, h)

def valid.replace(-old: Slots, +xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +d: Ed.Delta, h: Valid(old, d)) ->
  Valid(old, Ed.Delta.replace(xs, ys, d)):
  +same = Ed.Bodies.same_keys(xs, ys, True{})
  valid.puts(old, ys, Ed.Delta.clear(same, xs, d), valid.clear(old, same, xs, d, h))

def valid.edit(-old: Slots, e: Be.Edit<List<&2, Cd.Body>>, +d: Ed.Delta, h: Valid(old, d)) -> Valid(old, Ed.Delta.edit(e, d)):
  match e:
    case Be.Edit{_, None{}, None{}}: h
    case Be.Edit{_, Some{xs}, None{}}: valid.drops(old, xs, d, h)
    case Be.Edit{_, None{}, Some{ys}}: valid.puts(old, ys, d, h)
    case Be.Edit{_, Some{xs}, Some{ys}}: valid.replace(old, xs, ys, d, h)

def valid.edits(-old: Slots, es: List<&2, Be.Edit<List<&2, Cd.Body>>>, +d: Ed.Delta, h: Valid(old, d)) ->
  Valid(old, Ed.Delta.edits(es, d)):
  match es:
    case Nil{}: h
    case Con{+e, +rest}: valid.edits(old, rest, Ed.Delta.edit(e, d), valid.edit(old, e, d, h))

# Word-size and range of the stored indices
# -----------------------------------------

def Bounded(s: Slots) -> Type:
  match s:
    case Slots{p, _, js}: {N.fits(32n, Ed.Places.count(p)) == True{} : Bool} -> J.dirty.all_fit(js)

def fits.index(+i: Nat, +c: Nat, h: {Nat.is_lt(i, c) == True{} : Bool}, f: {N.fits(32n, c) == True{} : Bool}) ->
  {N.fits(32n, i) == True{} : Bool}:
  N.fits.le(32n, i, c, K.lt.weak(i, c, h), f)

def fits.before(+p: Pl.Places, +k: Pn.Key(), +n: U32, idx: Indexed(p),
  f: {N.fits(32n, Ed.Places.count(Pl.Places.add(p, k, n))) == True{} : Bool}) -> {N.fits(32n, Ed.Places.count(p)) == True{} : Bool}:
  N.fits.pred(32n, Ed.Places.count(p), (%count.add(p, k, n, idx) : {N.fits(32n, _) == True{} : Bool}; f))

def bounded(-old: Slots, -s: Slots, h: Trail<old, s>) -> Bounded(s):
  match h:
    case Trail.init{+p, +t, _, e}:
      %e : Bounded(_)
      f => Unit{}
    case Trail.write{+p, +t, +js, +j, _, prev, hj, e}:
      %e : Bounded(_)
      +f => (fits.index(j, Ed.Places.count(p), hj, f), bounded(old, Slots{p, t, js}, prev)(f))
    case Trail.append{+p, +t, +js, +k, +n, _, prev, idx, _, e}:
      %e : Bounded(_)
      f =>
        +g = fits.before(p, k, n, idx, f)
        (g, bounded(old, Slots{p, t, js}, prev)(g))

# An index below the new limit that is not the appended index was already present.
def below.before(i: Nat, c: Nat, hi: {Nat.is_lt(i, 1n+c) == True{} : Bool}, ne: {Nat.is_eq(i, c) == False{} : Bool}) ->
  {Nat.is_lt(i, c) == True{} : Bool}:
  match i c:
    case 0n 0n: K.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, ne)
    case 0n 1n+_: {==}
    case 1n++a 0n: K.lt.zero({Nat.is_lt(1n+a, 0n) == True{} : Bool}, a, hi)
    case 1n+a 1n+b: below.before(a, b, hi, ne)

def Had(s: Slots, +i: Nat, b: Maybe<&2, Cd.Body>) -> Data:
  match s:
    case Slots{p, t, _}: K.P2({Nat.is_lt(i, Ed.Places.count(p)) == True{} : Bool}, {Ed.Bodies.get(t, i) == b : Maybe<&2, Cd.Body>})

def Clean(old: Slots, s: Slots, +i: Nat) -> Type:
  match s:
    case Slots{+p, t, js}:
      {N.fits(32n, Ed.Places.count(p)) == True{} : Bool} -> {Nat.is_lt(i, Ed.Places.count(p)) == True{} : Bool} ->
      {J.InDirty(js, i) == False{} : Bool} -> Had(old, i, Ed.Bodies.get(t, i))

def had.other(-old: Slots, +i: Nat, +t: Ed.Bodies.Tree(), +j: Nat, +b: Maybe<&2, Cd.Body>,
  fi: {N.fits(32n, i) == True{} : Bool}, fj: {N.fits(32n, j) == True{} : Bool}, ne: {Nat.is_eq(i, j) == False{} : Bool},
  h: Had(old, i, Ed.Bodies.get(t, i))) -> Had(old, i, Ed.Bodies.get(Ed.Bodies.set(t, j, b), i)):
  %Equal.sym(Maybe<&2, Cd.Body>, Ed.Bodies.get(Ed.Bodies.set(t, j, b), i), Ed.Bodies.get(t, i), J.bodies.get.other(t, i, j, b, J.nat.ne.u32(i, j, fi, fj, ne))) : Had(old, i, _)
  h

def clean(-old: Slots, -s: Slots, +i: Nat, h: Trail<old, s>) -> Clean(old, s, i):
  match h:
    case Trail.init{+p, +t, a, e}:
      %e : Clean(old, _, i)
      %a : Clean(_, Slots{p, t, Nil{}}, i)
      f => hi => hc => (hi, {==})
    case Trail.write{+p, +t, +js, +j, +b, prev, hj, e}:
      %e : Clean(old, _, i)
      +f => +hi => +hc =>
        +ne = Bls.or.f.l(Nat.is_eq(i, j), J.InDirty(js, i), hc)
        +rest = Bls.or.f.r(Nat.is_eq(i, j), J.InDirty(js, i), hc)
        had.other(old, i, t, j, b, fits.index(i, Ed.Places.count(p), hi, f), fits.index(j, Ed.Places.count(p), hj, f), ne, clean(old, Slots{p, t, js}, i, prev)(f, hi, rest))
    case Trail.append{+p, +t, +js, +k, +n, +b, prev, +idx, _, e}:
      %e : Clean(old, _, i)
      f => hi => +hc =>
        +j = Ed.Places.count(p)
        +ne = Bls.or.f.l(Nat.is_eq(i, j), J.InDirty(js, i), hc)
        +rest = Bls.or.f.r(Nat.is_eq(i, j), J.InDirty(js, i), hc)
        +before = below.before(i, j, (%count.add(p, k, n, idx) : {Nat.is_lt(i, _) == True{} : Bool}; hi), ne)
        +g = fits.before(p, k, n, idx, f)
        had.other(old, i, t, j, Some{b}, fits.index(i, j, before, g), g, ne, clean(old, Slots{p, t, js}, i, prev)(g, before, rest))

# Existing callees keep both their slot and their prefix sum
# ---------------------------------------------------------

def Address(s: Slots, +k: Pn.Key(), j: Nat, pc: Maybe<&2, U32>) -> Data:
  match s:
    case Slots{+p, _, _}: K.P2({Ed.Places.slot(p, k) == Some{j} : Maybe<&2, Nat>}, {Pl.Places.get(p, k, 5) == pc : Maybe<&2, U32>})

def key.ne(+ks: Nm.Trie<Nat>, +k: Pn.Key(), +q: Pn.Key(), +j: Nat,
  h: {Nm.Trie.get(Nat, k, ks) == Some{j} : Maybe<&2, Nat>}, g: {Nm.Trie.get(Nat, q, ks) == None{} : Maybe<&2, Nat>}) ->
  {Sd.Name.is_eq(k, q) == False{} : Bool}:
  Np.name.ne(k, q, e =>
    K.none.some(Nat, Empty, j,
      Equal.trans(Maybe<&2, Nat>, None{}, Nm.Trie.get(Nat, q, ks), Some{j},
        Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, ks), None{}, g), (%e : {Nm.Trie.get(Nat, _, ks) == Some{j} : Maybe<&2, Nat>}; h))))

def address.append(p: Pl.Places, -t: Ed.Bodies.Tree(), -js: List<&2, Nat>, -u: Ed.Bodies.Tree(), -js1: List<&2, Nat>,
  +k: Pn.Key(), +j: Nat, +pc: Maybe<&2, U32>, +q: Pn.Key(), +n: U32, idx: Indexed(p),
  absent: {Ed.Places.slot(p, q) == None{} : Maybe<&2, Nat>}, h: Address(Slots{p, t, js}, k, j, pc)) ->
  Address(Slots{Pl.Places.add(p, q, n), u, js1}, k, j, pc):
  match p idx h:
    case Pl.Places{+ks, +s} Tuple{+ok, index} Tuple{+e, f}:
      +i = Nm.Trie.get(Nat, k, ks)
      +c = Pl.Sums.count(s)
      +g = Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, q, Some{c}, ks))
      +keep = Np.get.other(Nat, k, q, Some{c}, ks, key.ne(ks, k, q, j, e, absent))
      (Equal.trans(Maybe<&2, Nat>, g, i, Some{j}, keep, e),
       (%Equal.sym(Maybe<&2, Nat>, g, i, keep) : {Pl.Places.place(_, 5, Pl.Sums.add(s, n)) == pc : Maybe<&2, U32>};
        Equal.trans(Maybe<&2, U32>, Pl.Places.place(i, 5, Pl.Sums.add(s, n)), Pl.Places.place(i, 5, s), pc, Pn.place.old(i, 5, s, n, ok, index.below(ks, c, k, index)), f)))

def address(-old: Slots, -s: Slots, +k: Pn.Key(), +j: Nat, +pc: Maybe<&2, U32>, h: Trail<old, s>, g: Address(old, k, j, pc)) ->
  Address(s, k, j, pc):
  match h:
    case Trail.init{+p, +t, a, e}:
      %e : Address(_, k, j, pc)
      %Equal.sym(Slots, Slots{p, t, Nil{}}, old, a) : Address(_, k, j, pc)
      g
    case Trail.write{p, t, js, _, _, prev, _, e}:
      %e : Address(_, k, j, pc)
      address(old, Slots{p, t, js}, k, j, pc, prev, g)
    case Trail.append{+p, +t, +js, +q, +n, +b, prev, idx, absent, e}:
      %e : Address(_, k, j, pc)
      address.append(p, t, js, Ed.Bodies.set(t, Ed.Places.count(p), Some{b}), Con{Ed.Places.count(p), js}, k, j, pc, q, n, idx, absent,
        address(old, Slots{p, t, js}, k, j, pc, prev, g))
