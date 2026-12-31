# roles: the table of names has each label of a run
# =================================================
#
# FACT code: the table of a program (Nm.Prog.names) has the labels of its blocks, and those that a step makes itself. FACT steps: so it has each label of
# each value that a state has after any steps. FACT has: in the words of names_law.bend, label.to.

import Base
import ./label_in.bend as H
import ./label_vals.bend as V
import ./label_steps.bend as St
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as N
import ../../../../Compiler/Names/impl.bend as Nn
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Drive/proofs/rel.bend as R
import ../../../../Compiler/Drive/proofs/val_kit.bend as K
import ../../../../Compiler/Names/proof.bend as Np
import ../names.bend as Nm
import ./names_law.bend as Nl
import ./names_spec.bend as Ns

def Keys() -> Data:
  Nn.Trie<Unit>

# The names of a table
# --------------------

# all of them are in ks
def Tin(t: Keys(), +ks: H.Ks()) -> Bool:
  match t:
    case Nn.Trie.empty{}:
      True{}
    case Nn.Trie.node{_, +k, Some{_}, lo, hi}:
      Bool.and(H.mem(ks, k), Bool.and(Tin(lo, ks), Tin(hi, ks)))
    case Nn.Trie.node{_, _, None{}, lo, hi}:
      Bool.and(Tin(lo, ks), Tin(hi, ks))

def T(-t: Keys(), -ks: H.Ks()) -> Data:
  R.True(Tin(t, ks))

# the new name, and the old ones
def Both(-k: List<&2, Word(8n)>, -t: Keys(), -ks: H.Ks()) -> Data:
  Gc.And(R.True(H.mem(ks, k)), T(t, ks))

def same.if(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: {Nn.Same.if(b, j, k) == True{} : Bool}) -> {j == k : List<&2, Word(8n)>}:
  match b:
    case True{}:
      Np.same.eq(j, k, h)
    case False{}:
      N.ff({j == k : List<&2, Word(8n)>}, h)

# the node has the name k already
def here(v: Maybe<&2, Unit>, +i: U32, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +lo: Keys(), +hi: Keys(), +ks: H.Ks(), +e: {j == k : List<&2, Word(8n)>}, +h: T(Nn.Trie.node{i, j, Some{Unit{}}, lo, hi}, ks)) -> Both(k, Nn.Trie.node{i, j, v, lo, hi}, ks):
  match v:
    case Some{_}:
      ((%e : R.True(H.mem(ks, _)); K.and.l(H.mem(ks, j), Bool.and(Tin(lo, ks), Tin(hi, ks)), h)), h)
    case None{}:
      ((%e : R.True(H.mem(ks, _)); K.and.l(H.mem(ks, j), Bool.and(Tin(lo, ks), Tin(hi, ks)), h)), K.and.r(H.mem(ks, j), Bool.and(Tin(lo, ks), Tin(hi, ks)), h))

def left.of(+lo: Keys(), +hi: Keys(), -k: List<&2, Word(8n)>, +ks: H.Ks(), a: Both(k, lo, ks), b: T(hi, ks)) -> Gc.And(R.True(H.mem(ks, k)), R.True(Bool.and(Tin(lo, ks), Tin(hi, ks)))):
  (m, l) = a
  (m, K.and.i(Tin(lo, ks), Tin(hi, ks), l, b))

def with.name(+j: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, +lo: Keys(), +hi: Keys(), +ks: H.Ks(), n: R.True(H.mem(ks, j)), a: Gc.And(R.True(H.mem(ks, k)), R.True(Bool.and(Tin(lo, ks), Tin(hi, ks))))) -> Gc.And(R.True(H.mem(ks, k)), R.True(Bool.and(H.mem(ks, j), Bool.and(Tin(lo, ks), Tin(hi, ks))))):
  (m, l) = a
  (m, K.and.i(H.mem(ks, j), Bool.and(Tin(lo, ks), Tin(hi, ks)), n, l))

# one of the two halves is new
def left(v: Maybe<&2, Unit>, +i: U32, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +lo: Keys(), +l2: Keys(), +hi: Keys(), +ks: H.Ks(), f: T(l2, ks) -> Both(k, lo, ks), +h: T(Nn.Trie.node{i, j, v, l2, hi}, ks)) -> Both(k, Nn.Trie.node{i, j, v, lo, hi}, ks):
  match v h:
    case None{} +h:
      left.of(lo, hi, k, ks, f(K.and.l(Tin(l2, ks), Tin(hi, ks), h)), K.and.r(Tin(l2, ks), Tin(hi, ks), h))
    case Some{_} +h:
      +g = K.and.r(H.mem(ks, j), Bool.and(Tin(l2, ks), Tin(hi, ks)), h)
      with.name(j, k, lo, hi, ks, K.and.l(H.mem(ks, j), Bool.and(Tin(l2, ks), Tin(hi, ks)), h), left.of(lo, hi, k, ks, f(K.and.l(Tin(l2, ks), Tin(hi, ks), g)), K.and.r(Tin(l2, ks), Tin(hi, ks), g)))

def right.of(+lo: Keys(), +hi: Keys(), -k: List<&2, Word(8n)>, +ks: H.Ks(), a: T(lo, ks), b: Both(k, hi, ks)) -> Gc.And(R.True(H.mem(ks, k)), R.True(Bool.and(Tin(lo, ks), Tin(hi, ks)))):
  (m, l) = b
  (m, K.and.i(Tin(lo, ks), Tin(hi, ks), a, l))

def right(v: Maybe<&2, Unit>, +i: U32, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +lo: Keys(), +hi: Keys(), +h2: Keys(), +ks: H.Ks(), f: T(h2, ks) -> Both(k, hi, ks), +h: T(Nn.Trie.node{i, j, v, lo, h2}, ks)) -> Both(k, Nn.Trie.node{i, j, v, lo, hi}, ks):
  match v h:
    case None{} +h:
      right.of(lo, hi, k, ks, K.and.l(Tin(lo, ks), Tin(h2, ks), h), f(K.and.r(Tin(lo, ks), Tin(h2, ks), h)))
    case Some{_} +h:
      +g = K.and.r(H.mem(ks, j), Bool.and(Tin(lo, ks), Tin(h2, ks)), h)
      with.name(j, k, lo, hi, ks, K.and.l(H.mem(ks, j), Bool.and(Tin(lo, ks), Tin(h2, ks)), h), right.of(lo, hi, k, ks, K.and.l(Tin(lo, ks), Tin(h2, ks), g), f(K.and.r(Tin(lo, ks), Tin(h2, ks), g))))

def has.if(b: Bool, +j: List<&2, Word(8n)>, +rest: H.Ks(), +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, f: R.True(H.mem(rest, k)) -> Nl.Has(rest, k), h: R.True(Bool.or(b, H.mem(rest, k)))) -> Nl.Has(Con{j, rest}, k):
  match b:
    case True{}:
      Inl{K.name.eq(j, k, e)}
    case False{}:
      Inr{f(h)}

# FACT
def has(ks: H.Ks(), +k: List<&2, Word(8n)>, h: R.True(H.mem(ks, k))) -> Nl.Has(ks, k):
  match ks:
    case Nil{}:
      N.ff(Empty, h)
    case Con{+j, +rest}:
      has.if(Sd.Name.is_eq(j, k), j, rest, k, {==}, x => has(rest, k, x), h)

def put.if(has: Bool, zero: Bool, +i: U32, +j: List<&2, Word(8n)>, +u: Maybe<&2, Unit>, +k: List<&2, Word(8n)>, +lo: Keys(), +hi: Keys(), +l2: Keys(), +h2: Keys(), +ks: H.Ks(), same: {has == True{} : Bool} -> {j == k : List<&2, Word(8n)>}, f: T(l2, ks) -> Both(k, lo, ks), g: T(h2, ks) -> Both(k, hi, ks),
  h: T(Nn.Put.if(Unit, has, zero, x => Nn.Trie.node{i, j, Some{Unit{}}, lo, hi}, x => Nn.Trie.node{i, j, u, l2, hi}, x => Nn.Trie.node{i, j, u, lo, h2}), ks)) -> Both(k, Nn.Trie.node{i, j, u, lo, hi}, ks):
  match has zero:
    case True{} True{}:
      here(u, i, j, k, lo, hi, ks, same({==}), h)
    case True{} False{}:
      here(u, i, j, k, lo, hi, ks, same({==}), h)
    case False{} True{}:
      left(u, i, j, k, lo, l2, hi, ks, f, h)
    case False{} False{}:
      right(u, i, j, k, lo, hi, h2, ks, g, h)

def put(t: Keys(), +b: U32, +h: U32, +k: List<&2, Word(8n)>, +ks: H.Ks(), g: T(Nn.Trie.put(Unit, t, b, h, k, Some{Unit{}}), ks)) -> Both(k, t, ks):
  match t g:
    case Nn.Trie.empty{} g:
      (K.and.l(H.mem(ks, k), True{}, g), {==})
    case Nn.Trie.node{+i, +j, +u, +lo, +hi} g:
      put.if(Nn.Node.has(i, j, h, k), Nn.Bit.is_zero(b), i, j, u, k, lo, hi, Nn.Trie.put(Unit, lo, U32.shr(b), h, k, Some{Unit{}}), Nn.Trie.put(Unit, hi, U32.shr(b), h, k, Some{Unit{}}), ks, e => same.if(U32.is_eq(i, h), j, k, e),
        x => put(lo, U32.shr(b), h, k, ks, x), x => put(hi, U32.shr(b), h, k, ks, x), g)

# LEMMA
def add(+k: List<&2, Word(8n)>, +s: Keys(), +ks: H.Ks(), h: T(Nm.Keys.add(k, s), ks)) -> Both(k, s, ks):
  put(s, Nn.Name.hash(k), Nn.Name.hash(k), k, ks, h)

def keys.join(+k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, -s: Keys(), +ks: H.Ks(), a: R.True(H.mems(rest, ks)), b: Both(k, s, ks)) -> Gc.And(R.True(H.mems(Con{k, rest}, ks)), T(s, ks)):
  (m, t) = b
  (K.and.i(H.mem(ks, k), H.mems(rest, ks), m, a), t)

def keys.con(+k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +s: Keys(), +ks: H.Ks(), h: Gc.And(R.True(H.mems(rest, ks)), T(Nm.Keys.add(k, s), ks))) -> Gc.And(R.True(H.mems(Con{k, rest}, ks)), T(s, ks)):
  (a, b) = h
  keys.join(k, rest, s, ks, a, add(k, s, ks, b))

def keys.all(js: List<&2, List<&2, Word(8n)>>, +s: Keys(), +ks: H.Ks(), h: T(Nm.Keys.all(js, s), ks)) -> Gc.And(R.True(H.mems(js, ks)), T(s, ks)):
  match js:
    case Nil{}:
      ({==}, h)
    case Con{+k, +rest}:
      keys.con(k, rest, s, ks, keys.all(rest, Nm.Keys.add(k, s), ks, h))

# What a code has
# ---------------

# b is true, and the names from before are in ks
def Has(-b: Bool, -s: Keys(), -ks: H.Ks()) -> Data:
  Gc.And(R.True(b), T(s, ks))

def two.of(+a: Bool, +b: Bool, -s: Keys(), -ks: H.Ks(), y: R.True(b), g: Has(a, s, ks)) -> Has(Bool.and(a, b), s, ks):
  (x, t) = g
  (K.and.i(a, b, x, y), t)

# two parts, the second one after the first
def two(+a: Bool, +b: Bool, -s: Keys(), -s1: Keys(), -ks: H.Ks(), h: Has(b, s1, ks), f: T(s1, ks) -> Has(a, s, ks)) -> Has(Bool.and(a, b), s, ks):
  (y, t) = h
  two.of(a, b, s, ks, y, f(t))

def skip.of(-b: Bool, -a: Bool, -s: Keys(), -ks: H.Ks(), y: R.True(b), g: Has(a, s, ks)) -> Has(b, s, ks):
  (_, t) = g
  (y, t)

# the first part has nothing to say
def skip(-b: Bool, -a: Bool, -s: Keys(), -s1: Keys(), -ks: H.Ks(), h: Has(b, s1, ks), f: T(s1, ks) -> Has(a, s, ks)) -> Has(b, s, ks):
  (y, t) = h
  skip.of(b, a, s, ks, y, f(t))

def val(v: Fl.Val, +s: Keys(), +ks: H.Ks(), h: T(Nm.Val.labels(v, s), ks)) -> Has(H.Val.has(v, ks), s, ks):
  match v:
    case Fl.Val.lab{+k}:
      add(k, s, ks, h)
    case Fl.Val.odd{+k}:
      add(k, s, ks, h)
    case Fl.Val.ctor{+k, +vs}:
      two(H.mem(ks, k), H.Val.has(vs, ks), s, Nm.Keys.add(k, s), ks, val(vs, Nm.Keys.add(k, s), ks, h), t => add(k, s, ks, t))
    case Fl.Val.tup{_, +a, +b}:
      two(H.Val.has(a, ks), H.Val.has(b, ks), s, Nm.Val.labels(a, s), ks, val(b, Nm.Val.labels(a, s), ks, h), t => val(a, s, ks, t))
    case Fl.Val.con{+a, +b}:
      two(H.Val.has(a, ks), H.Val.has(b, ks), s, Nm.Val.labels(a, s), ks, val(b, Nm.Val.labels(a, s), ks, h), t => val(a, s, ks, t))
    case Fl.Val.fun{_, +vs}:
      val(vs, s, ks, h)
    case Fl.Val.exp{_, +vs}:
      val(vs, s, ks, h)
    case Fl.Val.rfl{}:
      ({==}, h)
    case Fl.Val.opq{}:
      ({==}, h)
    case Fl.Val.nat{_}:
      ({==}, h)
    case Fl.Val.u32{_}:
      ({==}, h)
    case Fl.Val.word{_, _}:
      ({==}, h)
    case Fl.Val.nil{}:
      ({==}, h)

def atom(a: Fl.Atom, +s: Keys(), +ks: H.Ks(), h: T(Nm.Atom.labels(a, s), ks)) -> Has(H.Atom.has(a, ks), s, ks):
  match a:
    case Fl.Atom.imm{+v}:
      val(v, s, ks, h)
    case Fl.Atom.loc{_}:
      ({==}, h)

def atoms(as: List<&2, Fl.Atom>, +s: Keys(), +ks: H.Ks(), h: T(Nm.Atoms.labels(as, s), ks)) -> Has(H.Atoms.has(as, ks), s, ks):
  match as:
    case Nil{}:
      ({==}, h)
    case Con{+a, +rest}:
      two(H.Atom.has(a, ks), H.Atoms.has(rest, ks), s, Nm.Atom.labels(a, s), ks, atoms(rest, Nm.Atom.labels(a, s), ks, h), t => atom(a, s, ks, t))

def pair(+a: Fl.Atom, +b: Fl.Atom, +s: Keys(), +ks: H.Ks(), h: T(Nm.Atoms.labels([a, b], s), ks)) -> Has(Bool.and(H.Atom.has(a, ks), H.Atom.has(b, ks)), s, ks):
  two(H.Atom.has(a, ks), H.Atom.has(b, ks), s, Nm.Atom.labels(a, s), ks, atom(b, Nm.Atom.labels(a, s), ks, h), t => atom(a, s, ks, t))

# less is true
def weak(-a: Bool, -b: Bool, -s: Keys(), -ks: H.Ks(), h: Has(a, s, ks), f: R.True(a) -> R.True(b)) -> Has(b, s, ks):
  (x, t) = h
  (f(x), t)

def last.two(+a: Bool, +b: Bool, +h: R.True(Bool.and(a, Bool.and(b, True{})))) -> R.True(Bool.and(a, b)):
  K.and.i(a, b, K.and.l(a, Bool.and(b, True{}), h), K.and.l(b, True{}, K.and.r(a, Bool.and(b, True{}), h)))

def op(o: Fl.Op, +s: Keys(), +ks: H.Ks(), h: T(Nm.Op.labels(o, s), ks)) -> Has(H.Op.has(o, ks), s, ks):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      pair(a, b, s, ks, h)
    case Fl.Op.con{+a, +b}:
      pair(a, b, s, ks, h)
    case Fl.Op.ctor{+k, +as}:
      two(H.mem(ks, k), H.Atoms.has(as, ks), s, Nm.Keys.add(k, s), ks, atoms(as, Nm.Keys.add(k, s), ks, h), t => add(k, s, ks, t))
    case Fl.Op.fun{_, +as}:
      atoms(as, s, ks, h)
    case Fl.Op.exp{_, +as}:
      atoms(as, s, ks, h)
    case Fl.Op.prim{_, +a, +b}:
      weak(H.Atoms.has([a, b], ks), True{}, s, ks, atoms({[a, b] : List<&2, Fl.Atom>}, s, ks, h), _ => {==})
    case Fl.Op.pick{_, +a, +b, +x, +y}:
      +l = {[x, y] : List<&2, Fl.Atom>}
      weak(H.Atoms.has([a, b, x, y], ks), Bool.and(H.Atom.has(x, ks), H.Atom.has(y, ks)), s, ks, atoms({[a, b, x, y] : List<&2, Fl.Atom>}, s, ks, h),
        g => last.two(H.Atom.has(x, ks), H.Atom.has(y, ks), K.and.r(H.Atom.has(b, ks), H.Atoms.has(l, ks), K.and.r(H.Atom.has(a, ks), H.Atoms.has(Con{b, l}, ks), g))))
    case Fl.Op.whole{+x}:
      atom(x, s, ks, h)

# the first of a list, with what comes after the list
def first.of(+a: Bool, +l: Bool, +c: Bool, +h: R.True(Bool.and(Bool.and(a, l), c))) -> R.True(Bool.and(a, c)):
  K.and.i(a, c, K.and.l(a, l, K.and.l(Bool.and(a, l), c, h)), K.and.r(Bool.and(a, l), c, h))

# the first and the last one of four
def ends.of(+a: Bool, +n: Bool, +i: Bool, +x: Bool, +c: Bool, +h: R.True(Bool.and(Bool.and(a, Bool.and(n, Bool.and(i, Bool.and(x, True{})))), c))) -> R.True(Bool.and(a, Bool.and(x, c))):
  +l = {K.and.l(Bool.and(a, Bool.and(n, Bool.and(i, Bool.and(x, True{})))), c, h) : R.True(Bool.and(a, Bool.and(n, Bool.and(i, Bool.and(x, True{})))))}
  K.and.i(a, Bool.and(x, c), K.and.l(a, Bool.and(n, Bool.and(i, Bool.and(x, True{}))), l),
    K.and.i(x, c, K.and.l(x, True{}, K.and.r(i, Bool.and(x, True{}), K.and.r(n, Bool.and(i, Bool.and(x, True{})), K.and.r(a, Bool.and(n, Bool.and(i, Bool.and(x, True{}))), l)))), K.and.r(Bool.and(a, Bool.and(n, Bool.and(i, Bool.and(x, True{})))), c, h)))

# a label that is only compared
def drop(-b: Bool, +k: List<&2, Word(8n)>, +s: Keys(), +ks: H.Ks(), h: Has(b, Nm.Keys.add(k, s), ks)) -> Has(b, s, ks):
  skip(b, H.mem(ks, k), s, Nm.Keys.add(k, s), ks, h, t => add(k, s, ks, t))

def code(c: Fl.Code, +s: Keys(), +ks: H.Ks(), h: T(Nm.Code.labels(c, s), ks)) -> Has(H.Code.has(c, ks), s, ks):
  match c:
    case Fl.Code.op{+o, +d}:
      two(H.Op.has(o, ks), H.Code.has(d, ks), s, Nm.Op.labels(o, s), ks, code(d, Nm.Op.labels(o, s), ks, h), t => op(o, s, ks, t))
    case Fl.Code.push{_, +as, +d}:
      two(H.Atoms.has(as, ks), H.Code.has(d, ks), s, Nm.Atoms.labels(as, s), ks, code(d, Nm.Atoms.labels(as, s), ks, h), t => atoms(as, s, ks, t))
    case Fl.Code.open{+a, +d}:
      two(H.Atom.has(a, ks), H.Code.has(d, ks), s, Nm.Atom.labels(a, s), ks, code(d, Nm.Atom.labels(a, s), ks, h), t => atom(a, s, ks, t))
    case Fl.Code.split{_, +a, +d}:
      two(H.Atom.has(a, ks), H.Code.has(d, ks), s, Nm.Atom.labels(a, s), ks, code(d, Nm.Atom.labels(a, s), ks, h), t => atom(a, s, ks, t))
    case Fl.Code.unpair{+a, +d}:
      two(H.Atom.has(a, ks), H.Code.has(d, ks), s, Nm.Atom.labels(a, s), ks, code(d, Nm.Atom.labels(a, s), ks, h), t => atom(a, s, ks, t))
    case Fl.Code.pair{_, +a, +d}:
      two(H.Atom.has(a, ks), H.Code.has(d, ks), s, Nm.Atom.labels(a, s), ks, code(d, Nm.Atom.labels(a, s), ks, h), t => atom(a, s, ks, t))
    case Fl.Code.data{+a, +d}:
      two(H.Atom.has(a, ks), H.Code.has(d, ks), s, Nm.Atom.labels(a, s), ks, code(d, Nm.Atom.labels(a, s), ks, h), t => atom(a, s, ks, t))
    case Fl.Code.rfl{+a, +d}:
      two(H.Atom.has(a, ks), H.Code.has(d, ks), s, Nm.Atom.labels(a, s), ks, code(d, Nm.Atom.labels(a, s), ks, h), t => atom(a, s, ks, t))
    case Fl.Code.norm{+a, +d}:
      two(H.Atom.has(a, ks), H.Code.has(d, ks), s, Nm.Atom.labels(a, s), ks, code(d, Nm.Atom.labels(a, s), ks, h), t => atom(a, s, ks, t))
    case Fl.Code.mat{+a, +k, +x, +m}:
      +s1 = Nm.Keys.add(k, s)
      +s2 = Nm.Atom.labels(a, s1)
      drop(Bool.and(H.Atom.has(a, ks), Bool.and(H.Code.has(x, ks), H.Code.has(m, ks))), k, s, ks, two(H.Atom.has(a, ks), Bool.and(H.Code.has(x, ks), H.Code.has(m, ks)), s1, s2, ks,
        two(H.Code.has(x, ks), H.Code.has(m, ks), s2, Nm.Code.labels(x, s2), ks, code(m, Nm.Code.labels(x, s2), ks, h), t => code(x, s2, ks, t)), t => atom(a, s1, ks, t)))
    case Fl.Code.arm{+a, +k, _, +x, +o, +m}:
      +s1 = Nm.Keys.add(k, s)
      +s2 = Nm.Atom.labels(a, s1)
      +s3 = Nm.Code.labels(x, s2)
      +om = Bool.and(H.Code.has(o, ks), H.Code.has(m, ks))
      drop(Bool.and(H.Atom.has(a, ks), Bool.and(H.Code.has(x, ks), om)), k, s, ks, two(H.Atom.has(a, ks), Bool.and(H.Code.has(x, ks), om), s1, s2, ks,
        two(H.Code.has(x, ks), om, s2, s3, ks, two(H.Code.has(o, ks), H.Code.has(m, ks), s3, Nm.Code.labels(o, s3), ks, code(m, Nm.Code.labels(o, s3), ks, h), t => code(o, s3, ks, t)), t => code(x, s2, ks, t)), t => atom(a, s1, ks, t)))
    case Fl.Code.more{+a, +x, +m}:
      +s2 = Nm.Atom.labels(a, s)
      two(H.Atom.has(a, ks), Bool.and(H.Code.has(x, ks), H.Code.has(m, ks)), s, s2, ks, two(H.Code.has(x, ks), H.Code.has(m, ks), s2, Nm.Code.labels(x, s2), ks, code(m, Nm.Code.labels(x, s2), ks, h), t => code(x, s2, ks, t)), t => atom(a, s, ks, t))
    case Fl.Code.num{_, +a, +x, +m}:
      +s2 = Nm.Atom.labels(a, s)
      two(H.Atom.has(a, ks), Bool.and(H.Code.has(x, ks), H.Code.has(m, ks)), s, s2, ks, two(H.Code.has(x, ks), H.Code.has(m, ks), s2, Nm.Code.labels(x, s2), ks, code(m, Nm.Code.labels(x, s2), ks, h), t => code(x, s2, ks, t)), t => atom(a, s, ks, t))
    case Fl.Code.test{_, +a, +b, +x, +m}:
      +as = {[a, b] : List<&2, Fl.Atom>}
      +s2 = Nm.Atoms.labels(as, s)
      skip(Bool.and(H.Code.has(x, ks), H.Code.has(m, ks)), H.Atoms.has(as, ks), s, s2, ks, two(H.Code.has(x, ks), H.Code.has(m, ks), s2, Nm.Code.labels(x, s2), ks, code(m, Nm.Code.labels(x, s2), ks, h), t => code(x, s2, ks, t)), t => atoms(as, s, ks, t))
    case Fl.Code.len{+a, +x, +m}:
      +s2 = Nm.Atom.labels(a, s)
      two(H.Atom.has(a, ks), Bool.and(H.Code.has(x, ks), H.Code.has(m, ks)), s, s2, ks, two(H.Code.has(x, ks), H.Code.has(m, ks), s2, Nm.Code.labels(x, s2), ks, code(m, Nm.Code.labels(x, s2), ks, h), t => code(x, s2, ks, t)), t => atom(a, s, ks, t))
    case Fl.Code.at{+a, +n, +i, +x, +m}:
      +as = {[a, n, i] : List<&2, Fl.Atom>}
      +s2 = Nm.Atoms.labels(as, s)
      +xm = Bool.and(H.Code.has(x, ks), H.Code.has(m, ks))
      weak(Bool.and(H.Atoms.has(as, ks), xm), Bool.and(H.Atom.has(a, ks), xm), s, ks,
        two(H.Atoms.has(as, ks), xm, s, s2, ks, two(H.Code.has(x, ks), H.Code.has(m, ks), s2, Nm.Code.labels(x, s2), ks, code(m, Nm.Code.labels(x, s2), ks, h), t => code(x, s2, ks, t)), t => atoms(as, s, ks, t)),
        +g => first.of(H.Atom.has(a, ks), H.Atoms.has([n, i], ks), xm, g))
    case Fl.Code.put{+a, +n, +i, +y, +x, +m}:
      +as = {[a, n, i, y] : List<&2, Fl.Atom>}
      +s2 = Nm.Atoms.labels(as, s)
      +xm = Bool.and(H.Code.has(x, ks), H.Code.has(m, ks))
      weak(Bool.and(H.Atoms.has(as, ks), xm), Bool.and(H.Atom.has(a, ks), Bool.and(H.Atom.has(y, ks), xm)), s, ks,
        two(H.Atoms.has(as, ks), xm, s, s2, ks, two(H.Code.has(x, ks), H.Code.has(m, ks), s2, Nm.Code.labels(x, s2), ks, code(m, Nm.Code.labels(x, s2), ks, h), t => code(x, s2, ks, t)), t => atoms(as, s, ks, t)),
        +g => ends.of(H.Atom.has(a, ks), H.Atom.has(n, ks), H.Atom.has(i, ks), H.Atom.has(y, ks), xm, g))
    case Fl.Code.ret{+a}:
      atom(a, s, ks, h)
    case Fl.Code.eval{+a}:
      atom(a, s, ks, h)
    case Fl.Code.app{_, +f, +x}:
      pair(f, x, s, ks, h)
    case Fl.Code.apply{_, +f, +p}:
      pair(f, p, s, ks, h)
    case Fl.Code.jump{_, +as}:
      atoms(as, s, ks, h)
    case Fl.Code.min{+a, +b}:
      pair(a, b, s, ks, h)
    case Fl.Code.stuck{}:
      ({==}, h)

# A program
# ---------

def Seen.keys(n: Nm.Seen) -> Keys():
  match n:
    case Nm.Seen{ls, _, _}:
      ls

def one(+c: Fl.Code, +ls: Keys(), +ks: H.Ks(), h: T(Nm.Code.labels(c, ls), ks)) -> Has(Bool.and(H.Code.has(c, ks), True{}), ls, ks):
  weak(H.Code.has(c, ks), Bool.and(H.Code.has(c, ks), True{}), ls, ks, code(c, ls, ks, h), g => K.and.i(H.Code.has(c, ks), True{}, g, {==}))

def block(b: Fl.Block, n: Nm.Seen, +ks: H.Ks(), h: T(Seen.keys(Nm.Seen.block(b, n)), ks)) -> Has(H.Blocks.has([b], ks), Seen.keys(n), ks):
  match b n h:
    case Fl.Block{_, Fl.Way.frame{}, _, +c} Nm.Seen{+ls, _, _} h:
      one(c, ls, ks, h)
    case Fl.Block{_, Fl.Way.run{}, _, +c} Nm.Seen{+ls, _, _} h:
      one(c, ls, ks, h)
    case Fl.Block{_, Fl.Way.fun{_}, _, +c} Nm.Seen{+ls, _, _} h:
      one(c, ls, ks, h)
    case Fl.Block{_, Fl.Way.exp{}, _, +c} Nm.Seen{+ls, _, _} h:
      one(c, ls, ks, h)

def join(b: Fl.Block, +rest: List<&2, Fl.Block>, +ks: H.Ks(), +h: R.True(Bool.and(H.Blocks.has([b], ks), H.Blocks.has(rest, ks)))) -> R.True(H.Blocks.has(Con{b, rest}, ks)):
  match b h:
    case Fl.Block{_, _, _, +c} +h:
      +x = H.Code.has(c, ks)
      K.and.i(x, H.Blocks.has(rest, ks), K.and.l(x, True{}, K.and.l(Bool.and(x, True{}), H.Blocks.has(rest, ks), h)), K.and.r(Bool.and(x, True{}), H.Blocks.has(rest, ks), h))

def blocks(bs: List<&2, Fl.Block>, +n: Nm.Seen, +ks: H.Ks(), h: T(Seen.keys(Nm.Seen.blocks(bs, n)), ks)) -> Has(H.Blocks.has(bs, ks), Seen.keys(n), ks):
  match bs:
    case Nil{}:
      ({==}, h)
    case Con{+b, +rest}:
      weak(Bool.and(H.Blocks.has([b], ks), H.Blocks.has(rest, ks)), H.Blocks.has(Con{b, rest}, ks), Seen.keys(n), ks,
        two(H.Blocks.has([b], ks), H.Blocks.has(rest, ks), Seen.keys(n), Seen.keys(Nm.Seen.block(b, n)), ks, blocks(rest, Nm.Seen.block(b, n), ks, h), t => block(b, n, ks, t)),
        +g => join(b, rest, ks, g))

# The list of the names has them all
# ----------------------------------

def or.r(a: Bool, -b: Bool, h: R.True(b)) -> R.True(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def mems.more(js: H.Ks(), +k: List<&2, Word(8n)>, +ks: H.Ks(), +h: R.True(H.mems(js, ks))) -> R.True(H.mems(js, Con{k, ks})):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      K.and.i(H.mem(Con{k, ks}, j), H.mems(rest, Con{k, ks}), or.r(Sd.Name.is_eq(k, j), H.mem(ks, j), K.and.l(H.mem(ks, j), H.mems(rest, ks), h)), mems.more(rest, k, ks, K.and.r(H.mem(ks, j), H.mems(rest, ks), h)))

def mem.head(+k: List<&2, Word(8n)>, +ks: H.Ks()) -> R.True(H.mem(Con{k, ks}, k)):
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : R.True(Bool.or(_, H.mem(ks, k)))
  {==}

def mems.self(ks: H.Ks()) -> R.True(H.mems(ks, ks)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(H.mem(Con{k, rest}, k), H.mems(rest, Con{k, rest}), mem.head(k, rest), mems.more(rest, k, rest, mems.self(rest)))

def names.one(+k: List<&2, Word(8n)>, +b: Bool, -r: H.Ks(), +ks: H.Ks(), x: R.True(H.mem(ks, k)), a: Gc.And(R.True(b), R.True(H.mems(r, ks)))) -> Gc.And(R.True(Bool.and(H.mem(ks, k), b)), R.True(H.mems(r, ks))):
  (y, z) = a
  (K.and.i(H.mem(ks, k), b, x, y), z)

def names.three(+lo: Keys(), +hi: Keys(), -r: H.Ks(), +ks: H.Ks(), x: T(lo, ks), b: Gc.And(T(hi, ks), R.True(H.mems(r, ks)))) -> Gc.And(R.True(Bool.and(Tin(lo, ks), Tin(hi, ks))), R.True(H.mems(r, ks))):
  (y, z) = b
  (K.and.i(Tin(lo, ks), Tin(hi, ks), x, y), z)

def names.two(+lo: Keys(), +hi: Keys(), +r: H.Ks(), +ks: H.Ks(), a: Gc.And(T(lo, ks), R.True(H.mems(Nm.Keys.names(hi, r), ks))), f: @+x: R.True(H.mems(Nm.Keys.names(hi, r), ks)) -> Gc.And(T(hi, ks), R.True(H.mems(r, ks)))) -> Gc.And(R.True(Bool.and(Tin(lo, ks), Tin(hi, ks))), R.True(H.mems(r, ks))):
  (x, +y) = a
  names.three(lo, hi, r, ks, x, f(y))

# the names of t, before those of r
def names.in(t: Keys(), +r: H.Ks(), +ks: H.Ks(), +h: R.True(H.mems(Nm.Keys.names(t, r), ks))) -> Gc.And(T(t, ks), R.True(H.mems(r, ks))):
  match t:
    case Nn.Trie.empty{}:
      ({==}, h)
    case Nn.Trie.node{_, +k, Some{_}, +lo, +hi}:
      names.one(k, Bool.and(Tin(lo, ks), Tin(hi, ks)), r, ks, K.and.l(H.mem(ks, k), H.mems(Nm.Keys.names(lo, Nm.Keys.names(hi, r)), ks), h),
        names.two(lo, hi, r, ks, names.in(lo, Nm.Keys.names(hi, r), ks, K.and.r(H.mem(ks, k), H.mems(Nm.Keys.names(lo, Nm.Keys.names(hi, r)), ks), h)), +x => names.in(hi, r, ks, x)))
    case Nn.Trie.node{_, _, None{}, +lo, +hi}:
      names.two(lo, hi, r, ks, names.in(lo, Nm.Keys.names(hi, r), ks, h), +x => names.in(hi, r, ks, x))

def names.all(+t: Keys()) -> T(t, Nm.Keys.names(t, Nil{})):
  +ks = Nm.Keys.names(t, Nil{})
  L.fst(T(t, ks), R.True(H.mems(Nil{}, ks)), names.in(t, Nil{}, ks, mems.self(ks)))

# The table of a program
# ----------------------

def Start() -> Nm.Seen:
  Nm.Seen{Nm.Keys.all(Nm.Labels.known(), Nn.Trie.empty{}), Nn.Trie.empty{}, Nil{}}

# its labels
def Table(+p: Fs.Prog) -> H.Ks():
  Ns.Names.keys(Nm.Prog.names(p))

def seen.table(n: Nm.Seen) -> T(Seen.keys(n), Ns.Names.keys(Nm.Names.of(n))):
  match n:
    case Nm.Seen{+ls, _, _}:
      names.all(ls)

def program.of(-bs: List<&2, Fl.Block>, +ks: H.Ks(), h: Has(H.Blocks.has(bs, ks), Seen.keys(Start()), ks)) -> Gc.And(R.True(H.Blocks.has(bs, ks)), H.Base(ks)):
  (a, t) = h
  (a, L.fst(R.True(H.mems(Nm.Labels.known(), ks)), T(Nn.Trie.empty{}, ks), keys.all(Nm.Labels.known(), Nn.Trie.empty{}, ks, t)))

# all of it: the blocks, and the names that each table starts with
def program(+p: Fs.Prog) -> Gc.And(R.True(H.Blocks.has(Fs.Prog.blocks(p), Table(p))), H.Base(Table(p))):
  +ks = Table(p)
  +bs = Fs.Prog.blocks(p)
  program.of(bs, ks, blocks(bs, Start(), ks, seen.table(Nm.Seen.blocks(bs, Start()))))

# FACT
def base(+p: Fs.Prog) -> H.Base(Table(p)):
  L.snd(R.True(H.Blocks.has(Fs.Prog.blocks(p), Table(p))), H.Base(Table(p)), program(p))

# FACT
def codes(+p: Fs.Prog) -> R.True(H.Blocks.has(Fs.Prog.blocks(p), Table(p))):
  L.fst(R.True(H.Blocks.has(Fs.Prog.blocks(p), Table(p))), H.Base(Table(p)), program(p))

# Runs
# ----

# each label of the state or of the value s is in the table of p
def Step.fine(s: Fl.Step, +p: Fs.Prog) -> Data:
  match s:
    case Fl.Step.next{t}:
      R.True(H.State.has(t, Table(p)))
    case Fl.Step.done{v}:
      R.True(H.Val.has(v, Table(p)))
    case _:
      Unit

def fine.to(s: Fl.Step, +p: Fs.Prog, h: Step.fine(s, p)) -> St.Step.in(s, Table(p)):
  match s h:
    case Fl.Step.next{_} h:
      h
    case Fl.Step.done{_} h:
      h
    case Fl.Step.stuck{} _:
      Unit{}
    case Fl.Step.wrong{} _:
      Unit{}

def fine.of(s: Fl.Step, +p: Fs.Prog, h: St.Step.in(s, Table(p))) -> Step.fine(s, p):
  match s h:
    case Fl.Step.next{_} h:
      h
    case Fl.Step.done{_} h:
      h
    case Fl.Step.stuck{} _:
      Unit{}
    case Fl.Step.wrong{} _:
      Unit{}

# FACT: so it is after any steps
def steps(+n: Nat, +p: Fs.Prog, +s: Fl.Step, h: Step.fine(s, p)) -> Step.fine(Fl.State.run(n, Fs.Prog.blocks(p), s), p):
  fine.of(Fl.State.run(n, Fs.Prog.blocks(p), s), p, St.run(n, Fs.Prog.blocks(p), s, Table(p), base(p), codes(p), fine.to(s, p, h)))

# In the words of names_law.bend
# ------------------------------

# each label of v is in ks
def Labels(v: Fl.Val, +ks: H.Ks()) -> Data:
  match v:
    case Fl.Val.lab{+k}:
      Nl.Has(ks, k)
    case Fl.Val.odd{+k}:
      Nl.Has(ks, k)
    case Fl.Val.ctor{+k, vs}:
      Gc.And(Nl.Has(ks, k), Labels(vs, ks))
    case Fl.Val.tup{_, a, b}:
      Gc.And(Labels(a, ks), Labels(b, ks))
    case Fl.Val.con{a, b}:
      Gc.And(Labels(a, ks), Labels(b, ks))
    case Fl.Val.fun{_, vs}:
      Labels(vs, ks)
    case Fl.Val.exp{_, vs}:
      Labels(vs, ks)
    case _:
      Unit

# FACT
def labels(v: Fl.Val, +ks: H.Ks(), +h: R.True(H.Val.has(v, ks))) -> Labels(v, ks):
  match v:
    case Fl.Val.lab{+k}:
      has(ks, k, h)
    case Fl.Val.odd{+k}:
      has(ks, k, h)
    case Fl.Val.ctor{+k, +vs}:
      (has(ks, k, K.and.l(H.mem(ks, k), H.Val.has(vs, ks), h)), labels(vs, ks, K.and.r(H.mem(ks, k), H.Val.has(vs, ks), h)))
    case Fl.Val.tup{_, +a, +b}:
      (labels(a, ks, K.and.l(H.Val.has(a, ks), H.Val.has(b, ks), h)), labels(b, ks, K.and.r(H.Val.has(a, ks), H.Val.has(b, ks), h)))
    case Fl.Val.con{+a, +b}:
      (labels(a, ks, K.and.l(H.Val.has(a, ks), H.Val.has(b, ks), h)), labels(b, ks, K.and.r(H.Val.has(a, ks), H.Val.has(b, ks), h)))
    case Fl.Val.fun{_, +vs}:
      labels(vs, ks, h)
    case Fl.Val.exp{_, +vs}:
      labels(vs, ks, h)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
