# build: shared proofs for target build ladders and compiler laws
# ===============================================================
#
# Target-independent proofs shared by Targets/Wasm/proofs/{build,laws}.bend and
# Targets/Spirv/proofs/{build,laws}.bend: the fallback ladder, runtime identity,
# status word identities, book node/size bounds, and session-gives helpers.

import Base
import ../../../Compiler/shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../../Session/impl.bend as Sn
import ../../../Shared/proofs/kit.bend as Wk
import ../../../Compiler/Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../../Compiler/Naive/proofs/size.bend as Si
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Names/impl.bend as Names
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/proofs/gc_num.bend as Nm
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../Compiler/Select/proofs/source.bend as So
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Pr
import ../../../Compiler/Drive/proofs/prog_whole.bend as Ho
import ../../../Compiler/proofs/reader_spec.bend as Rd
import ../../../Compiler/proofs/reader.bend as Re
import ../../../Compiler/proofs/reader_few.bend as Rf
import ../../../Compiler/proofs/arith.bend as Ar
import ../build.bend as Tb

def Bytes() -> Data:
  List<&2, Word(8n)>

# Fallback ladder
# ---------------

def ladder.one(-P: List<&2, Word(8n)> -> Type, -A: Type, a: A, +x: Maybe<&2, List<&2, Word(8n)>>, m: Maybe<&2, List<&2, Word(8n)>>, -r: List<&2, Word(8n)>,
  e: {x == m : Maybe<&2, List<&2, Word(8n)>>},
  h_some: (@+w: List<&2, Word(8n)> -> {x == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> A -> P(w)),
  h_none: ({x == None{} : Maybe<&2, List<&2, Word(8n)>>} -> A -> P(r))) -> P(Bd.Module.first(m, u => r)):
  match m e:
    case Some{+w} e0:
      h_some(w, e0, a)
    case None{} e0:
      h_none(e0, a)

# P holds of a two-step fallback ladder when it holds of both Some branches and of q when m2 is None
def ladder(-P: List<&2, Word(8n)> -> Type, -A: Type, a: A, +m1: Maybe<&2, List<&2, Word(8n)>>, +m2: Maybe<&2, List<&2, Word(8n)>>, -q: List<&2, Word(8n)>,
  h1: (@+w: List<&2, Word(8n)> -> {m1 == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> A -> P(w)),
  h2: (@+w: List<&2, Word(8n)> -> {m2 == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> A -> P(w)),
  hq: ({m2 == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(q))) -> P(Bd.Module.first(m1, u => Bd.Module.first(m2, v => q))):
  ladder.one(P, A, a, m1, m1, Bd.Module.first(m2, v => q), {==}, h1, no => a0 => ladder.one(P, A, a0, m2, m2, q, {==}, h2, no2 => a1 => hq(no2)))

# Build forms and runtime identity
# --------------------------------

def form.read(~limits: Cfg.Limits, ~O: Data, ~R: Data, ~own: O -> R,
  ~fast: R -> Names.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~plain: R -> Names.Trie<Bk.Def> -> Bd.Known -> Maybe<&2, List<&2, Word(8n)>>,
  ~status: R -> Nt.Wd -> List<&2, Word(8n)>,
  +o: O, +few: Bool, +n: Nat, +p: Bytes()) ->
  {Tb.Bytes.build.of(~limits, ~O, ~R, ~own, ~fast, ~plain, ~status, o, few, n, Bk.Book.read(p)) ==
   Tb.Bytes.build.read(~limits, ~O, ~R, ~own, ~fast, ~plain, ~status, o, few, n, p) : Bytes()}:
  match few:
    case True{}:
      {==}
    case False{}:
      {==}

def form.known(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.of.in(~limits, n, ds, Bd.Defs.of(ds)) == Bd.Known.of(~limits, n, ds) : Bd.Known}:
  {==}

def form.plain(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.plain(Bd.Known.of(~limits, n, ds)) == Bd.Known.of(~limits, 0n, ds) : Bd.Known}:
  {==}

# The runtime functions are compared one by one, where Bend finds that they are written alike;
# it would evaluate them all else.
def own.same(~memory: Rt.Layout) -> So.Same(Rt.Runtime.funs(~memory), Bd.Own.funs(~memory, Bd.Own{})):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def own.is(~memory: Rt.Layout) -> {Rt.Runtime.funs(~memory) == Bd.Own.funs(~memory, Bd.Own{}) : List<&2, Nt.Fun>}:
  So.same.eq(Rt.Runtime.funs(~memory), Bd.Own.funs(~memory, Bd.Own{}), own.same(~memory))

def status.big() -> {Ss.Status.word(False{}) == Nt.Status.memory() : Nt.Wd}:
  {==}

def status.none() -> {Ss.Status.word(True{}) == Nt.Status.none() : Nt.Wd}:
  {==}

# Books and bounds
# ----------------

def lt.to(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> Li.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.ff(Li.Le(1n, 0n), h)
    case 1n+p 0n:
      K.ff(Li.Le(2n+p, 0n), h)
    case 0n 1n+q:
      Li.le.zero(q)
    case 1n+p 1n+q:
      lt.to(p, q, h)

def lt.of(a: Nat, b: Nat, h: Li.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      K.ff({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      lt.of(p, q, h)

def lt.not(+a: Nat, +b: Nat, +l: Nat, h: Li.Le(Nat.mul(2n, a), l), g: Li.Le(1n+l, Nat.add(b, b)), t: Li.Le(1n+a, b) | Li.Le(1n+b, 1n+a)) -> Li.Le(1n+a, b):
  match t:
    case Inl{e}:
      e
    case Inr{+e}:
      Ar.no.less(Nat.add(b, b), Li.Le(1n+a, b),
        Li.lin([a, b, l], [Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, {==}, (e, (h, (g, {==})))))

# twice a is at most l, and l is less than twice b
def half.lt(+a: Nat, +l: Nat, +b: Nat, +c: Nat, +h: Li.Le(Nat.mul(2n, a), l), g: {Nat.is_lt(l, c) == True{} : Bool}, +e: {Nat.add(b, b) == c : Nat}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  lt.of(a, b, lt.not(a, b, l, h, (%Equal.sym(Nat, Nat.add(b, b), c, e) : Li.Le(1n+l, _); lt.to(l, c, g) : Li.Le(1n+l, Nat.add(b, b))), Ar.total(1n+a, b)))

def twice() -> {Nat.add(U32.to_nat(33554432), U32.to_nat(33554432)) == U32.to_nat(67108864) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(33554432), U32.to_nat(33554432)), U32.to_nat(U32.add(33554432, 33554432)), U32.to_nat(67108864), Nm.lit.add(33554432, 33554432, {==}),
    Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(33554432, 33554432), 67108864, {==}))

# a book that the compiler takes is small
def small(+p: Bytes(), +ds: List<&2, Bk.Def>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) -> {Nat.is_lt(Pr.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}:
  half.lt(Pr.Book.nodes(ds), List.length(&2, Word(8n), p), U32.to_nat(33554432), U32.to_nat(67108864), Rd.book.nodes(p, ds, read), Rd.few.yes(p, few), twice())

def ok(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(~limits, n, ds, hs), +small: {Nat.is_lt(Pr.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}) -> {Fs.Prog.is_ok(Pr.Book.prog(~limits, n, ds, hs)) == True{} : Bool}:
  Pr.prog.is_ok(~limits, n, ds, small, hs, hs.ok)

# bytes that are no book give nothing
def gives.none(-X: Type, ns: List<&2, Nat>, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, h: {Sn.Session.gives.of(None{}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> X:
  match ns:
    case Nil{}:
      Wk.none.some(Sn.Session.Trace, X, tr, h)
    case Con{_, _}:
      Wk.none.some(Sn.Session.Trace, X, tr, h)

def size.over(+a: U32, +c: U32, +l: Nat, +s: Nat, lt: {U32.is_lt(a, c) == True{} : Bool}, many: {Nat.is_le(U32.to_nat(c), l) == True{} : Bool}, size: {Nat.is_le(l, s) == True{} : Bool}) -> Li.Le(1n+U32.to_nat(a), s):
  Si.le.trans(1n+U32.to_nat(a), U32.to_nat(c), s, lt.to(U32.to_nat(a), U32.to_nat(c), Nm.lit.lt(a, c, lt)), Si.le.trans(U32.to_nat(c), l, s, many, size))

def some.none(-w: Bytes(), +m: Maybe<&2, List<&2, Word(8n)>>, a: {m == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, b: {m == None{} : Maybe<&2, List<&2, Word(8n)>>}, -X: Type) -> X:
  Wk.none.some(List<&2, Word(8n)>, X, w, (%b : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; a : {None{} == Some{w} : Maybe<&2, List<&2, Word(8n)>>}))

def none.there(+m: Maybe<&2, List<&2, Word(8n)>>, no: {m == None{} : Maybe<&2, List<&2, Word(8n)>>}, h: &u: List<&2, Word(8n)> -> {m == Some{u} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty:
  (u, e) = h
  some.none(u, m, e, no, Empty)

def quick.of(-X: Type, +s: Nat, +a: Nat, t: Li.Le(s, a) | Li.Le(1n+a, s), few: @h: {Nat.is_le(s, a) == True{} : Bool} -> Empty, large: @+h: Li.Le(1n+a, s) -> X) -> X:
  match t:
    case Inl{h}:
      Empty.absurd(X, few(h))
    case Inr{+h}:
      large(h)

def big.as(-a: Nat, -b: Nat, -y: Nat, e: {a == b : Nat}, h: {Nat.is_le(a, y) == True{} : Bool}) -> {Nat.is_le(b, y) == True{} : Bool}:
  %e : {Nat.is_le(_, y) == True{} : Bool}
  h

def gives.is(+p: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +ns: List<&2, Nat>, -t: Maybe<&2, Sn.Session.Trace>, h: {Sn.Session.gives(p, i, rs, ns) == t : Maybe<&2, Sn.Session.Trace>}) -> {Sn.Session.gives.of(Bk.Book.read(p), ns, i, rs) == t : Maybe<&2, Sn.Session.Trace>}:
  h
