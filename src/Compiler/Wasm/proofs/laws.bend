# compiler: the laws of sessions, for each optimization fuel
# ==========================================================
#
# Bd.Bytes.build(n) is the compiler with the fuel n. Here are the four laws of
# Session/spec.bend for it, for every n.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Session/spec.bend as Sp
import ../../../Session/proof.bend as Pf
import ../../../Wasm/impl.bend as Wa
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/lin.bend as Li
import ../../Naive/proofs/size.bend as Si
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../../Select/proofs/spec.bend as Ss
import ../Link/spec.bend as Ls
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Pr
import ../../Drive/proofs/prog_whole.bend as Ho
import ../../Runtime/proofs/gc_num.bend as Nm
import ../../proofs/reader_spec.bend as Rd
import ../../proofs/reader.bend as Re
import ../../proofs/reader_few.bend as Rf
import ../../proofs/arith.bend as Ar
import ../../proofs/core.bend as Co
import ./modules.bend as Mo
import ./build.bend as Bu
import ./batch.bend as Ba
import ../../proofs/huge.bend as Hu
import ../../../Shared/proofs/kit.bend as Wk
# the proofs of the laws that are used here
import ../Build/proofs/status.bend as Bt
import ../Build/proofs/plain.bend as Bp
import ../Build/impl.bend as Bui
import ../Build/program.bend as Bup

# Books of a compile
# ------------------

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
def small(+p: Mo.Bytes(), +ds: List<&2, Bk.Def>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) -> {Nat.is_lt(Pr.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}:
  half.lt(Pr.Book.nodes(ds), List.length(&2, Word(8n), p), U32.to_nat(33554432), U32.to_nat(67108864), Rd.book.nodes(p, ds, read), Rd.few.yes(p, few), twice())

def ok(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +small: {Nat.is_lt(Pr.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}) -> {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}:
  Pr.prog.is_ok(n, ds, small, hs, hs.ok)

# No wrong trace
# --------------
#
# Each claim on the module of a status is a function, and is written out as one: `bend -o`
# computes the module when it stands in the type of a claim that is given whole

def right.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Right(Bui.Bytes.build.of(Bd.Own{}, few, n, r), r):
  match few r:
    case False{} r0:
      +f => +i => +rs => +eng => +tr => h => Bu.case.big(w => Mo.Right(w, r0), n, r0, +f => +i => +rs => +eng => +tr => h => Mo.status.right(False{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), Bup.module.status(False{}), r0)(f)(i)(rs)(eng)(tr)(h), f, i, rs, eng, tr, h)
    case True{} None{}:
      +f => +i => +rs => +eng => +tr => h => Bu.case.none(w => Mo.Right(w, None{}), n, +f => +i => +rs => +eng => +tr => h => Mo.status.right(True{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(True{})), Bup.module.status(True{}), None{})(f)(i)(rs)(eng)(tr)(h), f, i, rs, eng, tr, h)
    case True{} Some{+ds}:
      +s = small(p, ds, g, e)
      +f => +i => +rs => +eng => +tr => h => Bu.case.book(w => Mo.Right(w, Some{ds}), n, ds, m => hs => h => w => made => Mo.right.prog(m, ds, hs, h, ok(m, ds, hs, h, s), w, made),
        no => +f => +i => +rs => +eng => +tr => h => Mo.status.right(False{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), Bup.module.status(False{}), Some{ds})(f)(i)(rs)(eng)(tr)(h), f, i, rs, eng, tr, h)

# A book of 2^26 bytes, or without a module
# -----------------------------------------

# bytes that are no book give nothing
def gives.none(-X: Type, ns: List<&2, Nat>, +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +tr: Sn.Session.Trace, h: {Sn.Session.gives.of(None{}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> X:
  match ns:
    case Nil{}:
      Wk.none.some(Sn.Session.Trace, X, tr, h)
    case Con{_, _}:
      Wk.none.some(Sn.Session.Trace, X, tr, h)

# its size is larger than that of each book that has a module for sure. a and c: 2^26 - 2^17 - 1
# and 2^26; l: the bytes; s: the size
def size.over(+a: U32, +c: U32, +l: Nat, +s: Nat, lt: {U32.is_lt(a, c) == True{} : Bool}, many: {Nat.is_le(U32.to_nat(c), l) == True{} : Bool}, size: {Nat.is_le(l, s) == True{} : Bool}) -> Li.Le(1n+U32.to_nat(a), s):
  Si.le.trans(1n+U32.to_nat(a), U32.to_nat(c), s, lt.to(U32.to_nat(a), U32.to_nat(c), Nm.lit.lt(a, c, lt)), Si.le.trans(U32.to_nat(c), l, s, many, size))

def big.size(+p: Mo.Bytes(), +ds: List<&2, Bk.Def>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, many: {Bd.Bytes.are_few(p, 0) == False{} : Bool}) -> Li.Le(1n+U32.to_nat(66977791), Pg.Form.size.defs(ds)):
  size.over(66977791, 67108864, List.length(&2, Word(8n), p), Pg.Form.size.defs(ds), {==}, Rd.few.no(p, many), Rd.book.size(p, ds, read))

# there is a module, so there is not none
def some.none(-w: Mo.Bytes(), +m: Maybe<&2, List<&2, Word(8n)>>, a: {m == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, b: {m == None{} : Maybe<&2, List<&2, Word(8n)>>}, -X: Type) -> X:
  Wk.none.some(List<&2, Word(8n)>, X, w, (%b : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; a : {None{} == Some{w} : Maybe<&2, List<&2, Word(8n)>>}))

# the memory for the largest book is not enough for these: so nothing is asked of w
def holds.none(-w: Mo.Bytes()) -> Mo.Holds(w, None{}):
  +i => +rs => +ns => +tr => +m => h => big => gives.none(Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> ->
    {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}>, ns, i, rs, tr, h)

def holds.large(-w: Mo.Bytes(), +ds: List<&2, Bk.Def>, +size: Li.Le(1n+U32.to_nat(66977791), Pg.Form.size.defs(ds))) -> Mo.Holds(w, Some{ds}):
  +i => +rs => +ns => +tr => +m => h => big => Empty.absurd(Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> ->
    {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}>, Hu.none.fits(ds, Sn.Session.largest.of(Some{ds}, ns, i, rs), m, size, big))

def holds.many(-w: Mo.Bytes(), +p: Mo.Bytes(), r: Maybe<List<&2, Bk.Def>>, many: {Bd.Bytes.are_few(p, 0) == False{} : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Holds(w, r):
  match r:
    case None{}:
      holds.none(w)
    case Some{+ds}:
      holds.large(w, ds, big.size(p, ds, g, many))

# without a module of its plain code a book is too large
def none.there(+m: Maybe<&2, List<&2, Word(8n)>>, no: {m == None{} : Maybe<&2, List<&2, Word(8n)>>}, h: &u: List<&2, Word(8n)> -> {m == Some{u} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty:
  (u, e) = h
  some.none(u, m, e, no, Empty)

def quick.size(+ds: List<&2, Bk.Def>, no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>}, few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(66977791)) == True{} : Bool}) -> Empty:
  none.there(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), no, Bp.module.wide(ds, few))

def quick.of(-X: Type, +s: Nat, +a: Nat, t: Li.Le(s, a) | Li.Le(1n+a, s), few: @h: {Nat.is_le(s, a) == True{} : Bool} -> Empty, large: @+h: Li.Le(1n+a, s) -> X) -> X:
  match t:
    case Inl{h}:
      Empty.absurd(X, few(h))
    case Inr{+h}:
      large(h)

def holds.quick(-w: Mo.Bytes(), +ds: List<&2, Bk.Def>, no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Mo.Holds(w, Some{ds}):
  quick.of(Mo.Holds(w, Some{ds}), Pg.Form.size.defs(ds), U32.to_nat(66977791), Ar.total(Pg.Form.size.defs(ds), U32.to_nat(66977791)), quick.size(ds, no), h => holds.large(w, ds, h))

# No other failure, enough memory, in the subset
# ----------------------------------------------

def fine.none(-w: Mo.Bytes()) -> Mo.Fine(w, None{}):
  +i => +rs => +ns => +tr => +m => h => gives.none(Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Mo.Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>, ns, i, rs, tr, h)

def fine.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Fine(Bui.Bytes.build.of(Bd.Own{}, few, n, r), r):
  match few r:
    case False{} r0:
      +i => +rs => +ns => +tr => +m => h => Bu.case.big(w => Mo.Fine(w, r0), n, r0, +i => +rs => +ns => +tr => +m => h => Mo.status.fine(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), Bup.module.status(False{}), r0)(i)(rs)(ns)(tr)(m)(h), i, rs, ns, tr, m, h)
    case True{} None{}:
      +i => +rs => +ns => +tr => +m => h => Bu.case.none(w => Mo.Fine(w, None{}), n, +i => +rs => +ns => +tr => +m => h => fine.none(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(True{})), i, rs, ns, tr, m, h), i, rs, ns, tr, m, h)
    case True{} Some{+ds}:
      +s = small(p, ds, g, e)
      +i => +rs => +ns => +tr => +m => h => Bu.case.book(w => Mo.Fine(w, Some{ds}), n, ds, m => hs => h => w => made => Mo.fine.prog(m, ds, hs, h, ok(m, ds, hs, h, s), w, made),
        no => +i => +rs => +ns => +tr => +m => h => Mo.status.fine(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), Bup.module.status(False{}), Some{ds})(i)(rs)(ns)(tr)(m)(h), i, rs, ns, tr, m, h)

def holds.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Holds(Bui.Bytes.build.of(Bd.Own{}, few, n, r), r):
  match few r:
    case False{} r0:
      +i => +rs => +ns => +tr => +m => h => big => holds.many(Bui.Bytes.build.of(Bd.Own{}, False{}, n, r0), p, r0, e, g, i, rs, ns, tr, m, h, big)
    case True{} None{}:
      +i => +rs => +ns => +tr => +m => h => big => holds.none(Bui.Bytes.build.of(Bd.Own{}, True{}, n, None{}), i, rs, ns, tr, m, h, big)
    case True{} Some{+ds}:
      +s = small(p, ds, g, e)
      +i => +rs => +ns => +tr => +m => h => big => Bu.case.book(w => Mo.Holds(w, Some{ds}), n, ds, m => hs => h => w => made => Mo.holds.prog(m, ds, hs, h, ok(m, ds, hs, h, s), w, made),
        no => +i => +rs => +ns => +tr => +m => h => big => holds.quick(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), ds, no, i, rs, ns, tr, m, h, big), i, rs, ns, tr, m, h, big)

# the program is a variable here: Bend would run the optimizer to compare two forms of it
def inside.prog(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +w: Mo.Bytes(), +made: {Ls.Source.module(Ss.Prog.source(p)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Mo.Inside(w):
  Mo.inside.of(Ss.Prog.source(p), w, made, Mo.valid(p, ok))

def inside.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Inside(Bui.Bytes.build.of(Bd.Own{}, few, n, r)):
  match few r:
    case False{} r0:
      +f => +i => +rs => +eng => Bu.case.big(w => Mo.Inside(w), n, r0, +f => +i => +rs => +eng => Mo.status.inside(False{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), Bup.module.status(False{}))(f)(i)(rs)(eng), f, i, rs, eng)
    case True{} None{}:
      +f => +i => +rs => +eng => Bu.case.none(w => Mo.Inside(w), n, +f => +i => +rs => +eng => Mo.status.inside(True{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(True{})), Bup.module.status(True{}))(f)(i)(rs)(eng), f, i, rs, eng)
    case True{} Some{+ds}:
      +s = small(p, ds, g, e)
      +f => +i => +rs => +eng => Bu.case.book(w => Mo.Inside(w), n, ds, m => hs => h => w => made => inside.prog(Pr.Book.prog(m, ds, hs), ok(m, ds, hs, h, s), w, made),
        no => +f => +i => +rs => +eng => Mo.status.inside(False{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), Bup.module.status(False{}))(f)(i)(rs)(eng), f, i, rs, eng)

# The laws
# --------

# the bytes a are in y, and b is another name for a. y is a variable: else Bend goes through
# all the 2^16 pages of Program.memory to compare two forms of a claim on it
def big.as(-a: Nat, -b: Nat, -y: Nat, e: {a == b : Nat}, h: {Nat.is_le(a, y) == True{} : Bool}) -> {Nat.is_le(b, y) == True{} : Bool}:
  %e : {Nat.is_le(_, y) == True{} : Bool}
  h

def right(+n: Nat, +p: Mo.Bytes()) -> Mo.Right(Bui.Bytes.build(n, p), Bk.Book.read(p)):
  %Bu.form.build(n, p) : Mo.Right(_, Bk.Book.read(p))
  right.of(n, p, Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def fine(+n: Nat, +p: Mo.Bytes()) -> Mo.Fine(Bui.Bytes.build(n, p), Bk.Book.read(p)):
  %Bu.form.build(n, p) : Mo.Fine(_, Bk.Book.read(p))
  fine.of(n, p, Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def holds(+n: Nat, +p: Mo.Bytes()) -> Mo.Holds(Bui.Bytes.build(n, p), Bk.Book.read(p)):
  %Bu.form.build(n, p) : Mo.Holds(_, Bk.Book.read(p))
  holds.of(n, p, Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def inside(+n: Nat, +p: Mo.Bytes()) -> Mo.Inside(Bui.Bytes.build(n, p)):
  %Bu.form.build(n, p) : Mo.Inside(_)
  inside.of(n, p, Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def no_wrong_trace(+n: Nat) -> Sp.Session.NoWrongTrace(p => Bui.Bytes.build(n, p)):
  +f => +p => +i => +rs => +eng => +tr => h => right(n, p, f, i, rs, eng, tr, h)

def no_other_failure(+n: Nat) -> Sp.Session.NoOtherFailure(p => Bui.Bytes.build(n, p)):
  +p => +i => +rs => +ns => +tr => +m => h => fine(n, p, i, rs, ns, tr, m, h)

def gives.is(+p: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +ns: List<&2, Nat>, -t: Maybe<&2, Sn.Session.Trace>, h: {Sn.Session.gives(p, i, rs, ns) == t : Maybe<&2, Sn.Session.Trace>}) -> {Sn.Session.gives.of(Bk.Book.read(p), ns, i, rs) == t : Maybe<&2, Sn.Session.Trace>}:
  h

def enough_memory(+n: Nat) -> Sp.Session.EnoughMemory(p => Bui.Bytes.build(n, p)):
  +p => +i => +rs => +ns => +tr => +m => h => big => holds(n, p, i, rs, ns, tr, m, gives.is(p, i, rs, ns, Some{tr}, h),
    big.as(Sn.Session.need(p, i, rs, ns), Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Bk.Book.read(p)), Sn.Session.largest.of(Bk.Book.read(p), ns, i, rs))), 16777216n), Pg.Program.memory(m), {==}, big))

def in_subset(+n: Nat) -> Sp.Session.InSubset(p => Bui.Bytes.build(n, p)):
  +f => +p => +i => +rs => +eng => inside(n, p, f, i, rs, eng)

# The laws of a run, with no answers
# ----------------------------------

def run.right(+n: Nat, +f: Nat, +p: Mo.Bytes(), +i: Mo.Bytes(), +eng: Wa.Wasm.Engine, +o: Mo.Bytes(), e: {Wa.Wasm.run(f, Bui.Bytes.build(n, p), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &k: Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  Ba.right(Bui.Bytes.build(n, p), Bk.Book.read(p), right(n, p), f, i, eng, o, e)

def run.fine(+n: Nat, +p: Mo.Bytes(), +i: Mo.Bytes(), +k: Nat, +o: Mo.Bytes(), +m: Word(64n), e: {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  &f: Nat -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Ba.Outcomes(Wa.Wasm.run(f, Bui.Bytes.build(n, p), i, Wa.Wasm.Engine{m, gs, a, cs, x}), o):
  Ba.fine(Bui.Bytes.build(n, p), Bk.Book.read(p), fine(n, p), i, k, o, m, e)

def run.holds(+n: Nat, +p: Mo.Bytes(), +i: Mo.Bytes(), +k: Nat, +o: Mo.Bytes(), +m: Word(64n), e: {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, big: {Nat.is_le(Pg.Program.need(p, i, k), Pg.Program.memory(m)) == True{} : Bool}) ->
  &f: Nat -> @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> -> {Wa.Wasm.run(f, Bui.Bytes.build(n, p), i, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  Ba.holds(Bui.Bytes.build(n, p), Bk.Book.read(p), holds(n, p), i, k, o, m, e, Pf.SPr.session_largest_eq_program_largest.of(Bk.Book.read(p), i, k),
    big.as(Pg.Program.need(p, i, k), Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Bk.Book.read(p)), Pg.Program.largest.of(Bk.Book.read(p), i, k))), 16777216n), Pg.Program.memory(m), {==}, big))

def run.inside(+n: Nat, +f: Nat, +p: Mo.Bytes(), +i: Mo.Bytes(), +eng: Wa.Wasm.Engine) -> {Wa.Wasm.run(f, Bui.Bytes.build(n, p), i, eng) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  Ba.inside(Bui.Bytes.build(n, p), inside(n, p), f, i, eng)
