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
import ../../../Shared/proofs/lin.bend as L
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
import ../Build/proofs/plain_rt.bend as Pla
import ../../proofs/room.bend as Roo
import ../../../Shared/proofs/arith.bend as Ari
import ./terms.bend as Te

# Books of a compile
# ------------------

def lt.to(a: Nat, b: Nat, h: Wk.Yes(Nat.is_lt(a, b))) -> L.Le(1n+a, b):
  match a b:
    case 0n 0n:
      Wk.ff(L.Le(1n, 0n), h)
    case 1n+p 0n:
      Wk.ff(L.Le(2n+p, 0n), h)
    case 0n 1n+q:
      Wk.le.of_zero(q)
    case 1n+p 1n+q:
      lt.to(p, q, h)

def lt.of(a: Nat, b: Nat, h: L.Le(1n+a, b)) -> Wk.Yes(Nat.is_lt(a, b)):
  match a b:
    case 0n 0n:
      Wk.ff(Wk.Yes(Nat.is_lt(0n, 0n)), h)
    case 1n+p 0n:
      Wk.ff(Wk.Yes(Nat.is_lt(1n+p, 0n)), h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      lt.of(p, q, h)

# twice a is at most l, and l is less than twice b
def half.lt(+a: Nat, +l: Nat, +b: Nat, +c: Nat, +h: L.Le(Nat.mul(2n, a), l), g: Wk.Yes(Nat.is_lt(l, c)), +e: {Nat.add(b, b) == c : Nat}) -> Wk.Yes(Nat.is_lt(a, b)):
  lt.of(a, b, {\{Inl: e2 => e2; \{Inr: e2 => Ar.no.less(Nat.add(b, b), L.Le(1n+a, b), L.le([a, b, l], [L.W{2n, L.V{1n}, L.V{0n}}, L.F{L.M{2n, L.V{0n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.P{L.V{1n}, L.V{1n}}}], L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.V{1n}, L.V{1n}}, (e2, (h, ((%Equal.sym(Nat, Nat.add(b, b), c, e) : L.Le(1n+l, _); lt.to(l, c, g) : L.Le(1n+l, Nat.add(b, b))), {==}))))); \{}}} : @t2: L.Le(1n+a, b) | L.Le(1n+b, 1n+a) -> L.Le(1n+a, b)}(Ar.total(1n+a, b)))

# a book that the compiler takes is small
def small(+p: Mo.Bytes(), +ds: List<&2, Bk.Def>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, few: Wk.Yes(Bd.Bytes.are_few(p, 0))) -> Wk.Yes(Nat.is_lt(Pr.Book.nodes(ds), U32.to_nat(33554432))):
  half.lt(Pr.Book.nodes(ds), List.length(&2, Word(8n), p), U32.to_nat(33554432), U32.to_nat(67108864), Rd.book.nodes(p, ds, read), Rd.few.yes(p, few), (%Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(33554432, 33554432), 67108864, {==}) : {Nat.add(U32.to_nat(33554432), U32.to_nat(33554432)) == _ : Nat}; Nm.lit.add(33554432, 33554432, {==})))

def ok(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +small: Wk.Yes(Nat.is_lt(Pr.Book.nodes(ds), U32.to_nat(33554432)))) -> Wk.Yes(Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs))):
  Pr.prog.is_ok(n, ds, small, hs, hs.ok)

# A book of 2^26 bytes, or without a module
# -----------------------------------------

# bytes that are no book give nothing
def gives.none(-X: Type, ns: List<&2, Nat>, +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +tr: Sn.Session.Trace, h: {Sn.Session.gives.of(None{}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> X:
  match ns:
    case Nil{}:
      Wk.none.some(Sn.Session.Trace, X, tr, h)
    case Con{_, _}:
      Wk.none.some(Sn.Session.Trace, X, tr, h)

# the memory for the largest book is not enough for these: so nothing is asked of w
def holds.none(-w: Mo.Bytes()) -> Mo.Holds(w, None{}):
  +i => +rs => ns => +tr => m => h => big => gives.none(Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: Wk.Yes(Wa.Wasm.holds(cs, Pg.Program.frames())) -> @+x: List<&2, Bool> ->
    {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}>, ns, i, rs, tr, h)

def holds.large(-w: Mo.Bytes(), +ds: List<&2, Bk.Def>, +size: L.Le(1n+U32.to_nat(66977791), Pg.Form.size.defs(ds))) -> Mo.Holds(w, Some{ds}):
  +i => +rs => ns => tr => +m => h => big => Empty.absurd(Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: Wk.Yes(Wa.Wasm.holds(cs, Pg.Program.frames())) -> @+x: List<&2, Bool> ->
    {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}>, Hu.over(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs), 16777216n, U32.to_nat(131072), U32.to_nat(262656), Nat.min(Word.to_nat(64n, m), 65536n), 65536n, Hu.page(), Roo.big.to(ds, Sn.Session.largest.of(Some{ds}, ns, i, rs), m, big), L.le([Nat.min(Word.to_nat(64n, m), 65536n), 65536n, U32.to_nat(131072)], [L.W{2n, L.V{0n}, L.V{1n}}, L.F{L.M{2n, L.V{1n}}, L.V{2n}}], L.M{2n, L.V{0n}}, L.V{2n}, (Ari.le.to(Nat.min(Word.to_nat(64n, m), 65536n), 65536n, 65536n, Ari.min.r(Word.to_nat(64n, m), 65536n), {==}), (Hu.two(), {==}))), (%Equal.sym(Nat, Hu.Most(U32.to_nat(131072)), U32.to_nat(66977792), Hu.times(131072, 1179648, 9437184, 9568256, 66977792, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) : L.Le(_, Pg.Form.size.defs(ds)); %Hu.next(66977791, 66977792, {==}, {==}) : L.Le(_, Pg.Form.size.defs(ds)); size), Hu.counted(), Hu.few()))

def holds.many(-w: Mo.Bytes(), +p: Mo.Bytes(), r: Maybe<List<&2, Bk.Def>>, many: Wk.No(Bd.Bytes.are_few(p, 0)), g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Holds(w, r):
  match r:
    case None{}:
      holds.none(w)
    case Some{+ds}:
      holds.large(w, ds, Si.le.trans(1n+U32.to_nat(66977791), U32.to_nat(67108864), Pg.Form.size.defs(ds), lt.to(U32.to_nat(66977791), U32.to_nat(67108864), Nm.lit.lt(66977791, 67108864, {==})), Si.le.trans(U32.to_nat(67108864), List.length(&2, Word(8n), p), Pg.Form.size.defs(ds), Rd.few.no(p, many), Rd.book.size(p, ds, g))))

def quick.size(+ds: List<&2, Bk.Def>, no: {Te.module.of(ds) == None{} : Maybe<&2, List<&2, Word(8n)>>}, few: Wk.Yes(Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(66977791)))) -> Empty:
  {\{Tuple: u => e => Wk.none.some(List<&2, Word(8n)>, Empty, u, (%no : {_ == Some{u} : Maybe<&2, List<&2, Word(8n)>>}; e : {None{} == Some{u} : Maybe<&2, List<&2, Word(8n)>>})); \{}} : @h2: (&u2: List<&2, Word(8n)> -> {Te.module.of(ds) == Some{u2} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty}((Bp.Bytes(Ob.Obj.of(Rt.Runtime.funs()), ds), Bp.module.of(66977791, Rt.Runtime.funs(), ds, Bt.runtime.few(), Pla.runtime.small(), few, {==}, {==})))

def holds.quick(-w: Mo.Bytes(), +ds: List<&2, Bk.Def>, no: {Te.module.of(ds) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Mo.Holds(w, Some{ds}):
  {\{Inl: h2 => Empty.absurd(Mo.Holds(w, Some{ds}), quick.size(ds, no)(h2)); \{Inr: h2 => holds.large(w, ds, h2); \{}}} : @t2: L.Le(Pg.Form.size.defs(ds), U32.to_nat(66977791)) | L.Le(1n+U32.to_nat(66977791), Pg.Form.size.defs(ds)) -> Mo.Holds(w, Some{ds})}(Ar.total(Pg.Form.size.defs(ds), U32.to_nat(66977791)))

# No other failure, enough memory, in the subset
# ----------------------------------------------

def fine.none(-w: Mo.Bytes()) -> Mo.Fine(w, None{}):
  +i => +rs => ns => +tr => m => h => gives.none(Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Mo.Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>, ns, i, rs, tr, h)

# The laws
# --------

# the bytes a are in y, and b is another name for a. y is a variable: else Bend goes through
# all the 2^16 pages of Program.memory to compare two forms of a claim on it
def big.as(-a: Nat, -b: Nat, -y: Nat, e: {a == b : Nat}, h: Wk.Yes(Nat.is_le(a, y))) -> Wk.Yes(Nat.is_le(b, y)):
  %e : Wk.Yes(Nat.is_le(_, y))
  h

def right(+n: Nat, +p: Mo.Bytes()) -> Mo.Right(Bui.Bytes.build(n, p), Bk.Book.read(p)):
  +t1 = Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{}))
  %Bu.form.build(n, p) : Mo.Right(_, Bk.Book.read(p))
  {\{False: r0 => e2 => g2 => (+f => +i => +rs => +eng => +tr => h => Bu.case.big(w => Mo.Right(w, r0), n, r0, +f => +i => +rs => +eng => +tr => h => Mo.status.right(False{}, t1, Bup.module.status(False{}), r0)(f)(i)(rs)(eng)(tr)(h), f, i, rs, eng, tr, h)); \{True: \{None: e2 => g2 => (+f => +i => +rs => +eng => +tr => h => Bu.case.none(w => Mo.Right(w, None{}), n, +f => +i => +rs => +eng => +tr => h => Mo.status.right(True{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(True{})), Bup.module.status(True{}), None{})(f)(i)(rs)(eng)(tr)(h), f, i, rs, eng, tr, h)); \{Some: +ds => e2 => g2 => (+s = small(p, ds, g2, e2); +f => +i => +rs => +eng => +tr => h => Bu.case.book(w => Mo.Right(w, Some{ds}), n, ds, m => hs => h => w => made => Mo.right.prog(m, ds, hs, h, ok(m, ds, hs, h, s), w, made), no => +f => +i => +rs => +eng => +tr => h => Mo.status.right(False{}, t1, Bup.module.status(False{}), Some{ds})(f)(i)(rs)(eng)(tr)(h), f, i, rs, eng, tr, h)); \{}}}; \{}}} : @few2: Bool -> @r2: Maybe<List<&2, Bk.Def>> -> @e2: {Bd.Bytes.are_few(p, 0) == few2 : Bool} -> @g2: {Bk.Book.read(p) == r2 : Maybe<List<&2, Bk.Def>>} -> Mo.Right(Bui.Bytes.build.of(Bd.Own{}, few2, n, r2), r2)}(Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def fine(+n: Nat, +p: Mo.Bytes()) -> Mo.Fine(Bui.Bytes.build(n, p), Bk.Book.read(p)):
  +t1 = Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{}))
  %Bu.form.build(n, p) : Mo.Fine(_, Bk.Book.read(p))
  {\{False: r0 => e2 => g2 => (+i => +rs => +ns => +tr => +m => h => Bu.case.big(w => Mo.Fine(w, r0), n, r0, +i => +rs => +ns => +tr => +m => h => Mo.status.fine(t1, Bup.module.status(False{}), r0)(i)(rs)(ns)(tr)(m)(h), i, rs, ns, tr, m, h)); \{True: \{None: e2 => g2 => (+i => +rs => +ns => +tr => +m => h => Bu.case.none(w => Mo.Fine(w, None{}), n, +i => +rs => +ns => +tr => +m => h => fine.none(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(True{})), i, rs, ns, tr, m, h), i, rs, ns, tr, m, h)); \{Some: +ds => e2 => g2 => (+s = small(p, ds, g2, e2); +i => +rs => +ns => +tr => +m => h => Bu.case.book(w => Mo.Fine(w, Some{ds}), n, ds, m => hs => h => w => made => Mo.fine.prog(m, ds, hs, h, ok(m, ds, hs, h, s), w, made), no => +i => +rs => +ns => +tr => +m => h => Mo.status.fine(t1, Bup.module.status(False{}), Some{ds})(i)(rs)(ns)(tr)(m)(h), i, rs, ns, tr, m, h)); \{}}}; \{}}} : @few2: Bool -> @r2: Maybe<List<&2, Bk.Def>> -> @e2: {Bd.Bytes.are_few(p, 0) == few2 : Bool} -> @g2: {Bk.Book.read(p) == r2 : Maybe<List<&2, Bk.Def>>} -> Mo.Fine(Bui.Bytes.build.of(Bd.Own{}, few2, n, r2), r2)}(Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def holds(+n: Nat, +p: Mo.Bytes()) -> Mo.Holds(Bui.Bytes.build(n, p), Bk.Book.read(p)):
  %Bu.form.build(n, p) : Mo.Holds(_, Bk.Book.read(p))
  {\{False: r0 => e2 => g2 => (i => rs => ns => tr => m => h => big => holds.many(Bui.Bytes.build.of(Bd.Own{}, False{}, n, r0), p, r0, e2, g2, i, rs, ns, tr, m, h, big)); \{True: \{None: e2 => g2 => (i => rs => ns => tr => m => h => big => holds.none(Bui.Bytes.build.of(Bd.Own{}, True{}, n, None{}), i, rs, ns, tr, m, h, big)); \{Some: +ds => e2 => g2 => (+s = small(p, ds, g2, e2); +i => +rs => +ns => +tr => +m => h => big => Bu.case.book(w => Mo.Holds(w, Some{ds}), n, ds, m => hs => h => w => made => Mo.holds.prog(m, ds, hs, h, ok(m, ds, hs, h, s), w, made), no => +i => +rs => +ns => +tr => +m => h => big => holds.quick(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), ds, no, i, rs, ns, tr, m, h, big), i, rs, ns, tr, m, h, big)); \{}}}; \{}}} : @few2: Bool -> @r2: Maybe<List<&2, Bk.Def>> -> @e2: {Bd.Bytes.are_few(p, 0) == few2 : Bool} -> @g2: {Bk.Book.read(p) == r2 : Maybe<List<&2, Bk.Def>>} -> Mo.Holds(Bui.Bytes.build.of(Bd.Own{}, few2, n, r2), r2)}(Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def inside(+n: Nat, +p: Mo.Bytes()) -> Mo.Inside(Bui.Bytes.build(n, p)):
  +t1 = Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{}))
  %Bu.form.build(n, p) : Mo.Inside(_)
  {\{False: r0 => e2 => g2 => (+f => +i => +rs => +eng => Bu.case.big(w => Mo.Inside(w), n, r0, +f => +i => +rs => +eng => Mo.status.inside(False{}, t1, Bup.module.status(False{}))(f)(i)(rs)(eng), f, i, rs, eng)); \{True: \{None: e2 => g2 => (+f => +i => +rs => +eng => Bu.case.none(w => Mo.Inside(w), n, +f => +i => +rs => +eng => Mo.status.inside(True{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(True{})), Bup.module.status(True{}))(f)(i)(rs)(eng), f, i, rs, eng)); \{Some: +ds => e2 => g2 => (+s = small(p, ds, g2, e2); +f => +i => +rs => +eng => Bu.case.book(w => Mo.Inside(w), n, ds, +m => +hs => h => w => made => Mo.inside.of(Ss.Prog.source(Pr.Book.prog(m, ds, hs)), w, made, Mo.valid(Pr.Book.prog(m, ds, hs), ok(m, ds, hs, h, s))), no => +f => +i => +rs => +eng => Mo.status.inside(False{}, t1, Bup.module.status(False{}))(f)(i)(rs)(eng), f, i, rs, eng)); \{}}}; \{}}} : @few2: Bool -> @r2: Maybe<List<&2, Bk.Def>> -> @e2: {Bd.Bytes.are_few(p, 0) == few2 : Bool} -> @g2: {Bk.Book.read(p) == r2 : Maybe<List<&2, Bk.Def>>} -> Mo.Inside(Bui.Bytes.build.of(Bd.Own{}, few2, n, r2))}(Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def no_wrong_trace(+n: Nat) -> Sp.Session.NoWrongTrace(p => Bui.Bytes.build(n, p)):
  f => p => i => rs => eng => tr => h => right(n, p, f, i, rs, eng, tr, h)

def no_other_failure(+n: Nat) -> Sp.Session.NoOtherFailure(p => Bui.Bytes.build(n, p)):
  p => i => rs => ns => tr => m => h => fine(n, p, i, rs, ns, tr, m, h)

def enough_memory(+n: Nat) -> Sp.Session.EnoughMemory(p => Bui.Bytes.build(n, p)):
  +p => +i => +rs => +ns => tr => +m => h => big => holds(n, p, i, rs, ns, tr, m, h,
    big.as(Sn.Session.need(p, i, rs, ns), Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Bk.Book.read(p)), Sn.Session.largest.of(Bk.Book.read(p), ns, i, rs))), 16777216n), Pg.Program.memory(m), {==}, big))

def in_subset(+n: Nat) -> Sp.Session.InSubset(p => Bui.Bytes.build(n, p)):
  f => p => i => rs => eng => inside(n, p, f, i, rs, eng)

# The laws of a run, with no answers
# ----------------------------------

def run.right(+n: Nat, +f: Nat, +p: Mo.Bytes(), +i: Mo.Bytes(), +eng: Wa.Wasm.Engine, +o: Mo.Bytes(), e: {Wa.Wasm.run(f, Bui.Bytes.build(n, p), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &k: Nat -> {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  Ba.right(Bui.Bytes.build(n, p), Bk.Book.read(p), right(n, p), f, i, eng, o, e)

def run.fine(+n: Nat, +p: Mo.Bytes(), +i: Mo.Bytes(), +k: Nat, +o: Mo.Bytes(), +m: Word(64n), e: {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  &f: Nat -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Ba.Outcomes(Wa.Wasm.run(f, Bui.Bytes.build(n, p), i, Wa.Wasm.Engine{m, gs, a, cs, x}), o):
  Ba.fine(Bui.Bytes.build(n, p), Bk.Book.read(p), fine(n, p), i, k, o, m, e)

def run.holds(+n: Nat, +p: Mo.Bytes(), +i: Mo.Bytes(), +k: Nat, +o: Mo.Bytes(), +m: Word(64n), e: {Pg.Program.gives(p, i, k) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, big: Wk.Yes(Nat.is_le(Pg.Program.need(p, i, k), Pg.Program.memory(m)))) ->
  &f: Nat -> @+cs: List<&2, Nat> -> @deep: Wk.Yes(Wa.Wasm.holds(cs, Pg.Program.frames())) -> @+x: List<&2, Bool> -> {Wa.Wasm.run(f, Bui.Bytes.build(n, p), i, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  Ba.holds(Bui.Bytes.build(n, p), Bk.Book.read(p), holds(n, p), i, k, o, m, e, Pf.SPr.session_largest_eq_program_largest.of(Bk.Book.read(p), i, k),
    big.as(Pg.Program.need(p, i, k), Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Bk.Book.read(p)), Pg.Program.largest.of(Bk.Book.read(p), i, k))), 16777216n), Pg.Program.memory(m), {==}, big))

def run.inside(+n: Nat, +f: Nat, +p: Mo.Bytes(), +i: Mo.Bytes(), +eng: Wa.Wasm.Engine) -> {Wa.Wasm.run(f, Bui.Bytes.build(n, p), i, eng) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  Ba.inside(Bui.Bytes.build(n, p), inside(n, p), f, i, eng)
