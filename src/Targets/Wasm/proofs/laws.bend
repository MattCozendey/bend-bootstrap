# compiler: the laws of sessions, for each optimization fuel
# ==========================================================
#
# Bd.Bytes.build(n) is the compiler with the fuel n. Here are the four parts of
# its law (../spec.bend), for every n.

import Base
import ./layout_proof.bend as Lyt
import ../tuning.bend as Tune
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/proofs/build.bend as Sbu
import ../../shared/proofs/modules.bend as Smo
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../Model/impl.bend as Wa
import ../../../Shared/proofs/lin.bend as Li
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../Link/spec.bend as Ls
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Pr
import ../../../Compiler/proofs/reader_spec.bend as Rd
import ../../../Compiler/proofs/arith.bend as Ar
import ./modules.bend as Mo
import ./build.bend as Bu
import ../../../Compiler/proofs/huge.bend as Hu
# the proofs of the laws that are used here
import ../Build/proofs/status.bend as Bt
import ../Build/proofs/plain.bend as Bp
import ../Build/impl.bend as Bui
import ../Build/program.bend as Bup
import ../../../Shared/proofs/nums.bend as Nu

# No wrong trace
# --------------
#
# Each claim on the module of a status is a function, and is written out as one: `bend -o`
# computes the module when it stands in the type of a claim that is given whole

def right.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Right(Bui.Bytes.build.of(Bd.Own{}, few, n, r), r):
  match few r:
    case False{} r0:
      +f => +i => +rs => +eng => +tr => h => Bu.case.big(w => Mo.Right(w, r0), n, r0, +f => +i => +rs => +eng => +tr => h => Mo.status.right(False{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(False{})), Bup.module.status(False{}), r0)(f)(i)(rs)(eng)(tr)(h), f, i, rs, eng, tr, h)
    case True{} None{}:
      +f => +i => +rs => +eng => +tr => h => Bu.case.none(w => Mo.Right(w, None{}), n, +f => +i => +rs => +eng => +tr => h => Mo.status.right(True{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(True{})), Bup.module.status(True{}), None{})(f)(i)(rs)(eng)(tr)(h), f, i, rs, eng, tr, h)
    case True{} Some{+ds}:
      +s = Sbu.small(p, ds, g, e)
      +f => +i => +rs => +eng => +tr => h => Bu.case.book(w => Mo.Right(w, Some{ds}), n, ds, m => hs => h => w => made => Mo.right.prog(m, ds, hs, h, Sbu.ok(~Tune.limits(), m, ds, hs, h, s), w, made),
        no => +f => +i => +rs => +eng => +tr => h => Mo.status.right(False{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(False{})), Bup.module.status(False{}), Some{ds})(f)(i)(rs)(eng)(tr)(h), f, i, rs, eng, tr, h)

# A book of 2^26 bytes, or without a module
# -----------------------------------------

def big.size(+p: Mo.Bytes(), +ds: List<&2, Bk.Def>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, many: {Bd.Bytes.are_few(p, 0) == False{} : Bool}) -> Li.Le(1n+U32.to_nat(66977791), Pg.Form.size.defs(ds)):
  Sbu.size.over(66977791, 67108864, List.length(&2, Word(8n), p), Pg.Form.size.defs(ds), {==}, Rd.few.no(p, many), Rd.book.size(p, ds, read))

# the memory for the largest book is not enough for these: so nothing is asked of w
def holds.none(-w: Mo.Bytes()) -> Mo.Holds(w, None{}):
  +i => +rs => +ns => +tr => +m => h => big => Sbu.gives.none(Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> ->
    {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == T.Outcome.of(tr) : Oc.Outcome}>, ns, i, rs, tr, h)

def holds.large(-w: Mo.Bytes(), +ds: List<&2, Bk.Def>, +size: Li.Le(1n+U32.to_nat(66977791), Pg.Form.size.defs(ds))) -> Mo.Holds(w, Some{ds}):
  +i => +rs => +ns => +tr => +m => h => big => Empty.absurd(Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> ->
    {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == T.Outcome.of(tr) : Oc.Outcome}>, Hu.none.fits(ds, Sn.Session.largest.of(Some{ds}, ns, i, rs), m, size, big))

def holds.many(-w: Mo.Bytes(), +p: Mo.Bytes(), r: Maybe<List<&2, Bk.Def>>, many: {Bd.Bytes.are_few(p, 0) == False{} : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Holds(w, r):
  match r:
    case None{}:
      holds.none(w)
    case Some{+ds}:
      holds.large(w, ds, big.size(p, ds, g, many))

# without a module of its plain code a book is too large
def quick.size(+ds: List<&2, Bk.Def>, no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>}, few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(66977791)) == True{} : Bool}) -> Empty:
  Sbu.none.there(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), no, Bp.module.wide(ds, few))

def holds.quick(-w: Mo.Bytes(), +ds: List<&2, Bk.Def>, no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Mo.Holds(w, Some{ds}):
  Sbu.quick.of(Mo.Holds(w, Some{ds}), Pg.Form.size.defs(ds), U32.to_nat(66977791), Ar.total(Pg.Form.size.defs(ds), U32.to_nat(66977791)), quick.size(ds, no), h => holds.large(w, ds, h))

# No other failure, enough memory, in the subset
# ----------------------------------------------

def fine.none(-w: Mo.Bytes()) -> Mo.Fine(w, None{}):
  +i => +rs => +ns => +tr => +m => h => Sbu.gives.none(Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Mo.Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>, ns, i, rs, tr, h)

def fine.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Fine(Bui.Bytes.build.of(Bd.Own{}, few, n, r), r):
  match few r:
    case False{} r0:
      +i => +rs => +ns => +tr => +m => h => Bu.case.big(w => Mo.Fine(w, r0), n, r0, +i => +rs => +ns => +tr => +m => h => Mo.status.fine(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(False{})), Bup.module.status(False{}), r0)(i)(rs)(ns)(tr)(m)(h), i, rs, ns, tr, m, h)
    case True{} None{}:
      +i => +rs => +ns => +tr => +m => h => Bu.case.none(w => Mo.Fine(w, None{}), n, +i => +rs => +ns => +tr => +m => h => fine.none(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(True{})), i, rs, ns, tr, m, h), i, rs, ns, tr, m, h)
    case True{} Some{+ds}:
      +s = Sbu.small(p, ds, g, e)
      +i => +rs => +ns => +tr => +m => h => Bu.case.book(w => Mo.Fine(w, Some{ds}), n, ds, m => hs => h => w => made => Mo.fine.prog(m, ds, hs, h, Sbu.ok(~Tune.limits(), m, ds, hs, h, s), w, made),
        no => +i => +rs => +ns => +tr => +m => h => Mo.status.fine(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(False{})), Bup.module.status(False{}), Some{ds})(i)(rs)(ns)(tr)(m)(h), i, rs, ns, tr, m, h)

def holds.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Holds(Bui.Bytes.build.of(Bd.Own{}, few, n, r), r):
  match few r:
    case False{} r0:
      +i => +rs => +ns => +tr => +m => h => big => holds.many(Bui.Bytes.build.of(Bd.Own{}, False{}, n, r0), p, r0, e, g, i, rs, ns, tr, m, h, big)
    case True{} None{}:
      +i => +rs => +ns => +tr => +m => h => big => holds.none(Bui.Bytes.build.of(Bd.Own{}, True{}, n, None{}), i, rs, ns, tr, m, h, big)
    case True{} Some{+ds}:
      +s = Sbu.small(p, ds, g, e)
      +i => +rs => +ns => +tr => +m => h => big => Bu.case.book(w => Mo.Holds(w, Some{ds}), n, ds, m => hs => h => w => made => Mo.holds.prog(m, ds, hs, h, Sbu.ok(~Tune.limits(), m, ds, hs, h, s), w, made),
        no => +i => +rs => +ns => +tr => +m => h => big => holds.quick(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(False{})), ds, no, i, rs, ns, tr, m, h, big), i, rs, ns, tr, m, h, big)

# the program is a variable here: Bend would run the optimizer to compare two forms of it
def inside.prog(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +w: Mo.Bytes(), +made: {Ls.Source.module(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), p)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Mo.Inside(w):
  Mo.inside.of(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), p), w, made, Smo.valid(~Lyt.memory, ~Tune.limits(), p, ok))

def inside.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Inside(Bui.Bytes.build.of(Bd.Own{}, few, n, r)):
  match few r:
    case False{} r0:
      +f => +i => +rs => +eng => Bu.case.big(w => Mo.Inside(w), n, r0, +f => +i => +rs => +eng => Mo.status.inside(False{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(False{})), Bup.module.status(False{}))(f)(i)(rs)(eng), f, i, rs, eng)
    case True{} None{}:
      +f => +i => +rs => +eng => Bu.case.none(w => Mo.Inside(w), n, +f => +i => +rs => +eng => Mo.status.inside(True{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(True{})), Bup.module.status(True{}))(f)(i)(rs)(eng), f, i, rs, eng)
    case True{} Some{+ds}:
      +s = Sbu.small(p, ds, g, e)
      +f => +i => +rs => +eng => Bu.case.book(w => Mo.Inside(w), n, ds, m => hs => h => w => made => inside.prog(Pr.Book.prog(~Tune.limits(), m, ds, hs), Sbu.ok(~Tune.limits(), m, ds, hs, h, s), w, made),
        no => +f => +i => +rs => +eng => Mo.status.inside(False{}, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(False{})), Bup.module.status(False{}))(f)(i)(rs)(eng), f, i, rs, eng)

# The laws
# --------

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

# the memory of the law, as holds asks for it
def big.is(+p: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +ns: List<&2, Nat>, +m: Word(Nu.n64()), big: {Nat.is_le(Sn.Session.need(p, i, rs, ns), Pg.Program.memory(m)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(Nu.n64(), Nat.add(Pg.Program.size.of(Bk.Book.read(p)), Sn.Session.largest.of(Bk.Book.read(p), ns, i, rs))), Nu.n16777216()), Pg.Program.memory(m)) == True{} : Bool}:
  Sbu.big.as(Sn.Session.need(p, i, rs, ns), Nat.add(Nat.mul(Nu.n64(), Nat.add(Pg.Program.size.of(Bk.Book.read(p)), Sn.Session.largest.of(Bk.Book.read(p), ns, i, rs))), Nu.n16777216()), Pg.Program.memory(m), {==}, big)
