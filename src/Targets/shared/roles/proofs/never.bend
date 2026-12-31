# A call that a run needs is never wrong for a helper
# ====================================================
#
# q: the program of a book. u: an offer of a place of the run, with its own values, or the values that go over of a frame that gets stuck before its
# call. The helper runs the cut of the frame of u with these values over the hook. FACT Never: this run is not wrong, whatever its number of steps.
# All premises are Data. u is the real offer, and not each one that Offer.is_like takes for it: a list of one value and this value are one word in
# memory, but not in Flow.

import Base
import ../../target.bend as T
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Program/impl.bend as Pg
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ./call_spec.bend as C
import ./cut_ok.bend as Ok
import ./role_fine.bend as Rf

def Bs() -> Data:
  List<&2, T.Bytes()>

# some place of the run gives the offer u
def Needed(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +u: Pa.Offer) -> Data:
  Hp.Ex(Pa.Path, path => Hp.Ex(Nat, k =>
    {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), x => Pa.Place.offer(k, Fs.Prog.blocks(q), x)) == Some{u} : Maybe<&2, Pa.Offer>}))

# u has the values of a frame of the run that gets stuck before its call
def Stuck(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), u: Pa.Offer) -> Data:
  match u:
    case Pa.Offer{+f, +us, +hs}:
      Hp.Ex(Pa.Path, path => Hp.Ex(Fl.Val, vs => Hp.Ex(Nc.Holes(), gs => Hp.Ex(Nat, k =>
        Gc.And({Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>},
          Gc.And({Ro.Holes.are_in(gs, hs) == True{} : Bool},
            Gc.And({us == Ro.Values.left(vs, hs, 1n) : Fl.Val},
              {Ro.Step.sticks(k, Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs) == True{} : Bool})))))))

def Real(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +u: Pa.Offer) -> Data:
  Gc.Alt(Needed(q, i, rs, u), Stuck(q, i, rs, u))

def Prog.cuts(q: Fs.Prog) -> List<&2, Cu.Cut>:
  match q:
    case Fs.Prog{_, ps}:
      Cu.Parts.cuts(ps, 0n, Cu.End.call{})

# the helper of q at the call u, whose cut is g, after m steps
def Helper.at(~limits: Cfg.Limits, +q: Fs.Prog, +g: Nt.Fn, u: Pa.Offer, +m: Nat) -> Fl.Step:
  match u:
    case Pa.Offer{_, +us, _}:
      +bs = Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{}))
      Fl.State.run(m, bs, Fl.Step.app(bs, False{}, Fl.Val.fun{g, us}, Fl.Val.nullary(Pg.Program.name.nil()), [Fl.Frame{Cu.Hook.fn(), Fl.Val.nil{}}]))

def Is.cut(+q: Fs.Prog, +g: Nt.Fn, u: Pa.Offer) -> Data:
  match u:
    case Pa.Offer{+f, +us, _}:
      C.Cuts.has(Prog.cuts(q), f, g, Fl.Val.length(us))

# THE FACT, for the program q of the book of the bytes p. apart: no home of q has the name of the cuts or of the hook. With a def of the empty name the name of
# a cut would find a block of the program. The builder makes no role of such a program
# fine: q is well formed. Homes.are_ok gives it only with a bound on the bytes of the book; Run.good of steps.bend has it
def Never(~limits: Cfg.Limits) -> Type:
  @+n: Nat -> @+ds: List<&2, Bk.Def> -> @+hs: List<&2, Nt.Home> -> @+q: Fs.Prog -> @+p: T.Bytes() ->
    @+read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>} -> @+ok: Pr.Homes.are_ok(~limits, n, ds, hs) -> @+eq: {q == Pr.Book.prog(~limits, n, ds, hs) : Fs.Prog} -> @+apart: {Ok.Apart(q) == True{} : Bool} -> @+fine: {Fs.Prog.is_ok(q) == True{} : Bool} ->
    @+i: T.Bytes() -> @+rs: Bs() -> @+u: Pa.Offer -> @+real: Real(q, i, rs, u) -> @+g: Nt.Fn -> @+cut: Is.cut(q, g, u) -> @+m: Nat ->
      {Helper.at(~limits, q, g, u, m) == Fl.Step.wrong{} : Fl.Step} -> Empty
