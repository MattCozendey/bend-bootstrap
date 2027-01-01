# What the turns of the first module write
# ========================================
#
# As run.may of ../../Link/proofs/session_touched.bend, for the program of many lanes on one lane: the run in Native is never wrong, so no turn goes past what the program may do.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Link/proofs/session.bend as Ss
import ../../Link/spec.bend as Ls
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_four.bend as R
import ./lanes_boot_regs.bend as Lg
import ./lanes_x2_one.bend as O
import ./lanes_native.bend as Na
import ./alone_x2.bend as Ax
import ./lanes_x2.bend as X
import ./lanes_session.bend as Ses
import ../../Link/proofs/session_touched.bend as Te
import ../../Link/proofs/host_step.bend as Hs
import ../../../shared/outcome.bend as Oc
import ./lanes_boot_zero.bend as Lz
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/may.bend as May
import ../../Machine/proofs/host/model.bend as Md
import ../../Model/proofs/pages.bend as Mp0
import ../../tuning.bend as Tune
import ../../../shared/target.bend as T
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/impl.bend as Sv

# no run in Native is wrong
def Right(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +most: U32, +f: Nat) -> Type:
  @+oks: List<&2, Bool> -> {O.Low(f, q, i, rs, U32.to_nat(most), oks) != Nt.End.wrong{} : Nt.End}

def may.of(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, +f: Nat, +x: Md.Cfg, +k: Nat, +le: Li.Le(Rt.Start.pages(~Tune.layout()), U32.to_nat(most)), +gs: X.Grows(), ne: Right(q, i, rs, most, f),
  h: Ss.SessionOut(O.Bound(q, rs, f), f, Ses.Prog(O.Src(q)), i, rs, Lz.Mem(), Lg.Regs(), Rt.Start.pages(~Tune.layout()), Sure.Steps(k, x, most), gs, Nil{}, most)) -> {May.Steps.may(f, x, most) == True{} : Bool}:
  match h:
    case Tuple{+oks, Tuple{_, Inl{+w}}}:
      Empty.absurd({May.Steps.may(f, x, most) == True{} : Bool}, ne(oks)(Equal.trans(Nt.End, O.Low(f, q, i, rs, U32.to_nat(most), oks), O.Turns(q, i, rs, U32.to_nat(most), f, oks), Nt.End.wrong{}, O.turns.is(q, i, rs, U32.to_nat(most), f, oks, le), w)))
    case Tuple{+oks, Tuple{_, Inr{Inl{Tuple{_, Tuple{+j, Tuple{+vs, Tuple{+mb, Tuple{+b, Tuple{+r, Tuple{+hj, +e}}}}}}}}}}}:
      Te.before.on(Nat.add(k, j), f, x, most, pl, vs, mb, b, r, Ss.le.add.l(f, k, j, hj), Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k, j), x, most), Sure.Steps(j, Sure.Steps(k, x, most), most), Md.Cfg.on{vs, mb, b, r}, Hs.steps.add(k, j, x, most), e))
    case Tuple{+oks, Tuple{_, Inr{Inr{Tuple{+j, Tuple{_, +e}}}}}}:
      +t = {O.Turns(q, i, rs, U32.to_nat(most), f, oks) : Nt.End}
      Te.before.end(Nat.add(k, j), f, x, most, pl, Ls.End.outcome(Ss.End.prepend(Nil{}, t)), Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k, j), x, most), Sure.Steps(j, Sure.Steps(k, x, most), most), Md.Cfg.end{Ls.End.outcome(Ss.End.prepend(Nil{}, t))}, Hs.steps.add(k, j, x, most), e))

# LEMMA: no turn of the first module writes a word of control that is not its own
def may(+q: Fs.Prog, +code: List<&2, U32>, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, +f: Nat, +ts: X.Rounds(), +gs: X.Grows(), ne: Right(q, i, rs, most, f), h: O.Native(q, code, i, rs, free, most, f, ts, gs)) -> {May.Steps.may(f, O.Begin(code, i, rs, ts, gs), most) == True{} : Bool}:
  match h:
    case Inl{Tuple{_, Tuple{+k, Tuple{_, Tuple{_, +e}}}}}:
      Te.before.end(k, f, O.Begin(code, i, rs, ts, gs), most, pl, Oc.Outcome.out_of_memory{}, e)
    case Inr{Tuple{+gs2, Tuple{+k, Tuple{Tuple{_, Tuple{+le, _}}, so}}}}:
      may.of(q, i, rs, most, pl, f, O.Begin(code, i, rs, ts, gs), k, le, gs2, ne, so)

def right(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +f: Nat) -> Right(X.Joined(n, ds, hs), i, rs, Sv.Spirv.most(pages), f):
  +oks => +w => O.wrong.no(Empty, X.Joined(n, ds, hs), i, rs, False{}, O.Low(f, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks), O.fair(n, ds, hs, hk, ok, d, i, rs, False{}, pages, f, oks, _ => {==}), w)

def Mays(+z: X.Fixed) -> Type:
  @+ts: X.Rounds() -> @+gs: X.Grows() -> X.Grants(X.Run.free(X.Fixed.run(z)), gs) -> @+f: Nat -> {May.Steps.may(f, O.Begin(O.Fixed.code(z), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), ts, gs), X.Fixed.most(z)) == True{} : Bool}

# LEMMA: of each run
def mays(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim,
  +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim))) -> Mays(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)):
  +ts => +gs => +gr => +f => may(X.Joined(n, ds, hs), X.Made.code(m), i, rs, free, Sv.Spirv.most(pages), Md.shared.not(Sv.Spirv.most(pages), Mp0.most(pages)), f, ts, gs, right(n, ds, hs, hk, ok, d, i, rs, pages, f), Na.native()(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim))(f)(ts)(gs)(fi)(gr))
