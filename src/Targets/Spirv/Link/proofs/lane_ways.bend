# A run of Native from any function, in turns of the machine
# ==========================================================
#
# FACT way: ./ins_turns.bend, follows, for the run of Native itself and not for the one up to the next function. So what is proven of a run holds of the turns: where the run passes a function, there comes the machine (stop); at
# its last word the machine is before the return of this word (last); and at a trap it says so (trap).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/walk.bend as Hw
import ../../Machine/proofs/host/model.bend as Md
import ./cells.bend as Ce
import ./contracts.bend as Ic
import ./rel.bend as Re
import ./ins.bend as I
import ./ins_hop.bend as H
import ./ins_walk.bend as Wk
import ./ins_turns.bend as Tu

# the run of n steps of the code c comes to the end a
def Natural(a: Wk.Aim, +n: Nat, +c: Nt.Ins, +us: List<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs()) -> Data:
  match a:
    case Wk.Aim.stop{+g}:
      P.Passes(n, c, us, s, fs, g)
    case Wk.Aim.last{+w, +t}:
      {Nt.Ins.run(n, c, us, s, fs) == Nt.Res.ret{w, t} : Nt.Res}
    case Wk.Aim.trap{}:
      {Nt.Ins.run(n, c, us, s, fs) == Nt.Res.trap{} : Nt.Res}

def natural(a: Wk.Aim, +n: Nat, +c: Nt.Ins, +us: List<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs(), h: Natural(a, n, c, us, s, fs)) -> Wk.To(a, Ho.run(n, c, us, s, fs), fs):
  match a:
    case Wk.Aim.stop{+g}:
      Ho.comes(n, c, us, s, fs, g, h)
    case Wk.Aim.last{+w, +t}:
      Equal.trans(Nt.Res, Ho.Last(Ho.run(n, c, us, s, fs), fs), Nt.Ins.run(n, c, us, s, fs), Nt.Res.ret{w, t}, Equal.sym(Nt.Res, Nt.Ins.run(n, c, us, s, fs), Ho.Last(Ho.run(n, c, us, s, fs), fs), Ho.last(n, c, us, s, fs)), h)
    case Wk.Aim.trap{}:
      Equal.trans(Nt.Res, Ho.Last(Ho.run(n, c, us, s, fs), fs), Nt.Ins.run(n, c, us, s, fs), Nt.Res.trap{}, Equal.sym(Nt.Res, Nt.Ins.run(n, c, us, s, fs), Ho.Last(Ho.run(n, c, us, s, fs), fs), Ho.last(n, c, us, s, fs)), h)

# what the turns from vs and v do, with the answers oks of the engine
def Ways(+n: Nat, +ev: I.Env, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +st: I.St, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Tu.Rounds(), +gs: Tu.Grants(), +oks: List<&2, Bool>) -> Type:
  @+a: Wk.Aim -> Natural(a, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) -> Tu.Ends(a, vs, v, b, ts, gs, ev)

def way.of(+n: Nat, +ev: I.Env, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +st: I.St, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Tu.Rounds(), +gs: Tu.Grants(),
  h: Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Has.host(I.Env.most(ev)), gs, oks), @+a: Wk.Aim -> Wk.To(a, H.HopRun(n, c, us, st, ev, oks), I.Env.fs(ev)) -> Tu.Ends(a, vs, v, b, ts, gs, ev))>) ->
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Has.host(I.Env.most(ev)), gs, oks), Ways(n, ev, us, c, st, vs, v, b, ts, gs, oks))>:
  (+oks, (ho, go)) = h
  (oks, (ho, +a => t => go(a)(natural(a, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev), t))))

# FACT way
def way(+n: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +st: I.St, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Tu.Rounds(), +gs: Tu.Grants(),
  +pe: I.Env.pe(ev, v), +e: {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, h: H.Comes(f, us, ev, H.Low(), st, v, gs, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)))) ->
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Has.host(I.Env.most(ev)), gs, oks), Ways(n, ev, us, c, st, vs, v, b, ts, gs, oks))>:
  way.of(n, ev, us, c, st, vs, v, b, ts, gs, Tu.follows(n, ev, hm, hx, f, us, c, st, vs, v, b, ts, gs, pe, e, h))
