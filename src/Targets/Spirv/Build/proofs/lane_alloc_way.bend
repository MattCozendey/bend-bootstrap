# The room for the input, in turns of the machine
# ===============================================
#
# FACT allocs: from a lane before the first instruction of Rt.alloc, whatever the host answers, the machine comes before the return of an address, and with the bytes of the host there the lane is as FACT first of ./lane_first.bend
# asks; or before the return of none, when there is no more memory. From last_alloc.bend of ../../../../Compiler/Select/proofs/own and `way` of ../../Link/proofs/lane_ways.bend.

import Base
import ../../../../Compiler/Select/proofs/turn_free.bend as Fr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Se
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_bytes.bend as Lb
import ../../../../Compiler/Runtime/proofs/lane_alloc.bend as La
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_alloc.bend as Lo
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/walk.bend as Hw
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/rel.bend as Lr9
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ins_turns.bend as Tu
import ../../Link/proofs/lane_ways.bend as Wa
import ./lane_done_way.bend as Dw
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_runs.bend as Ru

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def No() -> Gc.Lim:
  Gc.Lim.none{}

def Fn() -> Nt.Fn:
  Nt.Fn.rt{Rt.Rt.alloc()}

# where the machine comes at the end e
def At(+T: Dw.Begin, e: La.End) -> Data:
  match e:
    case La.End.goes{+a, +t, _, _, _, _}:
      Dw.Last(T, Nt.Wd.adr{a}, t)
    case La.End.full{+t}:
      Dw.Last(T, Nt.Wd.none{}, t)

def at.of(e: La.End, +T: Dw.Begin, +r0: Nt.Res, go: (@+w1: Nt.Wd -> @+s: Nt.State -> {r0 == Nt.Res.ret{w1, s} : Nt.Res} -> Dw.Last(T, w1, s)), h: {r0 == La.End.res(e) : Nt.Res}) -> At(T, e):
  match e:
    case La.End.goes{+a, +t, _, _, _, _}:
      go(Nt.Wd.adr{a})(t)(h)
    case La.End.full{+t}:
      go(Nt.Wd.none{})(t)(h)

def runs.end(+p: Nat, +max: Nat, +r: Nt.Res, +e: Nt.Res, +enough: Gc.Le(Gc.Steps(max), p), h: Gc.Runs(p, max, r, e)) -> {r == e : Nt.Res}:
  match h:
    case Inl{a}:
      a
    case Inr{Tuple{_, lt}}:
      Se.no.both({r == e : Nt.Res}, p, Gc.Steps(max), K.lt.le(p, Gc.Steps(max), lt), enough)

# with answers oks that fit to those of the host
def Out(+T: Dw.Begin, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +pg: Nat, +x: Gc.Tree, +bs: List<&2, Word(8n)>) -> Data:
  Hp.Ex(List<&2, Bool>, oks => Gc.And(Dw.Fits(T, oks), Hp.Ex(La.End, e => Gc.And(Lo.End.is(No(), l, y, max, us, Dw.Eng(pg, max, oks), x, bs, e), At(T, e)))))

def out.at(+T: Dw.Begin, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +x: Gc.Tree, +bs: List<&2, Word(8n)>, go: (@+w1: Nt.Wd -> @+s: Nt.State -> {Lb.Alloc(1n+Gc.Steps(max), La.Len(bs), Lm.St(m, r, g, us), fs) == Nt.Res.ret{w1, s} : Nt.Res} -> Dw.Last(T, w1, s)),
  h: Lo.Allocs(No(), l, y, max, us, fs, m, r, g, x, bs)) -> Hp.Ex(La.End, e => Gc.And(Lo.End.is(No(), l, y, max, us, g, x, bs, e), At(T, e))):
  (+e, (ends, runs)) = h
  +p = Gc.Steps(max)
  +r0 = Lb.Alloc(1n+p, La.Len(bs), Lm.St(m, r, g, us), fs)
  (e, (ends, at.of(e, T, r0, go, runs.end(p, max, r0, La.End.res(e), K.le.refl(p), runs(p)))))

def out.of(+T: Dw.Begin, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +em: {max == Md.Max(I.Env.most(Dw.Begin.ev(T))) : Nat}, +us: Words(), +w: Nat, +m: Words(), +r: Gc.Regs, +pg: Nat, +new: Spots(), +old: Spots(), +given: Lo.Given(No(), l, y, us, I.Env.fs(Dw.Begin.ev(T)), w, Dw.Eng(pg, max, Nil{})),
  +live: Ls.Live(l, y, No(), max, r, Dw.Eng(pg, max, Nil{}), new, old), +flats: Ow.Flats(Ls.own(l), m, max), +x: Gc.Tree, +pure: Ak.Pure(x), +no: Fr.Free(x), +holds: Ow.Holds(Ls.own(l), x, m, new, old, Gc.Regs.next(r)), +bs: List<&2, Word(8n)>, +c: Nt.Ins, +e: {Wk.Code(Fn(), [Nt.Wd.num{La.Len(bs)}], I.Env.fs(Dw.Begin.ev(T))) == Some{c} : Maybe<&2, Nt.Ins>},
  h: Dw.Follows(T, 1n+Gc.Steps(max), [Nt.Wd.num{La.Len(bs)}], c, I.St{m, Dw.Regs(r, us), pg})) -> Out(T, l, y, max, us, pg, x, bs):
  (+oks, (ho, go)) = h
  +g = {Dw.Eng(pg, max, oks) : Hp.Eng}
  +n = {1n+Gc.Steps(max) : Nat}
  +ws = {[Nt.Wd.num{La.Len(bs)}] : Words()}
  +s = Lm.St(m, r, g, us)
  +fs = I.Env.fs(Dw.Begin.ev(T))
  +r0 = Lb.Alloc(n, La.Len(bs), s, fs)
  (oks, (ho, out.at(T, l, y, max, us, fs, m, r, g, x, bs,
    +w1 => +s1 => e1 => go(Wk.Aim.last{w1, s1})((%em : {Nt.Ins.run(n, c, ws, Nt.State{m, Dw.Regs(r, us), pg, _, oks}, fs) == Nt.Res.ret{w1, s1} : Nt.Res}; Equal.trans(Nt.Res, Nt.Ins.run(n, c, ws, s, fs), r0, Nt.Res.ret{w1, s1}, Equal.sym(Nt.Res, r0, Nt.Ins.run(n, c, ws, s, fs), Dw.fn.code(n, Fn(), ws, c, s, fs, e)), e1))),
    Lo.allocs(No(), l, y, max, us, fs, w, m, r, g, new, old, given, live, flats, x, pure, no, holds, bs, La.counts.none(y, r, g, new, old, Gc.Alloc.words(La.Len(bs)))))))

# FACT allocs
def allocs(+ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Lr9.Nums.has_host(I.Env.n(ev)) : Bool}, +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, +vs: Hw.Vs(), +v0: Mm.Buffers, +b: Nat, +ts: Tu.Rounds(), +gs: Tu.Grants(), +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +em: {max == Md.Max(I.Env.most(ev)) : Nat}, +us: Words(), +w: Nat, +m: Words(), +r: Gc.Regs, +pg: Nat, +new: Spots(), +old: Spots(),
  +given: Lo.Given(No(), l, y, us, I.Env.fs(ev), w, Dw.Eng(pg, max, Nil{})), +live: Ls.Live(l, y, No(), max, r, Dw.Eng(pg, max, Nil{}), new, old), +flats: Ow.Flats(Ls.own(l), m, max), +x: Gc.Tree, +pure: Ak.Pure(x), +no: Fr.Free(x), +holds: Ow.Holds(Ls.own(l), x, m, new, old, Gc.Regs.next(r)), +bs: List<&2, Word(8n)>, +c: Nt.Ins,
  +e: {Wk.Code(Fn(), [Nt.Wd.num{La.Len(bs)}], I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, +pe: I.Env.pe(ev, v0), h: H.Comes(Fn(), [Nt.Wd.num{La.Len(bs)}], ev, H.Low(), I.St{m, Dw.Regs(r, us), pg}, v0, gs, Hw.Start(vs, v0, b, ts, gs, I.Env.qs(ev)))) -> Out(Dw.Begin{ev, vs, v0, b, ts, gs}, l, y, max, us, pg, x, bs):
  out.of(Dw.Begin{ev, vs, v0, b, ts, gs}, l, y, max, em, us, w, m, r, pg, new, old, given, live, flats, x, pure, no, holds, bs, c, e,
    Wa.way(1n+Gc.Steps(max), ev, hm, hx, Fn(), [Nt.Wd.num{La.Len(bs)}], c, I.St{m, Dw.Regs(r, us), pg}, vs, v0, b, ts, gs, pe, e, h))

# FACT allocs.along: the same along a schedule
def allocs.along(all: Wy.Ways.law(), +ev: I.Env, +z: S.Cpu, +v0: Mm.Buffers, +as: Tr.Acts(), +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +em: {max == Md.Max(I.Env.most(ev)) : Nat}, +us: Words(), +w: Nat, +m: Words(), +r: Gc.Regs, +pg: Nat, +new: Spots(), +old: Spots(),
  +given: Lo.Given(No(), l, y, us, I.Env.fs(ev), w, Dw.Eng(pg, max, Nil{})), +live: Ls.Live(l, y, No(), max, r, Dw.Eng(pg, max, Nil{}), new, old), +flats: Ow.Flats(Ls.own(l), m, max), +x: Gc.Tree, +pure: Ak.Pure(x), +no: Fr.Free(x), +holds: Ow.Holds(Ls.own(l), x, m, new, old, Gc.Regs.next(r)), +bs: List<&2, Word(8n)>, +c: Nt.Ins,
  +e: {Wk.Code(Fn(), [Nt.Wd.num{La.Len(bs)}], I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, made: Ru.Made(1n+Gc.Steps(max), ev, I.St{m, Dw.Regs(r, us), pg}, Fn(), [Nt.Wd.num{La.Len(bs)}], c, z, v0, as)) -> Out(Dw.Begin.along{ev, z, v0, as}, l, y, max, us, pg, x, bs):
  out.of(Dw.Begin.along{ev, z, v0, as}, l, y, max, em, us, w, m, r, pg, new, old, given, live, flats, x, pure, no, holds, bs, c, e, Dw.along(all, ev, z, v0, as, 1n+Gc.Steps(max), Fn(), [Nt.Wd.num{La.Len(bs)}], c, I.St{m, Dw.Regs(r, us), pg}, made))
