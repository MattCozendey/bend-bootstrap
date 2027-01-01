# The first module from its start
# ===============================
#
# Native.law of ./lanes_x2_one.bend: what ./lanes_session.bend says of the code of the linked program, for a run.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/rel.bend as Re
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_four.bend as R
import ./lanes_compiled.bend as Lc
import ./lanes_boot.bend as Lo
import ../../Link/proofs/boot_line.bend as Ln
import ../../Code/impl.bend as Cd
import ./lanes_x2_one.bend as O
import ./alone_x2.bend as Ax
import ./lanes_x2.bend as X
import ./lanes_now.bend as N
import ./lanes_session.bend as Ses
import ./lanes_linked.bend as Lk2
import ./lanes_loaded.bend as Ld
import ./lanes_made_runs.bend as Mr
import ./lanes_boot_open.bend as Bo
import ../../Link/impl.bend as Lk
import ../../../../Shared/proofs/numop.bend as Nx
import ./lanes_program.bend as Pr
import ../../tuning.bend as Tune
import ../group.bend as Bg
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Select/proofs/better.bend as Be
import ../../../shared/target.bend as T
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/impl.bend as Sv

def Bods() -> Data:
  List<&2, Cd.Body>

def Said(+bs: Bods(), +ms: Re.Marks(), +most: U32, +gs: X.Grows()) -> Ln.Res:
  Lk2.Said(bs, True{}, Ld.There(ms), most, gs)

# what the steps of the start give a driver that is free
def Open(free: Bool, +r: Ln.Res) -> Data:
  match free:
    case True{}:
      Bo.Goes(r)
    case False{}:
      Unit

def no.oom(r: Ln.Res, g: Bo.Goes(r), h: Lo.Is.oom(r)) -> {True{} == False{} : Bool}:
  match r g h:
    case Ln.Oom{} g _:
      Empty.absurd({True{} == False{} : Bool}, g)
    case Ln.Ended{_, _} _ h:
      Empty.absurd({True{} == False{} : Bool}, h)

def limited(free: Bool, +r: Ln.Res, g: Open(free, r), h: Lo.Is.oom(r)) -> {free == False{} : Bool}:
  match free g:
    case True{} g:
      no.oom(r, g, h)
    case False{} _:
      {==}

def pages(r: Ln.Res, +gs: X.Grows(), +most: U32, h: Lo.Said(r, gs, most)) -> Li.Le(Rt.Start.pages(~Tune.layout()), U32.to_nat(most)):
  match r h:
    case Ln.Oom{} h:
      Empty.absurd(Li.Le(Rt.Start.pages(~Tune.layout()), U32.to_nat(most)), h)
    case Ln.Ended{_, _} Tuple{_, l}:
      Nx.le.nat(Lo.Pages(), most, l)

def left(r: Ln.Res, +gs: X.Grows(), +most: U32, g: Bo.Goes(r), h: Lo.Said(r, gs, most)) -> {Sv.Spirv.grants(gs) == True{} : Bool}:
  match r g h:
    case Ln.Oom{} g _:
      Empty.absurd({Sv.Spirv.grants(gs) == True{} : Bool}, g)
    case Ln.Ended{_, _} +g Tuple{+e, _}:
      %e : {Sv.Spirv.grants(_) == True{} : Bool}
      g

def grants(free: Bool, +r: Ln.Res, +gs: X.Grows(), +most: U32, g: Open(free, r), h: Lo.Said(r, gs, most)) -> X.Grants(free, gs):
  match free g:
    case True{} g:
      left(r, gs, most, g, h)
    case False{} _:
      Unit{}

def of.runs(+st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +bs: Bods(), +ms: Re.Marks(), +code: List<&2, U32>, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +most: U32, +f: Nat, +ts: X.Rounds(), +gs: X.Grows(), +o: Open(free, Said(bs, ms, most, gs)),
  h: Ses.Runs(Pr.Source(Tune.layout(), st, ps), bs, True{}, Ld.There(ms), code, f, ts, gs, i, rs, most)) -> O.Native(Fs.Prog{st, ps}, code, i, rs, free, most, f, ts, gs):
  match h:
    case Inl{Tuple{b, c}}:
      Inl{(limited(free, Said(bs, ms, most, gs), o, c), b)}
    case Inr{Tuple{+gs2, Tuple{+k, Tuple{_, Tuple{Tuple{l, _}, Tuple{+s, out}}}}}}:
      Inr{(gs2, (k, ((l, (pages(Said(bs, ms, most, gs), gs2, most, s), grants(free, Said(bs, ms, most, gs), gs2, most, o, s))), out)))}

# The largest function
# --------------------

def half(t: Nat, k: Nat, h: Gc.Le(Nat.double(t), Nat.double(k))) -> {Nat.is_lt(t, 1n+k) == True{} : Bool}:
  match t k h:
    case 0n _ _:
      {==}
    case 1n+t2 0n h:
      K.ff({Nat.is_lt(1n+t2, 1n) == True{} : Bool}, h)
    case 1n+(+t2) 1n+(+k2) h:
      half(t2, k2, h)

def open(free: Bool, +bs: Bods(), +ms: Re.Marks(), +most: U32, +gs: X.Grows(), +two: Gc.Le(Nat.double(Lk2.Top(bs)), 512n), g: X.Grants(free, gs), r: @a: {free == True{} : Bool} -> Li.Le(Rt.Start.pages(~Tune.layout()), U32.to_nat(most))) -> Open(free, Said(bs, ms, most, gs)):
  match free g r:
    case True{} +g r:
      Bo.steps(True{}, Lk2.Nums(bs, True{}, Ld.There(ms)), most, Lk.Frames.pages(U32.from_nat(Lk2.Top(bs))), Bg.Slices.pages(U32.from_nat(Lk2.Top(bs))), 0, gs, g, r({==}), Bo.few(Lk2.Top(bs), half(Lk2.Top(bs), 256n, two)))
    case False{} _ _:
      Unit{}

# The law
# -------

def Room(free: Bool, +ds: List<&2, Bk.Def>, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n)) -> Type:
  @a: {free == True{} : Bool} -> X.Ample(ds, i, rs, pages)

def room(free: Bool, +ds: List<&2, Bk.Def>, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), h: X.Ample.if(free, ds, i, rs, pages)) -> Room(free, ds, i, rs, pages):
  match free h:
    case True{} h:
      _ => h
    case False{} _:
      e => K.ft(X.Ample(ds, i, rs, pages), Equal.sym(Bool, False{}, True{}, e))

def joined.ok(+r: Fs.Prog, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +q: {r == X.Joined(n, ds, hs) : Fs.Prog}) -> {Fs.Prog.is_ok(r) == True{} : Bool}:
  %Equal.sym(Fs.Prog, r, X.Joined(n, ds, hs), q) : {Fs.Prog.is_ok(_) == True{} : Bool}
  Be.ok(~Tune.limits(), R.Prog(n, ds, hs), ok)

def session(+st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +bs: Bods(), +ms: Re.Marks(), +code: List<&2, U32>, +i: T.Bytes(), +rs: X.Bs(), +most: U32, +f: Nat, +ts: X.Rounds(), +gs: X.Grows(), +coded: Lk2.Coded(bs, True{}, code), +os: Ses.Of(Pr.Source(Tune.layout(), st, ps), bs, True{}, Ld.There(ms)),
  +hh: {Re.Marks.has_host(Ld.There(ms)) == True{} : Bool}, +lt: {U32.is_lt(most, 65536) == True{} : Bool}, +w: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, +d: Ax.Dist(Fs.Prog{st, ps})) -> Ses.Runs(Pr.Source(Tune.layout(), st, ps), bs, True{}, Ld.There(ms), code, f, ts, gs, i, rs, most):
  Ses.runs(Pr.Source(Tune.layout(), st, ps), V.Depths(), bs, True{}, Ld.There(ms), f, ts, gs, i, rs, most, code, hh, lt, Mr.valid.host(Ses.Prog(Pr.Source(Tune.layout(), st, ps)), V.Depths(), Ld.There(ms), hh, Lc.valid.ok(st, ps, w, d)), os, coded)

def start.pages(+r: Fs.Prog, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +q: {r == X.Joined(n, ds, hs) : Fs.Prog}, +d: Ax.Dist(r), +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), h: X.Ample(ds, i, rs, pages)) ->
  Li.Le(Rt.Start.pages(~Tune.layout()), U32.to_nat(Sv.Spirv.most(pages))):
  O.pages.free(n, ds, hs, hk, ok, (%q : Ax.Dist(_); d), i, rs, pages, h)

def go(+st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +bs: Bods(), +ms: Re.Marks(), +code: List<&2, U32>, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +f: Nat, +ts: X.Rounds(), +gs: X.Grows(), +coded: Lk2.Coded(bs, True{}, code), +os: Ses.Of(Pr.Source(Tune.layout(), st, ps), bs, True{}, Ld.There(ms)),
  +hh: {Re.Marks.has_host(Ld.There(ms)) == True{} : Bool}, +two: Gc.Le(Nat.double(Lk2.Top(bs)), 512n), +lt: {U32.is_lt(Sv.Spirv.most(pages), 65536) == True{} : Bool}, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +q: {Fs.Prog{st, ps} == X.Joined(n, ds, hs) : Fs.Prog},
  am: X.Ample.if(free, ds, i, rs, pages), +g: X.Grants(free, gs), +d: Ax.Dist(Fs.Prog{st, ps})) -> O.Native(Fs.Prog{st, ps}, code, i, rs, free, Sv.Spirv.most(pages), f, ts, gs):
  of.runs(st, ps, bs, ms, code, i, rs, free, Sv.Spirv.most(pages), f, ts, gs,
    open(free, bs, ms, Sv.Spirv.most(pages), gs, two, g, e => start.pages(Fs.Prog{st, ps}, n, ds, hs, hk, ok, q, d, i, rs, pages, room(free, ds, i, rs, pages, am)(e))),
    session(st, ps, bs, ms, code, i, rs, Sv.Spirv.most(pages), f, ts, gs, coded, os, hh, lt, joined.ok(Fs.Prog{st, ps}, n, ds, hs, ok, q), d))

def at(+st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +y: Rt.Layout, +top: Nat, +two: Nat, +nn: Re.Nums, +ms: Re.Marks(), +code: List<&2, U32>, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +lim: Gc.Lim, +f: Nat, +ts: X.Rounds(), +gs: X.Grows(), +ey: {y == Tune.layout() : Rt.Layout}, +t: Gc.Le(two, 512n),
  m: Ld.Linked(nn, y, top, two, ms, code, Fs.Prog{st, ps}), +lt: {U32.is_lt(Sv.Spirv.most(pages), 65536) == True{} : Bool}, s: X.Source(R.Run{Fs.Prog{st, ps}, i, rs, free}, pages, lim), +g: X.Grants(free, gs)) -> O.Native(Fs.Prog{st, ps}, code, i, rs, free, Sv.Spirv.most(pages), f, ts, gs):
  (+bs, ((+coded, +of0), ((_, +em), (+e1, +e2)))) = m
  (+n, (+ds, (+hs, (+hk, (+ok, (+q, (am, _))))))) = s
  +os = {(%ey : Ses.Of(Pr.Source(_, st, ps), bs, True{}, Ld.There(ms)); of0) : Ses.Of(Pr.Source(Tune.layout(), st, ps), bs, True{}, Ld.There(ms))}
  go(st, ps, bs, ms, code, i, rs, free, pages, f, ts, gs, coded, os, Ld.host(y, st, ps, ms, em), (%e1 : Gc.Le(Nat.double(_), 512n); %e2 : Gc.Le(_, 512n); t), lt, n, ds, hs, hk, ok, q, am, g,
    Lc.names.code(Pr.Source(Tune.layout(), st, ps), bs, True{}, Ld.There(ms), code, os, Lk2.code.is(bs, True{}, code, coded)))

def dist.at(+st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +y: Rt.Layout, +top: Nat, +two: Nat, +nn: Re.Nums, +ms: Re.Marks(), +code: List<&2, U32>, +ey: {y == Tune.layout() : Rt.Layout}, m: Ld.Linked(nn, y, top, two, ms, code, Fs.Prog{st, ps})) -> Ax.Dist(Fs.Prog{st, ps}):
  (+bs, ((+coded, +of0), _)) = m
  Lc.names.code(Pr.Source(Tune.layout(), st, ps), bs, True{}, Ld.There(ms), code, (%ey : Ses.Of(Pr.Source(_, st, ps), bs, True{}, Ld.There(ms)); of0), Lk2.code.is(bs, True{}, code, coded))

# LEMMA: the functions of the linked program have names of their own
def dist(m: X.Made, q: Fs.Prog, h: X.Made.fine(m, q)) -> Ax.Dist(q):
  match m q h:
    case X.Made{N.Prog{_, +nn, +y, +top, +two, +ms}, _, _, +code} Fs.Prog{+st, +ps} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ey, m}}}}}}}:
      dist.at(st, ps, y, top, two, nn, ms, code, ey, m)

def fine(z: X.Fixed, +f: Nat, +ts: X.Rounds(), +gs: X.Grows(), h: X.Fixed.fine(z), +g: X.Grants(X.Run.free(X.Fixed.run(z)), gs)) -> O.Native.at(z, f, ts, gs):
  match z h g:
    case X.Fixed{R.Run{Fs.Prog{+st, +ps}, +i, +rs, +free}, X.Made{N.Prog{_, +nn, +y, +top, +two, +ms}, _, _, +code}, +pages, _, +lim} Tuple{Tuple{_, Tuple{+t, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ey, m}}}}}}}, Tuple{+lt, s}} +g:
      at(st, ps, y, top, two, nn, ms, code, i, rs, free, pages, lim, f, ts, gs, ey, t, m, lt, s, g)

# LAW: Native.law of ./lanes_x2_one.bend
def native() -> O.Native.law():
  z => f => ts => gs => h => g => fine(z, f, ts, gs, h, g)
