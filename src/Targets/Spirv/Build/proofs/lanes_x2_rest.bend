# X2: the rest of a run in the first module
# =========================================
#
# LEMMA rest: whatever the driver does from here on, the machine ends as Flow does. It follows from the way so far (./lanes_x2_way.bend) and from how many turns are enough (./lanes_x2_enough.bend). It is closed, so each dispatch can use it as
# often as it wants.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../shared/target.bend as T
import ../../Model/impl.bend as Sv
import ../../Model/proofs/pages.bend as Mp0
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../tuning.bend as Tune
import ./lanes_four.bend as R
import ./lanes_x2.bend as X
import ./lanes_x2_enough.bend as En
import ./alone_x2.bend as Ax
import ./lanes_native.bend as Na
import ./lanes_may.bend as My
import ./lanes_x2_one.bend as O
import ./lanes_x2_way.bend as Wy

# The start of the run
# --------------------

def First(+z: X.Fixed, +c: Maybe<&2, Nat>, +n: Nat) -> Type:
  X.Rest.one(True{}, c, n, z, Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, Nil{}, Sv.Spirv.first(O.Fixed.code(z)))

def stops.at(c: Maybe<&2, Nat>, +z: X.Fixed, +b: Nat, +x: Md.Cfg, h: O.Stops(z, b, x)) -> X.One.stops(c, b, x, X.Fixed.most(z)):
  match c:
    case None{}:
      Unit{}
    case Some{_}:
      O.stops.stops(z, b, x, h)

# with f0 steps the run in Native ends, so the machine ends
def stops.by(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +f0: Nat, +ts: X.Rounds(), +gs: X.Grows(), a: O.Sure0(q, i, rs, free, pages, f0), b: O.Sure0(q, i, rs, free, pages, f0), h: O.Native(q, X.Made.code(m), i, rs, free, Sv.Spirv.most(pages), f0, ts, gs)) -> O.Stops(O.Of(q, m, i, rs, free, pages, k, lim), En.Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs)):
  O.out.stops(q, m, i, rs, free, pages, k, lim, f0, En.Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs), a, O.out(q, X.Made.code(m), i, rs, free, Sv.Spirv.most(pages), Md.shared.not(Sv.Spirv.most(pages), Mp0.most(pages)), f0, ts, gs, O.sure.fair(q, i, rs, free, pages, f0, b), h))

def first.sure(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(q, m, i, rs, free, pages, k, lim)), +c: Maybe<&2, Nat>, +f0: Nat, a: O.Sure0(q, i, rs, free, pages, f0), b: O.Sure0(q, i, rs, free, pages, f0), c1: O.Sure0(q, i, rs, free, pages, f0), d: O.Sure0(q, i, rs, free, pages, f0), mays: My.Mays(O.Of(q, m, i, rs, free, pages, k, lim))) ->
  First(O.Of(q, m, i, rs, free, pages, k, lim), c, En.Whole(q, rs, f0)):
  +z = {O.Of(q, m, i, rs, free, pages, k, lim) : X.Fixed}
  +ts => +gs => +gr => Tuple{+f => O.stops.fine(z, En.Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs), f, stops.by(q, m, i, rs, free, pages, k, lim, f0, ts, gs, a, b, Na.native()(z)(f0)(ts)(gs)(fi)(gr))),
    (stops.at(c, z, En.Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs), stops.by(q, m, i, rs, free, pages, k, lim, f0, ts, gs, c1, d, Na.native()(z)(f0)(ts)(gs)(fi)(gr))), mays(ts)(gs)(gr))}

# nothing is known of the run, and the driver has limits
def first.any(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim)), +p: Nat) -> First(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), None{}, p):
  +q = {X.Joined(n, ds, hs) : Fs.Prog}
  +z = {O.Of(q, m, i, rs, False{}, pages, k, lim) : X.Fixed}
  +ts => +gs => +gr => Tuple{+f => O.out.fine(z, f, En.Whole(q, rs, f), O.Begin(X.Made.code(m), i, rs, ts, gs), O.out.weak(q, m, i, rs, False{}, pages, k, lim, f, En.Whole(q, rs, f), O.Begin(X.Made.code(m), i, rs, ts, gs),
    O.out(q, X.Made.code(m), i, rs, False{}, Sv.Spirv.most(pages), Md.shared.not(Sv.Spirv.most(pages), Mp0.most(pages)), f, ts, gs, +oks => _ => O.fair(n, ds, hs, hk, ok, d, i, rs, False{}, pages, f, oks, _ => {==}), Na.native()(z)(f)(ts)(gs)(fi)(gr)))), (Unit{}, My.mays(n, ds, hs, hk, ok, d, m, i, rs, False{}, pages, k, lim, fi)(ts)(gs)(gr))}

# f0 steps are enough in Native
def first.ended(free: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +c: Maybe<&2, Nat>, +f0: Nat, h: En.Ended(free, X.Joined(n, ds, hs), i, rs, pages, f0)) ->
  First(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), c, En.Whole(X.Joined(n, ds, hs), rs, f0)):
  match free fi h:
    case True{} +fi1 Tuple{+tr, +g}:
      first.sure(X.Joined(n, ds, hs), m, i, rs, True{}, pages, k, lim, fi1, c, f0, O.sure.free.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, f0, g), O.sure.free.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, f0, g), O.sure.free.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, f0, g), O.sure.free.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, f0, g),
        My.mays(n, ds, hs, hk, ok, d, m, i, rs, True{}, pages, k, lim, fi1))
    case False{} +fi1 Tuple{+tr, Tuple{+p, Tuple{+e, +ef}}}:
      %Equal.sym(Nat, f0, Ax.Steps(p, X.Joined(n, ds, hs), i, rs), ef) : First(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), c, En.Whole(X.Joined(n, ds, hs), rs, _))
      first.sure(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim, fi1, c, Ax.Steps(p, X.Joined(n, ds, hs), i, rs), O.sure.limits.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e), O.sure.limits.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e), O.sure.limits.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e), O.sure.limits.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e),
        My.mays(n, ds, hs, hk, ok, d, m, i, rs, False{}, pages, k, lim, fi1))

def first.counted(+free: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +c: Maybe<&2, Nat>, +p: Nat, h: En.Counted(free, X.Joined(n, ds, hs), i, rs, pages, p)) ->
  First(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), c, p):
  match h:
    case Tuple{+f0, Tuple{+ep, +g}}:
      %Equal.sym(Nat, p, En.Whole(X.Joined(n, ds, hs), rs, f0), ep) : First(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), c, _)
      first.ended(free, n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi, c, f0, g)

def first.if(free: Bool, c: Maybe<&2, Nat>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +p: Nat, h: En.Enough(free, c, X.Joined(n, ds, hs), i, rs, pages, p)) ->
  First(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), c, p):
  match free c fi h:
    case True{} +c0 +fi1 h1:
      first.counted(True{}, n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi1, c0, p, h1)
    case False{} Some{+a} +fi1 h1:
      first.counted(False{}, n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi1, Some{a}, p, h1)
    case False{} None{} +fi1 _:
      first.any(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi1, p)

def made(+z: X.Fixed, fi: X.Fixed.fine(z)) -> X.Made.fine(X.Fixed.m(z), X.Run.q(X.Fixed.run(z))):
  match fi:
    case Tuple{+a, _}:
      a

def source(+z: X.Fixed, fi: X.Fixed.fine(z)) -> X.Fixed.source(z):
  match fi:
    case Tuple{_, Tuple{_, +s}}:
      s

def first.of(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(q, m, i, rs, free, pages, k, lim)), +c: Maybe<&2, Nat>, +p: Nat, +en: En.Enough(free, c, q, i, rs, pages, p), h: X.Source(R.Run{q, i, rs, free}, pages, lim)) -> First(O.Of(q, m, i, rs, free, pages, k, lim), c, p):
  match h:
    case Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{+hk, Tuple{+ok, Tuple{+eq, _}}}}}}:
      +fj = {(%eq : X.Fixed.fine(O.Of(_, m, i, rs, free, pages, k, lim)); fi) : X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim))}
      %Equal.sym(Fs.Prog, q, X.Joined(n, ds, hs), eq) : First(O.Of(_, m, i, rs, free, pages, k, lim), c, p)
      first.if(free, c, n, ds, hs, hk, ok, (%eq : Ax.Dist(_); Na.dist(m, q, made(O.Of(q, m, i, rs, free, pages, k, lim), fi))), m, i, rs, pages, k, lim, fj, p, (%eq : En.Enough(free, c, _, i, rs, pages, p); en))

def first(z: X.Fixed, +c: Maybe<&2, Nat>, +p: Nat, +fi: X.Fixed.fine(z), +en: X.Fixed.enough(z, c, p)) -> First(z, c, p):
  match z fi en:
    case X.Fixed{R.Run{+q, +i, +rs, +free}, +m, +pages, +k, +lim} +fi1 +en1:
      first.of(q, m, i, rs, free, pages, k, lim, fi1, c, p, en1, source(O.Of(q, m, i, rs, free, pages, k, lim), fi1))

def rest.of(+said: Bool, +c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +z: X.Fixed, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +way: X.Way(hs, said, z, m, xs, qs), h: First(z, c, n)) -> X.Rest.one(said, c, X.Less(X.Way.steps(hs), n), z, xs, qs, m):
  +ts => +gs => +gr => Wy.later(z, c, n, X.Way.steps(hs), Wy.Begin(z, Wy.Ts(hs, ts), Wy.Gs(hs, gs)), X.One.next(said, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z)), Wy.reach(hs, said, z, m, xs, qs, ts, gs, way), h(Wy.Ts(hs, ts))(Wy.Gs(hs, gs))(Wy.grants(hs, said, z, m, xs, qs, gs, way, gr)))

# LEMMA: what the state of the first module says of the machine alone
def rest(+said: Bool, +c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +z: X.Fixed, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +fi: X.Fixed.fine(z), h: X.Came(said, c, n, hs, z, xs, qs, m)) -> X.Rest.one(said, c, X.Less(X.Way.steps(hs), n), z, xs, qs, m):
  match h:
    case Tuple{+en, +way}:
      rest.of(said, c, n, hs, z, xs, qs, m, way, first(z, c, n, fi, en))
