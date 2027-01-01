# THE FIRST LANE FROM ITS FIRST CODE ON TO ITS FIRST TURN STAYS IN ITS PART OF THE DEAL
# =================================================================================

import Base
import ./lanes_boots_own.bend as Ob
import ./lanes_boots_laps.bend as Lp
import ./lanes_boots_run.bend as Br
import ./lanes_boots_opening.bend as Og
import ./lanes_boots_given.bend as Gi
import ./lanes_boots_pass.bend as Bp
import ./lanes_idle_ready.bend as Rd
import ./lanes_main.bend as M
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/flow_places.bend as Pl2
import ../../Machine/proofs/control.bend as Co1
import ../../Machine/proofs/begin_touched.bend as Be
import ../../Machine/proofs/width_touched.bend as Wit
import ../../Machine/proofs/together_marks.bend as Ma
import ../../Machine/impl.bend as Mac
import ../../Machine/proofs/touched_there.bend as Tt
import ../../Machine/proofs/like_same.bend as Lk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/areas.bend as A
import ./lanes_boots_zones.bend as Bz
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/lane_union.bend as Lu
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/first_known.bend as Fk
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_boots_decide.bend as De
import ./lanes_boots_start.bend as Bs
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_idle_clock.bend as Ck
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/banks_text.bend as Bn
import ./lanes_boots_words.bend as Bw
import ./lanes_idle_lane.bend as I

def fits32(+bs: Mm.Buffers, +two: Nat, +z: U32, f: Rd.Fit(bs, two, z)) -> Cs.Fits(two):
  match f:
    case Tuple{_, Tuple{+le, +g}}:
      Nu.fits.more(Nm.n30(), 2n, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), Nu.fits.le(Nm.n30(), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(z), le, g))

def Xs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The zones
# ---------

def Size(+bs: Mm.Buffers, +b: U32) -> U32:
  Maybe.default(&2, U32, W.Size(bs, b), 0)

# the part of the first lane, in a dispatch of w lanes where the links are in the bank b: all of the program, the arrays and the memory
def Rm(+bs: Mm.Buffers, +b: Bool, +w: Nat) -> Lp.Room:
  Lp.Room{b, Gr.U(w), Size(bs, 3), Size(bs, 2), Size(bs, 1)}

def Zs(+two: Nat, +bs: Mm.Buffers, +b: Bool, +w: Nat) -> Zo.Zones():
  Lp.Zs(two, Rm(bs, b, w))

def size.is(+bs: Mm.Buffers, +b: U32, +n: U32, +e: {W.Size(bs, b) == Some{n} : Maybe<&2, U32>}) -> {Tr.Tree.get(U32, Ma.Sizes(bs), b) == Some{Size(bs, b)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Tr.Tree.get(U32, Ma.Sizes(bs), b), W.Size(bs, b), Some{Size(bs, b)}, Ma.size.at(bs, b), (%Equal.sym(Maybe<&2, U32>, W.Size(bs, b), Some{n}, e) : {_ == Some{Maybe.default(&2, U32, _, 0)} : Maybe<&2, U32>}; {==}))

def whole.size(+bs: Mm.Buffers, +b: U32, h: M.Whole(bs, b)) -> {Tr.Tree.get(U32, Ma.Sizes(bs), b) == Some{Size(bs, b)} : Maybe<&2, U32>}:
  match h:
    case Tuple{+n, Tuple{+e, _}}:
      size.is(bs, b, n, e)

def code.size(+bs: Mm.Buffers, h: Sigma<&2, &2, U32, n => K.P2({W.Size(bs, 3) == Some{n} : Maybe<&2, U32>}, Yes(U32.is_lt(4, 1073741824) && U32.is_lt(4, n)))>) -> {Tr.Tree.get(U32, Ma.Sizes(bs), 3) == Some{Size(bs, 3)} : Maybe<&2, U32>}:
  match h:
    case Tuple{+n, Tuple{+e, _}}:
      size.is(bs, 3, n, e)

def sized(+two: Nat, +n: Nat, +size: U32, +kk: Nat, +b: Bool, +w: Nat, +bs: Mm.Buffers, h: M.Fits(M.Disp{n, size, kk}, two, w, bs)) -> Lp.Sized(Rm(bs, b, w), bs):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+y, Tuple{_, Tuple{+m, +a}}}}}}}:
      (whole.size(bs, 1, m), (whole.size(bs, 2, a), code.size(bs, K.p2.snd({Lk.Raw.of(Mm.Buffers.at(bs, 3), 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Sigma<&2, &2, U32, n => K.P2({W.Size(bs, 3) == Some{n} : Maybe<&2, U32>}, Yes(U32.is_lt(4, 1073741824) && U32.is_lt(4, n)))>, Lk.read.some(Mm.Buffers.at(bs, 3), 4, Gr.U(two), y)))))

def size.as(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +x: U32, +e: {W.Size(cs, b) == W.Size(bs, b) : Maybe<&2, U32>}, +h: {Tr.Tree.get(U32, Ma.Sizes(bs), b) == Some{x} : Maybe<&2, U32>}) -> {Tr.Tree.get(U32, Ma.Sizes(cs), b) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Tr.Tree.get(U32, Ma.Sizes(cs), b), W.Size(cs, b), Some{x}, Ma.size.at(cs, b), Equal.trans(Maybe<&2, U32>, W.Size(cs, b), W.Size(bs, b), Some{x}, e, Equal.trans(Maybe<&2, U32>, W.Size(bs, b), Tr.Tree.get(U32, Ma.Sizes(bs), b), Some{x}, Equal.sym(Maybe<&2, U32>, Tr.Tree.get(U32, Ma.Sizes(bs), b), W.Size(bs, b), Ma.size.at(bs, b)), h)))

# buffers of the same sizes
def sized.as(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +w: Nat, +e1: {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, +e2: {W.Size(cs, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, +e3: {W.Size(cs, 3) == W.Size(bs, 3) : Maybe<&2, U32>}, h: Lp.Sized(Rm(bs, b, w), bs)) -> Lp.Sized(Rm(bs, b, w), cs):
  match h:
    case Tuple{+h1, Tuple{+h2, +h3}}:
      (size.as(bs, cs, 1, Size(bs, 1), e1, h1), (size.as(bs, cs, 2, Size(bs, 2), e2, h2), size.as(bs, cs, 3, Size(bs, 3), e3, h3)))

def put.size(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}, +p: Ck.Put(bs, cs, two, 0n)) -> {W.Size(cs, b) == W.Size(bs, b) : Maybe<&2, U32>}:
  K.p2.snd({Me.Read(cs, b, 0) == Me.Read(bs, b, 0) : Maybe<&2, U32>}, {W.Size(cs, b) == W.Size(bs, b) : Maybe<&2, U32>}, Br.far(bs, cs, two, b, 0, o, p))

def sized.put(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: Bool, +w: Nat, +p: Ck.Put(bs, cs, two, 0n), +h: Lp.Sized(Rm(bs, b, w), bs)) -> Lp.Sized(Rm(bs, b, w), cs):
  sized.as(bs, cs, b, w, put.size(bs, cs, two, 1, {==}, p), put.size(bs, cs, two, 2, {==}, p), put.size(bs, cs, two, 3, {==}, p), h)

# What the first code needs of them
# ---------------------------------

def owned(b: Bool) -> Yes(Pl2.Owned(0n, b, 23n)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def clock(+two: Nat, +bs: Mm.Buffers, +b: Bool, +w: Nat, +t: Bool, +f: Cs.Fits(two)) -> Be.Clocked(Zs(two, bs, b, w), 0n, two, t):
  Bz.front.at(0n, two, b, Gr.U(w), Size(bs, 3), Size(bs, 2), Size(bs, 1), T.Touch{t, 0, P.At(0n, two, 23n)}, Pl2.link(0n, 0n, two, b, Gr.U(w), 1n, 23, t, P.At(0n, two, 23n), f, {==}, Pl2.own(0n, b, Gr.U(w), 23n, owned(b)), Pl2.may.own(0n, t), P.own(0n, two, 23n)))

def size4(+two: Nat, +bs: Mm.Buffers, +b: Bool, +w: Nat, +g: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, h: Lp.Sized(Rm(bs, b, w), bs)) -> Wit.Has(Zs(two, bs, b, w)):
  match h:
    case Tuple{+h1, Tuple{+h2, +h3}}:
      Bz.one(False{}, 3, 4, two, b, Gr.U(w), Size(bs, 3), Size(bs, 2), Size(bs, 1), Ma.Sizes(bs), h1, h2, h3, {==})(Tt.read(bs, 3, 4, Ma.Sizes(bs), {==}, Tt.got(Me.Read(bs, 3, 4), Gr.U(two), g)))({==})({==})

def sides(+two: Nat, +bs: Mm.Buffers, +b: Bool, +w: Nat, +f: Cs.Fits(two), +g: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +h: Lp.Sized(Rm(bs, b, w), bs)) -> Og.Sides(Zs(two, bs, b, w), 0n, two):
  (size4(two, bs, b, w, g, h), ((clock(two, bs, b, w, False{}, f), clock(two, bs, b, w, True{}, f)),
    Bz.front.at(0n, two, b, Gr.U(w), Size(bs, 3), Size(bs, 2), Size(bs, 1), T.Touch{False{}, 0, 2}, Co1.word(Co1.Control(two, b, Gr.U(w)), 0, 0n, 2n, 0n, False{}, 2, {==}, {==}))))

# The start runs
# --------------

def Began(+vs: Xs(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Xs(), us => K.P2({Me.Code.run(Fk.Start(), 0, 0, 0, vs, bs) == Some{Me.St{us, bs}} : Mst()}, S.Vars.has(us, Mac.Run(), 1))>

def began(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, v: Bs.Vals, +vs: Xs(), +bs: Mm.Buffers, +code: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Before(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac), Y.Areas(two)), vs), h: Bs.Given(two, b, q, tn, w, pc, kp, ax, sp, ac, v, bs)) -> Began(vs, bs):
  match v h:
    case Bs.Vals{+se, +rd, +cl, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +k, +hr, +al, +tw, +sh, +sa, +wb, +ep, +x, +o} Tuple{+wd, Tuple{+he, _}}:
      +us = {L.Puts(V.Un(De.Sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), Y.Areas(two)), vs) : Vs()}
      (us, (De.starts(vs, two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, bs, code, Ln.fine(two, sm), r, ha, wd, he), V.known(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), us, Mac.Run(), A.Num{1}, Y.Areas(two), De.began(vs, two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, r, ha), {==})))

def start(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +v: Bs.Vals, +vs: Xs(), +cs: Mm.Buffers, +f: Cs.Fits(two), +code: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Before(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac), Y.Areas(two)), vs), +h: Bs.Given(two, b, q, tn, w, pc, kp, ax, sp, ac, v, cs)) -> Ob.Start(two, b, q, vs, cs):
  (f, (code, (Ob.start.vars(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, r, ha), Ob.start.cells(two, b, q, tn, w, pc, kp, ax, sp, ac, v, cs, h))))

def starts(+two: Nat, +b: Bool, +q: Bool, +bs: Mm.Buffers, +w: Nat, +k: Nat, +hk: Yes(Nat.is_lt(k, 7n)), +e: {Bn.Pow(k) == w : Nat}, +vs: Xs(), +cs: Mm.Buffers, +z: Lp.Sized(Rm(bs, b, w), cs), +st: Ob.Start(two, b, q, vs, cs), x: Began(vs, cs)) -> Zo.Inside(Ob.Of(Fk.Start(), vs, cs), Zs(two, bs, b, w)):
  match x:
    case Tuple{+us, Tuple{+run, _}}:
      %e : Zo.Inside(Ob.Of(Fk.Start(), vs, cs), Zs(two, bs, b, _))
      Ob.starts(two, b, q, k, vs, cs, Me.St{us, cs}, Size(bs, 3), Size(bs, 2), Size(bs, 1), z, hk, run, st)

def goes.at(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +v: Bs.Vals, +bs: Mm.Buffers, +wn: Nat, +k: Nat, +hk: Yes(Nat.is_lt(k, 7n)), +e: {Bn.Pow(k) == wn : Nat}, +vs: Xs(), +cs: Mm.Buffers, +f: Cs.Fits(two), +sm: Sw.Small(two), +code: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Before(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac), Y.Areas(two)), vs), +z: Lp.Sized(Rm(bs, b, wn), cs), +h: Bs.Given(two, b, q, tn, w, pc, kp, ax, sp, ac, v, cs)) -> Zo.Inside(Ob.Of(Fk.Start(), vs, cs), Zs(two, bs, b, wn)):
  starts(two, b, q, bs, wn, k, hk, e, vs, cs, z, start(two, b, q, tn, w, pc, kp, ax, sp, ac, v, vs, cs, f, code, r, ha, h), began(two, b, q, tn, w, pc, kp, ax, sp, ac, v, vs, cs, code, sm, r, ha, h))

# the first code, for ./lanes_boots_run.bend
def goes(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +n: Nat, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +v: Bs.Vals, +bs: Mm.Buffers, +w: Nat, +k: Nat, +hk: Yes(Nat.is_lt(k, 7n)), +e: {Bn.Pow(k) == w : Nat}, +f: Cs.Fits(two), +sm: Sw.Small(two), +fs: Bw.Fits(Sl.Slice.size(two)), +g3: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +z: Lp.Sized(Rm(bs, b, w), bs), +g: Bs.Given(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, v, bs)) -> Br.Goes(two, n, b, q, tn, pc, kp, ax, sp, ac, bs, Zs(two, bs, b, w)):
  +vs => +cs => +p => +r => +ha => goes.at(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, v, bs, w, k, hk, e, vs, cs, f, sm, I.code.kept(bs, cs, two, 0n, p, g3), r, ha, sized.put(bs, cs, two, b, w, p, z), Gi.after(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, v, bs, cs, fs, p, g))

# The rest of the lane
# --------------------

def End(+ws: Xs(), +ds: Mm.Buffers) -> T.Touches():
  T.Code.touches(Lu.End(), 0, 0, 0, ws, ds)

# what p passes from here on touch, and the last code
def Tail(+p: Nat, +vs: Xs(), +cs: Mm.Buffers) -> T.Touches():
  T.Both(Lp.Loop(p, vs, cs), T.After(Bp.Loop(p, vs, cs), ws => ds => End(ws, ds)))

# the lane touches what is in zs, and then that
def Past(+zs: Zo.Zones(), +n: Nat, +size: U32, +kk: Nat, +bs: Mm.Buffers, +p: Nat, +ws: Xs(), +ds: Mm.Buffers) -> Data:
  Sigma<&2, &2, T.Touches(), ts => K.P2(Zo.Inside(ts, zs), {T.Touched(G.Group.shader(), Wt.Vars(n, size), kk, 0, bs) == T.Both(ts, Tail(p, ws, ds)) : T.Touches()})>

def past.over(+zs: Zo.Zones(), +n: Nat, +size: U32, +kk: Nat, +bs: Mm.Buffers, +p: Nat, +ws: Xs(), +ds: Mm.Buffers, h: Past(zs, n, size, kk, bs, p, ws, ds), j: Zo.Inside(Tail(p, ws, ds), zs)) -> Zo.Inside(T.Touched(G.Group.shader(), Wt.Vars(n, size), kk, 0, bs), zs):
  match h:
    case Tuple{+ts, Tuple{i, +e}}:
      %Equal.sym(T.Touches(), T.Touched(G.Group.shader(), Wt.Vars(n, size), kk, 0, bs), T.Both(ts, Tail(p, ws, ds)), e) : Zo.Inside(_, zs)
      Lu.both(ts, Tail(p, ws, ds), zs, i, j)

def after.some(+m: Mst(), +us: Xs(), +cs: Mm.Buffers, +b: T.Touches(), +p: Nat, +e: {m == Some{Me.St{us, cs}} : Mst()}) -> {T.Both(b, T.Both(T.After(m, ws => bs => Lp.Loop(p, ws, bs)), T.After(Me.St.then(m, ws => bs => Bp.Loop(p, ws, bs)), ws => bs => End(ws, bs)))) == T.Both(b, Tail(p, us, cs)) : T.Touches()}:
  %Equal.sym(Mst(), m, Some{Me.St{us, cs}}, e) : {T.Both(b, T.Both(T.After(_, ws => bs => Lp.Loop(p, ws, bs)), T.After(Me.St.then(_, ws => bs => Bp.Loop(p, ws, bs)), ws => bs => End(ws, bs)))) == T.Both(b, Tail(p, us, cs)) : T.Touches()}
  {==}

def tail.step(+p: Nat, +us: Xs(), +cs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +r: S.Vars.has(us, Mac.Run(), 1), +e: {Me.Code.run(Re.Loop(), 0, 0, 0, us, cs) == Some{Me.St{ws, ds}} : Mst()}) -> {Tail(1n+p, us, cs) == T.Both(Ob.Of(Re.Loop(), us, cs), Tail(p, ws, ds)) : T.Touches()}:
  %Equal.sym(Mst(), Bp.Loop(1n+p, us, cs), Bp.Loop(p, ws, ds), Bp.step(p, us, cs, ws, ds, r, e)) : {T.Both(Lp.Loop(1n+p, us, cs), T.After(_, a => b => End(a, b))) == T.Both(Ob.Of(Re.Loop(), us, cs), Tail(p, ws, ds)) : T.Touches()}
  %Equal.sym(T.Touches(), Lp.Loop(1n+p, us, cs), T.Both(Ob.Of(Re.Loop(), us, cs), Lp.Loop(p, ws, ds)), Lp.step.is(p, us, cs, ws, ds, r, e)) : {T.Both(_, T.After(Bp.Loop(p, ws, ds), a => b => End(a, b))) == T.Both(Ob.Of(Re.Loop(), us, cs), Tail(p, ws, ds)) : T.Touches()}
  Lp.three(Ob.Of(Re.Loop(), us, cs), Lp.Loop(p, ws, ds), T.After(Bp.Loop(p, ws, ds), a => b => End(a, b)))

def past.of(+zs: Zo.Zones(), +n: Nat, +size: U32, +bs: Mm.Buffers, +p: Nat, +vs: Xs(), +cs: Mm.Buffers, +us: Xs(), +ws: Xs(), +ds: Mm.Buffers, +e0: {Me.Code.run(Fk.Start(), 0, 0, 0, vs, cs) == Some{Me.St{us, cs}} : Mst()}, +r: S.Vars.has(us, Mac.Run(), 1), +e1: {Me.Code.run(Re.Loop(), 0, 0, 0, us, cs) == Some{Me.St{ws, ds}} : Mst()}, +j: Zo.Inside(Ob.Of(Re.Loop(), us, cs), zs), h: Br.Begun(n, size, vs, cs, bs, zs)) -> Past(zs, n, size, 1n+p, bs, p, ws, ds):
  match h:
    case Tuple{+eb, +i}:
      +b0 = T.Code.touches(Lu.Begin(), 0, 0, 0, Wt.Vars(n, size), bs)
      +m = Me.Code.run(Lu.Begin(), 0, 0, 0, Wt.Vars(n, size), bs)
      +pa = Ob.Of(Re.Loop(), us, cs)
      (T.Both(b0, pa), (Lu.both(b0, pa, zs, i, j), Equal.trans(T.Touches(), T.Touched(G.Group.shader(), Wt.Vars(n, size), 1n+p, 0, bs), T.Both(b0, Tail(1n+p, us, cs)), T.Both(T.Both(b0, pa), Tail(p, ws, ds)),
        after.some(m, us, cs, b0, 1n+p, Equal.trans(Mst(), m, Me.Code.run(Fk.Start(), 0, 0, 0, vs, cs), Some{Me.St{us, cs}}, eb, e0)),
        Equal.trans(T.Touches(), T.Both(b0, Tail(1n+p, us, cs)), T.Both(b0, T.Both(pa, Tail(p, ws, ds))), T.Both(T.Both(b0, pa), Tail(p, ws, ds)), Equal.cong(T.Touches(), T.Touches(), x => T.Both(b0, x), Tail(1n+p, us, cs), T.Both(pa, Tail(p, ws, ds)), tail.step(p, us, cs, ws, ds, r, e1)),
          Equal.sym(T.Touches(), T.Both(T.Both(b0, pa), Tail(p, ws, ds)), T.Both(b0, T.Both(pa, Tail(p, ws, ds))), Lp.three(b0, pa, Tail(p, ws, ds)))))))

def decides(+two: Nat, +b: Bool, +q: Bool, +bs: Mm.Buffers, +w: Nat, +k: Nat, +hk: Yes(Nat.is_lt(k, 7n)), +e: {Bn.Pow(k) == w : Nat}, +vs: Xs(), +cs: Mm.Buffers, +us: Xs(), +s: Me.St, +z: Lp.Sized(Rm(bs, b, w), cs), +st: Ob.Start(two, b, q, vs, cs), +r1: {Me.Code.run(Fk.Start(), 0, 0, 0, vs, cs) == Some{Me.St{us, cs}} : Mst()}, +r2: {Me.Code.run(Re.Loop(), 0, 0, 0, us, cs) == Some{s} : Mst()}) -> Zo.Inside(Ob.Of(Re.Loop(), us, cs), Zs(two, bs, b, w)):
  %e : Zo.Inside(Ob.Of(Re.Loop(), us, cs), Zs(two, bs, b, _))
  Ob.decides(two, b, q, k, vs, cs, us, cs, s, Size(bs, 3), Size(bs, 2), Size(bs, 1), z, hk, r1, r2, st)

# LEMMA: from the first code on to the first turn
def past(+two: Nat, +b: Bool, +q: Bool, +n: Nat, +size: U32, +w: Nat, +k: Nat, +hk: Yes(Nat.is_lt(k, 7n)), +e: {Bn.Pow(k) == w : Nat}, +p: Nat, +bs: Mm.Buffers, +vs: Xs(), +cs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +z: Lp.Sized(Rm(bs, b, w), cs), +st: Ob.Start(two, b, q, vs, cs), +ef: {Bs.First(vs, cs) == Some{Me.St{ws, ds}} : Mst()}, +bg: Br.Begun(n, size, vs, cs, bs, Zs(two, bs, b, w)), x: Began(vs, cs)) -> Past(Zs(two, bs, b, w), n, size, 1n+p, bs, p, ws, ds):
  match x:
    case Tuple{+us, Tuple{+e0, +r}}:
      +e1 = {(%e0 : {Me.St.then(_, a => b => Me.Code.run(Re.Loop(), 0, 0, 0, a, b)) == Some{Me.St{ws, ds}} : Mst()}; ef) : {Me.Code.run(Re.Loop(), 0, 0, 0, us, cs) == Some{Me.St{ws, ds}} : Mst()}}
      past.of(Zs(two, bs, b, w), n, size, bs, p, vs, cs, us, ws, ds, e0, r, e1, decides(two, b, q, bs, w, k, hk, e, vs, cs, us, Me.St{ws, ds}, z, st, e0, e1), bg)
