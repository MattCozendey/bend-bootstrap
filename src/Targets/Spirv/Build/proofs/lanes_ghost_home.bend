# What a lane knows of its dispatch, in another tree of the same words
# =====================================================================
#
# LEMMA home: Home of ./lanes_waits_open.bend for the memory w that has the words of cs (./lanes_ghost.bend), where now w is both memories. LEMMA calm: the lane is still not calm, or the lanes work.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_calm.bend as Cm
import ./lanes_ghost.bend as Gh
import ./lanes_ghost_went.bend as Gt
import ./lanes_gives_host.bend as Ho
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_left_shared.bend as Sh
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S
import ./lanes_waits_open.bend as O
import ./lanes_waits_turn.bend as Tu
import ./lanes_went.bend as We

def Xs() -> Data:
  List<&2, U32>

def Ms() -> Data:
  Maybe<&2, S.Space>

# A lane that has memory writes cells
# -----------------------------------

def only.if(b: Bool, +k: Nat, +u: S.Space, +rest: List<&2, S.Lane>, +l: Nat, +s: S.Space, h: {Bool.pick(Ms(), b, Some{u}, S.Spaces.of(rest, l)) == Some{s} : Ms()}, next: {S.Spaces.of(rest, l) == Some{s} : Ms()} -> Hp.Ex(Nat, i => {Re.Lanes.only(rest, l) == [S.Lane{i, s}] : List<&2, S.Lane>})) -> Hp.Ex(Nat, i => {Bool.pick(List<&2, S.Lane>, b, [S.Lane{k, u}], Re.Lanes.only(rest, l)) == [S.Lane{i, s}] : List<&2, S.Lane>}):
  match b:
    case True{}:
      (k, (%K.some.inj(S.Space, u, s, h) : {[S.Lane{k, u}] == [S.Lane{k, _}] : List<&2, S.Lane>}; {==}))
    case False{}:
      next(h)

def only.some(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, h: {S.Spaces.of(ss, l) == Some{s} : Ms()}) -> Hp.Ex(Nat, i => {Re.Lanes.only(ss, l) == [S.Lane{i, s}] : List<&2, S.Lane>}):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Hp.Ex(Nat, i => {Nil{} == [S.Lane{i, s}] : List<&2, S.Lane>}), s, h)
    case Con{S.Lane{+k, +u}, +rest}:
      only.if(Nat.is_eq(k, l), k, u, rest, l, s, h, g => only.some(rest, l, s, g))

def writes.one(+i: Nat, +k: Nat, +y: Rt.Layout, s: S.Space) -> {Sa.Zones.on(Sa.Spots(List.append(&2, Gc.Spot, Re.Whole([S.Lane{i, s}], 1n+k), S.Spaces.spans([S.Lane{i, s}], y))), 1) == True{} : Bool}:
  match s:
    case S.Space{_, _, _, _, _, _}:
      {==}

def writes.at(+k: Nat, +y: Rt.Layout, +os: List<&2, S.Lane>, +s: S.Space, h: Hp.Ex(Nat, i => {os == [S.Lane{i, s}] : List<&2, S.Lane>})) -> {Sa.Zones.on(Sa.Spots(List.append(&2, Gc.Spot, Re.Whole(os, 1n+k), S.Spaces.spans(os, y))), 1) == True{} : Bool}:
  match h:
    case Tuple{+i, +e}:
      %Equal.sym(List<&2, S.Lane>, os, [S.Lane{i, s}], e) : {Sa.Zones.on(Sa.Spots(List.append(&2, Gc.Spot, Re.Whole(_, 1n+k), S.Spaces.spans(_, y))), 1) == True{} : Bool}
      writes.one(i, k, y, s)

# LEMMA
def writes(+g: N.Prog, +k: Nat, +cl: S.Cells, +s: S.Space, +h: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{s} : Ms()}) -> {Sa.Zones.on(Re.Zones(g, 1n+k, cl, Nil{}, Nil{}, Nil{}), 1) == True{} : Bool}:
  writes.at(k, N.Prog.layout(g), Re.Lanes.only(N.Cells.lanes(cl), 1n+k), s, only.some(N.Cells.lanes(cl), 1n+k, s, h))

def kp(+g: N.Prog, +k: Nat, +cl: S.Cells, +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +h: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{s} : Ms()}, +o: Gh.Only(u, w)) -> Ho.Kp(g, k, Nil{}, Nil{}, cl, u, w):
  (ro, (Unit{}, Gh.keeps(Re.Zones(g, 1n+k, cl, Nil{}, Nil{}, Nil{}), u, w, writes(g, k, cl, s, h), o)))

# The lane
# --------

def twin(+w: Mm.Buffers) -> Sv.Twin(w, w):
  (Inl{(Nil{}, (0, (Nil{}, (Me.St{Nil{}, w}, (Unit{}, ({==}, {==}))))))}, ({==}, ({==}, {==})))

def echoed(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +xs: Xs(), +w: Mm.Buffers, +x: Mm.Buffer, +ex: {Mm.Buffers.at(w, 1) == Some{x} : Gh.Mb()}, +sm: Sw.Small(N.Prog.two(g)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)),
  +ks: Ks.Same(cs, bs), +o: Gh.Only(cs, w), h: La.Echoed(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs})) -> La.Echoed(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{xs, w}):
  match h:
    case Inl{b}:
      Inl{Gh.link(N.Prog.two(g), 1n+k, cs, w, G.At.echo(), 0, x, ex, o, Sh.link(N.Prog.two(g), 1n+k, bs, cs, 104n, G.At.echo(), 0, sm, ks, {==}, {==}, vx, b))}
    case Inr{Tuple{+id, b}}:
      +y = {U32.add(S.Bytes(id), U32.shln(U32.add(2, N.Other(Me.Bit(c))), 2n)) : U32}
      Inr{(id, Gh.link(N.Prog.two(g), 1n+k, cs, w, G.At.echo(), y, x, ex, o, Sh.link(N.Prog.two(g), 1n+k, bs, cs, 104n, G.At.echo(), y, sm, ks, {==}, {==}, vx, b)))}

# LEMMA. b: the cells of the lanes, sp: the memory of this lane
def home(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +xs: Xs(), +w: Mm.Buffers, +x: Mm.Buffer, +cl: S.Cells, +sp: S.Space, +ex: {Mm.Buffers.at(w, 1) == Some{x} : Gh.Mb()}, +sm: Sw.Small(N.Prog.two(g)), +ro: Re.Room(N.Prog.two(g)), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Ms()},
  +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +on: S.All.once(a), +o: Gh.Only(cs, w), h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, xs, w, w):
  match h:
    case Tuple{+hw, Tuple{+fi, Tuple{+tw, Tuple{+ec, Tuple{+ep, Tuple{+nr, Tuple{+si, Tuple{+ld, Tuple{+qs, +ak}}}}}}}}}:
      +two = N.Prog.two(g)
      +ks = {K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw) : Ks.Same(cs, bs)}
      +z = {kp(g, k, cl, sp, cs, w, ro, hs, o) : Ho.Kp(g, k, Nil{}, Nil{}, cl, cs, w)}
      (hw, (Ho.fits(d, g, wd, k, Nil{}, Nil{}, cl, cs, w, z, O.fits.cs(d, two, wd, bs, cs, tw, fi)), (twin(w), (echoed(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, xs, w, x, ex, sm, vx, ks, o, ec),
        (Gh.link(two, 1n+k, cs, w, G.At.epoch(), e, x, ex, o, Sh.link(two, 1n+k, bs, cs, 47n, G.At.epoch(), e, sm, ks, {==}, {==}, vx, ep)), (nr, (Gt.since(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cs, w, on, o, si),
          (Ho.loaded(g, q, s, Me.Bit(c), e, wd, k, Nil{}, Nil{}, cl, cs, w, z, ld), (Ho.question(g, k, Nil{}, Nil{}, cl, cs, w, z, qs), Ho.asks(N.Stuck(g, s), a, g, k, Nil{}, Nil{}, cl, cs, w, z, ak))))))))))

# LEMMA
def calm(+m: U32, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +k: Nat, +x: Mm.Buffer, +ex: {Mm.Buffers.at(w, 1) == Some{x} : Gh.Mb()}, +o: Gh.Only(u, w), h: Tu.Calm(m, u, two, e, k)) -> Tu.Calm(m, w, two, e, k):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{Cm.lane(u, w, two, e, 1n+k, +y => p => Gh.link(two, 1n+k, u, w, G.At.epoch(), y, x, ex, o, p), p => Gh.link(two, 1n+k, u, w, 17, 0, x, ex, o, p), p => Gh.link(two, 1n+k, u, w, G.At.echo(), 0, x, ex, o, p), b)}
