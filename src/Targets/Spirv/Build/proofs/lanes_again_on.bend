# A lane that works again, while all lanes work
# =============================================
#
# As ./lanes_waits_on.bend. The save starts from U, where the cells are another tree of the same words: the turn begins in the memory of the state, and then all that is known is carried to U (./lanes_ghost_lane.bend). LEMMA saves: from Mid.on to After.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_again_runs.bend as Ru
import ./lanes_again_step.bend as Sp
import ./lanes_counted.bend as Cn
import ./lanes_decide_counts.bend as Dc
import ./lanes_decide_rests.bend as Dr
import ./lanes_first_step.bend as Fs
import ./lanes_ghost.bend as Gh
import ./lanes_ghost_home.bend as Gho
import ./lanes_ghost_lane.bend as Gl
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rests_first.bend as F
import ./lanes_rests_slot.bend as Mw
import ./lanes_state.bend as S
import ./lanes_used.bend as Us
import ./lanes_waits_on.bend as On
import ./lanes_waits_open.bend as O
import ./lanes_waits_turn.bend as Tu

def Xs() -> Data:
  List<&2, U32>

# What is known of U
# ------------------


def fits(+g: N.Prog, +cl: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +y: U32, h: Gl.Ghost(g, cl, u, w, id, i, y)) -> Gc.And(Re.Memory.fits(u), Re.Memory.fits(w)):
  match h:
    case Tuple{Tuple{+o, _}, Tuple{_, Tuple{+mf, _}}}:
      (mf, Fs.fits.of(u, w, Gh.size.cells(u, w, o), mf))

# no zone of the lane was written
def keep(+g: N.Prog, +k: Nat, +cl: S.Cells, +cs: Mm.Buffers, +dd: Mm.Buffer, +sp: S.Space, +o: Gh.Only(cs, Ru.U(cs, dd)), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}) -> F.Keep(g, k, cl, cs, Ru.U(cs, dd)):
  Gh.keeps(Re.Zones(g, 1n+k, cl, Nil{}, Nil{}, Nil{}), cs, Ru.U(cs, dd), Gho.writes(g, k, cl, sp, hs), o)

# The turn
# --------

def out(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +b: S.All, +j: N.Far, +cl: S.Cells, +cs: Mm.Buffers, +dd: Mm.Buffer, +m: U32, +p: U32, +n: U32, +z: U32, +w64: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +l64: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +kk: F.Keep(g, k, cl, cs, Ru.U(cs, dd)), +mf: Re.Memory.fits(cs), +one: Tu.One(g, q, s, Me.Bit(c), e, wd, k, b, cl, cs, p, n, z), +ou: Dc.Out(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, b, cl, cs, m, p, n, z), md: Tu.Modes(g, b, cl, cs, m, p, n, z)) -> Dc.Out(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, b, cl, Ru.U(cs, dd), m, p, n, z):
  match md:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+lm, +pa}}}}:
      Dr.stays(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, b, Nil{}, cl, cs, Ru.U(cs, dd), m, p, n, z, w64, h0, Sp.bit(c), Tu.wrote(g, k, cl, cs, Ru.U(cs, dd), l64, ro, kk, mf), Tu.back(g, q, s, Me.Bit(c), e, wd, k, b, cl, cs, m, p, n, z, lm, pa, one), Unit{}, ou)

def one(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +b: S.All, +cl: S.Cells, +cs: Mm.Buffers, +dd: Mm.Buffer, +id: Nat, +hf: U32, +y: U32, +m: U32, +p: U32, +n: U32, +z: U32, +w64: Gc.Le(wd, 64n), +l64: Gc.Le(2n+k, 64n), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +cn: N.Class.now(cs, N.Prog.two(g)), +h: Tu.One(g, q, s, Me.Bit(c), e, wd, k, b, cl, cs, p, n, z), pa: N.Pieces.are(cs, N.Prog.two(g), m, p, n, z, cl)) -> Tu.One(g, q, s, Me.Bit(c), e, wd, k, b, cl, Ru.U(cs, dd), p, n, z):
  Gl.lane(g, q, s, Me.Bit(c), e, wd, 2n+k, N.All.tasks(b), S.Said.ids(N.All.said(b)), cl, cs, Ru.U(cs, dd), id, hf, y, m, p, n, z, k, l64, {==}, w64, Sp.bit(c), gh, (pa, cn), h)

def pieces(+g: N.Prog, +b: S.All, +cl: S.Cells, +cs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, md: Tu.Modes(g, b, cl, cs, m, p, n, z)) -> N.Pieces.are(cs, N.Prog.two(g), m, p, n, z, cl):
  match md:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +pa}}}}:
      pa

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32, +xs: Xs(), +ys: Xs(), +dd: Mm.Buffer, +w: Mm.Buffers, +sp: S.Space, +id: Nat, +hf: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +o: Gh.Only(cs, Ru.U(cs, dd)), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +mv: Mw.Moved(N.Prog.two(g), 1n+k, Ru.U(cs, dd), w), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w), +h0: Gc.Le(w0, 64n), +cn: N.Class.now(cs, N.Prog.two(g)), +on: S.All.once(a), ow: @+i: Nat -> On.Own(g, q, s, c, e, wd, k, a, j, cl, w, i), m1: N.Means(O.T(g, q, s, c, e, wd), a), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, ys, Ru.U(cs, dd), Ru.U(cs, dd)), +ca: Tu.Calm(m, cs, N.Prog.two(g), e, k), h: Tu.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, m, p, n, z, xs)) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{+ou, +la}:
      +i = As.Gives(xs, 1n+k)
      +kk = {keep(g, k, cl, cs, dd, sp, o, hs) : F.Keep(g, k, cl, cs, Ru.U(cs, dd))}
      +mm = {fits(g, cl, cs, Ru.U(cs, dd), id, hf, y, gh) : Gc.And(Re.Memory.fits(cs), Re.Memory.fits(Ru.U(cs, dd)))}
      +md = {Tu.modes(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, Tu.Given(xs, k, a), cl, cs, m, p, n, z, ou) : Tu.Modes(g, Tu.Given(xs, k, a), cl, cs, m, p, n, z)}
      Sp.opens(g, q, s, c, e, wd, d, k, w0, most, a, j, us, ys, cs, Ru.U(cs, dd), i, w, cl, Aa.same(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs, cl, K.p2.fst(Dr.Cells(g, cl, cs), N.Noted(N.Numbers(Tu.Given(xs, k, a)), N.Cells.notes(cl)), Dr.seen(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, Tu.Given(xs, k, a), cl, cs, m, p, n, z, ou))), on, mv, F.rest(g, k, cl, Ru.U(cs, dd), w, ro, kp, mv),
        Inl{Tu.closes(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, Tu.Given(xs, k, a), cl, Ru.U(cs, dd), w, m, p, n, z, l64, w64, h0, Sp.bit(c), ro, kp, K.p2.snd(Re.Memory.fits(cs), Re.Memory.fits(Ru.U(cs, dd)), mm), mv, one(g, q, s, c, e, wd, k, Tu.Given(xs, k, a), cl, cs, dd, id, hf, y, m, p, n, z, w64, l64, gh, cn, la, pieces(g, Tu.Given(xs, k, a), cl, cs, m, p, n, z, md)),
          On.own.of(g, q, s, c, e, wd, k, a, j, cl, w, i, ow(i)), Gho.calm(m, cs, Ru.U(cs, dd), N.Prog.two(g), e, k, dd, W.with.same(cs, 1, dd), o, ca), out(g, q, s, c, e, wd, w0, k, Tu.Given(xs, k, a), j, cl, cs, dd, m, p, n, z, w64, h0, l64, ro, kk, K.p2.fst(Re.Memory.fits(cs), Re.Memory.fits(Ru.U(cs, dd)), mm), la, ou, md))}, m1, hu)

# the boards of the last dispatch
def boards(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32, +ys: Xs(), +dd: Mm.Buffer, +w: Mm.Buffers, +sp: S.Space, +id: Nat, +hf: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +o: Gh.Only(cs, Ru.U(cs, dd)), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +mv: Mw.Moved(N.Prog.two(g), 1n+k, Ru.U(cs, dd), w), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w), +h0: Gc.Le(w0, 64n), +hw: Gc.Le(2n+k, wd), +wh: M.Whole(cs, 1), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), +cn: N.Class.now(cs, N.Prog.two(g)), ow: @+i: Nat -> On.Own(g, q, s, c, e, wd, k, a, j, cl, w, i), m1: N.Means(O.T(g, q, s, c, e, wd), a), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, ys, Ru.U(cs, dd), Ru.U(cs, dd)),
  +ot: N.Others.now.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, a, N.All.tasks(a), cl, cs, p, n, z), +hb: N.Body.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, a, cl, cs, m, p, n, z), +rd: N.Read.now(O.T(g, q, s, c, e, wd), 1n+k, w0, N.All.tasks(a), cs), +dl: N.Deal.now(O.T(g, q, s, c, e, wd), 1n+k, w0, N.All.tasks(a), cl, cs), +rp: Gc.And(La.Heard.now(1n+k, cs, N.Prog.two(g), wd, cl, m, p, n, z), N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(c)), p, n, z, cl)),
  +fi: N.Said.first(1n+k, N.Firsts(cs, N.Prog.two(g), Me.Bit(c), e, wd, m, p, n, z)), +ba: N.Banks.now(cs, N.Prog.two(g), Me.Bit(c), 1n+k, wd), h: Hp.Ex(Xs(), xs => Cn.Boards(xs, g, Me.Bit(c), e, wd, w0, cs))) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{+xs, +xb}:
      join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, m, p, n, z, xs, ys, dd, w, sp, id, hf, y, ro, sm, l64, w64, o, gh, hs, mv, kp, h0, cn, On.once.of(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, N.All.tasks(a), cl, cs, p, n, z, ot), ow, m1, hu, Tu.calm(Some{j}, g, q, s, Me.Bit(c), e, wd, k, a, cl, cs, m, p, n, z, l64, hb),
        Tu.begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, m, p, n, z, xs, ((hw, w64), (Sp.bit(c), (wh, sm))), qu, xb, ot, hb, rd, dl, rp, fi, ba))

def class(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +ix: Maybe<&2, N.Far>, +cl: S.Cells, +cs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, h: N.Body.far(ix, N.Turn{g, q, s, r, e, wd}, l, a, cl, cs, m, p, n, z)) -> N.Class.now(cs, N.Prog.two(g)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{+x, _}}}, _}, _}}}}}:
      x

# LEMMA. w: the memory after the save
def saves(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32, +ys: Xs(), +dd: Mm.Buffer, +w: Mm.Buffers, +sp: S.Space, +id: Nat, +hf: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +o: Gh.Only(cs, Ru.U(cs, dd)), +gh: Gl.Ghost(g, cl, cs, Ru.U(cs, dd), id, hf, y), +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +mv: Mw.Moved(N.Prog.two(g), 1n+k, Ru.U(cs, dd), w), +kp: F.Keep(g, k, cl, Ru.U(cs, dd), w), +wh: M.Whole(cs, 1), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), ow: @+i: Nat -> On.Own(g, q, s, c, e, wd, k, a, j, cl, w, i), m1: N.Means(O.T(g, q, s, c, e, wd), a), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, ys, Ru.U(cs, dd), Ru.U(cs, dd)), ha: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), h: On.On(g, q, s, c, e, wd, k, w0, a, j, cs, cl, m, p, n, z)) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match ha h:
    case Tuple{Tuple{+hw, +h0}, Tuple{_, Tuple{+tw, Tuple{+ec, _}}}} Tuple{+hb, Tuple{Tuple{+rd, Tuple{+dl, Tuple{+aw, +rp}}}, Tuple{+fi, Tuple{+lt, +bn}}}}:
      +two = {N.Prog.two(g) : Nat}
      boards(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, m, p, n, z, ys, dd, w, sp, id, hf, y, ro, sm, l64, w64, o, gh, hs, mv, kp, h0, hw, wh, On.quits(N.Prog.two(g), k, c, bs, cs, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), vx, ec), class(g, q, s, Me.Bit(c), e, wd, 1n+k, a, Some{j}, cl, cs, m, p, n, z, hb), ow, m1, hu,
        On.others(g, q, s, Me.Bit(c), e, wd, 1n+k, a, Some{j}, cl, cs, m, p, n, z, hb), hb, rd, dl, ((Unit{}, Us.away.less(two, wd, cs, N.Cells.lanes(cl), 1n+k, aw)), rp), fi, (lt, bn), Tu.words(g, q, s, Me.Bit(c), e, wd, w0, 1n+k, N.All.tasks(a), cs, sm, lt, rd))
