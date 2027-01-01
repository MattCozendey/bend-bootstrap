import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Model/shared/memory.bend as Mm
import ./lanes_below.bend as Be
import ./lanes_below_beside.bend as Bs
import ./lanes_below_chain.bend as Bc
import ./lanes_below_way.bend as Bw
import ./lanes_below_wrote.bend as Wr
import ./lanes_flag_quiet.bend as Fq
import ./lanes_jumps.bend as J
import ./lanes_program.bend as Pr
import ./lanes_state.bend as S
import ./lanes_tasks_above.bend as B
import ./lanes_walk.bend as Wk
import ./lanes_words.bend as Lw

# The walk of Beside finds the frame of the call beside
# =====================================================
#
# Beside.gets.law of ./lanes_jumps.bend asks two things of the walk down from a jump: that it finds a frame (Finds), and that this is the frame of the call beside (Beside.frame). LEMMA gives: both hold when the walk kept a frame, the jump is one block
# behind the call (Fg.Goes), and the headers of what the block pushed are those of its body (Written of ./lanes_below_wrote.bend).

def Fs() -> Data:
  S.Frames()

# what the lane sees: the memory of cs with the layout of s, in the buffers v
def Env(cs: S.Cells, s: S.Space, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers) -> Bc.Env:
  match cs s:
    case S.Cells{m, shown, _, _} S.Space{_, _, _, _, _, S.Lay{new, old}}:
      Bc.Env{n, ms, m, new, old, shown, v}

# what the walk finds
def Gives(+j: Nat, +bs: P.Bls(), +f: Fl.Frame, +x: Fl.Val, +fs: Fs(), +n: Lr.Nums, +ms: Lw.Marks(), +cs: S.Cells, +s: S.Space, +l: U32, +h: U32) -> Data:
  Hp.Ex(Nc.Beside, r => Gc.And({Nc.Frame.beside(j, bs, [0n], f, x) == Some{r} : Maybe<&2, Nc.Beside>}, J.Beside.frame(Lw.Marked(n, ms), cs, s, r, fs, l, h)))

def points(cs: S.Cells, s: S.Space, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +r: Nc.Beside, +fs: Fs(), +l: U32, +h: U32, p: Bw.Points(Nc.Beside.frames(r, fs), Env(cs, s, n, ms, v), l, h)) -> J.Beside.frame(Lw.Marked(n, ms), cs, s, r, fs, l, h):
  match cs s:
    case S.Cells{+m, +shown, _, _} S.Space{_, _, _, _, _, S.Lay{+new, +old}}:
      p

def gives.of(+j: Nat, +bs: P.Bls(), +f: Fl.Frame, +x: Fl.Val, +fs: Fs(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +l: U32, +h: U32, nz: {U32.is_eq(l, 0) == False{} : Bool}, q: Bs.Found(j, bs, f, x, fs, Env(cs, s, n, ms, v), l, h, 0, 0)) -> Gives(j, bs, f, x, fs, n, ms, cs, s, l, h):
  match q:
    case Inl{Tuple{+e, _}}:
      K.ft(Gives(j, bs, f, x, fs, n, ms, cs, s, l, h), Equal.trans(Bool, True{}, U32.is_eq(l, 0), False{}, Equal.cong(U32, Bool, z => U32.is_eq(z, 0), 0, l, Equal.sym(U32, l, 0, e)), nz))
    case Inr{Tuple{+r, Tuple{+e, p}}}:
      (r, (e, points(cs, s, n, ms, v, r, fs, l, h, p)))

def buffer(cs: S.Cells, s: S.Space, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers) -> {Bw.Env.buffer(Env(cs, s, n, ms, v)) == v : Mm.Buffers}:
  match cs s:
    case S.Cells{_, _, _, _} S.Space{_, _, _, _, _, S.Lay{_, _}}:
      {==}

# LEMMA. x0: the value that the frame g, vs got, in the block a; t: where the jump is, with the frames tops on those below. The walk starts at the word l, h and ends at the address stop
def gives(+y: Rt.Layout, +st: Fq.Bs(), +ps: Fq.Pts(), +n: Lr.Nums, +en: {Lr.Nums.marks(n) == Pr.Marks(y, st, ps) : Lw.Marks()}, +j: Nat, +bs: P.Bls(), +g: Nt.Fn, +vs: Fl.Val, +x0: Fl.Val, +a: Fl.Block, +sr: Wr.Source(y, st, ps, g, a), +b: {Fl.Block.find(bs, g) == Some{a} : Maybe<&2, Fl.Block>}, +fs: Fs(), +t: Fl.State,
  +go: Fg.Goes(j, bs, Fl.Step.ret(bs, x0, Con{Fl.Frame{g, vs}, fs}), t), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +tops: Fs(), +rs: Be.Rows(), +below: Fs(), +et: {B.frames.of(t) == P.On(tops, below) : Fs()}, +w: Nt.Wd, +z: Nt.Wd, +l: U32, +h: U32, +stop: U32, +k: U32,
  +wy: Bw.Way(tops, rs, below, Env(cs, s, n, Pr.Marks(y, st, ps), v), w, l, h, stop), +c: Bc.Chain(fs, Env(cs, s, n, Pr.Marks(y, st, ps), v), z, stop, k), sz: Wr.Sized(tops), wr: Wr.Written(tops, n, Pr.Marks(y, st, ps), g, v, l),
  +le: Gc.Le(List.length(&2, Be.Row, rs), 4n), +xs: List<&2, U32>, +r: Le.Room(xs), +vt: S.Vars.has(xs, G.T(), 1), +vl: S.Vars.has(xs, G.CL(), l), +vh: S.Vars.has(xs, G.CH(), h), +vp: S.Vars.has(xs, G.Stop(), stop), +vg: S.Vars.has(xs, G.GL(), 0), +vk: S.Vars.has(xs, G.GH(), 0),
  +nz: {U32.is_eq(Be.Low(rs, l, 0), 0) == False{} : Bool}) -> J.Finds(v, xs, Be.Low(rs, l, 0), Be.High(rs, h, 0)) & Gives(j, bs, Fl.Frame{g, vs}, x0, fs, n, Pr.Marks(y, st, ps), cs, s, Be.Low(rs, l, 0), Be.High(rs, h, 0)):
  +ms = {Pr.Marks(y, st, ps) : Lw.Marks()}
  +e = {Env(cs, s, n, ms, v) : Bc.Env}
  +eb = {buffer(cs, s, n, ms, v) : {Bw.Env.buffer(e) == v : Mm.Buffers}}
  (Be.finds(rs, xs, v, l, h, stop, r, le, vt, vl, vh, vp, vg, vk, (%eb : Be.Down(rs, l, stop, _); Bw.down(tops, rs, below, e, w, l, h, stop, wy)), nz),
    gives.of(j, bs, Fl.Frame{g, vs}, x0, fs, n, ms, v, cs, s, Be.Low(rs, l, 0), Be.High(rs, h, 0), nz,
      Bs.found(j, bs, g, vs, x0, a, fs, t, tops, rs, below, e, w, z, l, h, stop, k, b, go, et, wy, c,
        Wr.flagged(tops, rs, below, e, w, l, h, stop, n, y, st, ps, g, a, en, sr, wy, sz, (%Equal.sym(Mm.Buffers, Bw.Env.buffer(e), v, eb) : Wr.Written(tops, n, ms, g, _, l); wr)))))
