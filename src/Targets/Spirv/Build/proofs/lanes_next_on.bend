# lanes_next_on.bend: what a lane noted before the jump stays a frame of the next call
#
# LEMMA noted: the frames that the lane noted in the call c, and those that it noted on the way to the call e, are frames of e, each above the one before (N.Noted.fine). The last one of c is below c: the lane watches no frame that gets a value

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_below.bend as Kf
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_tasks_entries.bend as E
import ./lanes_far.bend as Fr
import ./lanes_jump_pass.bend as Jp
import ./lanes_next_way.bend as Nw
import ./lanes_meets.bend as Me
import ./path_ways.bend as Pw

def Noteds() -> Data:
  List<&2, S.Noted>

def Len(fs: P.Fs()) -> Nat:
  List.length(&2, Fl.Frame, fs)

def same.below(c: Ss.Call) -> {Kf.Call.below(c) == Bl.Call.below(c) : P.Fs()}:
  match c:
    case Ss.Call.done{+v}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      {==}
    case Ss.Call.eval{+v, +fs}:
      {==}
    case Ss.Call.apply{+t, +f, +y, +fs}:
      {==}
    case Ss.Call.call{+t, +q, +f, +y, +fs}:
      {==}

def keeps.over(+bs: S.Blocks(), +c: Ss.Call, k: Kf.Keeps(bs, c)) -> P.Over(Ss.Step.frames(Ss.Call.step(bs, c)), Bl.Call.below(c)):
  %same.below(c) : P.Over(Ss.Step.frames(Ss.Call.step(bs, c)), _)
  k

def give.frames(+v: Fl.Val, fs: P.Fs()) -> {S.Call.frames(Ss.Give.call(v, fs)) == fs : P.Fs()}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      {==}

def fits.over(+gs: P.Fs(), +d: Ss.Call, h: Jp.Fits(gs, d)) -> P.Over(S.Call.frames(d), gs):
  match h:
    case Inl{Tuple{+v, +e}}:
      %Equal.sym(Ss.Call, d, Ss.Give.call(v, gs), e) : P.Over(S.Call.frames(_), gs)
      %Equal.sym(P.Fs(), S.Call.frames(Ss.Give.call(v, gs)), gs, give.frames(v, gs)) : P.Over(_, gs)
      E.over.refl(gs)
    case Inr{Inl{+e}}:
      %Equal.sym(P.Fs(), S.Call.frames(d), gs, e) : P.Over(_, gs)
      E.over.refl(gs)
    case Inr{Inr{Tuple{+t, Tuple{+v, +e}}}}:
      ([Jp.Rest(t, v)], e)

def below.over(c: Ss.Call) -> P.Over(S.Call.frames(c), Bl.Call.below(c)):
  match c:
    case Ss.Call.done{+v}:
      E.over.refl(Nil{})
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.con{+a, +vs}, +fs}:
      ([Fl.Frame{f, vs}], {==})
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.lab{+k}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.rfl{}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.opq{}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.tup{+q, +a, +b}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.ctor{+k, +ys}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.nat{+n}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.u32{+x}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.word{+n, +w}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.odd{+k}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.fun{+h, +ys}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.exp{+h, +ys}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.nil{}, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.run{}, +vs, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.fun{+d}, +vs, +fs}:
      E.over.refl(fs)
    case Ss.Call.block{+f, Fl.Way.exp{}, +vs, +fs}:
      E.over.refl(fs)
    case Ss.Call.eval{+v, +fs}:
      E.over.refl(fs)
    case Ss.Call.apply{+t, +f, +y, +fs}:
      E.over.refl(fs)
    case Ss.Call.call{+t, +q, +f, +y, +fs}:
      E.over.refl(fs)

# a part of the frames that is no longer than those below is a part of those
def part(c: Ss.Call, +g: P.Fs(), o: P.Over(S.Call.frames(c), g), l: Gc.Le(Len(g), Len(Bl.Call.below(c)))) -> P.Over(Bl.Call.below(c), g):
  match c o l:
    case Ss.Call.done{+v} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.con{+a, +vs}, +fs} o l:
      E.over.drop(Fl.Frame{f, vs}, fs, g, o, l)
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.lab{+k}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.rfl{}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.opq{}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.tup{+q, +a, +b}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.ctor{+k, +ys}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.nat{+n}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.u32{+x}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.word{+n, +w}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.odd{+k}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.fun{+h, +ys}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.exp{+h, +ys}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.nil{}, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.run{}, +vs, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.fun{+d}, +vs, +fs} o _:
      o
    case Ss.Call.block{+f, Fl.Way.exp{}, +vs, +fs} o _:
      o
    case Ss.Call.eval{+v, +fs} o _:
      o
    case Ss.Call.apply{+t, +f, +y, +fs} o _:
      o
    case Ss.Call.call{+t, +q, +f, +y, +fs} o _:
      o

def hop(+bs: S.Blocks(), +c: Ss.Call, +d: Ss.Call, +g: P.Fs(), h: Me.Hop(bs, c, d), o: P.Over(Bl.Call.below(c), g)) -> P.Over(S.Call.frames(d), g):
  match h:
    case Inl{Tuple{+i, Tuple{+u, Tuple{go, k}}}}:
      E.over.trans(S.Call.frames(d), Bl.Call.below(c), g, Fr.far.frames(bs, i, u, Ss.Call.step(bs, c), d, Bl.Call.below(c), Me.goes.plain(Pw.Call.away(c), bs, i, u, Ss.Call.step(bs, c), d, go), keeps.over(bs, c, k)), o)
    case Inr{Tuple{_, t}}:
      E.over.trans(S.Call.frames(d), S.Call.frames(c), g, fits.over(S.Call.frames(c), d, Jp.fits(c, d, t)), E.over.trans(S.Call.frames(c), Bl.Call.below(c), g, below.over(c), o))

def blocks(n: Nat, +bs: S.Blocks(), +a: Me.Pose, +b: Me.Pose, +g: P.Fs(), h: Me.Blocks(1n+n, bs, a, b), +o: P.Over(Bl.Call.below(Me.Pose.call(a)), g)) -> P.Over(S.Call.frames(Me.Pose.call(b)), g):
  match n h:
    case 0n Tuple{+d, Tuple{Tuple{p, _}, Tuple{_, +e}}}:
      %e : P.Over(S.Call.frames(Me.Pose.call(_)), g)
      hop(bs, Me.Pose.call(a), Me.Pose.call(d), g, p, o)
    case 1n+(+k) Tuple{+d, Tuple{Tuple{p, Tuple{_, Inl{z}}}, _}}:
      K.ft(P.Over(S.Call.frames(Me.Pose.call(b)), g), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+k, Equal.sym(Nat, 1n+k, 0n, z)))
    case 1n+(+k) Tuple{+d, Tuple{Tuple{p, Tuple{_, Inr{+z}}}, Tuple{_, r}}}:
      blocks(k, bs, d, b, g, r, (%Equal.sym(P.Fs(), Bl.Call.below(Me.Pose.call(d)), S.Call.frames(Me.Pose.call(d)), Nw.whole(Me.Pose.call(d), z)) : P.Over(_, g); hop(bs, Me.Pose.call(a), Me.Pose.call(d), g, p, o)))

# The list
# --------

# how many frames the last of xs has, or k
def Deep(xs: Noteds(), k: Nat) -> Nat:
  match xs:
    case Nil{}:
      k
    case Con{S.Noted{_, fs}, rest}:
      Deep(rest, 1n+Len(fs))

def deep.up(xs: Noteds(), +c: Ss.Call, +k: Nat, h: N.Noted.fine(xs, c, k)) -> Gc.Le(k, Deep(xs, k)):
  match xs h:
    case Nil{} _:
      K.le.refl(k)
    case Con{S.Noted{+f, +fs}, +rest} Tuple{Tuple{_, +l}, r}:
      K.le.trans(k, 1n+Len(fs), Deep(rest, 1n+Len(fs)), K.le.trans(k, Len(fs), 1n+Len(fs), l, K.le.right(1n, Len(fs))), deep.up(rest, c, 1n+Len(fs), r))

def app(xs: Noteds(), +n: Nat, +bs: S.Blocks(), +a: Me.Pose, +b: Me.Pose, +zs: Noteds(), +k: Nat, +w: Me.Blocks(1n+n, bs, a, b), h: N.Noted.fine(xs, Me.Pose.call(a), k), +l: Gc.Le(Deep(xs, k), Len(Bl.Call.below(Me.Pose.call(a)))), +z: N.Noted.fine(zs, Me.Pose.call(b), Deep(xs, k))) ->
  N.Noted.fine(List.append(&2, S.Noted, xs, zs), Me.Pose.call(b), k):
  match xs h:
    case Nil{} _:
      z
    case Con{S.Noted{+f, +fs}, +rest} Tuple{Tuple{+o, +m}, +r}:
      ((blocks(n, bs, a, b, Con{f, fs}, w, part(Me.Pose.call(a), Con{f, fs}, o, K.le.trans(1n+Len(fs), Deep(rest, 1n+Len(fs)), Len(Bl.Call.below(Me.Pose.call(a))), deep.up(rest, Me.Pose.call(a), 1n+Len(fs), r), l))), m), app(rest, n, bs, a, b, zs, 1n+Len(fs), w, r, l, z))
