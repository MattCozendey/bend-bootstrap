import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_state.bend as S
import ./lanes_tasks_above.bend as B
import ./lanes_walk.bend as Wk
import ./lanes_below.bend as Be
import ./lanes_below_chain.bend as Bc
import ./lanes_below_way.bend as Bw

# The frame that the walk of Beside finds is the one of the call beside
# =====================================================================
#
# The machine came from the block a of the frame f, which got x, to the state t, and its stack is a chain in the buffer. The walk went down to the address stop, where the frames fs below f begin. LEMMA found: then it found no frame with
# the flag 2, or the word of the frames of the call beside. Asked: the flags are the marks of a (Bw.Flagged).


def Fs() -> Data:
  S.Frames()

def Len(+a: Fs()) -> Nat:
  List.length(&2, Fl.Frame, a)

def Split(+us: Fs(), +tops: Fs(), +fs: Fs(), +below: Fs()) -> Data:
  Gc.And({tops == us : Fs()}, {below == fs : Fs()})

def len.app(as: Fs(), +bs: Fs()) -> {Len(P.On(as, bs)) == Nat.add(Len(as), Len(bs)) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, Len(P.On(rest, bs)), Nat.add(Len(rest), Len(bs)), len.app(rest, bs))

def big(n: Nat, +m: Nat, -X: Data, e: {n == 1n+Nat.add(m, n) : Nat}) -> X:
  match n:
    case 0n:
      K.ft(X, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+Nat.add(m, 0n), e))
    case 1n+(+p):
      big(p, m, X, K.succ.inj(p, 1n+Nat.add(m, p), (%K.add.succ(m, p) : {1n+p == 1n+_ : Nat}; e)))

# frames that are more on one side only cannot leave as many below
def more.not(+g: Fl.Frame, +rest: Fs(), +as: Fs(), +bs: Fs(), -X: Data, e: {as == Con{g, P.On(rest, bs)} : Fs()}, n: {Len(as) == Len(bs) : Nat}) -> X:
  big(Len(bs), Len(rest), X, Equal.trans(Nat, Len(bs), Len(as), 1n+Nat.add(Len(rest), Len(bs)), Equal.sym(Nat, Len(as), Len(bs), n), Equal.trans(Nat, Len(as), 1n+Len(P.On(rest, bs)), 1n+Nat.add(Len(rest), Len(bs)), Equal.cong(Fs(), Nat, x => Len(x), as, Con{g, P.On(rest, bs)}, e),
    Equal.cong(Nat, Nat, x => 1n+x, Len(P.On(rest, bs)), Nat.add(Len(rest), Len(bs)), len.app(rest, bs)))))

def head.of(xs: Fs(), +d: Fl.Frame) -> Fl.Frame:
  match xs:
    case Nil{}:
      d
    case Con{g, _}:
      g

def tail.of(xs: Fs()) -> Fs():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def split.up(+g: Fl.Frame, +k: Fl.Frame, +us: Fs(), +tops: Fs(), +fs: Fs(), +below: Fs(), +e: {k == g : Fl.Frame}, h: Split(us, tops, fs, below)) -> Split(Con{g, us}, Con{k, tops}, fs, below):
  (a, b) = h
  ((%Equal.sym(Fl.Frame, k, g, e) : {Con{_, tops} == Con{g, us} : Fs()}; Equal.cong(Fs(), Fs(), x => Con{g, x}, tops, us, a)), b)

# the same frames, and as many below
def split(us: Fs(), tops: Fs(), +fs: Fs(), +below: Fs(), +n: {Len(below) == Len(fs) : Nat}, +e: {P.On(tops, below) == P.On(us, fs) : Fs()}) -> Split(us, tops, fs, below):
  match us tops:
    case Nil{} Nil{}:
      ({==}, e)
    case Nil{} Con{+k, +more}:
      more.not(k, more, fs, below, Split(Nil{}, Con{k, more}, fs, below), Equal.sym(Fs(), Con{k, P.On(more, below)}, fs, e), Equal.sym(Nat, Len(below), Len(fs), n))
    case Con{+g, +rest} Nil{}:
      more.not(g, rest, below, fs, Split(Con{g, rest}, Nil{}, fs, below), e, n)
    case Con{+g, +rest} Con{+k, +more}:
      split.up(g, k, rest, more, fs, below, Equal.cong(Fs(), Fl.Frame, x => head.of(x, g), Con{k, P.On(more, below)}, Con{g, P.On(rest, fs)}, e), split(rest, more, fs, below, n, Equal.cong(Fs(), Fs(), x => tail.of(x), Con{k, P.On(more, below)}, Con{g, P.On(rest, fs)}, e)))

# The chain at the end of the walk
# --------------------------------

def At.stop(+below: Fs(), +e: Bc.Env, +stop: U32) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(U32, l => Hp.Ex(U32, h => Gc.And(Be.Yes(U32.is_eq(l, stop)), Bc.Chain(below, e, w, l, h)))))

def at.stop(tops: Fs(), rs: Be.Rows(), +below: Fs(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, y: Bw.Way(tops, rs, below, e, w, l, h, stop)) -> At.stop(below, e, stop):
  match tops rs y:
    case Nil{} Nil{} y0:
      (w, (l, (h, y0)))
    case Con{+g, +more} Con{Be.Row{+f, +l1, +k1, +b}, +rest} Tuple{_, Tuple{_, Tuple{+a, z}}}:
      at.stop(more, rest, below, e, Bc.Word.of(e, 1n+a), l1, k1, stop, z)
    case Nil{} Con{_, _} z:
      Empty.absurd(At.stop(below, e, stop), z)
    case Con{_, _} Nil{} z:
      Empty.absurd(At.stop(below, e, stop), z)

def as.many(+below: Fs(), +fs: Fs(), +e: Bc.Env, +z: Nt.Wd, +stop: U32, +k: U32, a: At.stop(below, e, stop), b: Bc.Chain(fs, e, z, stop, k)) -> {Len(below) == Len(fs) : Nat}:
  (+w, (+l, (+h, (q, c)))) = a
  Bc.length(below, fs, e, w, z, stop, h, k, (%Q.eq.of(l, stop, q) : Bc.Chain(below, e, w, _, h); c), b)

# What was found
# --------------

def Found(+j: Nat, +bs: P.Bls(), +f: Fl.Frame, +x: Fl.Val, +fs: Fs(), +e: Bc.Env, +l: U32, +h: U32, +gl: U32, +gh: U32) -> Data:
  Gc.Alt(Gc.And({l == gl : U32}, {h == gh : U32}), Hp.Ex(Nc.Beside, r => Gc.And({Nc.Frame.beside(j, bs, [0n], f, x) == Some{r} : Maybe<&2, Nc.Beside>}, Bw.Points(Nc.Beside.frames(r, fs), e, l, h))))

def Last(+j: Nat, +bs: P.Bls(), +f: Fl.Frame, +x: Fl.Val, +fs: Fs(), +us: Fs(), +a: Fl.Block) -> Type:
  @+gs: Fs() -> {Wk.Walk.last(us, Wk.Marks(a)) == Some{gs} : Maybe<&2, Fs()>} -> Sigma<Nc.Beside, r => {Nc.Frame.beside(j, bs, [0n], f, x) == Some{r} : Maybe<&2, Nc.Beside>} & {Nc.Beside.frames(r, fs) == P.On(gs, fs) : Fs()}>

def found.some(+j: Nat, +bs: P.Bls(), +f: Fl.Frame, +x: Fl.Val, +fs: Fs(), +gs: Fs(), +e: Bc.Env, +l: U32, +h: U32, +gl: U32, +gh: U32, p: Bw.Points(P.On(gs, fs), e, l, h), t: Sigma<Nc.Beside, r => {Nc.Frame.beside(j, bs, [0n], f, x) == Some{r} : Maybe<&2, Nc.Beside>} & {Nc.Beside.frames(r, fs) == P.On(gs, fs) : Fs()}>) -> Found(j, bs, f, x, fs, e, l, h, gl, gh):
  (+r, (+b, +q)) = t
  Inr{(r, (b, (%Equal.sym(Fs(), Nc.Beside.frames(r, fs), P.On(gs, fs), q) : Bw.Points(_, e, l, h); p)))}

def found.by(m: Maybe<&2, Fs()>, +j: Nat, +bs: P.Bls(), +f: Fl.Frame, +x: Fl.Val, +fs: Fs(), +us: Fs(), +a: Fl.Block, +e: Bc.Env, +l: U32, +h: U32, +gl: U32, +gh: U32, +q: {Wk.Walk.last(us, Wk.Marks(a)) == m : Maybe<&2, Fs()>}, k: Bw.Kept(m, fs, e, l, h, gl, gh), t: Last(j, bs, f, x, fs, us, a)) -> Found(j, bs, f, x, fs, e, l, h, gl, gh):
  match m k:
    case None{} k0:
      Inl{k0}
    case Some{+gs} k0:
      found.some(j, bs, f, x, fs, gs, e, l, h, gl, gh, k0, t(gs)(q))

def found.at(+j: Nat, +bs: P.Bls(), +g: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +fs: Fs(), +t: Fl.State, +tops: Fs(), +rs: Be.Rows(), +below: Fs(), +e: Bc.Env, +w: Nt.Wd, +z: Nt.Wd, +l: U32, +h: U32, +stop: U32, +k: U32, +et: {B.frames.of(t) == P.On(tops, below) : Fs()}, +y: Bw.Way(tops, rs, below, e, w, l, h, stop), +c: Bc.Chain(fs, e, z, stop, k), fl: Bw.Flagged(tops, rs, Wk.Marks(a)),
  d: Sigma<Fs(), us => {B.frames.of(t) == P.On(us, fs) : Fs()} & Last(j, bs, Fl.Frame{g, vs}, x, fs, us, a)>) -> Found(j, bs, Fl.Frame{g, vs}, x, fs, e, Be.Low(rs, l, 0), Be.High(rs, h, 0), 0, 0):
  (+us, (+eu, la)) = d
  +n = {as.many(below, fs, e, z, stop, k, at.stop(tops, rs, below, e, w, l, h, stop, y), c) : {Len(below) == Len(fs) : Nat}}
  +s = {split(us, tops, fs, below, n, Equal.trans(Fs(), P.On(tops, below), B.frames.of(t), P.On(us, fs), Equal.sym(Fs(), B.frames.of(t), P.On(tops, below), et), eu)) : Split(us, tops, fs, below)}
  +e1 = {K.p2.fst({tops == us : Fs()}, {below == fs : Fs()}, s) : {tops == us : Fs()}}
  +e2 = {K.p2.snd({tops == us : Fs()}, {below == fs : Fs()}, s) : {below == fs : Fs()}}
  found.by(Wk.Walk.last(us, Wk.Marks(a)), j, bs, Fl.Frame{g, vs}, x, fs, us, a, e, Be.Low(rs, l, 0), Be.High(rs, h, 0), 0, 0, {==},
    (%e1 : Bw.Kept(Wk.Walk.last(_, Wk.Marks(a)), fs, e, Be.Low(rs, l, 0), Be.High(rs, h, 0), 0, 0); %e2 : Bw.Kept(Wk.Walk.last(tops, Wk.Marks(a)), _, e, Be.Low(rs, l, 0), Be.High(rs, h, 0), 0, 0); Bw.low(tops, rs, below, Wk.Marks(a), e, w, l, h, stop, 0, 0, y, fl)), la)

# LEMMA
def found(+j: Nat, +bs: P.Bls(), +g: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +fs: Fs(), +t: Fl.State, +tops: Fs(), +rs: Be.Rows(), +below: Fs(), +e: Bc.Env, +w: Nt.Wd, +z: Nt.Wd, +l: U32, +h: U32, +stop: U32, +k: U32, +b: {Fl.Block.find(bs, g) == Some{a} : Maybe<&2, Fl.Block>}, +go: Fg.Goes(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{g, vs}, fs}), t), +et: {B.frames.of(t) == P.On(tops, below) : Fs()},
  +y: Bw.Way(tops, rs, below, e, w, l, h, stop), +c: Bc.Chain(fs, e, z, stop, k), fl: Bw.Flagged(tops, rs, Wk.Marks(a))) -> Found(j, bs, Fl.Frame{g, vs}, x, fs, e, Be.Low(rs, l, 0), Be.High(rs, h, 0), 0, 0):
  found.at(j, bs, g, vs, x, a, fs, t, tops, rs, below, e, w, z, l, h, stop, k, et, y, c, fl, Wk.walk()(bs)(g)(vs)(x)(a)(fs)(j)(t)(b)(go))
