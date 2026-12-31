# Drive: blocks that do what K does
# =================================
#
# A program in Flow and the plain code of the book (K) run side by side. Here is when a
# block of the program is right: from each right start, its code comes to an end that is
# right, further on in the run of K. The blocks of the optimizer fulfil it, and those of
# the plain code (../../Flat) too, so that a program can have both.
#
# x: the run of K. Only its E, s0 and w0 say something here.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/whole.bend as W
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Naive/proofs/way.bend as Wy
import ../../Code/proofs/kinds.bend as Ki
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/proofs/whole.bend as Bw
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R

def Alt(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, Bool, b => R.Data.if(b, A, B)>

def Val.with(fd: Bool, u: Cd.Val) -> Cd.Val:
  match fd:
    case True{}:
      W.Val.all(u)
    case False{}:
      u

def Turn.start.if(+fd: Bool, k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>) -> Cd.Step:
  match k:
    case None{}:
      Sp.Book.begin(ds, i)
    case Some{f}:
      Cd.Step.app(Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), False{}, Val.with(fd, f), Sp.Val.of(Pg.Program.bytes(i)), Nil{})

def Turn.start(k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>) -> Cd.Step:
  Turn.start.if(Bw.Book.found(ds), k, ds, i)

# the step s, as K does it with the code of the whole book (fd)
def Step.with(fd: Bool, s: Cd.Step) -> Cd.Step:
  match fd:
    case True{}:
      W.Step.whole(s)
    case False{}:
      s

# K runs with types from the step s (../../Naive/proofs/way.bend), and each value there has a kind
def Typed(+ds: List<&2, Bk.Def>, -s: Cd.Step) -> Data:
  R.P2(Wy.Nx<ds, s>, Ki.Wp(s, Nv.Book.code(ds)))

# the run of x starts with types: it is a turn of a session with its book (run_turn.bend: turn.real), or it
# goes on from a frame of such a run
def Real(+x: R.Cx) -> Data:
  Sigma<&2, &2, Cd.Step, s => R.P2(Typed(D.Env.book(R.Cx.env(x)), s), {R.Cx.at(x, 0n) == Step.with(Bw.Book.found(D.Env.book(R.Cx.env(x))), s) : Cd.Step})>

# Lists
# -----
#
# In the plain code a frame can wait for a list, the arguments of a call so far, and a
# block can end with one. Each frame waits for what the one above it gives.

def Specs.gives.if(hit: Bool, g: Bool, rest: Unit -> Bool) -> Bool:
  match hit:
    case True{}:
      g
    case False{}:
      rest(Unit{})

def Specs.gives(ts: List<&2, D.Spec>, +f: Nt.Fn) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{D.Spec{h, _, _, g}, rest}:
      Specs.gives.if(Nt.Fn.is_eq(h, f), g, u => Specs.gives(rest, f))

def Env.specs(E: D.Env) -> List<&2, D.Spec>:
  match E:
    case D.Env{_, ts}:
      ts

def Rt.or(t: Maybe<&2, Dr.Tpl>, said: Unit -> Bool) -> Bool:
  match t:
    case Some{_}:
      False{}
    case None{}:
      said(Unit{})

# what E says of the block f. The runtime's own blocks give a term
def Fn.said(f: Nt.Fn, said: Unit -> Bool) -> Bool:
  match f:
    case Nt.Fn.rt{u}:
      Rt.or(D.Rt.tpl(u), said)
    case _:
      said(Unit{})

# the frame f waits for a list
def Fn.waits(E: D.Env, f: Nt.Fn) -> Bool:
  D.Fit.waits(D.Fn.gets(E, f))

# a function and a thunk give a term
def Tpl.gives(t: Maybe<&2, Dr.Tpl>, said: Unit -> Bool) -> Bool:
  match t:
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}}:
      False{}
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}}:
      False{}
    case _:
      said(Unit{})

# the block f ends with a list
def Fn.gives(+E: D.Env, +f: Nt.Fn) -> Bool:
  Tpl.gives(D.Spec.at(E, f), z => Fn.said(f, y => Specs.gives(Env.specs(E), f)))

# the frames fs take a list (g), or a term; and so do those of K that they are
def Stack.takes(+E: D.Env, fs: List<&2, Fl.Frame>, +g: Bool) -> Bool:
  match fs:
    case Nil{}:
      Bool.not(g)
    case Con{Fl.Frame{+f, +vs}, +rest}:
      Bool.and(Cd.Bool.is_eq(Fn.waits(E, f), g), Bool.and(Cd.Bool.is_eq(D.Tops.waits(D.Stack.den(E, Con{Fl.Frame{f, vs}, rest})), g), Stack.takes(E, rest, Fn.gives(E, f))))

# fs are the frames kf of K, and they take a list (g) or a term
def Below(-E: D.Env, -g: Bool, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>) -> Data:
  R.P2({D.Stack.den(E, fs) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>}, R.True(Stack.takes(E, fs, g)))

# what the first of the frames fs waits for
def Stack.top(E: D.Env, fs: List<&2, Fl.Frame>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Fl.Frame{f, _}, _}:
      Fn.waits(E, f)

# fs are frames that K had, whatever they take
def Stands(-x: R.Cx, -fs: List<&2, Fl.Frame>) -> Data:
  Sigma<&2, &2, List<&2, Cd.Frame>, kf => R.P2(Below(R.Cx.env(x), Stack.top(R.Cx.env(x), fs), fs, kf), R.Made(x, kf))>

# K is stuck, and the frames fs of the program are right
def Halts(-x: R.Cx, -fs: List<&2, Fl.Frame>) -> Data:
  R.P2(R.Stuck(x), Stands(x, fs))

# Starts
# ------

# after n steps, K is where a block of the template t starts with the values env on the
# frames kf; and K held what the block needs, and what it gets (R.Place). l: what it gets
def Place(-l: D.Fit, -t: Dr.Tpl, -x: R.Cx, -n: Nat, -env: Fl.Val, -kf: List<&2, Cd.Frame>) -> Data:
  R.P3(R.At(x, n, D.Tpl.pos.if(l, t, R.Cx.env(x), env, kf)), R.Held(x, n, 4n, D.Tpl.words(t, R.Cx.env(x), env, kf)),
    Sigma<&2, &2, Cd.Val, ys => R.P2(R.Is(D.Val.den(R.Cx.env(x), env), ys), R.Held(x, n, 5n, R.Gives(ys, kf)))>)

# K has the arguments of a call in one list, and held it: the plain code makes this list
# again from the values that the block of the calls gets. A function that has such a list
# gets one argument more, and K held the longer list too
def Called(w: Fl.Way, f: Nt.Fn, -x: R.Cx, -n: Nat) -> Data:
  match w f:
    case Fl.Way.run{} Nt.Fn.def{Nt.Side.call{}, _, 0n}:
      R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n)))
    case Fl.Way.fun{_} _:
      R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n)))
    case _ _:
      Unit

# the block f, of the template t, starts with the values env on the frames fs, and K is
# there after n steps
def Begins(-f: Nt.Fn, -t: Dr.Tpl, -x: R.Cx, -n: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>) -> Data:
  R.P4({D.Spec.at(R.Cx.env(x), f) == Some{t} : Maybe<&2, Dr.Tpl>}, Below(R.Cx.env(x), Fn.gives(R.Cx.env(x), f), fs, kf),
    Place(D.Fn.gets(R.Cx.env(x), f), t, x, n, env, kf), Called(R.Tpl.way(t), f, x, n))

# Ranks
# -----
#
# Blocks can start one after the other at the same place of K: the function that a def
# is, the block of its calls, the block of its code, and the plain version of that one.
# Each has a smaller rank than the one before, so there are only a few.

def Way.rank(w: Fl.Way) -> Nat:
  match w:
    case Fl.Way.fun{_}:
      4n
    case _:
      0n

# the first block of the calls of a def
def Fn.rank(f: Nt.Fn) -> Nat:
  match f:
    case Nt.Fn.def{Nt.Side.call{}, _, 0n}:
      2n
    case _:
      0n

def Slow.rank(sl: Bool) -> Nat:
  match sl:
    case True{}:
      0n
    case False{}:
      1n

# that of the block f, which has the template t
def Rank.of(f: Nt.Fn, t: Dr.Tpl) -> Nat:
  match t:
    case Dr.Tpl{w, _, _, sl}:
      Nat.add(Way.rank(w), Nat.add(Fn.rank(f), Slow.rank(sl)))

# a block of the rank r where K is after m steps comes later than one of the rank q where
# K is after n steps
def Later(+n: Nat, +m: Nat, q: Nat, r: Nat) -> Bool:
  Bool.or(Nat.is_lt(n, m), Bool.and(Nat.is_eq(n, m), Nat.is_lt(r, q)))

# Ends
# ----
#
# The last instruction of a block hands its values on: to the frames, to a function, or to
# another block. It is right when K hands on the same.

# K is at p after more than n steps, and held w words but for c
def Gets(-x: R.Cx, -n: Nat, -p: Cd.Step, -c: Nat, -w: Nat) -> Data:
  Sigma<&2, &2, Nat, m => R.P3(R.True(Nat.is_lt(n, m)), {R.Cx.at(x, m) == p : Cd.Step}, R.Held(x, m, c, w))>

# the value of the atom a is u in K, and no list
def Term(-x: R.Cx, -env: Fl.Val, -a: Fl.Atom, -u: Cd.Val) -> Data:
  R.Atom.term(R.Cx.env(x), env, a, u)

# the block g gets the values env in the way w; it comes later than a block of the rank q
# that started after n steps
def Enters(-g: Nt.Fn, -w: Fl.Way, -x: R.Cx, -n: Nat, -q: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Data:
  Sigma<&2, &2, Dr.Tpl, t => Sigma<&2, &2, Nat, m => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
    R.P3({R.Tpl.way(t) == w : Fl.Way}, R.True(Later(n, m, q, Rank.of(g, t))), Begins(g, t, x, m, env, fs, kf))>>>

# K gives the value v to the frames fs too: a list with a value (g), or a term
def Rets(-x: R.Cx, -n: Nat, -v: Fl.Val, -fs: List<&2, Fl.Frame>) -> Data:
  Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, List<&2, Cd.Frame>, kf => Sigma<&2, &2, Bool, g =>
    R.P4(R.Is(D.Val.den(R.Cx.env(x), v), u), R.True(D.Val.fits(D.Fit.sort(g), u)), Below(R.Cx.env(x), g, fs, kf), Gets(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf)))>>>

# K does something else, but the block of the first frame starts right with v
def Pops(fs: List<&2, Fl.Frame>, -x: R.Cx, -n: Nat, -q: Nat, -v: Fl.Val) -> Data:
  match fs:
    case Con{Fl.Frame{g, vs}, rest}:
      Enters(g, Fl.Way.frame{}, x, n, q, Fl.Val.con{v, vs}, rest)
    case Nil{}:
      Empty

# a block that started after n steps, and has the rank q, comes to its end in the state e
def End.right(e: Fl.State, -x: R.Cx, -n: Nat, -q: Nat) -> Data:
  match e:
    case Fl.State{c, +env, +fs}:
      match c:
        case Fl.Code.ret{a}:
          Sigma<&2, &2, Fl.Val, v => R.P2({Fl.Atom.val(env, a) == Some{v} : Maybe<&2, Fl.Val>}, Alt(Rets(x, n, v, fs), Pops(fs, x, n, q, v)))>
        case Fl.Code.eval{a}:
          Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
            R.P3(Term(x, env, a, u), Below(R.Cx.env(x), False{}, fs, kf), Gets(x, n, Cd.Step.eval(u, kf), 0n, R.Hands(u, kf)))>>
        case Fl.Code.app{d, f, a}:
          Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
            R.P5(Term(x, env, f, u), Term(x, env, a, v), Below(R.Cx.env(x), False{}, fs, kf),
              Gets(x, n, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))), R.Had(x, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), kf))>>>
        case Fl.Code.apply{t, f, a}:
          Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
            R.P6(Term(x, env, f, u), R.Atom.is(R.Cx.env(x), env, a, v), R.True(Ks.Val.are_terms(v)), Below(R.Cx.env(x), False{}, fs, kf),
              Gets(x, n, Cd.Step.apply(R.Cx.defs(x), t, u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))), R.Made(x, kf))>>>
        case Fl.Code.min{a, b}:
          Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
            R.P5(Term(x, env, a, u), Term(x, env, b, v), Below(R.Cx.env(x), False{}, fs, kf),
              Gets(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))), R.Made(x, kf))>>>
        case Fl.Code.jump{g, as}:
          Sigma<&2, &2, Fl.Val, vs => R.P2({Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, Enters(g, Fl.Way.run{}, x, n, q, vs, fs))>
        # an instruction that is stuck, where K is stuck too
        case c0:
          R.P2({Fl.State.step(Nil{}, Fl.State{c0, env, fs}) == Fl.Step.stuck{} : Fl.Step}, Halts(x, fs))

# Blocks
# ------

# the frame of a def that waits for the list of its arguments, while the runtime joins it
def Frames.join(fs: List<&2, Fl.Frame>) -> Bool:
  match fs:
    case Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, _, 3n}, Fl.Val.nil{}}, _}:
      True{}
    case _:
      False{}

# the instruction of s does not leave the block. The runtime's blocks that join a list belong to the block that jumps there
def State.stays(s: Fl.State) -> Bool:
  match s:
    case Fl.State{c, _, fs}:
      match c:
        case Fl.Code.ret{_}:
          Frames.join(fs)
        case Fl.Code.jump{+f, _}:
          Bool.or(Nt.Fn.is_eq(f, Fl.Rt.spill()), Nt.Fn.is_eq(f, Fl.Rt.unspill()))
        case Fl.Code.eval{_}:
          False{}
        case Fl.Code.app{_, _, _}:
          False{}
        case Fl.Code.apply{_, _, _}:
          False{}
        case Fl.Code.min{_, _}:
          False{}
        case Fl.Code.stuck{}:
          False{}
        case _:
          True{}

# the first j steps from r do not leave the block
def Inner(j: Nat, +bs: List<&2, Fl.Block>, r: Fl.Step) -> Bool:
  match j r:
    case 1n+i Fl.Step.next{+s}:
      Bool.and(State.stays(s), Inner(i, bs, Fl.State.step(bs, s)))
    case _ _:
      True{}

# from the state s on, the program p comes to the end of a block that started after n
# steps and has the rank q. On the way it holds at most 8 words more than K did
def Runs(-p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, -s: Fl.State) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Fl.State, e =>
    R.P3({Fl.State.run(j, Fs.Prog.blocks(p), Fl.Step.next{s}) == Fl.Step.next{e} : Fl.Step},
      R.P2(R.Ever(x, Fs.Run.words(j, Fs.Prog.blocks(p), Fl.Step.next{s})), R.True(Inner(j, Fs.Prog.blocks(p), Fl.Step.next{s}))), End.right(e, x, n, q))>>

# the block f of the program p, with the template t and the code c, does what K does. E:
# the templates of all blocks
def Block.right(-p: Fs.Prog, -E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, -c: Fl.Code) -> Type:
  @+x: R.Cx -> @+n: Nat -> @+env: Fl.Val -> @+fs: List<&2, Fl.Frame> -> @+kf: List<&2, Cd.Frame> ->
    @e: {R.Cx.env(x) == E : D.Env} -> @+b: Begins(f, t, x, n, env, fs, kf) -> @+r: Real(x) -> Runs(p, x, n, Rank.of(f, t), Fl.State{c, env, fs})
