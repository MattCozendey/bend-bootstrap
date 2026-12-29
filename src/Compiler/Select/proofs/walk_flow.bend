# selection: Flow in an array
# ===========================
#
# What Flow does with the blocks of a function of arrays, all levels of the array together: it
# gets to a return of the value that this function gives.

import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/arr_tree.bend as At
import ./walk_val.bend as W
import ../../../Shared/proofs/u32.bend as U321

# Steps
# -----

def end.done(b: Nat, +bs: List<&2, Fl.Block>, +v: Fl.Val) -> {Fl.Step.done{v} == Fl.State.run(b, bs, Fl.Step.done{v}) : Fl.Step}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def end.stuck(b: Nat, +bs: List<&2, Fl.Block>) -> {Fl.Step.stuck{} == Fl.State.run(b, bs, Fl.Step.stuck{}) : Fl.Step}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def end.wrong(b: Nat, +bs: List<&2, Fl.Block>) -> {Fl.Step.wrong{} == Fl.State.run(b, bs, Fl.Step.wrong{}) : Fl.Step}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run.add(a: Nat, +b: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step) -> {Fl.State.run(Nat.add(a, b), bs, s) == Fl.State.run(b, bs, Fl.State.run(a, bs, s)) : Fl.Step}:
  match a s:
    case 0n +s0:
      {==}
    case 1n+(+p) Fl.Step.next{+t}:
      run.add(p, b, bs, Fl.State.step(bs, t))
    case 1n+(+p) Fl.Step.done{+v}:
      end.done(b, bs, v)
    case 1n+(+p) Fl.Step.stuck{}:
      end.stuck(b, bs)
    case 1n+(+p) Fl.Step.wrong{}:
      end.wrong(b, bs)

# Flow gets from t to a return of v to the frames fs
def Reach(+bs: List<&2, Fl.Block>, +t: Fl.Step, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Data:
  Sigma<&2, &2, Nat, +m => Sigma<&2, &2, Fl.Val, +e => Sigma<&2, &2, Fl.Atom, +a => K.P2({Fl.State.run(m, bs, t) == Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, fs}} : Fl.Step}, {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>})>>>

def reach.run(+j: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +u: Fl.Step, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +e: {Fl.State.run(j, bs, t) == u : Fl.Step}, r: Reach(bs, u, v, fs)) -> Reach(bs, t, v, fs):
  match r:
    case Tuple{+m, Tuple{+x, Tuple{+a, Tuple{+g, at}}}}:
      (Nat.add(j, m), (x, (a, (Equal.trans(Fl.Step, Fl.State.run(Nat.add(j, m), bs, t), Fl.State.run(m, bs, Fl.State.run(j, bs, t)), Fl.Step.next{Fl.State{Fl.Code.ret{a}, x, fs}}, run.add(j, m, bs, t),
        (%Equal.sym(Fl.Step, Fl.State.run(j, bs, t), u, e) : {Fl.State.run(m, bs, _) == Fl.Step.next{Fl.State{Fl.Code.ret{a}, x, fs}} : Fl.Step}; g)), at))))

def reach.back(+bs: List<&2, Fl.Block>, +t: Fl.Step, +v: Fl.Val, +w: Fl.Val, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, r: Reach(bs, t, v, Con{f, fs}),
  back: @+e: Fl.Val -> @+a: Fl.Atom -> @+at: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>} -> Reach(bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{f, fs}}}, w, fs)) -> Reach(bs, t, w, fs):
  match r:
    case Tuple{+m, Tuple{+x, Tuple{+a, Tuple{+g, +at}}}}:
      reach.run(m, bs, t, Fl.Step.next{Fl.State{Fl.Code.ret{a}, x, Con{f, fs}}}, w, fs, g, back(x, a, at))

# one step
def step.of(+bs: List<&2, Fl.Block>, +s: Fl.State, +m: Nat, fine: W.T(Fl.State.is_fine(s))) -> {Fl.State.run(1n+m, bs, Fl.Step.next{s}) == Fl.State.run(m, bs, Fl.State.step.of(bs, s)) : Fl.Step}:
  %Equal.sym(Bool, Fl.State.is_fine(s), True{}, fine) : {Fl.State.run(m, bs, Fl.State.step.if(_, bs, s)) == Fl.State.run(m, bs, Fl.State.step.of(bs, s)) : Fl.Step}
  {==}

# a return of v to a frame of the block b
def ret.enter(+bs: List<&2, Fl.Block>, +e: Fl.Val, +a: Fl.Atom, +v: Fl.Val, +l: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +b: Fl.Block, +at: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}, +find: {Fl.Block.find(bs, l) == Some{b} : Maybe<&2, Fl.Block>}) ->
  {Fl.State.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, vs}, fs}}}) == Fl.Step.enter(Some{b}, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs) : Fl.Step}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{v}, at) : {Fl.Step.with(_, w => Fl.Step.ret(bs, w, Con{Fl.Frame{l, vs}, fs})) == Fl.Step.enter(Some{b}, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs) : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, l), Some{b}, find) : {Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs) == Fl.Step.enter(Some{b}, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs) : Fl.Step}
  {==}

def C1(+a: Fl.Val, h: W.T(Fl.Val.is_term(a))) -> W.T(Fl.Val.is_term(a) && True{}):
  K.and.i(Fl.Val.is_term(a), True{}, h, {==})

def C2(+a: Fl.Val, +b: Fl.Val, h: W.T(Fl.Val.is_term(a)), g: W.T(Fl.Val.is_term(b))) -> W.T(Bool.and(Fl.Val.is_term(a), Bool.and(Fl.Val.is_term(b), True{}))):
  K.and.i(Fl.Val.is_term(a), Bool.and(Fl.Val.is_term(b), True{}), h, C1(b, g))

# The frames of a walk
# --------------------

def E1(+a: Fl.Val, rest: Fl.Val) -> Fl.Val:
  Fl.Val.con{a, rest}

def Halves(lo: Bool, x: Fl.Val, y: Fl.Val) -> Fl.Val:
  match lo:
    case True{}:
      W.Node(x, y)
    case False{}:
      W.Node(y, x)

# the frame of the half x (the first one when lo) makes the array again
def back.runs(lo: Bool, +bs: List<&2, Fl.Block>, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tx: W.T(Fl.Val.is_term(x)), +ty2: W.T(Fl.Val.is_term(y)), +te: W.T(Fl.Val.is_term(el))) ->
  {Fl.State.run(4n, bs, Fl.Step.next{Fl.State{Sl.Code.back(lo), E1(W.Both(x, el), E1(y, E1(ty, Fl.Val.nil{}))), fs}}) ==
    Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(7n)}, E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Halves(lo, x, y), E1(W.Both(Halves(lo, x, y), el), Fl.Val.nil{})))))))), fs}} : Fl.Step}:
  match lo:
    case True{}:
      +e = E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, Fl.Val.nil{}))))))
      %Equal.sym(Fl.Step, Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), Sl.Loc.halves(True{}, 4n, 1n)}, Sl.Code.both(6n, Sl.Loc(5n), 7n)}, e, fs}}), Fl.State.run(1n, bs, Fl.State.step.of(bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), Sl.Loc.halves(True{}, 4n, 1n)}, Sl.Code.both(6n, Sl.Loc(5n), 7n)}, e, fs})),
        step.of(bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), Sl.Loc.halves(True{}, 4n, 1n)}, Sl.Code.both(6n, Sl.Loc(5n), 7n)}, e, fs}, 1n, C2(x, y, tx, ty2))) :
        {_ == Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(7n)}, E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Halves(True{}, x, y), E1(W.Both(Halves(True{}, x, y), el), Fl.Val.nil{})))))))), fs}} : Fl.Step}
      step.of(bs, Fl.State{Sl.Code.both(6n, Sl.Loc(5n), 7n), Fl.Val.snoc(e, W.Node(x, y)), fs}, 0n, C1(el, te))
    case False{}:
      +e = E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, Fl.Val.nil{}))))))
      %Equal.sym(Fl.Step, Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), Sl.Loc.halves(False{}, 4n, 1n)}, Sl.Code.both(6n, Sl.Loc(5n), 7n)}, e, fs}}), Fl.State.run(1n, bs, Fl.State.step.of(bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), Sl.Loc.halves(False{}, 4n, 1n)}, Sl.Code.both(6n, Sl.Loc(5n), 7n)}, e, fs})),
        step.of(bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), Sl.Loc.halves(False{}, 4n, 1n)}, Sl.Code.both(6n, Sl.Loc(5n), 7n)}, e, fs}, 1n, C2(y, x, ty2, tx))) :
        {_ == Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(7n)}, E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Halves(False{}, x, y), E1(W.Both(Halves(False{}, x, y), el), Fl.Val.nil{})))))))), fs}} : Fl.Step}
      step.of(bs, Fl.State{Sl.Code.both(6n, Sl.Loc(5n), 7n), Fl.Val.snoc(e, W.Node(y, x)), fs}, 0n, C1(el, te))

# Down the array
# --------------

def Is.at(+bs: List<&2, Fl.Block>, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code) -> Data:
  {Fl.Block.find(bs, f) == Some{Fl.Block{f, w, n, c}} : Maybe<&2, Fl.Block>}

def pick.val(c: Bool, +e: Fl.Val) -> {Fl.Atom.val(e, Fl.Pick.atom(c, Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))) == Some{Fl.Val.bool(c)} : Maybe<&2, Fl.Val>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def get.low(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: U32, +i: U32, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r))) ->
  {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{i}, E1(Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n)))), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}:
  +e = E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(Fl.Val.bool(True{}), E1(W.Node(x, y), E1(x, E1(y, E1(Fl.Val.bool(True{}), E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.shr(U32.shr(n))}, Fl.Val.nil{})))))))))))
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, Fl.Pick.atom(U32.is_lt(i, U32.shr(U32.shr(n))), Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))), Some{Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n))))}, pick.val(U32.is_lt(i, U32.shr(U32.shr(n))), e)) :
    {Fl.State.run(2n, bs, Fl.Step.with(_, v => Fl.Step.next{Fl.State{Fl.Code.push{l, [Sl.Loc(7n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(6n), Sl.Loc(9n), Sl.Loc(3n), Sl.Loc(11n)]}}, Fl.Val.snoc(e, v), fs}})) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{i}, E1(Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n)))), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)}}, find) :
    {Fl.Step.enter(_, Fl.Way.run{}, E1(ty, E1(x, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{i}, E1(Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n)))), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{i}, E1(Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n)))), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  {==}

def get.high(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: U32, +i: U32, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r))) ->
  {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}:
  +e = E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(Fl.Val.bool(False{}), E1(W.Node(x, y), E1(x, E1(y, E1(Fl.Val.bool(False{}), E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(Fl.Val.u32{U32.shr(U32.shr(n))}, Fl.Val.nil{}))))))))))))
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, Fl.Pick.atom(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))), Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))), Some{Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))}, pick.val(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))), e)) :
    {Fl.State.run(2n, bs, Fl.Step.with(_, v => Fl.Step.next{Fl.State{Fl.Code.push{r, [Sl.Loc(6n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(7n), Sl.Loc(9n), Sl.Loc(10n), Sl.Loc(12n)]}}, Fl.Val.snoc(e, v), fs}})) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)}}, find) :
    {Fl.Step.enter(_, Fl.Way.run{}, E1(ty, E1(y, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  {==}

def set.low(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: U32, +i: U32, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r))) ->
  {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n)))), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}:
  +e = E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(True{}), E1(W.Node(x, y), E1(x, E1(y, E1(Fl.Val.bool(True{}), E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.shr(U32.shr(n))}, Fl.Val.nil{}))))))))))))
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, Fl.Pick.atom(U32.is_lt(i, U32.shr(U32.shr(n))), Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))), Some{Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n))))}, pick.val(U32.is_lt(i, U32.shr(U32.shr(n))), e)) :
    {Fl.State.run(2n, bs, Fl.Step.with(_, v => Fl.Step.next{Fl.State{Fl.Code.push{l, [Sl.Loc(8n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(7n), Sl.Loc(10n), Sl.Loc(3n), Sl.Loc(4n), Sl.Loc(12n)]}}, Fl.Val.snoc(e, v), fs}})) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n)))), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)}}, find) :
    {Fl.Step.enter(_, Fl.Way.run{}, E1(ty, E1(x, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n)))), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n)))), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  {==}

def set.high(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: U32, +i: U32, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r))) ->
  {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(v, E1(Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}:
  +e = E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(False{}), E1(W.Node(x, y), E1(x, E1(y, E1(Fl.Val.bool(False{}), E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(Fl.Val.u32{U32.shr(U32.shr(n))}, Fl.Val.nil{})))))))))))))
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, Fl.Pick.atom(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))), Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))), Some{Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))}, pick.val(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))), e)) :
    {Fl.State.run(2n, bs, Fl.Step.with(_, v => Fl.Step.next{Fl.State{Fl.Code.push{r, [Sl.Loc(7n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(8n), Sl.Loc(10n), Sl.Loc(11n), Sl.Loc(4n), Sl.Loc(13n)]}}, Fl.Val.snoc(e, v), fs}})) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(v, E1(Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)}}, find) :
    {Fl.Step.enter(_, Fl.Way.run{}, E1(ty, E1(y, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(v, E1(Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(v, E1(Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  {==}

# Leaves
# ------

def data.step(+bs: List<&2, Fl.Block>, +a: Fl.Val, +s: Fl.State, h: W.T(Fl.Val.is_data(a))) -> {Fl.Step.if(Fl.Val.is_data(a), s) == Fl.Step.next{s} : Fl.Step}:
  %Equal.sym(Bool, Fl.Val.is_data(a), True{}, h) : {Fl.Step.if(_, s) == Fl.Step.next{s} : Fl.Step}
  {==}

def chain(+bs: List<&2, Fl.Block>, +s: Fl.State, +u: Fl.State, +m: Nat, fine: W.T(Fl.State.is_fine(s)), e: {Fl.State.step.of(bs, s) == Fl.Step.next{u} : Fl.Step}) -> {Fl.State.run(1n+m, bs, Fl.Step.next{s}) == Fl.State.run(m, bs, Fl.Step.next{u}) : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(1n+m, bs, Fl.Step.next{s}), Fl.State.run(m, bs, Fl.State.step.of(bs, s)), Fl.State.run(m, bs, Fl.Step.next{u}), step.of(bs, s, m, fine),
    Equal.cong(Fl.Step, Fl.Step, t => Fl.State.run(m, bs, t), Fl.State.step.of(bs, s), Fl.Step.next{u}, e))

def get.leaf(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +el: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, +te: W.T(Fl.Val.is_term(el)), +de: W.T(Fl.Val.is_data(el))) ->
  Reach(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}, W.Both(W.Leaf(el), el), fs):
  (4n, (E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(z, E1(W.Leaf(el), E1(el, E1(W.Both(W.Leaf(el), el), Fl.Val.nil{})))))))), (Sl.Loc(7n), (Equal.trans(Fl.Step, Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Fl.Code.data{Sl.Loc(6n), Sl.Code.both(5n, Sl.Loc(6n), 7n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{}))))))), fs}}), Fl.State.run(1n, bs, Fl.Step.next{Fl.State{Sl.Code.both(5n, Sl.Loc(6n), 7n), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{}))))))), fs}}), Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(7n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(z, E1(W.Leaf(el), E1(el, E1(W.Both(W.Leaf(el), el), Fl.Val.nil{})))))))), fs}},
    chain(bs, Fl.State{Fl.Code.data{Sl.Loc(6n), Sl.Code.both(5n, Sl.Loc(6n), 7n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{}))))))), fs}, Fl.State{Sl.Code.both(5n, Sl.Loc(6n), 7n), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{}))))))), fs}, 1n, te, data.step(bs, el, Fl.State{Sl.Code.both(5n, Sl.Loc(6n), 7n), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{}))))))), fs}, de)),
    chain(bs, Fl.State{Sl.Code.both(5n, Sl.Loc(6n), 7n), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{}))))))), fs}, Fl.State{Fl.Code.ret{Sl.Loc(7n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(z, E1(W.Leaf(el), E1(el, E1(W.Both(W.Leaf(el), el), Fl.Val.nil{})))))))), fs}, 0n, C1(el, te), {==})), {==}))))

def set.leaf(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +el: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, +te: W.T(Fl.Val.is_term(el)), +tv: W.T(Fl.Val.is_term(v))) ->
  Reach(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}, W.Both(W.Leaf(v), el), fs):
  (4n, (E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, E1(W.Leaf(v), E1(W.Both(W.Leaf(v), el), Fl.Val.nil{})))))))))), (Sl.Loc(9n), (Equal.trans(Fl.Step, Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(4n)]}, Sl.Code.both(8n, Sl.Loc(7n), 9n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{})))))))), fs}}), Fl.State.run(1n, bs, Fl.Step.next{Fl.State{Sl.Code.both(8n, Sl.Loc(7n), 9n), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, E1(W.Leaf(v), Fl.Val.nil{}))))))))), fs}}), Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(9n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, E1(W.Leaf(v), E1(W.Both(W.Leaf(v), el), Fl.Val.nil{})))))))))), fs}},
    chain(bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(4n)]}, Sl.Code.both(8n, Sl.Loc(7n), 9n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{})))))))), fs}, Fl.State{Sl.Code.both(8n, Sl.Loc(7n), 9n), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, E1(W.Leaf(v), Fl.Val.nil{}))))))))), fs}, 1n, C1(v, tv), {==}),
    chain(bs, Fl.State{Sl.Code.both(8n, Sl.Loc(7n), 9n), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, E1(W.Leaf(v), Fl.Val.nil{}))))))))), fs}, Fl.State{Fl.Code.ret{Sl.Loc(9n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, E1(W.Leaf(v), E1(W.Both(W.Leaf(v), el), Fl.Val.nil{})))))))))), fs}, 0n, C1(el, te), {==})), {==}))))

# a value to put that is no value of a term is wrong
def set.leaf.wrong(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +el: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, +tv: {Fl.Val.is_term(v) == False{} : Bool}) ->
  {Fl.State.run(3n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}) == Fl.Step.wrong{} : Fl.Step}:
  %Equal.sym(Bool, Fl.Val.is_term(v), False{}, tv) : {Fl.State.step.if(_ && True{}, bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(4n)]}, Sl.Code.both(8n, Sl.Loc(7n), 9n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{})))))))), fs}) == Fl.Step.wrong{} : Fl.Step}
  {==}

# Numbers
# -------

# the numbers of a half
def num.half(+p: Nat, +n: Nat, +e: {n == W.Size(1n+p) : Nat}, +f: W.Fits(W.Size(1n+p))) -> {U32.shr(U.U(n)) == U.U(W.Size(p)) : U32}:
  %Equal.sym(Nat, n, W.Size(1n+p), e) : {U32.shr(U.U(_)) == U.U(W.Size(p)) : U32}
  W.shr.size(p, f)

def Half(+n: Nat) -> Nat:
  Q.half(n)

def is.low(+i: Nat, +k: Nat) -> Bool:
  Nat.is_lt(i, Half(W.Size(k)))

def low.lt(+i: Nat, +p: Nat, +fi: W.Fits(i), +f: W.Fits(W.Size(p))) -> {U32.is_lt(U.U(i), U32.shr(U.U(W.Size(p)))) == is.low(i, p) : Bool}:
  %Equal.sym(U32, U32.shr(U.U(W.Size(p))), U.U(Half(W.Size(p))), U321.shr.half(W.Size(p), f)) : {U32.is_lt(U.U(i), _) == is.low(i, p) : Bool}
  U321.lt.nat(i, Half(W.Size(p)), fi, N.fits.le(32n, Half(W.Size(p)), W.Size(p), Q.half.le(W.Size(p)), f))

def get.low.n(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +p: Nat, +i: Nat, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +f: W.Fits(W.Size(1n+p)), +fp: W.Fits(W.Size(p)), +fi: W.Fits(i)) ->
  {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U.U(W.Size(p))}, E1(Fl.Val.u32{U.U(i)}, E1(Fl.Val.bool(is.low(i, p)), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}:
  +one = W.shr.size(p, f)
  %low.lt(i, p, fi, fp) : {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U.U(W.Size(p))}, E1(Fl.Val.u32{U.U(i)}, E1(Fl.Val.bool(_), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %one : {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{_}, E1(Fl.Val.u32{U.U(i)}, E1(Fl.Val.bool(U32.is_lt(U.U(i), U32.shr(_))), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  get.low(bs, h, l, r, x, y, ty, U.U(W.Size(1n+p)), U.U(i), fs, find)

def get.high.n(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +p: Nat, +i: Nat, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +f: W.Fits(W.Size(1n+p)), +fp: W.Fits(W.Size(p)), +fi: W.Fits(i), +le: W.T(Nat.is_le(W.Size(p), i)), +fj: W.Fits(Nat.sub(i, W.Size(p)))) ->
  {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U.U(W.Size(p))}, E1(Fl.Val.u32{U.U(Nat.sub(i, W.Size(p)))}, E1(Fl.Val.bool(is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}:
  +one = W.shr.size(p, f)
  %low.lt(Nat.sub(i, W.Size(p)), p, fj, fp) : {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U.U(W.Size(p))}, E1(Fl.Val.u32{U.U(Nat.sub(i, W.Size(p)))}, E1(Fl.Val.bool(_), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %U.sub(i, W.Size(p), le) : {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U.U(W.Size(p))}, E1(Fl.Val.u32{_}, E1(Fl.Val.bool(U32.is_lt(_, U32.shr(U.U(W.Size(p))))), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %one : {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{_}, E1(Fl.Val.u32{U32.sub(U.U(i), _)}, E1(Fl.Val.bool(U32.is_lt(U32.sub(U.U(i), _), U32.shr(_))), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  get.high(bs, h, l, r, x, y, ty, U.U(W.Size(1n+p)), U.U(i), fs, find)

def set.low.n(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +p: Nat, +i: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +f: W.Fits(W.Size(1n+p)), +fp: W.Fits(W.Size(p)), +fi: W.Fits(i)) ->
  {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U.U(W.Size(p))}, E1(Fl.Val.u32{U.U(i)}, E1(v, E1(Fl.Val.bool(is.low(i, p)), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}:
  +one = W.shr.size(p, f)
  %low.lt(i, p, fi, fp) : {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U.U(W.Size(p))}, E1(Fl.Val.u32{U.U(i)}, E1(v, E1(Fl.Val.bool(_), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %one : {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{_}, E1(Fl.Val.u32{U.U(i)}, E1(v, E1(Fl.Val.bool(U32.is_lt(U.U(i), U32.shr(_))), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  set.low(bs, h, l, r, x, y, ty, U.U(W.Size(1n+p)), U.U(i), v, fs, find)

def set.high.n(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +p: Nat, +i: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +f: W.Fits(W.Size(1n+p)), +fp: W.Fits(W.Size(p)), +fi: W.Fits(i), +le: W.T(Nat.is_le(W.Size(p), i)), +fj: W.Fits(Nat.sub(i, W.Size(p)))) ->
  {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U.U(W.Size(p))}, E1(Fl.Val.u32{U.U(Nat.sub(i, W.Size(p)))}, E1(v, E1(Fl.Val.bool(is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}:
  +one = W.shr.size(p, f)
  %low.lt(Nat.sub(i, W.Size(p)), p, fj, fp) : {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U.U(W.Size(p))}, E1(Fl.Val.u32{U.U(Nat.sub(i, W.Size(p)))}, E1(v, E1(Fl.Val.bool(_), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %U.sub(i, W.Size(p), le) : {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{U.U(W.Size(p))}, E1(Fl.Val.u32{_}, E1(v, E1(Fl.Val.bool(U32.is_lt(_, U32.shr(U.U(W.Size(p))))), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  %one : {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(y, E1(Fl.Val.u32{_}, E1(Fl.Val.u32{U32.sub(U.U(i), _)}, E1(v, E1(Fl.Val.bool(U32.is_lt(U32.sub(U.U(i), _), U32.shr(_))), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(x, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  set.high(bs, h, l, r, x, y, ty, U.U(W.Size(1n+p)), U.U(i), v, fs, find)

# All levels
# ----------

def le.double(n: Nat) -> W.T(Nat.is_le(n, Nat.double(n))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.le.trans(1n+p, 1n+Nat.double(p), 2n+Nat.double(p), le.double(p), L.le.up(1n, 1n+Nat.double(p)))

def fits.half(+p: Nat, +f: W.Fits(W.Size(1n+p))) -> W.Fits(W.Size(p)):
  N.fits.le(32n, W.Size(p), W.Size(1n+p), le.double(W.Size(p)), f)

# i is less than n
def Lt(+i: Nat, +n: Nat) -> Data:
  W.T(Nat.is_le(1n+i, n))

def fits.lt(+i: Nat, +n: Nat, h: Lt(i, n), f: W.Fits(n)) -> W.Fits(i):
  N.fits.le(32n, i, n, K.le.trans(i, 1n+i, n, L.le.up(1n, i), h), f)

# the place in the second half
def rest.lt(+i: Nat, +n: Nat, +le: W.T(Nat.is_le(n, i)), h: Lt(i, Nat.double(n))) -> Lt(Nat.sub(i, n), n):
  +j = Nat.sub(i, n)
  +e = {K.le.sub(n, i, le) : {Nat.add(n, j) == i : Nat}}
  L.le.less(n, 1n+j, n, (%Equal.sym(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), K.add.succ(n, j)) : W.T(Nat.is_le(_, Nat.add(n, n))); %Equal.sym(Nat, Nat.add(n, j), i, e) : W.T(Nat.is_le(1n+_, Nat.add(n, n))); %At.double.add(n) : W.T(Nat.is_le(1n+i, _)); h))

def z.eq(+i: Nat, +p: Nat) -> {is.low(i, 1n+p) == Nat.is_lt(i, W.Size(p)) : Bool}:
  Equal.cong(Nat, Bool, x => Nat.is_lt(i, x), Half(W.Size(1n+p)), W.Size(p), W.half.double(W.Size(p)))

def at.if(b: Bool, +x: Fl.Val, +y: Fl.Val, a: K.P2(W.T(Fl.Val.is_term(x)), W.T(Fl.Val.is_data(x))), c: K.P2(W.T(Fl.Val.is_term(y)), W.T(Fl.Val.is_data(y)))) -> K.P2(W.T(Fl.Val.is_term(W.At.if(b, x, y))), W.T(Fl.Val.is_data(W.At.if(b, x, y)))):
  match b:
    case True{}:
      a
    case False{}:
      c

def at.term(k: Nat, t: Lf.Leaf<Fl.Val>, +i: Nat, +ist: W.T(W.Tr.is(k, t))) -> K.P2(W.T(Fl.Val.is_term(W.Tr.at(k, t, i))), W.T(Fl.Val.is_data(W.Tr.at(k, t, i)))):
  match k t:
    case 0n Lf.Leaf.one{+e}:
      (K.and.l(Fl.Val.is_term(e), Fl.Val.is_data(e), ist), K.and.r(Fl.Val.is_term(e), Fl.Val.is_data(e), ist))
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      at.if(Nat.is_lt(i, Nt.Flat.size(p)), W.Tr.at(p, x, i), W.Tr.at(p, y, Nat.sub(i, Nt.Flat.size(p))), at.term(p, x, i, K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist)), at.term(p, y, Nat.sub(i, Nt.Flat.size(p)), K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist)))
    case 0n Lf.Leaf.two{+x, +y}:
      K.ff(K.P2(W.T(Fl.Val.is_term(W.Tr.at(0n, Lf.Leaf.two{x, y}, i))), W.T(Fl.Val.is_data(W.Tr.at(0n, Lf.Leaf.two{x, y}, i)))), ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff(K.P2(W.T(Fl.Val.is_term(W.Tr.at(1n+p, Lf.Leaf.one{e}, i))), W.T(Fl.Val.is_data(W.Tr.at(1n+p, Lf.Leaf.one{e}, i)))), ist)

def term.of(+k: Nat, +t: Lf.Leaf<Fl.Val>, +i: Nat, +ist: W.T(W.Tr.is(k, t))) -> W.T(Fl.Val.is_term(W.Tr.at(k, t, i))):
  K.p2.fst(W.T(Fl.Val.is_term(W.Tr.at(k, t, i))), W.T(Fl.Val.is_data(W.Tr.at(k, t, i))), at.term(k, t, i, ist))

# a return of a half to its frame
def back.low(+bs: List<&2, Fl.Block>, +l: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tx: W.T(Fl.Val.is_term(x)), +ty2: W.T(Fl.Val.is_term(y)), +te: W.T(Fl.Val.is_term(el)), +find: Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +t: Fl.Step,
  r: Reach(bs, t, W.Both(x, el), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs})) -> Reach(bs, t, W.Both(Halves(True{}, x, y), el), fs):
  reach.back(bs, t, W.Both(x, el), W.Both(Halves(True{}, x, y), el), Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs, r, +e => +a => +at =>
    reach.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}}, Fl.Step.next{Fl.State{Sl.Code.back(True{}), E1(W.Both(x, el), E1(y, E1(ty, Fl.Val.nil{}))), fs}}, W.Both(Halves(True{}, x, y), el), fs,
      ret.enter(bs, e, a, W.Both(x, el), l, E1(y, E1(ty, Fl.Val.nil{})), fs, Fl.Block{l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})}, at, find),
      (4n, (E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Halves(True{}, x, y), E1(W.Both(Halves(True{}, x, y), el), Fl.Val.nil{})))))))), (Sl.Loc(7n), (back.runs(True{}, bs, x, y, el, ty, fs, tx, ty2, te), {==}))))))

# a return of a half to its frame
def back.high(+bs: List<&2, Fl.Block>, +l: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tx: W.T(Fl.Val.is_term(x)), +ty2: W.T(Fl.Val.is_term(y)), +te: W.T(Fl.Val.is_term(el)), +find: Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +t: Fl.Step,
  r: Reach(bs, t, W.Both(x, el), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs})) -> Reach(bs, t, W.Both(Halves(False{}, x, y), el), fs):
  reach.back(bs, t, W.Both(x, el), W.Both(Halves(False{}, x, y), el), Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs, r, +e => +a => +at =>
    reach.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}}, Fl.Step.next{Fl.State{Sl.Code.back(False{}), E1(W.Both(x, el), E1(y, E1(ty, Fl.Val.nil{}))), fs}}, W.Both(Halves(False{}, x, y), el), fs,
      ret.enter(bs, e, a, W.Both(x, el), l, E1(y, E1(ty, Fl.Val.nil{})), fs, Fl.Block{l, Fl.Way.frame{}, 3n, Sl.Code.back(False{})}, at, find),
      (4n, (E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Halves(False{}, x, y), E1(W.Both(Halves(False{}, x, y), el), Fl.Val.nil{})))))))), (Sl.Loc(7n), (back.runs(False{}, bs, x, y, el, ty, fs, tx, ty2, te), {==}))))))

def get.go(b: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +lt: Lt(i, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +ix: W.T(W.Tr.is(p, x)), +iy: W.T(W.Tr.is(p, y)), +find: Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +fl: Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})),
  +e: {Nat.is_lt(i, W.Size(p)) == b : Bool},
  low: Lt(i, W.Size(p)) -> Reach(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(x), E1(W.Num(W.Size(p)), E1(W.Num(i), E1(Fl.Val.bool(is.low(i, p)), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}, W.Both(W.Tr.val(x), W.Tr.at(p, x, i)), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}),
  high: Lt(Nat.sub(i, W.Size(p)), W.Size(p)) -> Reach(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(y), E1(W.Num(W.Size(p)), E1(W.Num(Nat.sub(i, W.Size(p))), E1(Fl.Val.bool(is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}}}, W.Both(W.Tr.val(y), W.Tr.at(p, y, Nat.sub(i, W.Size(p)))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs})) ->
  Reach(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(b), Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.At.if(b, W.Tr.at(p, x, i), W.Tr.at(p, y, Nat.sub(i, W.Size(p))))), fs):
  match b:
    case True{}:
      +l1 = {K.lt.le(i, W.Size(p), e) : Lt(i, W.Size(p))}
      reach.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(x), E1(W.Num(W.Size(p)), E1(W.Num(i), E1(Fl.Val.bool(is.low(i, p)), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.At.if(True{}, W.Tr.at(p, x, i), W.Tr.at(p, y, Nat.sub(i, W.Size(p))))), fs,
        get.low.n(bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, p, i, fs, find, f, fits.half(p, f), fits.lt(i, W.Size(1n+p), lt, f)),
        back.low(bs, l, W.Tr.val(x), W.Tr.val(y), W.Tr.at(p, x, i), ty, fs, W.val.term(x), W.val.term(y), term.of(p, x, i, ix), fl, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(x), E1(W.Num(W.Size(p)), E1(W.Num(i), E1(Fl.Val.bool(is.low(i, p)), Fl.Val.nil{}))))), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}, low(l1)))
    case False{}:
      +l2 = {K.lt.not(i, W.Size(p), e) : W.T(Nat.is_le(W.Size(p), i))}
      +l3 = {rest.lt(i, W.Size(p), l2, lt) : Lt(Nat.sub(i, W.Size(p)), W.Size(p))}
      reach.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(y), E1(W.Num(W.Size(p)), E1(W.Num(Nat.sub(i, W.Size(p))), E1(Fl.Val.bool(is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.At.if(False{}, W.Tr.at(p, x, i), W.Tr.at(p, y, Nat.sub(i, W.Size(p))))), fs,
        get.high.n(bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, p, i, fs, find, f, fits.half(p, f), fits.lt(i, W.Size(1n+p), lt, f), l2, fits.lt(Nat.sub(i, W.Size(p)), W.Size(p), l3, fits.half(p, f))),
        back.high(bs, r, W.Tr.val(y), W.Tr.val(x), W.Tr.at(p, y, Nat.sub(i, W.Size(p))), ty, fs, W.val.term(y), W.val.term(x), term.of(p, y, Nat.sub(i, W.Size(p)), iy), fr, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(y), E1(W.Num(W.Size(p)), E1(W.Num(Nat.sub(i, W.Size(p))), E1(Fl.Val.bool(is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{}))))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}}}, high(l3)))

# the element i of an array of 2^k
def get(k: Nat, t: Lf.Leaf<Fl.Val>, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +i: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(k, t)), +lt: Lt(i, W.Size(k)), +f: W.Fits(W.Size(k)), +find: Is.at(bs, h, Fl.Way.run{}, 5n, Sl.Code.get(h, l, r)), +fl: Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{}))) ->
  Reach(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(t), E1(W.Num(W.Size(k)), E1(W.Num(i), E1(Fl.Val.bool(is.low(i, k)), Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(t), W.Tr.at(k, t, i)), fs):
  match k t:
    case 0n Lf.Leaf.one{+e}:
      get.leaf(bs, h, l, r, e, ty, W.Num(W.Size(0n)), W.Num(i), Fl.Val.bool(is.low(i, 0n)), fs, K.and.l(Fl.Val.is_term(e), Fl.Val.is_data(e), ist), K.and.r(Fl.Val.is_term(e), Fl.Val.is_data(e), ist))
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      +ix = K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist)
      +iy = K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist)
      %Equal.sym(Bool, is.low(i, 1n+p), Nat.is_lt(i, W.Size(p)), z.eq(i, p)) : Reach(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(_), Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, i)), fs)
      get.go(Nat.is_lt(i, W.Size(p)), bs, h, l, r, p, x, y, i, ty, fs, lt, f, ix, iy, find, fl, fr, {==},
        lt2 => get(p, x, bs, h, l, r, i, ty, Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}, ix, lt2, fits.half(p, f), find, fl, fr),
        lt2 => get(p, y, bs, h, l, r, Nat.sub(i, W.Size(p)), ty, Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}, iy, lt2, fits.half(p, f), find, fl, fr))
    case 0n Lf.Leaf.two{+x, +y}:
      K.ff(Reach(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(0n)), E1(W.Num(i), E1(Fl.Val.bool(is.low(i, 0n)), Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Tr.at(0n, Lf.Leaf.two{x, y}, i)), fs), ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff(Reach(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.one{e}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(Fl.Val.bool(is.low(i, 1n+p)), Fl.Val.nil{}))))), fs}}, W.Both(W.Tr.val(Lf.Leaf.one{e}), W.Tr.at(1n+p, Lf.Leaf.one{e}, i)), fs), ist)

def set.go(b: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +i: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +lt: Lt(i, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +ix: W.T(W.Tr.is(p, x)), +iy: W.T(W.Tr.is(p, y)), +find: Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +fl: Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})),
  +e: {Nat.is_lt(i, W.Size(p)) == b : Bool},
  low: Lt(i, W.Size(p)) -> Reach(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(x), E1(W.Num(W.Size(p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(is.low(i, p)), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}, W.Both(W.Tr.val(W.Tr.put(p, x, i, v)), W.Tr.at(p, x, i)), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}),
  high: Lt(Nat.sub(i, W.Size(p)), W.Size(p)) -> Reach(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(y), E1(W.Num(W.Size(p)), E1(W.Num(Nat.sub(i, W.Size(p))), E1(v, E1(Fl.Val.bool(is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}}}, W.Both(W.Tr.val(W.Tr.put(p, y, Nat.sub(i, W.Size(p)), v)), W.Tr.at(p, y, Nat.sub(i, W.Size(p)))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs})) ->
  Reach(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(b), Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Put.if(b, Lf.Leaf.two{W.Tr.put(p, x, i, v), y}, Lf.Leaf.two{x, W.Tr.put(p, y, Nat.sub(i, W.Size(p)), v)})), W.At.if(b, W.Tr.at(p, x, i), W.Tr.at(p, y, Nat.sub(i, W.Size(p))))), fs):
  match b:
    case True{}:
      +l1 = {K.lt.le(i, W.Size(p), e) : Lt(i, W.Size(p))}
      reach.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(x), E1(W.Num(W.Size(p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(is.low(i, p)), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}, W.Both(W.Tr.val(W.Put.if(True{}, Lf.Leaf.two{W.Tr.put(p, x, i, v), y}, Lf.Leaf.two{x, W.Tr.put(p, y, Nat.sub(i, W.Size(p)), v)})), W.At.if(True{}, W.Tr.at(p, x, i), W.Tr.at(p, y, Nat.sub(i, W.Size(p))))), fs,
        set.low.n(bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, p, i, v, fs, find, f, fits.half(p, f), fits.lt(i, W.Size(1n+p), lt, f)),
        back.low(bs, l, W.Tr.val(W.Tr.put(p, x, i, v)), W.Tr.val(y), W.Tr.at(p, x, i), ty, fs, W.val.term(W.Tr.put(p, x, i, v)), W.val.term(y), term.of(p, x, i, ix), fl, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(x), E1(W.Num(W.Size(p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(is.low(i, p)), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}, low(l1)))
    case False{}:
      +l2 = {K.lt.not(i, W.Size(p), e) : W.T(Nat.is_le(W.Size(p), i))}
      +l3 = {rest.lt(i, W.Size(p), l2, lt) : Lt(Nat.sub(i, W.Size(p)), W.Size(p))}
      reach.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(y), E1(W.Num(W.Size(p)), E1(W.Num(Nat.sub(i, W.Size(p))), E1(v, E1(Fl.Val.bool(is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}}}, W.Both(W.Tr.val(W.Put.if(False{}, Lf.Leaf.two{W.Tr.put(p, x, i, v), y}, Lf.Leaf.two{x, W.Tr.put(p, y, Nat.sub(i, W.Size(p)), v)})), W.At.if(False{}, W.Tr.at(p, x, i), W.Tr.at(p, y, Nat.sub(i, W.Size(p))))), fs,
        set.high.n(bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, p, i, v, fs, find, f, fits.half(p, f), fits.lt(i, W.Size(1n+p), lt, f), l2, fits.lt(Nat.sub(i, W.Size(p)), W.Size(p), l3, fits.half(p, f))),
        back.high(bs, r, W.Tr.val(W.Tr.put(p, y, Nat.sub(i, W.Size(p)), v)), W.Tr.val(x), W.Tr.at(p, y, Nat.sub(i, W.Size(p))), ty, fs, W.val.term(W.Tr.put(p, y, Nat.sub(i, W.Size(p)), v)), W.val.term(x), term.of(p, y, Nat.sub(i, W.Size(p)), iy), fr, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(y), E1(W.Num(W.Size(p)), E1(W.Num(Nat.sub(i, W.Size(p))), E1(v, E1(Fl.Val.bool(is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}}}, high(l3)))

# the array with v in place of the element i, and this element
def set(k: Nat, t: Lf.Leaf<Fl.Val>, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +i: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(k, t)), +lt: Lt(i, W.Size(k)), +f: W.Fits(W.Size(k)), +find: Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +fl: Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +fr: Is.at(bs, r, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +tv: W.T(Fl.Val.is_term(v))) ->
  Reach(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(t), E1(W.Num(W.Size(k)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(is.low(i, k)), Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(k, t, i, v)), W.Tr.at(k, t, i)), fs):
  match k t:
    case 0n Lf.Leaf.one{+e}:
      set.leaf(bs, h, l, r, e, ty, W.Num(W.Size(0n)), W.Num(i), v, Fl.Val.bool(is.low(i, 0n)), fs, K.and.l(Fl.Val.is_term(e), Fl.Val.is_data(e), ist), tv)
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      +ix = K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist)
      +iy = K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist)
      %Equal.sym(Bool, is.low(i, 1n+p), Nat.is_lt(i, W.Size(p)), z.eq(i, p)) : Reach(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(_), Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.two{x, y}, i, v)), W.Tr.at(1n+p, Lf.Leaf.two{x, y}, i)), fs)
      set.go(Nat.is_lt(i, W.Size(p)), bs, h, l, r, p, x, y, i, v, ty, fs, lt, f, ix, iy, find, fl, fr, {==},
        lt2 => set(p, x, bs, h, l, r, i, v, ty, Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}, ix, lt2, fits.half(p, f), find, fl, fr, tv),
        lt2 => set(p, y, bs, h, l, r, Nat.sub(i, W.Size(p)), v, ty, Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}, iy, lt2, fits.half(p, f), find, fl, fr, tv))
    case 0n Lf.Leaf.two{+x, +y}:
      K.ff(Reach(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(0n)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(is.low(i, 0n)), Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(0n, Lf.Leaf.two{x, y}, i, v)), W.Tr.at(0n, Lf.Leaf.two{x, y}, i)), fs), ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff(Reach(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.one{e}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(is.low(i, 1n+p)), Fl.Val.nil{})))))), fs}}, W.Both(W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.one{e}, i, v)), W.Tr.at(1n+p, Lf.Leaf.one{e}, i)), fs), ist)

# The size
# --------

def shl(+n: Nat) -> {U32.shl(U.U(n)) == U.U(Nat.double(n)) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.shl(_) == U.U(Nat.double(n)) : U32}
  %Equal.sym(U32, U.U(Nat.double(n)), U32{N.from(32n, Nat.double(n))}, N.u32.from(Nat.double(n))) : {U32.shl(U32{N.from(32n, n)}) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.shl(32n, N.from(32n, n)), N.from(32n, Nat.double(n)), Q.shl.one(32n, n))

def size.leaf(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>) -> Reach(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(W.Leaf(el), Fl.Val.nil{})), fs}}, W.Both(W.Leaf(el), W.Num(1n)), fs):
  (3n, (E1(ty, E1(W.Leaf(el), E1(W.Leaf(el), E1(el, E1(W.Both(W.Leaf(el), W.Num(1n)), Fl.Val.nil{}))))), (Sl.Loc(4n), ({==}, {==}))))

def size.node(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 2n, Sl.Code.size(h, l))) ->
  {Fl.State.run(5n, bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(W.Node(x, y), Fl.Val.nil{})), fs}}) == Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(x, Fl.Val.nil{})), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}:
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 2n, Sl.Code.size(h, l)}}, find) : {Fl.Step.enter(_, Fl.Way.run{}, E1(ty, E1(x, Fl.Val.nil{})), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}) == Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(x, Fl.Val.nil{})), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}} : Fl.Step}
  {==}

def sized.runs(+bs: List<&2, Fl.Block>, +g: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +n: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tx: W.T(Fl.Val.is_term(x)), +ty2: W.T(Fl.Val.is_term(y))) ->
  {Fl.State.run(6n, bs, Fl.Step.next{Fl.State{Sl.Code.sized(g), E1(W.Both(x, W.Num(n)), E1(y, E1(ty, Fl.Val.nil{}))), fs}}) == Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(8n)}, E1(W.Both(x, W.Num(n)), E1(y, E1(ty, E1(W.Both(x, W.Num(n)), E1(x, E1(W.Num(n), E1(W.Node(x, y), E1(Fl.Val.u32{U.U(Nat.double(n))}, E1(W.Both(W.Node(x, y), Fl.Val.u32{U.U(Nat.double(n))}), Fl.Val.nil{}))))))))), fs}} : Fl.Step}:
  %shl(n) : {Fl.State.run(6n, bs, Fl.Step.next{Fl.State{Sl.Code.sized(g), E1(W.Both(x, W.Num(n)), E1(y, E1(ty, Fl.Val.nil{}))), fs}}) == Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(8n)}, E1(W.Both(x, W.Num(n)), E1(y, E1(ty, E1(W.Both(x, W.Num(n)), E1(x, E1(W.Num(n), E1(W.Node(x, y), E1(Fl.Val.u32{_}, E1(W.Both(W.Node(x, y), Fl.Val.u32{_}), Fl.Val.nil{}))))))))), fs}} : Fl.Step}
  %Equal.sym(Fl.Step, Fl.State.run(3n, bs, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(4n), Sl.Loc(1n)]}, Sl.Code.prim(Nt.Prim.u32_shl{}, 5n, Sl.Loc(5n), Sl.Code.both(6n, Sl.Loc(7n), 8n))}, E1(W.Both(x, W.Num(n)), E1(y, E1(ty, E1(W.Both(x, W.Num(n)), E1(x, E1(W.Num(n), Fl.Val.nil{})))))), fs}}), Fl.State.run(2n, bs, Fl.State.step.of(bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(4n), Sl.Loc(1n)]}, Sl.Code.prim(Nt.Prim.u32_shl{}, 5n, Sl.Loc(5n), Sl.Code.both(6n, Sl.Loc(7n), 8n))}, E1(W.Both(x, W.Num(n)), E1(y, E1(ty, E1(W.Both(x, W.Num(n)), E1(x, E1(W.Num(n), Fl.Val.nil{})))))), fs})), step.of(bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(4n), Sl.Loc(1n)]}, Sl.Code.prim(Nt.Prim.u32_shl{}, 5n, Sl.Loc(5n), Sl.Code.both(6n, Sl.Loc(7n), 8n))}, E1(W.Both(x, W.Num(n)), E1(y, E1(ty, E1(W.Both(x, W.Num(n)), E1(x, E1(W.Num(n), Fl.Val.nil{})))))), fs}, 2n, C2(x, y, tx, ty2))) : {_ == Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(8n)}, E1(W.Both(x, W.Num(n)), E1(y, E1(ty, E1(W.Both(x, W.Num(n)), E1(x, E1(W.Num(n), E1(W.Node(x, y), E1(Fl.Val.u32{U32.shl(U.U(n))}, E1(W.Both(W.Node(x, y), Fl.Val.u32{U32.shl(U.U(n))}), Fl.Val.nil{}))))))))), fs}} : Fl.Step}
  {==}

def back.sized(+bs: List<&2, Fl.Block>, +l: Nt.Fn, +g: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +n: Nat, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tx: W.T(Fl.Val.is_term(x)), +ty2: W.T(Fl.Val.is_term(y)), +find: Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)), +t: Fl.Step,
  r: Reach(bs, t, W.Both(x, W.Num(n)), Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs})) -> Reach(bs, t, W.Both(W.Node(x, y), W.Num(Nat.double(n))), fs):
  reach.back(bs, t, W.Both(x, W.Num(n)), W.Both(W.Node(x, y), W.Num(Nat.double(n))), Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs, r, +e => +a => +at =>
    reach.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(y, E1(ty, Fl.Val.nil{}))}, fs}}}, Fl.Step.next{Fl.State{Sl.Code.sized(g), E1(W.Both(x, W.Num(n)), E1(y, E1(ty, Fl.Val.nil{}))), fs}}, W.Both(W.Node(x, y), W.Num(Nat.double(n))), fs,
      ret.enter(bs, e, a, W.Both(x, W.Num(n)), l, E1(y, E1(ty, Fl.Val.nil{})), fs, Fl.Block{l, Fl.Way.frame{}, 3n, Sl.Code.sized(g)}, at, find),
      (6n, (E1(W.Both(x, W.Num(n)), E1(y, E1(ty, E1(W.Both(x, W.Num(n)), E1(x, E1(W.Num(n), E1(W.Node(x, y), E1(W.Num(Nat.double(n)), E1(W.Both(W.Node(x, y), W.Num(Nat.double(n))), Fl.Val.nil{}))))))))), (Sl.Loc(8n), (sized.runs(bs, g, x, y, n, ty, fs, tx, ty2), {==}))))))

# an array and the number of its elements
def size(k: Nat, t: Lf.Leaf<Fl.Val>, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +g: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(k, t)), +find: Is.at(bs, h, Fl.Way.run{}, 2n, Sl.Code.size(h, l)), +fl: Is.at(bs, l, Fl.Way.frame{}, 3n, Sl.Code.sized(g))) ->
  Reach(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(W.Tr.val(t), Fl.Val.nil{})), fs}}, W.Both(W.Tr.val(t), W.Num(W.Size(k))), fs):
  match k t:
    case 0n Lf.Leaf.one{+e}:
      size.leaf(bs, h, l, e, ty, fs)
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      reach.run(5n, bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), Fl.Val.nil{})), fs}}, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(W.Tr.val(x), Fl.Val.nil{})), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Num(W.Size(1n+p))), fs, size.node(bs, h, l, W.Tr.val(x), W.Tr.val(y), ty, fs, find),
        back.sized(bs, l, g, W.Tr.val(x), W.Tr.val(y), W.Size(p), ty, fs, W.val.term(x), W.val.term(y), fl, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(W.Tr.val(x), Fl.Val.nil{})), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}, size(p, x, bs, h, l, g, ty, Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}, K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist), find, fl)))
    case 0n Lf.Leaf.two{+x, +y}:
      K.ff(Reach(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), Fl.Val.nil{})), fs}}, W.Both(W.Tr.val(Lf.Leaf.two{x, y}), W.Num(W.Size(0n))), fs), ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff(Reach(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(W.Tr.val(Lf.Leaf.one{e}), Fl.Val.nil{})), fs}}, W.Both(W.Tr.val(Lf.Leaf.one{e}), W.Num(W.Size(1n+p))), fs), ist)

# A new array
# -----------

def new.leaf(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tv: W.T(Fl.Val.is_term(v)), +dv: W.T(Fl.Val.is_data(v))) -> Reach(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{}))), fs}}, W.Leaf(v), fs):
  (3n, (E1(ty, E1(Fl.Val.nat{0n}, E1(v, E1(W.Leaf(v), Fl.Val.nil{})))), (Sl.Loc(3n), (Equal.trans(Fl.Step, Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Fl.Code.data{Sl.Loc(2n), Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(2n)]}, Fl.Code.ret{Sl.Loc(3n)}}}, E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{}))), fs}}), Fl.State.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(2n)]}, Fl.Code.ret{Sl.Loc(3n)}}, E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{}))), fs}}), Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(3n)}, E1(ty, E1(Fl.Val.nat{0n}, E1(v, E1(W.Leaf(v), Fl.Val.nil{})))), fs}},
    chain(bs, Fl.State{Fl.Code.data{Sl.Loc(2n), Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(2n)]}, Fl.Code.ret{Sl.Loc(3n)}}}, E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{}))), fs}, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(2n)]}, Fl.Code.ret{Sl.Loc(3n)}}, E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{}))), fs}, 1n, tv, data.step(bs, v, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(2n)]}, Fl.Code.ret{Sl.Loc(3n)}}, E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{}))), fs}, dv)), chain(bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(2n)]}, Fl.Code.ret{Sl.Loc(3n)}}, E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{}))), fs}, Fl.State{Fl.Code.ret{Sl.Loc(3n)}, E1(ty, E1(Fl.Val.nat{0n}, E1(v, E1(W.Leaf(v), Fl.Val.nil{})))), fs}, 0n, C1(v, tv), {==})), {==}))))

def new.node(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tv: W.T(Fl.Val.is_term(v)), +dv: W.T(Fl.Val.is_data(v)), +find: Is.at(bs, h, Fl.Way.run{}, 3n, Sl.Code.new(h, l)), +fl: Is.at(bs, l, Fl.Way.frame{}, 4n, Fl.Code.push{r, [Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +fr: Is.at(bs, r, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})) ->
  {Fl.State.run(5n, bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{}))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}} : Fl.Step}:
  %Equal.sym(Fl.Step, Fl.State.run(4n, bs, Fl.Step.next{Fl.State{Fl.Code.data{Sl.Loc(2n), Sl.Code.prim(Nt.Prim.nat_pred{}, 1n, Sl.Loc(1n), Fl.Code.push{l, [Sl.Loc(2n), Sl.Loc(3n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(3n), Sl.Loc(2n)]}})}, E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{}))), fs}}), Fl.State.run(3n, bs, Fl.Step.next{Fl.State{Sl.Code.prim(Nt.Prim.nat_pred{}, 1n, Sl.Loc(1n), Fl.Code.push{l, [Sl.Loc(2n), Sl.Loc(3n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(3n), Sl.Loc(2n)]}}), E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{}))), fs}}), chain(bs, Fl.State{Fl.Code.data{Sl.Loc(2n), Sl.Code.prim(Nt.Prim.nat_pred{}, 1n, Sl.Loc(1n), Fl.Code.push{l, [Sl.Loc(2n), Sl.Loc(3n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(3n), Sl.Loc(2n)]}})}, E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{}))), fs}, Fl.State{Sl.Code.prim(Nt.Prim.nat_pred{}, 1n, Sl.Loc(1n), Fl.Code.push{l, [Sl.Loc(2n), Sl.Loc(3n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(3n), Sl.Loc(2n)]}}), E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{}))), fs}, 3n, tv, data.step(bs, v, Fl.State{Sl.Code.prim(Nt.Prim.nat_pred{}, 1n, Sl.Loc(1n), Fl.Code.push{l, [Sl.Loc(2n), Sl.Loc(3n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(3n), Sl.Loc(2n)]}}), E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{}))), fs}, dv))) : {_ == Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}} : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 3n, Sl.Code.new(h, l)}}, find) : {Fl.Step.enter(_, Fl.Way.run{}, E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}) == Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}} : Fl.Step}
  {==}

# the frame of the first half makes the second one
def new.first(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +find: Is.at(bs, h, Fl.Way.run{}, 3n, Sl.Code.new(h, l)), +fl: Is.at(bs, l, Fl.Way.frame{}, 4n, Fl.Code.push{r, [Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +fr: Is.at(bs, r, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +e: Fl.Val, +a: Fl.Atom, +at: {Fl.Atom.val(e, a) == Some{x} : Maybe<&2, Fl.Val>}) ->
  {Fl.State.run(3n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}}) == Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{r, E1(x, Fl.Val.nil{})}, fs}}} : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(3n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}}), Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Fl.Code.push{r, [Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}, E1(x, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))), fs}}), Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{r, E1(x, Fl.Val.nil{})}, fs}}},
    Equal.trans(Fl.Step, Fl.State.run(3n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}}), Fl.State.run(2n, bs, Fl.State.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}})), Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Fl.Code.push{r, [Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}, E1(x, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))), fs}}),
      run.add(1n, 2n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}}),
      Equal.cong(Fl.Step, Fl.Step, t => Fl.State.run(2n, bs, t), Fl.State.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}}), Fl.Step.next{Fl.State{Fl.Code.push{r, [Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}, E1(x, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))), fs}}, ret.enter(bs, e, a, x, l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{}))), fs, Fl.Block{l, Fl.Way.frame{}, 4n, Fl.Code.push{r, [Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}}, at, fl))),
    (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 3n, Sl.Code.new(h, l)}}, find) : {Fl.Step.enter(_, Fl.Way.run{}, E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{r, E1(x, Fl.Val.nil{})}, fs}) == Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{r, E1(x, Fl.Val.nil{})}, fs}}} : Fl.Step}; {==}))

# that of the second half the array
def back.second(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +y: Fl.Val, +tx: W.T(Fl.Val.is_term(x)), +ty2: W.T(Fl.Val.is_term(y)), +fr: Is.at(bs, r, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), +t: Fl.Step, g: Reach(bs, t, y, Con{Fl.Frame{r, E1(x, Fl.Val.nil{})}, fs})) -> Reach(bs, t, W.Node(x, y), fs):
  reach.back(bs, t, y, W.Node(x, y), Fl.Frame{r, E1(x, Fl.Val.nil{})}, fs, g, +e => +a => +at =>
    reach.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{r, E1(x, Fl.Val.nil{})}, fs}}}, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}, E1(y, E1(x, Fl.Val.nil{})), fs}}, W.Node(x, y), fs, ret.enter(bs, e, a, y, r, E1(x, Fl.Val.nil{}), fs, Fl.Block{r, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}}, at, fr),
      (1n, (E1(y, E1(x, E1(W.Node(x, y), Fl.Val.nil{}))), (Sl.Loc(2n), (chain(bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}, E1(y, E1(x, Fl.Val.nil{})), fs}, Fl.State{Fl.Code.ret{Sl.Loc(2n)}, E1(y, E1(x, E1(W.Node(x, y), Fl.Val.nil{}))), fs}, 0n, C2(x, y, tx, ty2), {==}), {==}))))))

# 2^k times v
def new(k: Nat, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tv: W.T(Fl.Val.is_term(v)), +dv: W.T(Fl.Val.is_data(v)), +find: Is.at(bs, h, Fl.Way.run{}, 3n, Sl.Code.new(h, l)), +fl: Is.at(bs, l, Fl.Way.frame{}, 4n, Fl.Code.push{r, [Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), +fr: Is.at(bs, r, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})) -> Reach(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{k}, E1(v, Fl.Val.nil{}))), fs}}, W.Tr.val(W.Tr.all(k, v)), fs):
  match k:
    case 0n:
      new.leaf(bs, h, l, r, v, ty, fs, tv, dv)
    case 1n+(+p):
      reach.run(5n, bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{}))), fs}}, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}}, W.Tr.val(W.Tr.all(1n+p, v)), fs, new.node(bs, h, l, r, p, v, ty, fs, tv, dv, find, fl, fr),
        reach.back(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}}, W.Tr.val(W.Tr.all(p, v)), W.Tr.val(W.Tr.all(1n+p, v)), Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs, new(p, bs, h, l, r, v, ty, Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}, tv, dv, find, fl, fr), +e => +a => +at =>
          reach.run(3n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, E1(v, E1(Fl.Val.nat{p}, E1(ty, Fl.Val.nil{})))}, fs}}}, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{r, E1(W.Tr.val(W.Tr.all(p, v)), Fl.Val.nil{})}, fs}}}, W.Tr.val(W.Tr.all(1n+p, v)), fs, new.first(bs, h, l, r, p, v, ty, fs, W.Tr.val(W.Tr.all(p, v)), find, fl, fr, e, a, at),
            back.second(bs, h, l, r, fs, W.Tr.val(W.Tr.all(p, v)), W.Tr.val(W.Tr.all(p, v)), W.val.term(W.Tr.all(p, v)), W.val.term(W.Tr.all(p, v)), fr, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{p}, E1(v, Fl.Val.nil{}))), Con{Fl.Frame{r, E1(W.Tr.val(W.Tr.all(p, v)), Fl.Val.nil{})}, fs}}}, new(p, bs, h, l, r, v, ty, Con{Fl.Frame{r, E1(W.Tr.val(W.Tr.all(p, v)), Fl.Val.nil{})}, fs}, tv, dv, find, fl, fr)))))
