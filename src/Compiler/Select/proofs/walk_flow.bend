# selection: Flow in an array
# ===========================
#
# What Flow does with the blocks of a function of arrays, all levels of the array together: it
# gets to a return of the value that this function gives.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../../Shared/proofs/lin.bend as L
import ./walk_val.bend as W
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# Steps
# -----

def op.ctor() -> Fl.Code:
  Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(2n)]}, Fl.Code.ret{Sl.Loc(3n)}}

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
    case 1n+(_) Fl.Step.done{+v}:
      By.nat(b, b2 => {Fl.Step.done{v} == Fl.State.run(b2, bs, Fl.Step.done{v}) : Fl.Step}, {==}, _ => {==})
    case 1n+(_) Fl.Step.stuck{}:
      By.nat(b, b3 => {Fl.Step.stuck{} == Fl.State.run(b3, bs, Fl.Step.stuck{}) : Fl.Step}, {==}, _ => {==})
    case 1n+(_) Fl.Step.wrong{}:
      end.wrong(b, bs)

# Flow gets from t to a return of v to the frames fs
def Reach(+bs: List<&2, Fl.Block>, +t: Fl.Step, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Fl.Val, +e => Sigma<&2, &2, Fl.Atom, +a => K.P2({Fl.State.run(m, bs, t) == Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, fs}} : Fl.Step}, {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>})>>>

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
def step.of(+bs: List<&2, Fl.Block>, +s: Fl.State, +m: Nat, fine: K.Yes(Fl.State.is_fine(s))) -> {Fl.State.run(1n+m, bs, Fl.Step.next{s}) == Fl.State.run(m, bs, Fl.State.step.of(bs, s)) : Fl.Step}:
  %Equal.sym(Bool, Fl.State.is_fine(s), True{}, fine) : {Fl.State.run(m, bs, Fl.State.step.if(_, bs, s)) == Fl.State.run(m, bs, Fl.State.step.of(bs, s)) : Fl.Step}
  {==}

# a return of v to a frame of the block b
def ret.enter(+bs: List<&2, Fl.Block>, +e: Fl.Val, +a: Fl.Atom, +v: Fl.Val, +l: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +b: Fl.Block, +at: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}, +find: {Fl.Block.find(bs, l) == Some{b} : Maybe<&2, Fl.Block>}) ->
  {Fl.State.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{l, vs}, fs}}}) == Fl.Step.enter(Some{b}, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs) : Fl.Step}:
  -t1 = Fl.Step.enter(Some{b}, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs)
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{v}, at) : {Fl.Step.with(_, w => Fl.Step.ret(bs, w, Con{Fl.Frame{l, vs}, fs})) == t1 : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, l), Some{b}, find) : {Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs) == t1 : Fl.Step}
  {==}

def C1(+a: Fl.Val, h: K.Yes(Fl.Val.is_term(a))) -> K.Yes(Fl.Val.is_term(a) && True{}):
  K.and.i(Fl.Val.is_term(a), True{}, h, {==})

def C2(+a: Fl.Val, +b: Fl.Val, h: K.Yes(Fl.Val.is_term(a)), g: K.Yes(Fl.Val.is_term(b))) -> K.Yes(Bool.and(Fl.Val.is_term(a), Bool.and(Fl.Val.is_term(b), True{}))):
  K.and.i(Fl.Val.is_term(a), Bool.and(Fl.Val.is_term(b), True{}), h, C1(b, g))

# The frames of a walk
# --------------------

def E1(+a: Fl.Val, rest: Fl.Val) -> Fl.Val:
  Fl.Val.con{a, rest}

def Frame.E1(l: Nt.Fn, b: Fl.Val, ty: Fl.Val) -> Fl.Frame:
  Fl.Frame{l, E1(b, E1(ty, Fl.Val.nil{}))}


def e1.u32(+n: U32, +i: U32, v: Fl.Val) -> Fl.Val:
  E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(v, E1(Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), Fl.Val.nil{}))))


def e1.E1(ty: Fl.Val, k: Nat, v: Fl.Val) -> Fl.Val:
  E1(ty, E1(Fl.Val.nat{k}, E1(v, Fl.Val.nil{})))


def Halves(lo: Bool, x: Fl.Val, y: Fl.Val) -> Fl.Val:
  match lo:
    case True{}:
      W.Node(x, y)
    case False{}:
      W.Node(y, x)

# the frame of the half x (the first one when lo) makes the array again
def back.runs(lo: Bool, +bs: List<&2, Fl.Block>, +x: Fl.Val, +y: Fl.Val, +el: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tx: K.Yes(Fl.Val.is_term(x)), +ty2: K.Yes(Fl.Val.is_term(y)), +te: K.Yes(Fl.Val.is_term(el))) ->
  {Fl.State.run(4n, bs, Fl.Step.next{Fl.State{Sl.Code.back(lo), E1(W.Both(x, el), E1(y, E1(ty, Fl.Val.nil{}))), fs}}) ==
    Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(7n)}, E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Halves(lo, x, y), E1(W.Both(Halves(lo, x, y), el), Fl.Val.nil{})))))))), fs}} : Fl.Step}:
  match lo:
    case True{}:
      +e = E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, Fl.Val.nil{}))))))
      %Equal.sym(Fl.Step, Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Te.op.node(lo), e, fs}}), Fl.State.run(1n, bs, Fl.State.step.of(bs, Fl.State{Te.op.node(lo), e, fs})),
        step.of(bs, Fl.State{Te.op.node(lo), e, fs}, 1n, C2(x, y, tx, ty2))) :
        {_ == Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(7n)}, E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Halves(lo, x, y), E1(W.Both(Halves(lo, x, y), el), Fl.Val.nil{})))))))), fs}} : Fl.Step}
      step.of(bs, Fl.State{Sl.Code.both(6n, Sl.Loc(5n), 7n), Fl.Val.snoc(e, W.Node(x, y)), fs}, 0n, C1(el, te))
    case False{}:
      +e = E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, Fl.Val.nil{}))))))
      %Equal.sym(Fl.Step, Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Te.op.node(lo), e, fs}}), Fl.State.run(1n, bs, Fl.State.step.of(bs, Fl.State{Te.op.node(lo), e, fs})),
        step.of(bs, Fl.State{Te.op.node(lo), e, fs}, 1n, C2(y, x, ty2, tx))) :
        {_ == Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(7n)}, E1(W.Both(x, el), E1(y, E1(ty, E1(W.Both(x, el), E1(x, E1(el, E1(Halves(lo, x, y), E1(W.Both(Halves(lo, x, y), el), Fl.Val.nil{})))))))), fs}} : Fl.Step}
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

def set.low(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: U32, +i: U32, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r))) ->
  {Fl.State.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(x, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n)))), Fl.Val.nil{})))))), Con{Frame.E1(l, y, ty), fs}}} : Fl.Step}:
  -t3 = Fl.Val.bool(U32.is_lt(i, U32.shr(U32.shr(n))))
  -t1 = E1(ty, E1(x, E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{i}, E1(v, E1(t3, Fl.Val.nil{}))))))
  -t2: Fl.Step = Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), t1, Con{Frame.E1(l, y, ty), fs}}}
  +e = E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(True{}), E1(W.Node(x, y), E1(x, E1(y, E1(Fl.Val.bool(True{}), E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.shr(U32.shr(n))}, Fl.Val.nil{}))))))))))))
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, Fl.Pick.atom(U32.is_lt(i, U32.shr(U32.shr(n))), Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))), Some{t3}, pick.val(U32.is_lt(i, U32.shr(U32.shr(n))), e)) :
    {Fl.State.run(2n, bs, Fl.Step.with(_, v => Fl.Step.next{Fl.State{Fl.Code.push{l, [Sl.Loc(8n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(7n), Sl.Loc(10n), Sl.Loc(3n), Sl.Loc(4n), Sl.Loc(12n)]}}, Fl.Val.snoc(e, v), fs}})) == t2 : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)}}, find) :
    {Fl.Step.enter(_, Fl.Way.run{}, t1, Con{Frame.E1(l, y, ty), fs}) == t2 : Fl.Step}
  {==}

def set.high(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: U32, +i: U32, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +find: Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r))) ->
  {Fl.State.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}) == Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(y, e1.u32(n, i, v))), Con{Frame.E1(r, x, ty), fs}}} : Fl.Step}:
  -t1: Fl.Step = Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(y, e1.u32(n, i, v))), Con{Frame.E1(r, x, ty), fs}}}
  +e = E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(Fl.Val.u32{i}, E1(v, E1(Fl.Val.bool(False{}), E1(W.Node(x, y), E1(x, E1(y, E1(Fl.Val.bool(False{}), E1(Fl.Val.u32{U32.shr(n)}, E1(Fl.Val.u32{U32.sub(i, U32.shr(n))}, E1(Fl.Val.u32{U32.shr(U32.shr(n))}, Fl.Val.nil{})))))))))))))
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, Fl.Pick.atom(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))), Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))), Some{Fl.Val.bool(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))}, pick.val(U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))), e)) :
    {Fl.State.run(2n, bs, Fl.Step.with(_, v => Fl.Step.next{Fl.State{Fl.Code.push{r, [Sl.Loc(7n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(8n), Sl.Loc(10n), Sl.Loc(11n), Sl.Loc(4n), Sl.Loc(13n)]}}, Fl.Val.snoc(e, v), fs}})) == t1 : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)}}, find) :
    {Fl.Step.enter(_, Fl.Way.run{}, E1(ty, E1(y, e1.u32(n, i, v))), Con{Frame.E1(r, x, ty), fs}) == t1 : Fl.Step}
  {==}

# Leaves
# ------

def data.step(+bs: List<&2, Fl.Block>, +a: Fl.Val, +s: Fl.State, h: K.Yes(Fl.Val.is_data(a))) -> {Fl.Step.if(Fl.Val.is_data(a), s) == Fl.Step.next{s} : Fl.Step}:
  %Equal.sym(Bool, Fl.Val.is_data(a), True{}, h) : {Fl.Step.if(_, s) == Fl.Step.next{s} : Fl.Step}
  {==}

def chain(+bs: List<&2, Fl.Block>, +s: Fl.State, +u: Fl.State, +m: Nat, fine: K.Yes(Fl.State.is_fine(s)), e: {Fl.State.step.of(bs, s) == Fl.Step.next{u} : Fl.Step}) -> {Fl.State.run(1n+m, bs, Fl.Step.next{s}) == Fl.State.run(m, bs, Fl.Step.next{u}) : Fl.Step}:
  %e : {Fl.State.run(1n+m, bs, Fl.Step.next{s}) == Fl.State.run(m, bs, _) : Fl.Step}
  step.of(bs, s, m, fine)

def set.leaf(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +el: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, +te: K.Yes(Fl.Val.is_term(el)), +tv: K.Yes(Fl.Val.is_term(v))) ->
  Reach(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}, W.Both(W.Leaf(v), el), fs):
  +t3: Fl.State = Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(4n)]}, Sl.Code.both(8n, Sl.Loc(7n), 9n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{})))))))), fs}
  +t2 = E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, E1(W.Leaf(v), E1(W.Both(W.Leaf(v), el), Fl.Val.nil{}))))))))))
  +t1: Fl.State = Fl.State{Sl.Code.both(8n, Sl.Loc(7n), 9n), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, E1(W.Leaf(v), Fl.Val.nil{}))))))))), fs}
  (4n, (t2, (Sl.Loc(9n), (Equal.trans(Fl.Step, Fl.State.run(2n, bs, Fl.Step.next{t3}), Fl.State.run(1n, bs, Fl.Step.next{t1}), Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(9n)}, t2, fs}},
    chain(bs, t3, t1, 1n, C1(v, tv), {==}),
    chain(bs, t1, Fl.State{Fl.Code.ret{Sl.Loc(9n)}, t2, fs}, 0n, C1(el, te), {==})), {==}))))

# a value to put that is no value of a term is wrong
def set.leaf.wrong(+bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +el: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, +tv: K.No(Fl.Val.is_term(v))) ->
  {Fl.State.run(3n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}) == Fl.Step.wrong{} : Fl.Step}:
  %Equal.sym(Bool, Fl.Val.is_term(v), False{}, tv) : {Fl.State.step.if(_ && True{}, bs, Fl.State{Fl.Code.op{Fl.Op.ctor{Sl.Name.leaf(), [Sl.Loc(4n)]}, Sl.Code.both(8n, Sl.Loc(7n), 9n)}, E1(ty, E1(W.Leaf(el), E1(n, E1(i, E1(v, E1(z, E1(W.Leaf(el), E1(el, Fl.Val.nil{})))))))), fs}) == Fl.Step.wrong{} : Fl.Step}
  {==}

# Numbers
# -------

# All levels
# ----------

# i is less than n
def Lt(+i: Nat, +n: Nat) -> Data:
  K.Yes(Nat.is_le(1n+i, n))

# the place in the second half
def rest.lt(+i: Nat, +n: Nat, +le: K.Yes(Nat.is_le(n, i)), h: Lt(i, Nat.double(n))) -> Lt(Nat.sub(i, n), n):
  +j = Nat.sub(i, n)
  +e = {K.le.sub(n, i, le) : {Nat.add(n, j) == i : Nat}}
  L.le.cancel(n, 1n+j, n, (%Equal.sym(Nat, Nat.add(n, 1n+j), 1n+Nat.add(n, j), K.add.succ(n, j)) : K.Yes(Nat.is_le(_, Nat.add(n, n))); %Equal.sym(Nat, Nat.add(n, j), i, e) : K.Yes(Nat.is_le(1n+_, Nat.add(n, n))); %Q.twice(n) : K.Yes(Nat.is_le(1n+i, _)); h))

# 2^k times v
def new(k: Nat, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +tv: K.Yes(Fl.Val.is_term(v)), +dv: K.Yes(Fl.Val.is_data(v)), +find: Is.at(bs, h, Fl.Way.run{}, 3n, Sl.Code.new(h, l)), +fl: Is.at(bs, l, Fl.Way.frame{}, 4n, Fl.Code.push{r, [Sl.Loc(0n)], Te.jump.Loc(h)}), +fr: Is.at(bs, r, Fl.Way.frame{}, 2n, Te.op.ctor())) -> Reach(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), e1.E1(ty, k, v), fs}}, W.Tr.val(W.Tr.all(k, v)), fs):
  match k:
    case 0n:
      +t2 = E1(ty, E1(Fl.Val.nat{0n}, E1(v, E1(W.Leaf(v), Fl.Val.nil{}))))
      +t1 = E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{})))
      +t4: Fl.State = Fl.State{Fl.Code.data{Sl.Loc(2n), op.ctor()}, t1, fs}
      +t3: Fl.State = Fl.State{op.ctor(), t1, fs}
      (3n, (t2, (Sl.Loc(3n), (Equal.trans(Fl.Step, Fl.State.run(2n, bs, Fl.Step.next{t4}), Fl.State.run(1n, bs, Fl.Step.next{t3}), Fl.Step.next{Fl.State{Fl.Code.ret{Sl.Loc(3n)}, t2, fs}}, chain(bs, t4, t3, 1n, tv, data.step(bs, v, t3, dv)), chain(bs, t3, Fl.State{Fl.Code.ret{Sl.Loc(3n)}, t2, fs}, 0n, C1(v, tv), {==})), {==}))))
    case 1n+(+p):
      +t14 = W.Tr.val(W.Tr.all(1n+p, v))
      +t13 = Sl.Code.new(h, l)
      +t12 = Sl.Code.prim(Nt.Prim.nat_pred{}, 1n, Sl.Loc(1n), Fl.Code.push{l, [Sl.Loc(2n), Sl.Loc(3n), Sl.Loc(0n)], Fl.Code.jump{h, [Sl.Loc(0n), Sl.Loc(3n), Sl.Loc(2n)]}})
      +t11: Fl.Frame = Fl.Frame{l, e1.E1(v, p, ty)}
      +t8 = E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{})))
      +t7: Fl.Step = Fl.Step.next{Fl.State{t13, e1.E1(ty, p, v), Con{t11, fs}}}
      +t5 = W.Tr.val(W.Tr.all(p, v))
      +t15 = E1(t5, E1(t5, E1(W.Node(t5, t5), Fl.Val.nil{})))
      +t10 = E1(t5, Fl.Val.nil{})
      +t16: Fl.Frame = Fl.Frame{r, t10}
      +t6: Fl.Step = Fl.Step.next{Fl.State{t13, e1.E1(ty, p, v), Con{t16, fs}}}
      reach.run(5n, bs, Fl.Step.next{Fl.State{t13, t8, fs}}, t7, t14, fs, (%Equal.sym(Fl.Step, Fl.State.run(4n, bs, Fl.Step.next{Fl.State{Fl.Code.data{Sl.Loc(2n), t12}, t8, fs}}), Fl.State.run(3n, bs, Fl.Step.next{Fl.State{t12, t8, fs}}), chain(bs, Fl.State{Fl.Code.data{Sl.Loc(2n), t12}, t8, fs}, Fl.State{t12, t8, fs}, 3n, tv, data.step(bs, v, Fl.State{t12, t8, fs}, dv))) : {_ == t7 : Fl.Step}; %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 3n, t13}}, find) : {Fl.Step.enter(_, Fl.Way.run{}, e1.E1(ty, p, v), Con{t11, fs}) == t7 : Fl.Step}; {==}),
        reach.back(bs, t7, t5, t14, t11, fs, new(p, bs, h, l, r, v, ty, Con{t11, fs}, tv, dv, find, fl, fr), +e => +a => +at =>
          (+t9: Fl.Step = Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, Con{t11, fs}}}; reach.run(3n, bs, t9, t6, t14, fs, Equal.trans(Fl.Step, Fl.State.run(3n, bs, t9), Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Fl.Code.push{r, [Sl.Loc(0n)], Te.jump.Loc(h)}, E1(t5, e1.E1(v, p, ty)), fs}}), t6, (%ret.enter(bs, e, a, t5, l, e1.E1(v, p, ty), fs, Fl.Block{l, Fl.Way.frame{}, 4n, Fl.Code.push{r, [Sl.Loc(0n)], Te.jump.Loc(h)}}, at, fl) : {Fl.State.run(3n, bs, t9) == Fl.State.run(2n, bs, _) : Fl.Step}; run.add(1n, 2n, bs, t9)), (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, h), Some{Fl.Block{h, Fl.Way.run{}, 3n, t13}}, find) : {Fl.Step.enter(_, Fl.Way.run{}, e1.E1(ty, p, v), Con{t16, fs}) == t6 : Fl.Step}; {==})),
            reach.back(bs, t6, t5, W.Node(t5, t5), t16, fs, new(p, bs, h, l, r, v, ty, Con{t16, fs}, tv, dv, find, fl, fr), +e2 => +a2 => at2 => reach.run(1n, bs, Fl.Step.next{Fl.State{Fl.Code.ret{a2}, e2, Con{t16, fs}}}, Fl.Step.next{Fl.State{Te.op.ctor(), E1(t5, t10), fs}}, W.Node(t5, t5), fs, ret.enter(bs, e2, a2, t5, r, t10, fs, Fl.Block{r, Fl.Way.frame{}, 2n, Te.op.ctor()}, at2, fr), (1n, (t15, (Sl.Loc(2n), (chain(bs, Fl.State{Te.op.ctor(), E1(t5, t10), fs}, Fl.State{Fl.Code.ret{Sl.Loc(2n)}, t15, fs}, 0n, C2(t5, t5, W.val.term(W.Tr.all(p, v)), W.val.term(W.Tr.all(p, v))), {==}), {==}))))))))))
