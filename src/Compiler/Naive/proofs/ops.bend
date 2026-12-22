# Naive: what the lists of instructions do
# ========================================

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ./vals.bend as V

# Runs of instructions
# --------------------

# the instruction op makes the environment Y from X
def OpS(op: Nv.Op, -kd: List<&2, Cd.Def>, -X: Cd.Val, -Y: Cd.Val) -> Data:
  match op:
    case Nv.Op.open{a}:
      Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, Cd.Val, vs =>
        K.P2({Cd.Atom.val(kd, X, a) == Some{Cd.Val.con{v, vs}} : Maybe<&2, Cd.Val>}, {Cd.Val.snoc(Cd.Val.snoc(X, v), vs) == Y : Cd.Val})>>
    case Nv.Op.con{a, b}:
      Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, Cd.Val, w =>
        K.P2({Cd.Atom.val(kd, X, a) == Some{v} : Maybe<&2, Cd.Val>}, K.P2({Cd.Atom.val(kd, X, b) == Some{w} : Maybe<&2, Cd.Val>},
          {Cd.Val.snoc(X, Cd.Val.con{v, w}) == Y : Cd.Val}))>>
    case Nv.Op.unpair{a}:
      Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, Cd.Val, w =>
        K.P2({Cd.Atom.val(kd, X, a) == Some{Cd.Val.tup{q, v, w}} : Maybe<&2, Cd.Val>},
          {Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), v), w) == Y : Cd.Val})>>>

# the instructions ops, the last one first, make the environment X from X0
def Ex(ops: List<&2, Nv.Op>, -kd: List<&2, Cd.Def>, -X0: Cd.Val, -X: Cd.Val) -> Data:
  match ops:
    case Nil{}:
      {X0 == X : Cd.Val}
    case Con{op, rest}:
      Sigma<&2, &2, Cd.Val, X1 => K.P2(Ex(rest, kd, X0, X1), OpS(op, kd, X1, X))>

def ops.one(op: Nv.Op, c: Cd.Code) -> Cd.Code:
  match op:
    case Nv.Op.open{a}:
      Cd.Code.open{a, c}
    case Nv.Op.con{a, b}:
      Cd.Code.con{a, b, c}
    case Nv.Op.unpair{a}:
      Cd.Code.unpair{a, c}

def op.step(+kd: List<&2, Cd.Def>, op: Nv.Op, +X: Cd.Val, -Y: Cd.Val, +c: Cd.Code, +fs: List<&2, Cd.Frame>, h: OpS(op, kd, X, Y)) ->
  {Cd.State.run(1n, kd, Cd.Step.next{Cd.State{ops.one(op, c), X, fs}}) == Cd.Step.next{Cd.State{c, Y, fs}} : Cd.Step}:
  match op:
    case Nv.Op.open{+a}:
      (+v, +vs, e, g) = h
      %g : {Cd.State.run(1n, kd, Cd.Step.next{Cd.State{Cd.Code.open{a, c}, X, fs}}) == Cd.Step.next{Cd.State{c, _, fs}} : Cd.Step}
      %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, a), Some{Cd.Val.con{v, vs}}, e) :
        {Cd.Step.with(_, x => Cd.Step.open(x, c, X, fs)) == Cd.Step.next{Cd.State{c, Cd.Val.snoc(Cd.Val.snoc(X, v), vs), fs}} : Cd.Step}
      {==}
    case Nv.Op.con{+a, +b}:
      (+v, +w, e, i, g) = h
      %g : {Cd.State.run(1n, kd, Cd.Step.next{Cd.State{Cd.Code.con{a, b, c}, X, fs}}) == Cd.Step.next{Cd.State{c, _, fs}} : Cd.Step}
      %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, a), Some{v}, e) :
        {Cd.Step.with2(_, Cd.Atom.val(kd, X, b), x => y => Cd.Step.next{Cd.State{c, Cd.Val.snoc(X, Cd.Val.con{x, y}), fs}}) ==
          Cd.Step.next{Cd.State{c, Cd.Val.snoc(X, Cd.Val.con{v, w}), fs}} : Cd.Step}
      %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, b), Some{w}, i) :
        {Cd.Step.with2(Some{v}, _, x => y => Cd.Step.next{Cd.State{c, Cd.Val.snoc(X, Cd.Val.con{x, y}), fs}}) ==
          Cd.Step.next{Cd.State{c, Cd.Val.snoc(X, Cd.Val.con{v, w}), fs}} : Cd.Step}
      {==}
    case Nv.Op.unpair{+a}:
      (+q, +v, +w, e, g) = h
      %g : {Cd.State.run(1n, kd, Cd.Step.next{Cd.State{Cd.Code.unpair{a, c}, X, fs}}) == Cd.Step.next{Cd.State{c, _, fs}} : Cd.Step}
      %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, a), Some{Cd.Val.tup{q, v, w}}, e) :
        {Cd.Step.with(_, x => Cd.Step.unpair(x, c, X, fs)) ==
          Cd.Step.next{Cd.State{c, Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), v), w), fs}} : Cd.Step}
      {==}

def op.mid(op: Nv.Op, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: Cd.Val, -fs: List<&2, Cd.Frame>) -> {Sp.State.words(kd, Cd.State{ops.one(op, c), X, fs}) == None{} : Maybe<&2, Nat>}:
  match op:
    case Nv.Op.open{_}:
      {==}
    case Nv.Op.con{_, _}:
      {==}
    case Nv.Op.unpair{_}:
      {==}

def op.run(+kd: List<&2, Cd.Def>, +op: Nv.Op, +X: Cd.Val, -Y: Cd.Val, +c: Cd.Code, +fs: List<&2, Cd.Frame>, h: OpS(op, kd, X, Y)) ->
  {K.path(1n, kd, Cd.Step.next{Cd.State{ops.one(op, c), X, fs}}) == K.At{Cd.Step.next{Cd.State{c, Y, fs}}, 0n} : K.At}:
  K.one(kd, Cd.State{ops.one(op, c), X, fs}, Cd.Step.next{Cd.State{c, Y, fs}}, op.step(kd, op, X, Y, c, fs, h), op.mid(op, c, kd, X, fs))

def ops.code_con(op: Nv.Op, +rest: List<&2, Nv.Op>, +c: Cd.Code) ->
  {Nv.Ops.code(rest, ops.one(op, c)) == Nv.Ops.code(Con{op, rest}, c) : Cd.Code}:
  match op:
    case Nv.Op.open{a}:
      {==}
    case Nv.Op.con{a, b}:
      {==}
    case Nv.Op.unpair{a}:
      {==}

def ex.run(ops: List<&2, Nv.Op>, +kd: List<&2, Cd.Def>, +X0: Cd.Val, -X: Cd.Val, +c: Cd.Code, +fs: List<&2, Cd.Frame>, h: Ex(ops, kd, X0, X)) ->
  K.KR(kd, Cd.Step.next{Cd.State{Nv.Ops.code(ops, c), X0, fs}}, Cd.Step.next{Cd.State{c, X, fs}}):
  match ops:
    case Nil{}:
      %h : K.KR(kd, Cd.Step.next{Cd.State{c, X0, fs}}, Cd.Step.next{Cd.State{c, _, fs}})
      K.kr.refl(kd, Cd.Step.next{Cd.State{c, X0, fs}})
    case Con{+op, +rest}:
      (+X1, he, ho) = h
      %ops.code_con(op, rest, c) : K.KR(kd, Cd.Step.next{Cd.State{_, X0, fs}}, Cd.Step.next{Cd.State{c, X, fs}})
      K.kr.trans(kd, Cd.Step.next{Cd.State{Nv.Ops.code(rest, ops.one(op, c)), X0, fs}}, Cd.Step.next{Cd.State{ops.one(op, c), X1, fs}}, Cd.Step.next{Cd.State{c, X, fs}},
        ex.run(rest, kd, X0, X1, ops.one(op, c), fs, he),
        (1n, op.run(kd, op, X1, X, c, fs, ho)))

# Built lists
# -----------

def oo(o: Nv.Ops) -> List<&2, Nv.Op>:
  match o:
    case Nv.Ops{ops, _, _}:
      ops

def oa(o: Nv.Ops) -> Cd.Atom:
  match o:
    case Nv.Ops{_, a, _}:
      a

def on(o: Nv.Ops) -> Nat:
  match o:
    case Nv.Ops{_, _, n}:
      n

# the instructions of o, from X0, end in an environment that has X1 at its
# start, the value v at the atom of o, and its length
def Tr(-kd: List<&2, Cd.Def>, -X0: Cd.Val, -X1: Cd.Val, -o: Nv.Ops, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, X => K.P2(Ex(oo(o), kd, X0, X), K.P2(V.Ext(X1, X),
    K.P2({Cd.Atom.val(kd, X, oa(o)) == Some{v} : Maybe<&2, Cd.Val>}, {V.len(X) == on(o) : Nat})))>

def tr.ext2(-kd: List<&2, Cd.Def>, -X0: Cd.Val, -X1: Cd.Val, +v: Cd.Val, +w: Cd.Val, -o: Nv.Ops, -r: Cd.Val,
  h: Tr(kd, X0, Cd.Val.snoc(Cd.Val.snoc(X1, v), w), o, r)) -> Tr(kd, X0, X1, o, r):
  (X, e, x, a, n) = h
  (X, e, V.ext.con2(X1, v, w, X, x), a, n)

def tr.ext1(-kd: List<&2, Cd.Def>, -X0: Cd.Val, -X1: Cd.Val, +v: Cd.Val, -o: Nv.Ops, -r: Cd.Val,
  h: Tr(kd, X0, Cd.Val.snoc(X1, v), o, r)) -> Tr(kd, X0, X1, o, r):
  (X, e, x, a, n) = h
  (X, e, V.ext.con(X1, v, X, x), a, n)

def tr.val(-kd: List<&2, Cd.Def>, -X0: Cd.Val, -X1: Cd.Val, -o: Nv.Ops, -r: Cd.Val, -s: Cd.Val, e: {r == s : Cd.Val},
  h: Tr(kd, X0, X1, o, r)) -> Tr(kd, X0, X1, o, s):
  %e : Tr(kd, X0, X1, o, _)
  h

# the atoms xs have the values W
def Ats(xs: List<&2, Cd.Atom>, -kd: List<&2, Cd.Def>, -X: Cd.Val, W: List<&2, Cd.Val>) -> Data:
  match xs:
    case Nil{}:
      match W:
        case Nil{}:
          {True{} == True{} : Bool}
        case Con{_, _}:
          Empty
    case Con{x, rest}:
      match W:
        case Nil{}:
          Empty
        case Con{w, ws}:
          K.P2({Cd.Atom.val(kd, X, x) == Some{w} : Maybe<&2, Cd.Val>}, Ats(rest, kd, X, ws))

def ats.old(xs: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X: Cd.Val, W: List<&2, Cd.Val>, +w: Cd.Val, h: Ats(xs, kd, X, W)) ->
  Ats(xs, kd, Cd.Val.snoc(X, w), W):
  match xs:
    case Nil{}:
      match W:
        case Nil{}:
          {==}
        case Con{y, ys}:
          Empty.absurd(Ats(Nil{}, kd, Cd.Val.snoc(X, w), Con{y, ys}), h)
    case Con{+x, +rest}:
      match W:
        case Nil{}:
          Empty.absurd(Ats(Con{x, rest}, kd, Cd.Val.snoc(X, w), Nil{}), h)
        case Con{+y, +ys}:
          (hx, hr) = h
          (V.atom.old(kd, X, x, w, y, hx), ats.old(rest, kd, X, ys, w, hr))

# the values W, the last one first, before the list v
def rb(W: List<&2, Cd.Val>, v: Cd.Val) -> Cd.Val:
  match W:
    case Nil{}:
      v
    case Con{w, ws}:
      rb(ws, Cd.Val.con{w, v})

def tr.rebuild(xs: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X0: Cd.Val, +X: Cd.Val, W: List<&2, Cd.Val>, +b: Cd.Atom, +v: Cd.Val, +n: Nat, +ops: List<&2, Nv.Op>,
  he: Ex(ops, kd, X0, X), +hn: {V.len(X) == n : Nat}, +hb: {Cd.Atom.val(kd, X, b) == Some{v} : Maybe<&2, Cd.Val>}, hw: Ats(xs, kd, X, W)) ->
  Tr(kd, X0, X, Nv.Ops.rebuild(xs, b, n, ops), rb(W, v)):
  match xs:
    case Nil{}:
      match W:
        case Nil{}:
          (X, he, V.ext.refl(X), hb, hn)
        case Con{y, ys}:
          Empty.absurd(Tr(kd, X0, X, Nv.Ops.rebuild(Nil{}, b, n, ops), rb(Con{y, ys}, v)), hw)
    case Con{+x, +rest}:
      match W:
        case Nil{}:
          Empty.absurd(Tr(kd, X0, X, Nv.Ops.rebuild(Con{x, rest}, b, n, ops), v), hw)
        case Con{+w, +ws}:
          (hx, hr) = hw
          tr.ext1(kd, X0, X, Cd.Val.con{w, v}, Nv.Ops.rebuild(rest, Cd.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops}), rb(ws, Cd.Val.con{w, v}),
            tr.rebuild(rest, kd, X0, Cd.Val.snoc(X, Cd.Val.con{w, v}), ws, Cd.Atom.loc{n}, Cd.Val.con{w, v}, 1n+n, Con{Nv.Op.con{x, b}, ops},
              (X, he, w, v, hx, hb, {==}),
              V.len.snoc2(X, Cd.Val.con{w, v}, n, hn), V.at.new2(X, Cd.Val.con{w, v}, n, hn), ats.old(rest, kd, X, ws, Cd.Val.con{w, v}, hr)))
