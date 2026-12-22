# Naive: the part of an environment that a mask picks
# ===================================================

import Base
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ./vals.bend as V
import ./ops.bend as O

# Picks
# -----

# the first value; the value of a variable with no binder when there is none
def hdv(v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.con{a, _}:
      a
    case _:
      Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}

def tlv(v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.con{_, b}:
      b
    case _:
      Cd.Val.nil{}

def pick.if(b: Bool, x: Cd.Val, r: Cd.Val) -> Cd.Val:
  match b:
    case True{}:
      Cd.Val.con{x, r}
    case False{}:
      r

# the values of vs that the mask s has
def pick(s: List<&2, Bool>, +vs: Cd.Val) -> Cd.Val:
  match s:
    case Nil{}:
      Cd.Val.nil{}
    case Con{b, xs}:
      pick.if(b, hdv(vs), pick(xs, tlv(vs)))

def nthv(i: Nat, vs: Cd.Val) -> Cd.Val:
  match i:
    case 0n:
      hdv(vs)
    case 1n+p:
      nthv(p, tlv(vs))

def or_comm(a: List<&2, Bool>, b: List<&2, Bool>) -> {Nv.Mask.or(a, b) == Nv.Mask.or(b, a) : List<&2, Bool>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      {==}
    case Con{x, xs} Nil{}:
      {==}
    case Con{True{}, +xs} Con{True{}, +ys}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{True{}, z}, Nv.Mask.or(xs, ys), Nv.Mask.or(ys, xs), or_comm(xs, ys))
    case Con{True{}, +xs} Con{False{}, +ys}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{True{}, z}, Nv.Mask.or(xs, ys), Nv.Mask.or(ys, xs), or_comm(xs, ys))
    case Con{False{}, +xs} Con{True{}, +ys}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{True{}, z}, Nv.Mask.or(xs, ys), Nv.Mask.or(ys, xs), or_comm(xs, ys))
    case Con{False{}, +xs} Con{False{}, +ys}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{False{}, z}, Nv.Mask.or(xs, ys), Nv.Mask.or(ys, xs), or_comm(xs, ys))

def nat.is_z(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+_:
      Empty

def nat.is_nz(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+_:
      Unit

def nat.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def nat.sz(-G: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> G:
  Empty.absurd(G, (%e : nat.is_nz(_); Unit{} : Empty))

def nat.zs(-G: Type, -n: Nat, e: {0n == 1n+n : Nat}) -> G:
  Empty.absurd(G, (%e : nat.is_z(_); Unit{} : Empty))

# with nothing to go, the whole part is a's
def pick.or(a: List<&2, Bool>, b: List<&2, Bool>, +vs: Cd.Val, h: {Nv.Mask.gone(a, b) == 0n : Nat}) ->
  {pick(Nv.Mask.or(a, b), vs) == pick(a, vs) : Cd.Val}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      nat.sz({pick(Con{y, ys}, vs) == Cd.Val.nil{} : Cd.Val}, 0n, h)
    case Con{x, xs} Nil{}:
      {==}
    case Con{True{}, +xs} Con{+y, +ys}:
      Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.con{hdv(vs), z}, pick(Nv.Mask.or(xs, ys), tlv(vs)), pick(xs, tlv(vs)), pick.or(xs, ys, tlv(vs), h))
    case Con{False{}, +xs} Con{True{}, +ys}:
      nat.sz({Cd.Val.con{hdv(vs), pick(Nv.Mask.or(xs, ys), tlv(vs))} == pick(xs, tlv(vs)) : Cd.Val}, Nv.Mask.gone(xs, ys), h)
    case Con{False{}, +xs} Con{False{}, +ys}:
      pick.or(xs, ys, tlv(vs), h)

# Parts
# -----

def tg(a: List<&2, Bool>, b: List<&2, Bool>, r: Nat, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +W: List<&2, Cd.Val>, +e: Cd.Atom, +n: Nat,
  +ops: List<&2, Nv.Op>, +xs: List<&2, Cd.Atom>, +X0: Cd.Val, +X: Cd.Val,
  +hg: {Nv.Mask.gone(a, b) == r : Nat},
  +he: O.Ex(ops, kd, X0, X), +hn: {V.len(X) == n : Nat},
  +hb: {Cd.Atom.val(kd, X, e) == Some{pick(Nv.Mask.or(a, b), vs)} : Maybe<&2, Cd.Val>}, +hw: O.Ats(xs, kd, X, W)) ->
  O.Tr(kd, X0, X, Nv.Ops.trim.go(a, b, r, e, n, ops, xs), O.rb(W, pick(a, vs))):
  match a b r:
    case +a0 +b0 0n:
      O.tr.val(kd, X0, X, Nv.Ops.rebuild(xs, e, n, ops), O.rb(W, pick(Nv.Mask.or(a0, b0), vs)), O.rb(W, pick(a0, vs)),
        Equal.cong(Cd.Val, Cd.Val, z => O.rb(W, z), pick(Nv.Mask.or(a0, b0), vs), pick(a0, vs), pick.or(a0, b0, vs, hg)),
        O.tr.rebuild(xs, kd, X0, X, W, e, pick(Nv.Mask.or(a0, b0), vs), n, ops, he, hn, hb, hw))
    case Nil{} b0 1n+r2:
      O.tr.rebuild(xs, kd, X0, X, W, Cd.Atom.nil{}, Cd.Val.nil{}, n, ops, he, hn, {==}, hw)
    case Con{+x, +a2} Nil{} 1n+r2:
      nat.zs(O.Tr(kd, X0, X, Nv.Ops.trim.go(Con{x, a2}, Nil{}, 1n+r2, e, n, ops, xs), O.rb(W, pick(Con{x, a2}, vs))), r2, hg)
    case Con{True{}, +a2} Con{+y, +b2} 1n+r2:
      +t = pick(Nv.Mask.or(a2, b2), tlv(vs))
      +X1 = Cd.Val.snoc(X, hdv(vs))
      +n1 = V.len.snoc2(X, hdv(vs), n, hn)
      O.tr.ext2(kd, X0, X, hdv(vs), t, Nv.Ops.trim.go(a2, b2, 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}), O.rb(W, pick(Con{True{}, a2}, vs)),
        tg(a2, b2, 1n+r2, kd, tlv(vs), Con{hdv(vs), W}, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}, X0, Cd.Val.snoc(X1, t),
          hg, (X, he, hdv(vs), t, hb, {==}), V.len.snoc2(X1, t, 1n+n, n1), V.at.new2(X1, t, 1n+n, n1),
          (V.atom.old(kd, X1, Cd.Atom.loc{n}, t, hdv(vs), V.at.new2(X, hdv(vs), n, hn)),
           O.ats.old(xs, kd, X1, W, t, O.ats.old(xs, kd, X, W, hdv(vs), hw)))))
    case Con{False{}, +a2} Con{True{}, +b2} 1n+r2:
      +t = pick(Nv.Mask.or(a2, b2), tlv(vs))
      +X1 = Cd.Val.snoc(X, hdv(vs))
      +n1 = V.len.snoc2(X, hdv(vs), n, hn)
      O.tr.ext2(kd, X0, X, hdv(vs), t, Nv.Ops.trim.go(a2, b2, r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs), O.rb(W, pick(Con{False{}, a2}, vs)),
        tg(a2, b2, r2, kd, tlv(vs), W, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs, X0, Cd.Val.snoc(X1, t),
          Equal.cong(Nat, Nat, nat.pred, 1n+Nv.Mask.gone(a2, b2), 1n+r2, hg),
          (X, he, hdv(vs), t, hb, {==}), V.len.snoc2(X1, t, 1n+n, n1), V.at.new2(X1, t, 1n+n, n1),
          O.ats.old(xs, kd, X1, W, t, O.ats.old(xs, kd, X, W, hdv(vs), hw))))
    case Con{False{}, +a2} Con{False{}, +b2} 1n+r2:
      tg(a2, b2, 1n+r2, kd, tlv(vs), W, e, n, ops, xs, X0, X, hg, he, hn, hb, hw)

# the environment of a code: the list a; when arguments wait, also their list p,
# and Z
def env2(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, Z: Cd.Val, a: Cd.Val, p: Cd.Val) -> Cd.Val:
  match ds:
    case Nil{}:
      match me:
        case None{}:
          Cd.Val.con{a, Cd.Val.nil{}}
        case Some{_}:
          Cd.Val.con{a, Cd.Val.con{p, Cd.Val.con{Z, Cd.Val.nil{}}}}
    case Con{_, _}:
      Cd.Val.con{a, Cd.Val.con{p, Cd.Val.con{Z, Cd.Val.nil{}}}}

def PV2(-kd: List<&2, Cd.Def>, -X: Cd.Val, -p: Cd.Atom, -r: Cd.Val, -Z: Cd.Val) -> Data:
  K.P2({Cd.Atom.val(kd, X, p) == Some{r} : Maybe<&2, Cd.Val>}, {Cd.Atom.val(kd, X, Nv.Atom.all()) == Some{Z} : Maybe<&2, Cd.Val>})

# the atom p has the value r, and the value 2 is Z, when arguments wait
def PV(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -Z: Cd.Val, -kd: List<&2, Cd.Def>, -X: Cd.Val, -p: Cd.Atom, -r: Cd.Val) -> Data:
  match ds:
    case Nil{}:
      match me:
        case None{}:
          {True{} == True{} : Bool}
        case Some{_}:
          PV2(kd, X, p, r, Z)
    case Con{_, _}:
      PV2(kd, X, p, r, Z)

def pv2.ext(+kd: List<&2, Cd.Def>, +X: Cd.Val, -Y: Cd.Val, +p: Cd.Atom, -r: Cd.Val, -Z: Cd.Val, +x: V.Ext(X, Y), h: PV2(kd, X, p, r, Z)) -> PV2(kd, Y, p, r, Z):
  (hp, hz) = h
  (V.atom.ext(kd, X, Y, p, r, x, hp), V.atom.ext(kd, X, Y, Nv.Atom.all(), Z, x, hz))

def pv.ext(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -Z: Cd.Val, +kd: List<&2, Cd.Def>, +X: Cd.Val, -Y: Cd.Val, +p: Cd.Atom, -r: Cd.Val, x: V.Ext(X, Y), h: PV(ds, me, Z, kd, X, p, r)) ->
  PV(ds, me, Z, kd, Y, p, r):
  match ds:
    case Nil{}:
      match me:
        case None{}:
          {==}
        case Some{_}:
          pv2.ext(kd, X, Y, p, r, Z, x, h)
    case Con{_, _}:
      pv2.ext(kd, X, Y, p, r, Z, x, h)

# a cut to three values
def cut3.step(+kd: List<&2, Cd.Def>, +X: Cd.Val, +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, +v: Cd.Val, +r: Cd.Val, +Z: Cd.Val, +fs: List<&2, Cd.Frame>,
  ha: {Cd.Atom.val(kd, X, a) == Some{v} : Maybe<&2, Cd.Val>}, h: PV2(kd, X, p, r, Z)) ->
  {Cd.State.run(1n, kd, Cd.Step.next{Cd.State{Cd.Code.cut{[a, p, Nv.Atom.all()], c}, X, fs}}) ==
    Cd.Step.next{Cd.State{c, Cd.Val.con{v, Cd.Val.con{r, Cd.Val.con{Z, Cd.Val.nil{}}}}, fs}} : Cd.Step}:
  (hp, hz) = h
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, a), Some{v}, ha) :
    {Cd.Step.with(Cd.Atom.vals.con(_, Cd.Atom.vals.con(Cd.Atom.val(kd, X, p), Cd.Atom.vals.con(Cd.Atom.val(kd, X, Nv.Atom.all()), Some{Cd.Val.nil{}}))), vs => Cd.Step.next{Cd.State{c, vs, fs}}) ==
      Cd.Step.next{Cd.State{c, Cd.Val.con{v, Cd.Val.con{r, Cd.Val.con{Z, Cd.Val.nil{}}}}, fs}} : Cd.Step}
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, p), Some{r}, hp) :
    {Cd.Step.with(Cd.Atom.vals.con(Some{v}, Cd.Atom.vals.con(_, Cd.Atom.vals.con(Cd.Atom.val(kd, X, Nv.Atom.all()), Some{Cd.Val.nil{}}))), vs => Cd.Step.next{Cd.State{c, vs, fs}}) ==
      Cd.Step.next{Cd.State{c, Cd.Val.con{v, Cd.Val.con{r, Cd.Val.con{Z, Cd.Val.nil{}}}}, fs}} : Cd.Step}
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, Nv.Atom.all()), Some{Z}, hz) :
    {Cd.Step.with(Cd.Atom.vals.con(Some{v}, Cd.Atom.vals.con(Some{r}, Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}))), vs => Cd.Step.next{Cd.State{c, vs, fs}}) ==
      Cd.Step.next{Cd.State{c, Cd.Val.con{v, Cd.Val.con{r, Cd.Val.con{Z, Cd.Val.nil{}}}}, fs}} : Cd.Step}
  {==}

def enter.step(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +kd: List<&2, Cd.Def>, +X: Cd.Val, +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, +v: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  ha: {Cd.Atom.val(kd, X, a) == Some{v} : Maybe<&2, Cd.Val>}, hp: PV(ds, me, Z, kd, X, p, r)) ->
  {Cd.State.run(1n, kd, Cd.Step.next{Cd.State{Nv.Code.enter(ds, me, a, p, c), X, fs}}) == Cd.Step.next{Cd.State{c, env2(ds, me, Z, v, r), fs}} : Cd.Step}:
  match ds:
    case Nil{}:
      match me:
        case None{}:
          %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, a), Some{v}, ha) :
            {Cd.Step.with(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), vs => Cd.Step.next{Cd.State{c, vs, fs}}) == Cd.Step.next{Cd.State{c, Cd.Val.con{v, Cd.Val.nil{}}, fs}} : Cd.Step}
          {==}
        case Some{_}:
          cut3.step(kd, X, a, p, c, v, r, Z, fs, ha, hp)
    case Con{_, _}:
      cut3.step(kd, X, a, p, c, v, r, Z, fs, ha, hp)

def enter.mid(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -a: Cd.Atom, -p: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: Cd.Val, -fs: List<&2, Cd.Frame>) ->
  {Sp.State.words(kd, Cd.State{Nv.Code.enter(ds, me, a, p, c), X, fs}) == None{} : Maybe<&2, Nat>}:
  match ds me:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      {==}
    case Con{_, _} _:
      {==}

def enter.run(+ds: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +kd: List<&2, Cd.Def>, +X: Cd.Val, +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, +v: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  ha: {Cd.Atom.val(kd, X, a) == Some{v} : Maybe<&2, Cd.Val>}, hp: PV(ds, me, Z, kd, X, p, r)) ->
  {K.path(1n, kd, Cd.Step.next{Cd.State{Nv.Code.enter(ds, me, a, p, c), X, fs}}) == K.At{Cd.Step.next{Cd.State{c, env2(ds, me, Z, v, r), fs}}, 0n} : K.At}:
  K.one(kd, Cd.State{Nv.Code.enter(ds, me, a, p, c), X, fs}, Cd.Step.next{Cd.State{c, env2(ds, me, Z, v, r), fs}}, enter.step(ds, me, Z, kd, X, a, p, c, v, r, fs, ha, hp), enter.mid(ds, me, a, p, c, kd, X, fs))

# the instructions of o, then a cut to its list and p
def enter.tr(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, o: Nv.Ops, +ds: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +X: Cd.Val, +p: Cd.Atom, +c: Cd.Code, +v: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  h: O.Tr(kd, X, X, o, v), hp: PV(ds, me, Z, kd, X, p, r)) ->
  K.KR(kd, Cd.Step.next{Cd.State{Nv.Ops.enter(me, o, ds, p, c), X, fs}}, Cd.Step.next{Cd.State{c, env2(ds, me, Z, v, r), fs}}):
  match o:
    case Nv.Ops{+ops, +a, +n}:
      (+Y, he, hx, ha, hn) = h
      K.kr.trans(kd, Cd.Step.next{Cd.State{Nv.Ops.code(ops, Nv.Code.enter(ds, me, a, p, c)), X, fs}}, Cd.Step.next{Cd.State{Nv.Code.enter(ds, me, a, p, c), Y, fs}},
        Cd.Step.next{Cd.State{c, env2(ds, me, Z, v, r), fs}},
        O.ex.run(ops, kd, X, Y, Nv.Code.enter(ds, me, a, p, c), fs, he),
        (1n, enter.run(ds, me, Z, kd, Y, a, p, c, v, r, fs, ha, pv.ext(ds, me, Z, kd, X, Y, p, r, hx, hp))))

# Ops.trim takes the part a of the list e
def tr.trim(+a: List<&2, Bool>, +b: List<&2, Bool>, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: Cd.Val, +X: Cd.Val,
  he: O.Ex(ops, kd, X0, X), hn: {V.len(X) == n : Nat}, hb: {Cd.Atom.val(kd, X, e) == Some{pick(Nv.Mask.or(a, b), vs)} : Maybe<&2, Cd.Val>}) ->
  O.Tr(kd, X0, X, Nv.Ops.trim(a, b, e, n, ops), pick(a, vs)):
  tg(a, b, Nv.Mask.gone(a, b), kd, vs, Nil{}, e, n, ops, Nil{}, X0, X, {==}, he, hn, hb, {==})

# Code.trim: c with the part a of the list e, and with p
def trim.run(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code,
  +kd: List<&2, Cd.Def>, +X: Cd.Val, +vs: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  hn: {V.len(X) == n : Nat}, hb: {Cd.Atom.val(kd, X, e) == Some{pick(Nv.Mask.or(a, b), vs)} : Maybe<&2, Cd.Val>}, hp: PV(ds, me, Z, kd, X, p, r)) ->
  K.KR(kd, Cd.Step.next{Cd.State{Nv.Code.trim(me, a, b, e, n, ds, p, c), X, fs}}, Cd.Step.next{Cd.State{c, env2(ds, me, Z, pick(a, vs), r), fs}}):
  enter.tr(me, Z, Nv.Ops.trim(a, b, e, n, Nil{}), ds, kd, X, p, c, pick(a, vs), r, fs, tr.trim(a, b, kd, vs, e, n, Nil{}, X, X, {==}, hn, hb), hp)

# an environment of one list
def en1(a: Cd.Val) -> Cd.Val:
  Cd.Val.con{a, Cd.Val.nil{}}

def push.step(+f: Cd.Code, +x: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: Cd.Val, +v: Cd.Val, +fs: List<&2, Cd.Frame>,
  hx: {Cd.Atom.val(kd, X, x) == Some{v} : Maybe<&2, Cd.Val>}) ->
  {Cd.State.run(1n, kd, Cd.Step.next{Cd.State{Cd.Code.push{f, [x], c}, X, fs}}) == Cd.Step.next{Cd.State{c, X, Con{Cd.Frame{f, en1(v)}, fs}}} : Cd.Step}:
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, x), Some{v}, hx) :
    {Cd.Step.with(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), vs => Cd.Step.next{Cd.State{c, X, Con{Cd.Frame{f, vs}, fs}}}) == Cd.Step.next{Cd.State{c, X, Con{Cd.Frame{f, en1(v)}, fs}}} : Cd.Step}
  {==}

def push.run(+f: Cd.Code, +x: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: Cd.Val, +v: Cd.Val, +fs: List<&2, Cd.Frame>,
  hx: {Cd.Atom.val(kd, X, x) == Some{v} : Maybe<&2, Cd.Val>}) ->
  {K.path(1n, kd, Cd.Step.next{Cd.State{Cd.Code.push{f, [x], c}, X, fs}}) == K.At{Cd.Step.next{Cd.State{c, X, Con{Cd.Frame{f, en1(v)}, fs}}}, 0n} : K.At}:
  K.one(kd, Cd.State{Cd.Code.push{f, [x], c}, X, fs}, Cd.Step.next{Cd.State{c, X, Con{Cd.Frame{f, en1(v)}, fs}}}, push.step(f, x, c, kd, X, v, fs, hx), {==})

def wait.tr(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  h: O.Tr(kd, en1(pick(Nv.Mask.or(a, b), vs)), en1(pick(Nv.Mask.or(a, b), vs)), o, pick(a, vs))) ->
  K.KR1(kd, Cd.Step.next{Cd.State{Nv.Code.wait.of(o, a, b, f, c), en1(pick(Nv.Mask.or(a, b), vs)), fs}},
    Cd.Step.next{Cd.State{c, en1(pick(b, vs)), Con{Cd.Frame{f, en1(pick(a, vs))}, fs}}}):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      (+Y, he, +hx, ha, hn) = h
      +E = en1(pick(Nv.Mask.or(a, b), vs))
      +c2 = Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)
      +fs2 = {Con{Cd.Frame{f, en1(pick(a, vs))}, fs} : List<&2, Cd.Frame>}
      K.kr.trans2(kd, Cd.Step.next{Cd.State{Nv.Ops.code(ops, Cd.Code.push{f, [x], c2}), E, fs}}, Cd.Step.next{Cd.State{Cd.Code.push{f, [x], c2}, Y, fs}},
        Cd.Step.next{Cd.State{c, en1(pick(b, vs)), fs2}},
        O.ex.run(ops, kd, E, Y, Cd.Code.push{f, [x], c2}, fs, he),
        K.kr.trans1(kd, Cd.Step.next{Cd.State{Cd.Code.push{f, [x], c2}, Y, fs}}, Cd.Step.next{Cd.State{c2, Y, fs2}}, Cd.Step.next{Cd.State{c, en1(pick(b, vs)), fs2}},
          (0n, push.run(f, x, c2, kd, Y, pick(a, vs), fs, ha)),
          trim.run(None{}, Cd.Val.nil{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c, kd, Y, vs, Cd.Val.nil{}, fs2, hn,
            (%or_comm(a, b) : {Cd.Atom.val(kd, Y, Nv.Atom.e()) == Some{pick(_, vs)} : Maybe<&2, Cd.Val>};
             V.atom.ext(kd, E, Y, Nv.Atom.e(), pick(Nv.Mask.or(a, b), vs), hx, {==}) : {Cd.Atom.val(kd, Y, Nv.Atom.e()) == Some{pick(Nv.Mask.or(b, a), vs)} : Maybe<&2, Cd.Val>}),
            {==})))

# Code.wait: c with the part b, under a frame of the code f that has the part a
def wait.run(+a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, Cd.Step.next{Cd.State{Nv.Code.wait(a, b, f, c), en1(pick(Nv.Mask.or(a, b), vs)), fs}},
    Cd.Step.next{Cd.State{c, en1(pick(b, vs)), Con{Cd.Frame{f, en1(pick(a, vs))}, fs}}}):
  +E = en1(pick(Nv.Mask.or(a, b), vs))
  wait.tr(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c, kd, vs, fs,
    tr.trim(a, b, kd, vs, Nv.Atom.e(), 1n, Nil{}, E, E, {==}, {==}, {==}))

# the same, when the environment has the two masks in the other order
def wait.run2(+a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, Cd.Step.next{Cd.State{Nv.Code.wait(a, b, f, c), en1(pick(Nv.Mask.or(b, a), vs)), fs}},
    Cd.Step.next{Cd.State{c, en1(pick(b, vs)), Con{Cd.Frame{f, en1(pick(a, vs))}, fs}}}):
  %or_comm(a, b) : K.KR1(kd, Cd.Step.next{Cd.State{Nv.Code.wait(a, b, f, c), en1(pick(_, vs)), fs}},
    Cd.Step.next{Cd.State{c, en1(pick(b, vs)), Con{Cd.Frame{f, en1(pick(a, vs))}, fs}}})
  wait.run(a, b, f, c, kd, vs, fs)

# Entries
# -------

# v is the entry p of the list l
def Nth(p: Nat, -l: Cd.Val, -v: Cd.Val) -> Data:
  match p:
    case 0n:
      Sigma<&2, &2, Cd.Val, vs => {l == Cd.Val.con{v, vs} : Cd.Val}>
    case 1n+q:
      Sigma<&2, &2, Cd.Val, w => Sigma<&2, &2, Cd.Val, vs => K.P2({l == Cd.Val.con{w, vs} : Cd.Val}, Nth(q, vs, v))>>

def pick.one(i: Nat, +vs: Cd.Val) -> {pick(Nv.Mask.one(i), vs) == Cd.Val.con{nthv(i, vs), Cd.Val.nil{}} : Cd.Val}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      pick.one(p, tlv(vs))

def nth.pick(s: List<&2, Bool>, +i: Nat, +vs: Cd.Val) -> Nth(Nv.Mask.rank(s, i), pick(Nv.Mask.or(s, Nv.Mask.one(i)), vs), nthv(i, vs)):
  match s i:
    case Nil{} +j:
      (Cd.Val.nil{}, pick.one(j, vs))
    case Con{True{}, +xs} 0n:
      (pick(Nv.Mask.or(xs, Nil{}), tlv(vs)), {==})
    case Con{False{}, +xs} 0n:
      (pick(Nv.Mask.or(xs, Nil{}), tlv(vs)), {==})
    case Con{True{}, +xs} 1n++p:
      (hdv(vs), pick(Nv.Mask.or(xs, Nv.Mask.one(p)), tlv(vs)), {==}, nth.pick(xs, p, tlv(vs)))
    case Con{False{}, +xs} 1n++p:
      nth.pick(xs, p, tlv(vs))

def tr.entry(p: Nat, +kd: List<&2, Cd.Def>, +X0: Cd.Val, +X: Cd.Val, +e: Cd.Atom, +l: Cd.Val, +v: Cd.Val, +n: Nat, +ops: List<&2, Nv.Op>,
  he: O.Ex(ops, kd, X0, X), +hn: {V.len(X) == n : Nat}, +ha: {Cd.Atom.val(kd, X, e) == Some{l} : Maybe<&2, Cd.Val>}, h: Nth(p, l, v)) ->
  O.Tr(kd, X0, X, Nv.Ops.entry(p, e, n, ops), v):
  match p:
    case 0n:
      (+vs, g) = h
      +n1 = V.len.snoc2(X, v, n, hn)
      O.tr.ext2(kd, X0, X, v, vs, Nv.Ops{Con{Nv.Op.open{e}, ops}, Cd.Atom.loc{n}, 2n+n}, v,
        (Cd.Val.snoc(Cd.Val.snoc(X, v), vs), (X, he, v, vs, (%g : {Cd.Atom.val(kd, X, e) == Some{_} : Maybe<&2, Cd.Val>}; ha : {Cd.Atom.val(kd, X, e) == Some{Cd.Val.con{v, vs}} : Maybe<&2, Cd.Val>}), {==}),
         V.ext.refl(Cd.Val.snoc(Cd.Val.snoc(X, v), vs)), V.atom.old(kd, Cd.Val.snoc(X, v), Cd.Atom.loc{n}, vs, v, V.at.new2(X, v, n, hn)), V.len.snoc2(Cd.Val.snoc(X, v), vs, 1n+n, n1)))
    case 1n+q:
      (+w, +vs, g, r) = h
      +n1 = V.len.snoc2(X, w, n, hn)
      O.tr.ext2(kd, X0, X, w, vs, Nv.Ops.entry(q, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}), v,
        tr.entry(q, kd, X0, Cd.Val.snoc(Cd.Val.snoc(X, w), vs), Cd.Atom.loc{1n+n}, vs, v, 2n+n, Con{Nv.Op.open{e}, ops},
          (X, he, w, vs, (%g : {Cd.Atom.val(kd, X, e) == Some{_} : Maybe<&2, Cd.Val>}; ha : {Cd.Atom.val(kd, X, e) == Some{Cd.Val.con{w, vs}} : Maybe<&2, Cd.Val>}), {==}),
          V.len.snoc2(Cd.Val.snoc(X, w), vs, 1n+n, n1), V.at.new2(Cd.Val.snoc(X, w), vs, 1n+n, n1), r))

# the part of a and b, as that of b and a
def or_some(+a: List<&2, Bool>, +b: List<&2, Bool>, +vs: Cd.Val) ->
  {Some{pick(Nv.Mask.or(a, b), vs)} == Some{pick(Nv.Mask.or(b, a), vs)} : Maybe<&2, Cd.Val>}:
  %or_comm(a, b) : {Some{pick(Nv.Mask.or(a, b), vs)} == Some{pick(_, vs)} : Maybe<&2, Cd.Val>}
  {==}
