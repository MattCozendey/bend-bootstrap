# Naive: what the code of each node of a case tree does
# =====================================================
#
# The node's code runs in the environment of its environment list, the part of
# vs that it needs, and of the pending list. A child's code c is any.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./vals.bend as V
import ./ops.bend as O
import ./pick.bend as P

# Notations
# ---------

def St(c: Cd.Code, X: Cd.Val, fs: List<&2, Cd.Frame>) -> Cd.Step:
  Cd.Step.next{Cd.State{c, X, fs}}

# the mask of a code
def ms(o: Nv.Out) -> List<&2, Bool>:
  match o:
    case Nv.Out{s, _, _, _, _}:
      s

# the raw code
def rw(o: Nv.Out) -> Cd.Code:
  match o:
    case Nv.Out{_, _, r, _, _}:
      r

# the environment of a code with waiting arguments
def en2(Z: Cd.Val, a: Cd.Val, p: Cd.Val) -> Cd.Val:
  Cd.Val.con{a, Cd.Val.con{p, Cd.Val.con{Z, Cd.Val.nil{}}}}

# the label of an argument
def fl(dead: Bool) -> Cd.Val:
  Cd.Val.lab{Cd.Name.quan(dead)}

# an argument before the pending list r
def ar(dead: Bool, x: Cd.Val, r: Cd.Val) -> Cd.Val:
  Cd.Val.con{fl(dead), Cd.Val.con{x, r}}

# the check of a binder of the quantity q
def fits(q: Bk.Quan, x: Cd.Val) -> Bool:
  match q:
    case Bk.Quan.Q2{}:
      Cd.Val.is_data(x)
    case _:
      True{}

# Binders
# -------

def data.run(q: Bk.Quan, +kd: List<&2, Cd.Def>, +X: Cd.Val, +x: Cd.Atom, +v: Cd.Val, +c: Cd.Code, +fs: List<&2, Cd.Frame>,
  hx: {Cd.Atom.val(kd, X, x) == Some{v} : Maybe<&2, Cd.Val>}, hq: {fits(q, v) == True{} : Bool}) ->
  K.KR(kd, St(Nv.Lam.data(q, x, c), X, fs), St(c, X, fs)):
  match q:
    case Bk.Quan.Q0{}:
      (0n, {==})
    case Bk.Quan.Q1{}:
      (0n, {==})
    case Bk.Quan.Q2{}:
      (1n, K.one(kd, Cd.State{Cd.Code.data{x, c}, X, fs}, St(c, X, fs), (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, x), Some{v}, hx) :
          {Cd.Step.with(_, z => Cd.Step.if(Cd.Val.is_data(z), Cd.State{c, X, fs})) == St(c, X, fs) : Cd.Step};
        (%Equal.sym(Bool, Cd.Val.is_data(v), True{}, hq) : {Cd.Step.if(_, Cd.State{c, X, fs}) == St(c, X, fs) : Cd.Step}; {==})
        : {Cd.State.run(1n, kd, St(Cd.Code.data{x, c}, X, fs)) == St(c, X, fs) : Cd.Step}), {==}))

def data.stuck(q: Bk.Quan, +kd: List<&2, Cd.Def>, +X: Cd.Val, +x: Cd.Atom, +v: Cd.Val, +c: Cd.Code, +fs: List<&2, Cd.Frame>,
  hx: {Cd.Atom.val(kd, X, x) == Some{v} : Maybe<&2, Cd.Val>}, hq: {fits(q, v) == False{} : Bool}) ->
  K.KR(kd, St(Nv.Lam.data(q, x, c), X, fs), Cd.Step.stuck{}):
  match q:
    case Bk.Quan.Q0{}:
      K.ft(K.KR(kd, St(c, X, fs), Cd.Step.stuck{}), hq)
    case Bk.Quan.Q1{}:
      K.ft(K.KR(kd, St(c, X, fs), Cd.Step.stuck{}), hq)
    case Bk.Quan.Q2{}:
      (1n, K.one(kd, Cd.State{Cd.Code.data{x, c}, X, fs}, Cd.Step.stuck{}, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, x), Some{v}, hx) :
          {Cd.Step.with(_, z => Cd.Step.if(Cd.Val.is_data(z), Cd.State{c, X, fs})) == Cd.Step.stuck{} : Cd.Step};
        (%Equal.sym(Bool, Cd.Val.is_data(v), False{}, hq) : {Cd.Step.if(_, Cd.State{c, X, fs}) == Cd.Step.stuck{} : Cd.Step}; {==})
        : {Cd.State.run(1n, kd, St(Cd.Code.data{x, c}, X, fs)) == Cd.Step.stuck{} : Cd.Step}), {==}))

def tr.bind(s: List<&2, Bool>, +kd: List<&2, Cd.Def>, +X: Cd.Val, +x: Cd.Atom, +e: Cd.Atom, +n: Nat, +v: Cd.Val, +vs: Cd.Val,
  hn: {V.len(X) == n : Nat}, hx: {Cd.Atom.val(kd, X, x) == Some{v} : Maybe<&2, Cd.Val>},
  he: {Cd.Atom.val(kd, X, e) == Some{P.pick(Nv.Mask.tail(s), vs)} : Maybe<&2, Cd.Val>}) ->
  O.Tr(kd, X, X, Nv.Ops.bind(Nv.Mask.head(s), x, e, n, Nil{}), P.pick(s, Cd.Val.con{v, vs})):
  match s:
    case Nil{}:
      (X, {==}, V.ext.refl(X), he, hn)
    case Con{True{}, +s2}:
      +w = {Cd.Val.con{v, P.pick(s2, vs)} : Cd.Val}
      +hn1 = hn
      (Cd.Val.snoc(X, w), (X, {==}, v, P.pick(s2, vs), hx, he, {==}), V.ext.con(X, w, Cd.Val.snoc(X, w), V.ext.refl(Cd.Val.snoc(X, w))),
        V.at.new2(X, w, n, hn1), V.len.snoc2(X, w, n, hn1))
    case Con{False{}, +s2}:
      (X, {==}, V.ext.refl(X), he, hn)

# Lam.bind: the body c, with the value v of x as its variable 0
def bind.run(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +q: Bk.Quan, +s: List<&2, Bool>, +x: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code,
  +kd: List<&2, Cd.Def>, +X: Cd.Val, +v: Cd.Val, +vs: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  hn: {V.len(X) == n : Nat}, +hx: {Cd.Atom.val(kd, X, x) == Some{v} : Maybe<&2, Cd.Val>},
  he: {Cd.Val.at(X, 0n) == Some{P.pick(Nv.Mask.tail(s), vs)} : Maybe<&2, Cd.Val>}, hp: P.PV(ds, me, Z, kd, X, p, r), hq: {fits(q, v) == True{} : Bool}) ->
  K.KR(kd, St(Nv.Lam.bind(me, q, s, x, n, ds, p, c), X, fs), St(c, P.env2(ds, me, Z, P.pick(s, Cd.Val.con{v, vs}), r), fs)):
  +c1 = Nv.Ops.enter(me, Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), ds, p, c)
  K.kr.trans(kd, St(Nv.Lam.data(q, x, c1), X, fs), St(c1, X, fs), St(c, P.env2(ds, me, Z, P.pick(s, Cd.Val.con{v, vs}), r), fs),
    data.run(q, kd, X, x, v, c1, fs, hx, hq),
    P.enter.tr(me, Z, Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), ds, kd, X, p, c, P.pick(s, Cd.Val.con{v, vs}), r, fs,
      tr.bind(s, kd, X, x, Nv.Atom.e(), n, v, vs, hn, hx, he), hp))

def pv.mk(ds: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -Z: Cd.Val, -kd: List<&2, Cd.Def>, -X: Cd.Val, -p: Cd.Atom, -r: Cd.Val, h: P.PV2(kd, X, p, r, Z)) ->
  P.PV(ds, me, Z, kd, X, p, r):
  match ds:
    case Nil{}:
      match me:
        case None{}:
          {==}
        case Some{_}:
          h
    case Con{_, _}:
      h

# Lam
# ---

def lam.arg.go(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +E: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, St(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), en2(Z, E, ar(Cd.Quan.is_dead(q), x, r)), fs),
    St(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c),
      Cd.Val.con{E, Cd.Val.con{ar(Cd.Quan.is_dead(q), x, r), Cd.Val.con{Z, Cd.Val.con{fl(Cd.Quan.is_dead(q)), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}}}, fs)):
  match q:
    case Bk.Quan.Q0{}:
      (2n, {==})
    case Bk.Quan.Q1{}:
      (2n, {==})
    case Bk.Quan.Q2{}:
      (2n, {==})

def lam.arg(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hq: {fits(q, x) == True{} : Bool}) ->
  K.KR1(kd, St(Nv.Out.code(Nv.Lam.out(me, Con{Nv.Pend.arg{t}, rest}, q, o)), en2(Z, P.pick(ms(Nv.Lam.out(me, Con{Nv.Pend.arg{t}, rest}, q, o)), vs), ar(Cd.Quan.is_dead(q), x, r)), fs),
    St(Nv.Out.code(o), P.env2(rest, me, Z, P.pick(ms(o), Cd.Val.con{x, vs}), r), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      +PL = ar(Cd.Quan.is_dead(q), x, r)
      +X = {Cd.Val.con{E, Cd.Val.con{PL, Cd.Val.con{Z, Cd.Val.con{fl(Cd.Quan.is_dead(q)), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}}} : Cd.Val}
      +c1 = Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)
      K.kr.trans1(kd, St(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), en2(Z, E, PL), fs), St(c1, X, fs), St(c, P.env2(rest, me, Z, P.pick(s, Cd.Val.con{x, vs}), r), fs),
        lam.arg.go(me, Z, q, t, rest, s, c, kd, x, r, E, fs),
        bind.run(me, Z, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c, kd, X, x, vs, r, fs, {==}, {==}, {==}, pv.mk(rest, me, Z, kd, X, Cd.Atom.loc{6n}, r, ({==}, {==})), hq))

# the code of o, with the pending list p, goes to the step t
def KN(-Z: Cd.Val, -kd: List<&2, Cd.Def>, -o: Nv.Out, -vs: Cd.Val, -p: Cd.Val, -fs: List<&2, Cd.Frame>, -t: Cd.Step) -> Data:
  K.KR1(kd, St(Nv.Out.code(o), en2(Z, P.pick(ms(o), vs), p), fs), t)

def lam.arg.stuck(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, q: Bk.Quan, d: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)) == False{} : Bool}) ->
  KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.arg{t}, rest}, q, o), vs, ar(d, x, r), fs, Cd.Step.stuck{}):
  match q d o:
    case Bk.Quan.Q0{} True{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.arg{t}, rest}, Bk.Quan.Q0{}, Nv.Out{s, c, z0, z1, z2}), vs, ar(True{}, x, r), fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q0{} False{} Nv.Out{s, c, _, _, _}:
      (2n, {==})
    case Bk.Quan.Q1{} True{} Nv.Out{s, c, _, _, _}:
      (2n, {==})
    case Bk.Quan.Q1{} False{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.arg{t}, rest}, Bk.Quan.Q1{}, Nv.Out{s, c, z0, z1, z2}), vs, ar(False{}, x, r), fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q2{} True{} Nv.Out{s, c, _, _, _}:
      (2n, {==})
    case Bk.Quan.Q2{} False{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.arg{t}, rest}, Bk.Quan.Q2{}, Nv.Out{s, c, z0, z1, z2}), vs, ar(False{}, x, r), fs, Cd.Step.stuck{}), hd)

def lam.arg.data(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hq: {fits(q, x) == False{} : Bool}) ->
  KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.arg{t}, rest}, q, o), vs, ar(Cd.Quan.is_dead(q), x, r), fs, Cd.Step.stuck{}):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      +PL = ar(Cd.Quan.is_dead(q), x, r)
      +X = {Cd.Val.con{E, Cd.Val.con{PL, Cd.Val.con{Z, Cd.Val.con{fl(Cd.Quan.is_dead(q)), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}}} : Cd.Val}
      +c1 = Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)
      K.kr.trans1(kd, St(Nv.Lam.code(me, q, Con{Nv.Pend.arg{t}, rest}, s, c), en2(Z, E, PL), fs), St(c1, X, fs), Cd.Step.stuck{},
        lam.arg.go(me, Z, q, t, rest, s, c, kd, x, r, E, fs),
        data.stuck(q, kd, X, Cd.Atom.loc{5n}, x, Nv.Ops.enter(me, Nv.Ops.bind(Nv.Mask.head(s), Cd.Atom.loc{5n}, Nv.Atom.e(), 7n, Nil{}), rest, Cd.Atom.loc{6n}, c), fs, {==}, hq))

# the environment of a Lam that takes the first component of a pair
def two.X(Z: Cd.Val, E: Cd.Val, +rq: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val) -> Cd.Val:
  Cd.Val.con{E, Cd.Val.con{Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, Cd.Val.con{Z, Cd.Val.con{Cd.Val.tup{rq, a, b}, Cd.Val.con{r, Cd.Val.con{a, Cd.Val.con{b,
    Cd.Val.con{Cd.Val.con{b, r}, Cd.Val.con{ar(False{}, b, r), Cd.Val.nil{}}}}}}}}}}

def lam.two.go(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, q: Bk.Quan, rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val, +E: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(rq)) == True{} : Bool}) ->
  K.KR1(kd, St(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), en2(Z, E, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}), fs),
    St(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), two.X(Z, E, rq, a, b, r), fs)):
  match q rq:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      (3n, {==})
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff(K.KR1(kd, St(Nv.Lam.code(me, Bk.Quan.Q0{}, Con{Nv.Pend.two{t}, rest}, s, c), en2(Z, E, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q1{}, a, b}, r}), fs),
        St(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), two.X(Z, E, Bk.Quan.Q1{}, a, b, r), fs)), hd)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff(K.KR1(kd, St(Nv.Lam.code(me, Bk.Quan.Q0{}, Con{Nv.Pend.two{t}, rest}, s, c), en2(Z, E, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q2{}, a, b}, r}), fs),
        St(Nv.Lam.bind(me, Bk.Quan.Q0{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), two.X(Z, E, Bk.Quan.Q2{}, a, b, r), fs)), hd)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff(K.KR1(kd, St(Nv.Lam.code(me, Bk.Quan.Q1{}, Con{Nv.Pend.two{t}, rest}, s, c), en2(Z, E, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q0{}, a, b}, r}), fs),
        St(Nv.Lam.bind(me, Bk.Quan.Q1{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), two.X(Z, E, Bk.Quan.Q0{}, a, b, r), fs)), hd)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      (3n, {==})
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      (3n, {==})
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff(K.KR1(kd, St(Nv.Lam.code(me, Bk.Quan.Q2{}, Con{Nv.Pend.two{t}, rest}, s, c), en2(Z, E, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q0{}, a, b}, r}), fs),
        St(Nv.Lam.bind(me, Bk.Quan.Q2{}, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), two.X(Z, E, Bk.Quan.Q0{}, a, b, r), fs)), hd)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      (3n, {==})
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      (3n, {==})

def lam.two(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +q: Bk.Quan, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(rq)) == True{} : Bool}, hq: {fits(q, a) == True{} : Bool}) ->
  KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.two{t}, rest}, q, o), vs, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, fs,
    St(Nv.Out.code(o), en2(Z, P.pick(ms(o), Cd.Val.con{a, vs}), ar(False{}, b, r)), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      K.kr.trans1(kd, St(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), en2(Z, E, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}), fs),
        St(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), two.X(Z, E, rq, a, b, r), fs), St(c, en2(Z, P.pick(s, Cd.Val.con{a, vs}), ar(False{}, b, r)), fs),
        lam.two.go(me, Z, q, rq, t, rest, s, c, kd, a, b, r, E, fs, hd),
        bind.run(me, Z, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c, kd, two.X(Z, E, rq, a, b, r), a, vs, ar(False{}, b, r), fs, {==}, {==}, {==}, ({==}, {==}), hq))

def lam.two.data(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +q: Bk.Quan, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(rq)) == True{} : Bool}, hq: {fits(q, a) == False{} : Bool}) ->
  KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.two{t}, rest}, q, o), vs, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, fs, Cd.Step.stuck{}):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      K.kr.trans1(kd, St(Nv.Lam.code(me, q, Con{Nv.Pend.two{t}, rest}, s, c), en2(Z, E, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}), fs),
        St(Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), two.X(Z, E, rq, a, b, r), fs), Cd.Step.stuck{},
        lam.two.go(me, Z, q, rq, t, rest, s, c, kd, a, b, r, E, fs, hd),
        data.stuck(q, kd, two.X(Z, E, rq, a, b, r), Cd.Atom.loc{5n}, a, Nv.Ops.enter(me, Nv.Ops.bind(Nv.Mask.head(s), Cd.Atom.loc{5n}, Nv.Atom.e(), 9n, Nil{}), Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), fs, {==}, hq))

def lam.two.stuck(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, q: Bk.Quan, rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(rq)) == False{} : Bool}) ->
  KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.two{t}, rest}, q, o), vs, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, fs, Cd.Step.stuck{}):
  match q rq o:
    case Bk.Quan.Q0{} Bk.Quan.Q0{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.two{t}, rest}, Bk.Quan.Q0{}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q0{}, a, b}, r}, fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q0{} Bk.Quan.Q1{} Nv.Out{s, c, _, _, _}:
      (1n, {==})
    case Bk.Quan.Q0{} Bk.Quan.Q2{} Nv.Out{s, c, _, _, _}:
      (1n, {==})
    case Bk.Quan.Q1{} Bk.Quan.Q0{} Nv.Out{s, c, _, _, _}:
      (1n, {==})
    case Bk.Quan.Q1{} Bk.Quan.Q1{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.two{t}, rest}, Bk.Quan.Q1{}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q1{}, a, b}, r}, fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q1{} Bk.Quan.Q2{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.two{t}, rest}, Bk.Quan.Q1{}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q2{}, a, b}, r}, fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q2{} Bk.Quan.Q0{} Nv.Out{s, c, _, _, _}:
      (1n, {==})
    case Bk.Quan.Q2{} Bk.Quan.Q1{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.two{t}, rest}, Bk.Quan.Q2{}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q1{}, a, b}, r}, fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q2{} Bk.Quan.Q2{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.two{t}, rest}, Bk.Quan.Q2{}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q2{}, a, b}, r}, fs, Cd.Step.stuck{}), hd)

def lam.field(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hq: {fits(q, x) == True{} : Bool}) ->
  KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.field{t}, rest}, q, o), vs, Cd.Val.con{x, r}, fs, St(Nv.Out.code(o), P.env2(rest, me, Z, P.pick(ms(o), Cd.Val.con{x, vs}), r), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      +X = {Cd.Val.con{E, Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{Z, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}} : Cd.Val}
      +c1 = Nv.Lam.bind(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c)
      K.kr.trans1(kd, St(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, rest}, s, c), en2(Z, E, Cd.Val.con{x, r}), fs), St(c1, X, fs), St(c, P.env2(rest, me, Z, P.pick(s, Cd.Val.con{x, vs}), r), fs),
        (0n, {==}),
        bind.run(me, Z, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c, kd, X, x, vs, r, fs, {==}, {==}, {==}, pv.mk(rest, me, Z, kd, X, Cd.Atom.loc{4n}, r, ({==}, {==})), hq))

def lam.field.data(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hq: {fits(q, x) == False{} : Bool}) ->
  KN(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.field{t}, rest}, q, o), vs, Cd.Val.con{x, r}, fs, Cd.Step.stuck{}):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      +X = {Cd.Val.con{E, Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{Z, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}} : Cd.Val}
      +c1 = Nv.Lam.bind(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c)
      K.kr.trans1(kd, St(Nv.Lam.code(me, q, Con{Nv.Pend.field{t}, rest}, s, c), en2(Z, E, Cd.Val.con{x, r}), fs), St(c1, X, fs), Cd.Step.stuck{},
        (0n, {==}),
        data.stuck(q, kd, X, Cd.Atom.loc{3n}, x, Nv.Ops.enter(me, Nv.Ops.bind(Nv.Mask.head(s), Cd.Atom.loc{3n}, Nv.Atom.e(), 5n, Nil{}), rest, Cd.Atom.loc{4n}, c), fs, {==}, hq))
