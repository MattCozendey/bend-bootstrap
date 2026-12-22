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

def en2(a: Cd.Val, p: Cd.Val) -> Cd.Val:
  Cd.Val.con{a, Cd.Val.con{p, Cd.Val.nil{}}}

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
      (1n, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, x), Some{v}, hx) :
          {Cd.Step.with(_, z => Cd.Step.if(Cd.Val.is_data(z), Cd.State{c, X, fs})) == St(c, X, fs) : Cd.Step};
        (%Equal.sym(Bool, Cd.Val.is_data(v), True{}, hq) : {Cd.Step.if(_, Cd.State{c, X, fs}) == St(c, X, fs) : Cd.Step}; {==})
        : {Cd.State.run(1n, kd, St(Cd.Code.data{x, c}, X, fs)) == St(c, X, fs) : Cd.Step}))

def data.stuck(q: Bk.Quan, +kd: List<&2, Cd.Def>, +X: Cd.Val, +x: Cd.Atom, +v: Cd.Val, +c: Cd.Code, +fs: List<&2, Cd.Frame>,
  hx: {Cd.Atom.val(kd, X, x) == Some{v} : Maybe<&2, Cd.Val>}, hq: {fits(q, v) == False{} : Bool}) ->
  K.KR(kd, St(Nv.Lam.data(q, x, c), X, fs), Cd.Step.stuck{}):
  match q:
    case Bk.Quan.Q0{}:
      K.ft(K.KR(kd, St(c, X, fs), Cd.Step.stuck{}), hq)
    case Bk.Quan.Q1{}:
      K.ft(K.KR(kd, St(c, X, fs), Cd.Step.stuck{}), hq)
    case Bk.Quan.Q2{}:
      (1n, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, x), Some{v}, hx) :
          {Cd.Step.with(_, z => Cd.Step.if(Cd.Val.is_data(z), Cd.State{c, X, fs})) == Cd.Step.stuck{} : Cd.Step};
        (%Equal.sym(Bool, Cd.Val.is_data(v), False{}, hq) : {Cd.Step.if(_, Cd.State{c, X, fs}) == Cd.Step.stuck{} : Cd.Step}; {==})
        : {Cd.State.run(1n, kd, St(Cd.Code.data{x, c}, X, fs)) == Cd.Step.stuck{} : Cd.Step}))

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
def bind.run(+q: Bk.Quan, +s: List<&2, Bool>, +x: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code,
  +kd: List<&2, Cd.Def>, +X: Cd.Val, +v: Cd.Val, +vs: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  hn: {V.len(X) == n : Nat}, +hx: {Cd.Atom.val(kd, X, x) == Some{v} : Maybe<&2, Cd.Val>},
  he: {Cd.Val.at(X, 0n) == Some{P.pick(Nv.Mask.tail(s), vs)} : Maybe<&2, Cd.Val>}, hp: P.PV(ds, kd, X, p, r), hq: {fits(q, v) == True{} : Bool}) ->
  K.KR(kd, St(Nv.Lam.bind(q, s, x, n, ds, p, c), X, fs), St(c, P.env2(ds, P.pick(s, Cd.Val.con{v, vs}), r), fs)):
  +c1 = Nv.Ops.enter(Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), ds, p, c)
  K.kr.trans(kd, St(Nv.Lam.data(q, x, c1), X, fs), St(c1, X, fs), St(c, P.env2(ds, P.pick(s, Cd.Val.con{v, vs}), r), fs),
    data.run(q, kd, X, x, v, c1, fs, hx, hq),
    P.enter.tr(Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), ds, kd, X, p, c, P.pick(s, Cd.Val.con{v, vs}), r, fs,
      tr.bind(s, kd, X, x, Nv.Atom.e(), n, v, vs, hn, hx, he), hp))

def pv.mk(ds: List<&2, Nv.Pend>, -kd: List<&2, Cd.Def>, -X: Cd.Val, -p: Cd.Atom, -r: Cd.Val, h: {Cd.Atom.val(kd, X, p) == Some{r} : Maybe<&2, Cd.Val>}) ->
  P.PV(ds, kd, X, p, r):
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      h

# Lam
# ---

def lam.arg.go(q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +E: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, St(Nv.Lam.code(q, Con{Nv.Pend.arg{t}, rest}, s, c), en2(E, ar(Cd.Quan.is_dead(q), x, r)), fs),
    St(Nv.Lam.bind(q, s, Cd.Atom.loc{4n}, 6n, rest, Cd.Atom.loc{5n}, c),
      Cd.Val.con{E, Cd.Val.con{ar(Cd.Quan.is_dead(q), x, r), Cd.Val.con{fl(Cd.Quan.is_dead(q)), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}}, fs)):
  match q:
    case Bk.Quan.Q0{}:
      (2n, {==})
    case Bk.Quan.Q1{}:
      (2n, {==})
    case Bk.Quan.Q2{}:
      (2n, {==})

def lam.arg(+q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hq: {fits(q, x) == True{} : Bool}) ->
  K.KR1(kd, St(Nv.Out.code(Nv.Lam.out(Con{Nv.Pend.arg{t}, rest}, q, o)), en2(P.pick(ms(Nv.Lam.out(Con{Nv.Pend.arg{t}, rest}, q, o)), vs), ar(Cd.Quan.is_dead(q), x, r)), fs),
    St(Nv.Out.code(o), P.env2(rest, P.pick(ms(o), Cd.Val.con{x, vs}), r), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      +PL = ar(Cd.Quan.is_dead(q), x, r)
      +X = {Cd.Val.con{E, Cd.Val.con{PL, Cd.Val.con{fl(Cd.Quan.is_dead(q)), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}} : Cd.Val}
      +c1 = Nv.Lam.bind(q, s, Cd.Atom.loc{4n}, 6n, rest, Cd.Atom.loc{5n}, c)
      K.kr.trans1(kd, St(Nv.Lam.code(q, Con{Nv.Pend.arg{t}, rest}, s, c), en2(E, PL), fs), St(c1, X, fs), St(c, P.env2(rest, P.pick(s, Cd.Val.con{x, vs}), r), fs),
        lam.arg.go(q, t, rest, s, c, kd, x, r, E, fs),
        bind.run(q, s, Cd.Atom.loc{4n}, 6n, rest, Cd.Atom.loc{5n}, c, kd, X, x, vs, r, fs, {==}, {==}, {==}, pv.mk(rest, kd, X, Cd.Atom.loc{5n}, r, {==}), hq))

# the code of o, with the pending list p, goes to the step t
def KN(-kd: List<&2, Cd.Def>, -o: Nv.Out, -vs: Cd.Val, -p: Cd.Val, -fs: List<&2, Cd.Frame>, -t: Cd.Step) -> Data:
  K.KR1(kd, St(Nv.Out.code(o), en2(P.pick(ms(o), vs), p), fs), t)

def lam.arg.stuck(q: Bk.Quan, d: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Bool.is_eq(d, Cd.Quan.is_dead(q)) == False{} : Bool}) ->
  KN(kd, Nv.Lam.out(Con{Nv.Pend.arg{t}, rest}, q, o), vs, ar(d, x, r), fs, Cd.Step.stuck{}):
  match q d o:
    case Bk.Quan.Q0{} True{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(kd, Nv.Lam.out(Con{Nv.Pend.arg{t}, rest}, Bk.Quan.Q0{}, Nv.Out{s, c, z0, z1, z2}), vs, ar(True{}, x, r), fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q0{} False{} Nv.Out{s, c, _, _, _}:
      (2n, {==})
    case Bk.Quan.Q1{} True{} Nv.Out{s, c, _, _, _}:
      (2n, {==})
    case Bk.Quan.Q1{} False{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(kd, Nv.Lam.out(Con{Nv.Pend.arg{t}, rest}, Bk.Quan.Q1{}, Nv.Out{s, c, z0, z1, z2}), vs, ar(False{}, x, r), fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q2{} True{} Nv.Out{s, c, _, _, _}:
      (2n, {==})
    case Bk.Quan.Q2{} False{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(kd, Nv.Lam.out(Con{Nv.Pend.arg{t}, rest}, Bk.Quan.Q2{}, Nv.Out{s, c, z0, z1, z2}), vs, ar(False{}, x, r), fs, Cd.Step.stuck{}), hd)

def lam.arg.data(+q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hq: {fits(q, x) == False{} : Bool}) ->
  KN(kd, Nv.Lam.out(Con{Nv.Pend.arg{t}, rest}, q, o), vs, ar(Cd.Quan.is_dead(q), x, r), fs, Cd.Step.stuck{}):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      +PL = ar(Cd.Quan.is_dead(q), x, r)
      +X = {Cd.Val.con{E, Cd.Val.con{PL, Cd.Val.con{fl(Cd.Quan.is_dead(q)), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}} : Cd.Val}
      +c1 = Nv.Lam.bind(q, s, Cd.Atom.loc{4n}, 6n, rest, Cd.Atom.loc{5n}, c)
      K.kr.trans1(kd, St(Nv.Lam.code(q, Con{Nv.Pend.arg{t}, rest}, s, c), en2(E, PL), fs), St(c1, X, fs), Cd.Step.stuck{},
        lam.arg.go(q, t, rest, s, c, kd, x, r, E, fs),
        data.stuck(q, kd, X, Cd.Atom.loc{4n}, x, Nv.Ops.enter(Nv.Ops.bind(Nv.Mask.head(s), Cd.Atom.loc{4n}, Nv.Atom.e(), 6n, Nil{}), rest, Cd.Atom.loc{5n}, c), fs, {==}, hq))

# the environment of a Lam that takes the first component of a pair
def two.X(E: Cd.Val, +rq: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val) -> Cd.Val:
  Cd.Val.con{E, Cd.Val.con{Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, Cd.Val.con{Cd.Val.tup{rq, a, b}, Cd.Val.con{r, Cd.Val.con{a, Cd.Val.con{b,
    Cd.Val.con{Cd.Val.con{b, r}, Cd.Val.con{ar(False{}, b, r), Cd.Val.nil{}}}}}}}}}

def lam.two.go(q: Bk.Quan, rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val, +E: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(rq)) == True{} : Bool}) ->
  K.KR1(kd, St(Nv.Lam.code(q, Con{Nv.Pend.two{t}, rest}, s, c), en2(E, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}), fs),
    St(Nv.Lam.bind(q, s, Cd.Atom.loc{4n}, 8n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{7n}, c), two.X(E, rq, a, b, r), fs)):
  match q rq:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      (3n, {==})
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff(K.KR1(kd, St(Nv.Lam.code(Bk.Quan.Q0{}, Con{Nv.Pend.two{t}, rest}, s, c), en2(E, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q1{}, a, b}, r}), fs),
        St(Nv.Lam.bind(Bk.Quan.Q0{}, s, Cd.Atom.loc{4n}, 8n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{7n}, c), two.X(E, Bk.Quan.Q1{}, a, b, r), fs)), hd)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff(K.KR1(kd, St(Nv.Lam.code(Bk.Quan.Q0{}, Con{Nv.Pend.two{t}, rest}, s, c), en2(E, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q2{}, a, b}, r}), fs),
        St(Nv.Lam.bind(Bk.Quan.Q0{}, s, Cd.Atom.loc{4n}, 8n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{7n}, c), two.X(E, Bk.Quan.Q2{}, a, b, r), fs)), hd)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff(K.KR1(kd, St(Nv.Lam.code(Bk.Quan.Q1{}, Con{Nv.Pend.two{t}, rest}, s, c), en2(E, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q0{}, a, b}, r}), fs),
        St(Nv.Lam.bind(Bk.Quan.Q1{}, s, Cd.Atom.loc{4n}, 8n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{7n}, c), two.X(E, Bk.Quan.Q0{}, a, b, r), fs)), hd)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      (3n, {==})
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      (3n, {==})
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff(K.KR1(kd, St(Nv.Lam.code(Bk.Quan.Q2{}, Con{Nv.Pend.two{t}, rest}, s, c), en2(E, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q0{}, a, b}, r}), fs),
        St(Nv.Lam.bind(Bk.Quan.Q2{}, s, Cd.Atom.loc{4n}, 8n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{7n}, c), two.X(E, Bk.Quan.Q0{}, a, b, r), fs)), hd)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      (3n, {==})
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      (3n, {==})

def lam.two(+q: Bk.Quan, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(rq)) == True{} : Bool}, hq: {fits(q, a) == True{} : Bool}) ->
  KN(kd, Nv.Lam.out(Con{Nv.Pend.two{t}, rest}, q, o), vs, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, fs,
    St(Nv.Out.code(o), en2(P.pick(ms(o), Cd.Val.con{a, vs}), ar(False{}, b, r)), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      K.kr.trans1(kd, St(Nv.Lam.code(q, Con{Nv.Pend.two{t}, rest}, s, c), en2(E, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}), fs),
        St(Nv.Lam.bind(q, s, Cd.Atom.loc{4n}, 8n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{7n}, c), two.X(E, rq, a, b, r), fs), St(c, en2(P.pick(s, Cd.Val.con{a, vs}), ar(False{}, b, r)), fs),
        lam.two.go(q, rq, t, rest, s, c, kd, a, b, r, E, fs, hd),
        bind.run(q, s, Cd.Atom.loc{4n}, 8n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{7n}, c, kd, two.X(E, rq, a, b, r), a, vs, ar(False{}, b, r), fs, {==}, {==}, {==}, {==}, hq))

def lam.two.data(+q: Bk.Quan, +rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(rq)) == True{} : Bool}, hq: {fits(q, a) == False{} : Bool}) ->
  KN(kd, Nv.Lam.out(Con{Nv.Pend.two{t}, rest}, q, o), vs, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, fs, Cd.Step.stuck{}):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      K.kr.trans1(kd, St(Nv.Lam.code(q, Con{Nv.Pend.two{t}, rest}, s, c), en2(E, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}), fs),
        St(Nv.Lam.bind(q, s, Cd.Atom.loc{4n}, 8n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{7n}, c), two.X(E, rq, a, b, r), fs), Cd.Step.stuck{},
        lam.two.go(q, rq, t, rest, s, c, kd, a, b, r, E, fs, hd),
        data.stuck(q, kd, two.X(E, rq, a, b, r), Cd.Atom.loc{4n}, a, Nv.Ops.enter(Nv.Ops.bind(Nv.Mask.head(s), Cd.Atom.loc{4n}, Nv.Atom.e(), 8n, Nil{}), Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{7n}, c), fs, {==}, hq))

def lam.two.stuck(q: Bk.Quan, rq: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hd: {Cd.Bool.is_eq(Cd.Quan.is_dead(q), Cd.Quan.is_dead(rq)) == False{} : Bool}) ->
  KN(kd, Nv.Lam.out(Con{Nv.Pend.two{t}, rest}, q, o), vs, Cd.Val.con{Cd.Val.tup{rq, a, b}, r}, fs, Cd.Step.stuck{}):
  match q rq o:
    case Bk.Quan.Q0{} Bk.Quan.Q0{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(kd, Nv.Lam.out(Con{Nv.Pend.two{t}, rest}, Bk.Quan.Q0{}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q0{}, a, b}, r}, fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q0{} Bk.Quan.Q1{} Nv.Out{s, c, _, _, _}:
      (1n, {==})
    case Bk.Quan.Q0{} Bk.Quan.Q2{} Nv.Out{s, c, _, _, _}:
      (1n, {==})
    case Bk.Quan.Q1{} Bk.Quan.Q0{} Nv.Out{s, c, _, _, _}:
      (1n, {==})
    case Bk.Quan.Q1{} Bk.Quan.Q1{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(kd, Nv.Lam.out(Con{Nv.Pend.two{t}, rest}, Bk.Quan.Q1{}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q1{}, a, b}, r}, fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q1{} Bk.Quan.Q2{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(kd, Nv.Lam.out(Con{Nv.Pend.two{t}, rest}, Bk.Quan.Q1{}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q2{}, a, b}, r}, fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q2{} Bk.Quan.Q0{} Nv.Out{s, c, _, _, _}:
      (1n, {==})
    case Bk.Quan.Q2{} Bk.Quan.Q1{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(kd, Nv.Lam.out(Con{Nv.Pend.two{t}, rest}, Bk.Quan.Q2{}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q1{}, a, b}, r}, fs, Cd.Step.stuck{}), hd)
    case Bk.Quan.Q2{} Bk.Quan.Q2{} Nv.Out{s, c, z0, z1, z2}:
      K.ft(KN(kd, Nv.Lam.out(Con{Nv.Pend.two{t}, rest}, Bk.Quan.Q2{}, Nv.Out{s, c, z0, z1, z2}), vs, Cd.Val.con{Cd.Val.tup{Bk.Quan.Q2{}, a, b}, r}, fs, Cd.Step.stuck{}), hd)

def lam.field(+q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hq: {fits(q, x) == True{} : Bool}) ->
  KN(kd, Nv.Lam.out(Con{Nv.Pend.field{t}, rest}, q, o), vs, Cd.Val.con{x, r}, fs, St(Nv.Out.code(o), P.env2(rest, P.pick(ms(o), Cd.Val.con{x, vs}), r), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      +X = {Cd.Val.con{E, Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}} : Cd.Val}
      +c1 = Nv.Lam.bind(q, s, Cd.Atom.loc{2n}, 4n, rest, Cd.Atom.loc{3n}, c)
      K.kr.trans1(kd, St(Nv.Lam.code(q, Con{Nv.Pend.field{t}, rest}, s, c), en2(E, Cd.Val.con{x, r}), fs), St(c1, X, fs), St(c, P.env2(rest, P.pick(s, Cd.Val.con{x, vs}), r), fs),
        (0n, {==}),
        bind.run(q, s, Cd.Atom.loc{2n}, 4n, rest, Cd.Atom.loc{3n}, c, kd, X, x, vs, r, fs, {==}, {==}, {==}, pv.mk(rest, kd, X, Cd.Atom.loc{3n}, r, {==}), hq))

def lam.field.data(+q: Bk.Quan, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +x: Cd.Val, +r: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  hq: {fits(q, x) == False{} : Bool}) ->
  KN(kd, Nv.Lam.out(Con{Nv.Pend.field{t}, rest}, q, o), vs, Cd.Val.con{x, r}, fs, Cd.Step.stuck{}):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(Nv.Mask.tail(s), vs)
      +X = {Cd.Val.con{E, Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}} : Cd.Val}
      +c1 = Nv.Lam.bind(q, s, Cd.Atom.loc{2n}, 4n, rest, Cd.Atom.loc{3n}, c)
      K.kr.trans1(kd, St(Nv.Lam.code(q, Con{Nv.Pend.field{t}, rest}, s, c), en2(E, Cd.Val.con{x, r}), fs), St(c1, X, fs), Cd.Step.stuck{},
        (0n, {==}),
        data.stuck(q, kd, X, Cd.Atom.loc{2n}, x, Nv.Ops.enter(Nv.Ops.bind(Nv.Mask.head(s), Cd.Atom.loc{2n}, Nv.Atom.e(), 4n, Nil{}), rest, Cd.Atom.loc{3n}, c), fs, {==}, hq))
