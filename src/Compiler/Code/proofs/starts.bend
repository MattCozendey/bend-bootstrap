# Kinds: runs that start in the middle
# ====================================
#
# The code of a book ds can start at each entry of a def, with a function value on a
# term, with a thunk, and with a frame on what it waits for. Here is that such a start is
# well formed, so that run.wp and run.fine say what its run does. The frames below are
# well formed too (K.Fr); or nothing is known of them (under.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Cd
import ../spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ./kinds.bend as K
import ./vals.bend as V
import ./step.bend as S
import ./fine.bend as F
import ./book.bend as B
import ./under.bend as U

# What a state holds
# ------------------

# v is the value of a term, or a list, and it is well formed
def Held(-v: Cd.Val, -kd: List<&2, Cd.Def>) -> Data:
  Sigma<&2, &2, K.Sort, k => K.Wf(v, kd, K.Shape.one{k})>

def term.if(k: K.Sort, v: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(v, kd, K.Shape.one{k}), h: K.True(Ks.Val.is_term(v))) -> K.Wf(v, kd, K.Shape.one{K.Sort.term{}}):
  match k:
    case K.Sort.term{}:
      w
    case K.Sort.list{}:
      match v:
        case Cd.Val.nil{}:
          S.no(Empty, h)
        case Cd.Val.con{_, _}:
          S.no(Empty, h)
        case Cd.Val.lab{+k}:
          Empty.absurd(K.Wf(Cd.Val.lab{k}, kd, K.Shape.one{K.Sort.term{}}), w)
        case Cd.Val.rfl{}:
          Empty.absurd(K.Wf(Cd.Val.rfl{}, kd, K.Shape.one{K.Sort.term{}}), w)
        case Cd.Val.opq{}:
          Empty.absurd(K.Wf(Cd.Val.opq{}, kd, K.Shape.one{K.Sort.term{}}), w)
        case Cd.Val.tup{+q, +a, +b}:
          Empty.absurd(K.Wf(Cd.Val.tup{q, a, b}, kd, K.Shape.one{K.Sort.term{}}), w)
        case Cd.Val.fun{+d, +f, +vs}:
          Empty.absurd(K.Wf(Cd.Val.fun{d, f, vs}, kd, K.Shape.one{K.Sort.term{}}), w)
        case Cd.Val.exp{+f, +vs}:
          Empty.absurd(K.Wf(Cd.Val.exp{f, vs}, kd, K.Shape.one{K.Sort.term{}}), w)
        case Cd.Val.pap{+k, +d, +vs}:
          Empty.absurd(K.Wf(Cd.Val.pap{k, d, vs}, kd, K.Shape.one{K.Sort.term{}}), w)

def list.if(k: K.Sort, v: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(v, kd, K.Shape.one{k}), h: K.True(Ks.Val.is_list(v))) -> K.Wf(v, kd, K.Shape.one{K.Sort.list{}}):
  match k:
    case K.Sort.list{}:
      w
    case K.Sort.term{}:
      match v:
        case Cd.Val.lab{+k}:
          S.no(Empty, h)
        case Cd.Val.rfl{}:
          S.no(Empty, h)
        case Cd.Val.opq{}:
          S.no(Empty, h)
        case Cd.Val.tup{+q, +a, +b}:
          S.no(Empty, h)
        case Cd.Val.fun{+d, +f, +vs}:
          S.no(Empty, h)
        case Cd.Val.exp{+f, +vs}:
          S.no(Empty, h)
        case Cd.Val.pap{+k, +d, +vs}:
          S.no(Empty, h)
        case Cd.Val.nil{}:
          Empty.absurd(K.Wf(Cd.Val.nil{}, kd, K.Shape.one{K.Sort.list{}}), w)
        case Cd.Val.con{+a, +b}:
          Empty.absurd(K.Wf(Cd.Val.con{a, b}, kd, K.Shape.one{K.Sort.list{}}), w)

# the value of a term that a state holds
def held.term(+v: Cd.Val, -kd: List<&2, Cd.Def>, h: Held(v, kd), t: K.True(Ks.Val.is_term(v))) -> K.Wf(v, kd, K.Shape.one{K.Sort.term{}}):
  (k, w) = h
  term.if(k, v, kd, w, t)

def held.list(+v: Cd.Val, -kd: List<&2, Cd.Def>, h: Held(v, kd), t: K.True(Ks.Val.is_list(v))) -> K.Wf(v, kd, K.Shape.one{K.Sort.list{}}):
  (k, w) = h
  list.if(k, v, kd, w, t)

# it holds no list
def held.clean(+v: Cd.Val, -kd: List<&2, Cd.Def>, h: Held(v, kd), t: K.True(Ks.Val.is_term(v))) -> K.True(Ks.Val.is_clean(v)):
  F.clean.is(v, kd, held.term(v, kd, h, t))

def held.some(-x: Cd.Val, -v: Cd.Val, -kd: List<&2, Cd.Def>, h: {Some{x} == Some{v} : Maybe<&2, Cd.Val>}, w: Held(x, kd)) -> Held(v, kd):
  %V.some.eq(Cd.Val, x, v, h) : Held(_, kd)
  w

def at.held(e: Cd.Val, i: Nat, ks: List<&2, K.Sort>, -v: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(e, kd, K.Shape.env{ks}), h: {Cd.Val.at(e, i) == Some{v} : Maybe<&2, Cd.Val>}) -> Held(v, kd):
  match e:
    case Cd.Val.con{+a, +b}:
      match i:
        case 0n:
          match ks:
            case Con{+k, _}:
              (wa, _) = w
              held.some(a, v, kd, h, (k, wa))
            case Nil{}:
              Empty.absurd(Held(v, kd), w)
        case 1n+p:
          match ks:
            case Con{_, rest}:
              (_, wb) = w
              at.held(b, p, rest, v, kd, wb, h)
            case Nil{}:
              Empty.absurd(Held(v, kd), w)
    case Cd.Val.lab{+k}:
      V.some.no(Cd.Val, Held(v, kd), v, h)
    case Cd.Val.rfl{}:
      V.some.no(Cd.Val, Held(v, kd), v, h)
    case Cd.Val.opq{}:
      V.some.no(Cd.Val, Held(v, kd), v, h)
    case Cd.Val.tup{+q, +a, +b}:
      V.some.no(Cd.Val, Held(v, kd), v, h)
    case Cd.Val.fun{+d, +f, +vs}:
      V.some.no(Cd.Val, Held(v, kd), v, h)
    case Cd.Val.exp{+f, +vs}:
      V.some.no(Cd.Val, Held(v, kd), v, h)
    case Cd.Val.pap{+k, +d, +vs}:
      V.some.no(Cd.Val, Held(v, kd), v, h)
    case Cd.Val.nil{}:
      V.some.no(Cd.Val, Held(v, kd), v, h)

def glo.held(d: Maybe<&2, Cd.Def>, -v: Cd.Val, -kd: List<&2, Cd.Def>, h: {Cd.Val.glo(d) == Some{v} : Maybe<&2, Cd.Val>}) -> Held(v, kd):
  match d:
    case Some{Cd.Def.fun{+n, +e, _}}:
      held.some(Cd.Val.pap{n, e, Cd.Val.nil{}}, v, kd, h, (K.Sort.term{}, Unit{}))
    case Some{Cd.Def.run{_, _}}:
      V.some.no(Cd.Val, Held(v, kd), v, h)
    case None{}:
      V.some.no(Cd.Val, Held(v, kd), v, h)

def atom.held(a: Cd.Atom, +kd: List<&2, Cd.Def>, +e: Cd.Val, ks: List<&2, K.Sort>, -v: Cd.Val, w: K.Wf(e, kd, K.Shape.env{ks}), h: {Cd.Atom.val(kd, e, a) == Some{v} : Maybe<&2, Cd.Val>}) -> Held(v, kd):
  match a:
    case Cd.Atom.loc{i}:
      at.held(e, i, ks, v, kd, w, h)
    case Cd.Atom.lab{+k}:
      held.some(Cd.Val.lab{k}, v, kd, h, (K.Sort.term{}, Unit{}))
    case Cd.Atom.rfl{}:
      held.some(Cd.Val.rfl{}, v, kd, h, (K.Sort.term{}, Unit{}))
    case Cd.Atom.opq{}:
      held.some(Cd.Val.opq{}, v, kd, h, (K.Sort.term{}, Unit{}))
    case Cd.Atom.nil{}:
      held.some(Cd.Val.nil{}, v, kd, h, (K.Sort.list{}, Unit{}))
    case Cd.Atom.glo{+k}:
      glo.held(Cd.Def.find(kd, k), v, kd, h)
    case Cd.Atom.bad{}:
      held.some(Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, v, kd, h, (K.Sort.term{}, (Nil{}, Unit{}, Unit{})))

# each value that a well formed state names is well formed
def state.held(+kd: List<&2, Cd.Def>, -c: Cd.Code, +e: Cd.Val, -fs: List<&2, Cd.Frame>, +a: Cd.Atom, -v: Cd.Val, w: K.Ws(Cd.State{c, e, fs}, kd), h: {Cd.Atom.val(kd, e, a) == Some{v} : Maybe<&2, Cd.Val>}) -> Held(v, kd):
  (ks, _, we, _, _) = w
  atom.held(a, kd, e, ks, v, we, h)

# so are its frames: the one on top waits for a value of some sort
def state.frames(-kd: List<&2, Cd.Def>, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, w: K.Ws(Cd.State{c, e, fs}, kd)) -> Sigma<&2, &2, K.Sort, r => K.Fr(fs, kd, r)>:
  (_, r, _, _, h) = w
  (r, h)

# Starts on frames that are known
# -------------------------------

# the def k, a function, on the list vs of its arguments
def entry.wp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, wv: K.Wf(vs, Nv.Book.code(ds), K.Shape.one{K.Sort.list{}}), h: K.Fr(fs, Nv.Book.code(ds), K.Sort.term{})) ->
  K.Wp(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), vs, fs), Nv.Book.code(ds)):
  S.call.wp(Cd.Def.find(Nv.Book.code(ds), k), vs, fs, Nv.Book.code(ds), S.found(Nv.Book.code(ds), Nv.Book.code(ds), k, B.book.k(ds)), wv, h)

# the def k, which is no function
def const.wp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +fs: List<&2, Cd.Frame>, h: K.Fr(fs, Nv.Book.code(ds), K.Sort.term{})) -> K.Wp(Cd.Step.jump(Cd.Def.find(Nv.Book.code(ds), k), fs), Nv.Book.code(ds)):
  S.jump.wp(Cd.Def.find(Nv.Book.code(ds), k), fs, Nv.Book.code(ds), S.found(Nv.Book.code(ds), Nv.Book.code(ds), k, B.book.k(ds)), h)

# the value f on the term x; d: x is dead
def fun.wp(+ds: List<&2, Bk.Def>, +d: Bool, +f: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>, wf: K.Wf(f, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}), wx: K.Wf(x, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}), h: K.Fr(fs, Nv.Book.code(ds), K.Sort.term{})) ->
  K.Wp(Cd.Step.app(Nv.Book.code(ds), d, f, x, fs), Nv.Book.code(ds)):
  S.app.wp(Nv.Book.code(ds), d, f, x, fs, B.book.k(ds), wf, wx, h)

# the value f on the list xs of its arguments; t: a live one is unevaluated
def args.wp(+ds: List<&2, Bk.Def>, +t: Bool, +f: Cd.Val, +xs: Cd.Val, +fs: List<&2, Cd.Frame>, wf: K.Wf(f, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}), wx: K.Wf(xs, Nv.Book.code(ds), K.Shape.one{K.Sort.list{}}), h: K.Fr(fs, Nv.Book.code(ds), K.Sort.term{})) ->
  K.Wp(Cd.Step.apply(Nv.Book.code(ds), t, f, xs, fs), Nv.Book.code(ds)):
  S.apply.wp(Nv.Book.code(ds), t, f, xs, fs, B.book.k(ds), wf, wx, h)

# the unevaluated value v: a thunk, or a pair that has some
def raw.wp(+ds: List<&2, Bk.Def>, +v: Cd.Val, +fs: List<&2, Cd.Frame>, w: K.Wf(v, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}), h: K.Fr(fs, Nv.Book.code(ds), K.Sort.term{})) -> K.Wp(Cd.Step.eval(v, fs), Nv.Book.code(ds)):
  S.eval.wp(v, fs, Nv.Book.code(ds), w, h)

# the frames fs on the value v that they wait for
def frame.wp(+ds: List<&2, Bk.Def>, +v: Cd.Val, +fs: List<&2, Cd.Frame>, +r: K.Sort, w: K.Wf(v, Nv.Book.code(ds), K.Shape.one{r}), h: K.Fr(fs, Nv.Book.code(ds), r)) -> K.Wp(Cd.Step.ret(v, fs), Nv.Book.code(ds)):
  S.ret.wp(v, fs, Nv.Book.code(ds), r, w, h)

# Starts on any frames
# --------------------
#
# bs: the frames. Each state is fine until they get a value, which is a well formed value
# of a term (U.Und).

def entry.under(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +vs: Cd.Val, +bs: List<&2, Cd.Frame>, +n: Nat, +t: Cd.State, wv: K.Wf(vs, Nv.Book.code(ds), K.Shape.one{K.Sort.list{}}),
  h: {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), vs, bs)) == Cd.Step.next{t} : Cd.Step}) -> U.Und(n, Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), vs, bs), bs, t):
  U.under(n, Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), vs, Nil{}), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), vs, bs), bs, t, B.book.k(ds), entry.wp(ds, k, vs, Nil{}, wv, {==}),
    U.call.on(Cd.Def.find(Nv.Book.code(ds), k), vs, Nil{}, bs), h)

def const.under(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +bs: List<&2, Cd.Frame>, +n: Nat, +t: Cd.State,
  h: {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.jump(Cd.Def.find(Nv.Book.code(ds), k), bs)) == Cd.Step.next{t} : Cd.Step}) -> U.Und(n, Nv.Book.code(ds), Cd.Step.jump(Cd.Def.find(Nv.Book.code(ds), k), bs), bs, t):
  U.under(n, Nv.Book.code(ds), Cd.Step.jump(Cd.Def.find(Nv.Book.code(ds), k), Nil{}), Cd.Step.jump(Cd.Def.find(Nv.Book.code(ds), k), bs), bs, t, B.book.k(ds), const.wp(ds, k, Nil{}, {==}),
    U.jump.on(Cd.Def.find(Nv.Book.code(ds), k), Nil{}, bs), h)

def fun.under(+ds: List<&2, Bk.Def>, +d: Bool, +f: Cd.Val, +x: Cd.Val, +bs: List<&2, Cd.Frame>, +n: Nat, +t: Cd.State, wf: K.Wf(f, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}), wx: K.Wf(x, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}),
  h: {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.app(Nv.Book.code(ds), d, f, x, bs)) == Cd.Step.next{t} : Cd.Step}) -> U.Und(n, Nv.Book.code(ds), Cd.Step.app(Nv.Book.code(ds), d, f, x, bs), bs, t):
  U.under(n, Nv.Book.code(ds), Cd.Step.app(Nv.Book.code(ds), d, f, x, Nil{}), Cd.Step.app(Nv.Book.code(ds), d, f, x, bs), bs, t, B.book.k(ds), fun.wp(ds, d, f, x, Nil{}, wf, wx, {==}), U.app.on(Nv.Book.code(ds), d, f, x, Nil{}, bs), h)

def args.under(+ds: List<&2, Bk.Def>, +u: Bool, +f: Cd.Val, +xs: Cd.Val, +bs: List<&2, Cd.Frame>, +n: Nat, +t: Cd.State, wf: K.Wf(f, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}), wx: K.Wf(xs, Nv.Book.code(ds), K.Shape.one{K.Sort.list{}}),
  h: {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.apply(Nv.Book.code(ds), u, f, xs, bs)) == Cd.Step.next{t} : Cd.Step}) -> U.Und(n, Nv.Book.code(ds), Cd.Step.apply(Nv.Book.code(ds), u, f, xs, bs), bs, t):
  U.under(n, Nv.Book.code(ds), Cd.Step.apply(Nv.Book.code(ds), u, f, xs, Nil{}), Cd.Step.apply(Nv.Book.code(ds), u, f, xs, bs), bs, t, B.book.k(ds), args.wp(ds, u, f, xs, Nil{}, wf, wx, {==}),
    U.apply.on(Nv.Book.code(ds), u, f, xs, Nil{}, bs), h)

def raw.under(+ds: List<&2, Bk.Def>, +v: Cd.Val, +bs: List<&2, Cd.Frame>, +n: Nat, +t: Cd.State, w: K.Wf(v, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}),
  h: {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.eval(v, bs)) == Cd.Step.next{t} : Cd.Step}) -> U.Und(n, Nv.Book.code(ds), Cd.Step.eval(v, bs), bs, t):
  U.under(n, Nv.Book.code(ds), Cd.Step.eval(v, Nil{}), Cd.Step.eval(v, bs), bs, t, B.book.k(ds), raw.wp(ds, v, Nil{}, w, {==}), U.eval.on(v, Nil{}, bs), h)

# fs: known frames, the last of which gives a term to bs
def frame.under(+ds: List<&2, Bk.Def>, +v: Cd.Val, +fs: List<&2, Cd.Frame>, +r: K.Sort, +bs: List<&2, Cd.Frame>, +n: Nat, +t: Cd.State, w: K.Wf(v, Nv.Book.code(ds), K.Shape.one{r}), k: K.Fr(fs, Nv.Book.code(ds), r),
  h: {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.ret(v, U.Up(fs, bs))) == Cd.Step.next{t} : Cd.Step}) -> U.Und(n, Nv.Book.code(ds), Cd.Step.ret(v, U.Up(fs, bs)), bs, t):
  U.under(n, Nv.Book.code(ds), Cd.Step.ret(v, fs), Cd.Step.ret(v, U.Up(fs, bs)), bs, t, B.book.k(ds), frame.wp(ds, v, fs, r, w, k), U.ret.on(v, fs, bs), h)
