# The words that a turn of a lane touches fit
# ===========================================
#
# For LEMMA code of ./lanes_turn_on.bend. Which buffers a turn touches is in its text: only the two operations of the arrays touch the buffer 2 (LEMMA buffers). Which words of control it touches the way of the walk says, by the rule of
# ../../Machine/proofs/may_early.bend and by where the control of the machine ends (../../Machine/proofs/cut.bend). LEMMA turn: the turn of the plain machine is the turn of the lane on what it sees.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Link/proofs/frames.bend as Fr
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/cut.bend as Cu
import ../../Machine/proofs/may_early.bend as Ea
import ../../Machine/proofs/may_memory.bend as Mo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_turn_on.bend as O

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Which buffers
# -------------

def Buffer(+l: Nat, +b: U32) -> Bool:
  U32.is_eq(b, 0) || O.Shared(l, b)

def Touch.buffer(+l: Nat, t: T.Touch) -> Bool:
  match t:
    case T.Touch{_, b, _}:
      Buffer(l, b)

def Buffers(+l: Nat, ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.buffer(l, t) && Buffers(l, rest)

def Sites(+l: Nat, ss: To.Sites()) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{To.Site{_, b, _}, rest}:
      Buffer(l, b) && Sites(l, rest)

def Known(+l: Nat, c: Sh.Code) -> Bool:
  Sites(l, To.Code.sites(c, Nil{}))

def both(xs: T.Touches(), +ys: T.Touches(), +l: Nat, +h: Yes(Buffers(l, xs)), g: Yes(Buffers(l, ys))) -> Yes(Buffers(l, T.Both(xs, ys))):
  match xs:
    case Nil{}:
      g
    case Con{+t, +rest}:
      K.and.i(Touch.buffer(l, t), Buffers(l, T.Both(rest, ys)), K.and.l(Touch.buffer(l, t), Buffers(l, rest), h), both(rest, ys, l, K.and.r(Touch.buffer(l, t), Buffers(l, rest), h), g))

def left(xs: T.Touches(), +ys: T.Touches(), +l: Nat, +h: Yes(Buffers(l, T.Both(xs, ys)))) -> Yes(Buffers(l, xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Touch.buffer(l, t), Buffers(l, rest), K.and.l(Touch.buffer(l, t), Buffers(l, T.Both(rest, ys)), h), left(rest, ys, l, K.and.r(Touch.buffer(l, t), Buffers(l, T.Both(rest, ys)), h)))

def right(xs: T.Touches(), +ys: T.Touches(), +l: Nat, h: Yes(Buffers(l, T.Both(xs, ys)))) -> Yes(Buffers(l, ys)):
  match xs:
    case Nil{}:
      h
    case Con{+t, +rest}:
      right(rest, ys, l, K.and.r(Touch.buffer(l, t), Buffers(l, T.Both(rest, ys)), h))

def next(x: Maybe<&2, U32>, -f: U32 -> T.Touches(), +l: Nat, g: @+y: U32 -> @+e: {x == Some{y} : Maybe<&2, U32>} -> Yes(Buffers(l, f(y)))) -> Yes(Buffers(l, T.Next(x, f))):
  match x:
    case None{}:
      {==}
    case Some{+y}:
      g(y)({==})

def next.at(+x: Maybe<&2, U32>, -f: U32 -> T.Touches(), +l: Nat, +y: U32, +e: {x == Some{y} : Maybe<&2, U32>}, h: Yes(Buffers(l, T.Next(x, f)))) -> Yes(Buffers(l, f(y))):
  %e : Yes(Buffers(l, T.Next(_, f)))
  h

def after(s: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +l: Nat, g: @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> @+e: {s == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} -> Yes(Buffers(l, f(ws)(ds)))) -> Yes(Buffers(l, T.After(s, f))):
  match s:
    case None{}:
      {==}
    case Some{Me.St{+ws, +ds}}:
      g(ws)(ds)({==})

# By the text
# -----------

def site(ss: To.Sites(), +t: T.Touch, +ws: List<&2, U32>, +ds: Mm.Buffers, +l: Nat, h: To.One.of(ss, t, 0, ws, ds), +q: Yes(Sites(l, ss))) -> Yes(Touch.buffer(l, t)):
  match ss t h:
    case Nil{} +t0 h0:
      Empty.absurd(Yes(Touch.buffer(l, t0)), h0)
    case Con{To.Site{_, +c, _}, +rest} T.Touch{_, +b, _} Inl{((_, eb), _)}:
      %Equal.sym(U32, b, c, eb) : Yes(Buffer(l, _))
      K.and.l(Buffer(l, c), Sites(l, rest), q)
    case Con{To.Site{_, +c, _}, +rest} +t0 Inr{h0}:
      site(rest, t0, ws, ds, l, h0, K.and.r(Buffer(l, c), Sites(l, rest), q))

def sites(ts: T.Touches(), +ss: To.Sites(), +vs: List<&2, U32>, +l: Nat, h: To.All.reached(ts, ss, Nil{}, 0, vs), +q: Yes(Sites(l, ss))) -> Yes(Buffers(l, ts)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} Tuple{(+ws, (+ds, (_, h0))), more}:
      K.and.i(Touch.buffer(l, t), Buffers(l, rest), site(ss, t, ws, ds, l, h0, q), sites(rest, ss, vs, l, more, q))

def known(+c: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +l: Nat, +q: Yes(Known(l, c)), +o: Yes(To.Code.leaves(c, Nil{}))) -> Yes(Buffers(l, T.Code.touches(c, 0, k, i, vs, m))):
  sites(T.Code.touches(c, 0, k, i, vs, m), To.Code.sites(c, Nil{}), vs, l, To.code(c, Nil{}, 0, k, i, Nil{}, vs, vs, m, o, Unit{}), q)

# the case k touches only these; i: the number of the first one
def Chain(c: Sh.Code, +l: Nat, +k: U32, +i: U32) -> Bool:
  match c:
    case Sh.Code.case{+a, rest}:
      Bool.pick(Bool, U32.is_eq(i, k), Known(l, a) && To.Code.leaves(a, Nil{}), Chain(rest, l, k, U32.inc(i)))
    case Sh.Code.end{}:
      True{}
    case _:
      False{}

def chain.if(b: Bool, +a: Sh.Code, +rest: Sh.Code, +l: Nat, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, h: Yes(Bool.pick(Bool, b, Known(l, a) && To.Code.leaves(a, Nil{}), Chain(rest, l, k, U32.inc(i)))),
  go: Yes(Chain(rest, l, k, U32.inc(i))) -> Yes(Buffers(l, T.Code.touches(rest, 0, k, U32.inc(i), vs, m)))) -> Yes(Buffers(l, Bool.pick(T.Touches(), b, T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(rest, 0, k, U32.inc(i), vs, m)))):
  match b h:
    case True{} +h0:
      known(a, k, i, vs, m, l, K.and.l(Known(l, a), To.Code.leaves(a, Nil{}), h0), K.and.r(Known(l, a), To.Code.leaves(a, Nil{}), h0))
    case False{} h0:
      go(h0)

def chain(c: Sh.Code, +l: Nat, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, h: Yes(Chain(c, l, k, i))) -> Yes(Buffers(l, T.Code.touches(c, 0, k, i, vs, m))):
  match c h:
    case Sh.Code.case{+a, +rest} h0:
      chain.if(U32.is_eq(i, k), a, rest, l, k, i, vs, m, h0, h1 => chain(rest, l, k, U32.inc(i), vs, m, h1))
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.set{+a, +b, +d} h0:
      K.ff(Yes(Buffers(l, T.Code.touches(Sh.Code.set{a, b, d}, 0, k, i, vs, m))), h0)
    case Sh.Code.put{+a, +b, +d, +e} h0:
      K.ff(Yes(Buffers(l, T.Code.touches(Sh.Code.put{a, b, d, e}, 0, k, i, vs, m))), h0)
    case Sh.Code.if{+a, +b, +d, +e} h0:
      K.ff(Yes(Buffers(l, T.Code.touches(Sh.Code.if{a, b, d, e}, 0, k, i, vs, m))), h0)
    case Sh.Code.switch{+a, +b, +d} h0:
      K.ff(Yes(Buffers(l, T.Code.touches(Sh.Code.switch{a, b, d}, 0, k, i, vs, m))), h0)

# One code after the other
# ------------------------

# only sets and branches at the top
def Flat(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Flat(d)
    case Sh.Code.if{_, _, _, d}:
      Flat(d)
    case _:
      False{}

# d touches only these where a ends
def Then(+a: Sh.Code, +d: Sh.Code, +l: Nat, +vs: List<&2, U32>, +m: Mm.Buffers) -> Type:
  @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> @+e: {Me.Code.run(a, 0, 0, 0, vs, m) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} -> Yes(Buffers(l, T.Code.touches(d, 0, 0, 0, ws, ds)))

def then.set(+x: Maybe<&2, U32>, +y: U32, +e: {x == Some{y} : Maybe<&2, U32>}, -f: U32 -> Maybe<&2, Me.St>, +s: Me.St, h: {f(y) == Some{s} : Maybe<&2, Me.St>}) -> {Maybe.bind(&2, U32, Me.St, x, f) == Some{s} : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, x, Some{y}, e) : {Maybe.bind(&2, U32, Me.St, _, f) == Some{s} : Maybe<&2, Me.St>}
  h

def then.after(+x: Maybe<&2, Me.St>, +ws: List<&2, U32>, +ds: Mm.Buffers, +e: {x == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, -f: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, +s: Me.St, h: {f(ws)(ds) == Some{s} : Maybe<&2, Me.St>}) -> {Me.St.then(x, f) == Some{s} : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, Me.St>, x, Some{Me.St{ws, ds}}, e) : {Me.St.then(_, f) == Some{s} : Maybe<&2, Me.St>}
  h

def after.at(+x: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +l: Nat, +ws: List<&2, U32>, +ds: Mm.Buffers, +e: {x == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, h: Yes(Buffers(l, T.After(x, f)))) -> Yes(Buffers(l, f(ws)(ds))):
  %e : Yes(Buffers(l, T.After(_, f)))
  h

def Branch.t(+y: U32, +p: Sh.Code, +q: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers) -> T.Touches():
  Bool.pick(T.Touches(), U32.is_ne(y, 0), T.Code.touches(p, 0, 0, 0, vs, m), T.Code.touches(q, 0, 0, 0, vs, m))

def Branch.r(+y: U32, +p: Sh.Code, +q: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers) -> Maybe<&2, Me.St>:
  Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(p, 0, 0, 0, vs, m), Me.Code.run(q, 0, 0, 0, vs, m))

def Behind(+c: Sh.Code, +us: List<&2, U32>, +cs: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, 0, 0, 0, us, cs)

def Rest(+y: U32, +p: Sh.Code, +q: Sh.Code, +c: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers) -> T.Touches():
  T.Both(Branch.t(y, p, q, vs, m), T.After(Branch.r(y, p, q, vs, m), us => cs => Behind(c, us, cs)))

def branch(+y: U32, +p: Sh.Code, +q: Sh.Code, +c: Sh.Code, +w: Sh.Code, +l: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +h: Yes(Buffers(l, Rest(y, p, q, c, vs, m))),
  go: @+us: List<&2, U32> -> @+cs: Mm.Buffers -> @+ep: {Branch.r(y, p, q, vs, m) == Some{Me.St{us, cs}} : Maybe<&2, Me.St>} -> Yes(Buffers(l, Behind(c, us, cs))) -> Yes(Buffers(l, Behind(w, us, cs)))) -> Yes(Buffers(l, Rest(y, p, q, w, vs, m))):
  +tp = Branch.t(y, p, q, vs, m)
  +rp = Branch.r(y, p, q, vs, m)
  both(tp, T.After(rp, us => cs => Behind(w, us, cs)), l, left(tp, T.After(rp, us => cs => Behind(c, us, cs)), l, h),
    after(rp, us => cs => Behind(w, us, cs), l, +us => +cs => +ep => go(us)(cs)(ep)(after.at(rp, us => cs => Behind(c, us, cs), l, us, cs, ep, right(tp, T.After(rp, us => cs => Behind(c, us, cs)), l, h)))))

# c and w come after a branch: what c touches fits, so what w touches
def seq.if(+t: Sh.Exp, +p: Sh.Code, +q: Sh.Code, +c: Sh.Code, +w: Sh.Code, +l: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +h: Yes(Buffers(l, T.Code.touches(Sh.Code.if{t, p, q, c}, 0, 0, 0, vs, m))),
  go: @+y: U32 -> @+ey: {Me.Exp.eval(t, 0, vs, m) == Some{y} : Maybe<&2, U32>} -> @+us: List<&2, U32> -> @+cs: Mm.Buffers -> @+ep: {Branch.r(y, p, q, vs, m) == Some{Me.St{us, cs}} : Maybe<&2, Me.St>} -> Yes(Buffers(l, Behind(c, us, cs))) -> Yes(Buffers(l, Behind(w, us, cs)))) ->
  Yes(Buffers(l, T.Code.touches(Sh.Code.if{t, p, q, w}, 0, 0, 0, vs, m))):
  +te = T.Exp.touches(t, 0, vs, m)
  +x = Me.Exp.eval(t, 0, vs, m)
  both(te, T.Next(x, +y => Rest(y, p, q, w, vs, m)), l, left(te, T.Next(x, +y => Rest(y, p, q, c, vs, m)), l, h),
    next(x, +y => Rest(y, p, q, w, vs, m), l, +y => +ey => branch(y, p, q, c, w, l, vs, m, next.at(x, +y => Rest(y, p, q, c, vs, m), l, y, ey, right(te, T.Next(x, +y => Rest(y, p, q, c, vs, m)), l, h)), go(y)(ey))))

def if.run(+t: Sh.Exp, +p: Sh.Code, +q: Sh.Code, +c: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +y: U32, +us: List<&2, U32>, +cs: Mm.Buffers, +s: Me.St, +ey: {Me.Exp.eval(t, 0, vs, m) == Some{y} : Maybe<&2, U32>}, +ep: {Branch.r(y, p, q, vs, m) == Some{Me.St{us, cs}} : Maybe<&2, Me.St>},
  r: {Me.Code.run(c, 0, 0, 0, us, cs) == Some{s} : Maybe<&2, Me.St>}) -> {Me.Code.run(Sh.Code.if{t, p, q, c}, 0, 0, 0, vs, m) == Some{s} : Maybe<&2, Me.St>}:
  then.set(Me.Exp.eval(t, 0, vs, m), y, ey, +y => Me.St.then(Branch.r(y, p, q, vs, m), us => cs => Me.Code.run(c, 0, 0, 0, us, cs)), s, then.after(Branch.r(y, p, q, vs, m), us, cs, ep, us => cs => Me.Code.run(c, 0, 0, 0, us, cs), s, r))

def seq(a: Sh.Code, +d: Sh.Code, +l: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +o: Yes(Flat(a)), +h: Yes(Buffers(l, T.Code.touches(a, 0, 0, 0, vs, m))), g: Then(a, d, l, vs, m)) -> Yes(Buffers(l, T.Code.touches(Ks.Seq(a, d), 0, 0, 0, vs, m))):
  match a:
    case Sh.Code.end{}:
      g(vs)(m)({==})
    case Sh.Code.set{+v, +e, +c}:
      +te = T.Exp.touches(e, 0, vs, m)
      +x = Me.Exp.eval(e, 0, vs, m)
      both(te, T.Next(x, y => T.Code.touches(Ks.Seq(c, d), 0, 0, 0, Me.With(U32, vs, v, 0, y), m)), l, left(te, T.Next(x, y => T.Code.touches(c, 0, 0, 0, Me.With(U32, vs, v, 0, y), m)), l, h),
        next(x, y => T.Code.touches(Ks.Seq(c, d), 0, 0, 0, Me.With(U32, vs, v, 0, y), m), l, +y => +ey =>
          seq(c, d, l, Me.With(U32, vs, v, 0, y), m, o, next.at(x, y => T.Code.touches(c, 0, 0, 0, Me.With(U32, vs, v, 0, y), m), l, y, ey, right(te, T.Next(x, y => T.Code.touches(c, 0, 0, 0, Me.With(U32, vs, v, 0, y), m)), l, h)),
            +ws => +ds => +r => g(ws)(ds)(then.set(x, y, ey, y => Me.Code.run(c, 0, 0, 0, Me.With(U32, vs, v, 0, y), m), Me.St{ws, ds}, r)))))
    case Sh.Code.if{+t, +p, +q, +c}:
      seq.if(t, p, q, c, Ks.Seq(c, d), l, vs, m, h, +y => +ey => +us => +cs => +ep => hc => seq(c, d, l, us, cs, o, hc, +ws => +ds => +r => g(ws)(ds)(if.run(t, p, q, c, vs, m, y, us, cs, Me.St{ws, ds}, ey, ep, r))))
    case Sh.Code.put{+u, +v, +e, +c}:
      K.ff(Yes(Buffers(l, T.Code.touches(Ks.Seq(Sh.Code.put{u, v, e, c}, d), 0, 0, 0, vs, m))), o)
    case Sh.Code.switch{+u, +v, +c}:
      K.ff(Yes(Buffers(l, T.Code.touches(Ks.Seq(Sh.Code.switch{u, v, c}, d), 0, 0, 0, vs, m))), o)
    case Sh.Code.case{+u, +c}:
      K.ff(Yes(Buffers(l, T.Code.touches(Ks.Seq(Sh.Code.case{u, c}, d), 0, 0, 0, vs, m))), o)

# The turn
# --------

def Op() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

# the turn does the operation k, which is none of the arrays
def Does(+k: U32, +vs: List<&2, U32>, +v: Mm.Buffers) -> Type:
  @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> @+e: {Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} -> {Me.Exp.eval(Op(), 0, ws, ds) == Some{k} : Maybe<&2, U32>}

def Plain(+l: Nat, +k: U32) -> Data:
  Yes(Chain(Ma.Ops.cases(Ma.Ops.all()), l, k, 0))

def head.ok(l: Nat) -> Yes(Known(l, Ks.Turn.head())):
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

def tail.ok(l: Nat) -> Yes(Known(l, Ma.Tested(Ks.Turn.tail()))):
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sw(+l: Nat, +k: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +e: {Me.Exp.eval(Op(), 0, ws, ds) == Some{k} : Maybe<&2, U32>}, +p: Plain(l, k)) -> Yes(Buffers(l, T.Code.touches(Ks.Turn.sw(), 0, 0, 0, ws, ds))):
  +cs = Ma.Ops.cases(Ma.Ops.all())
  +t = Ma.Tested(Ks.Turn.tail())
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Op(), 0, ws, ds), Some{k}, e) : Yes(Buffers(l, T.Both(T.Exp.touches(Op(), 0, ws, ds), T.Next(_, +x => T.Both(T.Code.touches(cs, 0, x, 0, ws, ds), T.After(Me.Code.run(cs, 0, x, 0, ws, ds), us => bs => T.Code.touches(t, 0, 0, 0, us, bs)))))))
  both(T.Code.touches(cs, 0, k, 0, ws, ds), T.After(Me.Code.run(cs, 0, k, 0, ws, ds), us => bs => T.Code.touches(t, 0, 0, 0, us, bs)), l, chain(cs, l, k, 0, ws, ds, p),
    after(Me.Code.run(cs, 0, k, 0, ws, ds), us => bs => T.Code.touches(t, 0, 0, 0, us, bs), l, +us => +bs => +_ => known(t, 0, 0, us, bs, l, tail.ok(l), {==})))

# LEMMA
def buffers(+l: Nat, +k: U32, +vs: List<&2, U32>, +v: Mm.Buffers, does: Does(k, vs, v), +p: Plain(l, k)) -> Yes(Buffers(l, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))):
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : Yes(Buffers(l, T.Code.touches(_, 0, 0, 0, vs, v)))
  seq(Ks.Turn.head(), Ks.Turn.sw(), l, vs, v, {==}, known(Ks.Turn.head(), 0, 0, vs, v, l, head.ok(l), {==}), +ws => +ds => +r => sw(l, k, ws, ds, does(ws)(ds)(r), p))

# Which words of control
# ----------------------

def le.links(+two: Nat) -> {Nat.is_le(Sl.Slice.links(two), Sl.Slice.size(two)) == True{} : Bool}:
  %K.add.comm(Sl.Slice.links(two), 128n) : {Nat.is_le(Sl.Slice.links(two), _) == True{} : Bool}
  K.le.add(Sl.Slice.links(two), 128n)

def links.fits(+two: Nat, sm: Sw.Small(two)) -> O.Fits(two):
  match sm:
    case Tuple{f, _}:
      Nm.fits.le(Nu.n32(), Sl.Slice.links(two), Sl.Slice.size(two), le.links(two), f)

def room.nat(+two: Nat, +p: Nat, sm: Sw.Small(two), +h: {Nat.is_lt(p, Sl.Slice.links(two)) == True{} : Bool}) -> Yes(O.Room(two, Gr.U(p))):
  match sm:
    case Tuple{+f, +g}:
      +size = Sl.Slice.size(two)
      +lt = K.lt.le.lt(p, Sl.Slice.links(two), size, h, le.links(two))
      +fp = Nm.fits.le(Nu.n32(), p, size, K.lt.weak(p, size, lt), f)
      K.and.i(U32.is_lt(Gr.U(p), 1073741824), U32.is_lt(Gr.U(p), Gr.U(size)), Fr.lt.pow30(p, Nm.fits.le(Nu.n30(), p, size, K.lt.weak(p, size, lt), g)), Sv.u.lt(p, size, fp, f, lt))

def room(+two: Nat, +i: U32, +sm: Sw.Small(two), +h: Yes(U32.is_lt(i, Gr.U(Sl.Slice.links(two))))) -> Yes(O.Room(two, i)):
  %Equal.sym(U32, i, Gr.U(U32.to_nat(i)), Fn.of(i)) : Yes(O.Room(two, _))
  room.nat(two, U32.to_nat(i), sm, (%Fn.to(Sl.Slice.links(two), links.fits(two, sm)) : {Nat.is_lt(U32.to_nat(i), _) == True{} : Bool}; Q.lt.nat(i, Gr.U(Sl.Slice.links(two)), h)))

# z: the buffer is control
def read.of(z: Bool, s: Bool, r: Bool, e: Bool, b: Yes(z || s), m: Yes(Bool.not(z) || r), h: Yes(Bool.not(z) || e)) -> Yes(s || (z && (r && e))):
  match z s r e:
    case True{} True{} _ _:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      h
    case True{} False{} False{} _:
      m
    case False{} True{} _ _:
      {==}
    case False{} False{} _ _:
      b

def write.of(z: Bool, s: Bool, +e: Bool, +r: Bool, b: Yes(z || s), h: Yes(Bool.not(z) || e), go: Yes(e) -> Yes(r)) -> Yes(s || (z && r)):
  match z s:
    case True{} True{}:
      {==}
    case True{} False{}:
      go(h)
    case False{} True{}:
      {==}
    case False{} False{}:
      b

def touch(t: T.Touch, +l: Nat, +two: Nat, +sm: Sw.Small(two), +b: Yes(Touch.buffer(l, t)), +m: Yes(Ea.Touch.may(Gr.U(two), t)), +h: Yes(Cu.In(Gr.U(Sl.Slice.links(two)), t))) -> Yes(O.Touch.fit(l, two, t)):
  match t:
    case T.Touch{False{}, +c, +i}:
      read.of(U32.is_eq(c, 0), O.Shared(l, c), Ea.Reads(i), U32.is_lt(i, Gr.U(Sl.Slice.links(two))), b, m, h)
    case T.Touch{True{}, +c, +i}:
      write.of(U32.is_eq(c, 0), O.Shared(l, c), U32.is_lt(i, Gr.U(Sl.Slice.links(two))), O.Room(two, i), b, h, g => room(two, i, sm, g))

# LEMMA
def fit(ts: T.Touches(), +l: Nat, +two: Nat, +sm: Sw.Small(two), +b: Yes(Buffers(l, ts)), +m: Yes(Ea.Touches.may(Gr.U(two), ts)), +h: Yes(Cu.Each(ts, Gr.U(Sl.Slice.links(two))))) -> Yes(O.Fit(l, two, ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +z = Gr.U(Sl.Slice.links(two))
      K.and.i(O.Touch.fit(l, two, t), O.Fit(l, two, rest), touch(t, l, two, sm, K.and.l(Touch.buffer(l, t), Buffers(l, rest), b), K.and.l(Ea.Touch.may(Gr.U(two), t), Ea.Touches.may(Gr.U(two), rest), m), K.and.l(Cu.In(z, t), Cu.Each(rest, z), h)),
        fit(rest, l, two, sm, K.and.r(Touch.buffer(l, t), Buffers(l, rest), b), K.and.r(Ea.Touch.may(Gr.U(two), t), Ea.Touches.may(Gr.U(two), rest), m), K.and.r(Cu.In(z, t), Cu.Each(rest, z), h)))

# The operations
# --------------

def jump.one(l: Nat) -> Plain(l, Ma.Op.number(Ma.Op.jump_one{})):
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

def jump.two(l: Nat) -> Plain(l, Ma.Op.number(Ma.Op.jump_two{})):
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

def goto.one(l: Nat) -> Plain(l, Ma.Op.number(Ma.Op.goto_one{})):
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

def new(l: Nat) -> Plain(l, Ma.Op.number(Ma.Op.new{})):
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

# All at once
# -----------

# what the way of the walk says of the turn from vs and w: which words of control it touches, and that it keeps the rule q in the memory
def Says(+two: Nat, +q: Ck.Rule, +vs: List<&2, U32>, +w: Mm.Buffers) -> Data:
  K.P2(Yes(Ea.Touches.may(Gr.U(two), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, w))), K.P2(Yes(Cu.Each(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, w), Gr.U(Sl.Slice.links(two)))), Yes(Mo.Touches.may(q, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, w)))))

# LEMMA: the turn of the walk is the turn of the lane l on what it sees. ys: the frames that it noted since the call, behind n others
def turn(+l: Nat, +two: Nat, +ys: N.Halfs(), +n: Nat, +s: S.Space, +k: U32, +vs: List<&2, U32>, +ws: List<&2, U32>, +w: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +q: Ck.Rule, +sm: Sw.Small(two), h: O.Sees(l, two, ys, n, s, w, v), +run: N.Turned(vs, w, ws, w2),
  y: Says(two, q, vs, w), b: O.Barred(ys, n, s, q), does: Does(k, vs, w), +p: Plain(l, k)) -> O.After(l, two, ys, n, s, ws, w2, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v)):
  match run y:
    case Tuple{_, +r} Tuple{+m, Tuple{+z, +g}}:
      O.code(l, two, ys, n, s, Ma.Turn(), vs, ws, w, v, w2, q, h, r, links.fits(two, sm), fit(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, w), l, two, sm, buffers(l, k, vs, w, does, p), m, z), g, b)
