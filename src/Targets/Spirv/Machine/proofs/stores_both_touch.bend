# A code touches the same words on two memories
# =============================================
#
# As ./together_alike.bend, for the two memories of ./stores_both.bend: each word that the code reads is the same in both, and a word that it only writes may differ when it is there in both. LEMMA same.

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./together.bend as T
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./together_code.bend as Ct
import ./together_law.bend as Tl
import ./together_alike.bend as Ta
import ./like_code.bend as Lc
import ./stores_both.bend as Bo

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# Expressions
# -----------

def exp(+pp: Bo.Two, e: Sh.Exp, +n: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +tc: Xt.Subs(Ta.E(e, n, vs, m), ts), +a: Bo.Rel(pp, ts, m, u)) -> {Ta.E(e, n, vs, u) == Ta.E(e, n, vs, m) : T.Touches()}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.lane{}:
      {==}
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, {Ta.E(Sh.Exp.at{b, i}, n, vs, u) == Ta.E(Sh.Exp.at{b, i}, n, vs, m) : T.Touches()}, Me.Exp.eval(i, n, vs, m), v => Me.Read(m, b, v), x, h,
        +v => +p => q => Ta.both.same(Ta.E(i, n, vs, u), Ta.Read(i, b, n, vs, u), Ta.E(i, n, vs, m), Ta.Read(i, b, n, vs, m), exp(pp, i, n, vs, ts, m, u, v, p, Xt.subs.l(Ta.E(i, n, vs, m), Ta.Read(i, b, n, vs, m), ts, tc), a),
          Ta.next.same(j => [T.Touch{False{}, b, j}], j => [T.Touch{False{}, b, j}], Me.Exp.eval(i, n, vs, u), Me.Exp.eval(i, n, vs, m), v, Lc.exp(~Bo.Two, ~Bo.Rel, ~Bo.reads, pp, i, n, vs, ts, m, u, v, p, Xt.subs.l(Ta.E(i, n, vs, m), Ta.Read(i, b, n, vs, m), ts, tc), a), p, {==})))
    case Sh.Exp.op{+o, +y, +z}:
      X.given(U32, U32, {Ta.E(Sh.Exp.op{o, y, z}, n, vs, u) == Ta.E(Sh.Exp.op{o, y, z}, n, vs, m) : T.Touches()}, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g)), x, h,
        +v => +p => q => X.given(U32, U32, {Ta.E(Sh.Exp.op{o, y, z}, n, vs, u) == Ta.E(Sh.Exp.op{o, y, z}, n, vs, m) : T.Touches()}, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g), x, q,
          +g => +p2 => _ => Ta.both.same(Ta.E(y, n, vs, u), Ta.E(z, n, vs, u), Ta.E(y, n, vs, m), Ta.E(z, n, vs, m), exp(pp, y, n, vs, ts, m, u, v, p, Xt.subs.l(Ta.E(y, n, vs, m), Ta.E(z, n, vs, m), ts, tc), a), exp(pp, z, n, vs, ts, m, u, g, p2, Xt.subs.r(Ta.E(y, n, vs, m), Ta.E(z, n, vs, m), ts, tc), a))))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, {Ta.E(y, n, vs, u) == Ta.E(y, n, vs, m) : T.Touches()}, Me.Exp.eval(y, n, vs, m), v => Some{Me.Ones(v)}, x, h, +v => +p => _ => exp(pp, y, n, vs, ts, m, u, v, p, tc, a))
    case Sh.Exp.pick{+c, +y, +z}:
      +tr = Xt.subs.r(Ta.E(c, n, vs, m), T.Both(Ta.E(y, n, vs, m), Ta.E(z, n, vs, m)), ts, tc)
      X.given(U32, U32, {Ta.E(Sh.Exp.pick{c, y, z}, n, vs, u) == Ta.E(Sh.Exp.pick{c, y, z}, n, vs, m) : T.Touches()}, Me.Exp.eval(c, n, vs, m), +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)})), x, h,
        +v => +p => q => X.given(U32, U32, {Ta.E(Sh.Exp.pick{c, y, z}, n, vs, u) == Ta.E(Sh.Exp.pick{c, y, z}, n, vs, m) : T.Touches()}, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}), x, q,
          +g => +p2 => q2 => X.given(U32, U32, {Ta.E(Sh.Exp.pick{c, y, z}, n, vs, u) == Ta.E(Sh.Exp.pick{c, y, z}, n, vs, m) : T.Touches()}, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}, x, q2,
            +s => +p3 => _ => Ta.both.same(Ta.E(c, n, vs, u), T.Both(Ta.E(y, n, vs, u), Ta.E(z, n, vs, u)), Ta.E(c, n, vs, m), T.Both(Ta.E(y, n, vs, m), Ta.E(z, n, vs, m)), exp(pp, c, n, vs, ts, m, u, v, p, Xt.subs.l(Ta.E(c, n, vs, m), T.Both(Ta.E(y, n, vs, m), Ta.E(z, n, vs, m)), ts, tc), a),
              Ta.both.same(Ta.E(y, n, vs, u), Ta.E(z, n, vs, u), Ta.E(y, n, vs, m), Ta.E(z, n, vs, m), exp(pp, y, n, vs, ts, m, u, g, p2, Xt.subs.l(Ta.E(y, n, vs, m), Ta.E(z, n, vs, m), ts, tr), a), exp(pp, z, n, vs, ts, m, u, s, p3, Xt.subs.r(Ta.E(y, n, vs, m), Ta.E(z, n, vs, m), ts, tr), a))))))

# Code
# ----

def rest(+pp: Bo.Two, +r: Mst(), +w: Mst(), +d: Sh.Code, +n: U32, +k: U32, +i: U32, +ws: Vs(), +cs: Mm.Buffers, +ts: T.Touches(), er: {r == Some{Me.St{ws, cs}} : Mst()}, h: Lc.Res(~Bo.Two, ~Bo.Rel, pp, ts, w, Me.St{ws, cs}), next: @+u2: Mm.Buffers -> Bo.Rel(pp, ts, cs, u2) -> {Ta.Cs(d, n, k, i, ws, u2) == Ta.Cs(d, n, k, i, ws, cs) : T.Touches()}) ->
    {T.After(w, vs => bs => T.Code.touches(d, n, k, i, vs, bs)) == T.After(r, vs => bs => T.Code.touches(d, n, k, i, vs, bs)) : T.Touches()}:
  match h:
    case (+u2, (e, a)):
      Ta.after.same(vs => bs => T.Code.touches(d, n, k, i, vs, bs), vs => bs => T.Code.touches(d, n, k, i, vs, bs), w, r, ws, u2, cs, e, er, next(u2)(a))

def two.res(+pp: Bo.Two, +a1: Sh.Code, +b: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, +s: Me.St, +ts: T.Touches(), +a: Bo.Rel(pp, ts, m, u), h: {Ta.Two(a1, b, n, k, i, vs, m, x) == Some{s} : Mst()}, g: Xt.Subs(Ta.Two.touches(a1, b, n, k, i, vs, m, x), ts)) -> Lc.Res(~Bo.Two, ~Bo.Rel, pp, ts, Ta.Two(a1, b, n, k, i, vs, u, x), s):
  Lc.branch(~Bo.Two, ~Bo.Rel, pp, U32.is_ne(x, 0), ts, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), s, h, g,
    p3 => tg => Lc.code(~Bo.Two, ~Bo.Rel, ~Bo.reads, ~Bo.writes, pp, a1, n, k, i, vs, ts, m, u, s, p3, tg, a), p3 => tg => Lc.code(~Bo.Two, ~Bo.Rel, ~Bo.reads, ~Bo.writes, pp, b, n, k, i, vs, ts, m, u, s, p3, tg, a))

def put.on(+pp: Bo.Two, +b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, +z: Mm.Buffers, +ts: T.Touches(), +em: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +eu: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, +pm: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>},
  g: Bo.Goal(pp, ts, u, b, j, x, z), next: @+u2: Mm.Buffers -> Bo.Rel(pp, ts, z, u2) -> {Ta.Cs(d, n, k, i, vs, u2) == Ta.Cs(d, n, k, i, vs, z) : T.Touches()}) -> {Ta.Puts(b, e, d, n, k, i, vs, u, j) == Ta.Puts(b, e, d, n, k, i, vs, m, j) : T.Touches()}:
  match g:
    case (+u2, (+pu, a2)):
      Ta.put.same(b, e, d, n, k, i, vs, m, u, j, x, z, u2, em, eu, pm, pu, next(u2)(a2))

def put.goes(+pp: Bo.Two, +b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, +z: Mm.Buffers, +s: Me.St, +ts: T.Touches(), +em: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +eu: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, +pm: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +a: Bo.Rel(pp, ts, m, u),
  tp: Xt.Subs(Ta.Puts(b, e, d, n, k, i, vs, m, j), ts), next: @+u2: Mm.Buffers -> @+a2: Bo.Rel(pp, ts, z, u2) -> @+g: Xt.Subs(Ta.Cs(d, n, k, i, vs, z), ts) -> {Ta.Cs(d, n, k, i, vs, u2) == Ta.Cs(d, n, k, i, vs, z) : T.Touches()}) -> {Ta.Puts(b, e, d, n, k, i, vs, u, j) == Ta.Puts(b, e, d, n, k, i, vs, m, j) : T.Touches()}:
  (+t, tr) = tp
  +g = {Ct.subs.write(Me.Write(m, b, j, x), vs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), z, ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), y => Ta.Wrote(b, d, n, k, i, vs, m, j, y), x, ts, tr, em), pm) : Xt.Subs(Ta.Cs(d, n, k, i, vs, z), ts)}
  put.on(pp, b, e, d, n, k, i, vs, m, u, j, x, z, ts, em, eu, pm, Bo.writes(pp, ts, b, j, x, m, u, z, a, t, pm), +u2 => a2 => next(u2)(a2)(g))

def if.goes(+pp: Bo.Two, +a1: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, +ws: Vs(), +cs: Mm.Buffers, +ts: T.Touches(), +p2: {Ta.Two(a1, b, n, k, i, vs, m, x) == Some{Me.St{ws, cs}} : Mst()}, +a: Bo.Rel(pp, ts, m, u), +g: Xt.Subs(Ta.Ifs(a1, b, d, n, k, i, vs, m, x), ts),
  ca: {Me.Code.run(a1, n, k, i, vs, m) == Some{Me.St{ws, cs}} : Mst()} -> Xt.Subs(Ta.Cs(a1, n, k, i, vs, m), ts) -> {Ta.Cs(a1, n, k, i, vs, u) == Ta.Cs(a1, n, k, i, vs, m) : T.Touches()}, cb: {Me.Code.run(b, n, k, i, vs, m) == Some{Me.St{ws, cs}} : Mst()} -> Xt.Subs(Ta.Cs(b, n, k, i, vs, m), ts) -> {Ta.Cs(b, n, k, i, vs, u) == Ta.Cs(b, n, k, i, vs, m) : T.Touches()},
  next: @+u2: Mm.Buffers -> @+a2: Bo.Rel(pp, ts, cs, u2) -> @+g: Xt.Subs(Ta.Cs(d, n, k, i, ws, cs), ts) -> {Ta.Cs(d, n, k, i, ws, u2) == Ta.Cs(d, n, k, i, ws, cs) : T.Touches()}) -> {Ta.Ifs(a1, b, d, n, k, i, vs, u, x) == Ta.Ifs(a1, b, d, n, k, i, vs, m, x) : T.Touches()}:
  +tw = Ta.Two.touches(a1, b, n, k, i, vs, m, x)
  +ta = {T.After(Ta.Two(a1, b, n, k, i, vs, m, x), us => bs => T.Code.touches(d, n, k, i, us, bs)) : T.Touches()}
  +g1 = {Xt.subs.l(tw, ta, ts, g) : Xt.Subs(tw, ts)}
  +g2 = {Ct.subs.after(Ta.Two(a1, b, n, k, i, vs, m, x), us => bs => T.Code.touches(d, n, k, i, us, bs), ws, cs, ts, Xt.subs.r(tw, ta, ts, g), p2) : Xt.Subs(Ta.Cs(d, n, k, i, ws, cs), ts)}
  Ta.both.same(Ta.Two.touches(a1, b, n, k, i, vs, u, x), T.After(Ta.Two(a1, b, n, k, i, vs, u, x), us => bs => T.Code.touches(d, n, k, i, us, bs)), tw, ta,
    Ta.branch(U32.is_ne(x, 0), Me.St{ws, cs}, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), ts, Ta.Cs(a1, n, k, i, vs, m), Ta.Cs(b, n, k, i, vs, m), Ta.Cs(a1, n, k, i, vs, u), Ta.Cs(b, n, k, i, vs, u), p2, g1, ca, cb),
    rest(pp, Ta.Two(a1, b, n, k, i, vs, m, x), Ta.Two(a1, b, n, k, i, vs, u, x), d, n, k, i, ws, cs, ts, p2, two.res(pp, a1, b, n, k, i, vs, m, u, x, Me.St{ws, cs}, ts, a, p2, g1), +u2 => a2 => next(u2)(a2)(g2)))

def switch.goes(+pp: Bo.Two, +c1: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, +ws: Vs(), +cs: Mm.Buffers, +ts: T.Touches(), +p2: {Me.Code.run(c1, n, x, 0, vs, m) == Some{Me.St{ws, cs}} : Mst()}, +a: Bo.Rel(pp, ts, m, u), +g: Xt.Subs(Ta.Switch(c1, d, n, k, i, vs, m, x), ts),
  cc: Xt.Subs(Ta.Cs(c1, n, x, 0, vs, m), ts) -> {Ta.Cs(c1, n, x, 0, vs, u) == Ta.Cs(c1, n, x, 0, vs, m) : T.Touches()}, next: @+u2: Mm.Buffers -> @+a2: Bo.Rel(pp, ts, cs, u2) -> @+g: Xt.Subs(Ta.Cs(d, n, k, i, ws, cs), ts) -> {Ta.Cs(d, n, k, i, ws, u2) == Ta.Cs(d, n, k, i, ws, cs) : T.Touches()}) ->
    {Ta.Switch(c1, d, n, k, i, vs, u, x) == Ta.Switch(c1, d, n, k, i, vs, m, x) : T.Touches()}:
  +tw = Ta.Cs(c1, n, x, 0, vs, m)
  +ta = {T.After(Me.Code.run(c1, n, x, 0, vs, m), us => bs => T.Code.touches(d, n, k, i, us, bs)) : T.Touches()}
  +g1 = {Xt.subs.l(tw, ta, ts, g) : Xt.Subs(tw, ts)}
  +g2 = {Ct.subs.after(Me.Code.run(c1, n, x, 0, vs, m), us => bs => T.Code.touches(d, n, k, i, us, bs), ws, cs, ts, Xt.subs.r(tw, ta, ts, g), p2) : Xt.Subs(Ta.Cs(d, n, k, i, ws, cs), ts)}
  Ta.both.same(Ta.Cs(c1, n, x, 0, vs, u), T.After(Me.Code.run(c1, n, x, 0, vs, u), us => bs => T.Code.touches(d, n, k, i, us, bs)), tw, ta, cc(g1),
    rest(pp, Me.Code.run(c1, n, x, 0, vs, m), Me.Code.run(c1, n, x, 0, vs, u), d, n, k, i, ws, cs, ts, p2, Lc.code(~Bo.Two, ~Bo.Rel, ~Bo.reads, ~Bo.writes, pp, c1, n, x, 0, vs, ts, m, u, Me.St{ws, cs}, p2, g1, a), +u2 => a2 => next(u2)(a2)(g2)))

# LEMMA
def code(+pp: Bo.Two, c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Mst()}, +tc: Xt.Subs(Ta.Cs(c, n, k, i, vs, m), ts), +a: Bo.Rel(pp, ts, m, u)) -> {Ta.Cs(c, n, k, i, vs, u) == Ta.Cs(c, n, k, i, vs, m) : T.Touches()}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      +te = Ta.E(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(e, n, vs, m), y => Ta.Sets(v, d, n, k, i, vs, m, y)) : T.Touches()}
      +t1 = {Xt.subs.l(te, tn, ts, tc) : Xt.Subs(te, ts)}
      +t2 = {Xt.subs.r(te, tn, ts, tc) : Xt.Subs(tn, ts)}
      X.given(U32, Me.St, {Ta.Cs(Sh.Code.set{v, e, d}, n, k, i, vs, u) == Ta.Cs(Sh.Code.set{v, e, d}, n, k, i, vs, m) : T.Touches()}, Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        +x => +p => +q => Ta.both.same(Ta.E(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), y => Ta.Sets(v, d, n, k, i, vs, u, y)), te, tn, exp(pp, e, n, vs, ts, m, u, x, p, t1, a),
          Ta.next.same(y => Ta.Sets(v, d, n, k, i, vs, u, y), y => Ta.Sets(v, d, n, k, i, vs, m, y), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, Lc.exp(~Bo.Two, ~Bo.Rel, ~Bo.reads, pp, e, n, vs, ts, m, u, x, p, t1, a), p,
            code(pp, d, n, k, i, Me.With(U32, vs, v, 0, x), ts, m, u, s, q, Xt.subs.next(Me.Exp.eval(e, n, vs, m), y => Ta.Sets(v, d, n, k, i, vs, m, y), x, ts, t2, p), a))))
    case Sh.Code.put{+b, +y, +e, +d}:
      +ty = Ta.E(y, n, vs, m)
      +te = Ta.E(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(y, n, vs, m), +j => Ta.Puts(b, e, d, n, k, i, vs, m, j)) : T.Touches()}
      +t1 = {Xt.subs.l(ty, T.Both(te, tn), ts, tc) : Xt.Subs(ty, ts)}
      +t0 = {Xt.subs.r(ty, T.Both(te, tn), ts, tc) : Xt.Subs(T.Both(te, tn), ts)}
      +t2 = {Xt.subs.l(te, tn, ts, t0) : Xt.Subs(te, ts)}
      +t3 = {Xt.subs.r(te, tn, ts, t0) : Xt.Subs(tn, ts)}
      X.given(U32, Me.St, {Ta.Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, u) == Ta.Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, m) : T.Touches()}, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z))), s, h,
        +v => +p => q => X.given(U32, Me.St, {Ta.Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, u) == Ta.Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, m) : T.Touches()}, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z)), s, q,
          +x => +p2 => q2 => X.given(Mm.Buffers, Me.St, {Ta.Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, u) == Ta.Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, m) : T.Touches()}, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z), s, q2,
            +z => +p3 => +q3 => Ta.both.same(Ta.E(y, n, vs, u), T.Both(Ta.E(e, n, vs, u), T.Next(Me.Exp.eval(y, n, vs, u), +j => Ta.Puts(b, e, d, n, k, i, vs, u, j))), ty, T.Both(te, tn), exp(pp, y, n, vs, ts, m, u, v, p, t1, a),
              Ta.both.same(Ta.E(e, n, vs, u), T.Next(Me.Exp.eval(y, n, vs, u), +j => Ta.Puts(b, e, d, n, k, i, vs, u, j)), te, tn, exp(pp, e, n, vs, ts, m, u, x, p2, t2, a),
                Ta.next.same(+j => Ta.Puts(b, e, d, n, k, i, vs, u, j), +j => Ta.Puts(b, e, d, n, k, i, vs, m, j), Me.Exp.eval(y, n, vs, u), Me.Exp.eval(y, n, vs, m), v, Lc.exp(~Bo.Two, ~Bo.Rel, ~Bo.reads, pp, y, n, vs, ts, m, u, v, p, t1, a), p,
                  put.goes(pp, b, e, d, n, k, i, vs, m, u, v, x, z, s, ts, p2, Lc.exp(~Bo.Two, ~Bo.Rel, ~Bo.reads, pp, e, n, vs, ts, m, u, x, p2, t2, a), p3, a, Xt.subs.next(Me.Exp.eval(y, n, vs, m), +j => Ta.Puts(b, e, d, n, k, i, vs, m, j), v, ts, t3, p), +u2 => +a2 => +g => code(pp, d, n, k, i, vs, ts, z, u2, s, q3, g, a2))))))))
    case Sh.Code.if{+e, +a1, +b, +d}:
      +te = Ta.E(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(e, n, vs, m), +x => Ta.Ifs(a1, b, d, n, k, i, vs, m, x)) : T.Touches()}
      +t1 = {Xt.subs.l(te, tn, ts, tc) : Xt.Subs(te, ts)}
      +t2 = {Xt.subs.r(te, tn, ts, tc) : Xt.Subs(tn, ts)}
      X.given(U32, Me.St, {Ta.Cs(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u) == Ta.Cs(Sh.Code.if{e, a1, b, d}, n, k, i, vs, m) : T.Touches()}, Me.Exp.eval(e, n, vs, m), x => Me.St.then(Ta.Two(a1, b, n, k, i, vs, m, x), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h,
        +x => +p => q => C.ran({Ta.Cs(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u) == Ta.Cs(Sh.Code.if{e, a1, b, d}, n, k, i, vs, m) : T.Touches()}, Ta.Two(a1, b, n, k, i, vs, m, x), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q,
          +ws => +cs => +p2 => +q2 =>
            Ta.both.same(Ta.E(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), +y => Ta.Ifs(a1, b, d, n, k, i, vs, u, y)), te, tn, exp(pp, e, n, vs, ts, m, u, x, p, t1, a),
              Ta.next.same(+y => Ta.Ifs(a1, b, d, n, k, i, vs, u, y), +y => Ta.Ifs(a1, b, d, n, k, i, vs, m, y), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, Lc.exp(~Bo.Two, ~Bo.Rel, ~Bo.reads, pp, e, n, vs, ts, m, u, x, p, t1, a), p,
                if.goes(pp, a1, b, d, n, k, i, vs, m, u, x, ws, cs, ts, p2, a, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +y => Ta.Ifs(a1, b, d, n, k, i, vs, m, y), x, ts, t2, p), p3 => tg => code(pp, a1, n, k, i, vs, ts, m, u, Me.St{ws, cs}, p3, tg, a), p3 => tg => code(pp, b, n, k, i, vs, ts, m, u, Me.St{ws, cs}, p3, tg, a),
                  +u2 => +a2 => +g => code(pp, d, n, k, i, ws, ts, cs, u2, s, q2, g, a2))))))
    case Sh.Code.switch{+e, +c1, +d}:
      +te = Ta.E(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(e, n, vs, m), +x => Ta.Switch(c1, d, n, k, i, vs, m, x)) : T.Touches()}
      +t1 = {Xt.subs.l(te, tn, ts, tc) : Xt.Subs(te, ts)}
      +t2 = {Xt.subs.r(te, tn, ts, tc) : Xt.Subs(tn, ts)}
      X.given(U32, Me.St, {Ta.Cs(Sh.Code.switch{e, c1, d}, n, k, i, vs, u) == Ta.Cs(Sh.Code.switch{e, c1, d}, n, k, i, vs, m) : T.Touches()}, Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h,
        +x => +p => q => C.ran({Ta.Cs(Sh.Code.switch{e, c1, d}, n, k, i, vs, u) == Ta.Cs(Sh.Code.switch{e, c1, d}, n, k, i, vs, m) : T.Touches()}, Me.Code.run(c1, n, x, 0, vs, m), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q,
          +ws => +cs => +p2 => +q2 =>
            Ta.both.same(Ta.E(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), +y => Ta.Switch(c1, d, n, k, i, vs, u, y)), te, tn, exp(pp, e, n, vs, ts, m, u, x, p, t1, a),
              Ta.next.same(+y => Ta.Switch(c1, d, n, k, i, vs, u, y), +y => Ta.Switch(c1, d, n, k, i, vs, m, y), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, Lc.exp(~Bo.Two, ~Bo.Rel, ~Bo.reads, pp, e, n, vs, ts, m, u, x, p, t1, a), p,
                switch.goes(pp, c1, d, n, k, i, vs, m, u, x, ws, cs, ts, p2, a, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +y => Ta.Switch(c1, d, n, k, i, vs, m, y), x, ts, t2, p), tg => code(pp, c1, n, x, 0, vs, ts, m, u, Me.St{ws, cs}, p2, tg, a), +u2 => +a2 => +g => code(pp, d, n, k, i, ws, ts, cs, u2, s, q2, g, a2))))))
    case Sh.Code.case{+a1, +c1}:
      Ta.branch(U32.is_eq(i, k), s, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(c1, n, k, U32.inc(i), vs, m), ts, Ta.Cs(a1, n, k, i, vs, m), Ta.Cs(c1, n, k, U32.inc(i), vs, m), Ta.Cs(a1, n, k, i, vs, u), Ta.Cs(c1, n, k, U32.inc(i), vs, u), h, tc,
        p => tg => code(pp, a1, n, k, i, vs, ts, m, u, s, p, tg, a), p => tg => code(pp, c1, n, k, U32.inc(i), vs, ts, m, u, s, p, tg, a))

def Touches(+c: Sh.Code, +vs: Vs(), +w: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, 0, 0, 0, vs, w)

# LEMMA
def same(+c: Sh.Code, +vs: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +s: Me.St, +h: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{s} : Mst()}, +a: Bo.All(Touches(c, vs, w), w, v)) -> {Touches(c, vs, v) == Touches(c, vs, w) : T.Touches()}:
  +ts = {Touches(c, vs, w) : T.Touches()}
  code(Bo.Two{w, v, ts}, c, 0, 0, 0, vs, ts, w, v, s, h, Tl.subs.all(ts), ({==}, (a, (Nil{}, (({==}, {==}), ((Unit{}, Unit{}), Unit{}))))))
