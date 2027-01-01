# Link: the code of parts
# =======================
#
# How the codes of the parts of an expression, a test and an operation go one after another.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./good.bend as Go
import ./state.bend as Sa
import ./labs.bend as La
import ./short.bend as Sh
import ./sim_read.bend as Sr
import ./sim_load.bend as Sl
import ./sim_part.bend as Pa
import ./sim_field.bend as Sf
import ./sim_tests.bend as Te
import ./sim_ops.bend as Os
import ./ops_prims.bend as Bt
import ./uses.bend as Us
import ../../shared/proofs/access.bend as A

# One code after another
# ----------------------

# a code pushes the word y, and then one pushes w
def seq(+p: Pc.Pl, +xs: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +ys: Pc.Is(), +su: Pc.Els(), +y: Nt.Wd, +ps: Pc.Is(), +sv: Pc.Els(), +w: Nt.Wd, a: Sr.Gets(p, xs, st, h, l, ys, su, y),
  b: @+hx: U32 -> @+lx: U32 -> @+rx: Re.Is(Pc.Pl.n(p), y, hx, lx) -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(p, ys, Con{Fg.El.w{hx, lx}, su}, h2, l2, ps, sv, w)) -> Sr.Gets(p, xs, st, h, l, ps, sv, w):
  (+hx, a1) = a
  (+lx, a2) = a1
  (+rx, a3) = a2
  (+h2, a4) = a3
  (+l2, a5) = a4
  Pa.after(p, xs, st, h, l, ys, Con{Fg.El.w{hx, lx}, su}, h2, l2, ps, sv, w, a5, b(hx, lx, rx, h2, l2))

def good.gets(+p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), +w: Nt.Wd, g: Go.Good(p, xs, su, h, l, ps, w, st)) -> Sr.Gets(p, xs, su, h, l, ps, st, w):
  (k, q) = g
  (Re.Hi(Pc.Pl.n(p), w), (Re.Lw(Pc.Pl.n(p), w), (Re.own(Pc.Pl.n(p), w, k), q)))

# Parts of a cell
# ---------------
#
# x0: what Native gives for an expression; ih: its code pushes this word.

def load(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +xs: Pc.Is(), ih: @+y: Nt.Wd -> @ey: {x0 == Some{y} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, Em.Put.load(i, ps), st, y),
  +e: {Nt.Exp.load.run(m, pages, a, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a:
    case Some{+y}:
      seq(p, xs, st, h, l, Em.Put.load(i, ps), st, y, ps, st, w, ih(y, ea), hx => lx => rx => h2 => l2 => Sl.load(y, p, i, ps, st, h2, l2, hx, lx, r, w, hp, ws, m, gs, pages, few, s, rx, e))
    case None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

def field(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +k: Tb.Key(), +i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +kn: Us.Knows(Em.Field.put(Nt.Special.of(k), i, 0, Nil{}), Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +xs: Pc.Is(), ih: @+y: Nt.Wd -> @ey: {x0 == Some{y} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, Em.Field.put(Nt.Special.of(k), i, Pc.Pl.t(p), ps), st, y),
  +e: {Nt.Exp.field.run(m, pages, k, a, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a:
    case Some{+y}:
      seq(p, xs, st, h, l, Em.Field.put(Nt.Special.of(k), i, Pc.Pl.t(p), ps), st, y, ps, st, w, ih(y, ea), hx => lx => rx => h2 => l2 => Sf.field(k, y, p, i, ps, st, h2, l2, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, kn, e))
    case None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

def byte.none(x: Nt.Wd, -m: Sa.Wds(), -pages: Nat) -> {Nt.Exp.byte.run(m, pages, Some{x}, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def byte(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +xs: Pc.Is(), +ys: Pc.Is(), ihx: @+x: Nt.Wd -> @ex: {x0 == Some{x} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, ys, st, x),
  ihy: @+y: Nt.Wd -> @ey: {y0 == Some{y} : Maybe<&2, Nt.Wd>} -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, ys, su, h1, l1, Sl.Byte.put(ps), su, y), +e: {Nt.Exp.byte.run(m, pages, a, b) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a b:
    case Some{+x} Some{+y}:
      seq(p, xs, st, h, l, ys, st, x, ps, st, w, ihx(x, ea), hx => lx => rx => h2 => l2 =>
        seq(p, ys, Con{Fg.El.w{hx, lx}, st}, h2, l2, Sl.Byte.put(ps), Con{Fg.El.w{hx, lx}, st}, y, ps, st, w, ihy(y, eb, Con{Fg.El.w{hx, lx}, st}, h2, l2), hy => ly => ry => h3 => l3 => Sl.byte(x, y, p, ps, st, h3, l3, hx, lx, hy, ly, r, w, hp, ws, m, gs, pages, few, s, rx, ry, e)))
    case Some{+x} None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, (%byte.none(x, m, pages) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case None{} _:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

# Two words
# ---------

# the second word, when the operation looks at it. k: its code, before another one; G: its labels
def second(two: Bool, +p: Pc.Pl, -k: Pc.Is() -> Pc.Is(), +qs: Pc.Is(), +mid: Fg.El, +st: Pc.Els(), +h: U32, +l: U32, -yw: Nt.Wd, -G: Data, g: La.Opt(two, G), ih: @g: G -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, k(qs), su, h1, l1, qs, su, yw)) ->
  Sigma<&2, &2, U32, hy => Sigma<&2, &2, U32, ly => K.P2(Te.Second(two, Pc.Pl.n(p), yw, hy, ly), Pc.Runs(p, Em.Second.put(two, k, qs), Con{mid, st}, h, l, qs, Te.Opnds(two, hy, ly, mid, st)))>>:
  match two:
    case True{}:
      ih(g, Con{mid, st}, h, l)
    case False{}:
      (0, (0, (Unit{}, Pc.none(p, qs, Con{mid, st}, h, l))))

def test.last(+o: Nt.Test, +xw: Nt.Wd, +yw: Nt.Wd, +c: Bool, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +ye: Nt.Exp, +hp: Em.Hp, +hx: U32, +lx: U32, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), xw, hx, lx), gf: Us.Knows(Em.Test.fin(o, 0, Nil{}), Pc.Pl.n(p)), +v: {Nt.Test.is_valid(o) == True{} : Bool}, +e: {Nt.Test.run(o, xw, yw) == Some{c} : Maybe<&2, Bool>}, q: Sigma<&2, &2, U32, hy => Sigma<&2, &2, U32, ly => K.P2(Te.Second(Em.Test.is_two(o), Pc.Pl.n(p), yw, hy, ly), Pc.Runs(p, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), ps)), Con{Te.Mid(o, xw, hx, lx), st}, h, l, Em.Test.fin(o, Pc.Pl.t(p), ps), Te.Opnds(Em.Test.is_two(o), hy, ly, Te.Mid(o, xw, hx, lx), st)))>>) -> Sh.Fin(p, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), ps)), Con{Te.Mid(o, xw, hx, lx), st}, h, l, ps, c, st):
  (+hy, q1) = q
  (+ly, q2) = q1
  (+ry, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  Pc.then.of(p, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), ps)), Con{Te.Mid(o, xw, hx, lx), st}, h, l, Em.Test.fin(o, Pc.Pl.t(p), ps), Te.Opnds(Em.Test.is_two(o), hy, ly, Te.Mid(o, xw, hx, lx), st), h2, l2, ps, Con{Fg.El.t{c}, st}, to, Te.fin(o, p, ps, xw, yw, hx, lx, hy, ly, st, h2, l2, c, r, md, rx, ry, v, gf, e))

def test.first(+o: Nt.Test, +xw: Nt.Wd, +yw: Nt.Wd, +c: Bool, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +xs: Pc.Is(), +ye: Nt.Exp, +hp: Em.Hp, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), -G: Data, gm: Us.Knows(Em.Test.mid(o, 0, Nil{}), Pc.Pl.n(p)), gy: La.Opt(Em.Test.is_two(o), G), gf: Us.Knows(Em.Test.fin(o, 0, Nil{}), Pc.Pl.n(p)), +v: {Nt.Test.is_valid(o) == True{} : Bool}, +e: {Nt.Test.run(o, xw, yw) == Some{c} : Maybe<&2, Bool>}, q: Sr.Gets(p, xs, st, h, l, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), ps))), st, xw), ih: @g: G -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, Em.Test.fin(o, Pc.Pl.t(p), ps)), su, h1, l1, Em.Test.fin(o, Pc.Pl.t(p), ps), su, yw)) -> Sh.Fin(p, xs, st, h, l, ps, c, st):
  (+hx, q1) = q
  (+lx, q2) = q1
  (+rx, q3) = q2
  (+h1, q4) = q3
  (+l1, to) = q4
  Pc.then.of(p, xs, st, h, l, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), ps))), Con{Fg.El.w{hx, lx}, st}, h1, l1, ps, Con{Fg.El.t{c}, st}, to, Pc.then(p, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), ps))), Con{Fg.El.w{hx, lx}, st}, h1, l1, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), ps)), Con{Te.Mid(o, xw, hx, lx), st}, ps, Con{Fg.El.t{c}, st}, Te.mid(o, p, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), ps)), xw, yw, hx, lx, st, h1, l1, c, r, md, rx, gm, e), h2 => l2 => test.last(o, xw, yw, c, p, ps, st, h2, l2, ye, hp, hx, lx, r, md, rx, gf, v, e, second(Em.Test.is_two(o), p, qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), ps), Te.Mid(o, xw, hx, lx), st, h2, l2, yw, G, gy, ih))))

# the code of a test of two expressions
def test(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +o: Nt.Test, +c: Bool, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +xs: Pc.Is(), +ye: Nt.Exp, +hp: Em.Hp, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), -G: Data, gm: Us.Knows(Em.Test.mid(o, 0, Nil{}), Pc.Pl.n(p)), gy: La.Opt(Em.Test.is_two(o), G), gf: Us.Knows(Em.Test.fin(o, 0, Nil{}), Pc.Pl.n(p)), +v: {Nt.Test.is_valid(o) == True{} : Bool}, +e: {Nt.Exp.test.run(o, a, b) == Some{c} : Maybe<&2, Bool>},
  ihx: @+x: Nt.Wd -> @ex: {x0 == Some{x} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), ps))), st, x),
  ihy: @+y: Nt.Wd -> @ey: {y0 == Some{y} : Maybe<&2, Nt.Wd>} -> @g: G -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, Em.Test.fin(o, Pc.Pl.t(p), ps)), su, h1, l1, Em.Test.fin(o, Pc.Pl.t(p), ps), su, y)) -> Sh.Fin(p, xs, st, h, l, ps, c, st):
  match a b:
    case Some{+xw} Some{+yw}:
      test.first(o, xw, yw, c, p, ps, st, h, l, xs, ye, hp, r, md, G, gm, gy, gf, v, e, ihx(xw, ea), ihy(yw, eb))
    case Some{+xw} None{}:
      K.none.some(Bool, Sh.Fin(p, xs, st, h, l, ps, c, st), c, e)
    case None{} _:
      K.none.some(Bool, Sh.Fin(p, xs, st, h, l, ps, c, st), c, e)

def op.last(+o: Nt.Op, +xw: Nt.Wd, +yw: Nt.Wd, +w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +ye: Nt.Exp, +hp: Em.Hp, +hx: U32, +lx: U32, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), xw, hx, lx), +e: {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}, q: Sigma<&2, &2, U32, hy => Sigma<&2, &2, U32, ly => K.P2(Te.Second(Nt.Op.is_two(o), Pc.Pl.n(p), yw, hy, ly), Pc.Runs(p, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Op.fin(o, Pc.Pl.t(p), ps)), Con{Bt.Mid(o, xw, hx, lx), st}, h, l, Em.Op.fin(o, Pc.Pl.t(p), ps), Te.Opnds(Nt.Op.is_two(o), hy, ly, Bt.Mid(o, xw, hx, lx), st)))>>) -> Sr.Gets(p, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Op.fin(o, Pc.Pl.t(p), ps)), Con{Bt.Mid(o, xw, hx, lx), st}, h, l, ps, st, w):
  (+hy, q1) = q
  (+ly, q2) = q1
  (+ry, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  +q0 = Go.calc(o, xw, yw, w, e)
  Pa.after(p, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Op.fin(o, Pc.Pl.t(p), ps)), Con{Bt.Mid(o, xw, hx, lx), st}, h, l, Em.Op.fin(o, Pc.Pl.t(p), ps), Te.Opnds(Nt.Op.is_two(o), hy, ly, Bt.Mid(o, xw, hx, lx), st), h2, l2, ps, st, w, to, good.gets(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Te.Opnds(Nt.Op.is_two(o), hy, ly, Bt.Mid(o, xw, hx, lx), st), h2, l2, ps, st, w, Os.fin(o, p, ps, xw, yw, hx, lx, hy, ly, st, h2, l2, w, r, md, rx, ry, K.p2.fst({Nt.Op.calc(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q0), K.p2.snd({Nt.Op.calc(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q0))))

def op.mid(+p: Pc.Pl, +xs: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +ys: Pc.Is(), +su: Pc.Els(), +ps: Pc.Is(), +sv: Pc.Els(), +w: Nt.Wd, a: Pc.Runs(p, xs, st, h, l, ys, su), b: @+h2: U32 -> @+l2: U32 -> Sr.Gets(p, ys, su, h2, l2, ps, sv, w)) -> Sr.Gets(p, xs, st, h, l, ps, sv, w):
  (+h2, c) = a
  (+l2, d) = c
  Pa.after(p, xs, st, h, l, ys, su, h2, l2, ps, sv, w, d, b(h2, l2))

def op.first(+o: Nt.Op, +xw: Nt.Wd, +yw: Nt.Wd, +w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +xs: Pc.Is(), +ye: Nt.Exp, +hp: Em.Hp, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), -G: Data, gm: Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), gy: La.Opt(Nt.Op.is_two(o), G), +e: {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}, q: Sr.Gets(p, xs, st, h, l, Em.Op.mid(o, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Op.fin(o, Pc.Pl.t(p), ps))), st, xw), ih: @g: G -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, Em.Op.fin(o, Pc.Pl.t(p), ps)), su, h1, l1, Em.Op.fin(o, Pc.Pl.t(p), ps), su, yw)) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  (+hx, q1) = q
  (+lx, q2) = q1
  (+rx, q3) = q2
  (+h1, q4) = q3
  (+l1, to) = q4
  Pa.after(p, xs, st, h, l, Em.Op.mid(o, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Op.fin(o, Pc.Pl.t(p), ps))), Con{Fg.El.w{hx, lx}, st}, h1, l1, ps, st, w, to, op.mid(p, Em.Op.mid(o, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Op.fin(o, Pc.Pl.t(p), ps))), Con{Fg.El.w{hx, lx}, st}, h1, l1, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Op.fin(o, Pc.Pl.t(p), ps)), Con{Bt.Mid(o, xw, hx, lx), st}, ps, st, w, Os.mid(o, p, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Op.fin(o, Pc.Pl.t(p), ps)), xw, yw, hx, lx, st, h1, l1, w, r, md, rx, gm, e), h2 => l2 => op.last(o, xw, yw, w, p, ps, st, h2, l2, ye, hp, hx, lx, r, md, rx, e, second(Nt.Op.is_two(o), p, qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Op.fin(o, Pc.Pl.t(p), ps), Bt.Mid(o, xw, hx, lx), st, h2, l2, yw, G, gy, ih))))

# the code of an operation on two expressions
def op(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +o: Nt.Op, +w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +xs: Pc.Is(), +ye: Nt.Exp, +hp: Em.Hp, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), -G: Data, gm: Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), gy: La.Opt(Nt.Op.is_two(o), G), +e: {Nt.Exp.op.run(o, a, b) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+x: Nt.Wd -> @ex: {x0 == Some{x} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, Em.Op.mid(o, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, qs), Em.Op.fin(o, Pc.Pl.t(p), ps))), st, x),
  ihy: @+y: Nt.Wd -> @ey: {y0 == Some{y} : Maybe<&2, Nt.Wd>} -> @g: G -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, Em.Op.fin(o, Pc.Pl.t(p), ps)), su, h1, l1, Em.Op.fin(o, Pc.Pl.t(p), ps), su, y)) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a b:
    case Some{+xw} Some{+yw}:
      op.first(o, xw, yw, w, p, ps, st, h, l, xs, ye, hp, r, md, G, gm, gy, e, ihx(xw, ea), ihy(yw, eb))
    case Some{+xw} None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)
    case None{} _:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)
