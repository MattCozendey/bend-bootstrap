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
import ../../../../Shared/proofs/lin.bend as L
import ../../../Native/proofs/fields.bend as Fie
import ../../../Names/proof.bend as Pro
import ./steps.bend as Ste
import ../../../../Program/impl.bend as Imp
import ./ops_table.bend as Ops
import ../../../Native/proofs/calc.bend as Cal
import ../../../../Shared/proofs/split.bend as Spl
import ../../../Select/proofs/terms.bend as Te2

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
      +t10 = Nt.Special.of(k)
      +t5 = Ste.In(p, ps, st)
      +t4 = Pa.in.ready(p, ps, st, r)
      +t3 = Ste.In.n(p, ps, st)
      +t2 = Imp.Program.name.wcon()
      +t1 = Pc.Pl.n(t5)
      seq(p, xs, st, h, l, Em.Field.put(t10, i, Pc.Pl.t(p), ps), st, y, ps, st, w, ih(y, ea), hx => lx => rx => h2 => l2 => (-t8: Fg.El = Fg.El.w{hx, lx}; Fie.field(k, y, i, m, pages, w, x2 => i2 => w2 => (Re.Is(Pc.Pl.n(p), x2, hx, lx) -> Us.Knows(Em.Field.put(t10, i2, 0, Nil{}), Pc.Pl.n(p)) -> Sr.Gets(p, Em.Field.put(t10, i2, Pc.Pl.t(p), ps), Con{t8, st}, h2, l2, ps, st, w2)), e, j => +c => d => a => u => e2 => +rx2 => _ => Sf.cell(t10, Te2.ptr.ctor(j, c, d, a, u), p, i, ps, st, h2, l2, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx2, rx2, {==}, {==}, e2), +n => +ek => +rx2 => _ => (%Pro.name.eq(Nt.Name.succ(), k, ek) : Sr.Gets(p, Em.Field.put(Nt.Special.of(_), 0n, Pc.Pl.t(p), ps), Con{t8, st}, h2, l2, ps, st, Nt.Wd.nat{n}); Sf.is.num(Nt.Special.succ{}, Nt.Wd.nat{1n+n}, p, 0n, ps, st, h2, l2, hx, lx, Nt.Wd.nat{n}, r, hp, ws, m, gs, pages, few, s, md, rx2, rx2, {==}, {==}, Pa.succ(n, 0n, t5, Nil{}, st, hx, lx, t4, (%Equal.sym(Nu.Nums, t1, Pc.Pl.n(p), t3) : Re.Is(_, Nt.Wd.nat{1n+n}, hx, lx); rx2 : Re.Is(t1, Nt.Wd.nat{1n+n}, hx, lx))))), +c => +b => +y2 => +ek => +rx2 => +kn2 => (+t9 = Pro.name.eq(t2, k, ek); (+t6: Nt.Wd = Nt.Wd.word{1n+c, WCon{b, y2}}; (%t9 : Sr.Gets(p, Em.Field.put(Nt.Special.of(_), 0n, Pc.Pl.t(p), ps), Con{t8, st}, h2, l2, ps, st, Nt.Wd.ctor{Nt.Name.bool(b)}); Sf.is.num(Nt.Special.wcon{}, t6, p, 0n, ps, st, h2, l2, hx, lx, Nt.Wd.ctor{Nt.Name.bool(b)}, r, hp, ws, m, gs, pages, few, s, md, rx2, rx2, {==}, {==}, Pa.first(c, b, y2, t5, Nil{}, st, hx, lx, t4, (%Equal.sym(Nu.Nums, t1, Pc.Pl.n(p), t3) : Re.Is(_, t6, hx, lx); rx2 : Re.Is(t1, t6, hx, lx)), (%Equal.sym(Nu.Nums, t1, Pc.Pl.n(p), t3) : Nu.Used(_, Nt.Name.bool(True{})); Sf.know.t(Pc.Pl.n(p), (%Equal.sym(Tb.Key(), t2, k, t9) : Us.Knows(Em.Field.put(Nt.Special.of(_), 0n, 0, Nil{}), Pc.Pl.n(p)); kn2)) : Nu.Used(t1, Nt.Name.bool(True{}))), (%Equal.sym(Nu.Nums, t1, Pc.Pl.n(p), t3) : Nu.Used(_, Nt.Name.bool(False{})); Sf.know.f(Pc.Pl.n(p), (%Equal.sym(Tb.Key(), t2, k, t9) : Us.Knows(Em.Field.put(Nt.Special.of(_), 0n, 0, Nil{}), Pc.Pl.n(p)); kn2)) : Nu.Used(t1, Nt.Name.bool(False{})))))))), +c => +b => +y2 => +ek => +rx2 => _ => (+t7: Nt.Wd = Nt.Wd.word{1n+c, WCon{b, y2}}; (%Pro.name.eq(t2, k, ek) : Sr.Gets(p, Em.Field.put(Nt.Special.of(_), 1n, Pc.Pl.t(p), ps), Con{t8, st}, h2, l2, ps, st, Nt.Wd.word{c, y2}); Sf.is.num(Nt.Special.wcon{}, t7, p, 1n, ps, st, h2, l2, hx, lx, Nt.Wd.word{c, y2}, r, hp, ws, m, gs, pages, few, s, md, rx2, rx2, {==}, {==}, Pa.others(c, b, y2, 0n, t5, Nil{}, st, hx, lx, t4, (%Equal.sym(Nu.Nums, t1, Pc.Pl.n(p), t3) : Re.Is(_, t7, hx, lx); rx2 : Re.Is(t1, t7, hx, lx)))))), +y2 => ek => +rx2 => _ => (%Pro.name.eq(Nt.Name.u32(), k, ek) : Sr.Gets(p, Em.Field.put(Nt.Special.of(_), 0n, Pc.Pl.t(p), ps), Con{t8, st}, h2, l2, ps, st, Nt.Wd.word{32n, y2}); Sf.is.num(Nt.Special.u32{}, Nt.Wd.u32{y2}, p, 0n, ps, st, h2, l2, hx, lx, Nt.Wd.word{32n, y2}, r, hp, ws, m, gs, pages, few, s, md, rx2, rx2, {==}, {==}, Pa.u32(y2, 0n, t5, Nil{}, st, hx, lx, t4, (%Equal.sym(Nu.Nums, t1, Pc.Pl.n(p), t3) : Re.Is(_, Nt.Wd.u32{y2}, hx, lx); rx2 : Re.Is(t1, Nt.Wd.u32{y2}, hx, lx))))))(rx, kn)))
    case None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

def byte(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +xs: Pc.Is(), +ys: Pc.Is(), ihx: @+x: Nt.Wd -> @ex: {x0 == Some{x} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, ys, st, x),
  ihy: @+y: Nt.Wd -> @ey: {y0 == Some{y} : Maybe<&2, Nt.Wd>} -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, ys, su, h1, l1, Sl.Byte.put(ps), su, y), +e: {Nt.Exp.byte.run(m, pages, a, b) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a b:
    case Some{+x} Some{+y}:
      seq(p, xs, st, h, l, ys, st, x, ps, st, w, ihx(x, ea), hx => lx => rx => h2 => l2 =>
        seq(p, ys, Con{Fg.El.w{hx, lx}, st}, h2, l2, Sl.Byte.put(ps), Con{Fg.El.w{hx, lx}, st}, y, ps, st, w, ihy(y, eb, Con{Fg.El.w{hx, lx}, st}, h2, l2), hy => ly => ry => h3 => l3 => Sl.byte(x, y, p, ps, st, h3, l3, hx, lx, hy, ly, r, w, hp, ws, m, gs, pages, few, s, rx, ry, e)))
    case Some{+x} None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, (%{\{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @x2: Nt.Wd -> {Nt.Exp.byte.run(m, pages, Some{x2}, None{}) == None{} : Maybe<&2, Nt.Wd>}}(x) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {b == Some{w} : Maybe<&2, Nt.Wd>}))
    case None{} _:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

# Two words
# ---------

# the second word, when the operation looks at it. k: its code, before another one; G: its labels
def second(two: Bool, +p: Pc.Pl, -k: Pc.Is() -> Pc.Is(), +qs: Pc.Is(), +mid: Fg.El, +st: Pc.Els(), +h: U32, +l: U32, -yw: Nt.Wd, -G: Data, g: L.When(two, G), ih: @g: G -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, k(qs), su, h1, l1, qs, su, yw)) ->
  Sigma<&2, &2, U32, hy => Sigma<&2, &2, U32, ly => K.P2(Te.Second(two, Pc.Pl.n(p), yw, hy, ly), Pc.Runs(p, Em.Second.put(two, k, qs), Con{mid, st}, h, l, qs, Te.Opnds(two, hy, ly, mid, st)))>>:
  match two:
    case True{}:
      ih(g, Con{mid, st}, h, l)
    case False{}:
      (0, (0, (Unit{}, Pc.none(p, qs, Con{mid, st}, h, l))))

# the code of a test of two expressions
def test(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +o: Nt.Test, +c: Bool, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +xs: Pc.Is(), +ye: Nt.Exp, +hp: Em.Hp, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), -G: Data, gm: Us.Knows(Em.Test.mid(o, 0, Nil{}), Pc.Pl.n(p)), gy: L.When(Em.Test.is_two(o), G), gf: Us.Knows(Em.Test.fin(o, 0, Nil{}), Pc.Pl.n(p)), +v: K.Yes(Nt.Test.is_valid(o)), +e: {Nt.Exp.test.run(o, a, b) == Some{c} : Maybe<&2, Bool>},
  ihx: @+x: Nt.Wd -> @ex: {x0 == Some{x} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(Em.Test.is_two(o), qs => Pc.put.At(ye, p, hp, qs), Em.Test.fin(o, Pc.Pl.t(p), ps))), st, x),
  ihy: @+y: Nt.Wd -> @ey: {y0 == Some{y} : Maybe<&2, Nt.Wd>} -> @g: G -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, Em.Test.fin(o, Pc.Pl.t(p), ps)), su, h1, l1, Em.Test.fin(o, Pc.Pl.t(p), ps), su, y)) -> Sh.Fin(p, xs, st, h, l, ps, c, st):
  match a b:
    case Some{+xw} Some{+yw}:
      +t2 = Em.Test.is_two(o)
      +t1 = Em.Test.fin(o, Pc.Pl.t(p), ps)
      -t4 = Em.Second.put(t2, qs3 => Pc.put.At(ye, p, hp, qs3), t1)
      {\{Tuple: +hx => \{Tuple: +lx => (+t3 = Te.Mid(o, xw, hx, lx); \{Tuple: +rx => \{Tuple: +h12 => \{Tuple: +l12 => to => Pc.then.of(p, xs, st, h, l, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(t2, qs4 => Pc.put.At(ye, p, hp, qs4), t1)), Con{Fg.El.w{hx, lx}, st}, h12, l12, ps, Con{Fg.El.t{c}, st}, to, Pc.then(p, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(t2, qs4 => Pc.put.At(ye, p, hp, qs4), t1)), Con{Fg.El.w{hx, lx}, st}, h12, l12, Em.Second.put(t2, qs4 => Pc.put.At(ye, p, hp, qs4), t1), Con{t3, st}, ps, Con{Fg.El.t{c}, st}, Te.mid(o, p, Em.Second.put(t2, qs4 => Pc.put.At(ye, p, hp, qs4), t1), xw, yw, hx, lx, st, h12, l12, c, r, md, rx, gm, e), h2 => l2 => {\{Tuple: +hy => \{Tuple: +ly => \{Tuple: ry => \{Tuple: +h22 => \{Tuple: +l22 => to2 => Pc.then.of(p, Em.Second.put(t2, qs2 => Pc.put.At(ye, p, hp, qs2), t1), Con{t3, st}, h2, l2, t1, Te.Opnds(t2, hy, ly, t3, st), h22, l22, ps, Con{Fg.El.t{c}, st}, to2, Te.fin(o, p, ps, xw, yw, hx, lx, hy, ly, st, h22, l22, c, r, md, rx, ry, v, gf, e)); \{}}; \{}}; \{}}; \{}}; \{}} : @q5: Sigma<&2, &2, U32, hy2 => Sigma<&2, &2, U32, ly2 => K.P2(Te.Second(t2, Pc.Pl.n(p), yw, hy2, ly2), Pc.Runs(p, t4, Con{t3, st}, h2, l2, t1, Te.Opnds(t2, hy2, ly2, t3, st)))>> -> Sh.Fin(p, t4, Con{t3, st}, h2, l2, ps, c, st)}(second(t2, p, qs4 => Pc.put.At(ye, p, hp, qs4), t1, t3, st, h2, l2, yw, G, gy, ihy(yw, eb))))); \{}}; \{}}; \{}}); \{}}; \{}} : @q6: Sr.Gets(p, xs, st, h, l, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(t2, qs5 => Pc.put.At(ye, p, hp, qs5), t1)), st, xw) -> Sh.Fin(p, xs, st, h, l, ps, c, st)}(ihx(xw, ea))
    case Some{_} None{}:
      K.none.some(Bool, Sh.Fin(p, xs, st, h, l, ps, c, st), c, e)
    case None{} _:
      K.none.some(Bool, Sh.Fin(p, xs, st, h, l, ps, c, st), c, e)

def op.mid(+p: Pc.Pl, +xs: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +ys: Pc.Is(), +su: Pc.Els(), +ps: Pc.Is(), +sv: Pc.Els(), +w: Nt.Wd, a: Pc.Runs(p, xs, st, h, l, ys, su), b: @+h2: U32 -> @+l2: U32 -> Sr.Gets(p, ys, su, h2, l2, ps, sv, w)) -> Sr.Gets(p, xs, st, h, l, ps, sv, w):
  (+h2, c) = a
  (+l2, d) = c
  Pa.after(p, xs, st, h, l, ys, su, h2, l2, ps, sv, w, d, b(h2, l2))

# the code of an operation on two expressions
def op(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +o: Nt.Op, +w: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +xs: Pc.Is(), +ye: Nt.Exp, +hp: Em.Hp, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), -G: Data, gm: Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), gy: L.When(Nt.Op.is_two(o), G), +e: {Nt.Exp.op.run(o, a, b) == Some{w} : Maybe<&2, Nt.Wd>},
  ihx: @+x: Nt.Wd -> @ex: {x0 == Some{x} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, Em.Op.mid(o, Em.Second.put(Nt.Op.is_two(o), qs => Pc.put.At(ye, p, hp, qs), Em.Op.fin(o, Pc.Pl.t(p), ps))), st, x),
  ihy: @+y: Nt.Wd -> @ey: {y0 == Some{y} : Maybe<&2, Nt.Wd>} -> @g: G -> @+su: Pc.Els() -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(ye, Em.At{Pc.Pl.t(p), hp}, Em.Op.fin(o, Pc.Pl.t(p), ps)), su, h1, l1, Em.Op.fin(o, Pc.Pl.t(p), ps), su, y)) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match a b:
    case Some{+xw} Some{+yw}:
      +t2 = Nt.Op.is_two(o)
      +t1 = Em.Op.fin(o, Pc.Pl.t(p), ps)
      -t4 = Em.Second.put(t2, qs3 => Pc.put.At(ye, p, hp, qs3), t1)
      {\{Tuple: +hx => \{Tuple: +lx => (+t3 = Bt.Mid(o, xw, hx, lx); \{Tuple: +rx => \{Tuple: +h12 => \{Tuple: +l12 => to => Pa.after(p, xs, st, h, l, Em.Op.mid(o, Em.Second.put(t2, qs4 => Pc.put.At(ye, p, hp, qs4), t1)), Con{Fg.El.w{hx, lx}, st}, h12, l12, ps, st, w, to, op.mid(p, Em.Op.mid(o, Em.Second.put(t2, qs4 => Pc.put.At(ye, p, hp, qs4), t1)), Con{Fg.El.w{hx, lx}, st}, h12, l12, Em.Second.put(t2, qs4 => Pc.put.At(ye, p, hp, qs4), t1), Con{t3, st}, ps, st, w, Os.mid(o, p, Em.Second.put(t2, qs4 => Pc.put.At(ye, p, hp, qs4), t1), xw, yw, hx, lx, st, h12, l12, w, r, md, rx, gm, e), h2 => l2 => {\{Tuple: +hy => \{Tuple: +ly => \{Tuple: ry => \{Tuple: +h22 => \{Tuple: +l22 => to2 => (+q0 = Go.calc(o, xw, yw, w, e); Pa.after(p, Em.Second.put(t2, qs2 => Pc.put.At(ye, p, hp, qs2), t1), Con{t3, st}, h2, l2, t1, Te.Opnds(t2, hy, ly, t3, st), h22, l22, ps, st, w, to2, good.gets(p, t1, Te.Opnds(t2, hy, ly, t3, st), h22, l22, ps, st, w, Bt.op(o, xw, yw, w, p, ps, hx, lx, hy, ly, st, h22, l22, rx, ry, K.p2.fst({Nt.Op.calc(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q0), K.p2.snd({Nt.Op.calc(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, q0), a => b => Ops.value(o, a, b, p, ps, hx, lx, hy, ly, st, h22, l22, r, md, xw))))); \{}}; \{}}; \{}}; \{}}; \{}} : @q5: Sigma<&2, &2, U32, hy2 => Sigma<&2, &2, U32, ly2 => K.P2(Te.Second(t2, Pc.Pl.n(p), yw, hy2, ly2), Pc.Runs(p, t4, Con{t3, st}, h2, l2, t1, Te.Opnds(t2, hy2, ly2, t3, st)))>> -> Sr.Gets(p, t4, Con{t3, st}, h2, l2, ps, st, w)}(second(t2, p, qs4 => Pc.put.At(ye, p, hp, qs4), t1, t3, st, h2, l2, yw, G, gy, ihy(yw, eb))))); \{}}; \{}}; \{}}); \{}}; \{}} : @q6: Sr.Gets(p, xs, st, h, l, Em.Op.mid(o, Em.Second.put(t2, qs5 => Pc.put.At(ye, p, hp, qs5), t1)), st, xw) -> Sr.Gets(p, xs, st, h, l, ps, st, w)}(ihx(xw, ea))
    case Some{_} None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)
    case None{} _:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)
