# Link: the code of an expression pushes its word
# ===============================================
#
# exp: for each expression that is valid and gives a word in Native.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./labs.bend as La
import ./short.bend as Sh
import ./sim_read.bend as Sr
import ./sim_load.bend as Sl
import ./sim_part.bend as Pa
import ./sim_code.bend as Sc
import ../../shared/proofs/access.bend as A
import ./sim_op_exp.bend as Oe

# Expressions
# -----------

# the code of Nt.Exp.if after its test
def if.of(t: Maybe<&2, Bool>, -t0: Maybe<&2, Bool>, -ra: Maybe<&2, Nt.Wd>, -rb: Maybe<&2, Nt.Wd>, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +xs: Pc.Is(), +qa: Pc.Is(), +qb: Pc.Is(), +et: {t0 == t : Maybe<&2, Bool>}, +e: {Nt.Exp.if.run(t, ra, rb) == Some{w} : Maybe<&2, Nt.Wd>},
  tst: @+c: Bool -> @ec: {t0 == Some{c} : Maybe<&2, Bool>} -> Sh.Fin(p, xs, st, h, l, Con{Em.Instr.if{qa, qb}, ps}, c, st),
  iha: @ea: {ra == Some{w} : Maybe<&2, Nt.Wd>} -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Ps.In(p, ps, st), qa, st, h2, l2, Nil{}, st, w), ihb: @eb: {rb == Some{w} : Maybe<&2, Nt.Wd>} -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Ps.In(p, ps, st), qb, st, h2, l2, Nil{}, st, w)) -> Sr.Gets(p, xs, st, h, l, ps, st, w):
  match t:
    case Some{True{}}:
      Sc.op.mid(p, xs, st, h, l, Con{Em.Instr.if{qa, qb}, ps}, Con{Fg.El.t{True{}}, st}, ps, st, w, tst(True{}, et), h2 => l2 => Pa.branch(p, True{}, qa, qb, ps, st, h2, l2, w, iha(e, h2, l2)))
    case Some{False{}}:
      Sc.op.mid(p, xs, st, h, l, Con{Em.Instr.if{qa, qb}, ps}, Con{Fg.El.t{False{}}, st}, ps, st, w, tst(False{}, et), h2 => l2 => Pa.branch(p, False{}, qa, qb, ps, st, h2, l2, w, ihb(e, h2, l2)))
    case None{}:
      K.none.some(Nt.Wd, Sr.Gets(p, xs, st, h, l, ps, st, w), w, e)

# a constant
def imm(+x: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +o: Re.Ok(Pc.Pl.n(p), x), +e: {Some{x} == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Wd.put(x, ps), st, h, l, ps, st, w):
  %K.some.inj(Nt.Wd, x, w, e) : Sr.Gets(p, Em.Wd.put(x, ps), st, h, l, ps, st, _)
  (Re.Hi(Pc.Pl.n(p), x), (Re.Lw(Pc.Pl.n(p), x), (Re.own(Pc.Pl.n(p), x, o), La.const(x, p, ps, st, h, l, r))))

# the parts of a valid expression are valid. A case of an expression must not unfold the check of
# a word: Bend would count up to Nt.Cell.limit()
def op.vx(+o: Nt.Op, +x: Nt.Exp, -y: Nt.Exp, +n: Nat, v: {Nt.Exp.is_valid(Nt.Exp.op{o, x, y}, n) == True{} : Bool}) -> {Nt.Exp.is_valid(x, n) == True{} : Bool}:
  K.and.r(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v))

def op.vy(+o: Nt.Op, +x: Nt.Exp, -y: Nt.Exp, +n: Nat, v: {Nt.Exp.is_valid(Nt.Exp.op{o, x, y}, n) == True{} : Bool}) -> {Nt.Exp.is_valid(y, n) == True{} : Bool}:
  K.and.r(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), v)

# the code of the expression e pushes its word
def exp(e: Nt.Exp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +g: La.Labs(e, Pc.Pl.n(p)), +v: {Nt.Exp.is_valid(e, Sa.Len(ws)) == True{} : Bool}, +ew: {Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w):
  match e:
    case Nt.Exp.loc{+i}:
      Sr.loc(p, i, ps, st, h, l, w, hp, ws, m, gs, pages, s, ew)
    case Nt.Exp.imm{+x}:
      imm(x, p, ps, st, h, l, w, r, La.const.ok(x, Pc.Pl.n(p), v, g), ew)
    case Nt.Exp.reg{+i}:
      Sr.reg(p, i, ps, st, h, l, r, w, hp, ws, m, gs, pages, s, ew, v)
    case Nt.Exp.load{+x, +i}:
      Sc.load(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, i, p, ps, st, h, l, w, r, md, hp, ws, m, gs, pages, few, s, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Put.load(i, ps)), c => ec => exp(x, p, Em.Put.load(i, ps), st, h, l, c, r, md, hp, ws, m, gs, pages, few, s, g, v, ec), ew)
    case Nt.Exp.field{+k, +x, +i}:
      (+gx, +gf) = g
      Sc.field(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, k, i, p, ps, st, h, l, w, r, md, gf, hp, ws, m, gs, pages, few, s, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Field.put(Nt.Special.of(k), i, Pc.Pl.t(p), ps)), c => ec => exp(x, p, Em.Field.put(Nt.Special.of(k), i, Pc.Pl.t(p), ps), st, h, l, c, r, md, hp, ws, m, gs, pages, few, s, gx, v, ec), ew)
    case Nt.Exp.byte{+x, +y}:
      (+gx, +gy) = g
      +vx = K.and.l(Nt.Exp.is_valid(x, Sa.Len(ws)), Nt.Exp.is_valid(y, Sa.Len(ws)), v)
      +vy = K.and.r(Nt.Exp.is_valid(x, Sa.Len(ws)), Nt.Exp.is_valid(y, Sa.Len(ws)), v)
      Sc.byte(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, p, ps, st, h, l, w, r, hp, ws, m, gs, pages, few, s, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, Sl.Byte.put(ps))), Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, Sl.Byte.put(ps)),
        c => ec => exp(x, p, Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, Sl.Byte.put(ps)), st, h, l, c, r, md, hp, ws, m, gs, pages, few, s, gx, vx, ec), c => ec => su => h1 => l1 => exp(y, p, Sl.Byte.put(ps), su, h1, l1, c, r, md, hp, ws, m, gs, pages, few, s, gy, vy, ec), ew)
    case Nt.Exp.op{+o, +x, +y}:
      (+gx, +go) = g
      +vx = op.vx(o, x, y, Sa.Len(ws), v)
      +vy = op.vy(o, x, y, Sa.Len(ws), v)
      Oe.op(o, y, x, p, ps, st, h, l, w, r, md, hp, ws, m, gs, pages, Sa.Len(ws), vy, go, ew,
        qs => c => ec => exp(x, p, qs, st, h, l, c, r, md, hp, ws, m, gs, pages, few, s, gx, vx, ec), qs => c => ec => g2 => su => h1 => l1 => exp(y, p, qs, su, h1, l1, c, r, md, hp, ws, m, gs, pages, few, s, g2, vy, ec))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      (+gx, g1) = g
      (+gm, g2) = g1
      (+gy, g3) = g2
      (+gf, g4) = g3
      (+ga, +gb) = g4
      +v1 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, Sa.Len(ws)) && Nt.Exp.is_valid(y, Sa.Len(ws)) && Nt.Exp.is_valid(a, Sa.Len(ws)), Nt.Exp.is_valid(b, Sa.Len(ws)), v)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, Sa.Len(ws)) && Nt.Exp.is_valid(y, Sa.Len(ws)), Nt.Exp.is_valid(a, Sa.Len(ws)), v1)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, Sa.Len(ws)), Nt.Exp.is_valid(y, Sa.Len(ws)), v2)
      if.of(Nt.Exp.test.run(o, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages)), Nt.Exp.test.run(o, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages)), Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(b, ws, m, gs, pages), p, ps, st, h, l, w, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), Con{Em.Instr.if{Em.Exp.put(a, Em.At{Pc.Pl.t(p), hp}, Nil{}), Em.Exp.put(b, Em.At{Pc.Pl.t(p), hp}, Nil{})}, ps})))), Em.Exp.put(a, Em.At{Pc.Pl.t(p), hp}, Nil{}), Em.Exp.put(b, Em.At{Pc.Pl.t(p), hp}, Nil{}), {==}, ew,
        c0 => et => Sc.test(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, o, c0, p, Con{Em.Instr.if{Em.Exp.put(a, Em.At{Pc.Pl.t(p), hp}, Nil{}), Em.Exp.put(b, Em.At{Pc.Pl.t(p), hp}, Nil{})}, ps}, st, h, l, Em.Exp.put(x, Em.At{Pc.Pl.t(p), hp}, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), Con{Em.Instr.if{Em.Exp.put(a, Em.At{Pc.Pl.t(p), hp}, Nil{}), Em.Exp.put(b, Em.At{Pc.Pl.t(p), hp}, Nil{})}, ps})))), y, hp, r, md, La.Labs(y, Pc.Pl.n(p)), gm, gy, gf, K.and.l(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, Sa.Len(ws)), v3), et,
          c => ec => exp(x, p, Em.Test.mid(o, Pc.Pl.t(p), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, Em.At{Pc.Pl.t(p), hp}, qs), Em.Test.fin(o, Pc.Pl.t(p), Con{Em.Instr.if{Em.Exp.put(a, Em.At{Pc.Pl.t(p), hp}, Nil{}), Em.Exp.put(b, Em.At{Pc.Pl.t(p), hp}, Nil{})}, ps}))), st, h, l, c, r, md, hp, ws, m, gs, pages, few, s, gx, K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, Sa.Len(ws)), v3), ec), c => ec => g5 => su => h1 => l1 => exp(y, p, Em.Test.fin(o, Pc.Pl.t(p), Con{Em.Instr.if{Em.Exp.put(a, Em.At{Pc.Pl.t(p), hp}, Nil{}), Em.Exp.put(b, Em.At{Pc.Pl.t(p), hp}, Nil{})}, ps}), su, h1, l1, c, r, md, hp, ws, m, gs, pages, few, s, g5, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, Sa.Len(ws)), Nt.Exp.is_valid(y, Sa.Len(ws)), v2), ec)),
        ea => h2 => l2 => (%Pa.in.t(p, ps, st) : Sr.Gets(Ps.In(p, ps, st), Em.Exp.put(a, Em.At{_, hp}, Nil{}), st, h2, l2, Nil{}, st, w); exp(a, Ps.In(p, ps, st), Nil{}, st, h2, l2, w, Pa.in.ready(p, ps, st, r), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : Nu.Made(_); md : Nu.Made(Pc.Pl.n(Ps.In(p, ps, st)))), hp, ws, m, gs, pages, few, Sa.sees.in(p, ps, st, hp, ws, m, gs, pages, s), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : La.Labs(a, _); ga : La.Labs(a, Pc.Pl.n(Ps.In(p, ps, st)))), K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, Sa.Len(ws)) && Nt.Exp.is_valid(y, Sa.Len(ws)), Nt.Exp.is_valid(a, Sa.Len(ws)), v1), ea) : Sr.Gets(Ps.In(p, ps, st), Em.Exp.put(a, Em.At{Pc.Pl.t(p), hp}, Nil{}), st, h2, l2, Nil{}, st, w)), eb => h2 => l2 => (%Pa.in.t(p, ps, st) : Sr.Gets(Ps.In(p, ps, st), Em.Exp.put(b, Em.At{_, hp}, Nil{}), st, h2, l2, Nil{}, st, w); exp(b, Ps.In(p, ps, st), Nil{}, st, h2, l2, w, Pa.in.ready(p, ps, st, r), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : Nu.Made(_); md : Nu.Made(Pc.Pl.n(Ps.In(p, ps, st)))), hp, ws, m, gs, pages, few, Sa.sees.in(p, ps, st, hp, ws, m, gs, pages, s), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : La.Labs(b, _); gb : La.Labs(b, Pc.Pl.n(Ps.In(p, ps, st)))), K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, Sa.Len(ws)) && Nt.Exp.is_valid(y, Sa.Len(ws)) && Nt.Exp.is_valid(a, Sa.Len(ws)), Nt.Exp.is_valid(b, Sa.Len(ws)), v), eb) : Sr.Gets(Ps.In(p, ps, st), Em.Exp.put(b, Em.At{Pc.Pl.t(p), hp}, Nil{}), st, h2, l2, Nil{}, st, w)))
