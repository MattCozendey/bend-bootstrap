# Link: the code that pushes the words of a new cell
# ==================================================
#
# args: the code Em.Args.put pushes each word after the address of the room for cells.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_op.bend as Op
import ./sim_read.bend as Sr
import ./sim_part.bend as Pa
import ./sim_exp.bend as Se
import ./world.bend as Wl
import ./ins_exps.bend as Ie
import ./new_mem.bend as Nm

# Offsets
# -------

# i words, in bytes
def Off(i: Nat) -> U32:
  U32.from_nat(Q.times2(3n, i))

def off.next(+i: Nat) -> {U32.add(Off(i), 8) == Off(1n+i) : U32}:
  Equal.trans(U32, U32.add(U.U(Q.times2(3n, i)), U.U(8n)), U.U(Nat.add(Q.times2(3n, i), 8n)), U.U(Nat.add(8n, Q.times2(3n, i))), U.add(Q.times2(3n, i), 8n), Equal.cong(Nat, U32, x => U.U(x), Nat.add(Q.times2(3n, i), 8n), Nat.add(8n, Q.times2(3n, i)), K.add.comm(Q.times2(3n, i), 8n)))

# The words on the stack
# ----------------------

# each word on the stack, after the address u
def Pairs(xs: Pc.Els(), +u: U32, st: Pc.Els()) -> Pc.Els():
  match xs:
    case Nil{}:
      st
    case Con{x, rest}:
      Pairs(rest, u, Con{x, Con{Fg.El.u{u}, st}})

# the code Em.Args.put pushes the words us, with the address a in the local j
def Args(+es: List<&2, Nt.Exp>, +p: Pc.Pl, +j: U32, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +us: Sa.Wds(), +a: Nat) -> Data:
  Sigma<&2, &2, Pc.Els(), xs => K.P2(Nm.Fit(Pc.Pl.n(p), es, us, xs), Pc.Runs(p, Em.Args.put(es, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, Pairs(xs, Op.Al(a), st)))>

def args.last(+e: Nt.Exp, +rest: List<&2, Nt.Exp>, +w: Nt.Wd, +vs: Sa.Wds(), +p: Pc.Pl, +j: U32, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +a: Nat, +hi: U32, +lo: U32, +h2: U32, +l2: U32, ri: Re.Is(Pc.Pl.n(p), w, hi, lo), to: Pc.To(p, Em.Args.put(Con{e, rest}, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}, h2, l2),
  b: Args(rest, p, j, hp, ps, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}, h2, l2, vs, a)) -> Args(Con{e, rest}, p, j, hp, ps, st, h, l, Con{w, vs}, a):
  (+xr, b1) = b
  (row, runs) = b1
  (Con{Fg.El.w{hi, lo}, xr}, ((ri, row), Pc.then.of(p, Em.Args.put(Con{e, rest}, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}, h2, l2, ps, Pairs(xr, Op.Al(a), Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}), to, runs)))

# the address, then the word of e
def args.then(+e: Nt.Exp, +rest: List<&2, Nt.Exp>, +w: Nt.Wd, +vs: Sa.Wds(), +p: Pc.Pl, +j: U32, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +a: Nat, +h1: U32, +l1: U32, before: Pc.To(p, Em.Args.put(Con{e, rest}, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps)), Con{Fg.El.u{Op.Al(a)}, st}, h1, l1), g: Sr.Gets(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps)), Con{Fg.El.u{Op.Al(a)}, st}, h1, l1, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.u{Op.Al(a)}, st}, w),
  ih: @+st2: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Args(rest, p, j, hp, ps, st2, h2, l2, vs, a)) -> Args(Con{e, rest}, p, j, hp, ps, st, h, l, Con{w, vs}, a):
  (+hi, g1) = g
  (+lo, g2) = g1
  (ri, g3) = g2
  (+h2, g4) = g3
  (+l2, to) = g4
  args.last(e, rest, w, vs, p, j, hp, ps, st, h, l, a, hi, lo, h2, l2, ri, Pc.to.then(p, Em.Args.put(Con{e, rest}, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps)), Con{Fg.El.u{Op.Al(a)}, st}, h1, l1, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}, h2, l2, before, to), ih(Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}, h2, l2))

def args.con(+e: Nt.Exp, +rest: List<&2, Nt.Exp>, +p: Pc.Pl, +j: U32, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +us: Sa.Wds(), +a: Nat, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Sa.Wds()>, +r: Pc.Ready(p), q: Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({x0 == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({y0 == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>, b: Pc.Runs(p, Em.Args.put(Con{e, rest}, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.Put.wrap(Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps))), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}),
  g: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+h1: U32 -> @+l1: U32 -> Sr.Gets(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps)), Con{Fg.El.u{Op.Al(a)}, st}, h1, l1, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.u{Op.Al(a)}, st}, w),
  ih: @+vs: Sa.Wds() -> @ev: {y0 == Some{vs} : Maybe<&2, Sa.Wds()>} -> @+st2: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Args(rest, p, j, hp, ps, st2, h2, l2, vs, a)) -> Args(Con{e, rest}, p, j, hp, ps, st, h, l, us, a):
  (+w, q1) = q
  (+vs, q2) = q1
  (ea, q3) = q2
  (eb, c) = q3
  (+h1, b1) = b
  (+l1, to) = b1
  %c : Args(Con{e, rest}, p, j, hp, ps, st, h, l, _, a)
  args.then(e, rest, w, vs, p, j, hp, ps, st, h, l, a, h1, l1,
    Pc.to.then(p, Em.Args.put(Con{e, rest}, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.Put.wrap(Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps))), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h1, l1, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps)), Con{Fg.El.u{Op.Al(a)}, st}, h1, l1, to, Pa.frag(p, Em.Put.wrap(Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps))), Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps)), [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h1, l1, Con{Fg.El.u{Op.Al(a)}, st}, h1, l1, r, {==}, {==})), g(w, ea, h1, l1), ih(vs, eb))

def args(es: List<&2, Nt.Exp>, +p: Pc.Pl, +j: U32, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +us: Sa.Wds(), +a: Nat, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +at: Sa.At(Pc.Pl.ls(p), U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(Pc.Pl.t(p)), U32.to_nat(j)) == False{} : Bool}, +g: Wl.Exps.labs(es, Pc.Pl.n(p)), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool},
  +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> Args(es, p, j, hp, ps, st, h, l, us, a):
  match es:
    case Nil{}:
      %K.some.inj(Sa.Wds(), Nil{}, us, eu) : Args(Nil{}, p, j, hp, ps, st, h, l, _, a)
      (Nil{}, (Unit{}, Pc.none(p, ps, st, h, l)))
    case Con{+e, +rest}:
      args.con(e, rest, p, j, hp, ps, st, h, l, us, a, Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), r, Ie.cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu), Sr.get.reg(p, j, Em.Put.wrap(Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps))), st, h, l, Op.Ah(a), Op.Al(a), ap, at),
        w => ew => h1 => l1 => Se.exp(e, p, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.u{Op.Al(a)}, st}, h1, l1, w, r, md, hp, ws, m, gs, pages, few, s, K.p2.fst(La.Labs(e, Pc.Pl.n(p)), Wl.Exps.labs(rest, Pc.Pl.n(p)), g), K.and.l(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Exp.all_valid(rest, Sa.Len(ws)), v), ew),
        vs => ev => st2 => h2 => l2 => args(rest, p, j, ps, st2, h2, l2, vs, a, r, md, hp, ws, m, gs, pages, few, s, at, ap, K.p2.snd(La.Labs(e, Pc.Pl.n(p)), Wl.Exps.labs(rest, Pc.Pl.n(p)), g), K.and.r(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Exp.all_valid(rest, Sa.Len(ws)), v), ev))
