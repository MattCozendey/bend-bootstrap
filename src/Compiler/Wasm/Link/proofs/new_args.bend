# Link: the code that pushes the words of a new cell
# ==================================================
#
# args: the code Em.Args.put pushes each word after the address of the room for cells.

import Base
import ../../../Native/impl.bend as Nt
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

def args(es: List<&2, Nt.Exp>, +p: Pc.Pl, +j: U32, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +us: Sa.Wds(), +a: Nat, +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +at: Sa.At(Pc.Pl.ls(p), U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +ap: {Nat.is_eq(U32.to_nat(Pc.Pl.t(p)), U32.to_nat(j)) == False{} : Bool}, +g: Wl.Exps.labs(es, Pc.Pl.n(p)), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool},
  +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> Args(es, p, j, hp, ps, st, h, l, us, a):
  match es:
    case Nil{}:
      %K.some.inj(Sa.Wds(), es, us, eu) : Args(es, p, j, hp, ps, st, h, l, _, a)
      (es, (Unit{}, Pc.none(p, ps, st, h, l)))
    case Con{+e, +rest}:
      {\{Tuple: +w2 => \{Tuple: +vs2 => \{Tuple: ea => \{Tuple: eb => c => \{Tuple: +h12 => \{Tuple: +l12 => to => (%c : Args(Con{e, rest}, p, j, hp, ps, st, h, l, _, a); {\{Tuple: +hi => \{Tuple: +lo => \{Tuple: ri => \{Tuple: +h22 => \{Tuple: +l22 => to2 => {\{Tuple: +xr => \{Tuple: row => runs => (Con{Fg.El.w{hi, lo}, xr}, ((ri, row), Pc.then.of(p, Em.Args.put(Con{e, rest}, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}, h22, l22, ps, Pairs(xr, Op.Al(a), Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}), Pc.to.then(p, Em.Args.put(Con{e, rest}, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps)), Con{Fg.El.u{Op.Al(a)}, st}, h12, l12, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}, h22, l22, Pc.to.then(p, Em.Args.put(Con{e, rest}, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.Put.wrap(Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps))), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h12, l12, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps)), Con{Fg.El.u{Op.Al(a)}, st}, h12, l12, to, Pa.frag(p, Em.Put.wrap(Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps))), Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps)), [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h12, l12, Con{Fg.El.u{Op.Al(a)}, st}, h12, l12, r, {==}, {==})), to2), runs))); \{}}; \{}} : @b2: Args(rest, p, j, hp, ps, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}, h22, l22, vs2, a) -> Args(Con{e, rest}, p, j, hp, ps, st, h, l, Con{w2, vs2}, a)}(args(rest, p, j, ps, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Op.Al(a)}, st}}, h22, l22, vs2, a, r, md, hp, ws, m, gs, pages, few, s, at, ap, K.p2.snd(La.Labs(e, Pc.Pl.n(p)), Wl.Exps.labs(rest, Pc.Pl.n(p)), g), K.and.r(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Exp.all_valid(rest, Sa.Len(ws)), v), eb)); \{}}; \{}}; \{}}; \{}}; \{}} : @g5: Sr.Gets(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps)), Con{Fg.El.u{Op.Al(a)}, st}, h12, l12, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.u{Op.Al(a)}, st}, w2) -> Args(Con{e, rest}, p, j, hp, ps, st, h, l, Con{w2, vs2}, a)}(Se.exp(e, p, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.u{Op.Al(a)}, st}, h12, l12, w2, r, md, hp, ws, m, gs, pages, few, s, K.p2.fst(La.Labs(e, Pc.Pl.n(p)), Wl.Exps.labs(rest, Pc.Pl.n(p)), g), K.and.l(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Exp.all_valid(rest, Sa.Len(ws)), v), ea))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @q4: Sigma<&2, &2, Nt.Wd, w3 => Sigma<&2, &2, Sa.Wds(), vs3 => K.P2({Nt.Exp.run(e, ws, m, gs, pages) == Some{w3} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.runs(rest, ws, m, gs, pages) == Some{vs3} : Maybe<&2, Sa.Wds()>}, {Con{w3, vs3} == us : Sa.Wds()}))>> -> @b3: Pc.Runs(p, Em.Args.put(Con{e, rest}, j, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.Put.wrap(Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps))), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}) -> Args(Con{e, rest}, p, j, hp, ps, st, h, l, us, a)}(Ie.cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu), Sr.get.reg(p, j, Em.Put.wrap(Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Args.put(rest, j, Em.At{Pc.Pl.t(p), hp}, ps))), st, h, l, Op.Ah(a), Op.Al(a), ap, at))
