# Drive: the smaller one of two quantities
# ========================================
#
# Flow and K compute it in the same way (Eval.meet), from two labels.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./run.bend as N
import ./run_spec.bend as S
import ./prog_within.bend as Pw
import ./step_kind.bend as Kd
import ./step_ret.bend as Re
import ./step_app.bend as Ap
import ./step_eval.bend as Ev
import ./step_apply.bend as Al

def no.first(u: Cd.Val, -k: Kd.Form, -v: Cd.Val, -kf: List<&2, Cd.Frame>, h: Kd.Of(u, k), e: {Al.is_lab(k) == False{} : Bool}) -> {Cd.Step.min(u, v, kf) == Cd.Step.stuck{} : Cd.Step}:
  match u:
    case Cd.Val.lab{+j}:
      K.ft({Cd.Step.min(Cd.Val.lab{j}, v, kf) == Cd.Step.stuck{} : Cd.Step}, (%Equal.sym(Kd.Form, Kd.Form.lab{}, k, h) : {Al.is_lab(_) == False{} : Bool}; e))
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def no.second(v: Cd.Val, -k: Kd.Form, -i: List<&2, Word(8n)>, -kf: List<&2, Cd.Frame>, h: Kd.Of(v, k), e: {Al.is_lab(k) == False{} : Bool}) -> {Cd.Step.min(Cd.Val.lab{i}, v, kf) == Cd.Step.stuck{} : Cd.Step}:
  match v:
    case Cd.Val.lab{+j}:
      K.ft({Cd.Step.min(Cd.Val.lab{i}, Cd.Val.lab{j}, kf) == Cd.Step.stuck{} : Cd.Step}, (%Equal.sym(Kd.Form, Kd.Form.lab{}, k, h) : {Al.is_lab(_) == False{} : Bool}; e))
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# m: what the two labels meet in
def min.of(m: Maybe<Bk.Term>, +p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  g: N.Gets(x, n, Cd.Step.min.of(m, kf), 0n, Sp.Frames.words(kf))) -> S.Step.right(Fl.Step.min.of(m, Fs.Prog.blocks(p), fs), p, x, n, q):
  match m:
    case Some{Bk.Term.Lab{+k}}:
      Re.ret.right(p, x, has, Fl.Val.lab{k}, fs, Cd.Val.lab{k}, kf, n, q, hf, {==}, False{}, {==}, b, Ev.same.gets(x, n, Cd.Step.ret(Cd.Val.lab{k}, kf), Cd.Step.ret(Cd.Val.lab{k}, kf), Sp.Frames.words(kf), {==}, g))
    case None{}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Var{_}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Ref{_}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Ann{_, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Let{_, _, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Typ{_}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Min{_, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.All{_, _, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Lam{_, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.App{_, _, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Sig{_, _, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Tup{_, _, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Prj{_}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Enu{_}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Mat{_, _, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Efq{}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Eql{_, _, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Rfl{}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})
    case Some{Bk.Term.Rwt{_, _, _}}:
      Ap.app.stuck(x, n, Cd.Step.stuck{}, 0n, Sp.Frames.words(kf), g, {==})

def labs.right(+i: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +fs: List<&2, Fl.Frame>, -u: Cd.Val, -v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), du: {Cd.Val.lab{i} == u : Cd.Val}, dv: {Cd.Val.lab{j} == v : Cd.Val},
  b: N.Below(R.Cx.env(x), False{}, fs, kf), g: N.Gets(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))) -> S.Step.right(Fl.Step.min(Fl.Val.lab{i}, Fl.Val.lab{j}, Fs.Prog.blocks(p), fs), p, x, n, q):
  min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), p, x, has, fs, kf, n, q, hf, b,
    (%Equal.sym(Cd.Val, Cd.Val.lab{i}, u, du) : N.Gets(x, n, Cd.Step.min(_, Cd.Val.lab{j}, kf), 0n, Nat.add(Sp.Val.words(_, False{}), R.Hands(Cd.Val.lab{j}, kf)));
      (%Equal.sym(Cd.Val, Cd.Val.lab{j}, v, dv) : N.Gets(x, n, Cd.Step.min(u, _, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(_, kf))); g)))

# a and c are u and v in K
def min.right(a: Fl.Val, c: Fl.Val, +p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), da: R.Is(D.Val.den(R.Cx.env(x), a), u), dc: R.Is(D.Val.den(R.Cx.env(x), c), v),
  b: N.Below(R.Cx.env(x), False{}, fs, kf), g: N.Gets(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))) -> S.Step.right(Fl.Step.min(a, c, Fs.Prog.blocks(p), fs), p, x, n, q):
  match a c:
    case Fl.Val.lab{+i} Fl.Val.lab{+j}:
      labs.right(i, j, p, x, has, fs, u, v, kf, n, q, hf, K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da), K.some.inj(Cd.Val, Cd.Val.lab{j}, v, dc), b, g)
    case Fl.Val.lab{+i} Fl.Val.rfl{}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.rfl{}), i, kf, Kd.kind(Fl.Val.rfl{}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.opq{}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.opq{}), i, kf, Kd.kind(Fl.Val.opq{}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.tup{+r, +c1, +c2}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.tup{r, c1, c2}), i, kf, Kd.kind(Fl.Val.tup{r, c1, c2}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.ctor{+j, +us}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.ctor{j, us}), i, kf, Kd.kind(Fl.Val.ctor{j, us}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.nat{+i0}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.nat{i0}), i, kf, Kd.kind(Fl.Val.nat{i0}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.u32{+z}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.u32{z}), i, kf, Kd.kind(Fl.Val.u32{z}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.word{+i0, +w}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.word{i0, w}), i, kf, Kd.kind(Fl.Val.word{i0, w}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.odd{+j}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.odd{j}), i, kf, Kd.kind(Fl.Val.odd{j}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.fun{+j, +us}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.fun{j, us}), i, kf, Kd.kind(Fl.Val.fun{j, us}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.exp{+j, +us}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.exp{j, us}), i, kf, Kd.kind(Fl.Val.exp{j, us}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.nil{}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.nil{}), i, kf, Kd.kind(Fl.Val.nil{}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.lab{+i} Fl.Val.con{+c1, +c2}:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, (%K.some.inj(Cd.Val, Cd.Val.lab{i}, u, da) : {Cd.Step.min(_, v, kf) == Cd.Step.stuck{} : Cd.Step}; no.second(v, Kd.flow.form(Fl.Val.con{c1, c2}), i, kf, Kd.kind(Fl.Val.con{c1, c2}, R.Cx.env(x), v, dc), {==})))
    case Fl.Val.rfl{} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.rfl{}), v, kf, Kd.kind(Fl.Val.rfl{}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.opq{} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.opq{}), v, kf, Kd.kind(Fl.Val.opq{}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.tup{+r, +c1, +c2} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.tup{r, c1, c2}), v, kf, Kd.kind(Fl.Val.tup{r, c1, c2}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.ctor{+j, +us} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.ctor{j, us}), v, kf, Kd.kind(Fl.Val.ctor{j, us}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.nat{+i0} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.nat{i0}), v, kf, Kd.kind(Fl.Val.nat{i0}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.u32{+z} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.u32{z}), v, kf, Kd.kind(Fl.Val.u32{z}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.word{+i0, +w} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.word{i0, w}), v, kf, Kd.kind(Fl.Val.word{i0, w}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.odd{+j} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.odd{j}), v, kf, Kd.kind(Fl.Val.odd{j}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.fun{+j, +us} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.fun{j, us}), v, kf, Kd.kind(Fl.Val.fun{j, us}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.exp{+j, +us} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.exp{j, us}), v, kf, Kd.kind(Fl.Val.exp{j, us}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.nil{} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.nil{}), v, kf, Kd.kind(Fl.Val.nil{}, R.Cx.env(x), u, da), {==}))
    case Fl.Val.con{+c1, +c2} _:
      Ap.app.stuck(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, no.first(u, Kd.flow.form(Fl.Val.con{c1, c2}), v, kf, Kd.kind(Fl.Val.con{c1, c2}, R.Cx.env(x), u, da), {==}))
