# flat: the shapes in the codes of each term
# ==========================================

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Drive/proofs/tab_kit.bend as B
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_mask.bend as M
import ./run_codes.bend as C
import ./run_outs.bend as Ou
import ./run_nodes.bend as N
import ./run_mat.bend as Ma
import ./run_apps.bend as A
import ./run_terms.bend as T

# Mat
# ---

# what the arguments of a Mat are
def MatOk(ps: List<&2, Nv.Pend>) -> Data:
  match ps:
    case Con{Nv.Pend.arg{_}, rest}:
      Ou.Plain(rest)
    case Con{Nv.Pend.two{_}, rest}:
      Ou.Plain(rest)
    case Con{Nv.Pend.fields{0n, _}, rest}:
      Ou.Plain(rest)
    case _:
      Unit

def mat.ok(ps: List<&2, Nv.Pend>, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, w: T.PendOk(Bk.Term.Mat{k, h, m}, ps)) -> MatOk(Nv.Pend.some(ps)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nv.Pend.arg{_}, _}:
      w
    case Con{Nv.Pend.two{_}, _}:
      w
    case Con{Nv.Pend.field{_}, _}:
      Unit{}
    case Con{Nv.Pend.fields{0n, _}, _}:
      (_, pl) = w
      pl
    case Con{Nv.Pend.fields{1n+_, _}, _}:
      Unit{}

# the code c of a part of a term fits, with the mask s and the arguments ps
def Part(-s: List<&2, Bool>, -c: Cd.Code, -kd: List<&2, Cd.Def>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>) -> Data:
  K.P2(K.True(M.good(s)), Ou.Fits(c, kd, C.Env(s, ps, me)))

# both parts of a match fit, and so does its code c
def both.k(+sh: List<&2, Bool>, -ch: Cd.Code, +sm: List<&2, Bool>, -cm: Cd.Code, -kd: List<&2, Cd.Def>, -hs: List<&2, Nv.Pend>, -ms: List<&2, Nv.Pend>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>, -c: Cd.Code,
  h: Part(sh, ch, kd, hs, me), m: Part(sm, cm, kd, ms, me), f: Ou.Fits(ch, kd, C.Env(sh, hs, me)) -> Ou.Fits(cm, kd, C.Env(sm, ms, me)) -> Ou.Fits(c, kd, C.Env(Nv.Mask.or(sh, sm), ps, me))) -> Part(Nv.Mask.or(sh, sm), c, kd, ps, me):
  (gh, kh) = h
  (gm, km) = m
  (M.or.good(sh, sm, gh, gm), f(kh)(km))

def unit.k(-sh: List<&2, Bool>, -ch: Cd.Code, -kd: List<&2, Cd.Def>, -hs: List<&2, Nv.Pend>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>, -c: Cd.Code,
  h: Part(sh, ch, kd, hs, me), f: Ou.Fits(ch, kd, C.Env(sh, hs, me)) -> Ou.Fits(c, kd, C.Env(sh, ps, me))) -> Part(sh, c, kd, ps, me):
  (gh, kh) = h
  (gh, f(kh))

def mat.two(few: Bool, +me: Maybe<&2, List<&2, Word(8n)>>, +n: Nat, -k: List<&2, Word(8n)>, +t: Bool, +rest: List<&2, Nv.Pend>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +kd: List<&2, Cd.Def>, -h: Bk.Term, -m: Bk.Term,
  ew: {Nat.is_lt(n, 16n) == few : Bool}, ef: {Nv.Mat.fields(h) == Some{n} : Maybe<&2, Nat>}, +pl: Ou.Plain(rest), wh: T.PendOk(h, Nv.Mat.hit(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, rest})) -> Part(sh, ch, kd, Nv.Mat.hit(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, rest}), me),
  wm: T.PendOk(m, Nv.Mat.miss(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, rest})) -> Part(sm, cm, kd, Nv.Mat.miss(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, rest}), me)) ->
  Part(Nv.Mat.needs(Nv.Mat.mode.case(few, n), sh, sm), Nv.Mat.code(me, Nv.Mat.mode.case(few, n), k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), kd, Con{Nv.Pend.two{t}, rest}, me):
  match few:
    case True{}:
      +ps = {Con{Nv.Pend.two{t}, rest} : List<&2, Nv.Pend>}
      both.k(sh, ch, sm, cm, kd, Con{Nv.Pend.fields{n, t}, rest}, ps, ps, me, Nv.Mat.code(me, Nv.Mode.case{n}, k, ps, sh, ch, sm, cm), wh((ef, pl)), wm(pl),
        kh => km => Ma.mat.case(me, n, k, t, rest, sh, ch, sm, cm, kd, ew, kh, km))
    case False{}:
      +ps = {Con{Nv.Pend.two{t}, rest} : List<&2, Nv.Pend>}
      both.k(sh, ch, sm, cm, kd, Con{Nv.Pend.arg{t}, rest}, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, ps, me, Nv.Mat.code(me, Nv.Mode.two{}, k, ps, sh, ch, sm, cm), wh(pl), wm(pl),
        kh => km => Ma.mat.two(me, k, t, rest, sh, ch, sm, cm, kd, kh, km))

# the code of a match whose case takes the fields nf. The code of the default is not used
# when the label is known, and then nothing is known of it
def mat.at(ps: List<&2, Nv.Pend>, nf: Maybe<&2, Nat>, +me: Maybe<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +kd: List<&2, Cd.Def>, -h: Bk.Term, -m: Bk.Term,
  ef: {Nv.Mat.fields(h) == nf : Maybe<&2, Nat>}, +pl: MatOk(ps), wh: T.PendOk(h, Nv.Mat.hit(Nv.Mat.mode(ps, nf), ps)) -> Part(sh, ch, kd, Nv.Mat.hit(Nv.Mat.mode(ps, nf), ps), me),
  wm: T.PendOk(m, Nv.Mat.miss(Nv.Mat.mode(ps, nf), ps)) -> Part(sm, cm, kd, Nv.Mat.miss(Nv.Mat.mode(ps, nf), ps), me)) ->
  Part(Nv.Mat.needs(Nv.Mat.mode(ps, nf), sh, sm), Nv.Mat.code(me, Nv.Mat.mode(ps, nf), k, ps, sh, ch, sm, cm), kd, ps, me):
  match ps nf:
    case Nil{} _:
      ({==}, ({==}, Unit{}))
    case Con{Nv.Pend.arg{+t}, +rest} _:
      both.k(sh, ch, sm, cm, kd, rest, Con{Nv.Pend.arg{t}, rest}, Con{Nv.Pend.arg{t}, rest}, me, Nv.Mat.code(me, Nv.Mode.one{}, k, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), wh(T.plain.ok(h, rest, pl)), wm(pl),
        kh => km => Ma.mat.one(me, k, t, rest, sh, ch, sm, cm, kd, kh, km))
    case Con{Nv.Pend.two{+t}, +rest} Some{+n}:
      mat.two(Nat.is_lt(n, 16n), me, n, k, t, rest, sh, ch, sm, cm, kd, h, m, {==}, ef, pl, wh, wm)
    case Con{Nv.Pend.two{+t}, +rest} None{}:
      both.k(sh, ch, sm, cm, kd, Con{Nv.Pend.arg{t}, rest}, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, Con{Nv.Pend.two{t}, rest}, me, Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), wh(pl), wm(pl),
        kh => km => Ma.mat.two(me, k, t, rest, sh, ch, sm, cm, kd, kh, km))
    case Con{Nv.Pend.field{_}, _} _:
      ({==}, ({==}, Unit{}))
    case Con{Nv.Pend.fields{0n, +t}, +rest} _:
      unit.k(sh, ch, kd, rest, Con{Nv.Pend.fields{0n, t}, rest}, me, Nv.Mat.code(me, Nv.Mode.unit{}, k, Con{Nv.Pend.fields{0n, t}, rest}, sh, ch, sm, cm), wh(T.plain.ok(h, rest, pl)),
        kh => Ma.mat.unit(me, k, t, rest, sh, ch, sm, cm, kd, kh))
    case Con{Nv.Pend.fields{1n+_, _}, _} _:
      ({==}, ({==}, Unit{}))

def out.part(-s: List<&2, Bool>, -c: Cd.Code, -r: Cd.Code, -a: Cd.Code, -p: Nv.Spine, -kd: List<&2, Cd.Def>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>, h: Ou.OutK(Nv.Out{s, c, r, a, p}, kd, ps, me)) -> Part(s, c, kd, ps, me):
  (g, (k, _)) = h
  (g, k)

def fun.part(+ps: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, hm: Ou.IsFun(me, kd), h: Part(s, c, kd, Nv.Pend.some(ps), me)) -> Ou.OutK(Nv.Fun.out(ps, me, False{}, s, c), kd, ps, me):
  (g, k) = h
  Ou.fun.k(ps, me, False{}, s, c, kd, hm, g, k)

def mat.k(+me: Maybe<&2, List<&2, Word(8n)>>, +ps: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +h: Bk.Term, -m: Bk.Term, oh: Nv.Out, om: Nv.Out, +kd: List<&2, Cd.Def>, hm: Ou.IsFun(me, kd), w: T.PendOk(Bk.Term.Mat{k, h, m}, ps),
  wh: T.PendOk(h, Nv.Mat.hit(Nv.Mat.mode(Nv.Pend.some(ps), Nv.Mat.fields(h)), Nv.Pend.some(ps))) -> Ou.OutK(oh, kd, Nv.Mat.hit(Nv.Mat.mode(Nv.Pend.some(ps), Nv.Mat.fields(h)), Nv.Pend.some(ps)), me),
  wm: T.PendOk(m, Nv.Mat.miss(Nv.Mat.mode(Nv.Pend.some(ps), Nv.Mat.fields(h)), Nv.Pend.some(ps))) -> Ou.OutK(om, kd, Nv.Mat.miss(Nv.Mat.mode(Nv.Pend.some(ps), Nv.Mat.fields(h)), Nv.Pend.some(ps)), me)) ->
  Ou.OutK(Nv.Mat.out(me, ps, Nv.Mat.mode(Nv.Pend.some(ps), Nv.Mat.fields(h)), k, oh, om), kd, ps, me):
  match oh om:
    case Nv.Out{+sh, +ch, rh, ah, ph} Nv.Out{+sm, +cm, rm, am, pm}:
      +ds = Nv.Pend.some(ps)
      +o = Nv.Mat.mode(ds, Nv.Mat.fields(h))
      fun.part(ps, me, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, ds, sh, ch, sm, cm), kd, hm,
        mat.at(ds, Nv.Mat.fields(h), me, k, sh, ch, sm, cm, kd, h, m, {==}, mat.ok(ps, k, h, m, w), x => out.part(sh, ch, rh, ah, ph, kd, Nv.Mat.hit(o, ds), me, wh(x)), x => out.part(sm, cm, rm, am, pm, kd, Nv.Mat.miss(o, ds), me, wm(x))))

# Each term
# ---------

# THEOREM: the codes of the term t in the book ds fit
def out.k(+ds: List<&2, Bk.Def>, t: Bk.Term, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +hd: Maybe<&2, Bool>, +ps: List<&2, Nv.Pend>, +hm: Ou.IsFun(me, Nv.Book.code(ds)), +ok: T.PendOk(t, ps)) ->
  Ou.OutK(Nv.Term.out(Nv.Sigs.of(ds), t, tn, me, hd, ps), Nv.Book.code(ds), ps, me):
  match t:
    case Bk.Term.Var{+i}:
      Ou.leaf.k(ps, me, Nv.Var.out(i, List.get(&2, Bool, tn, i)), Nv.Book.code(ds), T.plain.of(Bk.Term.Var{i}, ps, {==}, r => x => x, ok), T.var.k(i, List.get(&2, Bool, tn, i), Nv.Book.code(ds)))
    case Bk.Term.Ref{+k}:
      Ou.leaf.k(ps, me, Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))), Nv.Book.code(ds), T.plain.of(Bk.Term.Ref{k}, ps, {==}, r => x => x, ok), T.ref.k(ds, k))
    case Bk.Term.Ann{+x, +Y}:
      +ox = Nv.Term.out(Nv.Sigs.of(ds), x, tn, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Ann.out(ox), Nv.Book.code(ds), T.plain.of(Bk.Term.Ann{x, Y}, ps, {==}, r => z => z, ok), T.ann.k(ox, Nv.Book.code(ds), out.k(ds, x, tn, None{}, None{}, Nil{}, Unit{}, Unit{})))
    case Bk.Term.Let{+q, +v, +f}:
      +ov = Nv.Term.out(Nv.Sigs.of(ds), v, tn, None{}, None{}, Nil{})
      +of = Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Let.out(q, ov, of), Nv.Book.code(ds), T.plain.of(Bk.Term.Let{q, v, f}, ps, {==}, r => z => z, ok),
        T.let.k(q, ov, of, Nv.Book.code(ds), out.k(ds, v, tn, None{}, None{}, Nil{}, Unit{}, Unit{}), out.k(ds, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{}, Unit{}, Unit{})))
    case Bk.Term.Min{+a, +b}:
      +oa = Nv.Term.out(Nv.Sigs.of(ds), a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(Nv.Sigs.of(ds), b, tn, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Min.out(oa, ob), Nv.Book.code(ds), T.plain.of(Bk.Term.Min{a, b}, ps, {==}, r => z => z, ok), T.min.k(oa, ob, Nv.Book.code(ds), out.k(ds, a, tn, None{}, None{}, Nil{}, Unit{}, Unit{}), out.k(ds, b, tn, None{}, None{}, Nil{}, Unit{}, Unit{})))
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(ps)
      +tn1 = {Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn} : List<&2, Bool>}
      N.lam.k(me, ps, q, Nv.Term.out(Nv.Sigs.of(ds), b, tn1, me, None{}, Nv.Lam.rest(ds1)), Nv.Book.code(ds), hm, out.k(ds, b, tn1, me, None{}, Nv.Lam.rest(ds1), hm, T.lam.ok(ps, q, b, ok)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      +pl = {T.plain.of(Bk.Term.App{q, f, x}, ps, {==}, r => z => z, ok) : Ou.Plain(ps)}
      A.app.k(me, o, dead, ps, Nv.Term.out(Nv.Sigs.of(ds), f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ps)), Nv.Term.out(Nv.Sigs.of(ds), x, tn, None{}, None{}, Nil{}), Nv.Book.code(ds), pl,
        out.k(ds, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ps), T.tree.ok(o, me, Nv.Book.code(ds), hm), T.args.ok(o, ps, f, pl)), out.k(ds, x, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Tup{+q, +a, +b}:
      +oa = Nv.Term.out(Nv.Sigs.of(ds), a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(Nv.Sigs.of(ds), b, tn, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Tup.out(q, oa, ob), Nv.Book.code(ds), T.plain.of(Bk.Term.Tup{q, a, b}, ps, {==}, r => z => z, ok), T.tup.k(q, oa, ob, Nv.Book.code(ds), out.k(ds, a, tn, None{}, None{}, Nil{}, Unit{}, Unit{}), out.k(ds, b, tn, None{}, None{}, Nil{}, Unit{}, Unit{})))
    case Bk.Term.Prj{+h}:
      +rs = Nv.Prj.rest(Nv.Pend.some(ps))
      N.prj.k(me, ps, Nv.Term.out(Nv.Sigs.of(ds), h, tn, me, None{}, rs), Nv.Book.code(ds), hm, out.k(ds, h, tn, me, None{}, rs, hm, T.prj.ok(ps, h, ok)))
    case Bk.Term.Mat{+k, +h, +m}:
      +ds1 = Nv.Pend.some(ps)
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      mat.k(me, ps, k, h, m, Nv.Term.out(Nv.Sigs.of(ds), h, tn, me, None{}, Nv.Mat.hit(o, ds1)), Nv.Term.out(Nv.Sigs.of(ds), m, tn, me, None{}, Nv.Mat.miss(o, ds1)), Nv.Book.code(ds), hm, ok,
        x => out.k(ds, h, tn, me, None{}, Nv.Mat.hit(o, ds1), hm, x), x => out.k(ds, m, tn, me, None{}, Nv.Mat.miss(o, ds1), hm, x))
    case Bk.Term.Efq{}:
      Ou.fun.k(ps, me, False{}, Nil{}, Cd.Code.stuck{}, Nv.Book.code(ds), hm, {==}, ({==}, Unit{}))
    case Bk.Term.Lab{+k}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}), Nv.Book.code(ds), T.plain.of(Bk.Term.Lab{k}, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.Rfl{}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), Nv.Book.code(ds), T.plain.of(Bk.Term.Rfl{}, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.Rwt{+e, +P, +f}:
      +oe = Nv.Term.out(Nv.Sigs.of(ds), e, tn, None{}, None{}, Nil{})
      +of = Nv.Term.out(Nv.Sigs.of(ds), f, tn, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Rwt.out(oe, of), Nv.Book.code(ds), T.plain.of(Bk.Term.Rwt{e, P, f}, ps, {==}, r => z => z, ok), T.rwt.k(oe, of, Nv.Book.code(ds), out.k(ds, e, tn, None{}, None{}, Nil{}, Unit{}, Unit{}), out.k(ds, f, tn, None{}, None{}, Nil{}, Unit{}, Unit{})))
    case Bk.Term.Typ{+q}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), Nv.Book.code(ds), T.plain.of(Bk.Term.Typ{q}, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.All{+q, +A, +B}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), Nv.Book.code(ds), T.plain.of(Bk.Term.All{q, A, B}, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.Sig{+q, +A, +B}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), Nv.Book.code(ds), T.plain.of(Bk.Term.Sig{q, A, B}, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.Enu{+ks}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), Nv.Book.code(ds), T.plain.of(Bk.Term.Enu{ks}, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.Eql{+a, +b, +T}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), Nv.Book.code(ds), T.plain.of(Bk.Term.Eql{a, b, T}, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
