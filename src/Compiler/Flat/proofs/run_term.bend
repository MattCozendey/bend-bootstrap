# flat: the shapes in the codes of each term
# ==========================================

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./run_kind.bend as K
import ./run_mask.bend as M
import ./run_codes.bend as C
import ./run_outs.bend as Ou
import ./run_nodes.bend as N
import ./run_mat.bend as Ma
import ./run_apps.bend as A
import ./run_terms.bend as T
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./run_ops.bend as Run
import ./terms.bend as Te
import ../../Naive/proofs/terms.bend as Te2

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

# the code c of a part of a term fits, with the mask s and the arguments ps
def Part(-s: List<&2, Bool>, -c: Cd.Code, -kd: List<&2, Cd.Def>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>) -> Data:
  K1.P2(K1.Yes(M.good(s)), Ou.Fits(c, kd, C.Env(s, ps, me)))

# both parts of a match fit, and so does its code c
def both.k(+sh: List<&2, Bool>, -ch: Cd.Code, +sm: List<&2, Bool>, -cm: Cd.Code, -kd: List<&2, Cd.Def>, -hs: List<&2, Nv.Pend>, -ms: List<&2, Nv.Pend>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>, -c: Cd.Code,
  h: Part(sh, ch, kd, hs, me), m: Part(sm, cm, kd, ms, me), f: Ou.Fits(ch, kd, C.Env(sh, hs, me)) -> Ou.Fits(cm, kd, C.Env(sm, ms, me)) -> Ou.Fits(c, kd, C.Env(Nv.Mask.or(sh, sm), ps, me))) -> Part(Nv.Mask.or(sh, sm), c, kd, ps, me):
  (gh, kh) = h
  (gm, km) = m
  (M.or.good(sh, sm, gh, gm), f(kh)(km))

def out.part(-s: List<&2, Bool>, -c: Cd.Code, -r: Cd.Code, -a: Cd.Code, -p: Nv.Spine, -kd: List<&2, Cd.Def>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>, h: Ou.OutK(Nv.Out{s, c, r, a, p}, kd, ps, me)) -> Part(s, c, kd, ps, me):
  (g, (k, _)) = h
  (g, k)

def mat.k(+me: Maybe<&2, List<&2, Word(8n)>>, +ps: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +h: Bk.Term, -m: Bk.Term, oh: Nv.Out, om: Nv.Out, +kd: List<&2, Cd.Def>, hm: Ou.IsFun(me, kd), +w: T.PendOk(Bk.Term.Mat{k, h, m}, ps),
  wh: T.PendOk(h, Nv.Mat.hit(Nv.Mat.mode(Nv.Pend.some(ps), Nv.Mat.fields(h)), Nv.Pend.some(ps))) -> Ou.OutK(oh, kd, Nv.Mat.hit(Nv.Mat.mode(Nv.Pend.some(ps), Nv.Mat.fields(h)), Nv.Pend.some(ps)), me),
  wm: T.PendOk(m, Nv.Mat.miss(Nv.Mat.mode(Nv.Pend.some(ps), Nv.Mat.fields(h)), Nv.Pend.some(ps))) -> Ou.OutK(om, kd, Nv.Mat.miss(Nv.Mat.mode(Nv.Pend.some(ps), Nv.Mat.fields(h)), Nv.Pend.some(ps)), me)) ->
  Ou.OutK(Nv.Mat.out(me, ps, Nv.Mat.mode(Nv.Pend.some(ps), Nv.Mat.fields(h)), k, oh, om), kd, ps, me):
  match oh om:
    case Nv.Out{+sh, +ch, rh, ah, ph} Nv.Out{+sm, +cm, rm, am, pm}:
      +t6: K.Sh = K.Sh.list{C.all(me)}
      +ds = Nv.Pend.some(ps)
      +o = Nv.Mat.mode(ds, Nv.Mat.fields(h))
      +t5 = Nv.Mat.needs(o, sh, sm)
      +t3 = Nv.Mat.code(me, o, k, ds, sh, ch, sm, cm)
      {\{Tuple: g => k2 => Ou.fun.k(ps, me, False{}, t5, t3, kd, hm, g, k2); \{}} : @h3: Part(t5, t3, kd, Nv.Pend.some(ps), me) -> Ou.OutK(Nv.Fun.out(ps, me, False{}, t5, t3), kd, ps, me)}({\{Nil: _ => ef2 => pl2 => wh3 => wm3 => ({==}, ({==}, Unit{})); \{Con: \{Nv.Pend.arg: +t => +rest => _ => ef2 => +pl2 => wh3 => wm3 => both.k(sh, ch, sm, cm, kd, rest, Con{Nv.Pend.arg{t}, rest}, Con{Nv.Pend.arg{t}, rest}, me, Nv.Mat.code(me, Nv.Mode.one{}, k, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), wh3(T.plain.ok(h, rest, pl2)), wm3(pl2), kh => km => (+ps = {Con{Nv.Pend.arg{t}, rest} : List<&2, Nv.Pend>}; +n = C.cnt(Con{Nv.Pend.arg{t}, rest}); +X = N.X7(M.Wk(Nv.Mask.or(sh, sm)), n, C.all(me)); +za = {N.see(Nv.Atom.all(), kd, X, t6, {==}) : Run.Sees(Nv.Atom.all(), kd, X, t6)}; ({==}, (Unit{}, ( Ma.hit.k(rest, me, sh, sm, 7n, Cd.Atom.loc{6n}, ch, kd, X, {==}, {==}, C.pv.of(rest, me, kd, X, Cd.Atom.loc{6n}, (K.Sh.list{K1.pred(K1.pred(n))}, ({==}, N.left.arg(rest, t))), za), kh), Ma.miss.k(ps, me, sh, sm, 7n, Nv.Atom.p(), cm, kd, X, {==}, {==}, (N.see(Nv.Atom.p(), kd, X, K.Sh.list{n}, {==}), za), km)))))); \{Nv.Pend.two: +t => +rest => (-t4: Nv.Pend = Nv.Pend.arg{t}; (+t1: Nv.Pend = Nv.Pend.two{t}; \{Some: +n => ef2 => +pl2 => wh3 => wm3 => By.bool.of(Nat.is_lt(n, 16n), few => (-t2 = Nv.Mat.mode.case(few, n); @wh2: (T.PendOk(h, Nv.Mat.hit(t2, Con{t1, rest})) -> Part(sh, ch, kd, Nv.Mat.hit(t2, Con{t1, rest}), me)) -> @wm2: (T.PendOk(m, Nv.Mat.miss(t2, Con{t1, rest})) -> Part(sm, cm, kd, Nv.Mat.miss(t2, Con{t1, rest}), me)) -> Part(Nv.Mat.needs(t2, sh, sm), Nv.Mat.code(me, t2, k, Con{t1, rest}, sh, ch, sm, cm), kd, Con{t1, rest}, me)), ew => wh2 => wm2 => (+ps22 = {Con{t1, rest} : List<&2, Nv.Pend>}; both.k(sh, ch, sm, cm, kd, Con{Nv.Pend.fields{n, t}, rest}, ps22, ps22, me, Nv.Mat.code(me, Nv.Mode.case{n}, k, ps22, sh, ch, sm, cm), wh2((ef2, pl2)), wm2(pl2), kh2 => km2 => (+hs = {Con{Nv.Pend.fields{n, t}, rest} : List<&2, Nv.Pend>}; +ms = {Con{t1, rest} : List<&2, Nv.Pend>}; +c = C.cnt(Con{t1, rest}); +u = M.Wk(Nv.Mask.or(sh, sm)); +X = N.X5(u, c, C.all(me)); +Y = K.Shs.append(N.X5(u, c, C.all(me)), K.Shs.terms(n)); +xs = Nv.Atoms.from(n, 5n, Nil{}); +o = Nv.Ops.rebuild(xs, Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}); ({==}, (ew, ( Ma.case.code(me, o, sh, sm, hs, ch, kd, Y, (%Ma.acc.from(n, 5n, Nil{}, C.cnt(rest)) : Run.Tr(kd, Y, Y, o, K.Sh.list{_}); Run.tr.rebuild(xs, kd, Y, Y, Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}, K.Sh.list{K1.pred(c)}, C.cnt(rest), {==}, (%Ma.len.terms(n) : {5n+K.Shs.length(K.Shs.terms(n)) == 5n+_ : Nat}; {==}), {==}, N.left.two(rest, t), Ma.from.terms(n, 5n, Nil{}, kd, Y, (+X = K.Shs.terms(n); +T = {K.Sh.term{} : K.Sh}; +A = {K.Sh.list{c} : K.Sh}; +Z = {t6 : K.Sh}; +D = {K.Sh.list{K1.pred(c)} : K.Sh}; Ma.run.con(n, Con{A, Con{Z, Con{T, Con{D, X}}}}, u, 4n, Ma.run.con(n, Con{Z, Con{T, Con{D, X}}}, A, 3n, Ma.run.con(n, Con{T, Con{D, X}}, Z, 2n, Ma.run.con(n, Con{D, X}, T, 1n, Ma.run.con(n, X, D, 0n, Ma.run.terms(n))))))), {==}))), {==}, {==}, kh2), Ma.miss.k(ms, me, sh, sm, 5n, Nv.Atom.p(), cm, kd, X, {==}, {==}, (N.see(Nv.Atom.p(), kd, X, K.Sh.list{c}, {==}), N.see(Nv.Atom.all(), kd, X, t6, {==})), km2))))))), ew => wh2 => wm2 => (+ps22 = {Con{t1, rest} : List<&2, Nv.Pend>}; both.k(sh, ch, sm, cm, kd, Con{t4, rest}, Con{t4, Con{t4, rest}}, ps22, me, Nv.Mat.code(me, Nv.Mode.two{}, k, ps22, sh, ch, sm, cm), wh2(pl2), wm2(pl2), kh2 => km2 => Ma.mat.two(me, k, t, rest, sh, ch, sm, cm, kd, kh2, km2))))(wh3)(wm3); \{None: ef2 => +pl2 => wh3 => wm3 => both.k(sh, ch, sm, cm, kd, Con{t4, rest}, Con{t4, Con{t4, rest}}, Con{t1, rest}, me, Nv.Mat.code(me, Nv.Mode.two{}, k, Con{t1, rest}, sh, ch, sm, cm), wh3(pl2), wm3(pl2), kh => km => Ma.mat.two(me, k, t, rest, sh, ch, sm, cm, kd, kh, km)); \{}}})); \{Nv.Pend.field: _ => _ => _ => ef2 => pl2 => wh3 => wm3 => ({==}, ({==}, Unit{})); \{Nv.Pend.fields: \{Zero: +t => +rest => _ => ef2 => pl2 => wh3 => wm3 => {\{Tuple: gh => kh3 => (gh, Ma.mat.unit(me, k, t, rest, sh, ch, sm, cm, kd, kh3)); \{}} : @h2: Part(sh, ch, kd, rest, me) -> Part(sh, Nv.Mat.code(me, Nv.Mode.unit{}, k, Con{Nv.Pend.fields{0n, t}, rest}, sh, ch, sm, cm), kd, Con{Nv.Pend.fields{0n, t}, rest}, me)}(wh3(T.plain.ok(h, rest, pl2))); \{Succ: _ => _ => _ => _ => ef2 => pl2 => wh3 => wm3 => ({==}, ({==}, Unit{})); \{}}}; \{}}}}}; \{}}} : @ps3: List<&2, Nv.Pend> -> @nf2: Maybe<&2, Nat> -> @ef2: {Nv.Mat.fields(h) == nf2 : Maybe<&2, Nat>} -> @+pl2: MatOk(ps3) -> @wh3: (T.PendOk(h, Nv.Mat.hit(Nv.Mat.mode(ps3, nf2), ps3)) -> Part(sh, ch, kd, Nv.Mat.hit(Nv.Mat.mode(ps3, nf2), ps3), me)) -> @wm3: (T.PendOk(m, Nv.Mat.miss(Nv.Mat.mode(ps3, nf2), ps3)) -> Part(sm, cm, kd, Nv.Mat.miss(Nv.Mat.mode(ps3, nf2), ps3), me)) -> Part(Nv.Mat.needs(Nv.Mat.mode(ps3, nf2), sh, sm), Nv.Mat.code(me, Nv.Mat.mode(ps3, nf2), k, ps3, sh, ch, sm, cm), kd, ps3, me)}(ds, Nv.Mat.fields(h), {==}, {\{Nil: w2 => Unit{}; \{Con: \{Nv.Pend.arg: _ => _ => w2 => w2; \{Nv.Pend.two: _ => _ => w2 => w2; \{Nv.Pend.field: _ => _ => w2 => Unit{}; \{Nv.Pend.fields: \{Zero: _ => _ => \{Tuple: _ => pl => pl; \{}}; \{Succ: _ => _ => _ => w2 => Unit{}; \{}}}; \{}}}}}; \{}}} : @ps2: List<&2, Nv.Pend> -> @w2: T.PendOk(Bk.Term.Mat{k, h, m}, ps2) -> MatOk(Nv.Pend.some(ps2))}(ps, w), x => out.part(sh, ch, rh, ah, ph, kd, Nv.Mat.hit(o, ds), me, wh(x)), x => out.part(sm, cm, rm, am, pm, kd, Nv.Mat.miss(o, ds), me, wm(x))))

# Each term
# ---------

# THEOREM: the codes of the term t in the book ds fit
def out.k(+ds: List<&2, Bk.Def>, t: Bk.Term, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +hd: Maybe<&2, Bool>, +ps: List<&2, Nv.Pend>, +hm: Ou.IsFun(me, Nv.Book.code(ds)), +ok: T.PendOk(t, ps)) ->
  Ou.OutK(Nv.Term.out(Nv.Sigs.of(ds), t, tn, me, hd, ps), Nv.Book.code(ds), ps, me):
  match t:
    case Bk.Term.Var{+i}:
      Ou.leaf.k(ps, me, Nv.Var.out(i, List.get(&2, Bool, tn, i)), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => x => x, ok), T.var.k(i, List.get(&2, Bool, tn, i), Nv.Book.code(ds)))
    case Bk.Term.Ref{+k}:
      Ou.leaf.k(ps, me, Nv.Ref.out(k, Te2.get.of(k, ds)), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => x => x, ok), T.ref.k(ds, k))
    case Bk.Term.Ann{+x, +Y}:
      +ox = Te.out.of(ds, x, tn)
      Ou.leaf.k(ps, me, Nv.Ann.out(ox), Nv.Book.code(ds), T.plain.of(Bk.Term.Ann{x, Y}, ps, {==}, r => z => z, ok), T.ann.k(ox, Nv.Book.code(ds), out.k(ds, x, tn, None{}, None{}, Nil{}, Unit{}, Unit{})))
    case Bk.Term.Let{+q, +v, +f}:
      +ov = Te.out.of(ds, v, tn)
      +of = Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Let.out(q, ov, of), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok),
        T.let.k(q, ov, of, Nv.Book.code(ds), out.k(ds, v, tn, None{}, None{}, Nil{}, Unit{}, Unit{}), out.k(ds, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{}, Unit{}, Unit{})))
    case Bk.Term.Min{+a, +b}:
      +oa = Te.out.of(ds, a, tn)
      +ob = Te.out.of(ds, b, tn)
      Ou.leaf.k(ps, me, Nv.Min.out(oa, ob), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok), T.min.k(oa, ob, Nv.Book.code(ds), out.k(ds, a, tn, None{}, None{}, Nil{}, Unit{}, Unit{}), out.k(ds, b, tn, None{}, None{}, Nil{}, Unit{}, Unit{})))
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(ps)
      +tn1 = {Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn} : List<&2, Bool>}
      N.lam.k(me, ps, q, Nv.Term.out(Nv.Sigs.of(ds), b, tn1, me, None{}, Nv.Lam.rest(ds1)), Nv.Book.code(ds), hm, out.k(ds, b, tn1, me, None{}, Nv.Lam.rest(ds1), hm, T.lam.ok(ps, q, b, ok)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      +pl = {T.plain.of(Bk.Term.App{q, f, x}, ps, {==}, r => z => z, ok) : Ou.Plain(ps)}
      A.app.k(me, o, dead, ps, Nv.Term.out(Nv.Sigs.of(ds), f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ps)), Te.out.of(ds, x, tn), Nv.Book.code(ds), pl,
        out.k(ds, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ps), T.tree.ok(o, me, Nv.Book.code(ds), hm), T.args.ok(o, ps, f, pl)), out.k(ds, x, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Tup{+q, +a, +b}:
      +oa = Te.out.of(ds, a, tn)
      +ob = Te.out.of(ds, b, tn)
      Ou.leaf.k(ps, me, Nv.Tup.out(q, oa, ob), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok), T.tup.k(q, oa, ob, Nv.Book.code(ds), out.k(ds, a, tn, None{}, None{}, Nil{}, Unit{}, Unit{}), out.k(ds, b, tn, None{}, None{}, Nil{}, Unit{}, Unit{})))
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
      Ou.leaf.k(ps, me, Te.value.lab(k), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.Rfl{}:
      Ou.leaf.k(ps, me, Te.value.rfl(), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.Rwt{+e, +P, +f}:
      +oe = Te.out.of(ds, e, tn)
      +of = Te.out.of(ds, f, tn)
      Ou.leaf.k(ps, me, Nv.Rwt.out(oe, of), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok), T.rwt.k(oe, of, Nv.Book.code(ds), out.k(ds, e, tn, None{}, None{}, Nil{}, Unit{}, Unit{}), out.k(ds, f, tn, None{}, None{}, Nil{}, Unit{}, Unit{})))
    case Bk.Term.Typ{+q}:
      Ou.leaf.k(ps, me, Te.value.ret(), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.All{+q, +A, +B}:
      Ou.leaf.k(ps, me, Te.value.ret(), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.Sig{+q, +A, +B}:
      Ou.leaf.k(ps, me, Te.value.ret(), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.Enu{+ks}:
      Ou.leaf.k(ps, me, Te.value.ret(), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))
    case Bk.Term.Eql{+a, +b, +T}:
      Ou.leaf.k(ps, me, Te.value.ret(), Nv.Book.code(ds), T.plain.of(t, ps, {==}, r => z => z, ok), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), Nil{}, None{}, {==}, ({==}, {==})))

def k.of2(ds: List<&2, Bk.Def>, x: Bk.Term, tn: List<&2, Bool>) -> Ou.OutK(Nv.Term.out(Nv.Sigs.of(ds), ( x), ( tn), ( None{}), ( None{}), ( Nil{})), Nv.Book.code(ds), ( Nil{}), ( None{})):
  out.k(ds, x, tn, None{}, None{}, Nil{}, Unit{}, Unit{})

