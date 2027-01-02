# flat: the shapes in the codes of the other terms
# ================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/terms.bend as Te
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Drive/proofs/tab_kit.bend as B
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_less.bend as L
import ./run_mono.bend as Mo
import ./run_mask.bend as M
import ./run_codes.bend as C
import ./run_outs.bend as Ou
import ./run_nodes.bend as N
import ./run_apps.bend as A
import ../../../Shared/proofs/split.bend as By

# Names
# -----

def var.k(+i: Nat, t: Maybe<&2, Bool>, -kd: List<&2, Cd.Def>) -> Ou.OutK(Nv.Var.out(i, t), kd, Nil{}, None{}):
  match i t:
    case 0n Some{False{}}:
      ({==}, (({==}, {==}), (({==}, {==}), Unit{})))
    case 1n+(+p) Some{False{}}:
      (M.one.good(1n+p), (({==}, {==}), (({==}, {==}), Unit{})))
    case 0n Some{True{}}:
      ({==}, (({==}, ({==}, {==})), (({==}, {==}), Unit{})))
    case 1n+(+p) Some{True{}}:
      (M.one.good(1n+p), (({==}, ({==}, {==})), (({==}, {==}), Unit{})))
    case 0n None{}:
      ({==}, (({==}, Unit{}), (({==}, {==}), Unit{})))
    case 1n+_ None{}:
      ({==}, (({==}, Unit{}), (({==}, {==}), Unit{})))

# the def k of the book ds
def ref.k(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Ou.OutK(Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))), Nv.Book.code(ds), Nil{}, None{}):
  +sg = Nv.Sigs.of(ds)
  %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Sg.sgm(Gh.bod(El.Book.get(ds, k))), Sg.sig.get(ds, k)) : Ou.OutK(Nv.Ref.out(k, _), Nv.Book.code(ds), Nil{}, None{})
  {\{Some: +v => e3 => {\{Nv.Sig.fun: +n => e2 => (+h = {Equal.cong(Maybe<&2, Cd.Def>, Bool, d => K.Sh.is_term(K.Sh.when(K.Def.is_fun(d))), Cd.Def.find(Nv.Book.code(ds), k), Some{Nv.Def.code.of(Nv.Sig.fun{n}, sg, k, v)}, e2) : K.True(K.Sh.is_term(K.Sh.when(K.Def.is_fun(Cd.Def.find(Nv.Book.code(ds), k)))))}; ({==}, (({==}, h), (({==}, h), {==})))); \{Nv.Sig.run: e2 => Ou.run.k(Nil{}, Cd.Code.jump{k}, Nv.Book.code(ds), {==}, ({==}, {==})); \{}}} : @g2: Nv.Sig -> @e2: {Cd.Def.find(Nv.Book.code(ds), k) == Some{Nv.Def.code.of(g2, sg, k, v)} : Maybe<&2, Cd.Def>} -> Ou.OutK(Nv.Ref.out(k, Some{g2}), Nv.Book.code(ds), Nil{}, None{})}(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), e3); \{None: e3 => Ou.run.k(Nil{}, Cd.Code.stuck{}, Nv.Book.code(ds), {==}, ({==}, Unit{})); \{}}} : @m2: Maybe<Bk.Term> -> @e3: {Cd.Def.find(Nv.Book.code(ds), k) == Sg.dfm(m2, sg, k) : Maybe<&2, Cd.Def>} -> Ou.OutK(Nv.Ref.out(k, Sg.sgm(m2)), Nv.Book.code(ds), Nil{}, None{})}(Gh.bod(El.Book.get(ds, k)), Sg.find.code(ds, sg, k))

# Terms with parts that run first
# -------------------------------

def ann.k(x: Nv.Out, +kd: List<&2, Cd.Def>, h: Ou.OutK(x, kd, Nil{}, None{})) -> Ou.OutK(Nv.Ann.out(x), kd, Nil{}, None{}):
  match x:
    case Nv.Out{+s, +c, _, _, _}:
      (g, (k, _)) = h
      Ou.run.k(s, c, kd, g, k)

# the code cf of a body, once its variable has a value
def let.wait(+q: Bk.Quan, +sf: List<&2, Bool>, +cf: Cd.Code, +sv: List<&2, Bool>, +cv: Cd.Code, +kd: List<&2, Cd.Def>, +gf: K.True(M.good(sf)), +gv: K.True(M.good(sv)), +kf: Ou.Fits(cf, kd, C.E1(sf)), kv: Ou.Fits(cv, kd, C.E1(sv))) ->
  Ou.OutK(Nv.Out.run(Nv.Mask.or(Nv.Mask.tail(sf), sv), Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv)), kd, Nil{}, None{}):
  (gc, kc) = kv
  +a = Nv.Mask.tail(sf)
  +f = Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf)
  +X = {[M.Wk(a), K.Sh.term{}] : List<&2, K.Sh>}
  +w = {N.bind.k(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, kd, X, {==}, {==}, {==}, Unit{}, kf) : Ou.Fits(f, kd, X)}
  +gw = {Mo.left(K.False(Ps.Code.gives(f)), K.Kd(f, kd, X, False{}), K.False(Ps.Code.gives(f)), w, e => e) : K.False(Ps.Code.gives(f))}
  Ou.run.k(Nv.Mask.or(a, sv), Nv.Code.wait(a, sv, f, cv), kd, M.or.good(a, sv, M.tail.good(sf, gf), gv),
    (Equal.trans(Bool, Ps.Code.gives(Nv.Code.wait(a, sv, f, cv)), Ps.Code.gives(f), False{}, C.gives.wait(a, sv, f, cv), gw),
      C.wait.kd(a, sv, f, cv, kd, False{}, False{}, M.tail.good(sf, gf), gw, gc, Mo.right(K.False(Ps.Code.gives(f)), K.Kd(f, kd, X, False{}), K.Kd(f, kd, X, False{}), w, e => e), kc)))

def let.k(q: Bk.Quan, v: Nv.Out, f: Nv.Out, +kd: List<&2, Cd.Def>, hv: Ou.OutK(v, kd, Nil{}, None{}), hf: Ou.OutK(f, kd, Nil{}, None{})) -> Ou.OutK(Nv.Let.out(q, v, f), kd, Nil{}, None{}):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (gv, (_, (kr, _))) = hv
      (+gf, (+kf, _)) = hf
      {\{Nil: +gf2 => +kf2 => Ou.run.k(Nil{}, cf, kd, {==}, kf2); \{Con: \{True: +m => +gf2 => +kf2 => let.wait(Bk.Quan.Q0{}, Con{True{}, m}, cf, sv, rv, kd, gf2, gv, kf2, kr); \{False: \{Nil: +gf2 => +kf2 => B.ff(Ou.OutK(Nv.Let.dead(False{}, [False{}], cf, sv, rv), kd, Nil{}, None{}), gf2); \{Con: +b => +m => +gf2 => +kf2 => Ou.run.k(Con{b, m}, cf, kd, gf2, kf2); \{}}}; \{}}}; \{}}} : @sf2: List<&2, Bool> -> @+gf2: K.True(M.good(sf2)) -> @+kf2: Ou.Fits(cf, kd, C.E1(sf2)) -> Ou.OutK(Nv.Let.dead(Nv.Mask.head(sf2), sf2, cf, sv, rv), kd, Nil{}, None{})}(sf, gf, kf)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (gv, (kv, _)) = hv
      (gf, (kf, _)) = hf
      let.wait(q, sf, cf, sv, cv, kd, gf, gv, kf, kv)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (gv, (kv, _)) = hv
      (gf, (kf, _)) = hf
      let.wait(q, sf, cf, sv, cv, kd, gf, gv, kf, kv)

def rwt.k(e: Nv.Out, f: Nv.Out, +kd: List<&2, Cd.Def>, he: Ou.OutK(e, kd, Nil{}, None{}), hf: Ou.OutK(f, kd, Nil{}, None{})) -> Ou.OutK(Nv.Rwt.out(e, f), kd, Nil{}, None{}):
  match e f:
    case Nv.Out{+se, +ce, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (+ge, ((gc, ke), _)) = he
      (+gf, ((_, kf), _)) = hf
      +g = {Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], cf}} : Cd.Code}
      Ou.run.k(Nv.Mask.or(se, sf), Nv.Code.wait(sf, se, g, ce), kd, M.or.good(se, sf, ge, gf),
        (C.gives.wait(sf, se, g, ce),
          C.wait.kd2(sf, se, g, ce, kd, False{}, False{}, gf, {==}, gc, C.cut.one(Nv.Atom.e(), cf, kd, [M.Wk(sf), K.Sh.term{}], M.Wk(sf), False{}, (M.Wk(sf), ({==}, L.le.refl(M.Wk(sf)))), kf), ke)))

def min.k(a: Nv.Out, b: Nv.Out, +kd: List<&2, Cd.Def>, ha: Ou.OutK(a, kd, Nil{}, None{}), hb: Ou.OutK(b, kd, Nil{}, None{})) -> Ou.OutK(Nv.Min.out(a, b), kd, Nil{}, None{}):
  match a b:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      (+ga, (ka, _)) = ha
      (+gb, (kb, _)) = hb
      +f = {Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
      Ou.run.k(Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, Nv.Code.then(f, cb), ca), kd, M.or.good(sa, sb, ga, gb), A.two.k(sb, sa, f, cb, ca, kd, gb, {==}, ({==}, ({==}, {==})), kb, ka))

# Pairs
# -----

def const.k(c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, h: Ou.Fits(c, kd, X)) -> Te.Const(Nv.Code.const(c)):
  match c:
    case Cd.Code.ret{a}:
      match a:
        case Cd.Atom.lab{_}:
          {==}
        case Cd.Atom.rfl{}:
          {==}
        case Cd.Atom.loc{_}:
          Unit{}
        case Cd.Atom.opq{}:
          Unit{}
        case Cd.Atom.nil{}:
          Unit{}
        case Cd.Atom.glo{_}:
          Unit{}
        case Cd.Atom.bad{}:
          Unit{}
    case Cd.Code.lit{_}:
      (_, (_, hc)) = h
      hc
    case Cd.Code.eval{_}:
      Unit{}
    case Cd.Code.app{_, _, _}:
      Unit{}
    case Cd.Code.apply{_, _, _}:
      Unit{}
    case Cd.Code.call{_, _}:
      Unit{}
    case Cd.Code.jump{_}:
      Unit{}
    case Cd.Code.push{_, _, _}:
      Unit{}
    case Cd.Code.tup{_, _, _, _}:
      Unit{}
    case Cd.Code.con{_, _, _}:
      Unit{}
    case Cd.Code.clo{_, _, _, _}:
      Unit{}
    case Cd.Code.exp{_, _, _}:
      Unit{}
    case Cd.Code.pap{_, _, _, _}:
      Unit{}
    case Cd.Code.open{_, _}:
      Unit{}
    case Cd.Code.split{_, _, _}:
      Unit{}
    case Cd.Code.unpair{_, _}:
      Unit{}
    case Cd.Code.data{_, _}:
      Unit{}
    case Cd.Code.mat{_, _, _, _}:
      Unit{}
    case Cd.Code.case{_, _, _, _, _}:
      Unit{}
    case Cd.Code.rfl{_, _}:
      Unit{}
    case Cd.Code.min{_, _}:
      Unit{}
    case Cd.Code.cut{_, _}:
      Unit{}
    case Cd.Code.more{_, _, _}:
      Unit{}
    case Cd.Code.stuck{}:
      Unit{}

def tup.wait(+q: Bk.Quan, +sa: List<&2, Bool>, +sb: List<&2, Bool>, +b: Cd.Code, +a: Cd.Code, +kd: List<&2, Cd.Def>, gb: K.True(M.good(sb)), kb: Ou.Fits(b, kd, C.E1(sb)), ka: Ou.Fits(a, kd, C.E1(sa))) ->
  Ou.Fits(Nv.Code.wait(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), b), a), kd, C.E1(Nv.Mask.or(sa, sb))):
  A.two.k(sb, sa, Cd.Code.pair_b(q), b, a, kd, gb, {==}, ({==}, ({==}, {==})), kb, ka)

def tup.k(+q: Bk.Quan, a: Nv.Out, b: Nv.Out, +kd: List<&2, Cd.Def>, ha: Ou.OutK(a, kd, Nil{}, None{}), hb: Ou.OutK(b, kd, Nil{}, None{})) -> Ou.OutK(Nv.Tup.out(q, a, b), kd, Nil{}, None{}):
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      (ga, (kca, (+kra, _))) = ha
      (+gb, (kcb, (+krb, _))) = hb
      By.maybe(Cd.Val, Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), v => @hv: Te.Const(v) -> Ou.OutK(Nv.Tup.out.of(v, q, sa, ca, ra, sb, cb, rb), kd, Nil{}, None{}), hv => (M.or.good(sa, sb, ga, gb), (tup.wait(q, sa, sb, cb, Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra), kd, gb, kcb, A.pick.k(Cd.Quan.is_dead(q), ca, ra, kd, C.E1(sa), kca, kra)), (tup.wait(q, sa, sb, rb, ra, kd, gb, krb, kra), Unit{}))), x => hv => Ou.value.k(Nil{}, Cd.Code.lit{x}, kd, Nil{}, None{}, {==}, ({==}, ({==}, hv))))(Te.tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb), const.k(ra, kd, C.E1(sa), kra), const.k(rb, kd, C.E1(sb), krb)))

# What a term may find in front
# -----------------------------
#
# The fields of a constructor come only before a term that takes them: a pair and a live Lam
# for each, and then the label (). So no other term gets a list of them, which may be empty.

# t is the live Lam of a field, and its body takes the n fields left
def FieldOk(t: Bk.Term, rest: List<&2, Nv.Pend>) -> Data:
  match t rest:
    case Bk.Term.Lam{q, b} Con{Nv.Pend.fields{n, _}, r}:
      K.P3(K.False(Cd.Quan.is_dead(q)), {Nv.Mat.fields(b) == Some{n} : Maybe<&2, Nat>}, Ou.Plain(r))
    case _ _:
      Empty

def PendOk(t: Bk.Term, ps: List<&2, Nv.Pend>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nv.Pend.arg{_}, rest}:
      Ou.Plain(rest)
    case Con{Nv.Pend.two{_}, rest}:
      Ou.Plain(rest)
    case Con{Nv.Pend.field{_}, rest}:
      FieldOk(t, rest)
    case Con{Nv.Pend.fields{n, _}, rest}:
      K.P2({Nv.Mat.fields(t) == Some{n} : Maybe<&2, Nat>}, Ou.Plain(rest))

def plain.ok(-t: Bk.Term, ps: List<&2, Nv.Pend>, h: Ou.Plain(ps)) -> PendOk(t, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nv.Pend.arg{_}, _}:
      h
    case Con{Nv.Pend.two{_}, _}:
      h
    case Con{Nv.Pend.field{_}, _}:
      Empty.absurd(PendOk(t, ps), h)
    case Con{Nv.Pend.fields{_, _}, _}:
      Empty.absurd(PendOk(t, ps), h)

# a term that takes no fields has none in front
def plain.of(-t: Bk.Term, ps: List<&2, Nv.Pend>, e: {Nv.Mat.fields(t) == None{} : Maybe<&2, Nat>}, f: @-rest: List<&2, Nv.Pend> -> FieldOk(t, rest) -> Empty, h: PendOk(t, ps)) -> Ou.Plain(ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nv.Pend.arg{_}, _}:
      h
    case Con{Nv.Pend.two{_}, _}:
      h
    case Con{Nv.Pend.field{_}, rest}:
      f(rest)(h)
    case Con{Nv.Pend.fields{+n, _}, _}:
      (i, _) = h
      B.none.some(Nat, Empty, n, Equal.trans(Maybe<&2, Nat>, None{}, Nv.Mat.fields(t), Some{n}, Equal.sym(Maybe<&2, Nat>, Nv.Mat.fields(t), None{}, e), i))

# Lam and Prj
# -----------

def lam.ok(ps: List<&2, Nv.Pend>, -q: Bk.Quan, -b: Bk.Term, h: PendOk(Bk.Term.Lam{q, b}, ps)) -> PendOk(b, Nv.Lam.rest(Nv.Pend.some(ps))):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nv.Pend.arg{_}, rest}:
      plain.ok(b, rest, h)
    case Con{Nv.Pend.two{_}, _}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.fields{_, _}, _}}:
      (_, i) = h
      i
    case Con{Nv.Pend.field{_}, Nil{}}:
      Empty.absurd(PendOk(b, Nil{}), h)
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.arg{+u}, +r}}:
      Empty.absurd(PendOk(b, Con{Nv.Pend.arg{u}, r}), h)
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.two{+u}, +r}}:
      Empty.absurd(PendOk(b, Con{Nv.Pend.two{u}, r}), h)
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.field{+u}, +r}}:
      Empty.absurd(PendOk(b, Con{Nv.Pend.field{u}, r}), h)
    case Con{Nv.Pend.fields{+n, _}, +rest}:
      (i, _) = h
      B.none.some(Nat, PendOk(b, rest), n, i)

def prj.fields(h: Bk.Term, +n: Nat, +t: Bool, +rest: List<&2, Nv.Pend>, e: {Nv.Mat.fields(Bk.Term.Prj{h}) == Some{1n+n} : Maybe<&2, Nat>}, pl: Ou.Plain(rest)) -> FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}):
  match h:
    case Bk.Term.Lam{+q, +b}:
      {\{Tuple: e3 => i2 => (e3, (i2, pl)); \{}} : @h2: K.P2(K.False(Cd.Quan.is_dead(q)), {Nv.Mat.fields(b) == Some{n} : Maybe<&2, Nat>}) -> FieldOk(Bk.Term.Lam{q, b}, Con{Nv.Pend.fields{n, t}, rest})}({\{False: \{Some: +j2 => e2 => ({==}, Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, x2 => By.maybe(Nat, x2, m2 => Maybe<&2, Nat>, None{}, n2 => Some{Ps.Nat.less(n2)}), Some{1n+j2}, Some{1n+n}, e2)); \{None: e2 => B.none.some(Nat, K.P2(K.False(False{}), {None{} == Some{n} : Maybe<&2, Nat>}), 1n+n, e2); \{}}}; \{True: \{Some: +j2 => e2 => B.none.some(Nat, K.P2(K.False(True{}), {Some{j2} == Some{n} : Maybe<&2, Nat>}), 1n+n, e2); \{None: e2 => B.none.some(Nat, K.P2(K.False(True{}), {None{} == Some{n} : Maybe<&2, Nat>}), 1n+n, e2); \{}}}; \{}}} : @dead2: Bool -> @m3: Maybe<&2, Nat> -> @e2: {Nv.Mat.fields.lam(dead2, m3) == Some{1n+n} : Maybe<&2, Nat>} -> K.P2(K.False(dead2), {m3 == Some{n} : Maybe<&2, Nat>})}(Cd.Quan.is_dead(q), Nv.Mat.fields(b), e))
    case Bk.Term.Var{+i}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Ref{+k}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Ann{+x, +T}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Let{+q, +v, +f}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Typ{+q}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Min{+a, +b}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.All{+q, +A, +B}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.App{+q, +f, +x}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Sig{+q, +A, +B}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Tup{+q, +a, +b}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Prj{+j}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Enu{+ks}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Lab{+k}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Mat{+k, +j, +m}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Efq{}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Eql{+a, +b, +T}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Rfl{}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)
    case Bk.Term.Rwt{+j, +P, +f}:
      B.none.some(Nat, FieldOk(h, Con{Nv.Pend.fields{n, t}, rest}), 1n+n, e)

def prj.ok(ps: List<&2, Nv.Pend>, +h: Bk.Term, w: PendOk(Bk.Term.Prj{h}, ps)) -> PendOk(h, Nv.Prj.rest(Nv.Pend.some(ps))):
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
      Unit{}
    case Con{Nv.Pend.fields{1n+(+n), +t}, +rest}:
      (e, pl) = w
      prj.fields(h, n, t, rest, e, pl)

# App
# ---

def args.ok(o: Nv.Call, +ps: List<&2, Nv.Pend>, -f: Bk.Term, h: Ou.Plain(ps)) -> PendOk(f, Nv.Call.args(o, ps)):
  match o:
    case Nv.Call.arg{_, _}:
      Ou.plain.args(ps, h)
    case Nv.Call.run{}:
      Unit{}

def tree.ok(o: Nv.Call, me: Maybe<&2, List<&2, Word(8n)>>, -kd: List<&2, Cd.Def>, h: Ou.IsFun(me, kd)) -> Ou.IsFun(Nv.Call.in_tree(o, me), kd):
  match o:
    case Nv.Call.arg{_, _}:
      h
    case Nv.Call.run{}:
      Unit{}
