# Kinds: the other terms, and each term
# =====================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../impl.bend as Cd
import ../spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ./kinds.bend as K
import ./step.bend as S
import ./fine.bend as F
import ./codes.bend as C
import ./outs.bend as Ou
import ./nodes.bend as N
import ./mat.bend as M
import ./apps.bend as A

# Names
# -----

def var.k(-i: Nat, t: Maybe<&2, Bool>, -kd: List<&2, Cd.Def>) -> Ou.OutK(Nv.Var.out(i, t), kd, C.E1()):
  match t:
    case Some{False{}}:
      (({==}, {==}), ({==}, {==}), Unit{})
    case Some{True{}}:
      (({==}, {==}, {==}), ({==}, {==}), Unit{})
    case None{}:
      (Unit{}, {==}, Unit{})

def ref.sig(g: Nv.Sig, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, -v: Bk.Term, +kd: List<&2, Cd.Def>,
  e: {Cd.Def.find(kd, k) == Some{Nv.Def.code.of(g, sg, k, v)} : Maybe<&2, Cd.Def>}) -> Ou.OutK(Nv.Ref.out(k, Some{g}), kd, C.E1()):
  match g:
    case Nv.Sig.fun{+n}:
      +h = Equal.cong(Maybe<&2, Cd.Def>, Maybe<&2, K.Sort>, d => K.Sort.glo(d), Cd.Def.find(kd, k), Some{Nv.Def.code.of(Nv.Sig.fun{n}, sg, k, v)}, e)
      (h, h, {==})
    case Nv.Sig.run{}:
      Ou.run.k(Nil{}, Cd.Code.jump{k}, kd, {==})

def ref.of(m: Maybe<Bk.Term>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, e: {Cd.Def.find(kd, k) == Sg.dfm(m, sg, k) : Maybe<&2, Cd.Def>}) ->
  Ou.OutK(Nv.Ref.out(k, Sg.sgm(m)), kd, C.E1()):
  match m:
    case Some{+v}:
      ref.sig(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, k, v, kd, e)
    case None{}:
      Ou.run.k(Nil{}, Cd.Code.stuck{}, kd, Unit{})

# the def k of the book ds
def ref.k(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Ou.OutK(Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))), Nv.Book.code(ds), C.E1()):
  +sg = Nv.Sigs.of(ds)
  %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Sg.sgm(Gh.bod(El.Book.get(ds, k))), Sg.sig.get(ds, k)) : Ou.OutK(Nv.Ref.out(k, _), Nv.Book.code(ds), C.E1())
  ref.of(Gh.bod(El.Book.get(ds, k)), sg, k, Nv.Book.code(ds), Sg.find.code(ds, sg, k))

# Terms with parts that run first
# -------------------------------

def ann.k(x: Nv.Out, -kd: List<&2, Cd.Def>, h: Ou.OutK(x, kd, C.E1())) -> Ou.OutK(Nv.Ann.out(x), kd, C.E1()):
  match x:
    case Nv.Out{s, c, _, _, _}:
      (k, _, _) = h
      Ou.run.k(s, c, kd, k)

# the code cf of a body, once its variable has a value
def let.wait(+q: Bk.Quan, +sf: List<&2, Bool>, +cf: Cd.Code, +sv: List<&2, Bool>, +cv: Cd.Code, +kd: List<&2, Cd.Def>, kf: K.Kd(cf, kd, C.E1(), K.Sort.term{}), kv: K.Kd(cv, kd, C.E1(), K.Sort.term{})) ->
  K.Kd(Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv), kd, C.E1(), K.Sort.term{}):
  C.wait.kd(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv, kd, K.Sort.term{}, K.Sort.term{},
    N.lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, kd, [K.Sort.list{}, K.Sort.term{}], K.Sort.term{}, {==}, {==}, {==}, Unit{}, kf), kv)

def let.dead(has: Bool, +sf: List<&2, Bool>, +cf: Cd.Code, +sv: List<&2, Bool>, +rv: Cd.Code, +kd: List<&2, Cd.Def>, kf: K.Kd(cf, kd, C.E1(), K.Sort.term{}), kv: K.Kd(rv, kd, C.E1(), K.Sort.term{})) ->
  Ou.OutK(Nv.Let.dead(has, sf, cf, sv, rv), kd, C.E1()):
  match has:
    case True{}:
      +s = Nv.Mask.tail(sf)
      Ou.run.k(Nv.Mask.or(s, sv), Nv.Code.wait(s, sv, Nv.Lam.bind(None{}, Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), rv), kd, let.wait(Bk.Quan.Q0{}, sf, cf, sv, rv, kd, kf, kv))
    case False{}:
      Ou.run.k(Nv.Mask.tail(sf), cf, kd, kf)

def let.live(+q: Bk.Quan, +sf: List<&2, Bool>, +cf: Cd.Code, +sv: List<&2, Bool>, +cv: Cd.Code, +kd: List<&2, Cd.Def>, kf: K.Kd(cf, kd, C.E1(), K.Sort.term{}), kv: K.Kd(cv, kd, C.E1(), K.Sort.term{})) ->
  Ou.OutK(Nv.Let.live(q, sf, cf, sv, cv), kd, C.E1()):
  +s = Nv.Mask.tail(sf)
  Ou.run.k(Nv.Mask.or(s, sv), Nv.Code.wait(s, sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv), kd, let.wait(q, sf, cf, sv, cv, kd, kf, kv))

def let.k(q: Bk.Quan, v: Nv.Out, f: Nv.Out, +kd: List<&2, Cd.Def>, hv: Ou.OutK(v, kd, C.E1()), hf: Ou.OutK(f, kd, C.E1())) -> Ou.OutK(Nv.Let.out(q, v, f), kd, C.E1()):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (_, kr, _) = hv
      (kf, _, _) = hf
      let.dead(Nv.Mask.head(sf), sf, cf, sv, rv, kd, kf, kr)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (kv, _, _) = hv
      (kf, _, _) = hf
      let.live(Bk.Quan.Q1{}, sf, cf, sv, cv, kd, kf, kv)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (kv, _, _) = hv
      (kf, _, _) = hf
      let.live(Bk.Quan.Q2{}, sf, cf, sv, cv, kd, kf, kv)

def rwt.k(e: Nv.Out, f: Nv.Out, +kd: List<&2, Cd.Def>, he: Ou.OutK(e, kd, C.E1()), hf: Ou.OutK(f, kd, C.E1())) -> Ou.OutK(Nv.Rwt.out(e, f), kd, C.E1()):
  match e f:
    case Nv.Out{+se, +ce, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (ke, _, _) = he
      (kf, _, _) = hf
      +g = {Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], cf}} : Cd.Code}
      Ou.run.k(Nv.Mask.or(se, sf), Nv.Code.wait(sf, se, g, ce), kd, C.wait.kd(sf, se, g, ce, kd, K.Sort.term{}, K.Sort.term{}, ({==}, kf), ke))

def min.k(a: Nv.Out, b: Nv.Out, +kd: List<&2, Cd.Def>, ha: Ou.OutK(a, kd, C.E1()), hb: Ou.OutK(b, kd, C.E1())) -> Ou.OutK(Nv.Min.out(a, b), kd, C.E1()):
  match a b:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      (ka, _, _) = ha
      (kb, _, _) = hb
      +g = Nv.Code.then(Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, cb)
      Ou.run.k(Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, g, ca), kd, C.wait.kd(sb, sa, g, ca, kd, K.Sort.term{}, K.Sort.term{}, (K.Sort.term{}, kb, ({==}, {==}, {==})), ka))

# Pairs
# -----

# the constant v, if any, is one
def Const(v: Maybe<&2, Cd.Val>) -> Data:
  match v:
    case Some{x}:
      K.True(Ks.Val.is_const(x))
    case None{}:
      Unit

def const.k(c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, -r: K.Sort, h: K.Kd(c, kd, X, r)) -> Const(Nv.Code.const(c)):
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
      (hc, _) = h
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

def tup.const(q: Bk.Quan, a: Maybe<&2, Cd.Val>, b: Maybe<&2, Cd.Val>, ha: Const(a), hb: Const(b)) -> Const(Nv.Tup.const(q, a, b)):
  match q a b:
    case Bk.Quan.Q0{} Some{_} Some{_}:
      Unit{}
    case Bk.Quan.Q0{} Some{_} None{}:
      Unit{}
    case Bk.Quan.Q0{} None{} Some{_}:
      Unit{}
    case Bk.Quan.Q0{} None{} None{}:
      Unit{}
    case Bk.Quan.Q1{} Some{+x} Some{+y}:
      F.and.i(Ks.Val.is_const(x), Ks.Val.is_const(y), ha, hb)
    case Bk.Quan.Q1{} Some{_} None{}:
      Unit{}
    case Bk.Quan.Q1{} None{} _:
      Unit{}
    case Bk.Quan.Q2{} Some{+x} Some{+y}:
      F.and.i(Ks.Val.is_const(x), Ks.Val.is_const(y), ha, hb)
    case Bk.Quan.Q2{} Some{_} None{}:
      Unit{}
    case Bk.Quan.Q2{} None{} _:
      Unit{}

def tup.wait(+q: Bk.Quan, +sa: List<&2, Bool>, +sb: List<&2, Bool>, +b: Cd.Code, +a: Cd.Code, +kd: List<&2, Cd.Def>, kb: K.Kd(b, kd, C.E1(), K.Sort.term{}), ka: K.Kd(a, kd, C.E1(), K.Sort.term{})) ->
  K.Kd(Nv.Code.wait(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), b), a), kd, C.E1(), K.Sort.term{}):
  C.wait.kd(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), b), a, kd, K.Sort.term{}, K.Sort.term{}, (K.Sort.term{}, kb, ({==}, {==}, {==})), ka)

def tup.of(v: Maybe<&2, Cd.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, +ca: Cd.Code, +ra: Cd.Code, +sb: List<&2, Bool>, +cb: Cd.Code, +rb: Cd.Code, +kd: List<&2, Cd.Def>, hv: Const(v),
  kca: K.Kd(ca, kd, C.E1(), K.Sort.term{}), +kra: K.Kd(ra, kd, C.E1(), K.Sort.term{}), kcb: K.Kd(cb, kd, C.E1(), K.Sort.term{}), krb: K.Kd(rb, kd, C.E1(), K.Sort.term{})) ->
  Ou.OutK(Nv.Tup.out.of(v, q, sa, ca, ra, sb, cb, rb), kd, C.E1()):
  match v:
    case Some{x}:
      Ou.value.k(Nil{}, Cd.Code.lit{x}, kd, C.E1(), (hv, {==}))
    case None{}:
      (tup.wait(q, sa, sb, cb, Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra), kd, kcb, A.pick.k(Cd.Quan.is_dead(q), ca, ra, kd, kca, kra)), tup.wait(q, sa, sb, rb, ra, kd, krb, kra), Unit{})

def tup.k(+q: Bk.Quan, a: Nv.Out, b: Nv.Out, +kd: List<&2, Cd.Def>, ha: Ou.OutK(a, kd, C.E1()), hb: Ou.OutK(b, kd, C.E1())) -> Ou.OutK(Nv.Tup.out(q, a, b), kd, C.E1()):
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      (kca, +kra, _) = ha
      (kcb, +krb, _) = hb
      tup.of(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, kd,
        tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb), const.k(ra, kd, C.E1(), K.Sort.term{}, kra), const.k(rb, kd, C.E1(), K.Sort.term{}, krb)), kca, kra, kcb, krb)

# Each term
# ---------

# the codes of the term t in the book ds
def out.k(+ds: List<&2, Bk.Def>, t: Bk.Term, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +hd: Maybe<&2, Bool>, +ps: List<&2, Nv.Pend>) ->
  Ou.OutK(Nv.Term.out(Nv.Sigs.of(ds), t, tn, me, hd, ps), Nv.Book.code(ds), C.Env(ps, me)):
  match t:
    case Bk.Term.Var{+i}:
      Ou.leaf.k(ps, me, Nv.Var.out(i, List.get(&2, Bool, tn, i)), Nv.Book.code(ds), var.k(i, List.get(&2, Bool, tn, i), Nv.Book.code(ds)))
    case Bk.Term.Ref{+k}:
      Ou.leaf.k(ps, me, Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))), Nv.Book.code(ds), ref.k(ds, k))
    case Bk.Term.Ann{+x, _}:
      +ox = Nv.Term.out(Nv.Sigs.of(ds), x, tn, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Ann.out(ox), Nv.Book.code(ds), ann.k(ox, Nv.Book.code(ds), out.k(ds, x, tn, None{}, None{}, Nil{})))
    case Bk.Term.Let{+q, +v, +f}:
      +ov = Nv.Term.out(Nv.Sigs.of(ds), v, tn, None{}, None{}, Nil{})
      +of = Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Let.out(q, ov, of), Nv.Book.code(ds),
        let.k(q, ov, of, Nv.Book.code(ds), out.k(ds, v, tn, None{}, None{}, Nil{}), out.k(ds, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})))
    case Bk.Term.Min{+a, +b}:
      +oa = Nv.Term.out(Nv.Sigs.of(ds), a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(Nv.Sigs.of(ds), b, tn, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Min.out(oa, ob), Nv.Book.code(ds), min.k(oa, ob, Nv.Book.code(ds), out.k(ds, a, tn, None{}, None{}, Nil{}), out.k(ds, b, tn, None{}, None{}, Nil{})))
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(ps)
      +tn1 = {Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn} : List<&2, Bool>}
      N.lam.k(me, ps, q, Nv.Term.out(Nv.Sigs.of(ds), b, tn1, me, None{}, Nv.Lam.rest(ds1)), Nv.Book.code(ds), out.k(ds, b, tn1, me, None{}, Nv.Lam.rest(ds1)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      A.app.k(me, o, dead, ps, Nv.Term.out(Nv.Sigs.of(ds), f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ps)), Nv.Term.out(Nv.Sigs.of(ds), x, tn, None{}, None{}, Nil{}),
        Nv.Book.code(ds), out.k(ds, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ps)), out.k(ds, x, tn, None{}, None{}, Nil{}))
    case Bk.Term.Tup{+q, +a, +b}:
      +oa = Nv.Term.out(Nv.Sigs.of(ds), a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(Nv.Sigs.of(ds), b, tn, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Tup.out(q, oa, ob), Nv.Book.code(ds), tup.k(q, oa, ob, Nv.Book.code(ds), out.k(ds, a, tn, None{}, None{}, Nil{}), out.k(ds, b, tn, None{}, None{}, Nil{})))
    case Bk.Term.Prj{+h}:
      +rs = Nv.Prj.rest(Nv.Pend.some(ps))
      N.prj.k(me, ps, Nv.Term.out(Nv.Sigs.of(ds), h, tn, me, None{}, rs), Nv.Book.code(ds), out.k(ds, h, tn, me, None{}, rs))
    case Bk.Term.Mat{+k, +h, +m}:
      +ds1 = Nv.Pend.some(ps)
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      M.mat.k(me, ps, o, k, Nv.Term.out(Nv.Sigs.of(ds), h, tn, me, None{}, Nv.Mat.hit(o, ds1)), Nv.Term.out(Nv.Sigs.of(ds), m, tn, me, None{}, Nv.Mat.miss(o, ds1)), Nv.Book.code(ds),
        out.k(ds, h, tn, me, None{}, Nv.Mat.hit(o, ds1)), out.k(ds, m, tn, me, None{}, Nv.Mat.miss(o, ds1)))
    case Bk.Term.Efq{}:
      Ou.fun.k(ps, me, False{}, Nil{}, Cd.Code.stuck{}, Nv.Book.code(ds), Unit{})
    case Bk.Term.Lab{+k}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}), Nv.Book.code(ds), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}, Nv.Book.code(ds), C.E1(), {==}))
    case Bk.Term.Rfl{}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), Nv.Book.code(ds), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}, Nv.Book.code(ds), C.E1(), {==}))
    case Bk.Term.Rwt{+e, _, +f}:
      +oe = Nv.Term.out(Nv.Sigs.of(ds), e, tn, None{}, None{}, Nil{})
      +of = Nv.Term.out(Nv.Sigs.of(ds), f, tn, None{}, None{}, Nil{})
      Ou.leaf.k(ps, me, Nv.Rwt.out(oe, of), Nv.Book.code(ds), rwt.k(oe, of, Nv.Book.code(ds), out.k(ds, e, tn, None{}, None{}, Nil{}), out.k(ds, f, tn, None{}, None{}, Nil{})))
    case Bk.Term.Typ{_}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), Nv.Book.code(ds), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), C.E1(), {==}))
    case Bk.Term.All{_, _, _}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), Nv.Book.code(ds), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), C.E1(), {==}))
    case Bk.Term.Sig{_, _, _}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), Nv.Book.code(ds), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), C.E1(), {==}))
    case Bk.Term.Enu{_}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), Nv.Book.code(ds), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), C.E1(), {==}))
    case Bk.Term.Eql{_, _, _}:
      Ou.leaf.k(ps, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), Nv.Book.code(ds), Ou.value.k(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, Nv.Book.code(ds), C.E1(), {==}))
