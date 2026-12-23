# Naive: the fields of a constructor
# ==================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./walk.bend as W
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./kwj.bend as Kj

# v is not the fields that a case takes
# -------------------------------------

def mo.is(m: Maybe<&2, Cd.Val>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

# the fields n of a list of fields
def fl.lam(d: Bool, m: Maybe<&2, Nat>, n: Nat, e: {Nv.Mat.fields.lam(d, m) == Some{n} : Maybe<&2, Nat>}) -> Sigma<&2, &2, Nat, k => K.P2({d == False{} : Bool}, K.P2({m == Some{k} : Maybe<&2, Nat>}, {1n+k == n : Nat}))>:
  match d m n:
    case False{} Some{+k} +n:
      (k, {==}, {==}, Equal.cong(Maybe<&2, Nat>, Nat, Kj.mget, Some{1n+k}, Some{n}, e))
    case False{} None{} +n:
      Pd.mn.no(Sigma<&2, &2, Nat, k => K.P2({False{} == False{} : Bool}, K.P2({None{} == Some{k} : Maybe<&2, Nat>}, {1n+k == n : Nat}))>, n, e)
    case True{} Some{+j} +n:
      Pd.mn.no(Sigma<&2, &2, Nat, k => K.P2({True{} == False{} : Bool}, K.P2({Some{j} == Some{k} : Maybe<&2, Nat>}, {1n+k == n : Nat}))>, n, e)
    case True{} None{} +n:
      Pd.mn.no(Sigma<&2, &2, Nat, k => K.P2({True{} == False{} : Bool}, K.P2({None{} == Some{k} : Maybe<&2, Nat>}, {1n+k == n : Nat}))>, n, e)

def fl.end(ok: Bool, n: Nat, e: {Nv.Mat.fields.end(ok) == Some{n} : Maybe<&2, Nat>}) -> K.P2({ok == True{} : Bool}, {0n == n : Nat}):
  match ok n:
    case True{} +n:
      ({==}, Equal.cong(Maybe<&2, Nat>, Nat, Kj.mget, Some{0n}, Some{n}, e))
    case False{} +n:
      Pd.mn.no(K.P2({False{} == True{} : Bool}, {0n == n : Nat}), n, e)

def fl.mat(m: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, n: Nat, e: {Nv.Mat.fields(Bk.Term.Mat{k, h, m}) == Some{n} : Maybe<&2, Nat>}) ->
  K.P2({Bk.Term.Efq{} == m : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})):
  match m n:
    case Bk.Term.Efq{} n:
      ({==}, fl.end(Sd.Name.is_eq(k, Cd.Name.unit()), n, e))
    case Bk.Term.Var{z0} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Var{z0} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Ref{z0} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Ref{z0} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Ann{z0, z1} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Ann{z0, z1} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Let{z0, z1, z2} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Typ{z0} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Typ{z0} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Min{z0, z1} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Min{z0, z1} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.All{z0, z1, z2} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.All{z0, z1, z2} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Lam{z0, z1} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Lam{z0, z1} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.App{z0, z1, z2} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.App{z0, z1, z2} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Sig{z0, z1, z2} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Tup{z0, z1, z2} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Prj{z0} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Prj{z0} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Enu{z0} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Enu{z0} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Lab{z0} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Lab{z0} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Mat{z0, z1, z2} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Eql{z0, z1, z2} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Rfl{} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Rfl{} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)
    case Bk.Term.Rwt{z0, z1, z2} +n:
      Pd.mn.no(K.P2({Bk.Term.Efq{} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})), n, e)

def fc.none(d: Bool, -a: Cd.Val, m: Maybe<&2, Cd.Val>, hd: {d == False{} : Bool}, e: {Cd.Val.fields.con(d, a, m) == None{} : Maybe<&2, Cd.Val>}) -> {m == None{} : Maybe<&2, Cd.Val>}:
  match d m:
    case False{} Some{+x}:
      K.ft({Some{x} == None{} : Maybe<&2, Cd.Val>}, Equal.cong(Maybe<&2, Cd.Val>, Bool, mo.is, Some{Cd.Val.con{a, x}}, None{}, e))
    case False{} None{}:
      {==}
    case True{} _:
      K.ft({m == None{} : Maybe<&2, Cd.Val>}, hd)

def fe.none(ok: Bool, e: {Cd.Val.fields.end(ok) == None{} : Maybe<&2, Cd.Val>}) -> {ok == False{} : Bool}:
  match ok:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.cong(Maybe<&2, Cd.Val>, Bool, mo.is, Some{Cd.Val.nil{}}, None{}, e))
    case False{}:
      {==}

def fld.dead(r: Bk.Quan, q: Bk.Quan, -d: Bool, hq: {Cd.Quan.is_dead(q) == False{} : Bool}, h: {Cd.Quan.is_dead(El.Quan.fld(r, q)) == d : Bool}) -> {Cd.Quan.is_dead(r) == d : Bool}:
  Equal.trans(Bool, Cd.Quan.is_dead(r), Cd.Quan.is_dead(El.Quan.fld(r, q)), d, Pd.dead.fld(r, q, hq), h)

def bind.dead(p: Bk.Quan, q: Bk.Quan, -x: Bk.Term, h: {El.Quan.binds(p, q, x) == True{} : Bool}, hp: {Cd.Quan.is_dead(p) == False{} : Bool}) -> {Cd.Quan.is_dead(q) == False{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} _:
      K.ft({Cd.Quan.is_dead(q) == False{} : Bool}, hp)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Cd.Quan.is_dead(Bk.Quan.Q0{}) == False{} : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Cd.Quan.is_dead(Bk.Quan.Q0{}) == False{} : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

# what the walk of the case h does with x, when x is not its n fields
def NF(tree: Bool, -ds: List<&2, Bk.Def>, -h: Bk.Term, -e: List<&2, Bk.Term>, -q: Bk.Quan, -x: Bk.Term, -ys: List<&2, El.Arg>) -> Data:
  Ev.EN(tree, ds, El.Term.spine(Con{El.Arg{q, x}, ys}, El.Term.subst(h, e, 0n)), W.WP(h, e, Con{El.Arg{q, x}, ys}))

def en.es(+tree: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -R: W.WR, -t2: Bk.Term, -R2: W.WR, l: Ev.ES(tree, ds, t, R, t2, R2), e: Ev.EN(tree, ds, t2, R2)) -> Ev.EN(tree, ds, t, R):
  Kt.en.map(tree, ds, t, 0n, R, t2, 0n, R2, Kt.lk.es(tree, ds, t, 0n, R, t2, 0n, R2, l), e)

def LT(tree: Bool, -ds: List<&2, Bk.Def>, -p: Bk.Quan, -b: Bk.Term, -e: List<&2, Bk.Term>, -q: Bk.Quan, -x: Bk.Term, -ys: List<&2, El.Arg>) -> Data:
  NF(tree, ds, Bk.Term.Lam{p, b}, e, q, x, ys)

# the Lam of a field, when the rest is not the fields
def nf.lam(bd: Bool, +tree: Bool, +ds: List<&2, Bk.Def>, +p: Bk.Quan, +b: Bk.Term, +e: List<&2, Bk.Term>, +q1: Bk.Quan, +x: Bk.Term, +ys: List<&2, El.Arg>,
  +hv: Ev.Vx(tree, ds, q1, x), eb: {El.Quan.binds(p, q1, x) == bd : Bool}, f: @h: {bd == True{} : Bool} -> Ev.EN(tree, ds, El.Term.spine(ys, El.Term.subst(b, Con{x, e}, 0n)), W.WP(b, Con{x, e}, ys))) ->
  LT(tree, ds, p, b, e, q1, x, ys):
  match bd:
    case False{}:
      Ev.lam.no(tree, ds, p, b, e, q1, x, ys, eb, hv)
    case True{}:
      en.es(tree, ds, El.Term.spine(Con{El.Arg{q1, x}, ys}, El.Term.subst(Bk.Term.Lam{p, b}, e, 0n)), W.WP(Bk.Term.Lam{p, b}, e, Con{El.Arg{q1, x}, ys}),
        El.Term.spine(ys, El.Term.subst(b, Con{x, e}, 0n)), W.WP(b, Con{x, e}, ys), Ev.lam.ok(tree, ds, p, b, e, q1, x, ys, eb, hv), f({==}))

def nf.ok2(+tree: Bool, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +c: Gh.G, -ds: List<&2, Bk.Def>, +h: Pd.XOk(Pd.flat(Pd.Pn.two{t, q, r, a, c, Nil{}}), tree, ds)) ->
  K.P2(Pd.IOk(tree, t, El.Quan.fld(r, q), a, ds), Pd.IOk(tree, t, q, c, ds)):
  (+h1, +h2, _) = h
  (h1, h2)

# the components of a live pair
def nf.ok(+tree: Bool, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +c: Gh.G, -ds: List<&2, Bk.Def>, +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, h: Pd.IOk(tree, t, q, Gh.G.tup{r, a, c}, ds)) ->
  K.P2(Pd.IOk(tree, t, El.Quan.fld(r, q), a, ds), Pd.IOk(tree, t, q, c, ds)):
  nf.ok2(tree, t, q, r, a, c, ds, Pd.flat.ok(Pd.Pn.two{t, q, r, a, c, Nil{}}, Nil{}, tree, ds, (hq, Kt.iok.q1(tree, t, q, Gh.G.tup{r, a, c}, ds, hq, h), {==}), {==}))

def nf.prj.tup(+sg: Nm.Trie<Nv.Sig>, +tree: Bool, +ds: List<&2, Bk.Def>, +p: Bk.Quan, +b: Bk.Term, +e: List<&2, Bk.Term>, +t: Bool, +q: Bk.Quan, +r: Bk.Quan, +a: Gh.G, +c: Gh.G, +ys: List<&2, El.Arg>, -n: Nat, k: Nat,
  +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hx: Pd.IOk(tree, t, q, Gh.G.tup{r, a, c}, ds), +hp: {Cd.Quan.is_dead(p) == False{} : Bool}, hn: {1n+k == n : Nat}, +ef: {Cd.Val.fields(n, Gh.val(sg, Gh.G.tup{r, a, c})) == None{} : Maybe<&2, Cd.Val>},
  f: @+hi: Pd.IOk(tree, t, q, c, ds) -> @h: {Cd.Val.fields(k, Gh.val(sg, c)) == None{} : Maybe<&2, Cd.Val>} -> NF(tree, ds, b, Con{Gh.tm(a), e}, q, Gh.tm(c), ys)) ->
  NF(tree, ds, Bk.Term.Prj{Bk.Term.Lam{p, b}}, e, q, Bk.Term.Tup{r, Gh.tm(a), Gh.tm(c)}, ys):
  +q1 = El.Quan.fld(r, q)
  +x = {Bk.Term.Tup{r, Gh.tm(a), Gh.tm(c)} : Bk.Term}
  +zs = {Con{El.Arg{q, Gh.tm(c)}, ys} : List<&2, El.Arg>}
  +l = {Bk.Term.Lam{p, b} : Bk.Term}
  +hz = nf.ok(tree, t, q, r, a, c, ds, hq, hx)
  en.es(tree, ds, El.Term.spine(Con{El.Arg{q, x}, ys}, El.Term.subst(Bk.Term.Prj{l}, e, 0n)), W.WP(Bk.Term.Prj{l}, e, Con{El.Arg{q, x}, ys}),
    El.Term.spine(Con{El.Arg{q1, Gh.tm(a)}, zs}, El.Term.subst(l, e, 0n)), W.WP(l, e, Con{El.Arg{q1, Gh.tm(a)}, zs}),
    Ev.prj.ok(tree, ds, l, e, q, r, Gh.tm(a), Gh.tm(c), ys, Pd.live.of(q, hq), Kt.vx.of(tree, t, q, Gh.G.tup{r, a, c}, ds, hx)),
    nf.lam(El.Quan.binds(p, q1, Gh.tm(a)), tree, ds, p, b, e, q1, Gh.tm(a), zs, Kt.vx.of(tree, t, q1, a, ds, K.p2.fst(Pd.IOk(tree, t, q1, a, ds), Pd.IOk(tree, t, q, c, ds), hz)), {==},
      h => f(K.p2.snd(Pd.IOk(tree, t, q1, a, ds), Pd.IOk(tree, t, q, c, ds), hz),
        fc.none(Cd.Quan.is_dead(r), Gh.val(sg, a), Cd.Val.fields(k, Gh.val(sg, c)), fld.dead(r, q, False{}, hq, bind.dead(p, q1, Gh.tm(a), h, hp)),
          (%Equal.sym(Nat, 1n+k, n, hn) : {Cd.Val.fields(_, Gh.val(sg, Gh.G.tup{r, a, c})) == None{} : Maybe<&2, Cd.Val>}; ef : {Cd.Val.fields(n, Gh.val(sg, Gh.G.tup{r, a, c})) == None{} : Maybe<&2, Cd.Val>})))))

def nf.prj(+sg: Nm.Trie<Nv.Sig>, +tree: Bool, +ds: List<&2, Bk.Def>, +p: Bk.Quan, +b: Bk.Term, +e: List<&2, Bk.Term>, +t: Bool, +q: Bk.Quan, +x: Gh.G, +ys: List<&2, El.Arg>, -n: Nat, k: Nat, v: G2.TV<sg, x>,
  +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hx: Pd.IOk(tree, t, q, x, ds), +hp: {Cd.Quan.is_dead(p) == False{} : Bool}, hn: {1n+k == n : Nat}, +ef: {Cd.Val.fields(n, Gh.val(sg, x)) == None{} : Maybe<&2, Cd.Val>},
  f: @+a: Gh.G -> @+c: Gh.G -> @+hi: Pd.IOk(tree, t, q, c, ds) -> @h: {Cd.Val.fields(k, Gh.val(sg, c)) == None{} : Maybe<&2, Cd.Val>} -> NF(tree, ds, b, Con{Gh.tm(a), e}, q, Gh.tm(c), ys)) ->
  NF(tree, ds, Bk.Term.Prj{Bk.Term.Lam{p, b}}, e, q, Gh.tm(x), ys):
  match v:
    case G2.TV.no{+ht, _}:
      Ev.prj.no(tree, ds, Bk.Term.Lam{p, b}, e, q, Gh.tm(x), ys, Kj.and.no(El.Quan.live(q), G2.isT(Gh.tm(x)), El.Quan.live(q), ht, {==}), Kt.vx.of(tree, t, q, x, ds, hx))
    case G2.TV.tup{+r, +a, +c, +g}:
      %g : NF(tree, ds, Bk.Term.Prj{Bk.Term.Lam{p, b}}, e, q, Gh.tm(_), ys)
      nf.prj.tup(sg, tree, ds, p, b, e, t, q, r, a, c, ys, n, k, hq, (%Equal.sym(Gh.G, Gh.G.tup{r, a, c}, x, g) : Pd.IOk(tree, t, q, _, ds); hx : Pd.IOk(tree, t, q, x, ds)), hp, hn,
        (%Equal.sym(Gh.G, Gh.G.tup{r, a, c}, x, g) : {Cd.Val.fields(n, Gh.val(sg, _)) == None{} : Maybe<&2, Cd.Val>}; ef : {Cd.Val.fields(n, Gh.val(sg, x)) == None{} : Maybe<&2, Cd.Val>}),
        f(a, c))
