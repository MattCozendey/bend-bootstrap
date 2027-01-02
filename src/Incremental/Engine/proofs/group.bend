# The engine: a group of defs that names no others
# ================================================
#
# ks are the names of the group. Whatever an object of one of its defs comes from has a name
# in ks: the names in the term (Closed), those that its scope looks at (scoped.sub), and those
# that say whether it is a primitive (prims.sub).

import Base
import ../../../Book/Same/impl.bend as Smi
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Prims/impl.bend as Pm
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Face/impl.bend as Fc
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/scope_run.bend as Srn
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ./sets.bend as St
import ./picks.bend as Pk
import ../../../Compiler/Prims/proofs/rn_name.bend as Rn
import ../../../Compiler/Prims/proofs/rn_term.bend as Rt

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# Names of a group
# ----------------

# none of the names ks is in cs
def Far(ks: Names(), +cs: Names()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      K.P2(St.Out(cs, k), Far(rest, cs))

def far.if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +cs: Names(), +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool}, a: St.Out(cs, j), next: St.In(rest, k) -> St.Out(cs, k)) -> St.Out(cs, k):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : St.Out(cs, _)
      a
    case False{}:
      next(i)

def far.at(ks: Names(), +cs: Names(), +k: List<&2, Word(8n)>, f: Far(ks, cs), i: St.In(ks, k)) -> St.Out(cs, k):
  match ks:
    case Nil{}:
      K.ff(St.Out(cs, k), i)
    case Con{+j, +rest}:
      (a, r) = f
      far.if(Sd.Name.is_eq(j, k), j, rest, cs, k, {==}, i, a, x => far.at(rest, cs, k, r, x))

def sub.if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +ks: Names(), +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool}, a: St.In(ks, j), next: St.In(rest, k) -> St.In(ks, k)) -> St.In(ks, k):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : St.In(ks, _)
      a
    case False{}:
      next(i)

def sub.at(js: Names(), +ks: Names(), +k: List<&2, Word(8n)>, s: St.Sub(js, ks), i: St.In(js, k)) -> St.In(ks, k):
  match js:
    case Nil{}:
      K.ff(St.In(ks, k), i)
    case Con{+j, +rest}:
      (a, r) = s
      sub.if(Sd.Name.is_eq(j, k), j, rest, ks, k, {==}, i, a, x => sub.at(rest, ks, k, r, x))

def out.has(+cs: Eg.Picked, +k: List<&2, Word(8n)>, g: St.Good(cs), o: St.Out(Eg.Picked.names(cs), k)) -> {Eg.Picked.has(cs, k) == False{} : Bool}:
  Equal.trans(Bool, Eg.Picked.has(cs, k), Eg.Names.has(Eg.Picked.names(cs), k), False{}, St.picked.has(cs, k, g), o)

# FACT: a set that has no name of the group misses all names xs of the group
def misses.far(xs: Names(), +cs: Eg.Picked, +ks: Names(), +g: St.Good(cs), s: St.Sub(xs, ks), +f: Far(ks, Eg.Picked.names(cs))) -> {Eg.Picked.misses(xs, cs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      (a, r) = s
      %Equal.sym(Bool, Eg.Picked.has(cs, x), False{}, out.has(cs, x, g, far.at(ks, Eg.Picked.names(cs), x, f, a))) : {Bool.and(Bool.not(_), Eg.Picked.misses(rest, cs)) == True{} : Bool}
      misses.far(rest, cs, ks, g, r, f)

# Terms
# -----

# the parts of the term t that run name only names in ks
def Refs(t: Bk.Term, +ks: Names()) -> Data:
  match t:
    case Bk.Term.Ref{+k}:
      St.In(ks, k)
    case Bk.Term.Ann{x, _}:
      Refs(x, ks)
    case Bk.Term.Let{_, v, f}:
      K.P2(Refs(v, ks), Refs(f, ks))
    case Bk.Term.Min{a, b}:
      K.P2(Refs(a, ks), Refs(b, ks))
    case Bk.Term.Lam{_, f}:
      Refs(f, ks)
    case Bk.Term.App{_, f, x}:
      K.P2(Refs(f, ks), Refs(x, ks))
    case Bk.Term.Tup{_, a, b}:
      K.P2(Refs(a, ks), Refs(b, ks))
    case Bk.Term.Prj{h}:
      Refs(h, ks)
    case Bk.Term.Mat{_, h, m}:
      K.P2(Refs(h, ks), Refs(m, ks))
    case Bk.Term.Rwt{e, _, f}:
      K.P2(Refs(e, ks), Refs(f, ks))
    case _:
      Unit

def both(-A: Data, -B: Data, -C: Data, p: K.P2(A, K.P2(B, C))) -> K.P2(K.P2(A, B), C):
  (a, q) = p
  (b, c) = q
  Tuple{Tuple{a, b}, c}

def then(-A: Data, -B: Data, -C: Data, p: K.P2(A, B), f: B -> C) -> K.P2(A, C):
  (a, b) = p
  Tuple{a, f(b)}

# FACT: when all names in t, and then ms, are in ks
def refs.of(t: Bk.Term, +ms: Names(), +ks: Names(), s: St.Sub(Bd.Term.names(t, ms), ks)) -> K.P2(Refs(t, ks), St.Sub(ms, ks)):
  match t:
    case Bk.Term.Ref{_}:
      s
    case Bk.Term.Ann{+a, _}:
      refs.of(a, ms, ks, s)
    case Bk.Term.Lam{_, +a}:
      refs.of(a, ms, ks, s)
    case Bk.Term.Prj{+a}:
      refs.of(a, ms, ks, s)
    case Bk.Term.Let{_, +a, +b}:
      both(Refs(a, ks), Refs(b, ks), St.Sub(ms, ks), then(Refs(a, ks), St.Sub(Bd.Term.names(b, ms), ks), K.P2(Refs(b, ks), St.Sub(ms, ks)), refs.of(a, Bd.Term.names(b, ms), ks, s), x => refs.of(b, ms, ks, x)))
    case Bk.Term.Min{+a, +b}:
      both(Refs(a, ks), Refs(b, ks), St.Sub(ms, ks), then(Refs(a, ks), St.Sub(Bd.Term.names(b, ms), ks), K.P2(Refs(b, ks), St.Sub(ms, ks)), refs.of(a, Bd.Term.names(b, ms), ks, s), x => refs.of(b, ms, ks, x)))
    case Bk.Term.Tup{_, +a, +b}:
      both(Refs(a, ks), Refs(b, ks), St.Sub(ms, ks), then(Refs(a, ks), St.Sub(Bd.Term.names(b, ms), ks), K.P2(Refs(b, ks), St.Sub(ms, ks)), refs.of(a, Bd.Term.names(b, ms), ks, s), x => refs.of(b, ms, ks, x)))
    case Bk.Term.Mat{_, +a, +b}:
      both(Refs(a, ks), Refs(b, ks), St.Sub(ms, ks), then(Refs(a, ks), St.Sub(Bd.Term.names(b, ms), ks), K.P2(Refs(b, ks), St.Sub(ms, ks)), refs.of(a, Bd.Term.names(b, ms), ks, s), x => refs.of(b, ms, ks, x)))
    case Bk.Term.Rwt{+a, _, +b}:
      both(Refs(a, ks), Refs(b, ks), St.Sub(ms, ks), then(Refs(a, ks), St.Sub(Bd.Term.names(b, ms), ks), K.P2(Refs(b, ks), St.Sub(ms, ks)), refs.of(a, Bd.Term.names(b, ms), ks, s), x => refs.of(b, ms, ks, x)))
    case Bk.Term.App{_, +a, +b}:
      both(Refs(a, ks), Refs(b, ks), St.Sub(ms, ks), then(Refs(a, ks), St.Sub(Bd.Term.names(b, ms), ks), K.P2(Refs(b, ks), St.Sub(ms, ks)), refs.of(a, Bd.Term.names(b, ms), ks, s), x => refs.of(b, ms, ks, x)))
    case Bk.Term.Var{_}:
      Tuple{Unit{}, s}
    case Bk.Term.Typ{_}:
      Tuple{Unit{}, s}
    case Bk.Term.All{_, _, _}:
      Tuple{Unit{}, s}
    case Bk.Term.Sig{_, _, _}:
      Tuple{Unit{}, s}
    case Bk.Term.Enu{_}:
      Tuple{Unit{}, s}
    case Bk.Term.Lab{_}:
      Tuple{Unit{}, s}
    case Bk.Term.Efq{}:
      Tuple{Unit{}, s}
    case Bk.Term.Eql{_, _, _}:
      Tuple{Unit{}, s}
    case Bk.Term.Rfl{}:
      Tuple{Unit{}, s}

# FACT: the names that the search for primitives takes from t
def prims.term(t: Bk.Term, +ns: Names(), +ks: Names(), r: Refs(t, ks), s: St.Sub(ns, ks)) -> St.Sub(Pm.Term.names(t, ns), ks):
  match t:
    case Bk.Term.Ref{_}:
      Tuple{r, s}
    case Bk.Term.Ann{+a, _}:
      prims.term(a, ns, ks, r, s)
    case Bk.Term.Lam{_, +a}:
      prims.term(a, ns, ks, r, s)
    case Bk.Term.Prj{+a}:
      prims.term(a, ns, ks, r, s)
    case Bk.Term.Let{_, +a, +b}:
      (x, y) = r
      prims.term(a, Pm.Term.names(b, ns), ks, x, prims.term(b, ns, ks, y, s))
    case Bk.Term.Min{+a, +b}:
      (x, y) = r
      prims.term(a, Pm.Term.names(b, ns), ks, x, prims.term(b, ns, ks, y, s))
    case Bk.Term.Tup{_, +a, +b}:
      (x, y) = r
      prims.term(a, Pm.Term.names(b, ns), ks, x, prims.term(b, ns, ks, y, s))
    case Bk.Term.Mat{_, +a, +b}:
      (x, y) = r
      prims.term(a, Pm.Term.names(b, ns), ks, x, prims.term(b, ns, ks, y, s))
    case Bk.Term.Rwt{+a, _, +b}:
      (x, y) = r
      prims.term(a, Pm.Term.names(b, ns), ks, x, prims.term(b, ns, ks, y, s))
    case Bk.Term.App{Bk.Quan.Q0{}, +a, _}:
      (x, _) = r
      prims.term(a, ns, ks, x, s)
    case Bk.Term.App{Bk.Quan.Q1{}, +a, +b}:
      (x, y) = r
      prims.term(a, Pm.Term.names(b, ns), ks, x, prims.term(b, ns, ks, y, s))
    case Bk.Term.App{Bk.Quan.Q2{}, +a, +b}:
      (x, y) = r
      prims.term(a, Pm.Term.names(b, ns), ks, x, prims.term(b, ns, ks, y, s))
    case Bk.Term.Var{_}:
      s
    case Bk.Term.Typ{_}:
      s
    case Bk.Term.All{_, _, _}:
      s
    case Bk.Term.Sig{_, _, _}:
      s
    case Bk.Term.Enu{_}:
      s
    case Bk.Term.Lab{_}:
      s
    case Bk.Term.Efq{}:
      s
    case Bk.Term.Eql{_, _, _}:
      s
    case Bk.Term.Rfl{}:
      s

def refs.def(d: Maybe<&2, Bk.Def>, +ks: Names()) -> Data:
  match d:
    case Some{Bk.Def{_, _, v, _}}:
      Refs(v, ks)
    case None{}:
      Unit

def refs.names(d: Maybe<&2, Bk.Def>, +ks: Names(), s: St.Sub(Eg.Def.names(d), ks)) -> refs.def(d, ks):
  match d:
    case Some{Bk.Def{_, _, +v, _}}:
      K.p2.fst(Refs(v, ks), Unit, refs.of(v, Nil{}, ks, s))
    case None{}:
      Unit{}

# Primitives
# ----------

def add.sub.if(b: Bool, +m: List<&2, Word(8n)>, +rest: Names(), +more: Names(), +ks: Names(), i: St.In(ks, m), s: St.Sub(rest, ks), t: St.Sub(more, ks)) -> St.Sub(Pm.Names.add.if(b, m, rest, u => more), ks):
  match b:
    case True{}:
      Tuple{i, s}
    case False{}:
      Tuple{i, t}

def add.sub(ms: Names(), +n: List<&2, Word(8n)>, +ks: Names(), s: St.Sub(ms, ks), +i: St.In(ks, n)) -> St.Sub(Pm.Names.add(ms, n), ks):
  match ms:
    case Nil{}:
      Tuple{i, Unit{}}
    case Con{+m, +rest}:
      (a, +r) = s
      add.sub.if(Sd.Name.is_eq(m, n), m, rest, Pm.Names.add(rest, n), ks, a, r, add.sub(rest, n, ks, r, i))

def join.sub(ns: Names(), +ms: Names(), +ks: Names(), s: St.Sub(ns, ks), t: St.Sub(ms, ks)) -> St.Sub(Pm.Names.join(ns, ms), ks):
  match ns:
    case Nil{}:
      t
    case Con{+n, +rest}:
      (a, r) = s
      join.sub(rest, Pm.Names.add(ms, n), ks, r, add.sub(ms, n, ks, t, a))

# the defs that the fit f calls are in ks
def Fits(f: Maybe<&2, Pm.Fit>, +ks: Names()) -> Data:
  match f:
    case Some{Pm.Fit{_, _, cs}}:
      St.Sub(cs, ks)
    case None{}:
      Unit

def fit.if(ok: Bool, +p: Pm.Prim, +us: List<&2, Pm.Prim>, ns: Names(), +ks: Names(), s: St.Sub(ns, ks)) -> Fits(Pm.Fit.if(ok, p, us, ns), ks):
  match ok ns:
    case True{} Con{_, _}:
      (_, r) = s
      r
    case True{} Nil{}:
      Unit{}
    case False{} Nil{}:
      Unit{}
    case False{} Con{_, _}:
      Unit{}

def row.fit(r: Pm.Row, +p: Pm.Prim, +ns: Names(), +b: Bk.Term, +ks: Names(), s: St.Sub(ns, ks)) -> Fits(Pm.Row.fit(r, p, ns, b), ks):
  match r:
    case Pm.Row{+us, +v}:
      fit.if(Smi.Term.same(b, Pm.Pat.term(v, ns, Pg.Program.name.unit())), p, us, ns, ks, s)

# Through a swap
# --------------

def has.ren(+r: Pm.Ren, +ok: Rn.Ok(r), ks: Names(), +x: List<&2, Word(8n)>) -> {Eg.Names.has(Pm.Ren.names(r, ks), Pm.Ren.name(r, x)) == Eg.Names.has(ks, x) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, j), Pm.Ren.name(r, x)), Sd.Name.is_eq(j, x), Rn.inj(r, ok, j, x)) : {Bool.or(_, Eg.Names.has(Pm.Ren.names(r, rest), Pm.Ren.name(r, x))) == Eg.Names.has(Con{j, rest}, x) : Bool}
      %Equal.sym(Bool, Eg.Names.has(Pm.Ren.names(r, rest), Pm.Ren.name(r, x)), Eg.Names.has(rest, x), has.ren(r, ok, rest, x)) : {Bool.or(Sd.Name.is_eq(j, x), _) == Eg.Names.has(Con{j, rest}, x) : Bool}
      {==}

def in.ren(+r: Pm.Ren, +ok: Rn.Ok(r), +ks: Names(), +x: List<&2, Word(8n)>, h: St.In(ks, x)) -> St.In(Pm.Ren.names(r, ks), Pm.Ren.name(r, x)):
  Equal.trans(Bool, Eg.Names.has(Pm.Ren.names(r, ks), Pm.Ren.name(r, x)), Eg.Names.has(ks, x), True{}, has.ren(r, ok, ks, x), h)

def sub.ren(+r: Pm.Ren, +ok: Rn.Ok(r), xs: Names(), +ks: Names(), h: St.Sub(xs, ks)) -> St.Sub(Pm.Ren.names(r, xs), Pm.Ren.names(r, ks)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, t) = h
      Tuple{in.ren(r, ok, ks, x, a), sub.ren(r, ok, rest, ks, t)}

def when.fits(b: Bool, +r: Pm.Ren, +e: {Pm.Ren.ok(r) == b : Bool}, -q: Pm.Prim, -us: List<&2, Pm.Prim>, +cs: Names(), +ks: Names(), hm: Rn.Ok(r) -> St.Sub(cs, Pm.Ren.names(r, ks))) ->
  Fits(Pm.Fit.when(b, Pm.Fit{q, us, Pm.Ren.names(r, cs)}), ks):
  match b:
    case True{}:
      %Rn.names.inv(r, e, ks) : St.Sub(Pm.Ren.names(r, cs), _)
      sub.ren(r, e, cs, Pm.Ren.names(r, ks), hm(e))
    case False{}:
      Unit{}

def back.fits(+r: Pm.Ren, m: Maybe<&2, Pm.Fit>, +ks: Names(), hm: Rn.Ok(r) -> Fits(m, Pm.Ren.names(r, ks))) -> Fits(Pm.Fit.back(r, m), ks):
  match m:
    case None{}:
      Unit{}
    case Some{Pm.Fit{+q, +us, +cs}}:
      when.fits(Pm.Ren.ok(r), r, {==}, q, us, cs, ks, hm)

def guess.fit(+px: List<&2, Word(8n)>, g: Maybe<&2, Pm.Prim>, +k: List<&2, Word(8n)>, +b: Bk.Term, +ks: Names(), +i: St.In(ks, k), r: Refs(b, ks)) -> Fits(Pm.Guess.fit(px, g, k, b), ks):
  match g:
    case Some{+p}:
      +r0 = Pm.Px.ren(px)
      +v = Pm.Term.ren(r0, b)
      +ns = Pm.Names.join(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r0, k)])
      +sb = prims.term(b, Nil{}, ks, r, Unit{})
      back.fits(r0, Pm.Row.fit(Pm.Prim.row(p), p, ns, v), ks, +ok =>
        row.fit(Pm.Prim.row(p), p, ns, v, Pm.Ren.names(r0, ks),
          join.sub(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r0, k)], Pm.Ren.names(r0, ks),
            (%Equal.sym(Names(), Pm.Term.names(v, Nil{}), Pm.Ren.names(r0, Pm.Term.names(b, Nil{})), Rt.names(r0, b, Nil{})) : St.Sub(_, Pm.Ren.names(r0, ks));
              sub.ren(r0, ok, Pm.Term.names(b, Nil{}), ks, sb)),
            Tuple{in.ren(r0, ok, ks, k, i), Unit{}})))
    case None{}:
      Unit{}

# FACT: a def that fits a primitive calls only defs of the group
def def.fit(+px: List<&2, Word(8n)>, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +ks: Names(), +i: St.In(ks, k), r: refs.def(d, ks)) -> Fits(Pm.Def.fit(px, d, k), ks):
  match d:
    case Some{Bk.Def{_, _, +b, _}}:
      guess.fit(px, Pm.Prim.guess(Pm.Prim.named(Pm.Px.strip(px, k)), b), k, b, ks, i, r)
    case None{}:
      Unit{}

# each of the defs js of t names only names in ks
def Closed(js: Names(), +ks: Names(), +t: Nm.Trie<Bk.Def>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2(St.Sub(Eg.Def.names(Nm.Trie.get(Bk.Def, j, t)), ks), Closed(rest, ks, t))

def closed.if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +ks: Names(), +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool}, a: St.Sub(Eg.Def.names(Nm.Trie.get(Bk.Def, j, t)), ks),
  next: St.In(rest, k) -> St.Sub(Eg.Def.names(Nm.Trie.get(Bk.Def, k, t)), ks)) -> St.Sub(Eg.Def.names(Nm.Trie.get(Bk.Def, k, t)), ks):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : St.Sub(Eg.Def.names(Nm.Trie.get(Bk.Def, _, t)), ks)
      a
    case False{}:
      next(i)

def closed.at(js: Names(), +ks: Names(), +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, c: Closed(js, ks, t), i: St.In(js, k)) -> St.Sub(Eg.Def.names(Nm.Trie.get(Bk.Def, k, t)), ks):
  match js:
    case Nil{}:
      K.ff(St.Sub(Eg.Def.names(Nm.Trie.get(Bk.Def, k, t)), ks), i)
    case Con{+j, +rest}:
      (a, r) = c
      closed.if(Sd.Name.is_eq(j, k), j, rest, ks, t, k, {==}, i, a, x => closed.at(rest, ks, t, k, r, x))

def fit.names(f: Maybe<&2, Pm.Fit>, +js: Names(), +ks: Names(), -px: List<&2, Word(8n)>, -m: Nat, -t: Nm.Trie<Bk.Def>, s: Fits(f, ks), u: St.Sub(js, ks), go: @+cs: Names() -> St.Sub(cs, ks) -> St.Sub(js, ks) -> St.Sub(Eg.Prims.under(px, m, t, cs, js), ks)) ->
  St.Sub(Eg.Fit.names(f, js, ds => xs => Eg.Prims.under(px, m, t, ds, xs)), ks):
  match f:
    case Some{Pm.Fit{_, _, +cs}}:
      go(cs, s, u)
    case None{}:
      u

# FACT: what says whether a def of the group is a primitive has names of the group
def under.sub(+px: List<&2, Word(8n)>, n: Nat, +t: Nm.Trie<Bk.Def>, cs: Names(), +js: Names(), +ks: Names(), +c: Closed(ks, ks, t), s: St.Sub(cs, ks), u: St.Sub(js, ks)) -> St.Sub(Eg.Prims.under(px, n, t, cs, js), ks):
  match n cs:
    case 0n Nil{}:
      u
    case 0n Con{_, _}:
      u
    case 1n++m Nil{}:
      u
    case 1n++m Con{+x, +rest}:
      (+a, r) = s
      +d = Nm.Trie.get(Bk.Def, x, t)
      Tuple{a, fit.names(Pm.Def.fit(px, d, x), Eg.Prims.under(px, 1n+m, t, rest, js), ks, px, m, t, def.fit(px, d, x, ks, a, refs.names(d, ks, closed.at(ks, ks, t, x, c, a))), under.sub(px, 1n+m, t, rest, js, ks, c, r, u), +ds => p => q => under.sub(px, m, t, ds, Eg.Prims.under(px, 1n+m, t, rest, js), ks, c, p, q))}

def prims.sub(+t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +ks: Names(), +c: Closed(ks, ks, t), i: St.In(ks, k)) -> St.Sub(Eg.Prims.names(t, k), ks):
  under.sub(Pm.Px.of(k), 1n+Pm.Prims.depth(), t, [k], Nil{}, ks, c, Tuple{i, Unit{}}, Unit{})

# Scopes
# ------

def sub.app(as: Names(), +bs: Names(), +ks: Names(), s: St.Sub(as, ks), t: St.Sub(bs, ks)) -> St.Sub(List.append(&2, List<&2, Word(8n)>, as, bs), ks):
  match as:
    case Nil{}:
      t
    case Con{+a, +rest}:
      (x, r) = s
      Tuple{x, sub.app(rest, bs, ks, r, t)}

def Lists(ls: List<&2, Names()>, +ks: Names()) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{l, rest}:
      K.P2(St.Sub(l, ks), Lists(rest, ks))

def queue.sub(ls: List<&2, Names()>, +js: Names(), +ks: Names(), s: Lists(ls, ks), t: St.Sub(js, ks)) -> St.Sub(Bd.Names.queue(ls, js), ks):
  match ls:
    case Nil{}:
      t
    case Con{+l, +rest}:
      (x, r) = s
      queue.sub(rest, List.append(&2, List<&2, Word(8n)>, l, js), ks, r, sub.app(l, js, ks, x, t))

# all that the scope r looked at, or has to look at, is in ks
def Within(r: Bd.Scope, +ks: Names()) -> Data:
  match r:
    case Bd.Scope{_, js, more}:
      K.P2(St.Sub(js, ks), Lists(more, ks))

def Iface.names(i: Maybe<&2, Bd.Iface>) -> Names():
  match i:
    case Some{Bd.Iface{_, js}}:
      js
    case None{}:
      Nil{}

def scope.add(i: Maybe<&2, Bd.Iface>, +k: List<&2, Word(8n)>, r: Bd.Scope, +ks: Names(), a: St.In(ks, k), s: St.Sub(Iface.names(i), ks), w: Within(r, ks)) -> Within(Bd.Scope.add(k, i, r), ks):
  match i r:
    case Some{Bd.Iface{_, _}} Bd.Scope{_, _, _}:
      (x, y) = w
      Tuple{Tuple{a, x}, Tuple{s, y}}
    case None{} Bd.Scope{_, _, _}:
      (x, y) = w
      Tuple{Tuple{a, x}, y}

def scope.look(b: Bool, +k: List<&2, Word(8n)>, +ifs: Nm.Trie<Bd.Iface>, +r: Bd.Scope, +ks: Names(), a: St.In(ks, k), s: St.Sub(Iface.names(Nm.Trie.get(Bd.Iface, k, ifs)), ks), w: Within(r, ks)) -> Within(Bd.Scope.look(b, k, ifs, r), ks):
  match b:
    case True{}:
      w
    case False{}:
      scope.add(Nm.Trie.get(Bd.Iface, k, ifs), k, r, ks, a, s, w)

# what the group says of each of the defs js to the ones that name it has names in ks
def Known(js: Names(), +ks: Names(), +ifs: Nm.Trie<Bd.Iface>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2(St.Sub(Iface.names(Nm.Trie.get(Bd.Iface, j, ifs)), ks), Known(rest, ks, ifs))

def known.if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +ks: Names(), +ifs: Nm.Trie<Bd.Iface>, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool}, a: St.Sub(Iface.names(Nm.Trie.get(Bd.Iface, j, ifs)), ks),
  next: St.In(rest, k) -> St.Sub(Iface.names(Nm.Trie.get(Bd.Iface, k, ifs)), ks)) -> St.Sub(Iface.names(Nm.Trie.get(Bd.Iface, k, ifs)), ks):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : St.Sub(Iface.names(Nm.Trie.get(Bd.Iface, _, ifs)), ks)
      a
    case False{}:
      next(i)

def known.at(js: Names(), +ks: Names(), +ifs: Nm.Trie<Bd.Iface>, +k: List<&2, Word(8n)>, c: Known(js, ks, ifs), i: St.In(js, k)) -> St.Sub(Iface.names(Nm.Trie.get(Bd.Iface, k, ifs)), ks):
  match js:
    case Nil{}:
      K.ff(St.Sub(Iface.names(Nm.Trie.get(Bd.Iface, k, ifs)), ks), i)
    case Con{+j, +rest}:
      (a, r) = c
      known.if(Sd.Name.is_eq(j, k), j, rest, ks, ifs, k, {==}, i, a, x => known.at(rest, ks, ifs, k, r, x))

def scope.go(n: Nat, js: Names(), +ifs: Nm.Trie<Bd.Iface>, +r: Bd.Scope, +ks: Names(), +c: Known(ks, ks, ifs), s: St.Sub(js, ks), w: Within(r, ks)) -> Within(Bd.Scope.go(n, js, ifs, r), ks):
  match n js r:
    case 0n Nil{} r0:
      w
    case 0n Con{_, _} r0:
      w
    case 1n++p Con{+k, +rest} +r0:
      (+a, t) = s
      scope.go(p, rest, ifs, Bd.Scope.look(Bd.Scope.has(r0, k), k, ifs, r0), ks, c, t, scope.look(Bd.Scope.has(r0, k), k, ifs, r0, ks, a, known.at(ks, ks, ifs, k, c, a), w))
    case 1n++p Nil{} Bd.Scope{+ns, +js0, Nil{}}:
      w
    case 1n++p Nil{} Bd.Scope{+ns, +js0, Con{+l, +ls}}:
      (x, y) = w
      scope.go(p, Bd.Names.queue(Con{l, ls}, Nil{}), ifs, Bd.Scope{ns, js0, Nil{}}, ks, c, queue.sub(Con{l, ls}, Nil{}, ks, y, Unit{}), Tuple{x, Unit{}})

def within.names(r: Bd.Scope, -ks: Names(), w: Within(r, ks)) -> St.Sub(Bd.Scope.names(r), ks):
  match r:
    case Bd.Scope{_, _, _}:
      (x, _) = w
      x

# FACT: the scope of a def of the group looks at names of the group alone
def scoped.sub(+js: Names(), +ifs: Nm.Trie<Bd.Iface>, +ks: Names(), +c: Known(ks, ks, ifs), +s: St.Sub(js, ks)) -> St.Sub(Bd.Scope.names(Bd.Scope.of(js, ifs)), ks):
  %Equal.sym(Bd.Scope, Bd.Scope.of(js, ifs), Srn.Of(js, ifs), Srn.of.is(js, ifs)) : St.Sub(Bd.Scope.names(_), ks)
  within.names(Srn.Of(js, ifs), ks, scope.go(Nat.add(List.length(&2, List<&2, Word(8n)>, js), Bd.Scope.room()), js, ifs, Bd.Scope.empty(), ks, c, s, Tuple{Unit{}, Unit{}}))

def info.names(i: Fc.Info, +d: Bk.Def, +ks: Names(), s: St.Sub(Bd.Def.names(d), ks)) -> St.Sub(Iface.names(Some{Bd.Iface.of(i, d)}), ks):
  match i:
    case Fc.Info{_, _, Some{Fc.Body.rec{_, _}}, _, _}:
      Unit{}
    case Fc.Info{_, _, Some{Fc.Body{_, _}}, _, _}:
      s
    case Fc.Info{_, _, Some{Fc.Body.val{_}}, _, _}:
      s
    case Fc.Info{_, _, None{}, _, _}:
      Unit{}

def iface.names(d: Maybe<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +ks: Names(), s: St.Sub(Eg.Def.names(d), ks)) -> St.Sub(Iface.names(Eg.Iface.of(d, fd, sg, t)), ks):
  match d:
    case Some{+d0}:
      info.names(Fc.Def.info(d0, u => Bd.Def.code(fd, sg, d0), Pm.Prims.at(t, Bd.Def.name(d0))), d0, ks, s)
    case None{}:
      Unit{}
