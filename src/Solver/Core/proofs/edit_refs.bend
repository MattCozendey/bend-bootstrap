import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ../../../Shared/proofs/split.bend as By
import ./refs.bend as Rf
import ./terms.bend as Te

# What a typed term names
# =======================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Within(t: Bk.Term, ks: Names()) -> Data:
  K.Yes(Sl.Term.within(t, ks))
# a def that is found in a book has one of the names of the book
def get_in(ds: List<&2, Bk.Def>, +ks: Names(), +hw: K.Yes(Te.within.names(ds, ks)), +k: Name(), -d: Bk.Def, h: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> K.Yes(Th.Names.has(ks, k)):
  match ds:
    case Nil{}:
      K.ff(K.Yes(Th.Names.has(ks, k)), Equal.cong(Maybe<Bk.Def>, Bool, m => Maybe.is_some(&1, Bk.Def, m), None{}, Some{d}, h))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool.of(Sd.Name.is_eq(n, k), b => @h2: {Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>} -> K.Yes(Th.Names.has(ks, k)), eb => h2 => (%Np.name.eq(n, k, eb) : K.Yes(Th.Names.has(ks, _)); K.and.l(Th.Names.has(ks, n), Te.within.names(rest, ks), hw)), eb => h2 => get_in(rest, ks, K.and.r(Th.Names.has(ks, n), Te.within.names(rest, ks), hw), k, d, h2))(h)

# a typed term names only defs of its book
def typed_within(+ds: List<&2, Bk.Def>, +ks: Names(), +hw: K.Yes(Te.within.names(ds, ks)), -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, h: Th.Typed<ds, G, t, T>) -> Within(t, ks):
  match h:
    case Th.Typed.var{+i, A, _, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : Within(_, ks)
      {==}
    case Th.Typed.ref{+k, n, D, v, o, _, eg, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Within(_, ks)
      get_in(ds, ks, hw, k, Bk.Def{n, D, v, o}, eg)
    case Th.Typed.lett{+q, +v, V, +f, pv, _, pf, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(v, ks), Sl.Term.within(f, ks), typed_within(ds, ks, hw, G, v, V, pv), Rf.subst_back(f, Con{v, Nil{}}, 0n, Rf.Test.list{ks}, typed_within(ds, ks, hw, G, Ev.Term.inst(f, v), T, pf)))
    case Th.Typed.typ{+q, pq, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Typ{q}, et) : Within(_, ks)
      typed_within(ds, ks, hw, G, q, Bk.Term.Enu{Th.Names.quans()}, pq)
    case Th.Typed.min{+a, +b, pa, pb, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), typed_within(ds, ks, hw, G, a, Bk.Term.Enu{Th.Names.quans()}, pa), typed_within(ds, ks, hw, G, b, Bk.Term.Enu{Th.Names.quans()}, pb))
    case Th.Typed.all{+q, +A, +B, pA, pB, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.All{q, A, B}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(A, ks), Sl.Term.within(B, ks), typed_within(ds, ks, hw, G, A, Th.Term.kindof(q, Th.Term.T1()), pA), typed_within(ds, ks, hw, Con{A, G}, B, Th.Term.T1(), pB))
    case Th.Typed.lam{+q, _, A, B, +f, _, _, pf, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et) : Within(_, ks)
      typed_within(ds, ks, hw, Con{A, G}, f, B, pf)
    case Th.Typed.app{+q, +f, +x, A, B, pf, px, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(f, ks), Sl.Term.within(x, ks), typed_within(ds, ks, hw, G, f, Bk.Term.All{q, A, B}, pf), typed_within(ds, ks, hw, G, x, A, px))
    case Th.Typed.sig{+q, +A, +B, g, pA, pB, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Sig{q, A, B}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(A, ks), Sl.Term.within(B, ks), typed_within(ds, ks, hw, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA), typed_within(ds, ks, hw, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB))
    case Th.Typed.tup{+q, +a, +b, A, B, pa, pb, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), typed_within(ds, ks, hw, G, a, A, pa), typed_within(ds, ks, hw, G, b, Ev.Term.inst(B, a), pb))
    case Th.Typed.prj{q, r, +h, A, B, P, _, ph, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : Within(_, ks)
      typed_within(ds, ks, hw, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, P)}}, ph)
    case Th.Typed.enu{+ns, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Enu{ns}, et) : Within(_, ks)
      {==}
    case Th.Typed.lab{+k, _, _, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et) : Within(_, ks)
      {==}
    case Th.Typed.mat{q, +k, ns, +h, +m, P, _, _, ph, pm, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(h, ks), Sl.Term.within(m, ks), typed_within(ds, ks, hw, G, h, Ev.Term.inst(P, Bk.Term.Lab{k}), ph), typed_within(ds, ks, hw, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ns, k)}, P}, pm))
    case Th.Typed.efq{_, P, _, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : Within(_, ks)
      {==}
    case Th.Typed.eql{+a, +b, +A, pA, pa, pb, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, A}, et) : Within(_, ks)
      K.and.i(Te.and.within(a, ks, b), Sl.Term.within(A, ks), K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), typed_within(ds, ks, hw, G, a, A, pa), typed_within(ds, ks, hw, G, b, A, pb)), typed_within(ds, ks, hw, G, A, Th.Term.T1(), pA))
    case Th.Typed.rfl{_, _, A, _, et, _}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : Within(_, ks)
      {==}
    case Th.Typed.rwt{+e, +P, +f, a, b, A, pe, pP, _, pf, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et) : Within(_, ks)
      K.and.i(Te.and.within(e, ks, P), Sl.Term.within(f, ks), K.and.i(Sl.Term.within(e, ks), Sl.Term.within(P, ks), typed_within(ds, ks, hw, G, e, Bk.Term.Eql{a, b, A}, pe), typed_within(ds, ks, hw, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P, Th.Term.T1(), pP)), typed_within(ds, ks, hw, G, f, Ev.Term.inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a), pf))
    case Th.Typed.conv{U, p, _}:
      typed_within(ds, ks, hw, G, t, U, p)
    case Th.Typed.ann{+x, pT, px, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(x, ks), Sl.Term.within(T, ks), typed_within(ds, ks, hw, G, x, T, px), typed_within(ds, ks, hw, G, T, Th.Term.T1(), pT))

# Without some names
# ------------------

# each name of ks that is not in gone is in the rest
def out_has(ks: Names(), +gone: Nm.Trie<Bool>, +k: Name(), h: K.Yes(Th.Names.has(ks, k)), +hg: K.No(Y.Marks.has(k, gone))) -> K.Yes(Th.Names.has(E.Names.out(ks, gone), k)):
  match ks:
    case Nil{}:
      h
    case Con{+j, +more}:
      +t2 = Sd.Name.is_eq(j, k)
      -t1 = Th.Names.has(E.Names.out(more, gone), k)
      {\{True: \{True: h2 => eb2 => em2 => K.ff(K.Yes(t1), (%hg : K.Yes(_); %Np.name.eq(j, k, eb2) : K.Yes(Y.Marks.has(_, gone)); em2)); \{False: h2 => eb2 => em2 => out_has(more, gone, k, h2, hg); \{}}}; \{False: \{True: h2 => eb2 => em2 => (%Equal.sym(Bool, t2, True{}, eb2) : K.Yes(Bool.or(_, t1)); {==}); \{False: h2 => eb2 => em2 => (%Equal.sym(Bool, t2, False{}, eb2) : K.Yes(Bool.or(_, t1)); out_has(more, gone, k, h2, hg)); \{}}}; \{}}} : @m2: Bool -> @b2: Bool -> @h2: K.Yes(Te.or.of2(b2, more, k)) -> @+eb2: {t2 == b2 : Bool} -> @em2: {Y.Marks.has(j, gone) == m2 : Bool} -> K.Yes(Th.Names.has(E.Names.out.if(m2, j, E.Names.out(more, gone)), k))}(Y.Marks.has(j, gone), t2, h, {==}, {==})

def within_rest(+t: Bk.Term, +ks: Names(), +gone: Nm.Trie<Bool>, +w: Within(t, ks), +h: K.No(E.Term.hits(t, gone))) -> Within(t, E.Names.out(ks, gone)):
  Rf.every(t, Rf.Test.list{E.Names.out(ks, gone)}, +k => +o => out_has(ks, gone, k, Rf.has(t, Rf.Test.list{ks}, w, k, o), K.not.t(Y.Marks.has(k, gone), Rf.has(t, Rf.Test.clear{gone}, K.not.f(E.Term.hits(t, gone), h), k, o))))

# a term that names only js, of which none is in gone, does not name one in gone
def Apart(js: Names(), gone: Nm.Trie<Bool>) -> Data:
  Sp.Every(Name(), js, k => K.No(Y.Marks.has(k, gone)))

def every_has(ks: Names(), +k: Name(), -P: Name() -> Data, e: Sp.Every(Name(), ks, P), h: K.Yes(Th.Names.has(ks, k))) -> P(k):
  match ks e:
    case Nil{} _:
      K.ff(P(k), h)
    case Con{+j, +more} Sp.And{p, e}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: K.Yes(Te.or.of2(b, more, k)) -> P(k), eb => h2 => (%Np.name.eq(j, k, eb) : P(_); p), eb => h2 => every_has(more, k, P, e, h2))(h)

def no_hits(+t: Bk.Term, +ks: Names(), +gone: Nm.Trie<Bool>, +r: Apart(ks, gone), +w: Within(t, ks)) -> K.No(E.Term.hits(t, gone)):
  Rf.hits_no(t, gone, +k => o => every_has(ks, k, j => K.No(Y.Marks.has(j, gone)), r, Rf.has(t, Rf.Test.list{ks}, w, k, o)))

# The defs that are typed
# -----------------------

def type_at(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, T, _, _}:
      T

# a def that is typed in the book ds names only defs of ds
def def_within(+ds: List<&2, Bk.Def>, +ks: Names(), +hw: K.Yes(Te.within.names(ds, ks)), -k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, x: Th.Def.Typed<ds, Bk.Def{k, T, v, o}>) -> Sp.And<Within(T, ks), Within(v, ks)>:
  match x:
    case Th.Def.Typed{k2, T2, v2, o2, pT, pv, _, +ed}:
      +eT = Equal.cong(Bk.Def, Bk.Term, d => type_at(d), Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, ed)
      +ev = Equal.cong(Bk.Def, Bk.Term, d => {\{Bk.Def: _ => _ => v3 => _ => v3; \{}} : @d2: Bk.Def -> Bk.Term}(d), Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, ed)
      Sp.And{
        (%Equal.sym(Bk.Term, T, T2, eT) : Within(_, ks); typed_within(ds, ks, hw, Nil{}, T2, Th.Term.T1(), pT)),
        (%Equal.sym(Bk.Term, v, v2, ev) : Within(_, ks); typed_within(ds, ks, hw, Nil{}, v2, T2, pv))}

def or_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ff({b == False{} : Bool}, Equal.sym(Bool, a, False{}, h))
    case False{}:
      h

def or_no(-a: Bool, -b: Bool, ea: {a == False{} : Bool}, eb: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ea) : {Bool.or(_, b) == False{} : Bool}
  eb
