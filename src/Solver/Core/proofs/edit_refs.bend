import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../edit.bend as E

# What a typed term names
# =======================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Within(t: Bk.Term, ks: Names()) -> Data:
  {Sl.Term.within(t, ks) == True{} : Bool}

# a term whose instance names only ks names only ks
def within_subst(t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +ks: Names(), +h: Within(Ev.Term.subst(t, e, d), ks)) -> Within(t, ks):
  match t:
    case Bk.Term.Var{i}:
      {==}
    case Bk.Term.Ref{k}:
      h
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Sl.Term.within(x, ks), Sl.Term.within(T, ks), within_subst(x, e, d, ks, K.and.l(Sl.Term.within(Ev.Term.subst(x, e, d), ks), Sl.Term.within(Ev.Term.subst(T, e, d), ks), h)), within_subst(T, e, d, ks, K.and.r(Sl.Term.within(Ev.Term.subst(x, e, d), ks), Sl.Term.within(Ev.Term.subst(T, e, d), ks), h)))
    case Bk.Term.Let{q, +v, +f}:
      K.and.i(Sl.Term.within(v, ks), Sl.Term.within(f, ks), within_subst(v, e, d, ks, K.and.l(Sl.Term.within(Ev.Term.subst(v, e, d), ks), Sl.Term.within(Ev.Term.subst(f, e, 1n+d), ks), h)), within_subst(f, e, 1n+d, ks, K.and.r(Sl.Term.within(Ev.Term.subst(v, e, d), ks), Sl.Term.within(Ev.Term.subst(f, e, 1n+d), ks), h)))
    case Bk.Term.Typ{+a}:
      within_subst(a, e, d, ks, h)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), within_subst(a, e, d, ks, K.and.l(Sl.Term.within(Ev.Term.subst(a, e, d), ks), Sl.Term.within(Ev.Term.subst(b, e, d), ks), h)), within_subst(b, e, d, ks, K.and.r(Sl.Term.within(Ev.Term.subst(a, e, d), ks), Sl.Term.within(Ev.Term.subst(b, e, d), ks), h)))
    case Bk.Term.All{q, +A, +B}:
      K.and.i(Sl.Term.within(A, ks), Sl.Term.within(B, ks), within_subst(A, e, d, ks, K.and.l(Sl.Term.within(Ev.Term.subst(A, e, d), ks), Sl.Term.within(Ev.Term.subst(B, e, 1n+d), ks), h)), within_subst(B, e, 1n+d, ks, K.and.r(Sl.Term.within(Ev.Term.subst(A, e, d), ks), Sl.Term.within(Ev.Term.subst(B, e, 1n+d), ks), h)))
    case Bk.Term.Lam{q, +f}:
      within_subst(f, e, 1n+d, ks, h)
    case Bk.Term.App{q, +f, +x}:
      K.and.i(Sl.Term.within(f, ks), Sl.Term.within(x, ks), within_subst(f, e, d, ks, K.and.l(Sl.Term.within(Ev.Term.subst(f, e, d), ks), Sl.Term.within(Ev.Term.subst(x, e, d), ks), h)), within_subst(x, e, d, ks, K.and.r(Sl.Term.within(Ev.Term.subst(f, e, d), ks), Sl.Term.within(Ev.Term.subst(x, e, d), ks), h)))
    case Bk.Term.Sig{q, +A, +B}:
      K.and.i(Sl.Term.within(A, ks), Sl.Term.within(B, ks), within_subst(A, e, d, ks, K.and.l(Sl.Term.within(Ev.Term.subst(A, e, d), ks), Sl.Term.within(Ev.Term.subst(B, e, 1n+d), ks), h)), within_subst(B, e, 1n+d, ks, K.and.r(Sl.Term.within(Ev.Term.subst(A, e, d), ks), Sl.Term.within(Ev.Term.subst(B, e, 1n+d), ks), h)))
    case Bk.Term.Tup{q, +a, +b}:
      K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), within_subst(a, e, d, ks, K.and.l(Sl.Term.within(Ev.Term.subst(a, e, d), ks), Sl.Term.within(Ev.Term.subst(b, e, d), ks), h)), within_subst(b, e, d, ks, K.and.r(Sl.Term.within(Ev.Term.subst(a, e, d), ks), Sl.Term.within(Ev.Term.subst(b, e, d), ks), h)))
    case Bk.Term.Prj{+g}:
      within_subst(g, e, d, ks, h)
    case Bk.Term.Mat{k, +g, +m}:
      K.and.i(Sl.Term.within(g, ks), Sl.Term.within(m, ks), within_subst(g, e, d, ks, K.and.l(Sl.Term.within(Ev.Term.subst(g, e, d), ks), Sl.Term.within(Ev.Term.subst(m, e, d), ks), h)), within_subst(m, e, d, ks, K.and.r(Sl.Term.within(Ev.Term.subst(g, e, d), ks), Sl.Term.within(Ev.Term.subst(m, e, d), ks), h)))
    case Bk.Term.Eql{+a, +b, +T}:
      K.and.i(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), within_subst(a, e, d, ks, K.and.l(Sl.Term.within(Ev.Term.subst(a, e, d), ks), Sl.Term.within(Ev.Term.subst(b, e, d), ks), K.and.l(Bool.and(Sl.Term.within(Ev.Term.subst(a, e, d), ks), Sl.Term.within(Ev.Term.subst(b, e, d), ks)), Sl.Term.within(Ev.Term.subst(T, e, d), ks), h))), within_subst(b, e, d, ks, K.and.r(Sl.Term.within(Ev.Term.subst(a, e, d), ks), Sl.Term.within(Ev.Term.subst(b, e, d), ks), K.and.l(Bool.and(Sl.Term.within(Ev.Term.subst(a, e, d), ks), Sl.Term.within(Ev.Term.subst(b, e, d), ks)), Sl.Term.within(Ev.Term.subst(T, e, d), ks), h)))), within_subst(T, e, d, ks, K.and.r(Bool.and(Sl.Term.within(Ev.Term.subst(a, e, d), ks), Sl.Term.within(Ev.Term.subst(b, e, d), ks)), Sl.Term.within(Ev.Term.subst(T, e, d), ks), h)))
    case Bk.Term.Rwt{+u, +Q, +f}:
      K.and.i(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(Q, ks)), Sl.Term.within(f, ks), K.and.i(Sl.Term.within(u, ks), Sl.Term.within(Q, ks), within_subst(u, e, d, ks, K.and.l(Sl.Term.within(Ev.Term.subst(u, e, d), ks), Sl.Term.within(Ev.Term.subst(Q, e, 2n+d), ks), K.and.l(Bool.and(Sl.Term.within(Ev.Term.subst(u, e, d), ks), Sl.Term.within(Ev.Term.subst(Q, e, 2n+d), ks)), Sl.Term.within(Ev.Term.subst(f, e, d), ks), h))), within_subst(Q, e, 2n+d, ks, K.and.r(Sl.Term.within(Ev.Term.subst(u, e, d), ks), Sl.Term.within(Ev.Term.subst(Q, e, 2n+d), ks), K.and.l(Bool.and(Sl.Term.within(Ev.Term.subst(u, e, d), ks), Sl.Term.within(Ev.Term.subst(Q, e, 2n+d), ks)), Sl.Term.within(Ev.Term.subst(f, e, d), ks), h)))), within_subst(f, e, d, ks, K.and.r(Bool.and(Sl.Term.within(Ev.Term.subst(u, e, d), ks), Sl.Term.within(Ev.Term.subst(Q, e, 2n+d), ks)), Sl.Term.within(Ev.Term.subst(f, e, d), ks), h)))
    case Bk.Term.Enu{ks0}:
      {==}
    case Bk.Term.Lab{k0}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def and_both(-a: Bool, -b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ea) : {Bool.and(_, b) == True{} : Bool}
  eb

def ann_within(-ks: Names(), -t: Bk.Term, -x: Bk.Term, -T: Bk.Term, +et: {t == Bk.Term.Ann{x, T} : Bk.Term}, +hx: Within(x, ks), +hT: Within(T, ks)) -> Within(t, ks):
  %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : Within(_, ks)
  and_both(Sl.Term.within(x, ks), Sl.Term.within(T, ks), hx, hT)

def get_step(b: Bool, -ks: Names(), +n: Name(), -d0: Bk.Def, -more: List<&2, Bk.Def>, +k: Name(), -d: Bk.Def, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: {Th.Names.has(ks, n) == True{} : Bool},
  h: {Ev.Book.get.if(b, d0, Ev.Book.get(more, k)) == Some{d} : Maybe<Bk.Def>}, ih: {Ev.Book.get(more, k) == Some{d} : Maybe<Bk.Def>} -> {Th.Names.has(ks, k) == True{} : Bool}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(n, k, eb) : {Th.Names.has(ks, _) == True{} : Bool}
      hn
    case False{}:
      ih(h)

# a def that is found in a book has one of the names of the book
def get_in(ds: List<&2, Bk.Def>, +ks: Names(), +hw: {Th.Names.within(Sl.Defs.names(ds), ks) == True{} : Bool}, +k: Name(), -d: Bk.Def, h: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match ds:
    case Nil{}:
      K.ff({Th.Names.has(ks, k) == True{} : Bool}, Equal.cong(Maybe<Bk.Def>, Bool, m => Maybe.is_some(&1, Bk.Def, m), None{}, Some{d}, h))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      get_step(Sd.Name.is_eq(n, k), ks, n, Bk.Def{n, T, v, o}, rest, k, d, {==}, K.and.l(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(rest), ks), hw), h,
        x => get_in(rest, ks, K.and.r(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(rest), ks), hw), k, d, x))

# a typed term names only defs of its book
def typed_within(+ds: List<&2, Bk.Def>, +ks: Names(), +hw: {Th.Names.within(Sl.Defs.names(ds), ks) == True{} : Bool}, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, h: Th.Typed<ds, G, t, T>) -> Within(t, ks):
  match h:
    case Th.Typed.var{+i, A, eg, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : Within(_, ks)
      {==}
    case Th.Typed.ref{+k, n, D, v, o, e, eg, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Within(_, ks)
      get_in(ds, ks, hw, k, Bk.Def{n, D, v, o}, eg)
    case Th.Typed.lett{+q, +v, V, +f, pv, pd, pf, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(v, ks), Sl.Term.within(f, ks), typed_within(ds, ks, hw, G, v, V, pv), within_subst(f, Con{v, Nil{}}, 0n, ks, typed_within(ds, ks, hw, G, Ev.Term.inst(f, v), T, pf)))
    case Th.Typed.typ{+q, pq, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Typ{q}, et) : Within(_, ks)
      typed_within(ds, ks, hw, G, q, Bk.Term.Enu{Th.Names.quans()}, pq)
    case Th.Typed.min{+a, +b, pa, pb, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), typed_within(ds, ks, hw, G, a, Bk.Term.Enu{Th.Names.quans()}, pa), typed_within(ds, ks, hw, G, b, Bk.Term.Enu{Th.Names.quans()}, pb))
    case Th.Typed.all{+q, +A, +B, pA, pB, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.All{q, A, B}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(A, ks), Sl.Term.within(B, ks), typed_within(ds, ks, hw, G, A, Th.Term.kindof(q, Th.Term.T1()), pA), typed_within(ds, ks, hw, Con{A, G}, B, Th.Term.T1(), pB))
    case Th.Typed.lam{+q, p, A, B, +f, el, pd, pf, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et) : Within(_, ks)
      typed_within(ds, ks, hw, Con{A, G}, f, B, pf)
    case Th.Typed.app{+q, +f, +x, A, B, pf, px, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(f, ks), Sl.Term.within(x, ks), typed_within(ds, ks, hw, G, f, Bk.Term.All{q, A, B}, pf), typed_within(ds, ks, hw, G, x, A, px))
    case Th.Typed.sig{+q, +A, +B, g, pA, pB, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Sig{q, A, B}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(A, ks), Sl.Term.within(B, ks), typed_within(ds, ks, hw, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA), typed_within(ds, ks, hw, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB))
    case Th.Typed.tup{+q, +a, +b, A, B, pa, pb, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), typed_within(ds, ks, hw, G, a, A, pa), typed_within(ds, ks, hw, G, b, Ev.Term.inst(B, a), pb))
    case Th.Typed.prj{q, r, +h, A, B, P, el, ph, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : Within(_, ks)
      typed_within(ds, ks, hw, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, P)}}, ph)
    case Th.Typed.enu{+ns, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Enu{ns}, et) : Within(_, ks)
      {==}
    case Th.Typed.lab{+k, ns, ek, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et) : Within(_, ks)
      {==}
    case Th.Typed.mat{q, +k, ns, +h, +m, P, el, ek, ph, pm, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : Within(_, ks)
      K.and.i(Sl.Term.within(h, ks), Sl.Term.within(m, ks), typed_within(ds, ks, hw, G, h, Ev.Term.inst(P, Bk.Term.Lab{k}), ph), typed_within(ds, ks, hw, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ns, k)}, P}, pm))
    case Th.Typed.efq{q, P, el, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : Within(_, ks)
      {==}
    case Th.Typed.eql{+a, +b, +A, pA, pa, pb, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, A}, et) : Within(_, ks)
      K.and.i(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(A, ks), K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), typed_within(ds, ks, hw, G, a, A, pa), typed_within(ds, ks, hw, G, b, A, pb)), typed_within(ds, ks, hw, G, A, Th.Term.T1(), pA))
    case Th.Typed.rfl{a, b, A, c, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : Within(_, ks)
      {==}
    case Th.Typed.rwt{+e, +P, +f, a, b, A, pe, pP, pt, pf, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et) : Within(_, ks)
      K.and.i(Bool.and(Sl.Term.within(e, ks), Sl.Term.within(P, ks)), Sl.Term.within(f, ks), K.and.i(Sl.Term.within(e, ks), Sl.Term.within(P, ks), typed_within(ds, ks, hw, G, e, Bk.Term.Eql{a, b, A}, pe), typed_within(ds, ks, hw, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P, Th.Term.T1(), pP)), typed_within(ds, ks, hw, G, f, Ev.Term.inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a), pf))
    case Th.Typed.conv{U, p, c}:
      typed_within(ds, ks, hw, G, t, U, p)
    case Th.Typed.ann{+x, pT, px, +et}:
      ann_within(ks, t, x, T, et, typed_within(ds, ks, hw, G, x, T, px), typed_within(ds, ks, hw, G, T, Th.Term.T1(), pT))

# Without some names
# ------------------

def or_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ff({b == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      h

def out_step(m: Bool, b: Bool, +j: Name(), -more: Names(), +k: Name(), h: {Bool.or(b, Th.Names.has(more, k)) == True{} : Bool}, +eb: {Sd.Name.is_eq(j, k) == b : Bool}, +gone: Nm.Trie<Bool>,
  em: {Y.Marks.has(j, gone) == m : Bool}, hg: {Y.Marks.has(k, gone) == False{} : Bool}, -js: Names(), ih: {Th.Names.has(more, k) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}) ->
  {Th.Names.has(E.Names.out.if(m, j, js), k) == True{} : Bool}:
  match m b:
    case True{} True{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, (%hg : {_ == True{} : Bool}; %Np.name.eq(j, k, eb) : {Y.Marks.has(_, gone) == True{} : Bool}; em))
    case True{} False{}:
      ih(h)
    case False{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Bool.or(_, Th.Names.has(js, k)) == True{} : Bool}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Bool.or(_, Th.Names.has(js, k)) == True{} : Bool}
      ih(h)

# each name of ks that is not in gone is in the rest
def out_has(ks: Names(), +gone: Nm.Trie<Bool>, +k: Name(), h: {Th.Names.has(ks, k) == True{} : Bool}, +hg: {Y.Marks.has(k, gone) == False{} : Bool}) -> {Th.Names.has(E.Names.out(ks, gone), k) == True{} : Bool}:
  match ks:
    case Nil{}:
      h
    case Con{+j, +more}:
      out_step(Y.Marks.has(j, gone), Sd.Name.is_eq(j, k), j, more, k, h, {==}, gone, {==}, hg, E.Names.out(more, gone), x => out_has(more, gone, k, x, hg))

def within_rest(t: Bk.Term, +ks: Names(), +gone: Nm.Trie<Bool>, +w: Within(t, ks), +h: {E.Term.hits(t, gone) == False{} : Bool}) -> Within(t, E.Names.out(ks, gone)):
  match t:
    case Bk.Term.Var{i}:
      {==}
    case Bk.Term.Ref{+k}:
      out_has(ks, gone, k, w, h)
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Sl.Term.within(x, E.Names.out(ks, gone)), Sl.Term.within(T, E.Names.out(ks, gone)), within_rest(x, ks, gone, K.and.l(Sl.Term.within(x, ks), Sl.Term.within(T, ks), w), or_l(E.Term.hits(x, gone), E.Term.hits(T, gone), h)), within_rest(T, ks, gone, K.and.r(Sl.Term.within(x, ks), Sl.Term.within(T, ks), w), or_r(E.Term.hits(x, gone), E.Term.hits(T, gone), h)))
    case Bk.Term.Let{q, +v, +f}:
      K.and.i(Sl.Term.within(v, E.Names.out(ks, gone)), Sl.Term.within(f, E.Names.out(ks, gone)), within_rest(v, ks, gone, K.and.l(Sl.Term.within(v, ks), Sl.Term.within(f, ks), w), or_l(E.Term.hits(v, gone), E.Term.hits(f, gone), h)), within_rest(f, ks, gone, K.and.r(Sl.Term.within(v, ks), Sl.Term.within(f, ks), w), or_r(E.Term.hits(v, gone), E.Term.hits(f, gone), h)))
    case Bk.Term.Typ{+a}:
      within_rest(a, ks, gone, w, h)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Sl.Term.within(a, E.Names.out(ks, gone)), Sl.Term.within(b, E.Names.out(ks, gone)), within_rest(a, ks, gone, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), w), or_l(E.Term.hits(a, gone), E.Term.hits(b, gone), h)), within_rest(b, ks, gone, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), w), or_r(E.Term.hits(a, gone), E.Term.hits(b, gone), h)))
    case Bk.Term.All{q, +A, +B}:
      K.and.i(Sl.Term.within(A, E.Names.out(ks, gone)), Sl.Term.within(B, E.Names.out(ks, gone)), within_rest(A, ks, gone, K.and.l(Sl.Term.within(A, ks), Sl.Term.within(B, ks), w), or_l(E.Term.hits(A, gone), E.Term.hits(B, gone), h)), within_rest(B, ks, gone, K.and.r(Sl.Term.within(A, ks), Sl.Term.within(B, ks), w), or_r(E.Term.hits(A, gone), E.Term.hits(B, gone), h)))
    case Bk.Term.Lam{q, +f}:
      within_rest(f, ks, gone, w, h)
    case Bk.Term.App{q, +f, +x}:
      K.and.i(Sl.Term.within(f, E.Names.out(ks, gone)), Sl.Term.within(x, E.Names.out(ks, gone)), within_rest(f, ks, gone, K.and.l(Sl.Term.within(f, ks), Sl.Term.within(x, ks), w), or_l(E.Term.hits(f, gone), E.Term.hits(x, gone), h)), within_rest(x, ks, gone, K.and.r(Sl.Term.within(f, ks), Sl.Term.within(x, ks), w), or_r(E.Term.hits(f, gone), E.Term.hits(x, gone), h)))
    case Bk.Term.Sig{q, +A, +B}:
      K.and.i(Sl.Term.within(A, E.Names.out(ks, gone)), Sl.Term.within(B, E.Names.out(ks, gone)), within_rest(A, ks, gone, K.and.l(Sl.Term.within(A, ks), Sl.Term.within(B, ks), w), or_l(E.Term.hits(A, gone), E.Term.hits(B, gone), h)), within_rest(B, ks, gone, K.and.r(Sl.Term.within(A, ks), Sl.Term.within(B, ks), w), or_r(E.Term.hits(A, gone), E.Term.hits(B, gone), h)))
    case Bk.Term.Tup{q, +a, +b}:
      K.and.i(Sl.Term.within(a, E.Names.out(ks, gone)), Sl.Term.within(b, E.Names.out(ks, gone)), within_rest(a, ks, gone, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), w), or_l(E.Term.hits(a, gone), E.Term.hits(b, gone), h)), within_rest(b, ks, gone, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), w), or_r(E.Term.hits(a, gone), E.Term.hits(b, gone), h)))
    case Bk.Term.Prj{+g}:
      within_rest(g, ks, gone, w, h)
    case Bk.Term.Mat{k, +g, +m}:
      K.and.i(Sl.Term.within(g, E.Names.out(ks, gone)), Sl.Term.within(m, E.Names.out(ks, gone)), within_rest(g, ks, gone, K.and.l(Sl.Term.within(g, ks), Sl.Term.within(m, ks), w), or_l(E.Term.hits(g, gone), E.Term.hits(m, gone), h)), within_rest(m, ks, gone, K.and.r(Sl.Term.within(g, ks), Sl.Term.within(m, ks), w), or_r(E.Term.hits(g, gone), E.Term.hits(m, gone), h)))
    case Bk.Term.Eql{+a, +b, +T}:
      K.and.i(Bool.and(Sl.Term.within(a, E.Names.out(ks, gone)), Sl.Term.within(b, E.Names.out(ks, gone))), Sl.Term.within(T, E.Names.out(ks, gone)), K.and.i(Sl.Term.within(a, E.Names.out(ks, gone)), Sl.Term.within(b, E.Names.out(ks, gone)), within_rest(a, ks, gone, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), K.and.l(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), w)), or_l(E.Term.hits(a, gone), Bool.or(E.Term.hits(b, gone), E.Term.hits(T, gone)), h)), within_rest(b, ks, gone, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), K.and.l(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), w)), or_l(E.Term.hits(b, gone), E.Term.hits(T, gone), or_r(E.Term.hits(a, gone), Bool.or(E.Term.hits(b, gone), E.Term.hits(T, gone)), h)))), within_rest(T, ks, gone, K.and.r(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), w), or_r(E.Term.hits(b, gone), E.Term.hits(T, gone), or_r(E.Term.hits(a, gone), Bool.or(E.Term.hits(b, gone), E.Term.hits(T, gone)), h))))
    case Bk.Term.Rwt{+u, +Q, +f}:
      K.and.i(Bool.and(Sl.Term.within(u, E.Names.out(ks, gone)), Sl.Term.within(Q, E.Names.out(ks, gone))), Sl.Term.within(f, E.Names.out(ks, gone)), K.and.i(Sl.Term.within(u, E.Names.out(ks, gone)), Sl.Term.within(Q, E.Names.out(ks, gone)), within_rest(u, ks, gone, K.and.l(Sl.Term.within(u, ks), Sl.Term.within(Q, ks), K.and.l(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(Q, ks)), Sl.Term.within(f, ks), w)), or_l(E.Term.hits(u, gone), Bool.or(E.Term.hits(Q, gone), E.Term.hits(f, gone)), h)), within_rest(Q, ks, gone, K.and.r(Sl.Term.within(u, ks), Sl.Term.within(Q, ks), K.and.l(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(Q, ks)), Sl.Term.within(f, ks), w)), or_l(E.Term.hits(Q, gone), E.Term.hits(f, gone), or_r(E.Term.hits(u, gone), Bool.or(E.Term.hits(Q, gone), E.Term.hits(f, gone)), h)))), within_rest(f, ks, gone, K.and.r(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(Q, ks)), Sl.Term.within(f, ks), w), or_r(E.Term.hits(Q, gone), E.Term.hits(f, gone), or_r(E.Term.hits(u, gone), Bool.or(E.Term.hits(Q, gone), E.Term.hits(f, gone)), h))))
    case Bk.Term.Enu{ks0}:
      {==}
    case Bk.Term.Lab{k0}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# a term that names only js, of which none is in gone, does not name one in gone
def Apart(js: Names(), gone: Nm.Trie<Bool>) -> Data:
  Sp.Every(Name(), js, k => {Y.Marks.has(k, gone) == False{} : Bool})

def every_step(b: Bool, +j: Name(), +more: Names(), +k: Name(), -P: Name() -> Data, p: P(j), h: {Bool.or(b, Th.Names.has(more, k)) == True{} : Bool}, eb: {Sd.Name.is_eq(j, k) == b : Bool},
  go: {Th.Names.has(more, k) == True{} : Bool} -> P(k)) -> P(k):
  match b:
    case True{}:
      %Np.name.eq(j, k, eb) : P(_)
      p
    case False{}:
      go(h)

def every_has(ks: Names(), +k: Name(), -P: Name() -> Data, e: Sp.Every(Name(), ks, P), h: {Th.Names.has(ks, k) == True{} : Bool}) -> P(k):
  match ks e:
    case Nil{} _:
      K.ff(P(k), h)
    case Con{+j, +more} Sp.And{p, e}:
      every_step(Sd.Name.is_eq(j, k), j, more, k, P, p, h, {==}, x => every_has(more, k, P, e, x))

def or_no(-a: Bool, -b: Bool, ea: {a == False{} : Bool}, eb: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ea) : {Bool.or(_, b) == False{} : Bool}
  eb

def no_hits(t: Bk.Term, +ks: Names(), +gone: Nm.Trie<Bool>, +r: Apart(ks, gone), +w: Within(t, ks)) -> {E.Term.hits(t, gone) == False{} : Bool}:
  match t:
    case Bk.Term.Var{i}:
      {==}
    case Bk.Term.Ref{+k}:
      every_has(ks, k, j => {Y.Marks.has(j, gone) == False{} : Bool}, r, w)
    case Bk.Term.Ann{+x, +T}:
      or_no(E.Term.hits(x, gone), E.Term.hits(T, gone), no_hits(x, ks, gone, r, K.and.l(Sl.Term.within(x, ks), Sl.Term.within(T, ks), w)), no_hits(T, ks, gone, r, K.and.r(Sl.Term.within(x, ks), Sl.Term.within(T, ks), w)))
    case Bk.Term.Let{q, +v, +f}:
      or_no(E.Term.hits(v, gone), E.Term.hits(f, gone), no_hits(v, ks, gone, r, K.and.l(Sl.Term.within(v, ks), Sl.Term.within(f, ks), w)), no_hits(f, ks, gone, r, K.and.r(Sl.Term.within(v, ks), Sl.Term.within(f, ks), w)))
    case Bk.Term.Typ{+a}:
      no_hits(a, ks, gone, r, w)
    case Bk.Term.Min{+a, +b}:
      or_no(E.Term.hits(a, gone), E.Term.hits(b, gone), no_hits(a, ks, gone, r, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), w)), no_hits(b, ks, gone, r, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), w)))
    case Bk.Term.All{q, +A, +B}:
      or_no(E.Term.hits(A, gone), E.Term.hits(B, gone), no_hits(A, ks, gone, r, K.and.l(Sl.Term.within(A, ks), Sl.Term.within(B, ks), w)), no_hits(B, ks, gone, r, K.and.r(Sl.Term.within(A, ks), Sl.Term.within(B, ks), w)))
    case Bk.Term.Lam{q, +f}:
      no_hits(f, ks, gone, r, w)
    case Bk.Term.App{q, +f, +x}:
      or_no(E.Term.hits(f, gone), E.Term.hits(x, gone), no_hits(f, ks, gone, r, K.and.l(Sl.Term.within(f, ks), Sl.Term.within(x, ks), w)), no_hits(x, ks, gone, r, K.and.r(Sl.Term.within(f, ks), Sl.Term.within(x, ks), w)))
    case Bk.Term.Sig{q, +A, +B}:
      or_no(E.Term.hits(A, gone), E.Term.hits(B, gone), no_hits(A, ks, gone, r, K.and.l(Sl.Term.within(A, ks), Sl.Term.within(B, ks), w)), no_hits(B, ks, gone, r, K.and.r(Sl.Term.within(A, ks), Sl.Term.within(B, ks), w)))
    case Bk.Term.Tup{q, +a, +b}:
      or_no(E.Term.hits(a, gone), E.Term.hits(b, gone), no_hits(a, ks, gone, r, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), w)), no_hits(b, ks, gone, r, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), w)))
    case Bk.Term.Prj{+g}:
      no_hits(g, ks, gone, r, w)
    case Bk.Term.Mat{k, +g, +m}:
      or_no(E.Term.hits(g, gone), E.Term.hits(m, gone), no_hits(g, ks, gone, r, K.and.l(Sl.Term.within(g, ks), Sl.Term.within(m, ks), w)), no_hits(m, ks, gone, r, K.and.r(Sl.Term.within(g, ks), Sl.Term.within(m, ks), w)))
    case Bk.Term.Eql{+a, +b, +T}:
      or_no(E.Term.hits(a, gone), Bool.or(E.Term.hits(b, gone), E.Term.hits(T, gone)), no_hits(a, ks, gone, r, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), K.and.l(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), w))), or_no(E.Term.hits(b, gone), E.Term.hits(T, gone), no_hits(b, ks, gone, r, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), K.and.l(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), w))), no_hits(T, ks, gone, r, K.and.r(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), w))))
    case Bk.Term.Rwt{+u, +Q, +f}:
      or_no(E.Term.hits(u, gone), Bool.or(E.Term.hits(Q, gone), E.Term.hits(f, gone)), no_hits(u, ks, gone, r, K.and.l(Sl.Term.within(u, ks), Sl.Term.within(Q, ks), K.and.l(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(Q, ks)), Sl.Term.within(f, ks), w))), or_no(E.Term.hits(Q, gone), E.Term.hits(f, gone), no_hits(Q, ks, gone, r, K.and.r(Sl.Term.within(u, ks), Sl.Term.within(Q, ks), K.and.l(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(Q, ks)), Sl.Term.within(f, ks), w))), no_hits(f, ks, gone, r, K.and.r(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(Q, ks)), Sl.Term.within(f, ks), w))))
    case Bk.Term.Enu{ks0}:
      {==}
    case Bk.Term.Lab{k0}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# The defs that are typed
# -----------------------

def type_at(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, T, _, _}:
      T

def body_at(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, _, v, _}:
      v

# a def that is typed in the book ds names only defs of ds
def def_within(+ds: List<&2, Bk.Def>, +ks: Names(), +hw: {Th.Names.within(Sl.Defs.names(ds), ks) == True{} : Bool}, -k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, x: Th.Def.Typed<ds, Bk.Def{k, T, v, o}>) -> Sp.And<Within(T, ks), Within(v, ks)>:
  match x:
    case Th.Def.Typed{k2, T2, v2, o2, pT, pv, ec, +ed}:
      +eT = Equal.cong(Bk.Def, Bk.Term, d => type_at(d), Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, ed)
      +ev = Equal.cong(Bk.Def, Bk.Term, d => body_at(d), Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, ed)
      Sp.And{
        (%Equal.sym(Bk.Term, T, T2, eT) : Within(_, ks); typed_within(ds, ks, hw, Nil{}, T2, Th.Term.T1(), pT)),
        (%Equal.sym(Bk.Term, v, v2, ev) : Within(_, ks); typed_within(ds, ks, hw, Nil{}, v2, T2, pv))}
