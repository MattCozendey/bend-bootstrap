import Base
import ../../../Shared/proofs/bools.bend as Bo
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
import ../../../Book/proofs/view_term.bend as Vt
import ./term_refs.bend as Tr
import ./ctx.bend as Ctx

# What a typed term names
# =======================

def Name() -> Data:
  Ctx.Name()

def Names() -> Data:
  List<&2, Name()>

def Within(t: Bk.Term, ks: Names()) -> Data:
  Bo.True(Sl.Term.within(t, ks))

# a term whose instance names only ks names only ks
def within_subst(t: Bk.Term, +e: Ctx.Terms(), +d: Nat, +ks: Names(), +h: Within(Ev.Term.subst(t, e, d), ks)) -> Within(t, ks):
  Vt.term.bool_imp(
    ~K.P2(Ctx.Terms(), Names()), ~(_ => Unit), ~Nat, ~False{}, ~False{}, ~Nat.add,
    ~(x => d0 => u => Sl.Term.within(Ev.Term.subst(u, K.p2.fst(Ctx.Terms(), Names(), x), d0), K.p2.snd(Ctx.Terms(), Names(), x))),
    ~(x => _ => u => Sl.Term.within(u, K.p2.snd(Ctx.Terms(), Names(), x))),
    ~(x => d0 => i => Sl.Term.within(Ev.Term.lift(K.p2.fst(Ctx.Terms(), Names(), x), d0, i), K.p2.snd(Ctx.Terms(), Names(), x))),
    ~(_ => _ => _ => True{}),
    ~(x => _ => k => Th.Names.has(K.p2.snd(Ctx.Terms(), Names(), x), k)),
    ~(x => _ => k => Th.Names.has(K.p2.snd(Ctx.Terms(), Names(), x), k)),
    ~(_ => _ => _ => _ => _ => {==}), ~(_ => _ => _ => _ => h => h),
    t, (e, ks), Unit{}, d, h, {==}, {==})

def ann_within(-ks: Names(), -t: Bk.Term, -x: Bk.Term, -T: Bk.Term, +et: {t == Bk.Term.Ann{x, T} : Bk.Term}, +hx: Within(x, ks), +hT: Within(T, ks)) -> Within(t, ks):
  %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : Within(_, ks)
  Bo.and.i(Sl.Term.within(x, ks), Sl.Term.within(T, ks), hx, hT)

def get_step(b: Bool, -ks: Names(), +n: Name(), -d0: Bk.Def, -more: Ctx.Defs(), +k: Name(), -d: Bk.Def, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: Bo.True(Th.Names.has(ks, n)),
  h: {Ev.Book.get.if(b, d0, Ev.Book.get(more, k)) == Some{d} : Maybe<Bk.Def>}, ih: {Ev.Book.get(more, k) == Some{d} : Maybe<Bk.Def>} -> Bo.True(Th.Names.has(ks, k))) -> Bo.True(Th.Names.has(ks, k)):
  match b:
    case True{}:
      %Np.name.eq(n, k, eb) : Bo.True(Th.Names.has(ks, _))
      hn
    case False{}:
      ih(h)

# a def that is found in a book has one of the names of the book
def get_in(ds: Ctx.Defs(), +ks: Names(), +hw: Bo.True(Th.Names.within(Sl.Defs.names(ds), ks)), +k: Name(), -d: Bk.Def, h: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> Bo.True(Th.Names.has(ks, k)):
  match ds:
    case Nil{}:
      K.ff(Bo.True(Th.Names.has(ks, k)), Equal.cong(Maybe<Bk.Def>, Bool, m => Maybe.is_some(&1, Bk.Def, m), None{}, Some{d}, h))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      get_step(Sd.Name.is_eq(n, k), ks, n, Bk.Def{n, T, v, o}, rest, k, d, {==}, K.and.l(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(rest), ks), hw), h,
        x => get_in(rest, ks, K.and.r(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(rest), ks), hw), k, d, x))

# a typed term names only defs of its book
def typed_within(+ds: Ctx.Defs(), +ks: Names(), +hw: Bo.True(Th.Names.within(Sl.Defs.names(ds), ks)), -G: Ctx.Terms(), -t: Bk.Term, -T: Bk.Term, h: Th.Typed<ds, G, t, T>) -> Within(t, ks):
  match h:
    case Th.Typed.var{+i, A, eg, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : Within(_, ks)
      {==}
    case Th.Typed.ref{+k, n, D, v, o, e, eg, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Within(_, ks)
      get_in(ds, ks, hw, k, Bk.Def{n, D, v, o}, eg)
    case Th.Typed.lett{+q, +v, V, +f, pv, pd, pf, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Within(_, ks)
      Bo.and.i(Sl.Term.within(v, ks), Sl.Term.within(f, ks), typed_within(ds, ks, hw, G, v, V, pv), within_subst(f, Con{v, Nil{}}, 0n, ks, typed_within(ds, ks, hw, G, Ev.Term.inst(f, v), T, pf)))
    case Th.Typed.typ{+q, pq, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Typ{q}, et) : Within(_, ks)
      typed_within(ds, ks, hw, G, q, Bk.Term.Enu{Th.Names.quans()}, pq)
    case Th.Typed.min{+a, +b, pa, pb, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Within(_, ks)
      Bo.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), typed_within(ds, ks, hw, G, a, Bk.Term.Enu{Th.Names.quans()}, pa), typed_within(ds, ks, hw, G, b, Bk.Term.Enu{Th.Names.quans()}, pb))
    case Th.Typed.all{+q, +A, +B, pA, pB, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.All{q, A, B}, et) : Within(_, ks)
      Bo.and.i(Sl.Term.within(A, ks), Sl.Term.within(B, ks), typed_within(ds, ks, hw, G, A, Th.Term.kindof(q, Th.Term.T1()), pA), typed_within(ds, ks, hw, Con{A, G}, B, Th.Term.T1(), pB))
    case Th.Typed.lam{+q, p, A, B, +f, el, pd, pf, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et) : Within(_, ks)
      typed_within(ds, ks, hw, Con{A, G}, f, B, pf)
    case Th.Typed.app{+q, +f, +x, A, B, pf, px, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Within(_, ks)
      Bo.and.i(Sl.Term.within(f, ks), Sl.Term.within(x, ks), typed_within(ds, ks, hw, G, f, Bk.Term.All{q, A, B}, pf), typed_within(ds, ks, hw, G, x, A, px))
    case Th.Typed.sig{+q, +A, +B, g, pA, pB, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Sig{q, A, B}, et) : Within(_, ks)
      Bo.and.i(Sl.Term.within(A, ks), Sl.Term.within(B, ks), typed_within(ds, ks, hw, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA), typed_within(ds, ks, hw, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB))
    case Th.Typed.tup{+q, +a, +b, A, B, pa, pb, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Within(_, ks)
      Bo.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), typed_within(ds, ks, hw, G, a, A, pa), typed_within(ds, ks, hw, G, b, Ev.Term.inst(B, a), pb))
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
      Bo.and.i(Sl.Term.within(h, ks), Sl.Term.within(m, ks), typed_within(ds, ks, hw, G, h, Ev.Term.inst(P, Bk.Term.Lab{k}), ph), typed_within(ds, ks, hw, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ns, k)}, P}, pm))
    case Th.Typed.efq{q, P, el, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : Within(_, ks)
      {==}
    case Th.Typed.eql{+a, +b, +A, pA, pa, pb, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, A}, et) : Within(_, ks)
      Bo.and.i(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(A, ks), Bo.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), typed_within(ds, ks, hw, G, a, A, pa), typed_within(ds, ks, hw, G, b, A, pb)), typed_within(ds, ks, hw, G, A, Th.Term.T1(), pA))
    case Th.Typed.rfl{a, b, A, c, et, eT}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : Within(_, ks)
      {==}
    case Th.Typed.rwt{+e, +P, +f, a, b, A, pe, pP, pt, pf, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et) : Within(_, ks)
      Bo.and.i(Bool.and(Sl.Term.within(e, ks), Sl.Term.within(P, ks)), Sl.Term.within(f, ks), Bo.and.i(Sl.Term.within(e, ks), Sl.Term.within(P, ks), typed_within(ds, ks, hw, G, e, Bk.Term.Eql{a, b, A}, pe), typed_within(ds, ks, hw, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P, Th.Term.T1(), pP)), typed_within(ds, ks, hw, G, f, Ev.Term.inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a), pf))
    case Th.Typed.conv{U, p, c}:
      typed_within(ds, ks, hw, G, t, U, p)
    case Th.Typed.ann{+x, pT, px, +et}:
      ann_within(ks, t, x, T, et, typed_within(ds, ks, hw, G, x, T, px), typed_within(ds, ks, hw, G, T, Th.Term.T1(), pT))

# Without some names
# ------------------

def out_step(m: Bool, b: Bool, +j: Name(), -more: Names(), +k: Name(), h: Bo.True(Bool.or(b, Th.Names.has(more, k))), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, +gone: Ctx.Marks(),
  em: {Y.Marks.has(j, gone) == m : Bool}, hg: Bo.False(Y.Marks.has(k, gone)), -js: Names(), ih: Bo.True(Th.Names.has(more, k)) -> Bo.True(Th.Names.has(js, k))) ->
  Bo.True(Th.Names.has(E.Names.out.if(m, j, js), k)):
  match m b:
    case True{} True{}:
      K.ff(Bo.True(Th.Names.has(js, k)), (%hg : Bo.True(_); %Np.name.eq(j, k, eb) : Bo.True(Y.Marks.has(_, gone)); em))
    case True{} False{}:
      ih(h)
    case False{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : Bo.True(Bool.or(_, Th.Names.has(js, k)))
      {==}
    case False{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : Bo.True(Bool.or(_, Th.Names.has(js, k)))
      ih(h)

# each name of ks that is not in gone is in the rest
def out_has(ks: Names(), +gone: Ctx.Marks(), +k: Name(), h: Bo.True(Th.Names.has(ks, k)), +hg: Bo.False(Y.Marks.has(k, gone))) -> Bo.True(Th.Names.has(E.Names.out(ks, gone), k)):
  match ks:
    case Nil{}:
      h
    case Con{+j, +more}:
      out_step(Y.Marks.has(j, gone), Sd.Name.is_eq(j, k), j, more, k, h, {==}, gone, {==}, hg, E.Names.out(more, gone), x => out_has(more, gone, k, x, hg))

def out_ref(+ks: Names(), +gone: Ctx.Marks(), +cq: Names(), +eq: {cq == E.Names.out(ks, gone) : Names()}, +k: Name(),
  +hw: Bo.True(Th.Names.has(ks, k)), +hg: Bo.False(Y.Marks.has(k, gone))) -> Bo.True(Th.Names.has(cq, k)):
  %Equal.sym(Names(), cq, E.Names.out(ks, gone), eq) : Bo.True(Th.Names.has(_, k))
  out_has(ks, gone, k, hw, hg)

def within_rest(t: Bk.Term, +ks: Names(), +gone: Ctx.Marks(), +w: Within(t, ks), +h: Bo.False(E.Term.hits(t, gone))) -> Within(t, E.Names.out(ks, gone)):
  Tr.with_term(t, u => @+w0: Within(u, ks) -> @+h0: Bo.False(E.Term.hits(u, gone)) -> Within(u, E.Names.out(ks, gone)), +u => +w0 => +h0 =>
    (%Equal.sym(Bool, Sl.Term.within(u, E.Names.out(ks, gone)), Tr.rand(~Names(), ~False{}, ~(ks0 => k => Th.Names.has(ks0, k)), E.Names.out(ks, gone), Tr.rtree(u)), Tr.within_eq(E.Names.out(ks, gone), u)) : Bo.True(_)
      Tr.rand_no_or_imp(~Names(), ~Ctx.Marks(), ~Names(), ~(ks0 => g0 => cq => {cq == E.Names.out(ks0, g0) : Names()}), ~False{}, ~False{},
        ~(ks0 => k => Th.Names.has(ks0, k)), ~(g0 => k => Y.Marks.has(k, g0)), ~(ks0 => k => Th.Names.has(ks0, k)),
        ~(b => Bo.True(b)), ~out_ref,
        {==}, ks, gone, E.Names.out(ks, gone), {==}, Tr.rtree(u), (%Tr.within_eq(ks, u) : Bo.True(_); w0), (%Tr.hits_eq(gone, u) : Bo.False(_); h0))))(w, h)

# a term that names only js, of which none is in gone, does not name one in gone
def Apart(js: Names(), gone: Ctx.Marks()) -> Data:
  Sp.Every(Name(), js, k => Bo.False(Y.Marks.has(k, gone)))

def every_step(b: Bool, +j: Name(), +more: Names(), +k: Name(), -P: Name() -> Data, p: P(j), h: Bo.True(Bool.or(b, Th.Names.has(more, k))), eb: {Sd.Name.is_eq(j, k) == b : Bool},
  go: Bo.True(Th.Names.has(more, k)) -> P(k)) -> P(k):
  match b:
    case True{}:
      %Np.name.eq(j, k, eb) : P(_)
      p
    case False{}:
      go(h)

def every_has(ks: Names(), +k: Name(), -P: Name() -> Data, e: Sp.Every(Name(), ks, P), h: Bo.True(Th.Names.has(ks, k))) -> P(k):
  match ks e:
    case Nil{} _:
      K.ff(P(k), h)
    case Con{+j, +more} Sp.And{p, e}:
      every_step(Sd.Name.is_eq(j, k), j, more, k, P, p, h, {==}, x => every_has(more, k, P, e, x))

def no_hits(t: Bk.Term, +ks: Names(), +gone: Ctx.Marks(), +r: Apart(ks, gone), +w: Within(t, ks)) -> Bo.False(E.Term.hits(t, gone)):
  Tr.with_term(t, u => @+w0: Within(u, ks) -> Bo.False(E.Term.hits(u, gone)), +u => +w0 =>
    (%Equal.sym(Bool, E.Term.hits(u, gone), Tr.ror(~Ctx.Marks(), ~(g0 => k => Y.Marks.has(k, g0)), gone, Tr.rtree(u)), Tr.hits_eq(gone, u)) : Bo.False(_)
      Tr.rand_to_no_or(~Names(), ~Ctx.Marks(), ~(ks0 => g0 => Apart(ks0, g0)), ~False{}, ~(ks0 => k => Th.Names.has(ks0, k)), ~(g0 => k => Y.Marks.has(k, g0)),
        ~(ks0 => g0 => ar => k => hw => every_has(ks0, k, j => Bo.False(Y.Marks.has(j, g0)), ar, hw)),
        ks, gone, r, Tr.rtree(u), (%Tr.within_eq(ks, u) : Bo.True(_); w0))))(w)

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
def def_within(+ds: Ctx.Defs(), +ks: Names(), +hw: Bo.True(Th.Names.within(Sl.Defs.names(ds), ks)), -k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, x: Th.Def.Typed<ds, Bk.Def{k, T, v, o}>) -> Sp.And<Within(T, ks), Within(v, ks)>:
  match x:
    case Th.Def.Typed{k2, T2, v2, o2, pT, pv, ec, +ed}:
      +eT = Equal.cong(Bk.Def, Bk.Term, d => type_at(d), Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, ed)
      +ev = Equal.cong(Bk.Def, Bk.Term, d => body_at(d), Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, ed)
      Sp.And{
        (%Equal.sym(Bk.Term, T, T2, eT) : Within(_, ks); typed_within(ds, ks, hw, Nil{}, T2, Th.Term.T1(), pT)),
        (%Equal.sym(Bk.Term, v, v2, ev) : Within(_, ks); typed_within(ds, ks, hw, Nil{}, v2, T2, pv))}
