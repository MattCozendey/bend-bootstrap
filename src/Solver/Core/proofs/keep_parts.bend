import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ../shelf.bend as Sh
import ./solver_check.bend as Ck
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ./edit_fill.bend as Fl
import ./edit_stay.bend as St
import ./edit_users.bend as Eu
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# What is known stays known over a change
# =======================================
#
# The defs of the names ks name only names of ks, and the changed def n is not one of them. Then each name of ks that a
# part has is in a part after the change.

def Defs() -> Data:
  List<&2, Bk.Def>

def Parts() -> Data:
  List<&2, V.Part>

def one_stays(ps: Parts(), +f: Defs(), +n: R.Name(), +ks: R.Names(), +j: R.Name(), +hc: St.Closed(f, ks), +hn: K.No(Th.Names.has(ks, n)), +hj: K.Yes(Th.Names.has(ks, j)), ms: Sp.Every(V.Part, ps, Sp.Part.Marked), h: K.Yes(V.Parts.has(ps, j))) ->
  K.Yes(V.Parts.has(E.Parts.change(ps, f, n), j)):
  match ps ms:
    case Nil{} _:
      h
    case Con{V.Part{+ks0, +s}, +more} Sp.And{+m, +mm}:
      +t2 = V.Part.has(V.Part{ks0, s}, j)
      +t1 = E.Parts.change(more, f, n)
      By.bool.of(t2, a => @h2: K.Yes(Bool.or(a, V.Parts.has(more, j))) -> K.Yes(V.Parts.has(E.Part.change(Y.Marks.has(n, s), V.Part{ks0, s}, f, n, t1), j)), +ea => h2 => By.bool(Y.Marks.has(n, s), b => K.Yes(V.Parts.has(E.Part.change(b, V.Part{ks0, s}, f, n, t1), j)), (%Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks0), m) : K.Yes(V.Parts.has(E.Parts.put(E.Names.out(ks0, Lf.Went(Sh.Defs.part(f, _), n)), t1), j)); %Equal.sym(Defs(), Sh.Defs.part(f, V.Marks.of(ks0)), D.Defs.keep(f, ks0), Ck.part_keep(f, ks0)) : K.Yes(V.Parts.has(E.Parts.put(E.Names.out(ks0, Lf.Went(_, n)), t1), j)); St.put_new(E.Names.out(ks0, Lf.Went(D.Defs.keep(f, ks0), n)), t1, j, St.stays(f, ks0, Y.Marks.put(n, Nm.Trie.empty{}), ks, j, hc, (+xs2 = ks; Lf.apart_put(xs2, n, Nm.Trie.empty{}, Lf.apart_empty(xs2), hn)), hj, (%Ck.marks(ks0, j) : K.Yes(_); %m : K.Yes(Y.Marks.has(j, _)); ea)))), (%Equal.sym(Bool, t2, True{}, ea) : K.Yes(Bool.or(_, V.Parts.has(t1, j))); {==})), ea => +h2 => (+t3 = one_stays(more, f, n, ks, j, hc, hn, hj, mm, h2); By.bool(Y.Marks.has(n, s), b2 => K.Yes(V.Parts.has(E.Part.change(b2, V.Part{ks0, s}, f, n, t1), j)), St.put_old(E.Names.out(ks0, Lf.Went(Sh.Defs.part(f, s), n)), t1, j, t3), (%Equal.sym(Bool, V.Parts.has(t1, j), True{}, t3) : K.Yes(Bool.or(t2, _)); K.or.t(t2)))))(h)

# js: the names that a question asks for
def all_stay(js: R.Names(), +ps: Parts(), +f: Defs(), +n: R.Name(), +ks: R.Names(), +hc: St.Closed(f, ks), +hn: K.No(Th.Names.has(ks, n)), +hj: K.Yes(Th.Names.within(js, ks)), +ms: Sp.Every(V.Part, ps, Sp.Part.Marked), +h: K.Yes(V.Parts.all(js, ps))) ->
  K.Yes(V.Parts.all(js, E.Parts.change(ps, f, n))):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(V.Parts.has(E.Parts.change(ps, f, n), j), V.Parts.all(more, E.Parts.change(ps, f, n)),
        one_stays(ps, f, n, ks, j, hc, hn, K.and.l(Th.Names.has(ks, j), Th.Names.within(more, ks), hj), ms, K.and.l(V.Parts.has(ps, j), V.Parts.all(more, ps), h)),
        all_stay(more, ps, f, n, ks, hc, hn, K.and.r(Th.Names.has(ks, j), Th.Names.within(more, ks), hj), ms, K.and.r(V.Parts.has(ps, j), V.Parts.all(more, ps), h)))

def one_less(ps: Parts(), +n: R.Name(), +g: Lf.Gone(), +j: R.Name(), +hg: K.No(Y.Marks.has(j, g)), ms: Sp.Every(V.Part, ps, Sp.Part.Marked), h: K.Yes(V.Parts.has(ps, j))) -> K.Yes(V.Parts.has(E.Parts.less(ps, n, g), j)):
  match ps ms:
    case Nil{} _:
      h
    case Con{V.Part{+ks0, +s}, +more} Sp.And{m, +mm}:
      +t2 = V.Part.has(V.Part{ks0, s}, j)
      +t1 = E.Parts.less(more, n, g)
      By.bool.of(t2, a => @h2: K.Yes(Bool.or(a, V.Parts.has(more, j))) -> K.Yes(V.Parts.has(E.Part.less(Y.Marks.has(n, s), V.Part{ks0, s}, g, t1), j)), +ea => h2 => By.bool(Y.Marks.has(n, s), b2 => K.Yes(V.Parts.has(E.Part.less(b2, V.Part{ks0, s}, g, t1), j)), St.put_new(E.Names.out(ks0, g), t1, j, R.out_has(ks0, g, j, (%Ck.marks(ks0, j) : K.Yes(_); %m : K.Yes(Y.Marks.has(j, _)); ea), hg)), (%Equal.sym(Bool, t2, True{}, ea) : K.Yes(Bool.or(_, V.Parts.has(t1, j))); {==})), ea => +h2 => By.bool(Y.Marks.has(n, s), b => K.Yes(V.Parts.has(E.Part.less(b, V.Part{ks0, s}, g, t1), j)), St.put_old(E.Names.out(ks0, g), t1, j, one_less(more, n, g, j, hg, mm, h2)), (%Equal.sym(Bool, V.Parts.has(t1, j), True{}, one_less(more, n, g, j, hg, mm, h2)) : K.Yes(Bool.or(t2, _)); K.or.t(t2))))(h)

def all_less(js: R.Names(), +ps: Parts(), +n: R.Name(), +g: Lf.Gone(), +ks: R.Names(), +ha: R.Apart(ks, g), +hj: K.Yes(Th.Names.within(js, ks)), +ms: Sp.Every(V.Part, ps, Sp.Part.Marked), +h: K.Yes(V.Parts.all(js, ps))) -> K.Yes(V.Parts.all(js, E.Parts.less(ps, n, g))):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(V.Parts.has(E.Parts.less(ps, n, g), j), V.Parts.all(more, E.Parts.less(ps, n, g)),
        one_less(ps, n, g, j, R.every_has(ks, j, k => K.No(Y.Marks.has(k, g)), ha, K.and.l(Th.Names.has(ks, j), Th.Names.within(more, ks), hj)), ms, K.and.l(V.Parts.has(ps, j), V.Parts.all(more, ps), h)),
        all_less(more, ps, n, g, ks, ha, K.and.r(Th.Names.has(ks, j), Th.Names.within(more, ks), hj), ms, K.and.r(V.Parts.has(ps, j), V.Parts.all(more, ps), h)))

def all_out(m: Maybe<&2, Lf.Gone()>, +js: R.Names(), +ps: Parts(), +f: Defs(), +n: R.Name(), +x: Sh.Shelf, +ex: Sp.Shelf.For<x, f>, em: {Sh.Shelf.gone(x, n) == m : Maybe<&2, Lf.Gone()>}, +ks: R.Names(), +hc: St.Closed(f, ks), +hn: K.No(Th.Names.has(ks, n)), +hj: K.Yes(Th.Names.within(js, ks)),
  +ms: Sp.Every(V.Part, ps, Sp.Part.Marked), +h: K.Yes(V.Parts.all(js, ps))) -> K.Yes(V.Parts.all(js, E.Parts.out(m, ps, f, n))):
  match m:
    case Some{+g}:
      all_less(js, ps, n, g, ks, Eu.apart(x, f, ex, ks, hc, n, hn, g, Eu.walk(x, n, g, em)), hj, ms, h)
    case None{}:
      all_stay(js, ps, f, n, ks, hc, hn, hj, ms, h)

def get_named(ds: Defs(), +k: R.Name()) -> {Te.is_some.of2(ds, k) == Te.has.names(ds, k) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool(Sd.Name.is_eq(n, k), b => {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k))) == Bool.or(b, Te.has.names(rest, k)) : Bool}, {==}, get_named(rest, k))

def all_named(js: R.Names(), +ds: Defs(), +n: R.Name(), +ds2: Defs(), +x: Fl.Changed<ds, n, ds2>, +ks: R.Names(), +hn: K.No(Th.Names.has(ks, n)), +hj: K.Yes(Th.Names.within(js, ks)), +h: K.Yes(Te.within.names3(js, ds))) ->
  K.Yes(Te.within.names3(js, ds2)):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(Te.has.names(ds2, j), Te.within.names3(more, ds2),
        (%get_named(ds2, j) : K.Yes(_); %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds2, j), Ev.Book.get(ds, j), Fl.alike(ds, n, ds2, x, j, By.bool.of(Sd.Name.is_eq(n, j), b => K.No(b), eb => K.ff(K.No(True{}), (%hn : K.Yes(_); %Equal.sym(R.Name(), n, j, Np.name.eq(n, j, eb)) : K.Yes(Th.Names.has(ks, _)); K.and.l(Th.Names.has(ks, j), Th.Names.within(more, ks), hj))), eb => {==}))) : K.Yes(Maybe.is_some(&1, Bk.Def, _)); %Equal.sym(Bool, Te.is_some.of2(ds, j), Te.has.names(ds, j), get_named(ds, j)) : K.Yes(_); K.and.l(Te.has.names(ds, j), Te.within.names3(more, ds), h)),
        all_named(more, ds, n, ds2, x, ks, hn, K.and.r(Th.Names.has(ks, j), Th.Names.within(more, ks), hj), K.and.r(Te.has.names(ds, j), Te.within.names3(more, ds), h)))
