import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../turns.bend as T
import ../rest.bend as Y
import ./ones_known.bend as Ok
import ./run_clear.bend as Cr
import ./solver_failed.bend as Fd
import ./solver_fill.bend as Fi
import ./solver_hints.bend as H
import ./solver_plain.bend as Pl
import ./solver_part.bend as Pt

# The hints of a try with holes that have no body
# ===============================================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# A def is opaque as in the book
# ------------------------------

def has_not(b: Bool, c: Bool, eb: {b == False{} : Bool}, ec: {c == True{} : Bool}, e: {b == c : Bool}) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, c, False{}, Equal.sym(Bool, c, True{}, ec), Equal.trans(Bool, c, b, False{}, Equal.sym(Bool, b, c, e), eb)))

def opaque_out(b: Bool, +n: Fi.Name(), +k: Fi.Name(), +js: Fi.Names(), +o: Bool, +r: Bool, eb: {Sd.Name.is_eq(k, n) == b : Bool}, hn: {Th.Names.has(js, n) == False{} : Bool}, hk: Is(Th.Names.has(js, k))) -> {r == Bool.or(Bool.and(Bool.or(b, False{}), o), r) : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({r == Bool.or(o, r) : Bool}, has_not(Th.Names.has(js, n), Th.Names.has(js, k), hn, hk, Equal.cong(Fi.Name(), Bool, x => Th.Names.has(js, x), n, k, Equal.sym(Fi.Name(), k, n, Np.name.eq(k, n, eb)))))

def opaque_keep_if(b: Bool, +n: Fi.Name(), +t: Bk.Term, +v: Bk.Term, +o: Bool, +k: Fi.Name(), +js: Fi.Names(), +kept: Fi.Defs(), +r: Bool, eb: {Th.Names.has(js, n) == b : Bool}, hk: Is(Th.Names.has(js, k)), ih: {Sl.Defs.is_opaque(kept, k) == r : Bool}) -> {Sl.Defs.is_opaque(D.Defs.keep.if(b, Bk.Def{n, t, v, o}, kept), k) == Bool.or(Bool.and(Bool.or(Sd.Name.is_eq(k, n), False{}), o), r) : Bool}:
  match b:
    case True{}: Equal.cong(Bool, Bool, x => Bool.or(Bool.and(Bool.or(Sd.Name.is_eq(k, n), False{}), o), x), Sl.Defs.is_opaque(kept, k), r, ih)
    case False{}: Equal.trans(Bool, Sl.Defs.is_opaque(kept, k), r, Bool.or(Bool.and(Bool.or(Sd.Name.is_eq(k, n), False{}), o), r), ih, opaque_out(Sd.Name.is_eq(k, n), n, k, js, o, r, {==}, eb, hk))

def opaque_keep(ds: Fi.Defs(), +js: Fi.Names(), +k: Fi.Name(), +hk: Is(Th.Names.has(js, k))) -> {Sl.Defs.is_opaque(D.Defs.keep(ds, js), k) == Sl.Defs.is_opaque(ds, k) : Bool}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+n, +t, +v, +o}, +rest}: opaque_keep_if(Th.Names.has(js, n), n, t, v, o, k, js, D.Defs.keep(rest, js), Sl.Defs.is_opaque(rest, k), {==}, hk, opaque_keep(rest, js, k, hk))

def opaque_fill(ds: Fi.Defs(), +open: Fi.Names(), +w: Fi.World(), +k: Fi.Name()) -> {Sl.Defs.is_opaque(D.Defs.fill(ds, open, w), k) == Sl.Defs.is_opaque(ds, k) : Bool}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+n, +t, +v, +o}, +rest}: Equal.cong(Bool, Bool, x => Bool.or(Bool.and(Bool.or(Sd.Name.is_eq(k, n), False{}), o), x), Sl.Defs.is_opaque(D.Defs.fill(rest, open, w), k), Sl.Defs.is_opaque(rest, k), opaque_fill(rest, open, w, k))

def opaque_book(i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +k: Fi.Name(), +hk: Is(Th.Names.has(ks, k))) -> {Sl.Defs.is_opaque(H.Kept(i, w, ks), k) == Sl.Defs.is_opaque(Sl.Instance.book(i), k) : Bool}:
  match i:
    case D.Instance{+book, +open}: Equal.trans(Bool, Sl.Defs.is_opaque(D.Defs.keep(D.Defs.fill(book, open, w), ks), k), Sl.Defs.is_opaque(D.Defs.fill(book, open, w), k), Sl.Defs.is_opaque(book, k), opaque_keep(D.Defs.fill(book, open, w), ks, k, hk), opaque_fill(book, open, w, k))

# The part with the heads is closed too
# -------------------------------------

def headed_one(b: Bool, +plain: Bool, +k: Fi.Name(), +t: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Fi.Defs(), +js: Fi.Names(), hk: Is(Th.Names.has(js, k)), ht: Is(Sl.Term.within(t, js)), hv: Is(Sl.Term.within(v, js)), h: Is(Sl.Defs.within(rest, js))) -> Is(Sl.Defs.within(Con{Sl.Def.headed(b, plain, k, t, v, o), rest}, js)):
  match b:
    case True{}: K.and.i(Bool.and(Sl.Term.within(t, js), Th.Names.has(js, k)), Sl.Defs.within(rest, js), K.and.i(Sl.Term.within(t, js), Th.Names.has(js, k), ht, hk), h)
    case False{}: K.and.i(Bool.and(Sl.Term.within(t, js), Sl.Term.within(v, js)), Sl.Defs.within(rest, js), K.and.i(Sl.Term.within(t, js), Sl.Term.within(v, js), ht, hv), h)

def headed_within(ds: Fi.Defs(), +hs: Fi.Names(), +plain: Bool, +js: Fi.Names(), +hn: Is(Th.Names.within(Sl.Defs.names(ds), js)), +h: Is(Sl.Defs.within(ds, js))) -> Is(Sl.Defs.within(Sl.Defs.headed(ds, hs, plain), js)):
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+k, +t, +v, +o}, +rest}:
      +a = Sl.Term.within(t, js)
      +b = Sl.Term.within(v, js)
      +c = Sl.Defs.within(rest, js)
      +hab = K.and.l(Bool.and(a, b), c, h)
      headed_one(Th.Names.has(hs, k), plain, k, t, v, o, Sl.Defs.headed(rest, hs, plain), js, K.and.l(Th.Names.has(js, k), Th.Names.within(Sl.Defs.names(rest), js), hn), K.and.l(a, b, hab), K.and.r(a, b, hab), headed_within(rest, hs, plain, js, K.and.r(Th.Names.has(js, k), Th.Names.within(Sl.Defs.names(rest), js), hn), K.and.r(Bool.and(a, b), c, h)))

# The hints
# ---------

def not_of(b: Bool, e: {b == False{} : Bool}) -> Is(Bool.not(b)):
  match b:
    case True{}: K.ft(Is(False{}), e)
    case False{}: {==}

def heads_fit(i: D.Instance, +hs: Fi.Names(), +k: Fi.Name(), hk: Pl.Not(hs, k), ho: Pl.In(hs, Sl.Instance.open(i)), hb: Pl.In(hs, Sl.Defs.names(Sl.Instance.book(i)))) -> Is(Sl.Heads.fit(i, hs, k)):
  match i:
    case D.Instance{+book, +open}: K.and.i(Bool.and(Bool.not(Th.Names.has(hs, k)), Th.Names.within(hs, open)), Th.Names.within(hs, Sl.Defs.names(book)), K.and.i(Bool.not(Th.Names.has(hs, k)), Th.Names.within(hs, open), not_of(Th.Names.has(hs, k), hk), ho), hb)

def pick_same(b: Bool, c: Bool, h: Is(Bool.pick(Bool, b, c, Bool.not(c)))) -> {b == c : Bool}:
  match b c:
    case True{} True{}: {==}
    case True{} False{}: K.ff({True{} == False{} : Bool}, h)
    case False{} True{}: K.ff({False{} == True{} : Bool}, h)
    case False{} False{}: {==}

def headed_name(b: Bool, +plain: Bool, +k: Fi.Name(), +t: Bk.Term, +v: Bk.Term, +o: Bool, -a: Fi.Defs(), -ns: Fi.Names(), ih: {Sl.Defs.names(a) == ns : Fi.Names()}) -> {Sl.Defs.names(Con{Sl.Def.headed(b, plain, k, t, v, o), a}) == Con{k, ns} : Fi.Names()}:
  match b:
    case True{}: Equal.cong(Fi.Names(), Fi.Names(), x => Con{k, x}, Sl.Defs.names(a), ns, ih)
    case False{}: Equal.cong(Fi.Names(), Fi.Names(), x => Con{k, x}, Sl.Defs.names(a), ns, ih)

def headed_names(ds: Fi.Defs(), +hs: Fi.Names(), +plain: Bool) -> {Sl.Defs.names(Sl.Defs.headed(ds, hs, plain)) == Sl.Defs.names(ds) : Fi.Names()}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+k, +t, +v, +o}, +rest}: headed_name(Th.Names.has(hs, k), plain, k, t, v, o, Sl.Defs.headed(rest, hs, plain), Sl.Defs.names(rest), headed_names(rest, hs, plain))

# js: the names that the part comes to
type Part<-i: D.Instance, -w: Fi.World(), -ks: Fi.Names(), -hs: Fi.Names(), -js: Fi.Names()> is Data:
  Part{
    ho: Pl.In(hs, Sl.Instance.open(i)), hb: Pl.In(hs, Sl.Defs.names(Sl.Instance.book(i))), ej: {H.Kept(i, w, ks) == H.Kept(i, w, js) : Fi.Defs()}, hj: Is(Sl.Defs.within(H.Kept(i, w, js), js)),
    fit: Is(Sl.Choices.fit(V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), Sl.Instance.open(i), Sl.Defs.names(Sl.Instance.book(i))))}

def at_in(+i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +plain: Bool, +j: Nat, +k: Fi.Name(), at: Sp.Def.At<Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, k>) -> Is(Th.Names.has(ks, k)):
  match at:
    case Sp.Def.At{d, get, name}: Ok.keep_name(D.Instance.fill(i, w), ks, k, (%headed_names(H.Kept(i, w, ks), hs, plain) : Is(Th.Names.has(_, k)); Ok.names_there(Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, k, d, name, get)))

def fits_same(plain: Bool, +ds: Fi.Defs(), +k: Fi.Name(), h: Is(T.Opaque.fits(plain, ds, k))) -> {plain == Sl.Defs.is_opaque(ds, k) : Bool}:
  match plain:
    case True{}: Equal.sym(Bool, Sl.Defs.is_opaque(ds, k), True{}, h)
    case False{}: pick_same(False{}, Sl.Defs.is_opaque(ds, k), h)

def one_said(+i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +js: Fi.Names(), +plain: Bool, +j: Nat, +k: Fi.Name(), +b: Word(8n), +p: Part<i, w, ks, hs, js>, +hk: Pl.Not(hs, k), hn: Is(Th.Names.has(ks, k)), hp: Is(T.Opaque.fits(plain, H.Kept(i, w, ks), k)), +at: Sp.Def.At<Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, k>, +told: Sl.Told<Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, b>) -> Sp.Headed.Of<i, V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, k, b>:
  match p:
    case Part{+ho, +hb, +ej, +hj, +fit}:
      +open = Sl.Instance.open(i)
      +ep : {plain == Sl.Defs.is_opaque(Sl.Instance.book(i), k) : Bool} = Equal.trans(Bool, plain, Sl.Defs.is_opaque(H.Kept(i, w, ks), k), Sl.Defs.is_opaque(Sl.Instance.book(i), k), fits_same(plain, H.Kept(i, w, ks), k, hp), opaque_book(i, w, ks, k, hn))
      Sp.Headed.Of{w, js, j, headed_within(H.Kept(i, w, js), hs, Sl.Defs.is_opaque(Sl.Instance.book(i), k), js, Pt.keep_names(D.Instance.fill(i, w), js), hj),
        Equal.cong(Fi.Defs(), Fi.Choices(), x => V.Choices.of(x, V.Names.left(open, hs)), H.Kept(i, w, ks), H.Kept(i, w, js), ej), fit, heads_fit(i, hs, k, hk, ho, hb),
        (%ep : Sp.Def.At<Sl.Defs.headed(H.Kept(i, w, js), hs, _), j, k>; %ej : Sp.Def.At<Sl.Defs.headed(_, hs, plain), j, k>; at),
        (%ep : Sl.Told<Sl.Defs.headed(H.Kept(i, w, js), hs, _), j, b>; %ej : Sl.Told<Sl.Defs.headed(_, hs, plain), j, b>; told)}

def put_ok(ok: Bool, r: Bool, o: Bool, +i: D.Instance, -cs: Fi.Choices(), -hs: Fi.Names(), -k: Fi.Name(), +b: Word(8n), -rest: List<&2, Sl.Hint>, e: {Bool.and(r, o) == ok : Bool}, er: {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == r : Bool}, go: Is(o) -> Sp.Headed.Of<i, cs, hs, k, b>, h: H.Listed(i, rest)) -> H.Listed(i, T.Headed.put(ok, cs, hs, k, b, rest)):
  match ok r o:
    case False{} _ _: h
    case True{} False{} _: K.ff(H.Listed(i, Con{Sl.Hint.headed{cs, hs, k, b}, rest}), e)
    case True{} True{} False{}: K.ff(H.Listed(i, Con{Sl.Hint.headed{cs, hs, k, b}, rest}), e)
    case True{} True{} True{}: Sp.And{Sp.And{er, go({==})}, h}

def fits_and(r: Bool, +plain: Bool, +ds: Fi.Defs(), +k: Fi.Name()) -> {Bool.and(r, T.Opaque.fits(plain, ds, k)) == T.Headed.fits(r, plain, ds, k) : Bool}:
  match r:
    case True{}: {==}
    case False{}: {==}

def Whys(-ds: Fi.Defs(), why: List<&2, V.Why>) -> Data:
  Sp.Every(V.Why, why, y => Sp.Why.Ok(ds, y))

def headed_if(c: Bool, +i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +js: Fi.Names(), +plain: Bool, +p: Part<i, w, ks, hs, js>, +j: Nat, +k: Fi.Name(), +b: Word(8n), +more: List<&2, V.Why>, +rest: List<&2, Sl.Hint>, ec: {Th.Names.has(hs, k) == c : Bool}, h: H.Listed(i, rest), +at: Sp.Def.At<Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, k>, +told: Sl.Told<Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, b>, go: @+rest: List<&2, Sl.Hint> -> H.Listed(i, rest) -> H.Listed(i, T.Whys.headed(T.Whys.out(more, hs), V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, plain, H.Kept(i, w, ks), rest))) -> H.Listed(i, T.Whys.headed(T.Whys.out.if(c, V.Why{j, k, b}, T.Whys.out(more, hs)), V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, plain, H.Kept(i, w, ks), rest)):
  match c:
    case True{}: go(rest, h)
    case False{}:
      +cs = V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs))
      +r = Sl.Letter.refuses(Sd.Byte.to_u32(b))
      +o = T.Opaque.fits(plain, H.Kept(i, w, ks), k)
      go(T.Headed.put(T.Headed.fits(r, plain, H.Kept(i, w, ks), k), cs, hs, k, b, rest), put_ok(T.Headed.fits(r, plain, H.Kept(i, w, ks), k), r, o, i, cs, hs, k, b, rest, fits_and(r, plain, H.Kept(i, w, ks), k), {==}, y => one_said(i, w, ks, hs, js, plain, j, k, b, p, ec, at_in(i, w, ks, hs, plain, j, k, at), y, at, told), h))

def headed_all(why: List<&2, V.Why>, +i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +js: Fi.Names(), +plain: Bool, +p: Part<i, w, ks, hs, js>, +rest: List<&2, Sl.Hint>, h: H.Listed(i, rest), x: Whys(Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), why)) -> H.Listed(i, T.Whys.headed(T.Whys.out(why, hs), V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, plain, H.Kept(i, w, ks), rest)):
  match why x:
    case Nil{} _: h
    case Con{V.Why{+j, +k, +b}, +more} Sp.And{Sp.And{+at, Sp.And{_, +told}}, xs}: headed_if(Th.Names.has(hs, k), i, w, ks, hs, js, plain, p, j, k, b, more, rest, {==}, h, at, told, +rest => h => headed_all(more, i, w, ks, hs, js, plain, p, rest, h, xs))

def fit_if(b: Bool, +why: List<&2, V.Why>, +i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +plain: Bool, +c: Is(H.Closed(i, w, ks)), ho: Pl.In(hs, Sl.Instance.open(i)), hb: Pl.In(hs, Sl.Defs.names(Sl.Instance.book(i))), +hi: Pl.In(Sl.Defs.names(H.Kept(i, w, ks)), Sl.Defs.names(Sl.Instance.book(i))), +e: {Sl.Choices.fit(V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), Sl.Instance.open(i), Sl.Defs.names(H.Kept(i, w, ks))) == b : Bool}, x: Whys(Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), why)) -> H.Listed(i, T.Whys.hints.if(b, T.Whys.out(why, hs), V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, plain, H.Kept(i, w, ks))):
  match b:
    case False{}: Unit{}
    case True{}:
      +js = H.Outer(i, w, ks)
      headed_all(why, i, w, ks, hs, js, plain, Part{ho, hb, H.outer_keep(i, w, ks), (%H.outer_keep(i, w, ks) : Is(Sl.Defs.within(_, js)); H.outer_within(i, w, ks, c)), Fd.fit_more(V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), Sl.Instance.open(i), Sl.Defs.names(H.Kept(i, w, ks)), Sl.Defs.names(Sl.Instance.book(i)), hi, e)}, Nil{}, Unit{}, x)

# what the core said of the part with the heads
def hints_ok(+why: List<&2, V.Why>, +i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +plain: Bool, +c: Is(H.Closed(i, w, ks)), ho: Pl.In(hs, Sl.Instance.open(i)), hb: Pl.In(hs, Sl.Defs.names(Sl.Instance.book(i))), +hi: Pl.In(Sl.Defs.names(H.Kept(i, w, ks)), Sl.Defs.names(Sl.Instance.book(i))), x: Whys(Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), why)) -> H.Listed(i, T.Whys.hints(T.Whys.out(why, hs), hs, plain, H.Kept(i, w, ks), Sl.Instance.open(i))):
  fit_if(Sl.Choices.fit(V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), Sl.Instance.open(i), Sl.Defs.names(H.Kept(i, w, ks))), why, i, w, ks, hs, plain, c, ho, hb, hi, {==}, x)
