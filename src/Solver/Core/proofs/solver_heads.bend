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
import ./ones_known.bend as Ok
import ./run_clear.bend as Cr
import ./solver_failed.bend as Fd
import ./solver_fill.bend as Fi
import ./solver_hints.bend as H
import ./solver_plain.bend as Pl
import ./solver_part.bend as Pt
import ../../../Shared/proofs/split.bend as By

# The hints of a try with holes that have no body
# ===============================================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def opaque_keep(ds: Fi.Defs(), +js: Fi.Names(), +k: Fi.Name(), +hk: Is(Th.Names.has(js, k))) -> {Sl.Defs.is_opaque(D.Defs.keep(ds, js), k) == Sl.Defs.is_opaque(ds, k) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +t, +v, +o}, +rest}:
      By.bool.of(Th.Names.has(js, n), b => {Sl.Defs.is_opaque(D.Defs.keep.if(b, Bk.Def{n, t, v, o}, D.Defs.keep(rest, js)), k) == Bool.or(Bool.and(Bool.or(Sd.Name.is_eq(k, n), False{}), o), Sl.Defs.is_opaque(rest, k)) : Bool}, eb => Equal.cong(Bool, Bool, x => Bool.or(Bool.and(Bool.or(Sd.Name.is_eq(k, n), False{}), o), x), Sl.Defs.is_opaque(D.Defs.keep(rest, js), k), Sl.Defs.is_opaque(rest, k), opaque_keep(rest, js, k, hk)), eb => Equal.trans(Bool, Sl.Defs.is_opaque(D.Defs.keep(rest, js), k), Sl.Defs.is_opaque(rest, k), Bool.or(Bool.and(Bool.or(Sd.Name.is_eq(k, n), False{}), o), Sl.Defs.is_opaque(rest, k)), opaque_keep(rest, js, k, hk), By.bool.of(Sd.Name.is_eq(k, n), b2 => {Sl.Defs.is_opaque(rest, k) == Bool.or(Bool.and(Bool.or(b2, False{}), o), Sl.Defs.is_opaque(rest, k)) : Bool}, eb2 => Empty.absurd({Sl.Defs.is_opaque(rest, k) == Bool.or(o, Sl.Defs.is_opaque(rest, k)) : Bool}, K.ft(Empty, Equal.trans(Bool, True{}, Th.Names.has(js, k), False{}, Equal.sym(Bool, Th.Names.has(js, k), True{}, hk), Equal.trans(Bool, Th.Names.has(js, k), Th.Names.has(js, n), False{}, Equal.sym(Bool, Th.Names.has(js, n), Th.Names.has(js, k), Equal.cong(Fi.Name(), Bool, x2 => Th.Names.has(js, x2), n, k, Equal.sym(Fi.Name(), k, n, Np.name.eq(k, n, eb2)))), eb)))), eb2 => {==})))

def opaque_fill(ds: Fi.Defs(), +open: Fi.Names(), +w: Fi.World(), +k: Fi.Name()) -> {Sl.Defs.is_opaque(D.Defs.fill(ds, open, w), k) == Sl.Defs.is_opaque(ds, k) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, _, _, +o}, +rest}:
      Equal.cong(Bool, Bool, x => Bool.or(Bool.and(Bool.or(Sd.Name.is_eq(k, n), False{}), o), x), Sl.Defs.is_opaque(D.Defs.fill(rest, open, w), k), Sl.Defs.is_opaque(rest, k), opaque_fill(rest, open, w, k))

def headed_within(ds: Fi.Defs(), +hs: Fi.Names(), +plain: Bool, +js: Fi.Names(), +hn: Is(Th.Names.within(Sl.Defs.names(ds), js)), +h: Is(Sl.Defs.within(ds, js))) -> Is(Sl.Defs.within(Sl.Defs.headed(ds, hs, plain), js)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +t, +v, +o}, +rest}:
      +a = Sl.Term.within(t, js)
      +b = Sl.Term.within(v, js)
      +c = Sl.Defs.within(rest, js)
      +hab = K.and.l(Bool.and(a, b), c, h)
      By.bool(Th.Names.has(hs, k), b2 => Is(Sl.Defs.within(Con{Sl.Def.headed(b2, plain, k, t, v, o), Sl.Defs.headed(rest, hs, plain)}, js)), K.and.i(Bool.and(Sl.Term.within(t, js), Th.Names.has(js, k)), Sl.Defs.within(Sl.Defs.headed(rest, hs, plain), js), K.and.i(Sl.Term.within(t, js), Th.Names.has(js, k), K.and.l(a, b, hab), K.and.l(Th.Names.has(js, k), Th.Names.within(Sl.Defs.names(rest), js), hn)), headed_within(rest, hs, plain, js, K.and.r(Th.Names.has(js, k), Th.Names.within(Sl.Defs.names(rest), js), hn), K.and.r(Bool.and(a, b), c, h))), K.and.i(Bool.and(Sl.Term.within(t, js), Sl.Term.within(v, js)), Sl.Defs.within(Sl.Defs.headed(rest, hs, plain), js), K.and.i(Sl.Term.within(t, js), Sl.Term.within(v, js), K.and.l(a, b, hab), K.and.r(a, b, hab)), headed_within(rest, hs, plain, js, K.and.r(Th.Names.has(js, k), Th.Names.within(Sl.Defs.names(rest), js), hn), K.and.r(Bool.and(a, b), c, h))))

def headed_names(ds: Fi.Defs(), +hs: Fi.Names(), +plain: Bool) -> {Sl.Defs.names(Sl.Defs.headed(ds, hs, plain)) == Sl.Defs.names(ds) : Fi.Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +t, +v, +o}, +rest}:
      By.bool(Th.Names.has(hs, k), b => {Sl.Defs.names(Con{Sl.Def.headed(b, plain, k, t, v, o), Sl.Defs.headed(rest, hs, plain)}) == Con{k, Sl.Defs.names(rest)} : Fi.Names()}, Equal.cong(Fi.Names(), Fi.Names(), x => Con{k, x}, Sl.Defs.names(Sl.Defs.headed(rest, hs, plain)), Sl.Defs.names(rest), headed_names(rest, hs, plain)), Equal.cong(Fi.Names(), Fi.Names(), x => Con{k, x}, Sl.Defs.names(Sl.Defs.headed(rest, hs, plain)), Sl.Defs.names(rest), headed_names(rest, hs, plain)))

# js: the names that the part comes to
type Part<-i: D.Instance, -w: Fi.World(), -ks: Fi.Names(), -hs: Fi.Names(), -js: Fi.Names()> is Data:
  Part{
    ho: Pl.In(hs, Sl.Instance.open(i)), hb: Pl.In(hs, Sl.Defs.names(Sl.Instance.book(i))), ej: {H.Kept(i, w, ks) == H.Kept(i, w, js) : Fi.Defs()}, hj: Is(Sl.Defs.within(H.Kept(i, w, js), js)),
    fit: Is(Sl.Choices.fit(V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), Sl.Instance.open(i), Sl.Defs.names(Sl.Instance.book(i))))}

def one_said(+i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +js: Fi.Names(), +plain: Bool, +j: Nat, +k: Fi.Name(), +b: Word(8n), +p: Part<i, w, ks, hs, js>, +hk: Pl.Not(hs, k), hn: Is(Th.Names.has(ks, k)), hp: Is(Bool.pick(Bool, plain, Sl.Defs.is_opaque(H.Kept(i, w, ks), k), Bool.not(Sl.Defs.is_opaque(H.Kept(i, w, ks), k)))),
  +at: Sp.Def.At<Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, k>, +told: Sl.Told<Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, b>) -> Sp.Headed.Of<i, V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, k, b>:
  match p:
    case Part{+ho, +hb, +ej, +hj, +fit}:
      +open = Sl.Instance.open(i)
      +ep : {plain == Sl.Defs.is_opaque(Sl.Instance.book(i), k) : Bool} = Equal.trans(Bool, plain, Sl.Defs.is_opaque(H.Kept(i, w, ks), k), Sl.Defs.is_opaque(Sl.Instance.book(i), k), {\{True: \{True: h2 => {==}; \{False: h2 => K.ff({True{} == False{} : Bool}, h2); \{}}}; \{False: \{True: h2 => K.ff({False{} == True{} : Bool}, h2); \{False: h2 => {==}; \{}}}; \{}}} : @b3: Bool -> @c2: Bool -> @h2: Is(Bool.pick(Bool, b3, c2, Bool.not(c2))) -> {b3 == c2 : Bool}}(plain, Sl.Defs.is_opaque(H.Kept(i, w, ks), k), hp), {\{D.Instance: +book => +open2 => Equal.trans(Bool, Sl.Defs.is_opaque(D.Defs.keep(D.Defs.fill(book, open2, w), ks), k), Sl.Defs.is_opaque(D.Defs.fill(book, open2, w), k), Sl.Defs.is_opaque(book, k), opaque_keep(D.Defs.fill(book, open2, w), ks, k, hn), opaque_fill(book, open2, w, k)); \{}} : @i2: D.Instance -> {Sl.Defs.is_opaque(H.Kept(i2, w, ks), k) == Sl.Defs.is_opaque(Sl.Instance.book(i2), k) : Bool}}(i))
      Sp.Headed.Of{w, js, j, headed_within(H.Kept(i, w, js), hs, Sl.Defs.is_opaque(Sl.Instance.book(i), k), js, Pt.keep_names(D.Instance.fill(i, w), js), hj),
        Equal.cong(Fi.Defs(), Fi.Choices(), x => V.Choices.of(x, V.Names.left(open, hs)), H.Kept(i, w, ks), H.Kept(i, w, js), ej), fit, {\{D.Instance: +book2 => +open3 => ho2 => hb2 => K.and.i(Bool.and(Bool.not(Th.Names.has(hs, k)), Th.Names.within(hs, open3)), Th.Names.within(hs, Sl.Defs.names(book2)), K.and.i(Bool.not(Th.Names.has(hs, k)), Th.Names.within(hs, open3), By.bool(Th.Names.has(hs, k), b2 => @e: {b2 == False{} : Bool} -> Is(Bool.not(b2)), e => K.ft(Is(False{}), e), e => {==})(hk), ho2), hb2); \{}} : @i3: D.Instance -> @ho2: Pl.In(hs, Sl.Instance.open(i3)) -> @hb2: Pl.In(hs, Sl.Defs.names(Sl.Instance.book(i3))) -> Is(Sl.Heads.fit(i3, hs, k))}(i, ho, hb),
        (%ep : Sp.Def.At<Sl.Defs.headed(H.Kept(i, w, js), hs, _), j, k>; %ej : Sp.Def.At<Sl.Defs.headed(_, hs, plain), j, k>; at),
        (%ep : Sl.Told<Sl.Defs.headed(H.Kept(i, w, js), hs, _), j, b>; %ej : Sl.Told<Sl.Defs.headed(_, hs, plain), j, b>; told)}

def Whys(-ds: Fi.Defs(), why: List<&2, V.Why>) -> Data:
  Sp.Every(V.Why, why, y => Sp.Why.Ok(ds, y))

def headed_all(why: List<&2, V.Why>, +i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +js: Fi.Names(), +plain: Bool, +p: Part<i, w, ks, hs, js>, +rest: List<&2, Sl.Hint>, +h: H.Listed(i, rest), x: Whys(Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), why)) ->
  H.Listed(i, T.Whys.headed(T.Whys.out(why, hs), V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, plain, H.Kept(i, w, ks), rest)):
  match why x:
    case Nil{} _:
      h
    case Con{V.Why{+j, +k, +b}, +more} Sp.And{Sp.And{+at, Sp.And{_, +told}}, +xs}:
      By.bool.of(Th.Names.has(hs, k), c => H.Listed(i, T.Whys.headed(T.Whys.out.if(c, V.Why{j, k, b}, T.Whys.out(more, hs)), V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, plain, H.Kept(i, w, ks), rest)), ec => headed_all(more, i, w, ks, hs, js, plain, p, rest, h, xs), ec => (+cs = V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)); +r = Sl.Letter.refuses(Sd.Byte.to_u32(b)); +o = Bool.pick(Bool, plain, Sl.Defs.is_opaque(H.Kept(i, w, ks), k), Bool.not(Sl.Defs.is_opaque(H.Kept(i, w, ks), k))); headed_all(more, i, w, ks, hs, js, plain, p, T.Headed.put(Bool.and(r, o), cs, hs, k, b, rest), {\{False: _ => _ => e2 => er2 => go2 => h; \{True: \{False: _ => e2 => er2 => go2 => K.ff(H.Listed(i, Con{Sl.Hint.headed{cs, hs, k, b}, rest}), e2); \{True: \{False: e2 => er2 => go2 => K.ff(H.Listed(i, Con{Sl.Hint.headed{cs, hs, k, b}, rest}), e2); \{True: e2 => er2 => go2 => Sp.And{Sp.And{er2, go2({==})}, h}; \{}}}; \{}}}; \{}}} : @ok2: Bool -> @r2: Bool -> @o2: Bool -> @e2: {Bool.and(r2, o2) == ok2 : Bool} -> @er2: {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == r2 : Bool} -> @go2: (Is(o2) -> Sp.Headed.Of<i, cs, hs, k, b>) -> H.Listed(i, T.Headed.put(ok2, cs, hs, k, b, rest))}(Bool.and(r, o), r, o, {==}, {==}, y => one_said(i, w, ks, hs, js, plain, j, k, b, p, ec, {\{Sp.Def.At: d => get => name => Ok.keep_name(D.Instance.fill(i, w), ks, k, (%headed_names(H.Kept(i, w, ks), hs, plain) : Is(Th.Names.has(_, k)); Ok.names_there(Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, k, d, name, get))); \{}} : @at2: Sp.Def.At<Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, k> -> Is(Th.Names.has(ks, k))}(at), y, at, told)), xs)))

# what the core said of the part with the heads
def hints_ok(+why: List<&2, V.Why>, +i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +plain: Bool, +c: Is(H.Closed(i, w, ks)), ho: Pl.In(hs, Sl.Instance.open(i)), hb: Pl.In(hs, Sl.Defs.names(Sl.Instance.book(i))), +hi: Pl.In(Sl.Defs.names(H.Kept(i, w, ks)), Sl.Defs.names(Sl.Instance.book(i))),
  x: Whys(Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), why)) -> H.Listed(i, T.Whys.hints(T.Whys.out(why, hs), hs, plain, H.Kept(i, w, ks), Sl.Instance.open(i))):
  By.bool.of(Sl.Choices.fit(V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), Sl.Instance.open(i), Sl.Defs.names(H.Kept(i, w, ks))), b => H.Listed(i, T.Whys.hints.if(b, T.Whys.out(why, hs), V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, plain, H.Kept(i, w, ks))), +e => (+js = H.Outer(i, w, ks); headed_all(why, i, w, ks, hs, js, plain, Part{ho, hb, H.outer_keep(i, w, ks), (%H.outer_keep(i, w, ks) : Is(Sl.Defs.within(_, js)); H.outer_within(i, w, ks, c)), Fd.fit_more(V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), Sl.Instance.open(i), Sl.Defs.names(H.Kept(i, w, ks)), Sl.Defs.names(Sl.Instance.book(i)), hi, e)}, Nil{}, Unit{}, x)), +e => Unit{})
