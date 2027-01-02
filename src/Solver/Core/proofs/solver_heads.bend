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
import ./terms.bend as Te

# The hints of a try with holes that have no body
# ===============================================


def opaque_keep(ds: Fi.Defs(), +js: Fi.Names(), +k: Fi.Name(), +hk: K.Yes(Th.Names.has(js, k))) -> {Te.is_opaque.keep(ds, js, k) == Sl.Defs.is_opaque(ds, k) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +t, +v, +o}, +rest}:
      -t2 = Bool.and(Bool.or(Sd.Name.is_eq(k, n), False{}), o)
      -t1 = Sl.Defs.is_opaque(rest, k)
      By.bool.of(Th.Names.has(js, n), b => {Sl.Defs.is_opaque(Te.if.Def(b, n, t, v, o, rest, js), k) == Bool.or(t2, t1) : Bool}, eb => Equal.cong(Bool, Bool, x => Bool.or(t2, x), Te.is_opaque.keep(rest, js, k), t1, opaque_keep(rest, js, k, hk)), eb => (%By.bool.of(Sd.Name.is_eq(k, n), b2 => {t1 == Bool.or(Bool.and(Bool.or(b2, False{}), o), t1) : Bool}, eb2 => Empty.absurd({t1 == Bool.or(o, t1) : Bool}, K.ft(Empty, (%hk : {_ == False{} : Bool}; %Equal.sym(Fi.Name(), k, n, Np.name.eq(k, n, eb2)) : {Th.Names.has(js, _) == False{} : Bool}; eb))), eb2 => {==}) : {Te.is_opaque.keep(rest, js, k) == _ : Bool}; opaque_keep(rest, js, k, hk)))

def opaque_fill(ds: Fi.Defs(), +open: Fi.Names(), +w: Fi.World(), +k: Fi.Name()) -> {Sl.Defs.is_opaque(D.Defs.fill(ds, open, w), k) == Sl.Defs.is_opaque(ds, k) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, _, _, +o}, +rest}:
      Equal.cong(Bool, Bool, x => Bool.or(Bool.and(Bool.or(Sd.Name.is_eq(k, n), False{}), o), x), Sl.Defs.is_opaque(D.Defs.fill(rest, open, w), k), Sl.Defs.is_opaque(rest, k), opaque_fill(rest, open, w, k))

def headed_within(ds: Fi.Defs(), +hs: Fi.Names(), +plain: Bool, +js: Fi.Names(), +hn: K.Yes(Te.within.names(ds, js)), +h: K.Yes(Sl.Defs.within(ds, js))) -> K.Yes(Sl.Defs.within(Sl.Defs.headed(ds, hs, plain), js)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +t, +v, +o}, +rest}:
      +t4 = Th.Names.has(js, k)
      +t3 = Sl.Term.within(t, js)
      -t2 = Sl.Defs.headed(rest, hs, plain)
      +a = t3
      +b = Sl.Term.within(v, js)
      +c = Sl.Defs.within(rest, js)
      +t1 = headed_within(rest, hs, plain, js, K.and.r(t4, Te.within.names(rest, js), hn), K.and.r(Bool.and(a, b), c, h))
      +hab = K.and.l(Bool.and(a, b), c, h)
      By.bool(Th.Names.has(hs, k), b2 => K.Yes(Sl.Defs.within(Con{Sl.Def.headed(b2, plain, k, t, v, o), t2}, js)), K.and.i(Bool.and(t3, t4), Sl.Defs.within(t2, js), K.and.i(t3, t4, K.and.l(a, b, hab), K.and.l(t4, Te.within.names(rest, js), hn)), t1), K.and.i(Te.and.within(t, js, v), Sl.Defs.within(t2, js), K.and.i(t3, Sl.Term.within(v, js), K.and.l(a, b, hab), K.and.r(a, b, hab)), t1))

def headed_names(ds: Fi.Defs(), +hs: Fi.Names(), +plain: Bool) -> {Sl.Defs.names(Sl.Defs.headed(ds, hs, plain)) == Sl.Defs.names(ds) : Fi.Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +t, +v, +o}, +rest}:
      -t1 = Sl.Defs.headed(rest, hs, plain)
      By.bool(Th.Names.has(hs, k), b => {Sl.Defs.names(Con{Sl.Def.headed(b, plain, k, t, v, o), t1}) == Con{k, Sl.Defs.names(rest)} : Fi.Names()}, (%headed_names(rest, hs, plain) : {Con{k, Sl.Defs.names(t1)} == Con{k, _} : Fi.Names()}; {==}), (%headed_names(rest, hs, plain) : {Con{k, Sl.Defs.names(t1)} == Con{k, _} : Fi.Names()}; {==}))

# js: the names that the part comes to
type Part<-i: D.Instance, -w: Fi.World(), -ks: Fi.Names(), -hs: Fi.Names(), -js: Fi.Names()> is Data:
  Part{
    ho: Pl.In(hs, Sl.Instance.open(i)), hb: Pl.In(hs, Sl.Defs.names(Sl.Instance.book(i))), ej: {H.Kept(i, w, ks) == H.Kept(i, w, js) : Fi.Defs()}, hj: K.Yes(Sl.Defs.within(H.Kept(i, w, js), js)),
    fit: K.Yes(Sl.Choices.fit(V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), Sl.Instance.open(i), Sl.Defs.names(Sl.Instance.book(i))))}

def one_said(+i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +js: Fi.Names(), +plain: Bool, +j: Nat, +k: Fi.Name(), +b: Word(8n), +p: Part<i, w, ks, hs, js>, +hk: Pl.Not(hs, k), hn: K.Yes(Th.Names.has(ks, k)), hp: K.Yes(Bool.pick(Bool, plain, Sl.Defs.is_opaque(H.Kept(i, w, ks), k), Bool.not(Sl.Defs.is_opaque(H.Kept(i, w, ks), k)))),
  +at: Sp.Def.At<Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, k>, +told: Sl.Told<Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), j, b>) -> Sp.Headed.Of<i, V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, k, b>:
  match p:
    case Part{+ho, +hb, +ej, +hj, +fit}:
      +t2 = H.Kept(i, w, js)
      +t1 = Sl.Defs.is_opaque(Sl.Instance.book(i), k)
      +open = Sl.Instance.open(i)
      +ep : {plain == t1 : Bool} = Equal.trans(Bool, plain, Sl.Defs.is_opaque(H.Kept(i, w, ks), k), t1, {\{True: \{True: h2 => {==}; \{False: h2 => K.ff(K.No(True{}), h2); \{}}}; \{False: \{True: h2 => K.ff(K.Yes(False{}), h2); \{False: h2 => {==}; \{}}}; \{}}} : @b3: Bool -> @c2: Bool -> @h2: K.Yes(Bool.pick(Bool, b3, c2, Bool.not(c2))) -> {b3 == c2 : Bool}}(plain, Sl.Defs.is_opaque(H.Kept(i, w, ks), k), hp), {\{D.Instance: +book => +open2 => (%opaque_fill(book, open2, w, k) : {Sl.Defs.is_opaque(Te.keep.fill2(book, open2, w, ks), k) == _ : Bool}; opaque_keep(D.Defs.fill(book, open2, w), ks, k, hn)); \{}} : @i2: D.Instance -> {Sl.Defs.is_opaque(H.Kept(i2, w, ks), k) == Sl.Defs.is_opaque(Sl.Instance.book(i2), k) : Bool}}(i))
      Sp.Headed.Of{w, js, j, headed_within(t2, hs, t1, js, Pt.keep_names(D.Instance.fill(i, w), js), hj),
        Equal.cong(Fi.Defs(), Fi.Choices(), x => V.Choices.of(x, V.Names.left(open, hs)), H.Kept(i, w, ks), t2, ej), fit, {\{D.Instance: book2 => +open3 => ho2 => hb2 => K.and.i(Bool.and(Bool.not(Th.Names.has(hs, k)), Th.Names.within(hs, open3)), Te.within.names3(hs, book2), K.and.i(Bool.not(Th.Names.has(hs, k)), Th.Names.within(hs, open3), By.bool(Th.Names.has(hs, k), b2 => @e: K.No(b2) -> K.Yes(Bool.not(b2)), e => K.ft(K.Yes(False{}), e), e => {==})(hk), ho2), hb2); \{}} : @i3: D.Instance -> @ho2: Pl.In(hs, Sl.Instance.open(i3)) -> @hb2: Pl.In(hs, Te.names.book(i3)) -> K.Yes(Sl.Heads.fit(i3, hs, k))}(i, ho, hb),
        (%ep : Sp.Def.At<Sl.Defs.headed(t2, hs, _), j, k>; %ej : Sp.Def.At<Sl.Defs.headed(_, hs, plain), j, k>; at),
        (%ep : Sl.Told<Sl.Defs.headed(t2, hs, _), j, b>; %ej : Sl.Told<Sl.Defs.headed(_, hs, plain), j, b>; told)}

def Whys(-ds: Fi.Defs(), why: List<&2, V.Why>) -> Data:
  Sp.Every(V.Why, why, y => Sp.Why.Ok(ds, y))

def headed_all(why: List<&2, V.Why>, +i: D.Instance, +w: Fi.World(), +ks: Fi.Names(), +hs: Fi.Names(), +js: Fi.Names(), +plain: Bool, +p: Part<i, w, ks, hs, js>, +rest: List<&2, Sl.Hint>, +h: H.Listed(i, rest), x: Whys(Sl.Defs.headed(H.Kept(i, w, ks), hs, plain), why)) ->
  H.Listed(i, T.Whys.headed(T.Whys.out(why, hs), V.Choices.of(H.Kept(i, w, ks), V.Names.left(Sl.Instance.open(i), hs)), hs, plain, H.Kept(i, w, ks), rest)):
  match why x:
    case Nil{} _:
      h
    case Con{V.Why{+j, +k, +b}, +more} Sp.And{Sp.And{+at, Sp.And{_, +told}}, +xs}:
      +t1 = H.Kept(i, w, ks)
      +t2 = V.Choices.of(t1, V.Names.left(Sl.Instance.open(i), hs))
      By.bool.of(Th.Names.has(hs, k), c => H.Listed(i, T.Whys.headed(T.Whys.out.if(c, V.Why{j, k, b}, T.Whys.out(more, hs)), t2, hs, plain, t1, rest)), ec => headed_all(more, i, w, ks, hs, js, plain, p, rest, h, xs), ec => (+cs = t2; -t3 = H.Listed(i, Con{Sl.Hint.headed{cs, hs, k, b}, rest}); +r = Te.refuses.to_u32(b); +o = Bool.pick(Bool, plain, Sl.Defs.is_opaque(t1, k), Bool.not(Sl.Defs.is_opaque(t1, k))); headed_all(more, i, w, ks, hs, js, plain, p, T.Headed.put(Bool.and(r, o), cs, hs, k, b, rest), {\{False: _ => _ => e2 => er2 => go2 => h; \{True: \{False: _ => e2 => er2 => go2 => K.ff(t3, e2); \{True: \{False: e2 => er2 => go2 => K.ff(t3, e2); \{True: e2 => er2 => go2 => Sp.And{Sp.And{er2, go2({==})}, h}; \{}}}; \{}}}; \{}}} : @ok2: Bool -> @r2: Bool -> @o2: Bool -> @e2: {Bool.and(r2, o2) == ok2 : Bool} -> @er2: {Te.refuses.to_u32(b) == r2 : Bool} -> @go2: (K.Yes(o2) -> Sp.Headed.Of<i, cs, hs, k, b>) -> H.Listed(i, T.Headed.put(ok2, cs, hs, k, b, rest))}(Bool.and(r, o), r, o, {==}, {==}, y => one_said(i, w, ks, hs, js, plain, j, k, b, p, ec, {\{Sp.Def.At: d => get => name => Ok.keep_name(D.Instance.fill(i, w), ks, k, (%headed_names(t1, hs, plain) : K.Yes(Th.Names.has(_, k)); Ok.names_there(Sl.Defs.headed(t1, hs, plain), j, k, d, name, get))); \{}} : @at2: Sp.Def.At<Sl.Defs.headed(t1, hs, plain), j, k> -> K.Yes(Th.Names.has(ks, k))}(at), y, at, told)), xs)))
