import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ../turns.bend as T
import ./part_known.bend as Pk
import ./run_clear.bend as Cr
import ./solver_check.bend as Ck
import ./solver_checks.bend as Sc
import ./solver_closed.bend as Cl
import ./solver_named.bend as Bo
import ./solver_out.bend as Ou
import ./solver_fill.bend as Fi
import ./small_book.bend as Sb
import ./solver_flat.bend as Fl
import ../../../Shared/proofs/split.bend as By
import ./refs.bend as Rf
import ../../../Shared/proofs/bools.bend as Bo1
import ./terms.bend as Te

# What a try needs not ask for
# ============================
#
# The parts with no hole are in the book of each try. The names that they have there name nothing else, and each one is
# known. So it is known in what the core gets for the try, where nothing but the flags of these defs is new.

def Has(ks: Fi.Names(), +k: Fi.Name()) -> Data:
  K.Yes(Th.Names.has(ks, k))

def Not(ks: Fi.Names(), +k: Fi.Name()) -> Data:
  K.No(Th.Names.has(ks, k))

def Apart(ks: Fi.Names(), +js: Fi.Names()) -> Data:
  K.Yes(Sl.Names.apart(ks, js))

def In(ks: Fi.Names(), +js: Fi.Names()) -> Data:
  K.Yes(Th.Names.within(ks, js))

# Names that are apart
# --------------------
def apart_less(a: Fi.Names(), +b: Fi.Names(), +js: Fi.Names(), +h: In(a, b), +ap: Apart(b, js)) -> Apart(a, js):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(rest, js), K.not.f(Th.Names.has(js, k), Sc.apart_no(b, js, k, ap, K.and.l(Th.Names.has(b, k), Th.Names.within(rest, b), h))), apart_less(rest, b, js, K.and.r(Th.Names.has(b, k), Th.Names.within(rest, b), h), ap))

# hs: some of the names js
def apart_more(a: Fi.Names(), +hs: Fi.Names(), +js: Fi.Names(), +h: In(hs, js), +ap: Apart(a, js)) -> Apart(a, hs):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Bool.not(Th.Names.has(hs, k)), Sl.Names.apart(rest, hs),
        K.not.f(Th.Names.has(hs, k), Fi.not_in(hs, js, k, Th.Names.has(hs, k), {==}, K.not.t(Th.Names.has(js, k), K.and.l(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(rest, js), ap)), x => Pk.within_has(hs, js, k, h, x))),
        apart_more(rest, hs, js, h, K.and.r(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(rest, js), ap)))

def apart_sym(bs: Fi.Names(), +a: Fi.Names(), +js: Fi.Names(), +h: In(bs, js), +ap: Apart(a, js)) -> Apart(bs, a):
  match bs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Bool.not(Th.Names.has(a, k)), Sl.Names.apart(rest, a), By.bool.of(Th.Names.has(a, k), b => K.Yes(Bool.not(b)), +eb => Rf.true_no(K.Yes(False{}), Th.Names.has(js, k), Sc.apart_no(a, js, k, ap, eb), K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), h)), eb => {==}), apart_sym(rest, a, js, K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), h), ap))

def Join(a: Fi.Names(), b: Fi.Names()) -> Fi.Names():
  List.append(&2, Fi.Name(), a, b)

def join_has(a: Fi.Names(), +b: Fi.Names(), +k: Fi.Name()) -> {Th.Names.has(Join(a, b), k) == Te.or.has2(a, k, b) : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool(Sd.Name.is_eq(j, k), a2 => {Bool.or(a2, Th.Names.has(Join(rest, b), k)) == Bool.or(Te.or.of2(a2, rest, k), Th.Names.has(b, k)) : Bool}, {==}, join_has(rest, b, k))

def apart_join(a: Fi.Names(), +b: Fi.Names(), +c: Fi.Names(), +hb: Apart(a, b), +hc: Apart(a, c)) -> Apart(a, Join(b, c)):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +x = Bool.not(Th.Names.has(b, k))
      +y = Bool.not(Th.Names.has(c, k))
      K.and.i(Bool.not(Th.Names.has(Join(b, c), k)), Sl.Names.apart(rest, Join(b, c)),
        (%Equal.sym(Bool, Th.Names.has(Join(b, c), k), Te.or.has2(b, k, c), join_has(b, c, k)) : K.Yes(Bool.not(_))
          By.bool(Th.Names.has(b, k), a2 => @ea: K.No(a2) -> K.Yes(Bool.not(Te.or.of2(a2, c, k))), ea => K.ft(K.Yes(False{}), ea), ea => K.not.f(Th.Names.has(c, k), K.not.t(Th.Names.has(c, k), K.and.l(y, Sl.Names.apart(rest, c), hc))))(K.not.t(Th.Names.has(b, k), K.and.l(x, Sl.Names.apart(rest, b), hb)))),
        apart_join(rest, b, c, K.and.r(x, Sl.Names.apart(rest, b), hb), K.and.r(y, Sl.Names.apart(rest, c), hc)))

def join_apart(a: Fi.Names(), +b: Fi.Names(), +js: Fi.Names(), +ha: Apart(a, js), hb: Apart(b, js)) -> Apart(Join(a, b), js):
  match a:
    case Nil{}:
      hb
    case Con{+k, +rest}:
      K.and.i(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(Join(rest, b), js), K.and.l(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(rest, js), ha), join_apart(rest, b, js, K.and.r(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(rest, js), ha), hb))

def join_l(+a: Fi.Names(), +b: Fi.Names(), +k: Fi.Name(), h: Has(a, k)) -> Has(Join(a, b), k):
  %Equal.sym(Bool, Th.Names.has(Join(a, b), k), Te.or.has2(a, k, b), join_has(a, b, k)) : K.Yes(_)
  %Equal.sym(Bool, Th.Names.has(a, k), True{}, h) : K.Yes(Bool.or(_, Th.Names.has(b, k)))
  {==}

def join_r(+a: Fi.Names(), +b: Fi.Names(), +k: Fi.Name(), h: Has(b, k)) -> Has(Join(a, b), k):
  %Equal.sym(Bool, Th.Names.has(Join(a, b), k), Te.or.has2(a, k, b), join_has(a, b, k)) : K.Yes(_)
  %Equal.sym(Bool, Th.Names.has(b, k), True{}, h) : K.Yes(Bool.or(Th.Names.has(a, k), _))
  K.or.t(Th.Names.has(a, k))

def in_join_l(xs: Fi.Names(), +a: Fi.Names(), +b: Fi.Names(), +h: In(xs, a)) -> In(xs, Join(a, b)):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(Join(a, b), k), Th.Names.within(rest, Join(a, b)), join_l(a, b, k, K.and.l(Th.Names.has(a, k), Th.Names.within(rest, a), h)), in_join_l(rest, a, b, K.and.r(Th.Names.has(a, k), Th.Names.within(rest, a), h)))

def in_join_r(xs: Fi.Names(), +a: Fi.Names(), +b: Fi.Names(), +h: In(xs, b)) -> In(xs, Join(a, b)):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(Join(a, b), k), Th.Names.within(rest, Join(a, b)), join_r(a, b, k, K.and.l(Th.Names.has(b, k), Th.Names.within(rest, b), h)), in_join_r(rest, a, b, K.and.r(Th.Names.has(b, k), Th.Names.within(rest, b), h)))

def covers(xs: Fi.Names(), +a: Fi.Names(), +b: Fi.Names(), +h: In(xs, Join(a, b))) -> K.Yes(Pk.Covered(xs, a, b)):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Te.or.has2(a, k, b), Pk.Covered(rest, a, b), (%join_has(a, b, k) : K.Yes(_); K.and.l(Th.Names.has(Join(a, b), k), Th.Names.within(rest, Join(a, b)), h)), covers(rest, a, b, K.and.r(Th.Names.has(Join(a, b), k), Th.Names.within(rest, Join(a, b)), h)))

# Defs that name only these names
# -------------------------------

def within_in(+t: Bk.Term, +a: Fi.Names(), +b: Fi.Names(), +h: In(a, b), +w: K.Yes(Sl.Term.within(t, a))) -> K.Yes(Sl.Term.within(t, b)):
  Rf.every(t, Rf.Test.list{b}, +k => o => Pk.within_has(a, b, k, h, Rf.has(t, Rf.Test.list{a}, w, k, o)))

def Z(+ms: Fi.Names(), +u: Fi.Names(), +c: Fi.Names()) -> Fi.Names():
  Pk.Meet(ms, Pk.Meet(u, c))

def term_two(+t: Bk.Term, +u: Fi.Names(), +c: Fi.Names(), +ns: Fi.Names(), +ms: Fi.Names(), +hm: In(ms, ns), +w: K.Yes(Sl.Term.within(t, u)), +h: K.Yes(Cl.Term.closed(t, V.Marks.of(c), V.Names.of(ns)))) -> K.Yes(Cl.Term.closed(t, V.Marks.of(Z(ms, u, c)), V.Names.of(ms))):
  Rf.every(t, Rf.Test.closed{V.Marks.of(Z(ms, u, c)), V.Names.of(ms)}, +k => +o =>
    (+t1 = Th.Names.has(Z(ms, u, c), k); (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(Z(ms, u, c))), t1, Ck.marks(Z(ms, u, c), k)) : K.Yes(Bool.or(_, Bool.not(Y.Marks.has(k, V.Names.of(ms)))))
    %Equal.sym(Bool, Y.Marks.has(k, V.Names.of(ms)), Th.Names.has(ms, k), Bo.named(ms, k)) : K.Yes(Bool.or(t1, Bool.not(_)))
    By.bool.of(Th.Names.has(ms, k), b => K.Yes(Bool.or(t1, Bool.not(b))),
      +eb => Bo1.or.l(t1, False{}, Pk.meet_has(ms, Pk.Meet(u, c), k, eb, Pk.meet_has(u, c, k, Rf.has(t, Rf.Test.list{u}, w, k, o), Ou.closed_in(c, V.Names.of(ns), k, Rf.has(t, Rf.Test.closed{V.Marks.of(c), V.Names.of(ns)}, h, k, o), (%Pk.within_has(ms, ns, k, hm, eb) : {Y.Marks.has(k, V.Names.of(ns)) == _ : Bool}; Bo.named(ns, k)))))),
      eb => K.or.t(t1)))))

# The names of all parts
# ----------------------

def Defs.In(ds: Fi.Defs(), +js: Fi.Names()) -> Data:
  K.Yes(Sl.Defs.within(ds, js))

def Two.in(+T: Bk.Term, +v: Bk.Term, +js: Fi.Names()) -> Data:
  K.Yes(Te.and.within(T, js, v))

def first(b: Bool, -k: Fi.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +r: Fi.Defs(), +js: Fi.Names(), h: Defs.In(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r), js), e: K.Yes(b)) -> Two.in(T, v, js):
  match b:
    case True{}:
      K.and.l(Te.and.within(T, js, v), Sl.Defs.within(r, js), h)
    case False{}:
      K.ff(Two.in(T, v, js), e)

def others(b: Bool, -k: Fi.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +r: Fi.Defs(), +js: Fi.Names(), h: Defs.In(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r), js)) -> Defs.In(r, js):
  match b:
    case True{}:
      K.and.r(Te.and.within(T, js, v), Sl.Defs.within(r, js), h)
    case False{}:
      h

def two_in(+T: Bk.Term, +v: Bk.Term, +a: Fi.Names(), +b: Fi.Names(), +h: In(a, b), +w: Two.in(T, v, a)) -> Two.in(T, v, b):
  K.and.i(Sl.Term.within(T, b), Sl.Term.within(v, b), within_in(T, a, b, h, K.and.l(Sl.Term.within(T, a), Sl.Term.within(v, a), w)), within_in(v, a, b, h, K.and.r(Sl.Term.within(T, a), Sl.Term.within(v, a), w)))

def in_l(+a: Fi.Names(), +b: Fi.Names()) -> In(a, Join(a, b)):
  in_join_l(a, a, b, Pb.within_self(a))

def in_r(+a: Fi.Names(), +b: Fi.Names()) -> In(b, Join(a, b)):
  in_join_r(b, a, b, Pb.within_self(b))

def join_closed(ds: Fi.Defs(), +a: Fi.Names(), +b: Fi.Names(), +ha: Defs.In(D.Defs.keep(ds, a), a), +hb: Defs.In(D.Defs.keep(ds, b), b)) -> Defs.In(D.Defs.keep(ds, Join(a, b)), Join(a, b)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Sb.closed_one(Th.Names.has(Join(a, b), k), k, T, v, o, D.Defs.keep(rest, Join(a, b)), Join(a, b),
        h => {\{True: _ => h2 => ha2 => hb2 => two_in(T, v, a, Join(a, b), in_l(a, b), ha2({==})); \{False: \{True: h2 => ha2 => hb2 => two_in(T, v, b, Join(a, b), in_r(a, b), hb2({==})); \{False: h2 => ha2 => hb2 => K.ff(Two.in(T, v, Join(a, b)), h2); \{}}}; \{}}} : @x2: Bool -> @y2: Bool -> @h2: K.Yes(Bool.or(x2, y2)) -> @ha2: (K.Yes(x2) -> Two.in(T, v, a)) -> @hb2: (K.Yes(y2) -> Two.in(T, v, b)) -> Two.in(T, v, Join(a, b))}(Th.Names.has(a, k), Th.Names.has(b, k), (%join_has(a, b, k) : K.Yes(_); h), first(Th.Names.has(a, k), k, T, v, o, D.Defs.keep(rest, a), a, ha), first(Th.Names.has(b, k), k, T, v, o, D.Defs.keep(rest, b), b, hb)),
        join_closed(rest, a, b, others(Th.Names.has(a, k), k, T, v, o, D.Defs.keep(rest, a), a, ha), others(Th.Names.has(b, k), k, T, v, o, D.Defs.keep(rest, b), b, hb)))

def U(ps: List<&2, V.Part>) -> Fi.Names():
  match ps:
    case Nil{}:
      ps
    case Con{p, rest}:
      Join(Sp.Part.ks(p), U(rest))

def Parts.In(+ds: Fi.Defs(), ps: List<&2, V.Part>) -> Data:
  Sp.Every(V.Part, ps, p => Sp.Part.In(ds, p))

def none_closed(ds: Fi.Defs()) -> Defs.In(D.Defs.keep(ds, Nil{}), Nil{}):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, _, _}, rest}:
      none_closed(rest)

def none_known(-ds: Fi.Defs(), rest: Fi.Defs(), +i: Nat) -> Sp.KnownsIn(ds, Nil{}, i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{_, _, _, _}, more}:
      Sp.And{Unit{}, none_known(ds, more, 1n+i)}

def u_closed(ps: List<&2, V.Part>, +ds: Fi.Defs(), h: Parts.In(ds, ps)) -> Defs.In(D.Defs.keep(ds, U(ps)), U(ps)):
  match ps h:
    case Nil{} _:
      none_closed(ds)
    case Con{+p, +rest} Sp.And{a, h}:
      join_closed(ds, Sp.Part.ks(p), U(rest), {\{Sp.And: _ => \{Sp.Piece: closed => _ => closed; \{}}; \{}} : @h2: Sp.Part.In(ds, p) -> Defs.In(D.Defs.keep(ds, Sp.Part.ks(p)), Sp.Part.ks(p))}(a), u_closed(rest, ds, h))

def u_known(ps: List<&2, V.Part>, +ds: Fi.Defs(), h: Parts.In(ds, ps)) -> Sp.KnownsIn(ds, U(ps), 0n, ds):
  match ps h:
    case Nil{} _:
      none_known(ds, ds, 0n)
    case Con{+p, +rest} Sp.And{a, h}:
      +t1 = Join(Sp.Part.ks(p), U(rest))
      Pk.join(ds, ds, Sp.Part.ks(p), U(rest), t1, 0n, covers(t1, Sp.Part.ks(p), U(rest), Pb.within_self(t1)), {\{Sp.And: _ => x => Pk.knowns(ds, Sp.Part.ks(p), x); \{}} : @h2: Sp.Part.In(ds, p) -> Sp.KnownsIn(ds, Sp.Part.ks(p), 0n, ds)}(a), u_known(rest, ds, h))

def either_has(x: Bool, y: Bool, +a: Fi.Names(), +b: Fi.Names(), +k: Fi.Name(), h: K.Yes(Bool.or(x, y)), ha: K.Yes(x) -> Has(a, k), hb: K.Yes(y) -> Has(b, k)) -> Has(Join(a, b), k):
  match x y:
    case True{} _:
      join_l(a, b, k, ha({==}))
    case False{} True{}:
      join_r(a, b, k, hb({==}))
    case False{} False{}:
      K.ff(Has(Join(a, b), k), h)

def in_marked(-ds: Fi.Defs(), -p: V.Part, h: Sp.Part.In(ds, p)) -> Sp.Part.Marked(p):
  match h:
    case Sp.And{m, _}:
      m

def u_has(ps: List<&2, V.Part>, +ds: Fi.Defs(), +k: Fi.Name(), h: Parts.In(ds, ps), e: K.Yes(V.Parts.has(ps, k))) -> Has(U(ps), k):
  match ps h:
    case Nil{} _:
      K.ff(K.Yes(False{}), e)
    case Con{+p, +rest} Sp.And{a, h}:
      either_has(V.Part.has(p, k), V.Parts.has(rest, k), Sp.Part.ks(p), U(rest), k, e, x => {\{V.Part: ks => _ => m2 => h2 => (%Ck.marks(ks, k) : K.Yes(_); %m2 : K.Yes(Y.Marks.has(k, _)); h2); \{}} : @p2: V.Part -> @m2: Sp.Part.Marked(p2) -> @h2: K.Yes(V.Part.has(p2, k)) -> Has(Sp.Part.ks(p2), k)}(p, in_marked(ds, p, a), x), x => u_has(rest, ds, k, h, x))

# The parts with no hole, in the book with the bodies
# ---------------------------------------------------

def meets_apart(p: V.Part, open: Fi.Names(), m: Sp.Part.Marked(p), +h: K.No(V.Part.meets(p, open))) -> Apart(open, Sp.Part.ks(p)):
  match p open:
    case V.Part{_, _} Nil{}:
      {==}
    case V.Part{+ks, +s} Con{+k, +rest}:
      +m = m
      K.and.i(Bool.not(Th.Names.has(ks, k)), Sl.Names.apart(rest, ks),
        K.not.f(Th.Names.has(ks, k), (%Ck.marks(ks, k) : K.No(_); %m : K.No(Y.Marks.has(k, _)); K.or.l(Y.Marks.has(k, s), Y.Names.meet(rest, s), h))),
        meets_apart(p, rest, m, K.or.r(Y.Marks.has(k, s), Y.Names.meet(rest, s), h)))

def flip(+a: Fi.Names(), +b: Fi.Names(), h: Apart(a, b)) -> Apart(b, a):
  apart_sym(b, a, b, Pb.within_self(b), h)

def plain_ok(ps: List<&2, V.Part>, +ds: Fi.Defs(), +cs: Fi.Choices(), +open: Fi.Names(), +hc: In(Sh.Choices.names(cs), open), +h: Parts.In(ds, ps)) -> Parts.In(Sh.Defs.with(ds, cs, Nil{}), T.Parts.plain(ps, open)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{+p, +rest} Sp.And{a, h}:
      -t1 = Sh.Defs.with(ds, cs, Nil{})
      By.bool(V.Part.meets(p, open), b => @a2: (K.No(b) -> Sp.Part.In(t1, p)) -> Parts.In(t1, T.Parts.plain.if(b, p, T.Parts.plain(rest, open))), a2 => plain_ok(rest, ds, cs, open, hc, h), a2 => Sp.And{a2({==}), plain_ok(rest, ds, cs, open, hc, h)})(e => {\{Sp.And: +m => x => Sp.And{m, (%Equal.sym(Fi.Defs(), D.Defs.keep(t1, Sp.Part.ks(p)), D.Defs.keep(ds, Sp.Part.ks(p)), Fi.keep_with(ds, cs, Sp.Part.ks(p), apart_more(Sp.Part.ks(p), Sh.Choices.names(cs), open, hc, flip(open, Sp.Part.ks(p), meets_apart(p, open, m, e))))) : Sp.Piece<Sp.Part.ks(p), _>; x)}; \{}} : @h2: Sp.Part.In(ds, p) -> Sp.Part.In(t1, p)}(a))

def u_plain(ps: List<&2, V.Part>, +ds: Fi.Defs(), +open: Fi.Names(), +h: Parts.In(ds, ps)) -> Apart(U(T.Parts.plain(ps, open)), open):
  match ps h:
    case Nil{} _:
      {==}
    case Con{+p, +rest} Sp.And{a, h}:
      +m = in_marked(ds, p, a)
      By.bool(V.Part.meets(p, open), b => @a2: (K.No(b) -> Apart(Sp.Part.ks(p), open)) -> Apart(U(T.Parts.plain.if(b, p, T.Parts.plain(rest, open))), open), a2 => u_plain(rest, ds, open, h), a2 => join_apart(Sp.Part.ks(p), U(T.Parts.plain(rest, open)), open, a2({==}), u_plain(rest, ds, open, h)))(e => flip(open, Sp.Part.ks(p), meets_apart(p, open, m, e)))

# The defs that need no question
# ------------------------------
#
# ds: the filled book. ds0: it with the bodies cs. dw: it with the bodies and the goals new. c: the part of the try.

def within_less(ds: Fi.Defs(), +js: Fi.Names(), +z: Fi.Names(), +h: Defs.In(ds, js)) -> Defs.In(D.Defs.keep(ds, z), js):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Sb.closed_one(Th.Names.has(z, k), k, T, v, o, D.Defs.keep(rest, z), js, e => K.and.l(Te.and.within(T, js, v), Sl.Defs.within(rest, js), h), within_less(rest, js, z, K.and.r(Te.and.within(T, js, v), Sl.Defs.within(rest, js), h)))

def Clo(ds: Fi.Defs(), +c: Fi.Names(), +ns: Fi.Names()) -> Data:
  K.Yes(Cl.Defs.closed(ds, V.Marks.of(c), V.Names.of(ns)))

def clo_less(ds: Fi.Defs(), +c: Fi.Names(), +ns: Fi.Names(), +z: Fi.Names(), +h: Clo(ds, c, ns)) -> Clo(D.Defs.keep(ds, z), c, ns):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t1 = V.Names.of(ns)
      By.bool(Th.Names.has(z, k), b => Clo(Te.if.Def(b, k, T, v, o, rest, z), c, ns), (+t = Cl.Term.closed(T, V.Marks.of(c), t1); +u = Cl.Term.closed(v, V.Marks.of(c), t1); +w = Cl.Defs.closed(rest, V.Marks.of(c), t1); +w2 = Cl.Defs.closed(D.Defs.keep(rest, z), V.Marks.of(c), t1); K.and.i(t, Bool.and(u, w2), K.and.l(t, Bool.and(u, w), h), K.and.i(u, w2, K.and.l(u, w, K.and.r(t, Bool.and(u, w), h)), clo_less(rest, c, ns, z, K.and.r(u, w, K.and.r(t, Bool.and(u, w), h)))))), (+t = Cl.Term.closed(T, V.Marks.of(c), t1); +u = Cl.Term.closed(v, V.Marks.of(c), t1); +w = Cl.Defs.closed(rest, V.Marks.of(c), t1); clo_less(rest, c, ns, z, K.and.r(u, w, K.and.r(t, Bool.and(u, w), h)))))

def defs_two(ds: Fi.Defs(), +u: Fi.Names(), +c: Fi.Names(), +ns: Fi.Names(), +ms: Fi.Names(), +hm: In(ms, ns), +w: Defs.In(ds, u), +h: Clo(ds, c, ns)) -> Clo(ds, Z(ms, u, c), ms):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +r}:
      +z = Z(ms, u, c)
      -t2 = Cl.Defs.closed(r, V.Marks.of(z), V.Names.of(ms))
      -t1 = Cl.Term.closed(v, V.Marks.of(z), V.Names.of(ms))
      +t = Cl.Term.closed(T, V.Marks.of(c), V.Names.of(ns))
      +b = Cl.Term.closed(v, V.Marks.of(c), V.Names.of(ns))
      +e = Cl.Defs.closed(r, V.Marks.of(c), V.Names.of(ns))
      +g = K.and.r(t, Bool.and(b, e), h)
      +x = K.and.l(Te.and.within(T, u, v), Sl.Defs.within(r, u), w)
      K.and.i(Cl.Term.closed(T, V.Marks.of(z), V.Names.of(ms)), Bool.and(t1, t2),
        term_two(T, u, c, ns, ms, hm, K.and.l(Sl.Term.within(T, u), Sl.Term.within(v, u), x), K.and.l(t, Bool.and(b, e), h)),
        K.and.i(t1, t2,
          term_two(v, u, c, ns, ms, hm, K.and.r(Sl.Term.within(T, u), Sl.Term.within(v, u), x), K.and.l(b, e, g)),
          defs_two(r, u, c, ns, ms, hm, K.and.r(Te.and.within(T, u, v), Sl.Defs.within(r, u), w), K.and.r(b, e, g))))

def facts_old(-ds: Fi.Defs(), rest: Fi.Defs(), -ps: Fi.Names(), +cs: Fi.Names(), +i: Nat, xs: Sp.KnownsIn(ds, cs, i, rest)) -> Cr.Facts(ds, ps, cs, i, rest):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, _, _, _}, +more} Sp.And{x, xs}:
      Sp.And{By.bool(Th.Names.has(cs, k), b => @x2: Sp.Known.if(b, ds, i) -> Cr.Fact.if(b, ds, ps, i), x2 => Cr.Fact.old{x2}, x2 => Unit{})(x), facts_old(ds, more, ps, cs, 1n+i, xs)}

def names_go(xs: Fi.Names(), +ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +h: In(xs, Sl.Defs.names(ds))) -> In(xs, Sl.Defs.names(Sh.Defs.with(ds, cs, new))):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +ns = Sl.Defs.names(ds)
      +ms = Sl.Defs.names(Sh.Defs.with(ds, cs, new))
      K.and.i(Th.Names.has(ms, k), Th.Names.within(rest, ms), Fi.names_more(ds, cs, new, k, K.and.l(Th.Names.has(ns, k), Th.Names.within(rest, ns), h)), names_go(rest, ds, cs, new, K.and.r(Th.Names.has(ns, k), Th.Names.within(rest, ns), h)))

def in_two(xs: Fi.Names(), +a: Fi.Names(), +b: Fi.Names(), +h: In(xs, a), +g: In(a, b)) -> In(xs, b):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(b, k), Th.Names.within(rest, b), Pk.within_has(a, b, k, g, K.and.l(Th.Names.has(a, k), Th.Names.within(rest, a), h)), in_two(rest, a, b, K.and.r(Th.Names.has(a, k), Th.Names.within(rest, a), h), g))

def z_u(+ms: Fi.Names(), +u: Fi.Names(), +c: Fi.Names()) -> In(Z(ms, u, c), u):
  in_two(Z(ms, u, c), Pk.Meet(u, c), u, Pk.meet_right(ms, Pk.Meet(u, c)), Pk.meet_left(u, c))

# the names of the part that a part with no hole has
def Old(+ds: Fi.Defs(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names()) -> Fi.Names():
  Z(Sl.Defs.names(ds), U(T.Parts.plain(ps, open)), c)

# what the core gets for the try
def Book(+dw: Fi.Defs(), +c: Fi.Names(), +heads: Fi.Names(), +plain: Bool) -> Fi.Defs():
  Sl.Defs.headed(D.Defs.keep(dw, c), heads, plain)

type Try<-ds: Fi.Defs(), -cs: Fi.Choices(), -new: Fi.News(), -open: Fi.Names(), -c: Fi.Names(), -heads: Fi.Names()> is Data:
  Try{
    hc: In(Sh.Choices.names(cs), open), hn: Apart(Sh.News.names(new), Sl.Defs.names(ds)), hk: Clo(D.Defs.keep(Sh.Defs.with(ds, cs, new), c), c, Sl.Defs.names(Sh.Defs.with(ds, cs, new))),
    hh: In(heads, Join(open, Sh.News.names(new)))}

def old_news(+ds: Fi.Defs(), +new: Fi.News(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names(), hn: Apart(Sh.News.names(new), Sl.Defs.names(ds))) -> Apart(Sh.News.names(new), Old(ds, ps, open, c)):
  apart_more(Sh.News.names(new), Old(ds, ps, open, c), Sl.Defs.names(ds), Pk.meet_left(Sl.Defs.names(ds), Pk.Meet(U(T.Parts.plain(ps, open)), c)), hn)

def old_same(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names(), hn: Apart(Sh.News.names(new), Sl.Defs.names(ds))) ->
  {D.Defs.keep(D.Defs.keep(Sh.Defs.with(ds, cs, new), c), Old(ds, ps, open, c)) == D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), Old(ds, ps, open, c)) : Fi.Defs()}:
  +t1 = U(T.Parts.plain(ps, open))
  +z = Old(ds, ps, open, c)
  %Pk.keep_sub(Sh.Defs.with(ds, cs, new), c, z, in_two(Z(Sl.Defs.names(ds), t1, c), Pk.Meet(t1, c), c, Pk.meet_right(Sl.Defs.names(ds), Pk.Meet(t1, c)), Pk.meet_right(t1, c))) : {_ == D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), z) : Fi.Defs()}
  Fi.keep_news(ds, cs, new, z, old_news(ds, new, ps, open, c, hn))

# Each of these names is known in the book of the try
def old_known(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names(), +heads: Fi.Names(), +plain: Bool, +h: Try<ds, cs, new, open, c, heads>, +hp: Parts.In(ds, ps)) ->
  Sp.KnownsIn(Book(Sh.Defs.with(ds, cs, new), c, heads, plain), Old(ds, ps, open, c), 0n, Book(Sh.Defs.with(ds, cs, new), c, heads, plain)):
  match h:
    case Try{+hc, +hn, +hk, +hh}:
      +t5 = Sh.Defs.with(ds, cs, new)
      +t4 = Sl.Defs.names(ds)
      +t3 = Old(ds, ps, open, c)
      +t2 = Sh.Defs.with(ds, cs, Nil{})
      +t1 = T.Parts.plain(ps, open)
      +z = t3
      +b = Book(t5, c, heads, plain)
      Pk.knowns(b, z, (%{\{Try: _ => +hn2 => _ => hh2 => (+z2 = t3; +u = U(t1); +dw = t5; +d0 = t2; +hd = Sl.Defs.headed(D.Defs.keep(dw, c), heads, plain); %old_same(ds, cs, new, ps, open, c, hn2) : {Fl.Flat(plain, _) == D.Defs.keep(hd, z2) : Fi.Defs()}; Fl.keep_headed(D.Defs.keep(dw, c), heads, plain, z2, apart_more(z2, heads, Join(open, Sh.News.names(new)), hh2, apart_join(z2, open, Sh.News.names(new), apart_less(z2, u, open, z_u(t4, u, c), u_plain(ps, ds, open, hp)), flip(Sh.News.names(new), z2, old_news(ds, new, ps, open, c, hn2)))))); \{}} : @h2: Try<ds, cs, new, open, c, heads> -> {Fl.Flat(plain, D.Defs.keep(t2, t3)) == D.Defs.keep(Book(t5, c, heads, plain), t3) : Fi.Defs()}}(h) : Sp.Piece<z, _>; Fl.flat_piece(plain, D.Defs.keep(t2, z), z, (+z = t3; +u = U(t1); +d0 = t2; +hp : Parts.In(d0, t1) = plain_ok(ps, ds, cs, open, hc, hp); +kn = Pk.less(d0, d0, u, z, 0n, z_u(t4, u, c), u_known(t1, d0, hp)); Pk.piece(d0, z, Cr.closed(d0, d0, z, 0n, z, Pb.within_self(z), Pa.drop_zero(d0), facts_old(d0, d0, z, z, 0n, kn), (+z2 = t3; +u2 = U(t1); +d02 = t2; +dw = t5; %Equal.sym(Fi.Names(), Sl.Defs.names(d02), t4, Fi.with_names(ds, cs)) : K.Yes(Cl.Defs.closed(D.Defs.keep(d02, z2), V.Marks.of(z2), V.Names.of(_))); defs_two(D.Defs.keep(d02, z2), u2, c, Sl.Defs.names(dw), t4, names_go(t4, ds, cs, new, Pb.within_self(t4)), (%Equal.sym(Fi.Defs(), D.Defs.keep(d02, z2), Te.keep.keep(d02, u2, z2), Pk.keep_sub(d02, u2, z2, z_u(t4, u2, c))) : Defs.In(_, u2); within_less(D.Defs.keep(d02, u2), u2, z2, u_closed(t1, d0, hp))), (%old_same(ds, cs, new, ps, open, c, hn) : Clo(_, c, Sl.Defs.names(dw)); clo_less(D.Defs.keep(dw, c), c, Sl.Defs.names(dw), z2, hk))))), kn)))))
