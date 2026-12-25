import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ../ones.bend as O
import ../turns.bend as T
import ./part_known.bend as Pk
import ./part_run.bend as Rc
import ./run_clear.bend as Cr
import ./solver_check.bend as Ck
import ./solver_checks.bend as Sc
import ./solver_closed.bend as Cl
import ./solver_named.bend as Bo
import ./solver_out.bend as Ou
import ./solver_fill.bend as Fi
import ./edit_refs.bend as R
import ./small_book.bend as Sb
import ./solver_flat.bend as Fl

# What a try needs not ask for
# ============================
#
# The parts with no hole are in the book of each try. The names that they have there name nothing else, and each one is
# known. So it is known in what the core gets for the try, where nothing but the flags of these defs is new.

def Has(ks: Fi.Names(), +k: Fi.Name()) -> Data:
  {Th.Names.has(ks, k) == True{} : Bool}

def Not(ks: Fi.Names(), +k: Fi.Name()) -> Data:
  {Th.Names.has(ks, k) == False{} : Bool}

def Apart(ks: Fi.Names(), +js: Fi.Names()) -> Data:
  {Sl.Names.apart(ks, js) == True{} : Bool}

def In(ks: Fi.Names(), +js: Fi.Names()) -> Data:
  {Th.Names.within(ks, js) == True{} : Bool}

# Names that are apart
# --------------------

def not_true(b: Bool, e: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({False{} == True{} : Bool}, e)

def apart_less(a: Fi.Names(), +b: Fi.Names(), +js: Fi.Names(), +h: In(a, b), +ap: Apart(b, js)) -> Apart(a, js):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(rest, js), not_true(Th.Names.has(js, k), Sc.apart_no(b, js, k, ap, K.and.l(Th.Names.has(b, k), Th.Names.within(rest, b), h))), apart_less(rest, b, js, K.and.r(Th.Names.has(b, k), Th.Names.within(rest, b), h), ap))

# hs: some of the names js
def apart_more(a: Fi.Names(), +hs: Fi.Names(), +js: Fi.Names(), +h: In(hs, js), +ap: Apart(a, js)) -> Apart(a, hs):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Bool.not(Th.Names.has(hs, k)), Sl.Names.apart(rest, hs),
        not_true(Th.Names.has(hs, k), Fi.not_in(hs, js, k, Th.Names.has(hs, k), {==}, Fi.no_not(Th.Names.has(js, k), K.and.l(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(rest, js), ap)), x => Pk.within_has(hs, js, k, h, x))),
        apart_more(rest, hs, js, h, K.and.r(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(rest, js), ap)))

def sym_if(b: Bool, +a: Fi.Names(), +js: Fi.Names(), +k: Fi.Name(), +eb: {Th.Names.has(a, k) == b : Bool}, ap: Apart(a, js), hk: Has(js, k)) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Fi.not_true({False{} == True{} : Bool}, Th.Names.has(js, k), Sc.apart_no(a, js, k, ap, eb), hk)

def apart_sym(bs: Fi.Names(), +a: Fi.Names(), +js: Fi.Names(), +h: In(bs, js), +ap: Apart(a, js)) -> Apart(bs, a):
  match bs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Bool.not(Th.Names.has(a, k)), Sl.Names.apart(rest, a), sym_if(Th.Names.has(a, k), a, js, k, {==}, ap, K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), h)), apart_sym(rest, a, js, K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), h), ap))

def Join(a: Fi.Names(), b: Fi.Names()) -> Fi.Names():
  List.append(&2, Fi.Name(), a, b)

def or_three(a: Bool, -b: Bool, -c: Bool, -d: Bool, e: {b == Bool.or(c, d) : Bool}) -> {Bool.or(a, b) == Bool.or(Bool.or(a, c), d) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def join_has(a: Fi.Names(), +b: Fi.Names(), +k: Fi.Name()) -> {Th.Names.has(Join(a, b), k) == Bool.or(Th.Names.has(a, k), Th.Names.has(b, k)) : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      or_three(Sd.Name.is_eq(j, k), Th.Names.has(Join(rest, b), k), Th.Names.has(rest, k), Th.Names.has(b, k), join_has(rest, b, k))

def no_or(a: Bool, b: Bool, ea: {a == False{} : Bool}, eb: {b == False{} : Bool}) -> {Bool.not(Bool.or(a, b)) == True{} : Bool}:
  match a:
    case False{}:
      not_true(b, eb)
    case True{}:
      K.ft({False{} == True{} : Bool}, ea)

def apart_join(a: Fi.Names(), +b: Fi.Names(), +c: Fi.Names(), +hb: Apart(a, b), +hc: Apart(a, c)) -> Apart(a, Join(b, c)):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +x = Bool.not(Th.Names.has(b, k))
      +y = Bool.not(Th.Names.has(c, k))
      K.and.i(Bool.not(Th.Names.has(Join(b, c), k)), Sl.Names.apart(rest, Join(b, c)),
        (%Equal.sym(Bool, Th.Names.has(Join(b, c), k), Bool.or(Th.Names.has(b, k), Th.Names.has(c, k)), join_has(b, c, k)) : {Bool.not(_) == True{} : Bool}
          no_or(Th.Names.has(b, k), Th.Names.has(c, k), Fi.no_not(Th.Names.has(b, k), K.and.l(x, Sl.Names.apart(rest, b), hb)), Fi.no_not(Th.Names.has(c, k), K.and.l(y, Sl.Names.apart(rest, c), hc)))),
        apart_join(rest, b, c, K.and.r(x, Sl.Names.apart(rest, b), hb), K.and.r(y, Sl.Names.apart(rest, c), hc)))

def join_apart(a: Fi.Names(), +b: Fi.Names(), +js: Fi.Names(), +ha: Apart(a, js), hb: Apart(b, js)) -> Apart(Join(a, b), js):
  match a:
    case Nil{}:
      hb
    case Con{+k, +rest}:
      K.and.i(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(Join(rest, b), js), K.and.l(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(rest, js), ha), join_apart(rest, b, js, K.and.r(Bool.not(Th.Names.has(js, k)), Sl.Names.apart(rest, js), ha), hb))

def join_l(+a: Fi.Names(), +b: Fi.Names(), +k: Fi.Name(), h: Has(a, k)) -> Has(Join(a, b), k):
  %Equal.sym(Bool, Th.Names.has(Join(a, b), k), Bool.or(Th.Names.has(a, k), Th.Names.has(b, k)), join_has(a, b, k)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Th.Names.has(a, k), True{}, h) : {Bool.or(_, Th.Names.has(b, k)) == True{} : Bool}
  {==}

def join_r(+a: Fi.Names(), +b: Fi.Names(), +k: Fi.Name(), h: Has(b, k)) -> Has(Join(a, b), k):
  %Equal.sym(Bool, Th.Names.has(Join(a, b), k), Bool.or(Th.Names.has(a, k), Th.Names.has(b, k)), join_has(a, b, k)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Th.Names.has(b, k), True{}, h) : {Bool.or(Th.Names.has(a, k), _) == True{} : Bool}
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

def covers(xs: Fi.Names(), +a: Fi.Names(), +b: Fi.Names(), +h: In(xs, Join(a, b))) -> {Pk.Covered(xs, a, b) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Bool.or(Th.Names.has(a, k), Th.Names.has(b, k)), Pk.Covered(rest, a, b), (%join_has(a, b, k) : {_ == True{} : Bool}; K.and.l(Th.Names.has(Join(a, b), k), Th.Names.within(rest, Join(a, b)), h)), covers(rest, a, b, K.and.r(Th.Names.has(Join(a, b), k), Th.Names.within(rest, Join(a, b)), h)))

# Defs that name only these names
# -------------------------------

def within_in(t: Bk.Term, +a: Fi.Names(), +b: Fi.Names(), +h: In(a, b), +w: {Sl.Term.within(t, a) == True{} : Bool}) -> {Sl.Term.within(t, b) == True{} : Bool}:
  match t:
    case Bk.Term.Var{i}:
      {==}
    case Bk.Term.Ref{+k}:
      Pk.within_has(a, b, k, h, w)
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Sl.Term.within(x, b), Sl.Term.within(T, b), within_in(x, a, b, h, K.and.l(Sl.Term.within(x, a), Sl.Term.within(T, a), w)), within_in(T, a, b, h, K.and.r(Sl.Term.within(x, a), Sl.Term.within(T, a), w)))
    case Bk.Term.Let{q, +v, +f}:
      K.and.i(Sl.Term.within(v, b), Sl.Term.within(f, b), within_in(v, a, b, h, K.and.l(Sl.Term.within(v, a), Sl.Term.within(f, a), w)), within_in(f, a, b, h, K.and.r(Sl.Term.within(v, a), Sl.Term.within(f, a), w)))
    case Bk.Term.Typ{+q}:
      within_in(q, a, b, h, w)
    case Bk.Term.Min{+x1, +x2}:
      K.and.i(Sl.Term.within(x1, b), Sl.Term.within(x2, b), within_in(x1, a, b, h, K.and.l(Sl.Term.within(x1, a), Sl.Term.within(x2, a), w)), within_in(x2, a, b, h, K.and.r(Sl.Term.within(x1, a), Sl.Term.within(x2, a), w)))
    case Bk.Term.All{q, +A, +B}:
      K.and.i(Sl.Term.within(A, b), Sl.Term.within(B, b), within_in(A, a, b, h, K.and.l(Sl.Term.within(A, a), Sl.Term.within(B, a), w)), within_in(B, a, b, h, K.and.r(Sl.Term.within(A, a), Sl.Term.within(B, a), w)))
    case Bk.Term.Lam{q, +f}:
      within_in(f, a, b, h, w)
    case Bk.Term.App{q, +f, +x}:
      K.and.i(Sl.Term.within(f, b), Sl.Term.within(x, b), within_in(f, a, b, h, K.and.l(Sl.Term.within(f, a), Sl.Term.within(x, a), w)), within_in(x, a, b, h, K.and.r(Sl.Term.within(f, a), Sl.Term.within(x, a), w)))
    case Bk.Term.Sig{q, +A, +B}:
      K.and.i(Sl.Term.within(A, b), Sl.Term.within(B, b), within_in(A, a, b, h, K.and.l(Sl.Term.within(A, a), Sl.Term.within(B, a), w)), within_in(B, a, b, h, K.and.r(Sl.Term.within(A, a), Sl.Term.within(B, a), w)))
    case Bk.Term.Tup{q, +x1, +x2}:
      K.and.i(Sl.Term.within(x1, b), Sl.Term.within(x2, b), within_in(x1, a, b, h, K.and.l(Sl.Term.within(x1, a), Sl.Term.within(x2, a), w)), within_in(x2, a, b, h, K.and.r(Sl.Term.within(x1, a), Sl.Term.within(x2, a), w)))
    case Bk.Term.Prj{+h0}:
      within_in(h0, a, b, h, w)
    case Bk.Term.Mat{k, +h0, +m}:
      K.and.i(Sl.Term.within(h0, b), Sl.Term.within(m, b), within_in(h0, a, b, h, K.and.l(Sl.Term.within(h0, a), Sl.Term.within(m, a), w)), within_in(m, a, b, h, K.and.r(Sl.Term.within(h0, a), Sl.Term.within(m, a), w)))
    case Bk.Term.Eql{+x1, +x2, +T}:
      +l = K.and.l(Bool.and(Sl.Term.within(x1, a), Sl.Term.within(x2, a)), Sl.Term.within(T, a), w)
      K.and.i(Bool.and(Sl.Term.within(x1, b), Sl.Term.within(x2, b)), Sl.Term.within(T, b), K.and.i(Sl.Term.within(x1, b), Sl.Term.within(x2, b), within_in(x1, a, b, h, K.and.l(Sl.Term.within(x1, a), Sl.Term.within(x2, a), l)), within_in(x2, a, b, h, K.and.r(Sl.Term.within(x1, a), Sl.Term.within(x2, a), l))), within_in(T, a, b, h, K.and.r(Bool.and(Sl.Term.within(x1, a), Sl.Term.within(x2, a)), Sl.Term.within(T, a), w)))
    case Bk.Term.Rwt{+e, +P, +f}:
      +l = K.and.l(Bool.and(Sl.Term.within(e, a), Sl.Term.within(P, a)), Sl.Term.within(f, a), w)
      K.and.i(Bool.and(Sl.Term.within(e, b), Sl.Term.within(P, b)), Sl.Term.within(f, b), K.and.i(Sl.Term.within(e, b), Sl.Term.within(P, b), within_in(e, a, b, h, K.and.l(Sl.Term.within(e, a), Sl.Term.within(P, a), l)), within_in(P, a, b, h, K.and.r(Sl.Term.within(e, a), Sl.Term.within(P, a), l))), within_in(f, a, b, h, K.and.r(Bool.and(Sl.Term.within(e, a), Sl.Term.within(P, a)), Sl.Term.within(f, a), w)))
    case Bk.Term.Enu{ks0}:
      {==}
    case Bk.Term.Lab{k0}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# u: names that hold all that the term names. c: names that it names nothing else of the book ns with. ms: a smaller book
type Two<-u: Fi.Names(), -c: Fi.Names(), -ns: Fi.Names(), -ms: Fi.Names()> is Data:
  Two{h: In(ms, ns)}

def Z(+ms: Fi.Names(), +u: Fi.Names(), +c: Fi.Names()) -> Fi.Names():
  Pk.Meet(ms, Pk.Meet(u, c))

def left_or(a: Bool, +b: Bool, h: {Bool.or(a, Bool.not(b)) == True{} : Bool}, hb: {b == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Fi.not_true({False{} == True{} : Bool}, b, Fi.no_not(b, h), hb)

def one_two(b: Bool, +k: Fi.Name(), +u: Fi.Names(), +c: Fi.Names(), +ns: Fi.Names(), +ms: Fi.Names(), +hm: In(ms, ns), +eb: {Th.Names.has(ms, k) == b : Bool}, w: Has(u, k), h: {Bool.or(Th.Names.has(c, k), Bool.not(Th.Names.has(ns, k))) == True{} : Bool}) ->
  {Bool.or(Th.Names.has(Z(ms, u, c), k), Bool.not(b)) == True{} : Bool}:
  match b:
    case False{}:
      K.or.t(Th.Names.has(Z(ms, u, c), k))
    case True{}:
      %Equal.sym(Bool, Th.Names.has(Z(ms, u, c), k), True{}, Pk.meet_has(ms, Pk.Meet(u, c), k, eb, Pk.meet_has(u, c, k, w, left_or(Th.Names.has(c, k), Th.Names.has(ns, k), h, Pk.within_has(ms, ns, k, hm, eb))))) : {Bool.or(_, False{}) == True{} : Bool}
      {==}

def name_two(+k: Fi.Name(), +u: Fi.Names(), +c: Fi.Names(), +ns: Fi.Names(), +ms: Fi.Names(), +hm: In(ms, ns), w: Has(u, k), h: {Cl.Name.is_closed(k, V.Marks.of(c), V.Names.of(ns)) == True{} : Bool}) -> {Cl.Name.is_closed(k, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)) == True{} : Bool}:
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(Z(ms, u, c))), Th.Names.has(Z(ms, u, c), k), Ck.marks(Z(ms, u, c), k)) : {Bool.or(_, Bool.not(Y.Marks.has(k, V.Names.of(ms)))) == True{} : Bool}
  %Equal.sym(Bool, Y.Marks.has(k, V.Names.of(ms)), Th.Names.has(ms, k), Bo.named(ms, k)) : {Bool.or(Th.Names.has(Z(ms, u, c), k), Bool.not(_)) == True{} : Bool}
  one_two(Th.Names.has(ms, k), k, u, c, ns, ms, hm, {==}, w, (%Ck.marks(c, k) : {Bool.or(_, Bool.not(Th.Names.has(ns, k))) == True{} : Bool}; %Bo.named(ns, k) : {Bool.or(Y.Marks.has(k, V.Marks.of(c)), Bool.not(_)) == True{} : Bool}; h))

def term_two(t: Bk.Term, +u: Fi.Names(), +c: Fi.Names(), +ns: Fi.Names(), +ms: Fi.Names(), +hm: In(ms, ns), +w: {Sl.Term.within(t, u) == True{} : Bool}, +h: {Cl.Term.closed(t, V.Marks.of(c), V.Names.of(ns)) == True{} : Bool}) -> {Cl.Term.closed(t, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{i}:
      {==}
    case Bk.Term.Ref{+k}:
      name_two(k, u, c, ns, ms, hm, w, h)
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Cl.Term.closed(x, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(T, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), term_two(x, u, c, ns, ms, hm, K.and.l(Sl.Term.within(x, u), Sl.Term.within(T, u), w), K.and.l(Cl.Term.closed(x, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(c), V.Names.of(ns)), h)), term_two(T, u, c, ns, ms, hm, K.and.r(Sl.Term.within(x, u), Sl.Term.within(T, u), w), K.and.r(Cl.Term.closed(x, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(c), V.Names.of(ns)), h)))
    case Bk.Term.Let{q, +v, +f}:
      K.and.i(Cl.Term.closed(v, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(f, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), term_two(v, u, c, ns, ms, hm, K.and.l(Sl.Term.within(v, u), Sl.Term.within(f, u), w), K.and.l(Cl.Term.closed(v, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(c), V.Names.of(ns)), h)), term_two(f, u, c, ns, ms, hm, K.and.r(Sl.Term.within(v, u), Sl.Term.within(f, u), w), K.and.r(Cl.Term.closed(v, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(c), V.Names.of(ns)), h)))
    case Bk.Term.Typ{+q}:
      term_two(q, u, c, ns, ms, hm, w, h)
    case Bk.Term.Min{+x1, +x2}:
      K.and.i(Cl.Term.closed(x1, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(x2, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), term_two(x1, u, c, ns, ms, hm, K.and.l(Sl.Term.within(x1, u), Sl.Term.within(x2, u), w), K.and.l(Cl.Term.closed(x1, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(x2, V.Marks.of(c), V.Names.of(ns)), h)), term_two(x2, u, c, ns, ms, hm, K.and.r(Sl.Term.within(x1, u), Sl.Term.within(x2, u), w), K.and.r(Cl.Term.closed(x1, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(x2, V.Marks.of(c), V.Names.of(ns)), h)))
    case Bk.Term.All{q, +A, +B}:
      K.and.i(Cl.Term.closed(A, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(B, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), term_two(A, u, c, ns, ms, hm, K.and.l(Sl.Term.within(A, u), Sl.Term.within(B, u), w), K.and.l(Cl.Term.closed(A, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(c), V.Names.of(ns)), h)), term_two(B, u, c, ns, ms, hm, K.and.r(Sl.Term.within(A, u), Sl.Term.within(B, u), w), K.and.r(Cl.Term.closed(A, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(c), V.Names.of(ns)), h)))
    case Bk.Term.Lam{q, +f}:
      term_two(f, u, c, ns, ms, hm, w, h)
    case Bk.Term.App{q, +f, +x}:
      K.and.i(Cl.Term.closed(f, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(x, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), term_two(f, u, c, ns, ms, hm, K.and.l(Sl.Term.within(f, u), Sl.Term.within(x, u), w), K.and.l(Cl.Term.closed(f, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(x, V.Marks.of(c), V.Names.of(ns)), h)), term_two(x, u, c, ns, ms, hm, K.and.r(Sl.Term.within(f, u), Sl.Term.within(x, u), w), K.and.r(Cl.Term.closed(f, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(x, V.Marks.of(c), V.Names.of(ns)), h)))
    case Bk.Term.Sig{q, +A, +B}:
      K.and.i(Cl.Term.closed(A, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(B, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), term_two(A, u, c, ns, ms, hm, K.and.l(Sl.Term.within(A, u), Sl.Term.within(B, u), w), K.and.l(Cl.Term.closed(A, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(c), V.Names.of(ns)), h)), term_two(B, u, c, ns, ms, hm, K.and.r(Sl.Term.within(A, u), Sl.Term.within(B, u), w), K.and.r(Cl.Term.closed(A, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(B, V.Marks.of(c), V.Names.of(ns)), h)))
    case Bk.Term.Tup{q, +x1, +x2}:
      K.and.i(Cl.Term.closed(x1, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(x2, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), term_two(x1, u, c, ns, ms, hm, K.and.l(Sl.Term.within(x1, u), Sl.Term.within(x2, u), w), K.and.l(Cl.Term.closed(x1, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(x2, V.Marks.of(c), V.Names.of(ns)), h)), term_two(x2, u, c, ns, ms, hm, K.and.r(Sl.Term.within(x1, u), Sl.Term.within(x2, u), w), K.and.r(Cl.Term.closed(x1, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(x2, V.Marks.of(c), V.Names.of(ns)), h)))
    case Bk.Term.Prj{+h0}:
      term_two(h0, u, c, ns, ms, hm, w, h)
    case Bk.Term.Mat{k, +h0, +m}:
      K.and.i(Cl.Term.closed(h0, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(m, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), term_two(h0, u, c, ns, ms, hm, K.and.l(Sl.Term.within(h0, u), Sl.Term.within(m, u), w), K.and.l(Cl.Term.closed(h0, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(m, V.Marks.of(c), V.Names.of(ns)), h)), term_two(m, u, c, ns, ms, hm, K.and.r(Sl.Term.within(h0, u), Sl.Term.within(m, u), w), K.and.r(Cl.Term.closed(h0, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(m, V.Marks.of(c), V.Names.of(ns)), h)))
    case Bk.Term.Eql{+x1, +x2, +T}:
      +l = K.and.l(Bool.and(Sl.Term.within(x1, u), Sl.Term.within(x2, u)), Sl.Term.within(T, u), w)
      +g = K.and.r(Cl.Term.closed(x1, V.Marks.of(c), V.Names.of(ns)), Bool.and(Cl.Term.closed(x2, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(c), V.Names.of(ns))), h)
      K.and.i(Cl.Term.closed(x1, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Bool.and(Cl.Term.closed(x2, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(T, V.Marks.of(Z(ms, u, c)), V.Names.of(ms))), term_two(x1, u, c, ns, ms, hm, K.and.l(Sl.Term.within(x1, u), Sl.Term.within(x2, u), l), K.and.l(Cl.Term.closed(x1, V.Marks.of(c), V.Names.of(ns)), Bool.and(Cl.Term.closed(x2, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(c), V.Names.of(ns))), h)), K.and.i(Cl.Term.closed(x2, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(T, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), term_two(x2, u, c, ns, ms, hm, K.and.r(Sl.Term.within(x1, u), Sl.Term.within(x2, u), l), K.and.l(Cl.Term.closed(x2, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(c), V.Names.of(ns)), g)), term_two(T, u, c, ns, ms, hm, K.and.r(Bool.and(Sl.Term.within(x1, u), Sl.Term.within(x2, u)), Sl.Term.within(T, u), w), K.and.r(Cl.Term.closed(x2, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(T, V.Marks.of(c), V.Names.of(ns)), g))))
    case Bk.Term.Rwt{+e, +P, +f}:
      +l = K.and.l(Bool.and(Sl.Term.within(e, u), Sl.Term.within(P, u)), Sl.Term.within(f, u), w)
      +g = K.and.r(Cl.Term.closed(e, V.Marks.of(c), V.Names.of(ns)), Bool.and(Cl.Term.closed(P, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(c), V.Names.of(ns))), h)
      K.and.i(Cl.Term.closed(e, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Bool.and(Cl.Term.closed(P, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(f, V.Marks.of(Z(ms, u, c)), V.Names.of(ms))), term_two(e, u, c, ns, ms, hm, K.and.l(Sl.Term.within(e, u), Sl.Term.within(P, u), l), K.and.l(Cl.Term.closed(e, V.Marks.of(c), V.Names.of(ns)), Bool.and(Cl.Term.closed(P, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(c), V.Names.of(ns))), h)), K.and.i(Cl.Term.closed(P, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), Cl.Term.closed(f, V.Marks.of(Z(ms, u, c)), V.Names.of(ms)), term_two(P, u, c, ns, ms, hm, K.and.r(Sl.Term.within(e, u), Sl.Term.within(P, u), l), K.and.l(Cl.Term.closed(P, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(c), V.Names.of(ns)), g)), term_two(f, u, c, ns, ms, hm, K.and.r(Bool.and(Sl.Term.within(e, u), Sl.Term.within(P, u)), Sl.Term.within(f, u), w), K.and.r(Cl.Term.closed(P, V.Marks.of(c), V.Names.of(ns)), Cl.Term.closed(f, V.Marks.of(c), V.Names.of(ns)), g))))
    case Bk.Term.Enu{ks0}:
      {==}
    case Bk.Term.Lab{k0}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# The names of all parts
# ----------------------

def Defs.In(ds: Fi.Defs(), +js: Fi.Names()) -> Data:
  {Sl.Defs.within(ds, js) == True{} : Bool}

def Two.in(+T: Bk.Term, +v: Bk.Term, +js: Fi.Names()) -> Data:
  {Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)) == True{} : Bool}

def first(b: Bool, -k: Fi.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +r: Fi.Defs(), +js: Fi.Names(), h: Defs.In(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r), js), e: {b == True{} : Bool}) -> Two.in(T, v, js):
  match b:
    case True{}:
      K.and.l(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Sl.Defs.within(r, js), h)
    case False{}:
      K.ff(Two.in(T, v, js), e)

def others(b: Bool, -k: Fi.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +r: Fi.Defs(), +js: Fi.Names(), h: Defs.In(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r), js)) -> Defs.In(r, js):
  match b:
    case True{}:
      K.and.r(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Sl.Defs.within(r, js), h)
    case False{}:
      h

def two_in(+T: Bk.Term, +v: Bk.Term, +a: Fi.Names(), +b: Fi.Names(), +h: In(a, b), +w: Two.in(T, v, a)) -> Two.in(T, v, b):
  K.and.i(Sl.Term.within(T, b), Sl.Term.within(v, b), within_in(T, a, b, h, K.and.l(Sl.Term.within(T, a), Sl.Term.within(v, a), w)), within_in(v, a, b, h, K.and.r(Sl.Term.within(T, a), Sl.Term.within(v, a), w)))

def in_l(+a: Fi.Names(), +b: Fi.Names()) -> In(a, Join(a, b)):
  in_join_l(a, a, b, Pb.within_self(a))

def in_r(+a: Fi.Names(), +b: Fi.Names()) -> In(b, Join(a, b)):
  in_join_r(b, a, b, Pb.within_self(b))

def either_in(x: Bool, y: Bool, +T: Bk.Term, +v: Bk.Term, +a: Fi.Names(), +b: Fi.Names(), h: {Bool.or(x, y) == True{} : Bool}, ha: {x == True{} : Bool} -> Two.in(T, v, a), hb: {y == True{} : Bool} -> Two.in(T, v, b)) -> Two.in(T, v, Join(a, b)):
  match x y:
    case True{} _:
      two_in(T, v, a, Join(a, b), in_l(a, b), ha({==}))
    case False{} True{}:
      two_in(T, v, b, Join(a, b), in_r(a, b), hb({==}))
    case False{} False{}:
      K.ff(Two.in(T, v, Join(a, b)), h)

def join_closed(ds: Fi.Defs(), +a: Fi.Names(), +b: Fi.Names(), +ha: Defs.In(D.Defs.keep(ds, a), a), +hb: Defs.In(D.Defs.keep(ds, b), b)) -> Defs.In(D.Defs.keep(ds, Join(a, b)), Join(a, b)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Sb.closed_one(Th.Names.has(Join(a, b), k), k, T, v, o, D.Defs.keep(rest, Join(a, b)), Join(a, b),
        h => either_in(Th.Names.has(a, k), Th.Names.has(b, k), T, v, a, b, (%join_has(a, b, k) : {_ == True{} : Bool}; h), first(Th.Names.has(a, k), k, T, v, o, D.Defs.keep(rest, a), a, ha), first(Th.Names.has(b, k), k, T, v, o, D.Defs.keep(rest, b), b, hb)),
        join_closed(rest, a, b, others(Th.Names.has(a, k), k, T, v, o, D.Defs.keep(rest, a), a, ha), others(Th.Names.has(b, k), k, T, v, o, D.Defs.keep(rest, b), b, hb)))

def U(ps: List<&2, V.Part>) -> Fi.Names():
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Join(Sp.Part.ks(p), U(rest))

def Parts.In(+ds: Fi.Defs(), ps: List<&2, V.Part>) -> Data:
  Sp.Every(V.Part, ps, p => Sp.Part.In(ds, p))

def part_closed(+ds: Fi.Defs(), p: V.Part, h: Sp.Part.In(ds, p)) -> Defs.In(D.Defs.keep(ds, Sp.Part.ks(p)), Sp.Part.ks(p)):
  match h:
    case Sp.And{_, Sp.Piece{closed, _}}:
      closed

def part_knowns(+ds: Fi.Defs(), +p: V.Part, h: Sp.Part.In(ds, p)) -> Sp.KnownsIn(ds, Sp.Part.ks(p), 0n, ds):
  match h:
    case Sp.And{_, x}:
      Pk.knowns(ds, Sp.Part.ks(p), x)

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
      join_closed(ds, Sp.Part.ks(p), U(rest), part_closed(ds, p, a), u_closed(rest, ds, h))

def u_known(ps: List<&2, V.Part>, +ds: Fi.Defs(), h: Parts.In(ds, ps)) -> Sp.KnownsIn(ds, U(ps), 0n, ds):
  match ps h:
    case Nil{} _:
      none_known(ds, ds, 0n)
    case Con{+p, +rest} Sp.And{a, h}:
      Pk.join(ds, ds, Sp.Part.ks(p), U(rest), Join(Sp.Part.ks(p), U(rest)), 0n, covers(Join(Sp.Part.ks(p), U(rest)), Sp.Part.ks(p), U(rest), Pb.within_self(Join(Sp.Part.ks(p), U(rest)))), part_knowns(ds, p, a), u_known(rest, ds, h))

# a name that a part has
def part_has(p: V.Part, +k: Fi.Name(), m: Sp.Part.Marked(p), h: {V.Part.has(p, k) == True{} : Bool}) -> Has(Sp.Part.ks(p), k):
  match p:
    case V.Part{+ks, +s}:
      %Ck.marks(ks, k) : {_ == True{} : Bool}
      %m : {Y.Marks.has(k, _) == True{} : Bool}
      h

def either_has(x: Bool, y: Bool, +a: Fi.Names(), +b: Fi.Names(), +k: Fi.Name(), h: {Bool.or(x, y) == True{} : Bool}, ha: {x == True{} : Bool} -> Has(a, k), hb: {y == True{} : Bool} -> Has(b, k)) -> Has(Join(a, b), k):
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

def u_has(ps: List<&2, V.Part>, +ds: Fi.Defs(), +k: Fi.Name(), h: Parts.In(ds, ps), e: {V.Parts.has(ps, k) == True{} : Bool}) -> Has(U(ps), k):
  match ps h:
    case Nil{} _:
      K.ff({False{} == True{} : Bool}, e)
    case Con{+p, +rest} Sp.And{a, h}:
      either_has(V.Part.has(p, k), V.Parts.has(rest, k), Sp.Part.ks(p), U(rest), k, e, x => part_has(p, k, in_marked(ds, p, a), x), x => u_has(rest, ds, k, h, x))

# The parts with no hole, in the book with the bodies
# ---------------------------------------------------

def meets_apart(p: V.Part, open: Fi.Names(), m: Sp.Part.Marked(p), +h: {V.Part.meets(p, open) == False{} : Bool}) -> Apart(open, Sp.Part.ks(p)):
  match p open:
    case V.Part{ks, s} Nil{}:
      {==}
    case V.Part{+ks, +s} Con{+k, +rest}:
      +m = m
      K.and.i(Bool.not(Th.Names.has(ks, k)), Sl.Names.apart(rest, ks),
        not_true(Th.Names.has(ks, k), (%Ck.marks(ks, k) : {_ == False{} : Bool}; %m : {Y.Marks.has(k, _) == False{} : Bool}; R.or_l(Y.Marks.has(k, s), Y.Names.meet(rest, s), h))),
        meets_apart(V.Part{ks, s}, rest, m, R.or_r(Y.Marks.has(k, s), Y.Names.meet(rest, s), h)))

def flip(+a: Fi.Names(), +b: Fi.Names(), h: Apart(a, b)) -> Apart(b, a):
  apart_sym(b, a, b, Pb.within_self(b), h)

def plain_in(+ds: Fi.Defs(), +cs: Fi.Choices(), +open: Fi.Names(), +hc: In(Sh.Choices.names(cs), open), +p: V.Part, h: Sp.Part.In(ds, p), hm: {V.Part.meets(p, open) == False{} : Bool}) -> Sp.Part.In(Sh.Defs.with(ds, cs, Nil{}), p):
  match h:
    case Sp.And{+m, x}:
      Sp.And{m, (%Equal.sym(Fi.Defs(), D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), Sp.Part.ks(p)), D.Defs.keep(ds, Sp.Part.ks(p)),
        Fi.keep_with(ds, cs, Sp.Part.ks(p), apart_more(Sp.Part.ks(p), Sh.Choices.names(cs), open, hc, flip(open, Sp.Part.ks(p), meets_apart(p, open, m, hm))))) : Sp.Piece<Sp.Part.ks(p), _>; x)}

def plain_if(b: Bool, -p: V.Part, -rest: List<&2, V.Part>, +ds: Fi.Defs(), a: {b == False{} : Bool} -> Sp.Part.In(ds, p), h: Parts.In(ds, rest)) -> Parts.In(ds, T.Parts.plain.if(b, p, rest)):
  match b:
    case True{}:
      h
    case False{}:
      Sp.And{a({==}), h}

def plain_ok(ps: List<&2, V.Part>, +ds: Fi.Defs(), +cs: Fi.Choices(), +open: Fi.Names(), +hc: In(Sh.Choices.names(cs), open), h: Parts.In(ds, ps)) -> Parts.In(Sh.Defs.with(ds, cs, Nil{}), T.Parts.plain(ps, open)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{+p, +rest} Sp.And{a, h}:
      plain_if(V.Part.meets(p, open), p, T.Parts.plain(rest, open), Sh.Defs.with(ds, cs, Nil{}), e => plain_in(ds, cs, open, hc, p, a, e), plain_ok(rest, ds, cs, open, hc, h))

def u_plain_if(b: Bool, +p: V.Part, +rest: List<&2, V.Part>, +open: Fi.Names(), a: {b == False{} : Bool} -> Apart(Sp.Part.ks(p), open), h: Apart(U(rest), open)) -> Apart(U(T.Parts.plain.if(b, p, rest)), open):
  match b:
    case True{}:
      h
    case False{}:
      join_apart(Sp.Part.ks(p), U(rest), open, a({==}), h)

def u_plain(ps: List<&2, V.Part>, +ds: Fi.Defs(), +open: Fi.Names(), h: Parts.In(ds, ps)) -> Apart(U(T.Parts.plain(ps, open)), open):
  match ps h:
    case Nil{} _:
      {==}
    case Con{+p, +rest} Sp.And{a, h}:
      +m = in_marked(ds, p, a)
      u_plain_if(V.Part.meets(p, open), p, T.Parts.plain(rest, open), open, e => flip(open, Sp.Part.ks(p), meets_apart(p, open, m, e)), u_plain(rest, ds, open, h))

# The defs that need no question
# ------------------------------
#
# ds: the filled book. ds0: it with the bodies cs. dw: it with the bodies and the goals new. c: the part of the try.

def within_less(ds: Fi.Defs(), +js: Fi.Names(), +z: Fi.Names(), +h: Defs.In(ds, js)) -> Defs.In(D.Defs.keep(ds, z), js):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Sb.closed_one(Th.Names.has(z, k), k, T, v, o, D.Defs.keep(rest, z), js, e => K.and.l(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Sl.Defs.within(rest, js), h), within_less(rest, js, z, K.and.r(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Sl.Defs.within(rest, js), h)))

def Clo(ds: Fi.Defs(), +c: Fi.Names(), +ns: Fi.Names()) -> Data:
  {Cl.Defs.closed(ds, V.Marks.of(c), V.Names.of(ns)) == True{} : Bool}

def clo_if(b: Bool, +k: Fi.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Fi.Defs(), +r2: Fi.Defs(), +c: Fi.Names(), +ns: Fi.Names(), +h: Clo(Con{Bk.Def{k, T, v, o}, r}, c, ns), ih: Clo(r, c, ns) -> Clo(r2, c, ns)) -> Clo(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r2), c, ns):
  match b:
    case True{}:
      +t = Cl.Term.closed(T, V.Marks.of(c), V.Names.of(ns))
      +u = Cl.Term.closed(v, V.Marks.of(c), V.Names.of(ns))
      +w = Cl.Defs.closed(r, V.Marks.of(c), V.Names.of(ns))
      +w2 = Cl.Defs.closed(r2, V.Marks.of(c), V.Names.of(ns))
      K.and.i(t, Bool.and(u, w2), K.and.l(t, Bool.and(u, w), h), K.and.i(u, w2, K.and.l(u, w, K.and.r(t, Bool.and(u, w), h)), ih(K.and.r(u, w, K.and.r(t, Bool.and(u, w), h)))))
    case False{}:
      +t = Cl.Term.closed(T, V.Marks.of(c), V.Names.of(ns))
      +u = Cl.Term.closed(v, V.Marks.of(c), V.Names.of(ns))
      +w = Cl.Defs.closed(r, V.Marks.of(c), V.Names.of(ns))
      ih(K.and.r(u, w, K.and.r(t, Bool.and(u, w), h)))

def clo_less(ds: Fi.Defs(), +c: Fi.Names(), +ns: Fi.Names(), +z: Fi.Names(), +h: Clo(ds, c, ns)) -> Clo(D.Defs.keep(ds, z), c, ns):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      clo_if(Th.Names.has(z, k), k, T, v, o, rest, D.Defs.keep(rest, z), c, ns, h, x => clo_less(rest, c, ns, z, x))

def defs_two(ds: Fi.Defs(), +u: Fi.Names(), +c: Fi.Names(), +ns: Fi.Names(), +ms: Fi.Names(), +hm: In(ms, ns), +w: Defs.In(ds, u), +h: Clo(ds, c, ns)) -> Clo(ds, Z(ms, u, c), ms):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      +z = Z(ms, u, c)
      +t = Cl.Term.closed(T, V.Marks.of(c), V.Names.of(ns))
      +b = Cl.Term.closed(v, V.Marks.of(c), V.Names.of(ns))
      +e = Cl.Defs.closed(r, V.Marks.of(c), V.Names.of(ns))
      +g = K.and.r(t, Bool.and(b, e), h)
      +x = K.and.l(Bool.and(Sl.Term.within(T, u), Sl.Term.within(v, u)), Sl.Defs.within(r, u), w)
      K.and.i(Cl.Term.closed(T, V.Marks.of(z), V.Names.of(ms)), Bool.and(Cl.Term.closed(v, V.Marks.of(z), V.Names.of(ms)), Cl.Defs.closed(r, V.Marks.of(z), V.Names.of(ms))),
        term_two(T, u, c, ns, ms, hm, K.and.l(Sl.Term.within(T, u), Sl.Term.within(v, u), x), K.and.l(t, Bool.and(b, e), h)),
        K.and.i(Cl.Term.closed(v, V.Marks.of(z), V.Names.of(ms)), Cl.Defs.closed(r, V.Marks.of(z), V.Names.of(ms)),
          term_two(v, u, c, ns, ms, hm, K.and.r(Sl.Term.within(T, u), Sl.Term.within(v, u), x), K.and.l(b, e, g)),
          defs_two(r, u, c, ns, ms, hm, K.and.r(Bool.and(Sl.Term.within(T, u), Sl.Term.within(v, u)), Sl.Defs.within(r, u), w), K.and.r(b, e, g))))

def fact_old(b: Bool, -ds: Fi.Defs(), -ps: Fi.Names(), -i: Nat, x: Sp.Known.if(b, ds, i)) -> Cr.Fact.if(b, ds, ps, i):
  match b:
    case True{}:
      Cr.Fact.old{x}
    case False{}:
      Unit{}

def facts_old(-ds: Fi.Defs(), rest: Fi.Defs(), -ps: Fi.Names(), +cs: Fi.Names(), +i: Nat, xs: Sp.KnownsIn(ds, cs, i, rest)) -> Cr.Facts(ds, ps, cs, i, rest):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, _, _, _}, +more} Sp.And{x, xs}:
      Sp.And{fact_old(Th.Names.has(cs, k), ds, ps, i, x), facts_old(ds, more, ps, cs, 1n+i, xs)}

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

def z_names(+ms: Fi.Names(), +u: Fi.Names(), +c: Fi.Names()) -> In(Z(ms, u, c), ms):
  Pk.meet_left(ms, Pk.Meet(u, c))

def z_u(+ms: Fi.Names(), +u: Fi.Names(), +c: Fi.Names()) -> In(Z(ms, u, c), u):
  in_two(Z(ms, u, c), Pk.Meet(u, c), u, Pk.meet_right(ms, Pk.Meet(u, c)), Pk.meet_left(u, c))

def z_c(+ms: Fi.Names(), +u: Fi.Names(), +c: Fi.Names()) -> In(Z(ms, u, c), c):
  in_two(Z(ms, u, c), Pk.Meet(u, c), c, Pk.meet_right(ms, Pk.Meet(u, c)), Pk.meet_right(u, c))

# the names of the part that a part with no hole has
def Old(+ds: Fi.Defs(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names()) -> Fi.Names():
  Z(Sl.Defs.names(ds), U(T.Parts.plain(ps, open)), c)

# what the core gets for the try
def Book(+dw: Fi.Defs(), +c: Fi.Names(), +heads: Fi.Names(), +plain: Bool, +new: Fi.News(), +n: Nat) -> Fi.Defs():
  List.append(&2, Bk.Def, Sl.Defs.headed(D.Defs.keep(dw, c), heads, plain), T.Goals.types(new, n))

type Try<-ds: Fi.Defs(), -cs: Fi.Choices(), -new: Fi.News(), -open: Fi.Names(), -c: Fi.Names(), -heads: Fi.Names(), -n: Nat> is Data:
  Try{
    hc: In(Sh.Choices.names(cs), open), hn: Apart(Sh.News.names(new), Sl.Defs.names(ds)), hk: Clo(D.Defs.keep(Sh.Defs.with(ds, cs, new), c), c, Sl.Defs.names(Sh.Defs.with(ds, cs, new))),
    hh: In(heads, Join(open, Sh.News.names(new))), hl: {Nat.is_lt(T.Names.longest(c), n) == True{} : Bool}}

def old_news(+ds: Fi.Defs(), +new: Fi.News(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names(), hn: Apart(Sh.News.names(new), Sl.Defs.names(ds))) -> Apart(Sh.News.names(new), Old(ds, ps, open, c)):
  apart_more(Sh.News.names(new), Old(ds, ps, open, c), Sl.Defs.names(ds), z_names(Sl.Defs.names(ds), U(T.Parts.plain(ps, open)), c), hn)

def old_same(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names(), hn: Apart(Sh.News.names(new), Sl.Defs.names(ds))) ->
  {D.Defs.keep(D.Defs.keep(Sh.Defs.with(ds, cs, new), c), Old(ds, ps, open, c)) == D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), Old(ds, ps, open, c)) : Fi.Defs()}:
  +z = Old(ds, ps, open, c)
  %Pk.keep_sub(Sh.Defs.with(ds, cs, new), c, z, z_c(Sl.Defs.names(ds), U(T.Parts.plain(ps, open)), c)) : {_ == D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), z) : Fi.Defs()}
  Fi.keep_news(ds, cs, new, z, old_news(ds, new, ps, open, c, hn))

def old_rests(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names(), +hn: Apart(Sh.News.names(new), Sl.Defs.names(ds)), +hk: Clo(D.Defs.keep(Sh.Defs.with(ds, cs, new), c), c, Sl.Defs.names(Sh.Defs.with(ds, cs, new))),
  hu: Defs.In(D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), U(T.Parts.plain(ps, open))), U(T.Parts.plain(ps, open)))) -> Cr.Rests(Sh.Defs.with(ds, cs, Nil{}), Old(ds, ps, open, c), D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), Old(ds, ps, open, c))):
  +z = Old(ds, ps, open, c)
  +u = U(T.Parts.plain(ps, open))
  +d0 = Sh.Defs.with(ds, cs, Nil{})
  +dw = Sh.Defs.with(ds, cs, new)
  %Equal.sym(Fi.Names(), Sl.Defs.names(d0), Sl.Defs.names(ds), Fi.with_names(ds, cs)) : {Cl.Defs.closed(D.Defs.keep(d0, z), V.Marks.of(z), V.Names.of(_)) == True{} : Bool}
  defs_two(D.Defs.keep(d0, z), u, c, Sl.Defs.names(dw), Sl.Defs.names(ds), names_go(Sl.Defs.names(ds), ds, cs, new, Pb.within_self(Sl.Defs.names(ds))),
    (%Equal.sym(Fi.Defs(), D.Defs.keep(d0, z), D.Defs.keep(D.Defs.keep(d0, u), z), Pk.keep_sub(d0, u, z, z_u(Sl.Defs.names(ds), u, c))) : Defs.In(_, u); within_less(D.Defs.keep(d0, u), u, z, hu)),
    (%old_same(ds, cs, new, ps, open, c, hn) : Clo(_, c, Sl.Defs.names(dw)); clo_less(D.Defs.keep(dw, c), c, Sl.Defs.names(dw), z, hk)))

def old_piece(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names(), +hc: In(Sh.Choices.names(cs), open), +hn: Apart(Sh.News.names(new), Sl.Defs.names(ds)), +hk: Clo(D.Defs.keep(Sh.Defs.with(ds, cs, new), c), c, Sl.Defs.names(Sh.Defs.with(ds, cs, new))), h: Parts.In(ds, ps)) ->
  Sp.Piece<Old(ds, ps, open, c), D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), Old(ds, ps, open, c))>:
  +z = Old(ds, ps, open, c)
  +u = U(T.Parts.plain(ps, open))
  +d0 = Sh.Defs.with(ds, cs, Nil{})
  +hp : Parts.In(d0, T.Parts.plain(ps, open)) = plain_ok(ps, ds, cs, open, hc, h)
  +kn = Pk.less(d0, d0, u, z, 0n, z_u(Sl.Defs.names(ds), u, c), u_known(T.Parts.plain(ps, open), d0, hp))
  Pk.piece(d0, z, Cr.closed(d0, d0, z, 0n, z, Pb.within_self(z), Pa.drop_zero(d0), facts_old(d0, d0, z, z, 0n, kn), old_rests(ds, cs, new, ps, open, c, hn, hk, u_closed(T.Parts.plain(ps, open), d0, hp))), kn)

def old_bare(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names(), +heads: Fi.Names(), +plain: Bool, +n: Nat, h: Try<ds, cs, new, open, c, heads, n>, hu: Apart(U(T.Parts.plain(ps, open)), open)) ->
  {Fl.Bare(D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), Old(ds, ps, open, c))) == Fl.Bare(D.Defs.keep(Book(Sh.Defs.with(ds, cs, new), c, heads, plain, new, n), Old(ds, ps, open, c))) : Fi.Defs()}:
  match h:
    case Try{+hc, +hn, +hk, +hh, +hl}:
      +z = Old(ds, ps, open, c)
      +u = U(T.Parts.plain(ps, open))
      +dw = Sh.Defs.with(ds, cs, new)
      +d0 = Sh.Defs.with(ds, cs, Nil{})
      +hd = Sl.Defs.headed(D.Defs.keep(dw, c), heads, plain)
      %Equal.sym(Fi.Defs(), D.Defs.keep(Book(dw, c, heads, plain, new, n), z), List.append(&2, Bk.Def, D.Defs.keep(hd, z), D.Defs.keep(T.Goals.types(new, n), z)), Fl.keep_app(hd, T.Goals.types(new, n), z)) : {Fl.Bare(D.Defs.keep(d0, z)) == Fl.Bare(_) : Fi.Defs()}
      %Equal.sym(Fi.Defs(), D.Defs.keep(T.Goals.types(new, n), z), Nil{}, Fl.types_out(new, n, c, z, z_c(Sl.Defs.names(ds), u, c), hl)) : {Fl.Bare(D.Defs.keep(d0, z)) == Fl.Bare(List.append(&2, Bk.Def, D.Defs.keep(hd, z), _)) : Fi.Defs()}
      %Equal.sym(Fi.Defs(), List.append(&2, Bk.Def, D.Defs.keep(hd, z), Nil{}), D.Defs.keep(hd, z), Fl.app_nil(D.Defs.keep(hd, z))) : {Fl.Bare(D.Defs.keep(d0, z)) == Fl.Bare(_) : Fi.Defs()}
      %old_same(ds, cs, new, ps, open, c, hn) : {Fl.Bare(_) == Fl.Bare(D.Defs.keep(hd, z)) : Fi.Defs()}
      Fl.keep_headed(D.Defs.keep(dw, c), heads, plain, z, apart_more(z, heads, Join(open, Sh.News.names(new)), hh,
        apart_join(z, open, Sh.News.names(new), apart_less(z, u, open, z_u(Sl.Defs.names(ds), u, c), hu), flip(Sh.News.names(new), z, old_news(ds, new, ps, open, c, hn)))))

# Each of these names is known in the book of the try
def old_known(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +open: Fi.Names(), +c: Fi.Names(), +heads: Fi.Names(), +plain: Bool, +n: Nat, +h: Try<ds, cs, new, open, c, heads, n>, +hp: Parts.In(ds, ps)) ->
  Sp.KnownsIn(Book(Sh.Defs.with(ds, cs, new), c, heads, plain, new, n), Old(ds, ps, open, c), 0n, Book(Sh.Defs.with(ds, cs, new), c, heads, plain, new, n)):
  match h:
    case Try{+hc, +hn, +hk, +hh, +hl}:
      +z = Old(ds, ps, open, c)
      +b = Book(Sh.Defs.with(ds, cs, new), c, heads, plain, new, n)
      Pk.knowns(b, z, Fl.piece(D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), z), D.Defs.keep(b, z), z, old_bare(ds, cs, new, ps, open, c, heads, plain, n, Try{hc, hn, hk, hh, hl}, u_plain(ps, ds, open, hp)), old_piece(ds, cs, new, ps, open, c, hc, hn, hk, hp)))
