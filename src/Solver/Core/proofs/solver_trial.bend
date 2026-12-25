import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ../ones.bend as O
import ../turns.bend as T
import ./edit_refs.bend as R
import ./laws.bend as Lp
import ./part_known.bend as Pk
import ./part_proof.bend as Pp
import ./run_clear.bend as Cr
import ./solver_check.bend as Ck
import ./solver_failed.bend as Fd
import ./solver_fill.bend as Fi
import ./solver_flat.bend as Fl
import ./solver_hints.bend as H
import ./solver_jobs.bend as Jb
import ./solver_part.bend as Pt
import ./solver_plain.bend as Pl
import ./solver_run.bend as Rn
import ./solver_shelf.bend as Sf
import ./solver_whole.bend as Wh

# What the core says of a try
# ===========================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# Each def of the book but the heads has a 1
# ------------------------------------------

def why_head(b: Bool, c: Bool, +j: Nat, +n: Fi.Name(), +w: Word(8n), +more: List<&2, V.Why>, +rest: List<&2, V.Why>, +heads: Fi.Names(), +k: Fi.Name(), +eb: {Sd.Name.is_eq(n, k) == b : Bool}, +ec: {Th.Names.has(heads, n) == c : Bool}, hn: Is(T.Whys.none(T.Whys.out.if(c, V.Why{j, n, w}, rest))), h: Is(Bool.or(b, Rn.Whys.has(more, k))),
  go: Is(T.Whys.none(rest)) -> Is(Rn.Whys.has(more, k)) -> Pl.Has(heads, k)) -> Pl.Has(heads, k):
  match b c:
    case _ False{}:
      K.ff(Pl.Has(heads, k), hn)
    case True{} True{}:
      %Np.name.eq(n, k, eb) : Pl.Has(heads, _)
      ec
    case False{} True{}:
      go(hn, h)

# with nothing left of what was refused, all of it are heads
def none_head(why: List<&2, V.Why>, +heads: Fi.Names(), +k: Fi.Name(), hn: Is(T.Whys.none(T.Whys.out(why, heads))), h: Is(Rn.Whys.has(why, k))) -> Pl.Has(heads, k):
  match why:
    case Nil{}:
      K.ff(Pl.Has(heads, k), h)
    case Con{V.Why{+j, +n, +w}, +more}:
      why_head(Sd.Name.is_eq(n, k), Th.Names.has(heads, n), j, n, w, more, T.Whys.out(more, heads), heads, k, {==}, {==}, hn, h, x => y => none_head(more, heads, k, x, y))

def left_here(b: Bool, +j: Fi.Name(), +hs: Fi.Names(), +k: Fi.Name(), +rest: Fi.Names(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, ec: {Th.Names.has(hs, j) == False{} : Bool}, h: Is(Bool.or(b, Th.Names.has(rest, k))), go: Pl.Has(rest, k) -> Pl.Not(hs, k)) -> Pl.Not(hs, k):
  match b:
    case True{}:
      %Np.name.eq(j, k, eb) : Pl.Not(hs, _)
      ec
    case False{}:
      go(h)

def left_not_if(b: Bool, c: Bool, +j: Fi.Name(), +hs: Fi.Names(), +k: Fi.Name(), +rest: Fi.Names(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, ec: {Th.Names.has(hs, j) == c : Bool}, h: Pl.Has(V.Names.left.if(c, j, rest), k), go: Pl.Has(rest, k) -> Pl.Not(hs, k)) -> Pl.Not(hs, k):
  match c:
    case True{}:
      go(h)
    case False{}:
      left_here(b, j, hs, k, rest, eb, ec, (%eb : Is(Bool.or(_, Th.Names.has(rest, k))); h), go)

# a name that is left is none of the names hs
def left_not(ks: Fi.Names(), +hs: Fi.Names(), +k: Fi.Name(), h: Pl.Has(V.Names.left(ks, hs), k)) -> Pl.Not(hs, k):
  match ks:
    case Nil{}:
      K.ff(Pl.Not(hs, k), h)
    case Con{+j, +rest}:
      left_not_if(Sd.Name.is_eq(j, k), Th.Names.has(hs, j), j, hs, k, V.Names.left(rest, hs), {==}, {==}, h, x => left_not(rest, hs, k, x))

def left_in_if(c: Bool, +j: Fi.Name(), +hs: Fi.Names(), +rest: Fi.Names(), +ks: Fi.Names(), h: Pl.In(rest, ks)) -> Pl.In(V.Names.left.if(c, j, rest), Con{j, ks}):
  match c:
    case True{}:
      Pb.within_more(rest, ks, j, h)
    case False{}:
      K.and.i(Th.Names.has(Con{j, ks}, j), Th.Names.within(rest, Con{j, ks}), Jb.has_first(j, ks), Pb.within_more(rest, ks, j, h))

def left_in(ks: Fi.Names(), +hs: Fi.Names()) -> Pl.In(V.Names.left(ks, hs), ks):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      left_in_if(Th.Names.has(hs, j), j, hs, V.Names.left(rest, hs), rest, left_in(rest, hs))

def name_of(m: Maybe<&2, Bk.Def>, d: Bk.Def) -> Fi.Name():
  match m:
    case Some{x}:
      L.Def.name(x)
    case None{}:
      L.Def.name(d)

def same_name(-ds: Fi.Defs(), -i: Nat, +d: Bk.Def, +e: Bk.Def, a: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, b: {List.get(&2, Bk.Def, ds, i) == Some{e} : Maybe<&2, Bk.Def>}) -> {L.Def.name(d) == L.Def.name(e) : Fi.Name()}:
  Equal.cong(Maybe<&2, Bk.Def>, Fi.Name(), m => name_of(m, d), Some{d}, Some{e}, Equal.trans(Maybe<&2, Bk.Def>, Some{d}, List.get(&2, Bk.Def, ds, i), Some{e}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), Some{d}, a), b))

def neither(a: Bool, b: Bool, -G: Type, h: Is(Bool.or(a, b)), ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) -> G:
  match a b:
    case True{} _:
      K.ft(G, ha)
    case False{} True{}:
      K.ft(G, hb)
    case False{} False{}:
      K.ff(G, h)

# old: the names that the core was not asked for
def judged_found(-ds: Fi.Defs(), +old: Fi.Names(), -why: List<&2, V.Why>, -i: Nat, +d: Bk.Def, +heads: Fi.Names(), +z: Fi.Names(), at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, +nh: Pl.Not(heads, L.Def.name(d)), nz: Pl.Not(z, L.Def.name(d)),
  ho: Pl.In(old, Pl.Join(heads, z)), hw: Is(Rn.Whys.has(why, L.Def.name(d))) -> Pl.Has(heads, L.Def.name(d)), j: Rn.Judged<ds, V.Marks.of(old), why, i>) -> L.Found<ds, i>:
  match j:
    case Rn.Judged.one{f}:
      f
    case Rn.Judged.held{+e, get, h}:
      neither(Th.Names.has(heads, L.Def.name(d)), Th.Names.has(z, L.Def.name(d)), L.Found<ds, i>,
        (%Pl.join_has(heads, z, L.Def.name(d)) : Is(_)
          Pk.within_has(old, Pl.Join(heads, z), L.Def.name(d), ho, (%Ck.marks(old, L.Def.name(d)) : Is(_); %same_name(ds, i, e, d, get, at) : Is(Y.Marks.has(_, V.Marks.of(old))); h))), nh, nz)
    case Rn.Judged.no{+e, get, h}:
      Fi.not_true(L.Found<ds, i>, Th.Names.has(heads, L.Def.name(d)), nh, hw((%same_name(ds, i, e, d, get, at) : Is(Rn.Whys.has(why, _)); h)))

def found_if(b: Bool, -ds: Fi.Defs(), -i: Nat, go: Is(b) -> L.Found<ds, i>) -> Sp.Found.if(b, ds, i):
  match b:
    case True{}:
      go({==})
    case False{}:
      Unit{}

def found_at(+ds: Fi.Defs(), +old: Fi.Names(), +why: List<&2, V.Why>, +heads: Fi.Names(), +z: Fi.Names(), +ns: Fi.Names(), +i: Nat, +k: Fi.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, ho: Pl.In(old, Pl.Join(heads, z)), hn: Is(T.Whys.none(T.Whys.out(why, heads))),
  js: Rn.AllJudged(ds, V.Marks.of(old), why, List.length(&2, Bk.Def, ds)), +h: Pl.Has(V.Names.left(V.Names.left(ns, heads), z), k)) -> L.Found<ds, i>:
  +l = V.Names.left(ns, heads)
  judged_found(ds, old, why, i, Bk.Def{k, T, v, o}, heads, z, at, left_not(ns, heads, k, Pk.within_has(V.Names.left(l, z), l, k, left_in(l, z), h)), left_not(l, z, k, h), ho, x => none_head(why, heads, k, hn, x),
    Cr.judged_at(List.length(&2, Bk.Def, ds), ds, V.Marks.of(old), why, js, i, Lp.get_lt(Bk.Def, ds, i, Bk.Def{k, T, v, o}, at)))

def founds(+ds: Fi.Defs(), rest: Fi.Defs(), +old: Fi.Names(), +why: List<&2, V.Why>, +heads: Fi.Names(), +z: Fi.Names(), +ns: Fi.Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Fi.Defs()}, +ho: Pl.In(old, Pl.Join(heads, z)), +hn: Is(T.Whys.none(T.Whys.out(why, heads))), +js: Rn.AllJudged(ds, V.Marks.of(old), why, List.length(&2, Bk.Def, ds))) ->
  Sp.Founds.in(ds, V.Names.left(V.Names.left(ns, heads), z), i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      +at = Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e)
      Sp.And{
        found_if(Th.Names.has(V.Names.left(V.Names.left(ns, heads), z), k), ds, i, h => found_at(ds, old, why, heads, z, ns, i, k, T, v, o, at, ho, hn, js, h)),
        founds(ds, r, old, why, heads, z, ns, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), ho, hn, js)}

# A try and its book
# ------------------
#
# w: the world that the book gives. x0: the shelf of its filled book. all, new: the bodies and the goals of the try.

def Filled(+i: S.Instance, +w: Fi.World()) -> Fi.Defs():
  D.Instance.fill(i, w)

def Own(+i: S.Instance) -> Fi.Names():
  Sl.Defs.names(Old.Instance.book(i))

type Base<-i: S.Instance, -w: Fi.World(), -x0: Sh.Shelf, -all: Fi.Choices(), -new: Fi.News()> is Data:
  Base{
    en: {List.length(&2, Bk.Term, w) == List.length(&2, Fi.Name(), Sl.Instance.open(i)) : Nat}, sf: Sp.Shelf.For<x0, Filled(i, w)>, ha: Pl.In(Sh.Choices.names(all), Sl.Instance.open(i)),
    hw: Pl.In(Sl.Instance.open(i), Own(i)), hp: Pl.In(Sh.News.places(new), Own(i)), hn: Pl.Apart(Sh.News.names(new), Own(i))}

def X1(+x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News()) -> Sh.Shelf:
  Sh.Shelf.with(x0, all, new)

def Asked(+ks: Fi.Names(), +new: Fi.News()) -> Fi.Names():
  Pl.Join(ks, Sh.News.names(new))

# the names of all that the question and the goals rest on
def Cs(+x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names()) -> Fi.Names():
  Pt.C(X1(x0, all, new), Asked(ks, new))

def Dw(+i: S.Instance, +w: Fi.World(), +all: Fi.Choices(), +new: Fi.News()) -> Fi.Defs():
  Sh.Defs.with(Filled(i, w), all, new)

def Left(+i: S.Instance, +all: Fi.Choices(), +new: Fi.News()) -> Fi.Names():
  Pl.Join(V.Names.left(Sl.Instance.open(i), Sh.Choices.names(all)), Sh.News.names(new))

def Heads(+i: S.Instance, +all: Fi.Choices(), +new: Fi.News(), +c: Fi.Names()) -> Fi.Names():
  T.Names.in(Left(i, all, new), V.Part.of(c))

def Shelf.now(+i: S.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), b: Base<i, w, x0, all, new>) -> Sp.Shelf.For<X1(x0, all, new), Dw(i, w, all, new)>:
  match b:
    case Base{en, sf, ha, hw, hp, hn}:
      Sp.For.with{x0, Filled(i, w), all, new, sf, (%Equal.sym(Fi.Names(), Sl.Defs.names(Filled(i, w)), Own(i), Fd.names_fill(i, w)) : Pl.In(Sh.Choices.names(all), _); Pl.in_two(Sh.Choices.names(all), Sl.Instance.open(i), Own(i), ha, hw)),
        (%Equal.sym(Fi.Names(), Sl.Defs.names(Filled(i, w)), Own(i), Fd.names_fill(i, w)) : Pl.In(Sh.News.places(new), _); hp), {==}, {==}}

def in_within_if(b: Bool, +k: Fi.Name(), +rest: Fi.Names(), +js: Fi.Names(), hk: Pl.Has(js, k), h: Pl.In(rest, js)) -> Pl.In(V.Names.left.if(b, k, rest), js):
  match b:
    case True{}:
      h
    case False{}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(rest, js), hk, h)

def in_within(ks: Fi.Names(), +p: V.Part, +js: Fi.Names(), +h: Pl.In(ks, js)) -> Pl.In(T.Names.in(ks, p), js):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      in_within_if(Bool.not(V.Part.has(p, k)), k, T.Names.in(rest, p), js, K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), h), in_within(rest, p, js, K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), h)))

def in_has_if(b: Bool, c: Bool, +j: Fi.Name(), +k: Fi.Name(), +rest: Fi.Names(), +p: V.Part, +eb: {Sd.Name.is_eq(j, k) == b : Bool}, +ec: {V.Part.has(p, j) == c : Bool}, hp: Is(V.Part.has(p, k)), h: Is(Bool.or(b, Th.Names.has(rest, k))), go: Pl.Has(rest, k) -> Pl.Has(T.Names.in(rest, p), k)) ->
  Pl.Has(V.Names.left.if(Bool.not(c), j, T.Names.in(rest, p)), k):
  match b c:
    case False{} False{}:
      go(h)
    case False{} True{}:
      Fi.later(Sd.Name.is_eq(j, k), Th.Names.has(T.Names.in(rest, p), k), go(h))
    case True{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : Is(Bool.or(_, Th.Names.has(T.Names.in(rest, p), k)))
      {==}
    case True{} False{}:
      Fi.not_true(Pl.Has(T.Names.in(rest, p), k), V.Part.has(p, j), ec, (%Equal.sym(Fi.Name(), j, k, Np.name.eq(j, k, eb)) : Is(V.Part.has(p, _)); hp))

def in_has(ks: Fi.Names(), +p: V.Part, +k: Fi.Name(), +hp: Is(V.Part.has(p, k)), h: Pl.Has(ks, k)) -> Pl.Has(T.Names.in(ks, p), k):
  match ks:
    case Nil{}:
      K.ff(Pl.Has(Nil{}, k), h)
    case Con{+j, +rest}:
      in_has_if(Sd.Name.is_eq(j, k), V.Part.has(p, j), j, k, rest, p, {==}, {==}, hp, h, x => in_has(rest, p, k, hp, x))

def join_in(a: Fi.Names(), +b: Fi.Names(), +js: Fi.Names(), +ha: Pl.In(a, js), hb: Pl.In(b, js)) -> Pl.In(Pl.Join(a, b), js):
  match a:
    case Nil{}:
      hb
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(Pl.Join(rest, b), js), K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), ha), join_in(rest, b, js, K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), ha), hb))

def left_join(+i: S.Instance, +all: Fi.Choices(), +new: Fi.News()) -> Pl.In(Left(i, all, new), Pl.Join(Sl.Instance.open(i), Sh.News.names(new))):
  +l = V.Names.left(Sl.Instance.open(i), Sh.Choices.names(all))
  join_in(l, Sh.News.names(new), Pl.Join(Sl.Instance.open(i), Sh.News.names(new)), Pl.in_two(l, Sl.Instance.open(i), Pl.Join(Sl.Instance.open(i), Sh.News.names(new)), left_in(Sl.Instance.open(i), Sh.Choices.names(all)), Pl.in_l(Sl.Instance.open(i), Sh.News.names(new))),
    Pl.in_r(Sl.Instance.open(i), Sh.News.names(new)))

def N(+c: Fi.Names()) -> Nat:
  1n+T.Names.longest(c)

# what the core gets
def Tb(+i: S.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +plain: Bool) -> Fi.Defs():
  Pl.Book(Dw(i, w, all, new), Cs(x0, all, new, ks), Heads(i, all, new, Cs(x0, all, new, ks)), plain, new, N(Cs(x0, all, new, ks)))

def try_ok(+i: S.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +b: Base<i, w, x0, all, new>) ->
  Pl.Try<Filled(i, w), all, new, Sl.Instance.open(i), Cs(x0, all, new, ks), Heads(i, all, new, Cs(x0, all, new, ks)), N(Cs(x0, all, new, ks))>:
  match b:
    case Base{en, sf, ha, hw, hp, hn}:
      +c = Cs(x0, all, new, ks)
      Pl.Try{ha, (%Equal.sym(Fi.Names(), Sl.Defs.names(Filled(i, w)), Own(i), Fd.names_fill(i, w)) : Pl.Apart(Sh.News.names(new), _); hn), Pt.closed(X1(x0, all, new), Dw(i, w, all, new), Shelf.now(i, w, x0, all, new, b), Asked(ks, new)),
        in_within(Left(i, all, new), V.Part.of(c), Pl.Join(Sl.Instance.open(i), Sh.News.names(new)), left_join(i, all, new)), K.le.lt(T.Names.longest(c), N(c), K.le.refl(N(c)))}

# What was accepted before
# ------------------------

def Plain(+i: S.Instance, +ps: List<&2, V.Part>) -> List<&2, V.Part>:
  T.Parts.plain(ps, Sl.Instance.open(i))

def Known(+i: S.Instance, +ps: List<&2, V.Part>, +c: Fi.Names(), step: Nat) -> V.Part:
  V.Part.known(step, Plain(i, ps), Nm.Trie.empty{}, V.Part.of(c))

def ones_empty(+k: Fi.Name()) -> {O.Ones.has(Nm.Trie.empty{}, k) == False{} : Bool}:
  {==}

def known_if(b: Bool, +k: Fi.Name(), +rest: Fi.Names(), +to: Fi.Names(), hk: Is(b) -> Pl.Has(to, k), h: Pl.In(rest, to)) -> Pl.In(V.Names.known.if(b, k, rest), to):
  match b:
    case True{}:
      K.and.i(Th.Names.has(to, k), Th.Names.within(rest, to), hk({==}), h)
    case False{}:
      h

def no_ones(b: Bool, +k: Fi.Name(), h: Is(Bool.or(b, O.Ones.has(Nm.Trie.empty{}, k)))) -> Is(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff(Is(False{}), (%Equal.sym(Bool, O.Ones.has(Nm.Trie.empty{}, k), False{}, ones_empty(k)) : Is(_); h))

def old_name(b: Bool, +i: S.Instance, +w: Fi.World(), +all: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +c: Fi.Names(), +k: Fi.Name(), +eb: {Th.Names.has(Sh.News.names(new), k) == b : Bool}, +hc: Pl.In(c, Sl.Defs.names(Dw(i, w, all, new))), +hk: Pl.Has(c, k), hu: Pl.Has(Pl.U(Plain(i, ps)), k)) ->
  Pl.Has(Pl.Join(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c)), k):
  match b:
    case True{}:
      Pl.join_l(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c), k, in_has(Left(i, all, new), V.Part.of(c), k, (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : Is(_); hk), Pl.join_r(V.Names.left(Sl.Instance.open(i), Sh.Choices.names(all)), Sh.News.names(new), k, eb)))
    case False{}:
      Pl.join_r(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c), k, Pk.meet_has(Sl.Defs.names(Filled(i, w)), Pk.Meet(Pl.U(Plain(i, ps)), c), k, Fi.names_back(Filled(i, w), all, new, k, eb, Pk.within_has(c, Sl.Defs.names(Dw(i, w, all, new)), k, hc, hk)), Pk.meet_has(Pl.U(Plain(i, ps)), c, k, hu, hk)))

def old_all(js: Fi.Names(), +i: S.Instance, +w: Fi.World(), +all: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +c: Fi.Names(), +hc: Pl.In(c, Sl.Defs.names(Dw(i, w, all, new))), +hj: Pl.In(js, c), +hp: Pl.Parts.In(Dw(i, w, all, Nil{}), Plain(i, ps))) ->
  Pl.In(V.Names.known(js, Plain(i, ps), Nm.Trie.empty{}), Pl.Join(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c))):
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +to = Pl.Join(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c))
      known_if(Bool.or(V.Parts.has(Plain(i, ps), k), O.Ones.has(Nm.Trie.empty{}, k)), k, V.Names.known(rest, Plain(i, ps), Nm.Trie.empty{}), to,
        h => old_name(Th.Names.has(Sh.News.names(new), k), i, w, all, new, ps, c, k, {==}, hc, K.and.l(Th.Names.has(c, k), Th.Names.within(rest, c), hj), Pl.u_has(Plain(i, ps), Dw(i, w, all, Nil{}), k, hp, no_ones(V.Parts.has(Plain(i, ps), k), k, h))),
        old_all(rest, i, w, all, new, ps, c, hc, K.and.r(Th.Names.has(c, k), Th.Names.within(rest, c), hj), hp))

def old_in(step: Nat, +i: S.Instance, +w: Fi.World(), +all: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +c: Fi.Names(), hc: Pl.In(c, Sl.Defs.names(Dw(i, w, all, new))), hp: Pl.Parts.In(Dw(i, w, all, Nil{}), Plain(i, ps))) ->
  Pl.In(Sp.Part.ks(Known(i, ps, c, step)), Pl.Join(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c))):
  match step:
    case 0n:
      old_all(c, i, w, all, new, ps, c, hc, Pb.within_self(c), hp)
    case 1n+_:
      {==}

def known_marked(step: Nat, +i: S.Instance, +ps: List<&2, V.Part>, +c: Fi.Names()) -> {Rn.Part.s(Known(i, ps, c, step)) == V.Marks.of(Sp.Part.ks(Known(i, ps, c, step))) : Nm.Trie<Bool>}:
  match step:
    case 0n:
      {==}
    case 1n+_:
      {==}

# What the core said of the try, when it accepted all but the heads
# -----------------------------------------------------------------

def parts_now(+i: S.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, b: Base<i, w, x0, all, new>, h: Pl.Parts.In(Filled(i, w), ps)) -> Pl.Parts.In(Dw(i, w, all, Nil{}), Plain(i, ps)):
  match b:
    case Base{en, sf, ha, hw, hp, hn}:
      Pl.plain_ok(ps, Filled(i, w), all, Sl.Instance.open(i), ha, h)

# the core got the book of the try, with the defs that it was not asked for
def Tried(+i: S.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: List<&2, V.Part>, +plain: Bool, +step: Nat, h: V.Heard) -> Data:
  Rn.Heard.Ok(Tb(i, w, x0, all, new, ks, plain), V.Marks.of(Sp.Part.ks(Known(i, ps, Cs(x0, all, new, ks), step))), h)

def Whole.In(+i: S.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names()) -> Data:
  Sp.Whole<T.Trial.with(all, new, Sl.Instance.open(i), V.Tried{w, x0, Nil{}, Nm.Trie.empty{}, Nil{}, Nil{}, Nm.Trie.empty{}}, ks, 0n)>

def whole(+i: S.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: List<&2, V.Part>, +plain: Bool, +step: Nat, +why: List<&2, V.Why>, +b: Base<i, w, x0, all, new>, +hp: Pl.Parts.In(Filled(i, w), ps),
  h: Tried(i, w, x0, all, new, ks, ps, plain, step, V.Heard{why, True{}}), +hn: Is(T.Whys.none(T.Whys.out(why, Heads(i, all, new, Cs(x0, all, new, ks)))))) -> Whole.In(i, w, x0, all, new, ks):
  match h:
    case Rn.Heard.Of{_, +js}:
      +c = Cs(x0, all, new, ks)
      +hs = Heads(i, all, new, c)
      +x1 = X1(x0, all, new)
      +sf = Shelf.now(i, w, x0, all, new, b)
      +z = Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c)
      +tb = Tb(i, w, x0, all, new, ks, plain)
      +open = Sl.Instance.open(i)
      %Equal.sym(V.Part, Pt.P(x1, Asked(ks, new)), V.Part.of(c), Pt.part_is(x1, Dw(i, w, all, new), sf, Asked(ks, new))) :
        Sp.Whole<T.Trial{all, new, V.Tried{V.World.with(open, w, all), x1, Nil{}, Nm.Trie.empty{}, Nil{}, Nil{}, Nm.Trie.empty{}}, _, V.Part.known(0n, Nil{}, Nm.Trie.empty{}, _), T.Names.in(Left(i, all, new), _), 0n}>
      Sp.Whole{plain, z,
        (%Equal.sym(Fi.Defs(), Sh.Shelf.take(x1, c, V.Marks.of(c)), D.Defs.keep(Dw(i, w, all, new), c), Sf.take(x1, Dw(i, w, all, new), sf, c)) :
            Sp.KnownsIn(List.append(&2, Bk.Def, Sl.Defs.headed(_, hs, plain), T.Goals.types(new, N(c))), z, 0n, List.append(&2, Bk.Def, Sl.Defs.headed(_, hs, plain), T.Goals.types(new, N(c))))
          Pl.old_known(Filled(i, w), all, new, ps, open, c, hs, plain, N(c), try_ok(i, w, x0, all, new, ks, b), hp)),
        (%Equal.sym(Fi.Defs(), Sh.Shelf.take(x1, c, V.Marks.of(c)), D.Defs.keep(Dw(i, w, all, new), c), Sf.take(x1, Dw(i, w, all, new), sf, c)) :
            Sp.Founds.in(List.append(&2, Bk.Def, Sl.Defs.headed(_, hs, plain), T.Goals.types(new, N(c))), V.Names.left(V.Names.left(Sl.Defs.names(List.append(&2, Bk.Def, Sl.Defs.headed(_, hs, plain), T.Goals.types(new, N(c)))), hs), z), 0n, List.append(&2, Bk.Def, Sl.Defs.headed(_, hs, plain), T.Goals.types(new, N(c))))
          founds(tb, tb, Sp.Part.ks(Known(i, ps, c, step)), why, hs, z, Sl.Defs.names(tb), 0n, Pa.drop_zero(tb), old_in(step, i, w, all, new, ps, c, Pt.known(x1, Dw(i, w, all, new), sf, Asked(ks, new)), parts_now(i, w, x0, all, new, ps, b, hp)), hn, js))}
