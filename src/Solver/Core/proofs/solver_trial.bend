import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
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
import ../../../Shared/proofs/split.bend as By

# What the core says of a try
# ===========================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# with nothing left of what was refused, all of it are heads
def none_head(why: List<&2, V.Why>, +heads: Fi.Names(), +k: Fi.Name(), hn: Is(T.Whys.none(T.Whys.out(why, heads))), h: Is(Rn.Whys.has(why, k))) -> Pl.Has(heads, k):
  match why:
    case Nil{}:
      K.ff(Pl.Has(heads, k), h)
    case Con{V.Why{+j, +n, +w}, +more}:
      By.bool.of(Sd.Name.is_eq(n, k), b => @hn2: Is(T.Whys.none(T.Whys.out.if(Th.Names.has(heads, n), V.Why{j, n, w}, T.Whys.out(more, heads)))) -> @h2: Is(Bool.or(b, Rn.Whys.has(more, k))) -> Pl.Has(heads, k), +eb => By.bool.of(Th.Names.has(heads, n), c => @hn2: Is(T.Whys.none(T.Whys.out.if(c, V.Why{j, n, w}, T.Whys.out(more, heads)))) -> @h2: Is(Bool.or(True{}, Rn.Whys.has(more, k))) -> Pl.Has(heads, k), +ec => hn2 => h2 => (%Np.name.eq(n, k, eb) : Pl.Has(heads, _); ec), +ec => hn2 => h2 => K.ff(Pl.Has(heads, k), hn2)), +eb => By.bool.of(Th.Names.has(heads, n), c => @hn2: Is(T.Whys.none(T.Whys.out.if(c, V.Why{j, n, w}, T.Whys.out(more, heads)))) -> @h2: Is(Bool.or(False{}, Rn.Whys.has(more, k))) -> Pl.Has(heads, k), +ec => hn2 => h2 => none_head(more, heads, k, hn2, h2), +ec => hn2 => h2 => K.ff(Pl.Has(heads, k), hn2)))(hn)(h)

def left_not_if(b: Bool, c: Bool, +j: Fi.Name(), +hs: Fi.Names(), +k: Fi.Name(), +rest: Fi.Names(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, ec: {Th.Names.has(hs, j) == c : Bool}, h: Pl.Has(V.Names.left.if(c, j, rest), k), go: Pl.Has(rest, k) -> Pl.Not(hs, k)) -> Pl.Not(hs, k):
  match c:
    case True{}:
      go(h)
    case False{}:
      By.bool(b, b2 => @+eb2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @h2: Is(Bool.or(b2, Th.Names.has(rest, k))) -> Pl.Not(hs, k), +eb2 => h2 => (%Np.name.eq(j, k, eb2) : Pl.Not(hs, _); ec), +eb2 => h2 => go(h2))(eb)((%eb : Is(Bool.or(_, Th.Names.has(rest, k))); h))

# a name that is left is none of the names hs
def left_not(ks: Fi.Names(), +hs: Fi.Names(), +k: Fi.Name(), h: Pl.Has(V.Names.left(ks, hs), k)) -> Pl.Not(hs, k):
  match ks:
    case Nil{}:
      K.ff(Pl.Not(hs, k), h)
    case Con{+j, +rest}:
      left_not_if(Sd.Name.is_eq(j, k), Th.Names.has(hs, j), j, hs, k, V.Names.left(rest, hs), {==}, {==}, h, x => left_not(rest, hs, k, x))

def left_in(ks: Fi.Names(), +hs: Fi.Names()) -> Pl.In(V.Names.left(ks, hs), ks):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool(Th.Names.has(hs, j), c => Pl.In(V.Names.left.if(c, j, V.Names.left(rest, hs)), Con{j, rest}), Pb.within_more(V.Names.left(rest, hs), rest, j, left_in(rest, hs)), K.and.i(Th.Names.has(Con{j, rest}, j), Th.Names.within(V.Names.left(rest, hs), Con{j, rest}), Jb.has_first(j, rest), Pb.within_more(V.Names.left(rest, hs), rest, j, left_in(rest, hs))))

def same_name(-ds: Fi.Defs(), -i: Nat, +d: Bk.Def, +e: Bk.Def, a: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, b: {List.get(&2, Bk.Def, ds, i) == Some{e} : Maybe<&2, Bk.Def>}) -> {L.Def.name(d) == L.Def.name(e) : Fi.Name()}:
  Equal.cong(Maybe<&2, Bk.Def>, Fi.Name(), m => By.maybe(Bk.Def, m, m2 => Fi.Name(), L.Def.name(d), x => L.Def.name(x)), Some{d}, Some{e}, Equal.trans(Maybe<&2, Bk.Def>, Some{d}, List.get(&2, Bk.Def, ds, i), Some{e}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), Some{d}, a), b))

def neither(a: Bool, b: Bool, -G: Type, h: Is(Bool.or(a, b)), ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) -> G:
  match a b:
    case True{} _:
      K.ft(G, ha)
    case False{} True{}:
      K.ft(G, hb)
    case False{} False{}:
      K.ff(G, h)

def founds(+ds: Fi.Defs(), rest: Fi.Defs(), +old: Fi.Names(), +why: List<&2, V.Why>, +heads: Fi.Names(), +z: Fi.Names(), +ns: Fi.Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Fi.Defs()}, +ho: Pl.In(old, Pl.Join(heads, z)), +hn: Is(T.Whys.none(T.Whys.out(why, heads))), +js: Rn.AllJudged(ds, V.Marks.of(old), why, List.length(&2, Bk.Def, ds))) ->
  Sp.Founds.in(ds, V.Names.left(V.Names.left(ns, heads), z), i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      +at = Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e)
      Sp.And{
        By.bool(Th.Names.has(V.Names.left(V.Names.left(ns, heads), z), k), b => @go: (Is(b) -> L.Found<ds, i>) -> Sp.Found.if(b, ds, i), go => go({==}), go => Unit{})(+h => (+l = V.Names.left(ns, heads); {\{Rn.Judged.one: f => f; \{Rn.Judged.held: +e2 => get => h2 => neither(Th.Names.has(heads, L.Def.name(Bk.Def{k, T, v, o})), Th.Names.has(z, L.Def.name(Bk.Def{k, T, v, o})), L.Found<ds, i>, (%Pl.join_has(heads, z, L.Def.name(Bk.Def{k, T, v, o})) : Is(_) Pk.within_has(old, Pl.Join(heads, z), L.Def.name(Bk.Def{k, T, v, o}), ho, (%Ck.marks(old, L.Def.name(Bk.Def{k, T, v, o})) : Is(_); %same_name(ds, i, e2, Bk.Def{k, T, v, o}, get, at) : Is(Y.Marks.has(_, V.Marks.of(old))); h2))), left_not(ns, heads, k, Pk.within_has(V.Names.left(l, z), l, k, left_in(l, z), h)), left_not(l, z, k, h)); \{Rn.Judged.no: +e2 => get => h2 => Fi.not_true(L.Found<ds, i>, Th.Names.has(heads, L.Def.name(Bk.Def{k, T, v, o})), left_not(ns, heads, k, Pk.within_has(V.Names.left(l, z), l, k, left_in(l, z), h)), none_head(why, heads, k, hn, (%same_name(ds, i, e2, Bk.Def{k, T, v, o}, get, at) : Is(Rn.Whys.has(why, _)); h2))); \{}}}} : @j2: Rn.Judged<ds, V.Marks.of(old), why, i> -> L.Found<ds, i>}(Cr.judged_at(List.length(&2, Bk.Def, ds), ds, V.Marks.of(old), why, js, i, Lp.get_lt(Bk.Def, ds, i, Bk.Def{k, T, v, o}, at))))),
        founds(ds, r, old, why, heads, z, ns, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), ho, hn, js)}

# A try and its book
# ------------------
#
# w: the world that the book gives. x0: the shelf of its filled book. all, new: the bodies and the goals of the try.

def Filled(+i: D.Instance, +w: Fi.World()) -> Fi.Defs():
  D.Instance.fill(i, w)

def Own(+i: D.Instance) -> Fi.Names():
  Sl.Defs.names(Sl.Instance.book(i))

type Base<-i: D.Instance, -w: Fi.World(), -x0: Sh.Shelf, -all: Fi.Choices(), -new: Fi.News()> is Data:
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

def Dw(+i: D.Instance, +w: Fi.World(), +all: Fi.Choices(), +new: Fi.News()) -> Fi.Defs():
  Sh.Defs.with(Filled(i, w), all, new)

def Left(+i: D.Instance, +all: Fi.Choices(), +new: Fi.News()) -> Fi.Names():
  Pl.Join(V.Names.left(Sl.Instance.open(i), Sh.Choices.names(all)), Sh.News.names(new))

def Heads(+i: D.Instance, +all: Fi.Choices(), +new: Fi.News(), +c: Fi.Names()) -> Fi.Names():
  T.Names.in(Left(i, all, new), V.Part.of(c))

def Shelf.now(+i: D.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), b: Base<i, w, x0, all, new>) -> Sp.Shelf.For<X1(x0, all, new), Dw(i, w, all, new)>:
  match b:
    case Base{_, sf, ha, hw, hp, _}:
      Sp.For.with{x0, Filled(i, w), all, new, sf, (%Equal.sym(Fi.Names(), Sl.Defs.names(Filled(i, w)), Own(i), Fd.names_fill(i, w)) : Pl.In(Sh.Choices.names(all), _); Pl.in_two(Sh.Choices.names(all), Sl.Instance.open(i), Own(i), ha, hw)),
        (%Equal.sym(Fi.Names(), Sl.Defs.names(Filled(i, w)), Own(i), Fd.names_fill(i, w)) : Pl.In(Sh.News.places(new), _); hp), {==}, {==}}

def in_within(ks: Fi.Names(), +p: V.Part, +js: Fi.Names(), +h: Pl.In(ks, js)) -> Pl.In(T.Names.in(ks, p), js):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      By.bool(Bool.not(V.Part.has(p, k)), b => Pl.In(V.Names.left.if(b, k, T.Names.in(rest, p)), js), in_within(rest, p, js, K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), h)), K.and.i(Th.Names.has(js, k), Th.Names.within(T.Names.in(rest, p), js), K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), h), in_within(rest, p, js, K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), h))))

def in_has(ks: Fi.Names(), +p: V.Part, +k: Fi.Name(), +hp: Is(V.Part.has(p, k)), h: Pl.Has(ks, k)) -> Pl.Has(T.Names.in(ks, p), k):
  match ks:
    case Nil{}:
      K.ff(Pl.Has(ks, k), h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: Is(Bool.or(b, Th.Names.has(rest, k))) -> Pl.Has(V.Names.left.if(Bool.not(V.Part.has(p, j)), j, T.Names.in(rest, p)), k), +eb => By.bool.of(V.Part.has(p, j), c => @h2: Is(Bool.or(True{}, Th.Names.has(rest, k))) -> Pl.Has(V.Names.left.if(Bool.not(c), j, T.Names.in(rest, p)), k), +ec => h2 => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : Is(Bool.or(_, Th.Names.has(T.Names.in(rest, p), k))); {==}), +ec => h2 => Fi.not_true(Pl.Has(T.Names.in(rest, p), k), V.Part.has(p, j), ec, (%Equal.sym(Fi.Name(), j, k, Np.name.eq(j, k, eb)) : Is(V.Part.has(p, _)); hp))), +eb => By.bool.of(V.Part.has(p, j), c => @h2: Is(Bool.or(False{}, Th.Names.has(rest, k))) -> Pl.Has(V.Names.left.if(Bool.not(c), j, T.Names.in(rest, p)), k), +ec => h2 => Fi.later(Sd.Name.is_eq(j, k), Th.Names.has(T.Names.in(rest, p), k), in_has(rest, p, k, hp, h2)), +ec => h2 => in_has(rest, p, k, hp, h2)))(h)

def join_in(a: Fi.Names(), +b: Fi.Names(), +js: Fi.Names(), +ha: Pl.In(a, js), hb: Pl.In(b, js)) -> Pl.In(Pl.Join(a, b), js):
  match a:
    case Nil{}:
      hb
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(Pl.Join(rest, b), js), K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), ha), join_in(rest, b, js, K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), ha), hb))

# what the core gets
def Tb(+i: D.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +plain: Bool) -> Fi.Defs():
  Pl.Book(Dw(i, w, all, new), Cs(x0, all, new, ks), Heads(i, all, new, Cs(x0, all, new, ks)), plain)

# What was accepted before
# ------------------------

def Plain(+i: D.Instance, +ps: List<&2, V.Part>) -> List<&2, V.Part>:
  T.Parts.plain(ps, Sl.Instance.open(i))

def Known(+i: D.Instance, +ps: List<&2, V.Part>, +c: Fi.Names(), step: Nat) -> V.Part:
  V.Part.known(step, Plain(i, ps), Nm.Trie.empty{}, V.Part.of(c))

def old_all(js: Fi.Names(), +i: D.Instance, +w: Fi.World(), +all: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, +c: Fi.Names(), +hc: Pl.In(c, Sl.Defs.names(Dw(i, w, all, new))), +hj: Pl.In(js, c), +hp: Pl.Parts.In(Dw(i, w, all, Nil{}), Plain(i, ps))) ->
  Pl.In(V.Names.known(js, Plain(i, ps), Nm.Trie.empty{}), Pl.Join(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c))):
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +to = Pl.Join(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c))
      By.bool(Bool.or(V.Parts.has(Plain(i, ps), k), O.Ones.has(Nm.Trie.empty{}, k)), b => @hk: (Is(b) -> Pl.Has(to, k)) -> Pl.In(V.Names.known.if(b, k, V.Names.known(rest, Plain(i, ps), Nm.Trie.empty{})), to), hk => K.and.i(Th.Names.has(to, k), Th.Names.within(V.Names.known(rest, Plain(i, ps), Nm.Trie.empty{}), to), hk({==}), old_all(rest, i, w, all, new, ps, c, hc, K.and.r(Th.Names.has(c, k), Th.Names.within(rest, c), hj), hp)), hk => old_all(rest, i, w, all, new, ps, c, hc, K.and.r(Th.Names.has(c, k), Th.Names.within(rest, c), hj), hp))(h => By.bool.of(Th.Names.has(Sh.News.names(new), k), b3 => Pl.Has(Pl.Join(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c)), k), +eb => Pl.join_l(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c), k, in_has(Left(i, all, new), V.Part.of(c), k, (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : Is(_); K.and.l(Th.Names.has(c, k), Th.Names.within(rest, c), hj)), Pl.join_r(V.Names.left(Sl.Instance.open(i), Sh.Choices.names(all)), Sh.News.names(new), k, eb))), +eb => Pl.join_r(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c), k, Pk.meet_has(Sl.Defs.names(Filled(i, w)), Pk.Meet(Pl.U(Plain(i, ps)), c), k, Fi.names_back(Filled(i, w), all, new, k, eb, Pk.within_has(c, Sl.Defs.names(Dw(i, w, all, new)), k, hc, K.and.l(Th.Names.has(c, k), Th.Names.within(rest, c), hj))), Pk.meet_has(Pl.U(Plain(i, ps)), c, k, Pl.u_has(Plain(i, ps), Dw(i, w, all, Nil{}), k, hp, By.bool(V.Parts.has(Plain(i, ps), k), b2 => @h2: Is(Bool.or(b2, O.Ones.has(Nm.Trie.empty{}, k))) -> Is(b2), h2 => {==}, h2 => K.ff(Is(False{}), (%Equal.sym(Bool, O.Ones.has(Nm.Trie.empty{}, k), False{}, {==}) : Is(_); h2)))(h)), K.and.l(Th.Names.has(c, k), Th.Names.within(rest, c), hj))))))

def known_marked(step: Nat, +i: D.Instance, +ps: List<&2, V.Part>, +c: Fi.Names()) -> {Rn.Part.s(Known(i, ps, c, step)) == V.Marks.of(Sp.Part.ks(Known(i, ps, c, step))) : Nm.Trie<Bool>}:
  match step:
    case 0n:
      {==}
    case 1n+_:
      {==}

# What the core said of the try, when it accepted all but the heads
# -----------------------------------------------------------------

def parts_now(+i: D.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ps: List<&2, V.Part>, b: Base<i, w, x0, all, new>, h: Pl.Parts.In(Filled(i, w), ps)) -> Pl.Parts.In(Dw(i, w, all, Nil{}), Plain(i, ps)):
  match b:
    case Base{_, _, ha, _, _, _}:
      Pl.plain_ok(ps, Filled(i, w), all, Sl.Instance.open(i), ha, h)

# the core got the book of the try, with the defs that it was not asked for
def Tried(+i: D.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: List<&2, V.Part>, +plain: Bool, +step: Nat, h: V.Heard) -> Data:
  Rn.Heard.Ok(Tb(i, w, x0, all, new, ks, plain), V.Marks.of(Sp.Part.ks(Known(i, ps, Cs(x0, all, new, ks), step))), h)

def Whole.In(+i: D.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +plain: Bool) -> Data:
  Sp.Whole<T.Trial.with(all, new, Sl.Instance.open(i), V.Tried{w, x0, Nil{}, Nm.Trie.empty{}, Nil{}, Nil{}, Nm.Trie.empty{}}, ks, 0n), plain>

def whole(+i: D.Instance, +w: Fi.World(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: List<&2, V.Part>, +plain: Bool, +step: Nat, +why: List<&2, V.Why>, +b: Base<i, w, x0, all, new>, +hp: Pl.Parts.In(Filled(i, w), ps),
  h: Tried(i, w, x0, all, new, ks, ps, plain, step, V.Heard{why, True{}}), +hn: Is(T.Whys.none(T.Whys.out(why, Heads(i, all, new, Cs(x0, all, new, ks)))))) -> Whole.In(i, w, x0, all, new, ks, plain):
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
        Sp.Whole<T.Trial{all, new, V.Tried{V.World.with(open, w, all), x1, Nil{}, Nm.Trie.empty{}, Nil{}, Nil{}, Nm.Trie.empty{}}, _, V.Part.known(0n, Nil{}, Nm.Trie.empty{}, _), T.Names.in(Left(i, all, new), _), 0n}, plain>
      Sp.Whole{z,
        (%Equal.sym(Fi.Defs(), Sh.Shelf.take(x1, c, V.Marks.of(c)), D.Defs.keep(Dw(i, w, all, new), c), Sf.take(x1, Dw(i, w, all, new), sf, c)) :
            Sp.KnownsIn(Sl.Defs.headed(_, hs, plain), z, 0n, Sl.Defs.headed(_, hs, plain))
          Pl.old_known(Filled(i, w), all, new, ps, open, c, hs, plain, {\{Base: +w3113 => +w3114 => +ha => +w3115 => +w3116 => +hn2 => (+c2 = Cs(x0, all, new, ks); Pl.Try{ha, (%Equal.sym(Fi.Names(), Sl.Defs.names(Filled(i, w)), Own(i), Fd.names_fill(i, w)) : Pl.Apart(Sh.News.names(new), _); hn2), Pt.closed(X1(x0, all, new), Dw(i, w, all, new), Shelf.now(i, w, x0, all, new, Base{w3113, w3114, ha, w3115, w3116, hn2}), Asked(ks, new)), in_within(Left(i, all, new), V.Part.of(c2), Pl.Join(Sl.Instance.open(i), Sh.News.names(new)), (+l = V.Names.left(Sl.Instance.open(i), Sh.Choices.names(all)); join_in(l, Sh.News.names(new), Pl.Join(Sl.Instance.open(i), Sh.News.names(new)), Pl.in_two(l, Sl.Instance.open(i), Pl.Join(Sl.Instance.open(i), Sh.News.names(new)), left_in(Sl.Instance.open(i), Sh.Choices.names(all)), Pl.in_l(Sl.Instance.open(i), Sh.News.names(new))), Pl.in_r(Sl.Instance.open(i), Sh.News.names(new)))))}); \{}} : @+b2: Base<i, w, x0, all, new> -> Pl.Try<Filled(i, w), all, new, Sl.Instance.open(i), Cs(x0, all, new, ks), Heads(i, all, new, Cs(x0, all, new, ks))>}(b), hp)),
        (%Equal.sym(Fi.Defs(), Sh.Shelf.take(x1, c, V.Marks.of(c)), D.Defs.keep(Dw(i, w, all, new), c), Sf.take(x1, Dw(i, w, all, new), sf, c)) :
            Sp.Founds.in(Sl.Defs.headed(_, hs, plain), V.Names.left(V.Names.left(Sl.Defs.names(Sl.Defs.headed(_, hs, plain)), hs), z), 0n, Sl.Defs.headed(_, hs, plain))
          founds(tb, tb, Sp.Part.ks(Known(i, ps, c, step)), why, hs, z, Sl.Defs.names(tb), 0n, Pa.drop_zero(tb), By.nat(step, step2 => Pl.In(Sp.Part.ks(Known(i, ps, c, step2)), Pl.Join(Heads(i, all, new, c), Pl.Old(Filled(i, w), ps, Sl.Instance.open(i), c))), old_all(c, i, w, all, new, ps, c, Pt.known(x1, Dw(i, w, all, new), sf, Asked(ks, new)), Pb.within_self(c), parts_now(i, w, x0, all, new, ps, b, hp)), _ => {==}), hn, js))}
