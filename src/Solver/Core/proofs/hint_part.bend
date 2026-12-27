import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Theory/proofs/weak_good.bend as Wg
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./impl.bend as I
import ./laws.bend as La
import ./heads_typed.bend as Hd
import ./heads.bend as He
import ./part_known.bend as Pn
import ./part_proof.bend as Pp
import ./small.bend as Sm
import ./keep_parts.bend as Kp

# A part with heads, and the proofs of the heads
# ==============================================
#
# The core accepted all defs of a part but the heads. When each head is proven in a book, so is each name of the part:
# the proof is the part and the defs of all proofs of the heads together (proven).

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def In(ks: Names(), js: Names()) -> Data:
  {Th.Names.within(ks, js) == True{} : Bool}

def Has(ks: Names(), k: Name()) -> Data:
  {Th.Names.has(ks, k) == True{} : Bool}

# What the core said
# ------------------

# the def i of the book is good, but for a head
def Fact(is_head: Bool, -ds: Defs(), -i: Nat) -> Data:
  match is_head:
    case True{}:
      Unit
    case False{}:
      I.Good<ds, i>

def Facts(-ds: Defs(), +hs: Names(), +i: Nat, rest: Defs()) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, more}:
      Sp.And<Fact(Th.Names.has(hs, k), ds, i), Facts(ds, hs, 1n+i, more)>

def of_known(+ds: Defs(), +i: Nat, x: Sp.Known<ds, i>) -> I.Good<ds, i>:
  match x:
    case Sp.Known{+bs, +j, +ks, +js, +f, +kb, +kd, +er, +hd, +closed, _}:
      Sm.part_fact(ds, i, js, kd, (%er : I.Good<D.Defs.keep(ds, js), _>; He.fact(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), hd, Pb.rank(bs, j, ks), Pn.part_good(bs, j, ks, kb, closed, f, La.found_fact(bs, j, f)))))

# The part in the larger book
# ---------------------------

def moved_one(h: Bool, +S: Defs(), +ds: Defs(), +hd: Hd.Heads(S, ds), +i: Nat, x: Fact(h, S, i)) -> Fact(h, ds, i):
  match h:
    case True{}:
      Unit{}
    case False{}:
      He.fact(S, ds, hd, i, x)

# the same with other bodies for the heads
def moved(a: Defs(), b: Defs(), +S: Defs(), +ds: Defs(), +hd: Hd.Heads(S, ds), +hs: Names(), +i: Nat, h: Hd.Heads(a, b), fs: Facts(S, hs, i, a)) -> Facts(ds, hs, i, b):
  match a b h fs:
    case Nil{} Nil{} _ _:
      Unit{}
    case Nil{} Con{_, _} h _:
      Empty.absurd(Facts(ds, hs, i, b), h)
    case Con{_, _} Nil{} h _:
      Empty.absurd(Unit, h)
    case Con{Bk.Def{+k, _, _, _}, +r} Con{Bk.Def{+k2, _, _, _}, +r2} Tuple{ek, Tuple{_, Tuple{_, h}}} Sp.And{x, more}:
      %ek : Sp.And<Fact(Th.Names.has(hs, _), ds, i), Facts(ds, hs, 1n+i, r2)>
      Sp.And{moved_one(Th.Names.has(hs, k), S, ds, hd, i, x), moved(r, r2, S, ds, hd, hs, 1n+i, h, more)}

# the def i is good when the part c has it, but for a head
def FactIn(is_in: Bool, is_head: Bool, -ds: Defs(), -i: Nat) -> Data:
  match is_in:
    case True{}:
      Fact(is_head, ds, i)
    case False{}:
      Unit

def FactsIn(-ds: Defs(), +c: Names(), +hs: Names(), +i: Nat, rest: Defs()) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{+k, _, _, _}, more}:
      Sp.And<FactIn(Th.Names.has(c, k), Th.Names.has(hs, k), ds, i), FactsIn(ds, c, hs, 1n+i, more)>

type Split<-b: Bool, -h: Bool, -ds: Defs(), -c: Names(), -hs: Names(), -i: Nat, -r: Defs()> is Data:
  Split{x: FactIn(b, h, ds, i), more: Facts(D.Defs.keep(ds, c), hs, Pb.rank.if(b, Pb.rank(ds, i, c)), r)}

def up_one(h: Bool, +ds: Defs(), +c: Names(), +i: Nat, ek: {Pb.kept(ds, i, c) == True{} : Bool}, x: Fact(h, D.Defs.keep(ds, c), Pb.rank(ds, i, c))) -> Fact(h, ds, i):
  match h:
    case True{}:
      Unit{}
    case False{}:
      Sm.part_fact(ds, i, c, ek, x)

def split(b: Bool, +ds: Defs(), +c: Names(), +hs: Names(), +i: Nat, +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Defs(), eb: {Pb.kept(ds, i, c) == b : Bool}, xs: Facts(D.Defs.keep(ds, c), hs, Pb.rank(ds, i, c), D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r))) ->
  Split<b, Th.Names.has(hs, k), ds, c, hs, i, r>:
  match b xs:
    case True{} Sp.And{x, more}:
      Split{up_one(Th.Names.has(hs, k), ds, c, i, eb, x), more}
    case False{} more:
      Split{Unit{}, more}

def split_next(-b: Bool, -h: Bool, -ds: Defs(), -c: Names(), -hs: Names(), -i: Nat, -r: Defs(), -R: Data, x: Split<b, h, ds, c, hs, i, r>, go: Facts(D.Defs.keep(ds, c), hs, Pb.rank.if(b, Pb.rank(ds, i, c)), r) -> R) -> Sp.And<FactIn(b, h, ds, i), R>:
  match x:
    case Split{x, more}:
      Sp.And{x, go(more)}

# what is good in the part c is good in the book
def up(+ds: Defs(), rest: Defs(), +c: Names(), +hs: Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Defs()}, xs: Facts(D.Defs.keep(ds, c), hs, Pb.rank(ds, i, c), D.Defs.keep(rest, c))) -> FactsIn(ds, c, hs, i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      split_next(Th.Names.has(c, n), Th.Names.has(hs, n), ds, c, hs, i, D.Defs.keep(r, c), FactsIn(ds, c, hs, 1n+i, r),
        split(Th.Names.has(c, n), ds, c, hs, i, n, T, v, o, D.Defs.keep(r, c), Pa.kept_drop(ds, i, c, n, T, v, o, r, e), xs),
        more => up(ds, r, c, hs, 1n+i, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e),
          (%Equal.sym(Nat, Pb.rank(ds, 1n+i, c), Pb.rank.if(Th.Names.has(c, n), Pb.rank(ds, i, c)), Pa.rank_drop(ds, i, c, n, T, v, o, r, e)) : Facts(D.Defs.keep(ds, c), hs, _, D.Defs.keep(r, c)); more)))

# With the proofs of the heads
# ----------------------------

def good_one(j: Bool, c: Bool, h: Bool, +ds: Defs(), +i: Nat, +d: Bk.Def, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, some: {Bool.or(j, c) == True{} : Bool}, hj: {h == True{} : Bool} -> {j == True{} : Bool},
  x: Wg.Good.if(j, ds, i, d), f: FactIn(c, h, ds, i)) -> D.Def.Good(ds, i, d):
  match j c h:
    case True{} _ _:
      x
    case False{} False{} _:
      K.ff(D.Def.Good(ds, i, d), some)
    case False{} True{} True{}:
      K.ff(D.Def.Good(ds, i, d), hj({==}))
    case False{} True{} False{}:
      Pn.known_good(ds, i, d, at, La.good_of(ds, i, f))

def goods(+ds: Defs(), rest: Defs(), +js: Names(), +c: Names(), +hs: Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Defs()}, +hj: In(hs, js), +hb: {Pb.Book.in(rest, Wg.Both(js, c)) == True{} : Bool}, xs: Wg.GoodIn(ds, i, rest, js), fs: FactsIn(ds, c, hs, i, rest)) ->
  D.Defs.Good(ds, i, rest):
  match rest xs fs:
    case Nil{} _ _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Tuple{x, xs} Sp.And{f, fs}:
      +all = Wg.Both(js, c)
      Tuple{good_one(Th.Names.has(js, k), Th.Names.has(c, k), Th.Names.has(hs, k), ds, i, Bk.Def{k, T, v, o}, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e),
          (%Equal.sym(Bool, Bool.or(Th.Names.has(js, k), Th.Names.has(c, k)), Th.Names.has(all, k), Wg.has_both(js, c, k)) : {_ == True{} : Bool}; K.and.l(Th.Names.has(all, k), Pb.Book.in(r, all), hb)),
          h => Wg.has_in(hs, js, k, hj, h), x, f),
        goods(ds, r, js, c, hs, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), hj, K.and.r(Th.Names.has(all, k), Pb.Book.in(r, all), hb), xs, fs)}

# the defs of all proofs of the heads
type Joined<-ds: Defs(), -hs: Names()> is Type:
  Joined{js: Names(), hj: In(hs, js), good: D.Defs.Good(D.Defs.keep(ds, js), 0n, D.Defs.keep(ds, js))}

def in_two(xs: Names(), +a: Names(), +b: Names(), +h: In(xs, a), +g: In(a, b)) -> In(xs, b):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(b, k), Th.Names.within(rest, b), Wg.has_in(a, b, k, g, K.and.l(Th.Names.has(a, k), Th.Names.within(rest, a), h)), in_two(rest, a, b, K.and.r(Th.Names.has(a, k), Th.Names.within(rest, a), h), g))

def join_one(+ds: Defs(), +k: Name(), +hs: Names(), p: D.Proven<ds, k>, x: Joined<ds, hs>) -> Joined<ds, Con{k, hs}>:
  match p x:
    case D.Proven{+ks, d, has, g} Joined{+js, +hj, g2}:
      +all = Wg.Both(ks, js)
      Joined{all, K.and.i(Th.Names.has(all, k), Th.Names.within(hs, all), Wg.has_in(ks, all, k, Wg.left_in(ks, js), Pb.get_has(ds, ks, k, d, has)), in_two(hs, js, all, hj, Wg.right_in(ks, js))), Wg.join(ds, ks, js, g, g2)}

def keep_none(ds: Defs()) -> {Nil{} == D.Defs.keep(ds, Nil{}) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      keep_none(r)

def join_all(+ds: Defs(), hs: Names(), p: Sl.Goals.Proven(ds, hs)) -> Joined<ds, hs>:
  match hs p:
    case Nil{} _:
      Joined{Nil{}, {==}, (%keep_none(ds) : D.Defs.Good(_, 0n, _); Unit{})}
    case Con{+k, +rest} Tuple{a, more}:
      join_one(ds, k, rest, a, join_all(ds, rest, more))

def proven_at(+ds: Defs(), +ks: Names(), +k: Name(), m: Maybe<Bk.Def>, e: {Ev.Book.get(D.Defs.keep(ds, ks), k) == m : Maybe<Bk.Def>}, hm: {Maybe.is_some(&1, Bk.Def, m) == True{} : Bool}, good: D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))) -> D.Proven<ds, k>:
  match m:
    case Some{d}:
      D.Proven{ks, d, e, good}
    case None{}:
      K.ff(D.Proven<ds, k>, hm)

def with_heads(+ds: Defs(), +c: Names(), +S: Defs(), +hs: Names(), +hd: Hd.Heads(S, D.Defs.keep(ds, c)), +fs: Facts(S, hs, 0n, S), +k: Name(), +hk: Has(c, k), +hn: Has(Sl.Defs.names(ds), k), x: Joined<ds, hs>) -> D.Proven<ds, k>:
  match x:
    case Joined{+js, +hj, g}:
      +all = Wg.Both(js, c)
      +T = D.Defs.keep(ds, all)
      +ek : {D.Defs.keep(T, c) == D.Defs.keep(ds, c) : Defs()} = Wg.keep_in(ds, c, all, Wg.right_in(js, c))
      +hd2 : Hd.Heads(S, D.Defs.keep(T, c)) = (%Equal.sym(Defs(), D.Defs.keep(T, c), D.Defs.keep(ds, c), ek) : Hd.Heads(S, _); hd)
      +up1 : FactsIn(T, c, hs, 0n, T) = up(T, T, c, hs, 0n, Pa.drop_zero(T), (%Equal.sym(Nat, Pb.rank(T, 0n, c), 0n, Pa.rank_zero(T, c)) : Facts(D.Defs.keep(T, c), hs, _, D.Defs.keep(T, c)); moved(S, D.Defs.keep(T, c), S, D.Defs.keep(T, c), hd2, hs, 0n, hd2, fs)))
      proven_at(ds, all, k, Ev.Book.get(T, k), {==},
        (%Pb.get_keep(ds, all, k, Wg.has_in(c, all, k, Wg.right_in(js, c), hk)) : {Maybe.is_some(&1, Bk.Def, _) == True{} : Bool}; %Equal.sym(Bool, Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)), Th.Names.has(Sl.Defs.names(ds), k), Kp.get_named(ds, k)) : {_ == True{} : Bool}; hn),
        goods(T, T, js, c, hs, 0n, Pa.drop_zero(T), hj, Wg.names_kept(ds, all), Wg.good_part(ds, js, all, Wg.left_in(js, c), g), up1))

# each name of the part is proven, when the heads are
def proven(+ds: Defs(), +c: Names(), +S: Defs(), +hs: Names(), +hd: Hd.Heads(S, D.Defs.keep(ds, c)), +fs: Facts(S, hs, 0n, S), +k: Name(), +hk: Has(c, k), +hn: Has(Sl.Defs.names(ds), k), p: Sl.Goals.Proven(ds, hs)) -> D.Proven<ds, k>:
  with_heads(ds, c, S, hs, hd, fs, k, hk, hn, join_all(ds, hs, p))
