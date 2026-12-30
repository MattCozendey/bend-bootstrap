import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/proof.bend as Np
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Shared/proofs/kit.bend as K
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
import ./ctx.bend as Ctx

# A part with heads, and the proofs of the heads
# ==============================================
#
# The core accepted all defs of a part but the heads. When each head is proven in a book, so is each name of the part:
# a head by its own proof, and each other def by what the core said of it (proven). A def that the core accepted in a
# good part is proven alone (piece_proven).

def In(ks: Ctx.Names(), js: Ctx.Names()) -> Data:
  {Th.Names.within(ks, js) == True{} : Bool}

def Has(ks: Ctx.Names(), k: Ctx.Name()) -> Data:
  {Th.Names.has(ks, k) == True{} : Bool}

# What the core said
# ------------------

# the def i of the book is good, but for a head
def Fact(is_head: Bool, -ds: Ctx.Defs(), -i: Nat) -> Data:
  match is_head:
    case True{}:
      Unit
    case False{}:
      I.Good<ds, i>

def Facts(-ds: Ctx.Defs(), +hs: Ctx.Names(), +i: Nat, rest: Ctx.Defs()) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, more}:
      Sp.And<Fact(Th.Names.has(hs, k), ds, i), Facts(ds, hs, 1n+i, more)>

def of_known(+ds: Ctx.Defs(), +i: Nat, x: Sp.Known<ds, i>) -> I.Good<ds, i>:
  match x:
    case Sp.Known{+bs, +j, +ks, +js, +f, +kb, +kd, +er, +hd, +closed, _}:
      Sm.part_fact(ds, i, js, kd, (%er : I.Good<D.Defs.keep(ds, js), _>; He.fact(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), hd, Pb.rank(bs, j, ks), Pn.part_good(bs, j, ks, kb, closed, f, La.found_fact(bs, j, f)))))

# The part in the larger book
# ---------------------------

def moved_one(h: Bool, +S: Ctx.Defs(), +ds: Ctx.Defs(), +hd: Hd.Heads(S, ds), +i: Nat, x: Fact(h, S, i)) -> Fact(h, ds, i):
  match h:
    case True{}:
      Unit{}
    case False{}:
      He.fact(S, ds, hd, i, x)

# the same with other bodies for the heads
def moved(a: Ctx.Defs(), b: Ctx.Defs(), +S: Ctx.Defs(), +ds: Ctx.Defs(), +hd: Hd.Heads(S, ds), +hs: Ctx.Names(), +i: Nat, h: Hd.Heads(a, b), fs: Facts(S, hs, i, a)) -> Facts(ds, hs, i, b):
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
def FactIn(is_in: Bool, is_head: Bool, -ds: Ctx.Defs(), -i: Nat) -> Data:
  match is_in:
    case True{}:
      Fact(is_head, ds, i)
    case False{}:
      Unit

def FactsIn(-ds: Ctx.Defs(), +c: Ctx.Names(), +hs: Ctx.Names(), +i: Nat, rest: Ctx.Defs()) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{+k, _, _, _}, more}:
      Sp.And<FactIn(Th.Names.has(c, k), Th.Names.has(hs, k), ds, i), FactsIn(ds, c, hs, 1n+i, more)>

type Split<-b: Bool, -h: Bool, -ds: Ctx.Defs(), -c: Ctx.Names(), -hs: Ctx.Names(), -i: Nat, -r: Ctx.Defs()> is Data:
  Split{x: FactIn(b, h, ds, i), more: Facts(D.Defs.keep(ds, c), hs, Pb.rank.if(b, Pb.rank(ds, i, c)), r)}

def up_one(h: Bool, +ds: Ctx.Defs(), +c: Ctx.Names(), +i: Nat, ek: {Pb.kept(ds, i, c) == True{} : Bool}, x: Fact(h, D.Defs.keep(ds, c), Pb.rank(ds, i, c))) -> Fact(h, ds, i):
  match h:
    case True{}:
      Unit{}
    case False{}:
      Sm.part_fact(ds, i, c, ek, x)

def split(b: Bool, +ds: Ctx.Defs(), +c: Ctx.Names(), +hs: Ctx.Names(), +i: Nat, +k: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Ctx.Defs(), eb: {Pb.kept(ds, i, c) == b : Bool}, xs: Facts(D.Defs.keep(ds, c), hs, Pb.rank(ds, i, c), D.Defs.keep.if(b, Bk.Def{k, T, v, o}, r))) ->
  Split<b, Th.Names.has(hs, k), ds, c, hs, i, r>:
  match b xs:
    case True{} Sp.And{x, more}:
      Split{up_one(Th.Names.has(hs, k), ds, c, i, eb, x), more}
    case False{} more:
      Split{Unit{}, more}

def split_next(-b: Bool, -h: Bool, -ds: Ctx.Defs(), -c: Ctx.Names(), -hs: Ctx.Names(), -i: Nat, -r: Ctx.Defs(), -R: Data, x: Split<b, h, ds, c, hs, i, r>, go: Facts(D.Defs.keep(ds, c), hs, Pb.rank.if(b, Pb.rank(ds, i, c)), r) -> R) -> Sp.And<FactIn(b, h, ds, i), R>:
  match x:
    case Split{x, more}:
      Sp.And{x, go(more)}

# what is good in the part c is good in the book
def up(+ds: Ctx.Defs(), rest: Ctx.Defs(), +c: Ctx.Names(), +hs: Ctx.Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Ctx.Defs()}, xs: Facts(D.Defs.keep(ds, c), hs, Pb.rank(ds, i, c), D.Defs.keep(rest, c))) -> FactsIn(ds, c, hs, i, rest):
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

# the def at the index i of the book has the name k, and the core said 1 of it there
def of_at(+ds: Ctx.Defs(), +i: Nat, +k: Ctx.Name(), -n: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, at0: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}, en: {n == k : Ctx.Name()}, g: L.Good<ds, i>) -> D.Proven<ds, k>:
  match g:
    case L.Good{Bk.Def{dn, dT, dv, dfl}, +at, good, first}:
      +e : {Some{Bk.Def{dn, dT, dv, dfl}} == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>} = Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{dn, dT, dv, dfl}}, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{n, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{dn, dT, dv, dfl}}, at), at0)
      +ed : {dn == n : Ctx.Name()} = Equal.cong(Maybe<&2, Bk.Def>, Ctx.Name(), m => He.Name.at(m), Some{Bk.Def{dn, dT, dv, dfl}}, Some{Bk.Def{n, T, v, o}}, e)
      D.Proven{i, Bk.Def{dn, dT, dv, dfl}, at, (%Equal.trans(Ctx.Name(), dn, n, k, ed, en) : {Lv.Book.index(ds, _) == Some{i} : Maybe<&2, Nat>}; first), good}

def pick_if(b: Bool, +ds: Ctx.Defs(), +c: Ctx.Names(), +hs: Ctx.Names(), +i: Nat, +k: Ctx.Name(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(),
  +e: {Pa.drop(ds, i) == Con{Bk.Def{n, T, v, o}, r} : Ctx.Defs()}, +eb: {Sd.Name.is_eq(n, k) == b : Bool}, +hc: Has(c, k), +hh: {Th.Names.has(hs, k) == False{} : Bool},
  m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(r, k))) == True{} : Bool}, x: FactIn(Th.Names.has(c, n), Th.Names.has(hs, n), ds, i),
  go: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(r, k)) == True{} : Bool} -> D.Proven<ds, k>) -> D.Proven<ds, k>:
  match b:
    case True{}:
      +en : {n == k : Ctx.Name()} = Np.name.eq(n, k, eb)
      +g : FactIn(True{}, False{}, ds, i) = (%hc : FactIn(_, False{}, ds, i); %hh : FactIn(Th.Names.has(c, k), _, ds, i); %en : FactIn(Th.Names.has(c, _), Th.Names.has(hs, _), ds, i); x)
      of_at(ds, i, k, n, T, v, o, Pp.drop_get(ds, i, Bk.Def{n, T, v, o}, r, e), en, La.good_of(ds, i, g))
    case False{}:
      go(m)

# the first def of the name k from the index i on is good, when the part c has the name and no head has it
def pick(+ds: Ctx.Defs(), rest: Ctx.Defs(), +c: Ctx.Names(), +hs: Ctx.Names(), +i: Nat, +k: Ctx.Name(), +e: {Pa.drop(ds, i) == rest : Ctx.Defs()}, +hc: Has(c, k), +hh: {Th.Names.has(hs, k) == False{} : Bool},
  m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(rest, k)) == True{} : Bool}, xs: FactsIn(ds, c, hs, i, rest)) -> D.Proven<ds, k>:
  match rest xs:
    case Nil{} _:
      K.ff(D.Proven<ds, k>, m)
    case Con{Bk.Def{+n, +T, +v, +o}, +r} Sp.And{x, more}:
      pick_if(Sd.Name.is_eq(n, k), ds, c, hs, i, k, n, T, v, o, r, e, {==}, hc, hh, m, x,
        a => pick(ds, r, c, hs, 1n+i, k, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), hc, hh, a, more))

def goal_if(b: Bool, -ds: Ctx.Defs(), +j: Ctx.Name(), +k: Ctx.Name(), -rest: Ctx.Names(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool},
  p: Sigma<D.Proven<ds, j>, _ => Sl.Goals.Proven(ds, rest)>, go: {Th.Names.has(rest, k) == True{} : Bool} -> Sl.Goals.Proven(ds, rest) -> D.Proven<ds, k>) -> D.Proven<ds, k>:
  match b p:
    case True{} Tuple{a, _}:
      (%Np.name.eq(j, k, eb) : D.Proven<ds, _>; a)
    case False{} Tuple{_, more}:
      go(h, more)

# the proof of one of the goals
def goal(-ds: Ctx.Defs(), hs: Ctx.Names(), +k: Ctx.Name(), h: Has(hs, k), p: Sl.Goals.Proven(ds, hs)) -> D.Proven<ds, k>:
  match hs p:
    case Nil{} _:
      K.ff(D.Proven<ds, k>, h)
    case Con{+j, rest} p:
      goal_if(Sd.Name.is_eq(j, k), ds, j, k, rest, {==}, h, p, a => b => goal(ds, rest, k, a, b))

def proven_if(b: Bool, +ds: Ctx.Defs(), +c: Ctx.Names(), +S: Ctx.Defs(), +hs: Ctx.Names(), +hd: Hd.Heads(S, D.Defs.keep(ds, c)), +fs: Facts(S, hs, 0n, S), +k: Ctx.Name(), +hk: Has(c, k), +hn: Has(Sl.Defs.names(ds), k),
  +eb: {Th.Names.has(hs, k) == b : Bool}, p: Sl.Goals.Proven(ds, hs)) -> D.Proven<ds, k>:
  match b:
    case True{}:
      goal(ds, hs, k, eb, p)
    case False{}:
      pick(ds, ds, c, hs, 0n, k, Pa.drop_zero(ds), hk, eb,
        (%Equal.sym(Bool, Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)), Th.Names.has(Sl.Defs.names(ds), k), Kp.get_named(ds, k)) : {_ == True{} : Bool}; hn),
        up(ds, ds, c, hs, 0n, Pa.drop_zero(ds), (%Equal.sym(Nat, Pb.rank(ds, 0n, c), 0n, Pa.rank_zero(ds, c)) : Facts(D.Defs.keep(ds, c), hs, _, D.Defs.keep(ds, c));
          moved(S, D.Defs.keep(ds, c), S, D.Defs.keep(ds, c), hd, hs, 0n, hd, fs))))

# each name of the part is proven: a head by its own proof, and each other def by what the core said of it with the heads
def proven(+ds: Ctx.Defs(), +c: Ctx.Names(), +S: Ctx.Defs(), +hs: Ctx.Names(), +hd: Hd.Heads(S, D.Defs.keep(ds, c)), +fs: Facts(S, hs, 0n, S), +k: Ctx.Name(), +hk: Has(c, k), +hn: Has(Sl.Defs.names(ds), k), p: Sl.Goals.Proven(ds, hs)) -> D.Proven<ds, k>:
  proven_if(Th.Names.has(hs, k), ds, c, S, hs, hd, fs, k, hk, hn, {==}, p)

# what the core said of each def of a good part
def knowns_facts(+ds: Ctx.Defs(), rest: Ctx.Defs(), +i: Nat, xs: Sp.Knowns(ds, i, rest)) -> Facts(ds, Nil{}, i, rest):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, T, v, o}, r} Sp.And{x, more}:
      Sp.And{of_known(ds, i, x), knowns_facts(ds, r, 1n+i, more)}

# a name of a good part is proven
def piece_proven(+ds: Ctx.Defs(), +ks: Ctx.Names(), +k: Ctx.Name(), +hk: Has(ks, k), m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)) == True{} : Bool}, g: Sp.Piece<ks, D.Defs.keep(ds, ks)>) -> D.Proven<ds, k>:
  match g:
    case Sp.Piece{_, all}:
      pick(ds, ds, ks, Nil{}, 0n, k, Pa.drop_zero(ds), hk, {==}, m,
        up(ds, ds, ks, Nil{}, 0n, Pa.drop_zero(ds), (%Equal.sym(Nat, Pb.rank(ds, 0n, ks), 0n, Pa.rank_zero(ds, ks)) : Facts(D.Defs.keep(ds, ks), Nil{}, _, D.Defs.keep(ds, ks));
          knowns_facts(D.Defs.keep(ds, ks), D.Defs.keep(ds, ks), 0n, all))))
