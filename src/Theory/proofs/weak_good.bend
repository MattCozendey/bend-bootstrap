import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/shared.bend as Sd
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../../Compiler/Prims/proofs/kit.bend as Nr
import ./part_book.bend as Pb
import ./part_live.bend as Pl
import ./part.bend as Pt
import ./weak_rel.bend as W
import ./weak_names.bend as Wn
import ./weak.bend as Wk

# Two good parts make one
# =======================
#
# join: when each def of keep(ds, ks) is good in that part, and each def of keep(ds, js) in that one, each def
# of the part with the names of both is good in it. So the proofs of some names are one proof of them all.

def Name() -> Data:
  List<&2, Word(8n)>

# A good part names only its defs
# -------------------------------

def def_in(+ds: W.Defs(), +ks: W.Names(), -d0: Bk.Def, +T: Bk.Term, +v: Bk.Term, +k: Name(), +o: Bool, p: Th.Def.Typed<D.Defs.keep(ds, ks), Bk.Def{k, T, v, o}>) -> {Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)) == True{} : Bool}:
  match p:
    case Th.Def.Typed{+k2, +T2, +v2, +o2, pT, pv, ec, ed}:
      %Equal.sym(Bk.Def, Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, ed) : {Wk.Def.In(_, ks) == True{} : Bool}
      K.and.i(Sl.Term.within(T2, ks), Sl.Term.within(v2, ks), Wn.names(ds, ks, Nil{}, T2, Th.Term.T1(), pT), Wn.names(ds, ks, Nil{}, v2, T2, pv))

def good_in(+ds: W.Defs(), +ks: W.Names(), -i: Nat, rest: W.Defs(), g: D.Defs.Good(D.Defs.keep(ds, ks), i, rest)) -> {Sl.Defs.within(rest, ks) == True{} : Bool}:
  match rest g:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Tuple{Tuple{t, _}, gs}:
      K.and.i(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(r, ks), def_in(ds, ks, Bk.Def{k, T, v, o}, T, v, k, o, t), good_in(ds, ks, 1n+i, r, gs))

type Closed<-ds: W.Defs(), -ks: W.Names()> is Type:
  Closed{hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, g: D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))}

# the proof is used once, so the case is on the answer
def closed_if(b: Bool, +ds: W.Defs(), +ks: W.Names(), e: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == b : Bool}, g: D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))) -> Closed<ds, ks>:
  match b:
    case True{}:
      Closed{e, g}
    case False{}:
      K.ft(Closed<ds, ks>, Equal.trans(Bool, True{}, Sl.Defs.within(D.Defs.keep(ds, ks), ks), False{}, Equal.sym(Bool, Sl.Defs.within(D.Defs.keep(ds, ks), ks), True{}, good_in(ds, ks, 0n, D.Defs.keep(ds, ks), g)), e))

def closed(+ds: W.Defs(), +ks: W.Names(), g: D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))) -> Closed<ds, ks>:
  closed_if(Sl.Defs.within(D.Defs.keep(ds, ks), ks), ds, ks, {==}, g)

# The good defs of a book
# -----------------------

def Good.if(b: Bool, ds: W.Defs(), i: Nat, d: Bk.Def) -> Type:
  match b:
    case True{}:
      D.Def.Good(ds, i, d)
    case False{}:
      Unit

# each def of the names ks, from the index i on, is good in ds
def GoodIn(+ds: W.Defs(), +i: Nat, rest: W.Defs(), +ks: W.Names()) -> Type:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{+k, T, v, o}, r}:
      Sigma<Good.if(Th.Names.has(ks, k), ds, i, Bk.Def{k, T, v, o}), _ => GoodIn(ds, 1n+i, r, ks)>

def spread_def(+ds: W.Defs(), +i: Nat, +ks: W.Names(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +eh: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool},
  +hd: {Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)) == True{} : Bool}, g: D.Def.Good(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), Bk.Def{n, T, v, o})) -> D.Def.Good(ds, i, Bk.Def{n, T, v, o}):
  match g:
    case Tuple{t, l}:
      (Wk.def_typed(ds, ks, hw, Bk.Def{n, T, v, o}, hd, t),
        (%Equal.sym(Bool, Lv.Def.is_live(ds, i, v), Lv.Def.is_live(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), v), Pl.is_live(ds, i, ks, eh, v, K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), hd))) : {_ == True{} : Bool}; l))

def spread_step(h: Bool, +ds: W.Defs(), +i: Nat, +ks: W.Names(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: W.Defs(), +eh: {Pb.kept(ds, i, ks) == h : Bool}, +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool},
  +hr: {Sl.Defs.within(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)), ks) == True{} : Bool}, g: D.Defs.Good(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), D.Defs.keep.if(h, Bk.Def{n, T, v, o}, D.Defs.keep(r, ks))),
  later: @w: {Sl.Defs.within(D.Defs.keep(r, ks), ks) == True{} : Bool} -> @y: D.Defs.Good(D.Defs.keep(ds, ks), Pb.rank.if(h, Pb.rank(ds, i, ks)), D.Defs.keep(r, ks)) -> GoodIn(ds, 1n+i, r, ks))
  -> Sigma<Good.if(h, ds, i, Bk.Def{n, T, v, o}), _ => GoodIn(ds, 1n+i, r, ks)>:
  match h g:
    case True{} Tuple{gd, gs}:
      (spread_def(ds, i, ks, n, T, v, o, eh, hw, K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(D.Defs.keep(r, ks), ks), hr), gd),
        later(K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(D.Defs.keep(r, ks), ks), hr), gs))
    case False{} gs:
      (Unit{}, later(hr, gs))

# from the part to the book
def spread(+ds: W.Defs(), rest: W.Defs(), +i: Nat, +ks: W.Names(), +e: {Pt.drop(ds, i) == rest : W.Defs()}, +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +hr: {Sl.Defs.within(D.Defs.keep(rest, ks), ks) == True{} : Bool},
  g: D.Defs.Good(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), D.Defs.keep(rest, ks))) -> GoodIn(ds, i, rest, ks):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      spread_step(Th.Names.has(ks, n), ds, i, ks, n, T, v, o, r, Pt.kept_drop(ds, i, ks, n, T, v, o, r, e), hw, hr, g,
        w => y => spread(ds, r, 1n+i, ks, Pt.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), hw, w, (%Equal.sym(Nat, Pb.rank(ds, 1n+i, ks), Pb.rank.if(Th.Names.has(ks, n), Pb.rank(ds, i, ks)), Pt.rank_drop(ds, i, ks, n, T, v, o, r, e)) : D.Defs.Good(D.Defs.keep(ds, ks), _, D.Defs.keep(r, ks)); y)))

def Both(a: W.Names(), b: W.Names()) -> W.Names():
  List.append(&2, Name(), a, b)

def or_assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def has_both(a: W.Names(), +b: W.Names(), +k: Name()) -> {Bool.or(Th.Names.has(a, k), Th.Names.has(b, k)) == Th.Names.has(Both(a, b), k) : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +r}:
      %has_both(r, b, k) : {Bool.or(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(r, k)), Th.Names.has(b, k)) == Bool.or(Sd.Name.is_eq(j, k), _) : Bool}
      or_assoc(Sd.Name.is_eq(j, k), Th.Names.has(r, k), Th.Names.has(b, k))

def merge_if(a: Bool, b: Bool, -ds: W.Defs(), -i: Nat, -d: Bk.Def, x: Good.if(a, ds, i, d), y: Good.if(b, ds, i, d)) -> Good.if(Bool.or(a, b), ds, i, d):
  match a b:
    case True{} _:
      x
    case False{} True{}:
      y
    case False{} False{}:
      Unit{}

def merge(+ds: W.Defs(), rest: W.Defs(), +i: Nat, +ks: W.Names(), +js: W.Names(), x: GoodIn(ds, i, rest, ks), y: GoodIn(ds, i, rest, js)) -> GoodIn(ds, i, rest, Both(ks, js)):
  match rest x y:
    case Nil{} _ _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Tuple{a, xs} Tuple{b, ys}:
      ((%has_both(ks, js, k) : Good.if(_, ds, i, Bk.Def{k, T, v, o}); merge_if(Th.Names.has(ks, k), Th.Names.has(js, k), ds, i, Bk.Def{k, T, v, o}, a, b)), merge(ds, r, 1n+i, ks, js, xs, ys))

# all names of the book are in js: each def is good
def gather(+ds: W.Defs(), rest: W.Defs(), +i: Nat, +js: W.Names(), +h: {Pb.Book.in(rest, js) == True{} : Bool}, x: GoodIn(ds, i, rest, js)) -> D.Defs.Good(ds, i, rest):
  match rest x:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Tuple{a, xs}:
      ((%K.and.l(Th.Names.has(js, k), Pb.Book.in(r, js), h) : Good.if(_, ds, i, Bk.Def{k, T, v, o}); a), gather(ds, r, 1n+i, js, K.and.r(Th.Names.has(js, k), Pb.Book.in(r, js), h), xs))

# The join
# --------

def keep_not(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: W.Defs(), -r2: W.Defs(), +ks: W.Names(), eb: {Th.Names.has(ks, n) == False{} : Bool}, e: {D.Defs.keep(r, ks) == r2 : W.Defs()}) -> {D.Defs.keep(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, r), ks) == r2 : W.Defs()}:
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(ks, n), False{}, eb) : {D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)) == r2 : W.Defs()}
      e
    case False{}:
      e

def self_in(+k: Name(), -r: W.Names()) -> {Th.Names.has(Con{k, r}, k) == True{} : Bool}:
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Nr.name.refl(k)) : {Bool.or(_, Th.Names.has(r, k)) == True{} : Bool}
  {==}

def has_in_if(b: Bool, -more: W.Names(), +js: W.Names(), +j: Name(), +k: Name(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, hj: {Th.Names.has(js, j) == True{} : Bool}, e: {Bool.or(b, Th.Names.has(more, k)) == True{} : Bool},
  go: {Th.Names.has(more, k) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match b:
    case True{}:
      %Nr.name.eq(j, k, eb) : {Th.Names.has(js, _) == True{} : Bool}
      hj
    case False{}:
      go(e)

def has_in(ks: W.Names(), +js: W.Names(), +k: Name(), +h: {Th.Names.within(ks, js) == True{} : Bool}, e: {Th.Names.has(ks, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, e)
    case Con{+j, +more}:
      has_in_if(Sd.Name.is_eq(j, k), more, js, j, k, {==}, K.and.l(Th.Names.has(js, j), Th.Names.within(more, js), h), e, y => has_in(more, js, k, K.and.r(Th.Names.has(js, j), Th.Names.within(more, js), h), y))

def keep_if(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: W.Defs(), +ks: W.Names(), +js: W.Names(), +h: {Th.Names.within(ks, js) == True{} : Bool}, +eb: {Th.Names.has(ks, n) == b : Bool}, e: {D.Defs.keep(D.Defs.keep(r, js), ks) == D.Defs.keep(r, ks) : W.Defs()})
  -> {D.Defs.keep(D.Defs.keep.if(Th.Names.has(js, n), Bk.Def{n, T, v, o}, D.Defs.keep(r, js)), ks) == D.Defs.keep.if(b, Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)) : W.Defs()}:
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(js, n), True{}, has_in(ks, js, n, h, eb)) : {D.Defs.keep(D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(r, js)), ks) == Con{Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)} : W.Defs()}
      %Equal.sym(Bool, Th.Names.has(ks, n), True{}, eb) : {D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(D.Defs.keep(r, js), ks)) == Con{Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)} : W.Defs()}
      %e : {Con{Bk.Def{n, T, v, o}, D.Defs.keep(D.Defs.keep(r, js), ks)} == Con{Bk.Def{n, T, v, o}, _} : W.Defs()}
      {==}
    case False{}:
      keep_not(Th.Names.has(js, n), n, T, v, o, D.Defs.keep(r, js), D.Defs.keep(r, ks), ks, eb, e)

# the part of a part
def keep_in(ds: W.Defs(), +ks: W.Names(), +js: W.Names(), +h: {Th.Names.within(ks, js) == True{} : Bool}) -> {D.Defs.keep(D.Defs.keep(ds, js), ks) == D.Defs.keep(ds, ks) : W.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      keep_if(Th.Names.has(ks, n), n, T, v, o, r, ks, js, h, {==}, keep_in(r, ks, js, h))

def left_in(ks: W.Names(), +js: W.Names()) -> {Th.Names.within(ks, Both(ks, js)) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      K.and.i(Th.Names.has(Con{k, Both(r, js)}, k), Th.Names.within(r, Con{k, Both(r, js)}), self_in(k, Both(r, js)), Pb.within_more(r, Both(r, js), k, left_in(r, js)))

def right_in(ks: W.Names(), +js: W.Names()) -> {Th.Names.within(js, Both(ks, js)) == True{} : Bool}:
  match ks:
    case Nil{}:
      Pb.within_self(js)
    case Con{+k, +r}:
      Pb.within_more(js, Both(r, js), k, right_in(r, js))

def names_if(b: Bool, +n: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: W.Defs(), +js: W.Names(), eb: {Th.Names.has(js, n) == b : Bool}, h: {Pb.Book.in(r, js) == True{} : Bool}) -> {Pb.Book.in(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, r), js) == True{} : Bool}:
  match b:
    case True{}:
      K.and.i(Th.Names.has(js, n), Pb.Book.in(r, js), eb, h)
    case False{}:
      h

def names_kept(ds: W.Defs(), +js: W.Names()) -> {Pb.Book.in(D.Defs.keep(ds, js), js) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      names_if(Th.Names.has(js, n), n, T, v, o, D.Defs.keep(r, js), js, {==}, names_kept(r, js))

# each def of the part ks of ds is good in ds
def good_up(+ds: W.Defs(), +ks: W.Names(), c: Closed<ds, ks>) -> GoodIn(ds, 0n, ds, ks):
  match c:
    case Closed{+hw, g}:
      spread(ds, ds, 0n, ks, Pt.drop_zero(ds), hw, hw, (%Equal.sym(Nat, Pb.rank(ds, 0n, ks), 0n, Pt.rank_zero(ds, ks)) : D.Defs.Good(D.Defs.keep(ds, ks), _, D.Defs.keep(ds, ks)); g))

# a good part of a book is good in each part that has its names
def good_part(+ds: W.Defs(), +ks: W.Names(), +js: W.Names(), +h: {Th.Names.within(ks, js) == True{} : Bool}, g: D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))) -> GoodIn(D.Defs.keep(ds, js), 0n, D.Defs.keep(ds, js), ks):
  good_up(D.Defs.keep(ds, js), ks, closed(D.Defs.keep(ds, js), ks, (%Equal.sym(W.Defs(), D.Defs.keep(D.Defs.keep(ds, js), ks), D.Defs.keep(ds, ks), keep_in(ds, ks, js, h)) : D.Defs.Good(_, 0n, _); g)))

def join(+ds: W.Defs(), +ks: W.Names(), +js: W.Names(), g: D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks)), g2: D.Defs.Good(D.Defs.keep(ds, js), 0n, D.Defs.keep(ds, js))) -> D.Defs.Good(D.Defs.keep(ds, Both(ks, js)), 0n, D.Defs.keep(ds, Both(ks, js))):
  gather(D.Defs.keep(ds, Both(ks, js)), D.Defs.keep(ds, Both(ks, js)), 0n, Both(ks, js), names_kept(ds, Both(ks, js)),
    merge(D.Defs.keep(ds, Both(ks, js)), D.Defs.keep(ds, Both(ks, js)), 0n, ks, js, good_part(ds, ks, Both(ks, js), left_in(ks, js), g), good_part(ds, js, Both(ks, js), right_in(ks, js), g2)))
