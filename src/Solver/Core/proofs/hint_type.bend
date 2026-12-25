import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Theory/proofs/weak_good.bend as Wg
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../shelf.bend as Sh
import ../turns.bend as T
import ../solver_spec.bend as Sp
import ./heads_typed.bend as Hd
import ./small.bend as Sm
import ./small_law.bend as Sw
import ./solver_fill.bend as Fi
import ./solver_flat.bend as Fl

# The type of a goal is a type
# ============================
#
# The core accepted `n : Type = T` behind a part of the book. So it is good behind the whole book (Law.Small).

def Has(ks: Fi.Names(), k: Fi.Name()) -> Data:
  {Th.Names.has(ks, k) == True{} : Bool}

def Not(ks: Fi.Names(), k: Fi.Name()) -> Data:
  {Th.Names.has(ks, k) == False{} : Bool}

def Behind(ds: Fi.Defs(), d: Bk.Def) -> Fi.Defs():
  List.append(&2, Bk.Def, ds, Con{d, Nil{}})

def Len(ds: Fi.Defs()) -> Nat:
  List.length(&2, Bk.Def, ds)

# The names of the part, and one more
# -----------------------------------

def More(c: Fi.Names(), n: Fi.Name()) -> Fi.Names():
  Con{n, c}

def has_self(+n: Fi.Name(), +c: Fi.Names()) -> Has(More(c, n), n):
  %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Th.Names.has(c, n)) == True{} : Bool}
  {==}

def keep_not_if(b: Bool, -d: Bk.Def, -x: Fi.Defs(), -y: Fi.Defs(), e: {x == y : Fi.Defs()}) -> {D.Defs.keep.if(b, d, x) == D.Defs.keep.if(b, d, y) : Fi.Defs()}:
  Equal.cong(Fi.Defs(), Fi.Defs(), z => D.Defs.keep.if(b, d, z), x, y, e)

def or_not(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> Sp.And<{a == False{} : Bool}, {b == False{} : Bool}>:
  match a b:
    case False{} False{}:
      Sp.And{{==}, {==}}
    case False{} True{}:
      K.ft(Sp.And<{False{} == False{} : Bool}, {True{} == False{} : Bool}>, h)
    case True{} _:
      K.ft(Sp.And<{True{} == False{} : Bool}, {b == False{} : Bool}>, h)

def and_l(-A: Data, -B: Data, x: Sp.And<A, B>) -> A:
  match x:
    case Sp.And{a, _}:
      a

def and_r(-A: Data, -B: Data, x: Sp.And<A, B>) -> B:
  match x:
    case Sp.And{_, b}:
      b

def drop_or(a: Bool, -b: Bool, h: {a == False{} : Bool}) -> {Bool.or(a, b) == b : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == b : Bool}, h)

# a name that the book does not have adds nothing to a part
def keep_more(ds: Fi.Defs(), +c: Fi.Names(), +n: Fi.Name(), +hn: Not(Sl.Defs.names(ds), n)) -> {D.Defs.keep(ds, More(c, n)) == D.Defs.keep(ds, c) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest}:
      +h = or_not(Sd.Name.is_eq(k, n), Th.Names.has(Sl.Defs.names(rest), n), hn)
      +hk = and_l({Sd.Name.is_eq(k, n) == False{} : Bool}, Not(Sl.Defs.names(rest), n), h)
      %Equal.sym(Bool, Bool.or(Sd.Name.is_eq(n, k), Th.Names.has(c, k)), Th.Names.has(c, k), drop_or(Sd.Name.is_eq(n, k), Th.Names.has(c, k), Np.name.sym(k, n, hk))) :
        {D.Defs.keep.if(_, Bk.Def{k, Q, v, o}, D.Defs.keep(rest, More(c, n))) == D.Defs.keep.if(Th.Names.has(c, k), Bk.Def{k, Q, v, o}, D.Defs.keep(rest, c)) : Fi.Defs()}
      keep_not_if(Th.Names.has(c, k), Bk.Def{k, Q, v, o}, D.Defs.keep(rest, More(c, n)), D.Defs.keep(rest, c), keep_more(rest, c, n, and_r({Sd.Name.is_eq(k, n) == False{} : Bool}, Not(Sl.Defs.names(rest), n), h)))

# The last def
# ------------

def kept_last(ds: Fi.Defs(), +js: Fi.Names(), +n: Fi.Name(), -Q: Bk.Term, -v: Bk.Term, -o: Bool, h: Has(js, n)) -> {Pb.kept(Behind(ds, Bk.Def{n, Q, v, o}), Len(ds), js) == True{} : Bool}:
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, _, _, _}, rest}:
      kept_last(rest, js, n, Q, v, o, h)

def rank_if(b: Bool, -d: Bk.Def, -r: Fi.Defs(), +m: Nat, e: {m == Len(r) : Nat}) -> {Pb.rank.if(b, m) == Len(D.Defs.keep.if(b, d, r)) : Nat}:
  match b:
    case True{}:
      Equal.cong(Nat, Nat, x => 1n+x, m, Len(r), e)
    case False{}:
      e

def rank_last(ds: Fi.Defs(), +js: Fi.Names(), +d: Bk.Def) -> {Pb.rank(Behind(ds, d), Len(ds), js) == Len(D.Defs.keep(ds, js)) : Nat}:
  match ds d:
    case Nil{} Bk.Def{_, _, _, _}:
      {==}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest} +d:
      rank_if(Th.Names.has(js, k), Bk.Def{k, Q, v, o}, D.Defs.keep(rest, js), Pb.rank(Behind(rest, d), Len(rest), js), rank_last(rest, js, d))

def behind_one(d: Bk.Def) -> Hd.Heads(Con{d, Nil{}}, Con{d, Nil{}}):
  match d:
    case Bk.Def{_, _, _, _}:
      Tuple{{==}, Tuple{{==}, Tuple{Hd.BodyOf.same{{==}}, Unit{}}}}

def heads_behind(a: Fi.Defs(), b: Fi.Defs(), +d: Bk.Def, h: Hd.Heads(a, b)) -> Hd.Heads(Behind(a, d), Behind(b, d)):
  match a b h:
    case Nil{} Nil{} _:
      behind_one(d)
    case Nil{} Con{_, _} h:
      Empty.absurd(Hd.Heads(Behind(Nil{}, d), Behind(b, d)), h)
    case Con{_, _} Nil{} h:
      Empty.absurd(Hd.Heads(Behind(a, d), Behind(Nil{}, d)), h)
    case Con{Bk.Def{+k, +Q, +v, +o}, +r} Con{Bk.Def{+k2, +Q2, +v2, +o2}, +r2} Tuple{ek, Tuple{et, Tuple{x, h}}}:
      Tuple{ek, Tuple{et, Tuple{x, heads_behind(r, r2, d, h)}}}

def heads_length(a: Fi.Defs(), b: Fi.Defs(), h: Hd.Heads(a, b)) -> {Len(a) == Len(b) : Nat}:
  match a b h:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{_, +r} h:
      Empty.absurd({0n == 1n+Len(r) : Nat}, h)
    case Con{_, +r} Nil{} h:
      Empty.absurd({1n+Len(r) == 0n : Nat}, h)
    case Con{Bk.Def{_, _, _, _}, +r} Con{Bk.Def{_, _, _, _}, +r2} Tuple{_, Tuple{_, Tuple{_, h}}}:
      Equal.cong(Nat, Nat, x => 1n+x, Len(r), Len(r2), heads_length(r, r2, h))

def keep_one(b: Bool, -d: Bk.Def, h: {b == True{} : Bool}) -> {D.Defs.keep.if(b, d, Nil{}) == Con{d, Nil{}} : Fi.Defs()}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({Nil{} == Con{d, Nil{}} : Fi.Defs()}, h)

def keep_behind(+ds: Fi.Defs(), +c: Fi.Names(), +n: Fi.Name(), +Q: Bk.Term, +v: Bk.Term, +o: Bool, hn: Not(Sl.Defs.names(ds), n)) -> {D.Defs.keep(Behind(ds, Bk.Def{n, Q, v, o}), More(c, n)) == Behind(D.Defs.keep(ds, c), Bk.Def{n, Q, v, o}) : Fi.Defs()}:
  +d = {Bk.Def{n, Q, v, o} : Bk.Def}
  %Equal.sym(Fi.Defs(), D.Defs.keep(Behind(ds, d), More(c, n)), List.append(&2, Bk.Def, D.Defs.keep(ds, More(c, n)), D.Defs.keep(Con{d, Nil{}}, More(c, n))), Fl.keep_app(ds, Con{d, Nil{}}, More(c, n))) : {_ == Behind(D.Defs.keep(ds, c), d) : Fi.Defs()}
  %Equal.sym(Fi.Defs(), D.Defs.keep(ds, More(c, n)), D.Defs.keep(ds, c), keep_more(ds, c, n, hn)) : {List.append(&2, Bk.Def, _, D.Defs.keep(Con{d, Nil{}}, More(c, n))) == Behind(D.Defs.keep(ds, c), d) : Fi.Defs()}
  Equal.cong(Fi.Defs(), Fi.Defs(), x => List.append(&2, Bk.Def, D.Defs.keep(ds, c), x), D.Defs.keep(Con{d, Nil{}}, More(c, n)), Con{d, Nil{}}, keep_one(Th.Names.has(More(c, n), n), d, has_self(n, c)))

# the type Q of a goal is a type in the book ds, when the core said it behind the part c of it, with heads
def is_type(+ds: Fi.Defs(), +c: Fi.Names(), +S: Fi.Defs(), +n: Fi.Name(), +Q: Bk.Term, +hn: Not(Sl.Defs.names(ds), n), +hd: Hd.Heads(S, D.Defs.keep(ds, c)), f: L.Found<Behind(S, T.Goal.type(n, Q)), Len(S)>) -> Sl.Is.type(ds, Q):
  +d = T.Goal.type(n, Q)
  +e : {D.Defs.keep(Behind(ds, d), More(c, n)) == Behind(D.Defs.keep(ds, c), d) : Fi.Defs()} = keep_behind(ds, c, n, Th.Term.T1(), Q, False{}, hn)
  Tuple{n, Tuple{hn, Sm.small_good(Behind(S, d), Len(S), f, Behind(ds, d), Len(ds),
    Sw.Small{More(c, n), (%Equal.sym(Fi.Defs(), D.Defs.keep(Behind(ds, d), More(c, n)), Behind(D.Defs.keep(ds, c), d), e) : Hd.Heads(Behind(S, d), _); heads_behind(S, D.Defs.keep(ds, c), d, hd)), kept_last(ds, More(c, n), n, Th.Term.T1(), Q, False{}, has_self(n, c)),
      (%Equal.sym(Nat, Pb.rank(Behind(ds, d), Len(ds), More(c, n)), Len(D.Defs.keep(ds, More(c, n))), rank_last(ds, More(c, n), d)) : {Len(S) == _ : Nat};
       %Equal.sym(Fi.Defs(), D.Defs.keep(ds, More(c, n)), D.Defs.keep(ds, c), keep_more(ds, c, n, hn)) : {Len(S) == Len(_) : Nat}; heads_length(S, D.Defs.keep(ds, c), hd))})}}

# A new goal in the book
# ----------------------

# what the core said of the type of the def
def Said(-S: Fi.Defs(), -n: Fi.Name(), m: Maybe<Bk.Def>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Bk.Def{_, Q, _, _}}:
      L.Found<Behind(S, T.Goal.type(n, Q)), Len(S)>

def put_said_if(b: Bool, a: Bool, +d: Bk.Def, -S: Fi.Defs(), -n: Fi.Name(), +x: Fi.Defs(), +k: Fi.Name(), ea: {Sd.Name.is_eq(Sh.Def.name(d), k) == a : Bool}, f: Said(S, n, Some{d}), h: Said(S, n, Ev.Book.get(x, k))) -> Said(S, n, Ev.Book.get(Sh.News.put.if(b, d, x), k)):
  match b a d:
    case False{} _ _:
      h
    case True{} True{} Bk.Def{+j, +Q, +v, +o}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, ea) : Said(S, n, Ev.Book.get.if(_, Bk.Def{j, Q, v, o}, Ev.Book.get(x, k)))
      f
    case True{} False{} Bk.Def{+j, +Q, +v, +o}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, ea) : Said(S, n, Ev.Book.get.if(_, Bk.Def{j, Q, v, o}, Ev.Book.get(x, k)))
      h

def put_said(new: Fi.News(), -S: Fi.Defs(), +n: Fi.Name(), +j: Fi.Name(), +x: Fi.Defs(), +k: Fi.Name(), ty: Sp.Goals.Typed(S, n, new), h: Said(S, n, Ev.Book.get(x, k))) -> Said(S, n, Ev.Book.get(Sh.News.put(new, j, x), k)):
  match new ty:
    case Nil{} _:
      h
    case Con{Sh.New{Bk.Def{+m, +Q, +v, +o}, +i}, +more} Sp.And{f, ty}:
      put_said_if(Sd.Name.is_eq(i, j), Sd.Name.is_eq(m, k), Bk.Def{m, Q, v, o}, S, n, Sh.News.put(more, j, x), k, {==}, f, put_said(more, S, n, j, x, k, ty, h))

def old_said(a: Bool, -d: Bk.Def, -m: Maybe<Bk.Def>, -S: Fi.Defs(), -n: Fi.Name(), e: {a == False{} : Bool}, h: Said(S, n, m)) -> Said(S, n, Ev.Book.get.if(a, d, m)):
  match a:
    case False{}:
      h
    case True{}:
      K.ft(Said(S, n, Some{d}), e)

# a def of the book with the goals, that was not there before, is a goal
def new_said(ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), -S: Fi.Defs(), +n: Fi.Name(), +k: Fi.Name(), +hk: Not(Sl.Defs.names(ds), k), +ty: Sp.Goals.Typed(S, n, new)) -> Said(S, n, Ev.Book.get(Sh.Defs.with(ds, cs, new), k)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+j, +Q, +v, +o}, +rest}:
      +h = or_not(Sd.Name.is_eq(j, k), Th.Names.has(Sl.Defs.names(rest), k), hk)
      +d = {Bk.Def{j, Q, Sh.Choice.get(cs, j, v), o} : Bk.Def}
      put_said(new, S, n, j, Con{d, Sh.Defs.with(rest, cs, new)}, k, ty,
        old_said(Sd.Name.is_eq(j, k), d, Ev.Book.get(Sh.Defs.with(rest, cs, new), k), S, n, and_l({Sd.Name.is_eq(j, k) == False{} : Bool}, Not(Sl.Defs.names(rest), k), h),
          new_said(rest, cs, new, S, n, k, and_r({Sd.Name.is_eq(j, k) == False{} : Bool}, Not(Sl.Defs.names(rest), k), h), ty)))
