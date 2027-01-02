import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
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
import ../../../Shared/proofs/split.bend as By
import ./solver_every.bend as So
import ./solver_over.bend as Ssolver
import ./terms.bend as Te

# The type of a goal is a type
# ============================
#
# The core accepted `n : Type = T` behind a part of the book. So it is good behind the whole book (Law.Small).

def Has(ks: Fi.Names(), k: Fi.Name()) -> Data:
  K.Yes(Th.Names.has(ks, k))

def Not(ks: Fi.Names(), k: Fi.Name()) -> Data:
  K.No(Th.Names.has(ks, k))

def Behind(ds: Fi.Defs(), d: Bk.Def) -> Fi.Defs():
  List.append(&2, Bk.Def, ds, Con{d, Nil{}})

def Len(ds: Fi.Defs()) -> Nat:
  List.length(&2, Bk.Def, ds)

# The names of the part, and one more
# -----------------------------------

def More(c: Fi.Names(), n: Fi.Name()) -> Fi.Names():
  Con{n, c}

def has_self(+n: Fi.Name(), +c: Fi.Names()) -> Has(More(c, n), n):
  %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : K.Yes(Bool.or(_, Th.Names.has(c, n)))
  {==}

# a name that the book does not have adds nothing to a part
def keep_more(ds: Fi.Defs(), +c: Fi.Names(), +n: Fi.Name(), +hn: Not(Sl.Defs.names(ds), n)) -> {D.Defs.keep(ds, More(c, n)) == D.Defs.keep(ds, c) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest}:
      -t1 = Th.Names.has(c, k)
      +h = Ssolver.or_no(Sd.Name.is_eq(k, n), Te.has.names(rest, n), hn)
      +hk = So.And.l(K.No(Sd.Name.is_eq(k, n)), Not(Sl.Defs.names(rest), n), h)
      %Equal.sym(Bool, Te.or.has3(n, k, c), t1, By.bool(Sd.Name.is_eq(n, k), a => @h2: K.No(a) -> {Te.or.of2(a, c, k) == t1 : Bool}, h2 => K.ft({True{} == t1 : Bool}, h2), h2 => {==})(Np.name.sym(k, n, hk))) :
        {D.Defs.keep.if(_, Bk.Def{k, Q, v, o}, D.Defs.keep(rest, More(c, n))) == D.Defs.keep.if(t1, Bk.Def{k, Q, v, o}, D.Defs.keep(rest, c)) : Fi.Defs()}
      Equal.cong(Fi.Defs(), Fi.Defs(), z => D.Defs.keep.if(t1, Bk.Def{k, Q, v, o}, z), D.Defs.keep(rest, More(c, n)), D.Defs.keep(rest, c), keep_more(rest, c, n, So.And.r(K.No(Sd.Name.is_eq(k, n)), Not(Sl.Defs.names(rest), n), h)))

# The last def
# ------------

def kept_last(ds: Fi.Defs(), +js: Fi.Names(), +n: Fi.Name(), -Q: Bk.Term, -v: Bk.Term, -o: Bool, h: Has(js, n)) -> K.Yes(Pb.kept(Behind(ds, Bk.Def{n, Q, v, o}), Len(ds), js)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, _, _, _}, rest}:
      kept_last(rest, js, n, Q, v, o, h)

def rank_if(b: Bool, -d: Bk.Def, -r: Fi.Defs(), +m: Nat, e: {m == Len(r) : Nat}) -> {Sd.Nat.inc_if(b, m) == Len(D.Defs.keep.if(b, d, r)) : Nat}:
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

def heads_behind(a: Fi.Defs(), b: Fi.Defs(), +d: Bk.Def, h: Hd.Heads(a, b)) -> Hd.Heads(Behind(a, d), Behind(b, d)):
  match a b h:
    case Nil{} Nil{} _:
      {\{Bk.Def: _ => _ => _ => _ => Tuple{{==}, Tuple{{==}, Tuple{Hd.BodyOf.same{{==}}, Unit{}}}}; \{}} : @d2: Bk.Def -> Hd.Heads(Con{d2, Nil{}}, Con{d2, Nil{}})}(d)
    case Nil{} Con{_, _} h:
      Empty.absurd(Hd.Heads(Behind(a, d), Behind(b, d)), h)
    case Con{_, _} Nil{} h:
      Empty.absurd(Hd.Heads(Behind(a, d), Behind(b, d)), h)
    case Con{Bk.Def{_, +Q, _, _}, +r} Con{Bk.Def{_, +Q2, _, _}, +r2} Tuple{ek, Tuple{et, Tuple{x, h}}}:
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
      %heads_length(r, r2, h) : {1n+Len(r) == 1n+_ : Nat}
      {==}

# A new goal in the book
# ----------------------

# what the core said of the type of the def
def Said(-S: Fi.Defs(), -n: Fi.Name(), m: Maybe<Bk.Def>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Bk.Def{_, Q, _, _}}:
      L.Found<Behind(S, T.Goal.type(n, Q)), Len(S)>

def put_said_if(b: Bool, a: Bool, +d: Bk.Def, -S: Fi.Defs(), -n: Fi.Name(), +x: Fi.Defs(), +k: Fi.Name(), ea: {Te.is_eq.name(d, k) == a : Bool}, f: Said(S, n, Some{d}), h: Said(S, n, Ev.Book.get(x, k))) -> Said(S, n, Ev.Book.get(Sh.News.put.if(b, d, x), k)):
  match b a d:
    case False{} _ _:
      h
    case True{} True{} Bk.Def{+j, +Q, _, _}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), b, ea) : Said(S, n, Ev.Book.get.if(_, d, Ev.Book.get(x, k)))
      f
    case True{} False{} Bk.Def{+j, +Q, _, _}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), a, ea) : Said(S, n, Ev.Book.get.if(_, d, Ev.Book.get(x, k)))
      h

def put_said(new: Fi.News(), -S: Fi.Defs(), +n: Fi.Name(), +j: Fi.Name(), +x: Fi.Defs(), +k: Fi.Name(), ty: Sp.Goals.Typed(S, n, new), h: Said(S, n, Ev.Book.get(x, k))) -> Said(S, n, Ev.Book.get(Sh.News.put(new, j, x), k)):
  match new ty:
    case Nil{} _:
      h
    case Con{Sh.New{Bk.Def{+m, +Q, +v, +o}, +i}, +more} Sp.And{f, ty}:
      put_said_if(Sd.Name.is_eq(i, j), Sd.Name.is_eq(m, k), Bk.Def{m, Q, v, o}, S, n, Sh.News.put(more, j, x), k, {==}, f, put_said(more, S, n, j, x, k, ty, h))

# a def of the book with the goals, that was not there before, is a goal
def new_said(ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), -S: Fi.Defs(), +n: Fi.Name(), +k: Fi.Name(), +hk: Not(Sl.Defs.names(ds), k), +ty: Sp.Goals.Typed(S, n, new)) -> Said(S, n, Ev.Book.get(Sh.Defs.with(ds, cs, new), k)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+j, +Q, +v, +o}, +rest}:
      +t1 = Sd.Name.is_eq(j, k)
      +h = Ssolver.or_no(t1, Te.has.names(rest, k), hk)
      +d = {Bk.Def{j, Q, Sh.Choice.get(cs, j, v), o} : Bk.Def}
      put_said(new, S, n, j, Con{d, Sh.Defs.with(rest, cs, new)}, k, ty,
        By.bool(t1, a => @e: K.No(a) -> Said(S, n, Ev.Book.get.if(a, d, Ev.Book.get(Sh.Defs.with(rest, cs, new), k))), e => K.ft(Said(S, n, Some{d}), e), e => new_said(rest, cs, new, S, n, k, So.And.r(K.No(t1), Not(Sl.Defs.names(rest), k), h), ty))(So.And.l(K.No(t1), Not(Sl.Defs.names(rest), k), h)))
