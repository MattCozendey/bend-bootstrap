import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../laws.bend as L
import ../rest.bend as Y
import ../ones.bend as O
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./impl.bend as I
import ./laws.bend as La
import ./heads_typed.bend as Hd
import ./heads.bend as He
import ./part_known.bend as Pk
import ./sealed.bend as Se
import ./ctx.bend as Ctx

# A 1 of a small book
# ===================
#
# A name with a 1 that stands is known in the book.

def Small() -> Data:
  Ctx.Marks()

# The small book has the defs of its names
# ----------------------------------------

def Js(ds: Ctx.Defs(), +s: Small()) -> Ctx.Names():
  Sl.Defs.names(Sp.Small.defs(ds, s))

def and_false(b: Bool) -> {False{} == Bool.and(b, False{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def put_first(x: Bool, +j: Ctx.Name(), +k: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Ctx.Defs(), +eb: Bo.True(Sd.Name.is_eq(j, k))) -> Bo.True(Th.Names.has(Sl.Defs.names(Sp.Small.put(Some{x}, j, T, v, o, r)), k)):
  match x:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : Bo.True(Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)))
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : Bo.True(Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)))
      {==}

def put_next(x: Bool, +j: Ctx.Name(), +k: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Ctx.Defs(), -c: Bool, +eb: Bo.False(Sd.Name.is_eq(j, k)), h: {Th.Names.has(Sl.Defs.names(r), k) == c : Bool}) -> {Th.Names.has(Sl.Defs.names(Sp.Small.put(Some{x}, j, T, v, o, r)), k) == c : Bool}:
  match x:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == c : Bool}
      h
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == c : Bool}
      h

def js_put(m: Maybe<&2, Bool>, b: Bool, +j: Ctx.Name(), +k: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Ctx.Defs(), +a: Bool, +s: Small(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, +em: {Nm.Trie.get(Bool, j, s) == m : Maybe<&2, Bool>},
  ih: {Th.Names.has(Sl.Defs.names(r), k) == Bool.and(a, Y.Marks.has(k, s)) : Bool}) ->
  {Th.Names.has(Sl.Defs.names(Sp.Small.put(m, j, T, v, o, r)), k) == Bool.and(Bool.or(b, a), Y.Marks.has(k, s)) : Bool}:
  match m b:
    case None{} False{}:
      ih
    case None{} True{}:
      +hk : Bo.False(Y.Marks.has(k, s)) = (%Np.name.eq(j, k, eb) : Bo.False(Y.Marks.has(_, s)); Equal.cong(Maybe<&2, Bool>, Bool, x => Maybe.is_some(&2, Bool, x), Nm.Trie.get(Bool, j, s), None{}, em))
      %Equal.sym(Bool, Y.Marks.has(k, s), False{}, hk) : {Th.Names.has(Sl.Defs.names(r), k) == _ : Bool}
      Equal.trans(Bool, Th.Names.has(Sl.Defs.names(r), k), Bool.and(a, Y.Marks.has(k, s)), False{}, ih, (%Equal.sym(Bool, Y.Marks.has(k, s), False{}, hk) : Bo.False(Bool.and(a, _)); Equal.sym(Bool, False{}, Bool.and(a, False{}), and_false(a))))
    case Some{+x} True{}:
      +hk : Bo.True(Y.Marks.has(k, s)) = (%Np.name.eq(j, k, eb) : Bo.True(Y.Marks.has(_, s)); Equal.cong(Maybe<&2, Bool>, Bool, x => Maybe.is_some(&2, Bool, x), Nm.Trie.get(Bool, j, s), Some{x}, em))
      %Equal.sym(Bool, Y.Marks.has(k, s), True{}, hk) : {Th.Names.has(Sl.Defs.names(Sp.Small.put(Some{x}, j, T, v, o, r)), k) == _ : Bool}
      put_first(x, j, k, T, v, o, r, eb)
    case Some{+x} False{}:
      put_next(x, j, k, T, v, o, r, Bool.and(a, Y.Marks.has(k, s)), eb, ih)

def js_has(ds: Ctx.Defs(), +s: Small(), +k: Ctx.Name()) -> {Th.Names.has(Js(ds, s), k) == Bool.and(Th.Names.has(Sl.Defs.names(ds), k), Y.Marks.has(k, s)) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +T, +v, +o}, +r}:
      js_put(Nm.Trie.get(Bool, j, s), Sd.Name.is_eq(j, k), j, k, T, v, o, Sp.Small.defs(r, s), Th.Names.has(Sl.Defs.names(r), k), s, {==}, {==}, js_has(r, s, k))

# Its heads are heads of the book
# -------------------------------

# the small book has what a has, so ds has it at the names of the small book
def no_put(x: Bool, -k: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -small: Ctx.Defs(), h: Hd.Heads(Nil{}, Sp.Small.put(Some{x}, k, T, v, o, small))) -> Empty:
  match x:
    case True{}:
      h
    case False{}:
      h

def head_only(-k1: Ctx.Name(), +k: Ctx.Name(), -v1: Bk.Term, -v: Bk.Term, +ek: {k1 == k : Ctx.Name()}, b: Hd.BodyOf<k1, v1, Bk.Term.Ref{k}>) -> Hd.BodyOf<k1, v1, v>:
  match b:
    case Hd.BodyOf.head{e}:
      Hd.BodyOf.head{e}
    case Hd.BodyOf.same{e}:
      Hd.BodyOf.head{(%Equal.sym(Ctx.Name(), k1, k, ek) : {v1 == Bk.Term.Ref{_} : Bk.Term}; e)}

def heads_step(m: Maybe<&2, Bool>, a: Ctx.Defs(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +small: Ctx.Defs(), -kept: Ctx.Defs(), h: Hd.Heads(a, Sp.Small.put(m, k, T, v, o, small)), go: @+a: Ctx.Defs() -> Hd.Heads(a, small) -> Hd.Heads(a, kept)) ->
  Hd.Heads(a, D.Defs.keep.if(Maybe.is_some(&2, Bool, m), Bk.Def{k, T, v, o}, kept)):
  match m a h:
    case None{} +a h:
      go(a, h)
    case Some{x} Nil{} h:
      Empty.absurd(Hd.Heads(Nil{}, Con{Bk.Def{k, T, v, o}, kept}), no_put(x, k, T, v, o, small, h))
    case Some{True{}} Con{Bk.Def{k1, T1, v1, o1}, +r} Tuple{ek, Tuple{eT, Tuple{b, h}}}:
      (ek, (eT, (b, go(r, h))))
    case Some{False{}} Con{Bk.Def{+k1, T1, +v1, o1}, +r} Tuple{+ek, Tuple{eT, Tuple{b, h}}}:
      (ek, (eT, (head_only(k1, k, v1, v, ek, b), go(r, h))))

def marked_in(+ds0: Ctx.Defs(), +s: Small(), +k: Ctx.Name(), +h: Bo.True(Th.Names.has(Sl.Defs.names(ds0), k))) -> {Y.Marks.has(k, s) == Th.Names.has(Js(ds0, s), k) : Bool}:
  Equal.sym(Bool, Th.Names.has(Js(ds0, s), k), Y.Marks.has(k, s), (%h : {Th.Names.has(Js(ds0, s), k) == Bool.and(_, Y.Marks.has(k, s)) : Bool}; js_has(ds0, s, k)))

def heads_kept(ds: Ctx.Defs(), +a: Ctx.Defs(), +ds0: Ctx.Defs(), +s: Small(), +hn: Bo.True(Th.Names.within(Sl.Defs.names(ds), Sl.Defs.names(ds0))), h: Hd.Heads(a, Sp.Small.defs(ds, s))) -> Hd.Heads(a, D.Defs.keep(ds, Js(ds0, s))):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      %marked_in(ds0, s, k, K.and.l(Th.Names.has(Sl.Defs.names(ds0), k), Th.Names.within(Sl.Defs.names(r), Sl.Defs.names(ds0)), hn)) : Hd.Heads(a, D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(r, Js(ds0, s))))
      heads_step(Nm.Trie.get(Bool, k, s), a, k, T, v, o, Sp.Small.defs(r, s), D.Defs.keep(r, Js(ds0, s)), h,
        +a2 => h2 => heads_kept(r, a2, ds0, s, K.and.r(Th.Names.has(Sl.Defs.names(ds0), k), Th.Names.within(Sl.Defs.names(r), Sl.Defs.names(ds0)), hn), h2))

# The def is at one place
# -----------------------

def name_of(m: Maybe<&2, Bk.Def>) -> Ctx.Name():
  match m:
    case Some{d}:
      L.Def.name(d)
    case None{}:
      Nil{}

def nat_of(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{n}:
      n
    case None{}:
      0n

def one_named(+n: Ctx.Name(), -c: Nat, +k: Ctx.Name(), e: {n == k : Ctx.Name()}, h: {Sl.Defs.count.if(Sd.Name.is_eq(n, k), c) == 0n : Nat}) -> Empty:
  K.ff(Empty, Equal.cong(Nat, Bool, x => Nat.is_gt(x, 0n), 0n, 1n+c, Equal.trans(Nat, 0n, Sl.Defs.count.if(Sd.Name.is_eq(n, k), c), 1n+c, Equal.sym(Nat, Sl.Defs.count.if(Sd.Name.is_eq(n, k), c), 0n, h),
    (%e : {Sl.Defs.count.if(Sd.Name.is_eq(n, _), c) == 1n+c : Nat}; %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Sl.Defs.count.if(_, c) == 1n+c : Nat}; {==}))))

def count_none(b: Bool, -c: Nat, h: {Sl.Defs.count.if(b, c) == 0n : Nat}) -> {c == 0n : Nat}:
  match b:
    case True{}:
      K.ff({c == 0n : Nat}, Equal.cong(Nat, Bool, x => Nat.is_gt(x, 0n), 0n, 1n+c, Equal.sym(Nat, 1n+c, 0n, h)))
    case False{}:
      h

def name_first(+n: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -d: Bk.Def, -k: Ctx.Name(), at: {Some{Bk.Def{n, T, v, o}} == Some{d} : Maybe<&2, Bk.Def>}, nm: {L.Def.name(d) == k : Ctx.Name()}) -> {n == k : Ctx.Name()}:
  Equal.trans(Ctx.Name(), n, L.Def.name(d), k, Equal.cong(Maybe<&2, Bk.Def>, Ctx.Name(), m => name_of(m), Some{Bk.Def{n, T, v, o}}, Some{d}, at), nm)

def none_there(ds: Ctx.Defs(), i: Nat, +k: Ctx.Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Ctx.Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, c: {Sl.Defs.count(ds, k) == 0n : Nat}) -> Empty:
  match ds i:
    case Nil{} _:
      K.none.some(Bk.Def, Empty, d, at)
    case Con{Bk.Def{+n, T, v, o}, +r} 0n:
      one_named(n, Sl.Defs.count(r, k), k, name_first(n, T, v, o, d, k, at, nm), c)
    case Con{Bk.Def{+n, T, v, o}, +r} 1n+p:
      none_there(r, p, k, d, nm, at, count_none(Sd.Name.is_eq(n, k), Sl.Defs.count(r, k), c))

def less_one(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def index_step(b: Bool, +r: Ctx.Defs(), +p: Nat, +k: Ctx.Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Ctx.Name()}, +at: {List.get(&2, Bk.Def, r, p) == Some{d} : Maybe<&2, Bk.Def>}, c: {Sl.Defs.count.if(b, Sl.Defs.count(r, k)) == 1n : Nat},
  go: {Sl.Defs.count(r, k) == 1n : Nat} -> {Lv.Book.index(r, k) == Some{p} : Maybe<&2, Nat>}) -> {Lv.Book.index.if(b, Lv.Book.index(r, k)) == Some{1n+p} : Maybe<&2, Nat>}:
  match b:
    case True{}:
      Empty.absurd({Some{0n} == Some{1n+p} : Maybe<&2, Nat>}, none_there(r, p, k, d, nm, at, Equal.cong(Nat, Nat, x => less_one(x), 1n+Sl.Defs.count(r, k), 1n, c)))
    case False{}:
      %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(r, k), Some{p}, go(c)) : {Lv.Book.index.if(False{}, _) == Some{1n+p} : Maybe<&2, Nat>}
      {==}

def once_index(ds: Ctx.Defs(), i: Nat, +k: Ctx.Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Ctx.Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, c: {Sl.Defs.count(ds, k) == 1n : Nat}) -> {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}:
  match ds i:
    case Nil{} i:
      K.none.some(Bk.Def, {None{} == Some{i} : Maybe<&2, Nat>}, d, at)
    case Con{Bk.Def{+n, T, v, o}, +r} 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%name_first(n, T, v, o, d, k, at, nm) : Bo.True(Sd.Name.is_eq(n, _)); Np.name.refl(n))) : {Lv.Book.index.if(_, Lv.Book.index(r, k)) == Some{0n} : Maybe<&2, Nat>}
      {==}
    case Con{Bk.Def{+n, T, v, o}, +r} 1n++p:
      index_step(Sd.Name.is_eq(n, k), r, p, k, d, nm, at, c, c2 => once_index(r, p, k, d, nm, at, c2))

# The 1 is known
# --------------

def kept_name(ds: Ctx.Defs(), i: Nat, +ks: Ctx.Names(), +k: Ctx.Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Ctx.Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, hk: Bo.True(Th.Names.has(ks, k))) -> Bo.True(Pb.kept(ds, i, ks)):
  match ds i:
    case Nil{} i:
      K.none.some(Bk.Def, Bo.True(Pb.kept(Nil{}, i, ks)), d, at)
    case Con{Bk.Def{+n, T, v, o}, _} 0n:
      %Equal.sym(Ctx.Name(), n, k, name_first(n, T, v, o, d, k, at, nm)) : Bo.True(Th.Names.has(ks, _))
      hk
    case Con{_, r} 1n+p:
      kept_name(r, p, ks, k, d, nm, at, hk)

def same_name(-ds: Ctx.Defs(), -j: Nat, -k2: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -d: Bk.Def, -k: Ctx.Name(), a: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k2, T, v, o}} : Maybe<&2, Bk.Def>}, b: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, nm: {L.Def.name(d) == k : Ctx.Name()}) -> {k2 == k : Ctx.Name()}:
  Equal.trans(Ctx.Name(), k2, L.Def.name(d), k, Equal.cong(Maybe<&2, Bk.Def>, Ctx.Name(), m => name_of(m), Some{Bk.Def{k2, T, v, o}}, Some{d}, Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{k2, T, v, o}}, List.get(&2, Bk.Def, ds, j), Some{d}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, j), Some{Bk.Def{k2, T, v, o}}, a), b)), nm)

def or_case(a: Bool, b: Bool, -G: Type, h: Bo.True(Bool.or(a, b)), f: Bo.True(a) -> G, g: Bo.True(b) -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(h)

def some_nat(a: Nat, b: Nat, e: {Some{a} == Some{b} : Maybe<&2, Nat>}) -> {a == b : Nat}:
  Equal.cong(Maybe<&2, Nat>, Nat, m => nat_of(m), Some{a}, Some{b}, e)

def index_name_if(b: Bool, +n: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +rest: Ctx.Defs(), +r: Nat, +k: Ctx.Name(), -d: Bk.Def, eb: {Sd.Name.is_eq(n, k) == b : Bool}, m: Maybe<&2, Nat>, em: {Lv.Book.index(rest, k) == m : Maybe<&2, Nat>}, +at: {List.get(&2, Bk.Def, Con{Bk.Def{n, T, v, o}, rest}, r) == Some{d} : Maybe<&2, Bk.Def>},
  +ix: {Lv.Book.index.if(b, m) == Some{r} : Maybe<&2, Nat>}, go: @p: Nat -> {List.get(&2, Bk.Def, rest, p) == Some{d} : Maybe<&2, Bk.Def>} -> {Lv.Book.index(rest, k) == Some{p} : Maybe<&2, Nat>} -> {L.Def.name(d) == k : Ctx.Name()}) -> {L.Def.name(d) == k : Ctx.Name()}:
  match b m:
    case True{} _:
      Equal.trans(Ctx.Name(), L.Def.name(d), n, k, Equal.sym(Ctx.Name(), n, L.Def.name(d), Equal.cong(Maybe<&2, Bk.Def>, Ctx.Name(), x => name_of(x), Some{Bk.Def{n, T, v, o}}, Some{d}, (%Equal.sym(Nat, 0n, r, some_nat(0n, r, ix)) : {List.get(&2, Bk.Def, Con{Bk.Def{n, T, v, o}, rest}, _) == Some{d} : Maybe<&2, Bk.Def>}; at))), Np.name.eq(n, k, eb))
    case False{} Some{+p}:
      go(p, (%Equal.sym(Nat, 1n+p, r, some_nat(1n+p, r, ix)) : {List.get(&2, Bk.Def, Con{Bk.Def{n, T, v, o}, rest}, _) == Some{d} : Maybe<&2, Bk.Def>}; at), em)
    case False{} None{}:
      K.none.some(Nat, {L.Def.name(d) == k : Ctx.Name()}, r, ix)

# the def at the index of a name has the name
def index_name(ds: Ctx.Defs(), +r: Nat, +k: Ctx.Name(), -d: Bk.Def, at: {List.get(&2, Bk.Def, ds, r) == Some{d} : Maybe<&2, Bk.Def>}, ix: {Lv.Book.index(ds, k) == Some{r} : Maybe<&2, Nat>}) -> {L.Def.name(d) == k : Ctx.Name()}:
  match ds:
    case Nil{}:
      K.none.some(Nat, {L.Def.name(d) == k : Ctx.Name()}, r, ix)
    case Con{Bk.Def{+n, T, v, o}, +rest}:
      index_name_if(Sd.Name.is_eq(n, k), n, T, v, o, rest, r, k, d, {==}, Lv.Book.index(rest, k), {==}, at, ix, p => a => x => index_name(rest, p, k, d, a, x))

# whoever has the index j in a good book, has it as the first of its name
def good_index(-ds: Ctx.Defs(), +j: Nat, +k: Ctx.Name(), -d: Bk.Def, nm: {L.Def.name(d) == k : Ctx.Name()}, at: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, g: I.Good<ds, j>) -> {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>}:
  match g:
    case I.Good{k2, T, v, o, at2, fi, _, _, _, _}:
      %same_name(ds, j, k2, T, v, o, d, k, at2, at, nm) : {Lv.Book.index(ds, _) == Some{j} : Maybe<&2, Nat>}
      fi

def Index(ks: Ctx.Names(), +k: Ctx.Name()) -> Maybe<&2, Nat>:
  match ks:
    case Nil{}:
      None{}
    case Con{n, rest}:
      Lv.Book.index.if(Sd.Name.is_eq(n, k), Index(rest, k))

def heads_names(a: Ctx.Defs(), b: Ctx.Defs(), h: Hd.Heads(a, b)) -> {Sl.Defs.names(a) == Sl.Defs.names(b) : Ctx.Names()}:
  match a b h:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{_, _} h:
      Empty.absurd({Nil{} == Sl.Defs.names(b) : Ctx.Names()}, h)
    case Con{_, _} Nil{} h:
      Empty.absurd({Sl.Defs.names(a) == Nil{} : Ctx.Names()}, h)
    case Con{Bk.Def{+k, _, _, _}, +r} Con{Bk.Def{k2, _, _, _}, +r2} Tuple{ek, Tuple{_, Tuple{_, h}}}:
      %ek : {Con{k, Sl.Defs.names(r)} == Con{_, Sl.Defs.names(r2)} : Ctx.Names()}
      Equal.cong(Ctx.Names(), Ctx.Names(), x => Con{k, x}, Sl.Defs.names(r), Sl.Defs.names(r2), heads_names(r, r2, h))

def index_names(ds: Ctx.Defs(), +k: Ctx.Name()) -> {Lv.Book.index(ds, k) == Index(Sl.Defs.names(ds), k) : Maybe<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, _, _, _}, +r}:
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, m => Lv.Book.index.if(Sd.Name.is_eq(n, k), m), Lv.Book.index(r, k), Index(Sl.Defs.names(r), k), index_names(r, k))

def index_heads(+a: Ctx.Defs(), +b: Ctx.Defs(), +k: Ctx.Name(), h: Hd.Heads(a, b), -m: Maybe<&2, Nat>, e: {Lv.Book.index(a, k) == m : Maybe<&2, Nat>}) -> {Lv.Book.index(b, k) == m : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, Lv.Book.index(b, k), Index(Sl.Defs.names(b), k), m, index_names(b, k),
    (%heads_names(a, b, h) : {Index(_, k) == m : Maybe<&2, Nat>}; %index_names(a, k) : {_ == m : Maybe<&2, Nat>}; e))

def keep_name_here(b: Bool, +n: Ctx.Name(), +js: Ctx.Names(), +k: Ctx.Name(), +a: Ctx.Defs(), eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: Bo.True(Th.Names.has(js, n)), h: Bo.True(Bool.or(b, Th.Names.has(Sl.Defs.names(a), k))),
  go: Bo.True(Th.Names.has(Sl.Defs.names(a), k)) -> Bo.True(Th.Names.has(js, k))) -> Bo.True(Th.Names.has(js, k)):
  match b:
    case True{}:
      %Np.name.eq(n, k, eb) : Bo.True(Th.Names.has(js, _))
      hn
    case False{}:
      go(h)

def keep_name_step(b: Bool, +n: Ctx.Name(), +js: Ctx.Names(), +k: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +a: Ctx.Defs(), eb: {Th.Names.has(js, n) == b : Bool}, h: Bo.True(Th.Names.has(Sl.Defs.names(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, a)), k)),
  go: Bo.True(Th.Names.has(Sl.Defs.names(a), k)) -> Bo.True(Th.Names.has(js, k))) -> Bo.True(Th.Names.has(js, k)):
  match b:
    case False{}:
      go(h)
    case True{}:
      keep_name_here(Sd.Name.is_eq(n, k), n, js, k, a, {==}, eb, h, go)

def keep_name(ds: Ctx.Defs(), +js: Ctx.Names(), +k: Ctx.Name(), h: Bo.True(Th.Names.has(Sl.Defs.names(D.Defs.keep(ds, js)), k))) -> Bo.True(Th.Names.has(js, k)):
  match ds:
    case Nil{}:
      K.ff(Bo.True(Th.Names.has(js, k)), h)
    case Con{Bk.Def{+n, T, v, o}, +r}:
      keep_name_step(Th.Names.has(js, n), n, js, k, T, v, o, D.Defs.keep(r, js), {==}, h, x => keep_name(r, js, k, x))

def places(+bs: Ctx.Defs(), +j: Nat, +ks: Ctx.Names(), +js: Ctx.Names(), +ds: Ctx.Defs(), +i: Nat, +k: Ctx.Name(), -db: Bk.Def, -d: Bk.Def, +f: L.Found<bs, j>, +nb: {L.Def.name(db) == k : Ctx.Name()}, +ab: {List.get(&2, Bk.Def, bs, j) == Some{db} : Maybe<&2, Bk.Def>}, +hk: Bo.True(Th.Names.has(ks, k)),
  +nm: {L.Def.name(d) == k : Ctx.Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, once: {Sl.Defs.count(ds, k) == 1n : Nat}, +hj: Bo.True(Th.Names.has(js, k)), +hd: Hd.Heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js))) -> {Pb.rank(bs, j, ks) == Pb.rank(ds, i, js) : Nat}:
  +ka = kept_name(bs, j, ks, k, db, nb, ab, hk)
  +kd = kept_name(ds, i, js, k, d, nm, at, hj)
  some_nat(Pb.rank(bs, j, ks), Pb.rank(ds, i, js), Equal.trans(Maybe<&2, Nat>, Some{Pb.rank(bs, j, ks)}, Lv.Book.index(D.Defs.keep(ds, js), k), Some{Pb.rank(ds, i, js)},
    Equal.sym(Maybe<&2, Nat>, Lv.Book.index(D.Defs.keep(ds, js), k), Some{Pb.rank(bs, j, ks)}, index_heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), k, hd, Some{Pb.rank(bs, j, ks)},
      Pk.index_part(bs, j, ks, k, ka, hk, good_index(bs, j, k, db, nb, ab, La.found_fact(bs, j, f))))),
    Pk.index_part(ds, i, js, k, kd, hj, once_index(ds, i, k, d, nm, at, once))))

def names_there(ds: Ctx.Defs(), i: Nat, +k: Ctx.Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Ctx.Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}) -> Bo.True(Th.Names.has(Sl.Defs.names(ds), k)):
  match ds i:
    case Nil{} _:
      K.none.some(Bk.Def, Bo.True(False{}), d, at)
    case Con{Bk.Def{+n, T, v, o}, +r} 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%name_first(n, T, v, o, d, k, at, nm) : Bo.True(Sd.Name.is_eq(n, _)); Np.name.refl(n))) : Bo.True(Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)))
      {==}
    case Con{Bk.Def{+n, T, v, o}, +r} 1n+p:
      %Equal.sym(Bool, Th.Names.has(Sl.Defs.names(r), k), True{}, names_there(r, p, k, d, nm, at)) : Bo.True(Bool.or(Sd.Name.is_eq(n, k), _))
      K.or.t(Sd.Name.is_eq(n, k))

# the names of the small book are names of the other one, in its place
def js_name(+bs: Ctx.Defs(), +j: Nat, +ks: Ctx.Names(), +js: Ctx.Names(), +ds: Ctx.Defs(), +k: Ctx.Name(), -db: Bk.Def, +nb: {L.Def.name(db) == k : Ctx.Name()}, +ab: {List.get(&2, Bk.Def, bs, j) == Some{db} : Maybe<&2, Bk.Def>}, +hk: Bo.True(Th.Names.has(ks, k)), hd: Hd.Heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js))) -> Bo.True(Th.Names.has(js, k)):
  keep_name(ds, js, k, (%heads_names(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), hd) : Bo.True(Th.Names.has(_, k));
    names_there(D.Defs.keep(bs, ks), Pb.rank(bs, j, ks), k, db, nb, (%Pk.get_sub(bs, j, ks, kept_name(bs, j, ks, k, db, nb, ab, hk)) : {_ == Some{db} : Maybe<&2, Bk.Def>}; ab))))

# its def is one of the small book
def stood_marked(+ds: Ctx.Defs(), +k: Ctx.Name(), +s: Small(), x: Sp.Stood<ds, k, s>) -> Bo.True(Y.Marks.has(k, s)):
  match x:
    case Sp.Stood{+bs, +j, +ks, _, Sp.Def.At{db, +ab, +nb}, +hk, small, _, _, _}:
      +js = Js(ds, s)
      K.and.r(Th.Names.has(Sl.Defs.names(ds), k), Y.Marks.has(k, s), (%js_has(ds, s, k) : Bo.True(_); js_name(bs, j, ks, js, ds, k, db, nb, ab, hk, heads_kept(ds, D.Defs.keep(bs, ks), ds, s, Pb.within_self(Sl.Defs.names(ds)), small))))

# It rests on no opaque body
# --------------------------

def sealed_names(ds: Ctx.Defs()) -> {Sl.Defs.names(Se.Sealed(ds)) == Sl.Defs.names(ds) : Ctx.Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, T, v, True{}}, +r}:
      Equal.cong(Ctx.Names(), Ctx.Names(), x => Con{k, x}, Sl.Defs.names(Se.Sealed(r)), Sl.Defs.names(r), sealed_names(r))
    case Con{Bk.Def{+k, T, v, False{}}, +r}:
      Equal.cong(Ctx.Names(), Ctx.Names(), x => Con{k, x}, Sl.Defs.names(Se.Sealed(r)), Sl.Defs.names(r), sealed_names(r))

def SealBody(o: Bool, k: Ctx.Name(), v: Bk.Term) -> Bk.Term:
  match o:
    case True{}:
      Bk.Term.Ref{k}
    case False{}:
      v

def small_sealed_put(m: Maybe<&2, Bool>, o: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +a: Ctx.Defs(), +b: Ctx.Defs(), ih: {Se.Sealed(a) == b : Ctx.Defs()}) ->
  {Se.Sealed(Sp.Small.put(m, k, T, v, o, a)) == Sp.Small.put(m, k, T, SealBody(o, k, v), o, b) : Ctx.Defs()}:
  match m o:
    case None{} _:
      ih
    case Some{True{}} True{}:
      Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, x}, Se.Sealed(a), b, ih)
    case Some{True{}} False{}:
      Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{Bk.Def{k, T, v, False{}}, x}, Se.Sealed(a), b, ih)
    case Some{False{}} _:
      Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, x}, Se.Sealed(a), b, ih)

# the heads of the small book are the same in the sealed one
def small_sealed(ds: Ctx.Defs(), +s: Small()) -> {Se.Sealed(Sp.Small.defs(ds, s)) == Sp.Small.defs(Se.Sealed(ds), s) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, True{}}, +r}:
      small_sealed_put(Nm.Trie.get(Bool, k, s), True{}, k, T, v, Sp.Small.defs(r, s), Sp.Small.defs(Se.Sealed(r), s), small_sealed(r, s))
    case Con{Bk.Def{+k, +T, +v, False{}}, +r}:
      small_sealed_put(Nm.Trie.get(Bool, k, s), False{}, k, T, v, Sp.Small.defs(r, s), Sp.Small.defs(Se.Sealed(r), s), small_sealed(r, s))

def sealed_kept(+ds: Ctx.Defs(), +a: Ctx.Defs(), +s: Small(), h: Hd.Heads(a, Se.Sealed(Sp.Small.defs(ds, s)))) -> Hd.Heads(a, Se.Sealed(D.Defs.keep(ds, Js(ds, s)))):
  %Equal.sym(Ctx.Defs(), Se.Sealed(D.Defs.keep(ds, Js(ds, s))), D.Defs.keep(Se.Sealed(ds), Js(ds, s)), Se.seal_keep(ds, Js(ds, s))) : Hd.Heads(a, _)
  heads_kept(Se.Sealed(ds), a, ds, s, (%Equal.sym(Ctx.Names(), Sl.Defs.names(Se.Sealed(ds)), Sl.Defs.names(ds), sealed_names(ds)) : Bo.True(Th.Names.within(_, Sl.Defs.names(ds))); Pb.within_self(Sl.Defs.names(ds))),
    (%small_sealed(ds, s) : Hd.Heads(a, _); h))

# a def with a head has no 1
# --------------------------

def is_real(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      b
    case None{}:
      False{}

def Def.body(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, _, v, _}:
      v

def Got.or(m: Maybe<&2, Bk.Def>, d: Bk.Def) -> Bk.Def:
  match m:
    case Some{x}:
      x
    case None{}:
      d

# its body is its name
def head_at_put(m: Maybe<&2, Bool>, r: Nat, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -small: Ctx.Defs(), -d: Bk.Def, +k: Ctx.Name(), +s: Small(), +em: {Nm.Trie.get(Bool, n, s) == m : Maybe<&2, Bool>}, +ek: {Nm.Trie.get(Bool, k, s) == Some{False{}} : Maybe<&2, Bool>},
  +nm: {L.Def.name(d) == k : Ctx.Name()}, at: {List.get(&2, Bk.Def, Sp.Small.put(m, n, T, v, o, small), r) == Some{d} : Maybe<&2, Bk.Def>}, go: @r: Nat -> {List.get(&2, Bk.Def, small, r) == Some{d} : Maybe<&2, Bk.Def>} -> {Def.body(d) == Bk.Term.Ref{k} : Bk.Term}) -> {Def.body(d) == Bk.Term.Ref{k} : Bk.Term}:
  match m r:
    case None{} r:
      go(r, at)
    case Some{True{}} 0n:
      +en = name_first(n, T, v, o, d, k, at, nm)
      K.ft({Def.body(d) == Bk.Term.Ref{k} : Bk.Term}, Equal.cong(Maybe<&2, Bool>, Bool, x => is_real(x), Some{True{}}, Some{False{}}, Equal.trans(Maybe<&2, Bool>, Some{True{}}, Nm.Trie.get(Bool, n, s), Some{False{}}, Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, s), Some{True{}}, em),
        (%Equal.sym(Ctx.Name(), n, k, en) : {Nm.Trie.get(Bool, _, s) == Some{False{}} : Maybe<&2, Bool>}; ek))))
    case Some{False{}} 0n:
      +at = at
      %Equal.cong(Maybe<&2, Bk.Def>, Bk.Def, x => Got.or(x, d), Some{Bk.Def{n, T, Bk.Term.Ref{n}, True{}}}, Some{d}, at) : {Def.body(_) == Bk.Term.Ref{k} : Bk.Term}
      Equal.cong(Ctx.Name(), Bk.Term, x => Bk.Term.Ref{x}, n, k, name_first(n, T, Bk.Term.Ref{n}, True{}, d, k, at, nm))
    case Some{True{}} 1n+p:
      go(p, at)
    case Some{False{}} 1n+p:
      go(p, at)

def head_at(ds: Ctx.Defs(), r: Nat, -d: Bk.Def, +k: Ctx.Name(), +s: Small(), +ek: {Nm.Trie.get(Bool, k, s) == Some{False{}} : Maybe<&2, Bool>}, +nm: {L.Def.name(d) == k : Ctx.Name()}, at: {List.get(&2, Bk.Def, Sp.Small.defs(ds, s), r) == Some{d} : Maybe<&2, Bk.Def>}) -> {Def.body(d) == Bk.Term.Ref{k} : Bk.Term}:
  match ds:
    case Nil{}:
      K.none.some(Bk.Def, {Def.body(d) == Bk.Term.Ref{k} : Bk.Term}, d, at)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      head_at_put(Nm.Trie.get(Bool, n, s), r, n, T, v, o, Sp.Small.defs(rest, s), d, k, s, {==}, ek, nm, at, r => a => head_at(rest, r, d, k, s, ek, nm, a))

def head_not(-G: Type, +ds: Ctx.Defs(), +r: Nat, +k: Ctx.Name(), +s: Small(), +ek: {Nm.Trie.get(Bool, k, s) == Some{False{}} : Maybe<&2, Bool>}, +ix: {Lv.Book.index(Sp.Small.defs(ds, s), k) == Some{r} : Maybe<&2, Nat>}, g: I.Good<Sp.Small.defs(ds, s), r>) -> G:
  match g:
    case I.Good{n, +T, +v, +o, +at, _, _, _, _, lv}:
      +nm : {n == k : Ctx.Name()} = index_name(Sp.Small.defs(ds, s), r, k, Bk.Def{n, T, v, o}, at, ix)
      K.ff(G, Equal.trans(Bool, False{}, Lv.Def.is_live(Sp.Small.defs(ds, s), r, Bk.Term.Ref{k}), True{}, Equal.sym(Bool, Lv.Def.is_live(Sp.Small.defs(ds, s), r, Bk.Term.Ref{k}), False{}, He.head_dead(Sp.Small.defs(ds, s), r, k, ix)),
        (%head_at(ds, r, Bk.Def{n, T, v, o}, k, s, ek, nm, at) : Bo.True(Lv.Def.is_live(Sp.Small.defs(ds, s), r, _)); lv)))

# the def is opaque in the book
# -----------------------------

def is_mine(b: Bool, c: Bool, h: Bo.True(Bool.and(Bool.or(b, False{}), c))) -> Bo.True(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def opaque_put(m: Maybe<&2, Bool>, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +small: Ctx.Defs(), +rest: Ctx.Defs(), +k: Ctx.Name(), +s: Small(), em: {Nm.Trie.get(Bool, n, s) == m : Maybe<&2, Bool>}, +ek: {Nm.Trie.get(Bool, k, s) == Some{True{}} : Maybe<&2, Bool>},
  h: Bo.True(Sl.Defs.is_opaque(Sp.Small.put(m, n, T, v, o, small), k)), go: Bo.True(Sl.Defs.is_opaque(small, k)) -> Bo.True(Sl.Defs.is_opaque(rest, k))) -> Bo.True(Bool.or(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k))):
  match m:
    case None{}:
      Bo.or.r(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k), go(h))
    case Some{True{}}:
      Bo.or.map.r(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(small, k), Sl.Defs.is_opaque(rest, k), h, go)
    case Some{False{}}:
      or_case(Bool.and(Th.Names.has([k], n), True{}), Sl.Defs.is_opaque(small, k), Bo.True(Bool.or(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k))), h,
        a => K.ff(Bo.True(Bool.or(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k))), Equal.cong(Maybe<&2, Bool>, Bool, x => is_real(x), Some{False{}}, Some{True{}}, Equal.trans(Maybe<&2, Bool>, Some{False{}}, Nm.Trie.get(Bool, n, s), Some{True{}},
          Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, s), Some{False{}}, em), (%Np.name.eq(k, n, is_mine(Sd.Name.is_eq(k, n), True{}, a)) : {Nm.Trie.get(Bool, _, s) == Some{True{}} : Maybe<&2, Bool>}; ek)))),
        b => Bo.or.r(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k), go(b)))

def opaque_small(ds: Ctx.Defs(), +k: Ctx.Name(), +s: Small(), +ek: {Nm.Trie.get(Bool, k, s) == Some{True{}} : Maybe<&2, Bool>}, h: Bo.True(Sl.Defs.is_opaque(Sp.Small.defs(ds, s), k))) -> Bo.True(Sl.Defs.is_opaque(ds, k)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      opaque_put(Nm.Trie.get(Bool, n, s), n, T, v, o, Sp.Small.defs(rest, s), rest, k, s, {==}, ek, h, x => opaque_small(rest, k, s, ek, x))

def none_opaque(ds: Ctx.Defs(), +k: Ctx.Name(), c: {Sl.Defs.count(ds, k) == 0n : Nat}, h: Bo.True(Sl.Defs.is_opaque(ds, k))) -> Empty:
  match ds:
    case Nil{}:
      K.ff(Empty, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +c = c
      or_case(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k), Empty, h,
        a => one_named(n, Sl.Defs.count(rest, k), k, Equal.sym(Ctx.Name(), k, n, Np.name.eq(k, n, is_mine(Sd.Name.is_eq(k, n), o, a))), c),
        b => none_opaque(rest, k, count_none(Sd.Name.is_eq(n, k), Sl.Defs.count(rest, k), c), b))

def flag_later(b: Bool, +rest: Ctx.Defs(), +p: Nat, +k: Ctx.Name(), -d: Bk.Def, +n: Ctx.Name(), +o: Bool, +eb: {Sd.Name.is_eq(n, k) == b : Bool}, +nm: {L.Def.name(d) == k : Ctx.Name()}, +at: {List.get(&2, Bk.Def, rest, p) == Some{d} : Maybe<&2, Bk.Def>}, c: {Sl.Defs.count.if(b, Sl.Defs.count(rest, k)) == 1n : Nat},
  h: Bo.True(Bool.or(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k))), go: {Sl.Defs.count(rest, k) == 1n : Nat} -> Bo.True(Sl.Defs.is_opaque(rest, k)) -> Bo.True(Se.Def.flag(rest, p))) -> Bo.True(Se.Def.flag(rest, p)):
  match b:
    case True{}:
      Empty.absurd(Bo.True(Se.Def.flag(rest, p)), none_there(rest, p, k, d, nm, at, Equal.cong(Nat, Nat, x => less_one(x), 1n+Sl.Defs.count(rest, k), 1n, c)))
    case False{}:
      go(c, or_case(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k), Bo.True(Sl.Defs.is_opaque(rest, k)), h,
        a => K.ft(Bo.True(Sl.Defs.is_opaque(rest, k)), Equal.trans(Bool, True{}, Sd.Name.is_eq(n, k), False{}, Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%Np.name.eq(k, n, is_mine(Sd.Name.is_eq(k, n), o, a)) : Bo.True(Sd.Name.is_eq(_, k)); Np.name.refl(k))), eb)),
        b => b))

def flag_first(+n: Ctx.Name(), +o: Bool, +rest: Ctx.Defs(), +k: Ctx.Name(), +en: {n == k : Ctx.Name()}, c: {Sl.Defs.count.if(Sd.Name.is_eq(n, k), Sl.Defs.count(rest, k)) == 1n : Nat}, h: Bo.True(Bool.or(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k)))) -> Bo.True(o):
  +eb : Bo.True(Sd.Name.is_eq(n, k)) = (%Equal.sym(Ctx.Name(), n, k, en) : Bo.True(Sd.Name.is_eq(_, k)); Np.name.refl(k))
  or_case(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k), Bo.True(o), h, a => K.and.r(Th.Names.has([k], n), o, a),
    b => Empty.absurd(Bo.True(o), none_opaque(rest, k, Equal.cong(Nat, Nat, x => less_one(x), 1n+Sl.Defs.count(rest, k), 1n,
      (%eb : {Sl.Defs.count.if(_, Sl.Defs.count(rest, k)) == 1n : Nat}; c)), b)))

# the only def of the name is the opaque one
def flag_once(ds: Ctx.Defs(), i: Nat, +k: Ctx.Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Ctx.Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, c: {Sl.Defs.count(ds, k) == 1n : Nat}, h: Bo.True(Sl.Defs.is_opaque(ds, k))) -> Bo.True(Se.Def.flag(ds, i)):
  match ds i:
    case Nil{} i:
      K.none.some(Bk.Def, Bo.True(Se.Def.flag(Nil{}, i)), d, at)
    case Con{Bk.Def{+n, T, v, +o}, +r} 0n:
      flag_first(n, o, r, k, name_first(n, T, v, o, d, k, at, nm), c, h)
    case Con{Bk.Def{+n, T, v, +o}, +r} 1n++p:
      +at = at
      flag_later(Sd.Name.is_eq(n, k), r, p, k, d, n, o, {==}, nm, at, c, h, c2 => h2 => flag_once(r, p, k, d, nm, at, c2, h2))

def opaque_marked(m: Maybe<&2, Bool>, +bs: Ctx.Defs(), +j: Nat, +ks: Ctx.Names(), +ds: Ctx.Defs(), +i: Nat, +k: Ctx.Name(), +s: Small(), -d: Bk.Def, +f: L.Found<bs, j>, -db: Bk.Def, +nb: {L.Def.name(db) == k : Ctx.Name()}, +ab: {List.get(&2, Bk.Def, bs, j) == Some{db} : Maybe<&2, Bk.Def>}, +hk: Bo.True(Th.Names.has(ks, k)),
  +closed: Bo.True(Sl.Defs.within(D.Defs.keep(bs, ks), ks)), +small: Hd.Heads(D.Defs.keep(bs, ks), Sp.Small.defs(ds, s)), +nm: {L.Def.name(d) == k : Ctx.Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, +once: {Sl.Defs.count(ds, k) == 1n : Nat}, +hs: Bo.True(Maybe.is_some(&2, Bool, m)),
  +em: {Nm.Trie.get(Bool, k, s) == m : Maybe<&2, Bool>}, e: Bo.True(Sl.Defs.is_opaque(Sp.Small.defs(ds, s), k))) -> Bo.True(Se.Def.flag(ds, i)):
  match m:
    case None{}:
      K.ff(Bo.True(Se.Def.flag(ds, i)), hs)
    case Some{True{}}:
      flag_once(ds, i, k, d, nm, at, once, opaque_small(ds, k, s, em, e))
    case Some{False{}}:
      +g = La.found_fact(bs, j, f)
      +kb = kept_name(bs, j, ks, k, db, nb, ab, hk)
      +r = Pb.rank(bs, j, ks)
      head_not(Bo.True(Se.Def.flag(ds, i)), ds, r, k, s, em, index_heads(D.Defs.keep(bs, ks), Sp.Small.defs(ds, s), k, small, Some{r}, Pk.index_part(bs, j, ks, k, kb, hk, good_index(bs, j, k, db, nb, ab, g))),
        He.fact(D.Defs.keep(bs, ks), Sp.Small.defs(ds, s), small, r, Pk.part_good(bs, j, ks, kb, closed, f, g)))

def seal_known(+bs: Ctx.Defs(), +j: Nat, +ks: Ctx.Names(), +ds: Ctx.Defs(), +i: Nat, +k: Ctx.Name(), +s: Small(), -d: Bk.Def, +f: L.Found<bs, j>, -db: Bk.Def, +nb: {L.Def.name(db) == k : Ctx.Name()}, +ab: {List.get(&2, Bk.Def, bs, j) == Some{db} : Maybe<&2, Bk.Def>}, +hk: Bo.True(Th.Names.has(ks, k)),
  +closed: Bo.True(Sl.Defs.within(D.Defs.keep(bs, ks), ks)), +small: Hd.Heads(D.Defs.keep(bs, ks), Sp.Small.defs(ds, s)), +nm: {L.Def.name(d) == k : Ctx.Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, +once: {Sl.Defs.count(ds, k) == 1n : Nat}, +hs: Bo.True(Y.Marks.has(k, s)),
  sl: Se.Seal<bs, j, D.Defs.keep(bs, ks), Sp.Small.defs(ds, s), Sl.Defs.is_opaque(Sp.Small.defs(ds, s), k)>) -> Se.Seal<bs, j, D.Defs.keep(bs, ks), D.Defs.keep(ds, Js(ds, s)), Se.Def.flag(ds, i)>:
  match sl:
    case Se.Seal.opaque{e}:
      Se.Seal.opaque{opaque_marked(Nm.Trie.get(Bool, k, s), bs, j, ks, ds, i, k, s, d, f, db, nb, ab, hk, closed, small, nm, at, once, hs, {==}, e)}
    case Se.Seal.both{e, h}:
      Se.Seal.both{e, sealed_kept(ds, Se.Sealed(D.Defs.keep(bs, ks)), s, h)}
    case Se.Seal.whole{h}:
      Se.Seal.whole{sealed_kept(ds, D.Defs.keep(bs, ks), s, h)}

def stood_known(+ds: Ctx.Defs(), +i: Nat, +k: Ctx.Name(), -d: Bk.Def, +s: Small(), +nm: {L.Def.name(d) == k : Ctx.Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, x: Sp.Stood<ds, k, s>) -> Sp.Known<ds, i>:
  match x:
    case Sp.Stood{+bs, +j, +ks, +f, Sp.Def.At{db, +ab, +nb}, +hk, +small, +closed, +once, sl}:
      +js = Js(ds, s)
      +hd = heads_kept(ds, D.Defs.keep(bs, ks), ds, s, Pb.within_self(Sl.Defs.names(ds)), small)
      +hj = js_name(bs, j, ks, js, ds, k, db, nb, ab, hk, hd)
      Sp.Known{bs, j, ks, js, f, kept_name(bs, j, ks, k, db, nb, ab, hk), kept_name(ds, i, js, k, d, nm, at, hj), places(bs, j, ks, js, ds, i, k, db, d, f, nb, ab, hk, nm, at, once, hj, hd), hd, closed,
        seal_known(bs, j, ks, ds, i, k, s, d, f, db, nb, ab, hk, closed, small, nm, at, once, K.and.r(Th.Names.has(Sl.Defs.names(ds), k), Y.Marks.has(k, s), (%js_has(ds, s, k) : Bo.True(_); hj)), sl)}

# A 1 of the core that stays
# --------------------------
#
# Its book is the whole book ds, so all that the def rests on is there, with its bodies, and no def is a head

def names_same(ds: Ctx.Defs()) -> {Sl.Defs.names(ds) == Pb.Book.names(ds) : Ctx.Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %names_same(rest) : {Con{k, Sl.Defs.names(rest)} == Con{k, _} : Ctx.Names()}
      {==}

def keep_names(+ds: Ctx.Defs()) -> {ds == D.Defs.keep(ds, Sl.Defs.names(ds)) : Ctx.Defs()}:
  %Equal.sym(Ctx.Names(), Sl.Defs.names(ds), Pb.Book.names(ds), names_same(ds)) : {ds == D.Defs.keep(ds, _) : Ctx.Defs()}
  Pb.keep_all(ds, Pb.Book.names(ds), Pb.names_in(ds))

def seal_self(o: Bool, +ds: Ctx.Defs(), +i: Nat, +X: Ctx.Defs(), +eo: {Se.Def.flag(ds, i) == o : Bool}) -> Se.Seal<ds, i, X, X, o>:
  match o:
    case True{}:
      Se.Seal.opaque{{==}}
    case False{}:
      Se.Seal.both{eo, Pk.heads_refl(Se.Sealed(X))}

def mark_of(b: Bool) -> Maybe<&2, Bool>:
  match b:
    case True{}:
      Some{True{}}
    case False{}:
      None{}

def mark_if(b: Bool, +j: Ctx.Name(), +rest: Ctx.Names(), +k: Ctx.Name(), +eb: {Sd.Name.is_eq(k, j) == b : Bool}, ih: {Nm.Trie.get(Bool, k, V.Marks.of(rest)) == mark_of(Th.Names.has(rest, k)) : Maybe<&2, Bool>}) ->
  {Nm.Trie.get(Bool, k, V.Marks.of(Con{j, rest})) == mark_of(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k))) : Maybe<&2, Bool>}:
  match b:
    case True{}:
      +ek = Np.name.eq(k, j, eb)
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, (%Equal.sym(Ctx.Name(), k, j, ek) : Bo.True(Sd.Name.is_eq(j, _)); Np.name.refl(j))) : {Nm.Trie.get(Bool, k, V.Marks.of(Con{j, rest})) == mark_of(Bool.or(_, Th.Names.has(rest, k))) : Maybe<&2, Bool>}
      %Equal.sym(Ctx.Name(), k, j, ek) : {Nm.Trie.get(Bool, _, Nm.Trie.set(Bool, j, Some{True{}}, V.Marks.of(rest))) == Some{True{}} : Maybe<&2, Bool>}
      Np.get.same(Bool, j, Some{True{}}, V.Marks.of(rest))
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, Np.name.sym(k, j, eb)) : {Nm.Trie.get(Bool, k, V.Marks.of(Con{j, rest})) == mark_of(Bool.or(_, Th.Names.has(rest, k))) : Maybe<&2, Bool>}
      Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{True{}}, V.Marks.of(rest))), Nm.Trie.get(Bool, k, V.Marks.of(rest)), mark_of(Th.Names.has(rest, k)),
        Np.get.other(Bool, k, j, Some{True{}}, V.Marks.of(rest), eb), ih)

# the marks of ks have a True for each name of ks, and nothing else
def get_marks(ks: Ctx.Names(), +k: Ctx.Name()) -> {Nm.Trie.get(Bool, k, V.Marks.of(ks)) == mark_of(Th.Names.has(ks, k)) : Maybe<&2, Bool>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      mark_if(Sd.Name.is_eq(k, j), j, rest, k, {==}, get_marks(rest, k))

def put_mark(b: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: Ctx.Defs(), +c: Ctx.Defs(), e: {a == c : Ctx.Defs()}) -> {Sp.Small.put(mark_of(b), k, T, v, o, a) == D.Defs.keep.if(b, Bk.Def{k, T, v, o}, c) : Ctx.Defs()}:
  match b:
    case True{}:
      Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{Bk.Def{k, T, v, o}, x}, a, c, e)
    case False{}:
      e

# the small book of the marks of ks has all of the defs of ks, with their bodies
def small_marks(ds: Ctx.Defs(), +ks: Ctx.Names()) -> {Sp.Small.defs(ds, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, V.Marks.of(ks)), mark_of(Th.Names.has(ks, k)), get_marks(ks, k)) : {Sp.Small.put(_, k, T, v, o, Sp.Small.defs(r, V.Marks.of(ks))) == D.Defs.keep(Con{Bk.Def{k, T, v, o}, r}, ks) : Ctx.Defs()}
      put_mark(Th.Names.has(ks, k), k, T, v, o, Sp.Small.defs(r, V.Marks.of(ks)), D.Defs.keep(r, ks), small_marks(r, ks))

# a 1 of the core that stays is a 1 of the small book of all that its def rests on
def kept_stood(+ds: Ctx.Defs(), +k: Ctx.Name(), x: Sp.Kept.At<ds, k>) -> Sp.Stood<ds, k, V.Marks.of(Sp.Kept.At.ks(ds, k, x))>:
  match x:
    case Sp.Kept.At{+bs, +j, +ks, f, at, hk, +small, closed, once, sl}:
      +s = V.Marks.of(ks)
      Sp.Stood{bs, j, ks, f, at, hk,
        (%Equal.sym(Ctx.Defs(), Sp.Small.defs(ds, s), D.Defs.keep(ds, ks), small_marks(ds, ks)) : Hd.Heads(D.Defs.keep(bs, ks), _); %small : Hd.Heads(D.Defs.keep(bs, ks), _); Pk.heads_refl(D.Defs.keep(bs, ks))), closed, once,
        (%Equal.sym(Ctx.Defs(), Sp.Small.defs(ds, s), D.Defs.keep(ds, ks), small_marks(ds, ks)) : Se.Seal<bs, j, D.Defs.keep(bs, ks), _, Sl.Defs.is_opaque(_, k)>; sl)}

def kept_known(+ds: Ctx.Defs(), +i: Nat, +k: Ctx.Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Ctx.Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, x: Sp.Kept.At<ds, k>) -> Sp.Known<ds, i>:
  match x:
    case Sp.Kept.At{+bs, +j, +ks, f, at2, hk, small, closed, once, sl}:
      stood_known(ds, i, k, d, V.Marks.of(ks), nm, at, kept_stood(ds, k, Sp.Kept.At{bs, j, ks, f, at2, hk, small, closed, once, sl}))

# The ones of a book
# ------------------

def node_same(b: Bool, -j: Ctx.Name(), -k: Ctx.Name(), h: Bo.True(Nm.Same.if(b, j, k))) -> Bo.True(Sd.Name.is_eq(j, k)):
  match b:
    case True{}:
      h
    case False{}:
      K.ff(Bo.True(Sd.Name.is_eq(j, k)), h)

def find_step(has: Bool, zero: Bool, +i: U32, +j: Ctx.Name(), +v: Maybe<&2, O.One>, -lo: Unit -> Maybe<&2, O.One>, -hi: Unit -> Maybe<&2, O.One>, -ds: Ctx.Defs(), +h: U32, +k: Ctx.Name(), eh: {Nm.Node.has(i, j, h, k) == has : Bool}, o: Sp.One.Ok(ds, j, v), l: Sp.One.Ok(ds, k, lo(Unit{})), r: Sp.One.Ok(ds, k, hi(Unit{}))) ->
  Sp.One.Ok(ds, k, Nm.Find.if(O.One, has, zero, v, lo, hi)):
  match has zero:
    case True{} _:
      %Np.name.eq(j, k, node_same(U32.is_eq(i, h), j, k, eh)) : Sp.One.Ok(ds, _, v)
      o
    case False{} True{}:
      l
    case False{} False{}:
      r

def find_ok(ones: Nm.Trie<O.One>, -ds: Ctx.Defs(), +b: U32, +h: U32, +k: Ctx.Name(), ok: Sp.Ones.Ok(ds, ones)) -> Sp.One.Ok(ds, k, Nm.Trie.find(O.One, ones, b, h, k)):
  match ones ok:
    case Nm.Trie.empty{} _:
      Unit{}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi} Sp.And{o, Sp.And{l, r}}:
      find_step(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, v, u => Nm.Trie.find(O.One, lo, U32.shr(b), h, k), u => Nm.Trie.find(O.One, hi, U32.shr(b), h, k), ds, h, k, {==}, o, find_ok(lo, ds, U32.shr(b), h, k, l), find_ok(hi, ds, U32.shr(b), h, k, r))

def get_ok(+ones: Nm.Trie<O.One>, -ds: Ctx.Defs(), +k: Ctx.Name(), ok: Sp.Ones.Ok(ds, ones)) -> Sp.One.Ok(ds, k, Nm.Trie.get(O.One, k, ones)):
  Np.to.get(O.One, m => Sp.One.Ok(ds, k, m), k, ones, find_ok(ones, ds, Nm.Name.hash(k), Nm.Name.hash(k), k, ok))

def one_known(m: Maybe<&2, O.One>, +ds: Ctx.Defs(), +i: Nat, +k: Ctx.Name(), -d: Bk.Def, nm: {L.Def.name(d) == k : Ctx.Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: Bo.True(O.One.stands(m)), x: Sp.One.Ok(ds, k, m)) -> Sp.Known<ds, i>:
  match m:
    case None{}:
      K.ff(Sp.Known<ds, i>, h)
    case Some{O.One{+s, _, False{}}}:
      K.ff(Sp.Known<ds, i>, h)
    case Some{O.One{+s, _, True{}}}:
      stood_known(ds, i, k, d, s, nm, at, x)
    case Some{O.One.kept{}}:
      kept_known(ds, i, k, d, nm, at, x)

# a name with a 1 that stands is known
def known_of(+ds: Ctx.Defs(), +ones: Nm.Trie<O.One>, +k: Ctx.Name(), +i: Nat, -d: Bk.Def, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, name: {L.Def.name(d) == k : Ctx.Name()}, h: Bo.True(O.Ones.has(ones, k)), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Known<ds, i>:
  one_known(Nm.Trie.get(O.One, k, ones), ds, i, k, d, name, at, h, get_ok(ones, ds, k, ok))

# A name in a part is known
# -------------------------

def parts_step(b: Bool, +k: Ctx.Name(), +rest: Ctx.Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, eb: {V.Parts.has(ps, k) == b : Bool}, h: Bo.True(Bool.and(b, V.Parts.all(rest, ps))),
  ih: Bo.True(V.Parts.all(rest, ps)) -> Bo.True(V.Known.all(rest, ps, os))) -> Bo.True(Bool.and(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k)), V.Known.all(rest, ps, os))):
  match b:
    case True{}:
      %Equal.sym(Bool, V.Parts.has(ps, k), True{}, eb) : Bo.True(Bool.and(Bool.or(_, O.Ones.has(os, k)), V.Known.all(rest, ps, os)))
      ih(h)
    case False{}:
      K.ff(Bo.True(Bool.and(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k)), V.Known.all(rest, ps, os))), h)

def parts_known(ks: Ctx.Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, h: Bo.True(V.Parts.all(ks, ps))) -> Bo.True(V.Known.all(ks, ps, os)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      parts_step(V.Parts.has(ps, k), k, rest, ps, os, {==}, h, a => parts_known(rest, ps, os, a))

def not_true(b: Bool, -c: Bool, f: Bo.True(b) -> Bo.True(c), e: Bo.False(c)) -> Bo.False(b):
  match b:
    case True{}:
      K.ft(Bo.False(True{}), Equal.trans(Bool, True{}, c, False{}, Equal.sym(Bool, c, True{}, f({==})), e))
    case False{}:
      {==}

# a name that is not known is in no part
def known_parts(+ks: Ctx.Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, e: Bo.False(V.Known.all(ks, ps, os))) -> Bo.False(V.Parts.all(ks, ps)):
  not_true(V.Parts.all(ks, ps), V.Known.all(ks, ps, os), h => parts_known(ks, ps, os, h), e)
