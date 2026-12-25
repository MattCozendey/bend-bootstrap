import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../laws.bend as Old
import ../../spec.bend as D
import ../laws.bend as L
import ../rest.bend as Y
import ../ones.bend as O
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./impl.bend as I
import ./laws.bend as La
import ./heads_typed.bend as Hd
import ./heads.bend as He
import ./part_known.bend as Pk

# A 1 of a small book
# ===================
#
# A name with a 1 that stands is known in the book.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Small() -> Data:
  Nm.Trie<Bool>

# The small book has the defs of its names
# ----------------------------------------

def Js(ds: Defs(), +s: Small()) -> Names():
  Sl.Defs.names(Sp.Small.defs(ds, s))

def and_false(b: Bool) -> {False{} == Bool.and(b, False{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def put_first(x: Bool, +j: Name(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Defs(), +eb: {Sd.Name.is_eq(j, k) == True{} : Bool}) -> {Th.Names.has(Sl.Defs.names(Sp.Small.put(Some{x}, j, T, v, o, r)), k) == True{} : Bool}:
  match x:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == True{} : Bool}
      {==}

def put_next(x: Bool, +j: Name(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Defs(), -c: Bool, +eb: {Sd.Name.is_eq(j, k) == False{} : Bool}, h: {Th.Names.has(Sl.Defs.names(r), k) == c : Bool}) -> {Th.Names.has(Sl.Defs.names(Sp.Small.put(Some{x}, j, T, v, o, r)), k) == c : Bool}:
  match x:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == c : Bool}
      h
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == c : Bool}
      h

def and_right(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, h)

def js_put(m: Maybe<&2, Bool>, b: Bool, +j: Name(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Defs(), +a: Bool, +s: Small(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, +em: {Nm.Trie.get(Bool, j, s) == m : Maybe<&2, Bool>},
  ih: {Th.Names.has(Sl.Defs.names(r), k) == Bool.and(a, Y.Marks.has(k, s)) : Bool}) ->
  {Th.Names.has(Sl.Defs.names(Sp.Small.put(m, j, T, v, o, r)), k) == Bool.and(Bool.or(b, a), Y.Marks.has(k, s)) : Bool}:
  match m b:
    case None{} False{}:
      ih
    case None{} True{}:
      +hk : {Y.Marks.has(k, s) == False{} : Bool} = (%Np.name.eq(j, k, eb) : {Y.Marks.has(_, s) == False{} : Bool}; Equal.cong(Maybe<&2, Bool>, Bool, x => Maybe.is_some(&2, Bool, x), Nm.Trie.get(Bool, j, s), None{}, em))
      %Equal.sym(Bool, Y.Marks.has(k, s), False{}, hk) : {Th.Names.has(Sl.Defs.names(r), k) == _ : Bool}
      Equal.trans(Bool, Th.Names.has(Sl.Defs.names(r), k), Bool.and(a, Y.Marks.has(k, s)), False{}, ih, (%Equal.sym(Bool, Y.Marks.has(k, s), False{}, hk) : {Bool.and(a, _) == False{} : Bool}; Equal.sym(Bool, False{}, Bool.and(a, False{}), and_false(a))))
    case Some{+x} True{}:
      +hk : {Y.Marks.has(k, s) == True{} : Bool} = (%Np.name.eq(j, k, eb) : {Y.Marks.has(_, s) == True{} : Bool}; Equal.cong(Maybe<&2, Bool>, Bool, x => Maybe.is_some(&2, Bool, x), Nm.Trie.get(Bool, j, s), Some{x}, em))
      %Equal.sym(Bool, Y.Marks.has(k, s), True{}, hk) : {Th.Names.has(Sl.Defs.names(Sp.Small.put(Some{x}, j, T, v, o, r)), k) == _ : Bool}
      put_first(x, j, k, T, v, o, r, eb)
    case Some{+x} False{}:
      put_next(x, j, k, T, v, o, r, Bool.and(a, Y.Marks.has(k, s)), eb, ih)

def js_has(ds: Defs(), +s: Small(), +k: Name()) -> {Th.Names.has(Js(ds, s), k) == Bool.and(Th.Names.has(Sl.Defs.names(ds), k), Y.Marks.has(k, s)) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +T, +v, +o}, +r}:
      js_put(Nm.Trie.get(Bool, j, s), Sd.Name.is_eq(j, k), j, k, T, v, o, Sp.Small.defs(r, s), Th.Names.has(Sl.Defs.names(r), k), s, {==}, {==}, js_has(r, s, k))

# Its heads are heads of the book
# -------------------------------

# the small book has what a has, so ds has it at the names of the small book
def no_put(x: Bool, -k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -small: Defs(), h: Hd.Heads(Nil{}, Sp.Small.put(Some{x}, k, T, v, o, small))) -> Empty:
  match x:
    case True{}:
      h
    case False{}:
      h

def head_only(-k1: Name(), +k: Name(), -v1: Bk.Term, -v: Bk.Term, +ek: {k1 == k : Name()}, b: Hd.BodyOf<k1, v1, Bk.Term.Ref{k}>) -> Hd.BodyOf<k1, v1, v>:
  match b:
    case Hd.BodyOf.head{e}:
      Hd.BodyOf.head{e}
    case Hd.BodyOf.same{e}:
      Hd.BodyOf.head{(%Equal.sym(Name(), k1, k, ek) : {v1 == Bk.Term.Ref{_} : Bk.Term}; e)}

def heads_step(m: Maybe<&2, Bool>, a: Defs(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +small: Defs(), -kept: Defs(), h: Hd.Heads(a, Sp.Small.put(m, k, T, v, o, small)), go: @+a: Defs() -> Hd.Heads(a, small) -> Hd.Heads(a, kept)) ->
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

def marked_in(+ds0: Defs(), +s: Small(), +k: Name(), +h: {Th.Names.has(Sl.Defs.names(ds0), k) == True{} : Bool}) -> {Y.Marks.has(k, s) == Th.Names.has(Js(ds0, s), k) : Bool}:
  Equal.sym(Bool, Th.Names.has(Js(ds0, s), k), Y.Marks.has(k, s), (%h : {Th.Names.has(Js(ds0, s), k) == Bool.and(_, Y.Marks.has(k, s)) : Bool}; js_has(ds0, s, k)))

def heads_kept(ds: Defs(), +a: Defs(), +ds0: Defs(), +s: Small(), +hn: {Th.Names.within(Sl.Defs.names(ds), Sl.Defs.names(ds0)) == True{} : Bool}, h: Hd.Heads(a, Sp.Small.defs(ds, s))) -> Hd.Heads(a, D.Defs.keep(ds, Js(ds0, s))):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      %marked_in(ds0, s, k, K.and.l(Th.Names.has(Sl.Defs.names(ds0), k), Th.Names.within(Sl.Defs.names(r), Sl.Defs.names(ds0)), hn)) : Hd.Heads(a, D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(r, Js(ds0, s))))
      heads_step(Nm.Trie.get(Bool, k, s), a, k, T, v, o, Sp.Small.defs(r, s), D.Defs.keep(r, Js(ds0, s)), h,
        +a2 => h2 => heads_kept(r, a2, ds0, s, K.and.r(Th.Names.has(Sl.Defs.names(ds0), k), Th.Names.within(Sl.Defs.names(r), Sl.Defs.names(ds0)), hn), h2))

# The def is at one place
# -----------------------

def name_of(m: Maybe<&2, Bk.Def>) -> Name():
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

def one_named(+n: Name(), -c: Nat, +k: Name(), e: {n == k : Name()}, h: {Old.Defs.count.if(Sd.Name.is_eq(n, k), c) == 0n : Nat}) -> Empty:
  K.ff(Empty, Equal.cong(Nat, Bool, x => Nat.is_gt(x, 0n), 0n, 1n+c, Equal.trans(Nat, 0n, Old.Defs.count.if(Sd.Name.is_eq(n, k), c), 1n+c, Equal.sym(Nat, Old.Defs.count.if(Sd.Name.is_eq(n, k), c), 0n, h),
    (%e : {Old.Defs.count.if(Sd.Name.is_eq(n, _), c) == 1n+c : Nat}; %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Old.Defs.count.if(_, c) == 1n+c : Nat}; {==}))))

def count_none(b: Bool, -c: Nat, h: {Old.Defs.count.if(b, c) == 0n : Nat}) -> {c == 0n : Nat}:
  match b:
    case True{}:
      K.ff({c == 0n : Nat}, Equal.cong(Nat, Bool, x => Nat.is_gt(x, 0n), 0n, 1n+c, Equal.sym(Nat, 1n+c, 0n, h)))
    case False{}:
      h

def name_first(+n: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -d: Bk.Def, -k: Name(), at: {Some{Bk.Def{n, T, v, o}} == Some{d} : Maybe<&2, Bk.Def>}, nm: {L.Def.name(d) == k : Name()}) -> {n == k : Name()}:
  Equal.trans(Name(), n, L.Def.name(d), k, Equal.cong(Maybe<&2, Bk.Def>, Name(), m => name_of(m), Some{Bk.Def{n, T, v, o}}, Some{d}, at), nm)

def none_there(ds: Defs(), i: Nat, +k: Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, c: {Old.Defs.count(ds, k) == 0n : Nat}) -> Empty:
  match ds i:
    case Nil{} _:
      K.none.some(Bk.Def, Empty, d, at)
    case Con{Bk.Def{+n, T, v, o}, +r} 0n:
      one_named(n, Old.Defs.count(r, k), k, name_first(n, T, v, o, d, k, at, nm), c)
    case Con{Bk.Def{+n, T, v, o}, +r} 1n+p:
      none_there(r, p, k, d, nm, at, count_none(Sd.Name.is_eq(n, k), Old.Defs.count(r, k), c))

def less_one(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def index_step(b: Bool, +r: Defs(), +p: Nat, +k: Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Name()}, +at: {List.get(&2, Bk.Def, r, p) == Some{d} : Maybe<&2, Bk.Def>}, c: {Old.Defs.count.if(b, Old.Defs.count(r, k)) == 1n : Nat},
  go: {Old.Defs.count(r, k) == 1n : Nat} -> {Lv.Book.index(r, k) == Some{p} : Maybe<&2, Nat>}) -> {Lv.Book.index.if(b, Lv.Book.index(r, k)) == Some{1n+p} : Maybe<&2, Nat>}:
  match b:
    case True{}:
      Empty.absurd({Some{0n} == Some{1n+p} : Maybe<&2, Nat>}, none_there(r, p, k, d, nm, at, Equal.cong(Nat, Nat, x => less_one(x), 1n+Old.Defs.count(r, k), 1n, c)))
    case False{}:
      %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(r, k), Some{p}, go(c)) : {Lv.Book.index.if(False{}, _) == Some{1n+p} : Maybe<&2, Nat>}
      {==}

def once_index(ds: Defs(), i: Nat, +k: Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, c: {Old.Defs.count(ds, k) == 1n : Nat}) -> {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}:
  match ds i:
    case Nil{} i:
      K.none.some(Bk.Def, {None{} == Some{i} : Maybe<&2, Nat>}, d, at)
    case Con{Bk.Def{+n, T, v, o}, +r} 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%name_first(n, T, v, o, d, k, at, nm) : {Sd.Name.is_eq(n, _) == True{} : Bool}; Np.name.refl(n))) : {Lv.Book.index.if(_, Lv.Book.index(r, k)) == Some{0n} : Maybe<&2, Nat>}
      {==}
    case Con{Bk.Def{+n, T, v, o}, +r} 1n++p:
      index_step(Sd.Name.is_eq(n, k), r, p, k, d, nm, at, c, c2 => once_index(r, p, k, d, nm, at, c2))

# The 1 is known
# --------------

def kept_name(ds: Defs(), i: Nat, +ks: Names(), +k: Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, hk: {Th.Names.has(ks, k) == True{} : Bool}) -> {Pb.kept(ds, i, ks) == True{} : Bool}:
  match ds i:
    case Nil{} i:
      K.none.some(Bk.Def, {Pb.kept(Nil{}, i, ks) == True{} : Bool}, d, at)
    case Con{Bk.Def{+n, T, v, o}, _} 0n:
      %Equal.sym(Name(), n, k, name_first(n, T, v, o, d, k, at, nm)) : {Th.Names.has(ks, _) == True{} : Bool}
      hk
    case Con{_, r} 1n+p:
      kept_name(r, p, ks, k, d, nm, at, hk)

def same_name(-ds: Defs(), -j: Nat, -k2: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -d: Bk.Def, -k: Name(), a: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k2, T, v, o}} : Maybe<&2, Bk.Def>}, b: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, nm: {L.Def.name(d) == k : Name()}) -> {k2 == k : Name()}:
  Equal.trans(Name(), k2, L.Def.name(d), k, Equal.cong(Maybe<&2, Bk.Def>, Name(), m => name_of(m), Some{Bk.Def{k2, T, v, o}}, Some{d}, Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{k2, T, v, o}}, List.get(&2, Bk.Def, ds, j), Some{d}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, j), Some{Bk.Def{k2, T, v, o}}, a), b)), nm)

# whoever has the index j in a good book, has it as the first of its name
def good_index(-ds: Defs(), +j: Nat, +k: Name(), -d: Bk.Def, nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, g: I.Good<ds, j>) -> {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>}:
  match g:
    case I.Good{k2, T, v, o, at2, fi, _, _, _, _}:
      %same_name(ds, j, k2, T, v, o, d, k, at2, at, nm) : {Lv.Book.index(ds, _) == Some{j} : Maybe<&2, Nat>}
      fi

def some_nat(a: Nat, b: Nat, e: {Some{a} == Some{b} : Maybe<&2, Nat>}) -> {a == b : Nat}:
  Equal.cong(Maybe<&2, Nat>, Nat, m => nat_of(m), Some{a}, Some{b}, e)

def Index(ks: Names(), +k: Name()) -> Maybe<&2, Nat>:
  match ks:
    case Nil{}:
      None{}
    case Con{n, rest}:
      Lv.Book.index.if(Sd.Name.is_eq(n, k), Index(rest, k))

def heads_names(a: Defs(), b: Defs(), h: Hd.Heads(a, b)) -> {Sl.Defs.names(a) == Sl.Defs.names(b) : Names()}:
  match a b h:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{_, _} h:
      Empty.absurd({Nil{} == Sl.Defs.names(b) : Names()}, h)
    case Con{_, _} Nil{} h:
      Empty.absurd({Sl.Defs.names(a) == Nil{} : Names()}, h)
    case Con{Bk.Def{+k, _, _, _}, +r} Con{Bk.Def{k2, _, _, _}, +r2} Tuple{ek, Tuple{_, Tuple{_, h}}}:
      %ek : {Con{k, Sl.Defs.names(r)} == Con{_, Sl.Defs.names(r2)} : Names()}
      Equal.cong(Names(), Names(), x => Con{k, x}, Sl.Defs.names(r), Sl.Defs.names(r2), heads_names(r, r2, h))

def index_names(ds: Defs(), +k: Name()) -> {Lv.Book.index(ds, k) == Index(Sl.Defs.names(ds), k) : Maybe<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, _, _, _}, +r}:
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, m => Lv.Book.index.if(Sd.Name.is_eq(n, k), m), Lv.Book.index(r, k), Index(Sl.Defs.names(r), k), index_names(r, k))

def index_heads(+a: Defs(), +b: Defs(), +k: Name(), h: Hd.Heads(a, b), -m: Maybe<&2, Nat>, e: {Lv.Book.index(a, k) == m : Maybe<&2, Nat>}) -> {Lv.Book.index(b, k) == m : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, Lv.Book.index(b, k), Index(Sl.Defs.names(b), k), m, index_names(b, k),
    (%heads_names(a, b, h) : {Index(_, k) == m : Maybe<&2, Nat>}; %index_names(a, k) : {_ == m : Maybe<&2, Nat>}; e))

def keep_name_here(b: Bool, +n: Name(), +js: Names(), +k: Name(), +a: Defs(), eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: {Th.Names.has(js, n) == True{} : Bool}, h: {Bool.or(b, Th.Names.has(Sl.Defs.names(a), k)) == True{} : Bool},
  go: {Th.Names.has(Sl.Defs.names(a), k) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(n, k, eb) : {Th.Names.has(js, _) == True{} : Bool}
      hn
    case False{}:
      go(h)

def keep_name_step(b: Bool, +n: Name(), +js: Names(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +a: Defs(), eb: {Th.Names.has(js, n) == b : Bool}, h: {Th.Names.has(Sl.Defs.names(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, a)), k) == True{} : Bool},
  go: {Th.Names.has(Sl.Defs.names(a), k) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match b:
    case False{}:
      go(h)
    case True{}:
      keep_name_here(Sd.Name.is_eq(n, k), n, js, k, a, {==}, eb, h, go)

def keep_name(ds: Defs(), +js: Names(), +k: Name(), h: {Th.Names.has(Sl.Defs.names(D.Defs.keep(ds, js)), k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match ds:
    case Nil{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, h)
    case Con{Bk.Def{+n, T, v, o}, +r}:
      keep_name_step(Th.Names.has(js, n), n, js, k, T, v, o, D.Defs.keep(r, js), {==}, h, x => keep_name(r, js, k, x))

def places(+bs: Defs(), +j: Nat, +ks: Names(), +js: Names(), +ds: Defs(), +i: Nat, +k: Name(), -db: Bk.Def, -d: Bk.Def, +f: L.Found<bs, j>, +nb: {L.Def.name(db) == k : Name()}, +ab: {List.get(&2, Bk.Def, bs, j) == Some{db} : Maybe<&2, Bk.Def>}, +hk: {Th.Names.has(ks, k) == True{} : Bool},
  +nm: {L.Def.name(d) == k : Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, once: {Old.Defs.count(ds, k) == 1n : Nat}, +hj: {Th.Names.has(js, k) == True{} : Bool}, +hd: Hd.Heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js))) -> {Pb.rank(bs, j, ks) == Pb.rank(ds, i, js) : Nat}:
  +ka = kept_name(bs, j, ks, k, db, nb, ab, hk)
  +kd = kept_name(ds, i, js, k, d, nm, at, hj)
  some_nat(Pb.rank(bs, j, ks), Pb.rank(ds, i, js), Equal.trans(Maybe<&2, Nat>, Some{Pb.rank(bs, j, ks)}, Lv.Book.index(D.Defs.keep(ds, js), k), Some{Pb.rank(ds, i, js)},
    Equal.sym(Maybe<&2, Nat>, Lv.Book.index(D.Defs.keep(ds, js), k), Some{Pb.rank(bs, j, ks)}, index_heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), k, hd, Some{Pb.rank(bs, j, ks)},
      Pk.index_part(bs, j, ks, k, ka, hk, good_index(bs, j, k, db, nb, ab, La.found_fact(bs, j, f))))),
    Pk.index_part(ds, i, js, k, kd, hj, once_index(ds, i, k, d, nm, at, once))))

def names_there(ds: Defs(), i: Nat, +k: Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}) -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}:
  match ds i:
    case Nil{} _:
      K.none.some(Bk.Def, {False{} == True{} : Bool}, d, at)
    case Con{Bk.Def{+n, T, v, o}, +r} 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%name_first(n, T, v, o, d, k, at, nm) : {Sd.Name.is_eq(n, _) == True{} : Bool}; Np.name.refl(n))) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == True{} : Bool}
      {==}
    case Con{Bk.Def{+n, T, v, o}, +r} 1n+p:
      %Equal.sym(Bool, Th.Names.has(Sl.Defs.names(r), k), True{}, names_there(r, p, k, d, nm, at)) : {Bool.or(Sd.Name.is_eq(n, k), _) == True{} : Bool}
      K.or.t(Sd.Name.is_eq(n, k))

# the names of the small book are names of the other one, in its place
def js_name(+bs: Defs(), +j: Nat, +ks: Names(), +js: Names(), +ds: Defs(), +k: Name(), -db: Bk.Def, +nb: {L.Def.name(db) == k : Name()}, +ab: {List.get(&2, Bk.Def, bs, j) == Some{db} : Maybe<&2, Bk.Def>}, +hk: {Th.Names.has(ks, k) == True{} : Bool}, hd: Hd.Heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js))) -> {Th.Names.has(js, k) == True{} : Bool}:
  keep_name(ds, js, k, (%heads_names(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), hd) : {Th.Names.has(_, k) == True{} : Bool};
    names_there(D.Defs.keep(bs, ks), Pb.rank(bs, j, ks), k, db, nb, (%Pk.get_sub(bs, j, ks, kept_name(bs, j, ks, k, db, nb, ab, hk)) : {_ == Some{db} : Maybe<&2, Bk.Def>}; ab))))

# its def is one of the small book
def stood_marked(+ds: Defs(), +k: Name(), +s: Small(), x: Sp.Stood<ds, k, s>) -> {Y.Marks.has(k, s) == True{} : Bool}:
  match x:
    case Sp.Stood{+bs, +j, +ks, _, Sp.Def.At{db, +ab, +nb}, +hk, small, _, _}:
      +js = Js(ds, s)
      and_right(Th.Names.has(Sl.Defs.names(ds), k), Y.Marks.has(k, s), (%js_has(ds, s, k) : {_ == True{} : Bool}; js_name(bs, j, ks, js, ds, k, db, nb, ab, hk, heads_kept(ds, D.Defs.keep(bs, ks), ds, s, Pb.within_self(Sl.Defs.names(ds)), small))))

def stood_known(+ds: Defs(), +i: Nat, +k: Name(), -d: Bk.Def, +s: Small(), +nm: {L.Def.name(d) == k : Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, x: Sp.Stood<ds, k, s>) -> Sp.Known<ds, i>:
  match x:
    case Sp.Stood{+bs, +j, +ks, +f, Sp.Def.At{db, +ab, +nb}, +hk, small, +closed, +once}:
      +js = Js(ds, s)
      +hd = heads_kept(ds, D.Defs.keep(bs, ks), ds, s, Pb.within_self(Sl.Defs.names(ds)), small)
      +hj = js_name(bs, j, ks, js, ds, k, db, nb, ab, hk, hd)
      Sp.Known{bs, j, ks, js, f, kept_name(bs, j, ks, k, db, nb, ab, hk), kept_name(ds, i, js, k, d, nm, at, hj), places(bs, j, ks, js, ds, i, k, db, d, f, nb, ab, hk, nm, at, once, hj, hd), hd, closed}

# The ones of a book
# ------------------

def node_same(b: Bool, -j: Name(), -k: Name(), h: {Nm.Same.if(b, j, k) == True{} : Bool}) -> {Nm.Name.same(j, k) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.ff({Nm.Name.same(j, k) == True{} : Bool}, h)

def find_step(has: Bool, zero: Bool, +i: U32, +j: Name(), +v: Maybe<&2, O.One>, -lo: Unit -> Maybe<&2, O.One>, -hi: Unit -> Maybe<&2, O.One>, -ds: Defs(), +h: U32, +k: Name(), eh: {Nm.Node.has(i, j, h, k) == has : Bool}, o: Sp.One.Ok(ds, j, v), l: Sp.One.Ok(ds, k, lo(Unit{})), r: Sp.One.Ok(ds, k, hi(Unit{}))) ->
  Sp.One.Ok(ds, k, Nm.Find.if(O.One, has, zero, v, lo, hi)):
  match has zero:
    case True{} _:
      %Np.same.eq(j, k, node_same(U32.is_eq(i, h), j, k, eh)) : Sp.One.Ok(ds, _, v)
      o
    case False{} True{}:
      l
    case False{} False{}:
      r

def find_ok(ones: Nm.Trie<O.One>, -ds: Defs(), +b: U32, +h: U32, +k: Name(), ok: Sp.Ones.Ok(ds, ones)) -> Sp.One.Ok(ds, k, Nm.Trie.find(O.One, ones, b, h, k)):
  match ones ok:
    case Nm.Trie.empty{} _:
      Unit{}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi} Sp.And{o, Sp.And{l, r}}:
      find_step(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, v, u => Nm.Trie.find(O.One, lo, U32.shr(b), h, k), u => Nm.Trie.find(O.One, hi, U32.shr(b), h, k), ds, h, k, {==}, o, find_ok(lo, ds, U32.shr(b), h, k, l), find_ok(hi, ds, U32.shr(b), h, k, r))

def get_ok(+ones: Nm.Trie<O.One>, -ds: Defs(), +k: Name(), ok: Sp.Ones.Ok(ds, ones)) -> Sp.One.Ok(ds, k, Nm.Trie.get(O.One, k, ones)):
  Np.to.get(O.One, m => Sp.One.Ok(ds, k, m), k, ones, find_ok(ones, ds, Nm.Name.hash(k), Nm.Name.hash(k), k, ok))

def one_known(m: Maybe<&2, O.One>, +ds: Defs(), +i: Nat, +k: Name(), -d: Bk.Def, nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: {O.One.stands(m) == True{} : Bool}, x: Sp.One.Ok(ds, k, m)) -> Sp.Known<ds, i>:
  match m:
    case None{}:
      K.ff(Sp.Known<ds, i>, h)
    case Some{O.One{+s, _, False{}}}:
      K.ff(Sp.Known<ds, i>, h)
    case Some{O.One{+s, _, True{}}}:
      stood_known(ds, i, k, d, s, nm, at, x)

# a name with a 1 that stands is known
def known_of(+ds: Defs(), +ones: Nm.Trie<O.One>, +k: Name(), +i: Nat, -d: Bk.Def, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, name: {L.Def.name(d) == k : Name()}, h: {O.Ones.has(ones, k) == True{} : Bool}, ok: Sp.Ones.Ok(ds, ones)) -> Sp.Known<ds, i>:
  one_known(Nm.Trie.get(O.One, k, ones), ds, i, k, d, name, at, h, get_ok(ones, ds, k, ok))
