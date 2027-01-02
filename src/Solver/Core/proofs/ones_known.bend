import Base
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
import ../../../Shared/proofs/split.bend as By
import ./eval_u32.bend as Ev
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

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

def put_next(x: Bool, +j: Name(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Defs(), -c: Bool, +eb: {Sd.Name.is_eq(j, k) == False{} : Bool}, h: {Th.Names.has(Sl.Defs.names(r), k) == c : Bool}) -> {Th.Names.has(Sl.Defs.names(Sp.Small.put(Some{x}, j, T, v, o, r)), k) == c : Bool}:
  match x:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == c : Bool}
      h
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), x, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == c : Bool}
      h

def put_first(x: Bool, +j: Name(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Defs(), +eb: {Sd.Name.is_eq(j, k) == True{} : Bool}) -> {Th.Names.has(Sl.Defs.names(Sp.Small.put(Some{x}, j, T, v, o, r)), k) == True{} : Bool}:
  match x:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), x, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == x : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == True{} : Bool}
      {==}

def and_false(b: Bool) -> {False{} == Bool.and(b, False{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def js_put(m: Maybe<&2, Bool>, b: Bool, +j: Name(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Defs(), +a: Bool, +s: Small(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, +em: {Nm.Trie.get(Bool, j, s) == m : Maybe<&2, Bool>},
  ih: {Th.Names.has(Sl.Defs.names(r), k) == Bool.and(a, Y.Marks.has(k, s)) : Bool}) ->
  {Th.Names.has(Sl.Defs.names(Sp.Small.put(m, j, T, v, o, r)), k) == Bool.and(Bool.or(b, a), Y.Marks.has(k, s)) : Bool}:
  match m b:
    case None{} False{}:
      ih
    case None{} True{}:
      +hk : {Y.Marks.has(k, s) == False{} : Bool} = (%Np.name.eq(j, k, eb) : {Y.Marks.has(_, s) == False{} : Bool}; Equal.cong(Maybe<&2, Bool>, Bool, x => Maybe.is_some(&2, Bool, x), Nm.Trie.get(Bool, j, s), m, em))
      %Equal.sym(Bool, Y.Marks.has(k, s), False{}, hk) : {Th.Names.has(Sl.Defs.names(r), k) == _ : Bool}
      Equal.trans(Bool, Th.Names.has(Sl.Defs.names(r), k), Bool.and(a, Y.Marks.has(k, s)), False{}, ih, (%Equal.sym(Bool, Y.Marks.has(k, s), False{}, hk) : {Bool.and(a, _) == False{} : Bool}; Equal.sym(Bool, False{}, Bool.and(a, False{}), and_false(a))))
    case Some{+x} True{}:
      +hk : {Y.Marks.has(k, s) == b : Bool} = (%Np.name.eq(j, k, eb) : {Y.Marks.has(_, s) == b : Bool}; Equal.cong(Maybe<&2, Bool>, Bool, x => Maybe.is_some(&2, Bool, x), Nm.Trie.get(Bool, j, s), Some{x}, em))
      %Equal.sym(Bool, Y.Marks.has(k, s), b, hk) : {Th.Names.has(Sl.Defs.names(Sp.Small.put(Some{x}, j, T, v, o, r)), k) == _ : Bool}
      put_first(x, j, k, T, v, o, r, eb)
    case Some{+x} False{}:
      put_next(x, j, k, T, v, o, r, Bool.and(a, Y.Marks.has(k, s)), eb, ih)

def js_has(ds: Defs(), +s: Small(), +k: Name()) -> {Th.Names.has(Js(ds, s), k) == Bool.and(Th.Names.has(Sl.Defs.names(ds), k), Y.Marks.has(k, s)) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +T, +v, +o}, +r}:
      js_put(Nm.Trie.get(Bool, j, s), Sd.Name.is_eq(j, k), j, k, T, v, o, Sp.Small.defs(r, s), Th.Names.has(Sl.Defs.names(r), k), s, {==}, {==}, js_has(r, s, k))

def head_only(-k1: Name(), +k: Name(), -v1: Bk.Term, -v: Bk.Term, +ek: {k1 == k : Name()}, b: Hd.BodyOf<k1, v1, Bk.Term.Ref{k}>) -> Hd.BodyOf<k1, v1, v>:
  match b:
    case Hd.BodyOf.head{_}:
      b
    case Hd.BodyOf.same{e}:
      Hd.BodyOf.head{(%Equal.sym(Name(), k1, k, ek) : {v1 == Bk.Term.Ref{_} : Bk.Term}; e)}

# Its heads are heads of the book
# -------------------------------

# the small book has what a has, so ds has it at the names of the small book
def no_put(x: Bool, -k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -small: Defs(), h: Hd.Heads(Nil{}, Sp.Small.put(Some{x}, k, T, v, o, small))) -> Empty:
  match x:
    case True{}:
      h
    case False{}:
      h

def heads_step(m: Maybe<&2, Bool>, a: Defs(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +small: Defs(), -kept: Defs(), h: Hd.Heads(a, Sp.Small.put(m, k, T, v, o, small)), go: @+a: Defs() -> Hd.Heads(a, small) -> Hd.Heads(a, kept)) ->
  Hd.Heads(a, D.Defs.keep.if(Maybe.is_some(&2, Bool, m), Bk.Def{k, T, v, o}, kept)):
  match m a h:
    case None{} +a h:
      go(a, h)
    case Some{x} Nil{} h:
      Empty.absurd(Hd.Heads(a, Con{Bk.Def{k, T, v, o}, kept}), no_put(x, k, T, v, o, small, h))
    case Some{True{}} Con{Bk.Def{_, T1, _, _}, +r} Tuple{ek, Tuple{eT, Tuple{b, h}}}:
      (ek, (eT, (b, go(r, h))))
    case Some{False{}} Con{Bk.Def{+k1, T1, +v1, _}, +r} Tuple{+ek, Tuple{eT, Tuple{b, h}}}:
      (ek, (eT, (head_only(k1, k, v1, v, ek, b), go(r, h))))

def heads_kept(ds: Defs(), +a: Defs(), +ds0: Defs(), +s: Small(), +hn: {Th.Names.within(Sl.Defs.names(ds), Sl.Defs.names(ds0)) == True{} : Bool}, h: Hd.Heads(a, Sp.Small.defs(ds, s))) -> Hd.Heads(a, D.Defs.keep(ds, Js(ds0, s))):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      %Equal.sym(Bool, Th.Names.has(Js(ds0, s), k), Y.Marks.has(k, s), (%K.and.l(Th.Names.has(Sl.Defs.names(ds0), k), Th.Names.within(Sl.Defs.names(r), Sl.Defs.names(ds0)), hn) : {Th.Names.has(Js(ds0, s), k) == Bool.and(_, Y.Marks.has(k, s)) : Bool}; js_has(ds0, s, k))) : Hd.Heads(a, D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(r, Js(ds0, s))))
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

def one_named(+n: Name(), -c: Nat, +k: Name(), e: {n == k : Name()}, h: {Sl.Defs.count.if(Sd.Name.is_eq(n, k), c) == 0n : Nat}) -> Empty:
  K.ff(Empty, Equal.cong(Nat, Bool, x => Nat.is_gt(x, 0n), 0n, 1n+c, (%h : {_ == 1n+c : Nat}; (%e : {Sl.Defs.count.if(Sd.Name.is_eq(n, _), c) == 1n+c : Nat}; %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Sl.Defs.count.if(_, c) == 1n+c : Nat}; {==}))))

def count_none(b: Bool, -c: Nat, h: {Sl.Defs.count.if(b, c) == 0n : Nat}) -> {c == 0n : Nat}:
  match b:
    case True{}:
      K.ff({c == 0n : Nat}, Equal.cong(Nat, Bool, x => Nat.is_gt(x, 0n), 0n, 1n+c, Equal.sym(Nat, 1n+c, 0n, h)))
    case False{}:
      h

def name_first(+n: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -d: Bk.Def, -k: Name(), at: {Some{Bk.Def{n, T, v, o}} == Some{d} : Maybe<&2, Bk.Def>}, nm: {L.Def.name(d) == k : Name()}) -> {n == k : Name()}:
  Equal.trans(Name(), n, L.Def.name(d), k, Equal.cong(Maybe<&2, Bk.Def>, Name(), m => name_of(m), Some{Bk.Def{n, T, v, o}}, Some{d}, at), nm)

def none_there(ds: Defs(), i: Nat, +k: Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, c: {Sl.Defs.count(ds, k) == 0n : Nat}) -> Empty:
  match ds i:
    case Nil{} _:
      K.none.some(Bk.Def, Empty, d, at)
    case Con{Bk.Def{+n, T, v, o}, +r} 0n:
      one_named(n, Sl.Defs.count(r, k), k, name_first(n, T, v, o, d, k, at, nm), c)
    case Con{Bk.Def{+n, T, _, _}, +r} 1n+p:
      none_there(r, p, k, d, nm, at, count_none(Sd.Name.is_eq(n, k), Sl.Defs.count(r, k), c))

def once_index(ds: Defs(), i: Nat, +k: Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, c: {Sl.Defs.count(ds, k) == 1n : Nat}) -> {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}:
  match ds i:
    case Nil{} i:
      K.none.some(Bk.Def, {None{} == Some{i} : Maybe<&2, Nat>}, d, at)
    case Con{Bk.Def{+n, T, v, o}, +r} 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%name_first(n, T, v, o, d, k, at, nm) : K.Yes(Sd.Name.is_eq(n, _)); Np.name.refl(n))) : {Lv.Book.index.if(_, Lv.Book.index(r, k)) == Some{0n} : Maybe<&2, Nat>}
      {==}
    case Con{Bk.Def{+n, T, _, _}, +r} 1n++p:
      By.bool(Sd.Name.is_eq(n, k), b => @c3: {Te.if.count(b, r, k) == 1n : Nat} -> {Lv.Book.index.if(b, Lv.Book.index(r, k)) == Some{1n+p} : Maybe<&2, Nat>}, c3 => Empty.absurd({Some{0n} == Some{1n+p} : Maybe<&2, Nat>}, none_there(r, p, k, d, nm, at, (%c3 : {K.pred(1n+Sl.Defs.count(r, k)) == K.pred(_) : Nat}; {==}))), c3 => (%Equal.sym(Maybe<&2, Nat>, Lv.Book.index(r, k), Some{p}, once_index(r, p, k, d, nm, at, c3)) : {Lv.Book.index.if(False{}, _) == Some{1n+p} : Maybe<&2, Nat>}; {==}))(c)

# The 1 is known
# --------------

def kept_name(ds: Defs(), i: Nat, +ks: Names(), +k: Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, hk: {Th.Names.has(ks, k) == True{} : Bool}) -> {Pb.kept(ds, i, ks) == True{} : Bool}:
  match ds i:
    case Nil{} i:
      K.none.some(Bk.Def, {Pb.kept(ds, i, ks) == True{} : Bool}, d, at)
    case Con{Bk.Def{+n, T, v, o}, _} 0n:
      %Equal.sym(Name(), n, k, name_first(n, T, v, o, d, k, at, nm)) : {Th.Names.has(ks, _) == True{} : Bool}
      hk
    case Con{_, r} 1n+p:
      kept_name(r, p, ks, k, d, nm, at, hk)

def some_nat(a: Nat, b: Nat, e: {Some{a} == Some{b} : Maybe<&2, Nat>}) -> {a == b : Nat}:
  Equal.cong(Maybe<&2, Nat>, Nat, m => By.maybe(Nat, m, m2 => Nat, 0n, n => n), Some{a}, Some{b}, e)

# the def at the index of a name has the name
def index_name(ds: Defs(), +r: Nat, +k: Name(), -d: Bk.Def, +at: {List.get(&2, Bk.Def, ds, r) == Some{d} : Maybe<&2, Bk.Def>}, +ix: {Lv.Book.index(ds, k) == Some{r} : Maybe<&2, Nat>}) -> {L.Def.name(d) == k : Name()}:
  match ds:
    case Nil{}:
      K.none.some(Nat, {L.Def.name(d) == k : Name()}, r, ix)
    case Con{Bk.Def{+n, T, v, o}, +rest}:
      {\{True: eb2 => _ => em2 => ix2 => (%Equal.cong(Maybe<&2, Bk.Def>, Name(), x2 => name_of(x2), Some{Bk.Def{n, T, v, o}}, Some{d}, (%Equal.sym(Nat, 0n, r, some_nat(0n, r, ix2)) : {List.get(&2, Bk.Def, Con{Bk.Def{n, T, v, o}, rest}, _) == Some{d} : Maybe<&2, Bk.Def>}; at)) : {_ == k : Name()}; Np.name.eq(n, k, eb2)); \{False: eb2 => \{Some: +p2 => em2 => ix2 => index_name(rest, p2, k, d, (%Equal.sym(Nat, 1n+p2, r, some_nat(1n+p2, r, ix2)) : {List.get(&2, Bk.Def, Con{Bk.Def{n, T, v, o}, rest}, _) == Some{d} : Maybe<&2, Bk.Def>}; at), em2); \{None: em2 => ix2 => K.none.some(Nat, {L.Def.name(d) == k : Name()}, r, ix2); \{}}}; \{}}} : @b2: Bool -> @eb2: {Sd.Name.is_eq(n, k) == b2 : Bool} -> @m2: Maybe<&2, Nat> -> @em2: {Lv.Book.index(rest, k) == m2 : Maybe<&2, Nat>} -> @+ix2: {Lv.Book.index.if(b2, m2) == Some{r} : Maybe<&2, Nat>} -> {L.Def.name(d) == k : Name()}}(Sd.Name.is_eq(n, k), {==}, Lv.Book.index(rest, k), {==}, ix)

# whoever has the index j in a good book, has it as the first of its name
def good_index(-ds: Defs(), +j: Nat, +k: Name(), -d: Bk.Def, nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, g: I.Good<ds, j>) -> {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>}:
  match g:
    case I.Good{k2, T, v, o, at2, fi, _, _, _, _}:
      %Equal.trans(Name(), k2, L.Def.name(d), k, (%at : {name_of(Some{Bk.Def{k2, T, v, o}}) == name_of(_) : Name()}; %Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, j), Some{Bk.Def{k2, T, v, o}}, at2) : {name_of(Some{Bk.Def{k2, T, v, o}}) == name_of(_) : Name()}; {==}), nm) : {Lv.Book.index(ds, _) == Some{j} : Maybe<&2, Nat>}
      fi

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
      Empty.absurd({a == Sl.Defs.names(b) : Names()}, h)
    case Con{_, _} Nil{} h:
      Empty.absurd({Sl.Defs.names(a) == b : Names()}, h)
    case Con{Bk.Def{+k, _, _, _}, +r} Con{Bk.Def{_, _, _, _}, +r2} Tuple{ek, Tuple{_, Tuple{_, h}}}:
      %ek : {Con{k, Sl.Defs.names(r)} == Con{_, Sl.Defs.names(r2)} : Names()}
      Equal.cong(Names(), Names(), x => Con{k, x}, Sl.Defs.names(r), Sl.Defs.names(r2), heads_names(r, r2, h))

def index_names(ds: Defs(), +k: Name()) -> {Lv.Book.index(ds, k) == Index(Sl.Defs.names(ds), k) : Maybe<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, _, _, _}, +r}:
      %index_names(r, k) : {Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(r, k)) == Lv.Book.index.if(Sd.Name.is_eq(n, k), _) : Maybe<&2, Nat>}
      {==}

def index_heads(+a: Defs(), +b: Defs(), +k: Name(), h: Hd.Heads(a, b), -m: Maybe<&2, Nat>, e: {Lv.Book.index(a, k) == m : Maybe<&2, Nat>}) -> {Lv.Book.index(b, k) == m : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, Lv.Book.index(b, k), Index(Sl.Defs.names(b), k), m, index_names(b, k),
    (%heads_names(a, b, h) : {Index(_, k) == m : Maybe<&2, Nat>}; %index_names(a, k) : {_ == m : Maybe<&2, Nat>}; e))

def keep_name_here(b: Bool, +n: Name(), +js: Names(), +k: Name(), +a: Defs(), eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: {Th.Names.has(js, n) == True{} : Bool}, h: {Bool.or(b, Th.Names.has(Sl.Defs.names(a), k)) == True{} : Bool},
  go: {Th.Names.has(Sl.Defs.names(a), k) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(n, k, eb) : {Th.Names.has(js, _) == b : Bool}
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

def names_there(ds: Defs(), i: Nat, +k: Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}) -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}:
  match ds i:
    case Nil{} _:
      K.none.some(Bk.Def, {False{} == True{} : Bool}, d, at)
    case Con{Bk.Def{+n, T, v, o}, +r} 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%name_first(n, T, v, o, d, k, at, nm) : {Sd.Name.is_eq(n, _) == True{} : Bool}; Np.name.refl(n))) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), k)) == True{} : Bool}
      {==}
    case Con{Bk.Def{+n, T, _, _}, +r} 1n+p:
      %Equal.sym(Bool, Th.Names.has(Sl.Defs.names(r), k), True{}, names_there(r, p, k, d, nm, at)) : {Bool.or(Sd.Name.is_eq(n, k), _) == True{} : Bool}
      K.or.t(Sd.Name.is_eq(n, k))

# the names of the small book are names of the other one, in its place
def js_name(+bs: Defs(), +j: Nat, +ks: Names(), +js: Names(), +ds: Defs(), +k: Name(), -db: Bk.Def, +nb: {L.Def.name(db) == k : Name()}, +ab: {List.get(&2, Bk.Def, bs, j) == Some{db} : Maybe<&2, Bk.Def>}, +hk: {Th.Names.has(ks, k) == True{} : Bool}, hd: Hd.Heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js))) -> {Th.Names.has(js, k) == True{} : Bool}:
  keep_name(ds, js, k, (%heads_names(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), hd) : {Th.Names.has(_, k) == True{} : Bool};
    names_there(D.Defs.keep(bs, ks), Pb.rank(bs, j, ks), k, db, nb, (%Pk.get_sub(bs, j, ks, kept_name(bs, j, ks, k, db, nb, ab, hk)) : {_ == Some{db} : Maybe<&2, Bk.Def>}; ab))))

def and_right(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, h)

# its def is one of the small book
def stood_marked(+ds: Defs(), +k: Name(), +s: Small(), x: Sp.Stood<ds, k, s>) -> {Y.Marks.has(k, s) == True{} : Bool}:
  match x:
    case Sp.Stood{+bs, +j, +ks, _, Sp.Def.At{db, +ab, +nb}, +hk, small, _, _, _}:
      +js = Js(ds, s)
      and_right(Th.Names.has(Sl.Defs.names(ds), k), Y.Marks.has(k, s), (%js_has(ds, s, k) : {_ == True{} : Bool}; js_name(bs, j, ks, js, ds, k, db, nb, ab, hk, heads_kept(ds, D.Defs.keep(bs, ks), ds, s, Pb.within_self(Sl.Defs.names(ds)), small))))

# It rests on no opaque body
# --------------------------

def sealed_names(ds: Defs()) -> {Sl.Defs.names(Se.Sealed(ds)) == Sl.Defs.names(ds) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, T, _, True{}}, +r}:
      %sealed_names(r) : {Con{k, Sl.Defs.names(Se.Sealed(r))} == Con{k, _} : Names()}
      {==}
    case Con{Bk.Def{+k, T, _, False{}}, +r}:
      %sealed_names(r) : {Con{k, Sl.Defs.names(Se.Sealed(r))} == Con{k, _} : Names()}
      {==}

def SealBody(o: Bool, k: Name(), v: Bk.Term) -> Bk.Term:
  match o:
    case True{}:
      Bk.Term.Ref{k}
    case False{}:
      v

def small_sealed_put(m: Maybe<&2, Bool>, o: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +a: Defs(), +b: Defs(), ih: {Se.Sealed(a) == b : Defs()}) ->
  {Se.Sealed(Sp.Small.put(m, k, T, v, o, a)) == Sp.Small.put(m, k, T, SealBody(o, k, v), o, b) : Defs()}:
  match m o:
    case None{} _:
      ih
    case Some{True{}} True{}:
      Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, Bk.Term.Ref{k}, o}, x}, Se.Sealed(a), b, ih)
    case Some{True{}} False{}:
      Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, v, o}, x}, Se.Sealed(a), b, ih)
    case Some{False{}} _:
      Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, x}, Se.Sealed(a), b, ih)

# the heads of the small book are the same in the sealed one
def small_sealed(ds: Defs(), +s: Small()) -> {Se.Sealed(Sp.Small.defs(ds, s)) == Sp.Small.defs(Se.Sealed(ds), s) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, True{}}, +r}:
      small_sealed_put(Nm.Trie.get(Bool, k, s), True{}, k, T, v, Sp.Small.defs(r, s), Sp.Small.defs(Se.Sealed(r), s), small_sealed(r, s))
    case Con{Bk.Def{+k, +T, +v, False{}}, +r}:
      small_sealed_put(Nm.Trie.get(Bool, k, s), False{}, k, T, v, Sp.Small.defs(r, s), Sp.Small.defs(Se.Sealed(r), s), small_sealed(r, s))

def sealed_kept(+ds: Defs(), +a: Defs(), +s: Small(), h: Hd.Heads(a, Se.Sealed(Sp.Small.defs(ds, s)))) -> Hd.Heads(a, Se.Sealed(D.Defs.keep(ds, Js(ds, s)))):
  %Equal.sym(Defs(), Se.Sealed(D.Defs.keep(ds, Js(ds, s))), D.Defs.keep(Se.Sealed(ds), Js(ds, s)), Se.seal_keep(ds, Js(ds, s))) : Hd.Heads(a, _)
  heads_kept(Se.Sealed(ds), a, ds, s, (%Equal.sym(Names(), Sl.Defs.names(Se.Sealed(ds)), Sl.Defs.names(ds), sealed_names(ds)) : K.Yes(Th.Names.within(_, Sl.Defs.names(ds))); Pb.within_self(Sl.Defs.names(ds))),
    (%small_sealed(ds, s) : Hd.Heads(a, _); h))

# a def with a head has no 1
# --------------------------

def Def.body(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, _, v, _}:
      v

def head_at(ds: Defs(), r: Nat, -d: Bk.Def, +k: Name(), +s: Small(), +ek: {Nm.Trie.get(Bool, k, s) == Some{False{}} : Maybe<&2, Bool>}, +nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, Sp.Small.defs(ds, s), r) == Some{d} : Maybe<&2, Bk.Def>}) -> {Def.body(d) == Bk.Term.Ref{k} : Bk.Term}:
  match ds:
    case Nil{}:
      K.none.some(Bk.Def, {Def.body(d) == Bk.Term.Ref{k} : Bk.Term}, d, at)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      {\{None: r2 => em2 => at3 => go2 => go2(r2, at3); \{Some: \{True: \{Zero: em2 => at3 => go2 => (+en = name_first(n, T, v, o, d, k, at3, nm); K.ft({Def.body(d) == Bk.Term.Ref{k} : Bk.Term}, (%Equal.trans(Maybe<&2, Bool>, Some{True{}}, Nm.Trie.get(Bool, n, s), Some{False{}}, Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, s), Some{True{}}, em2), (%Equal.sym(Name(), n, k, en) : {Nm.Trie.get(Bool, _, s) == Some{False{}} : Maybe<&2, Bool>}; ek)) : {Sd.Maybe.holds(Some{True{}}) == Sd.Maybe.holds(_) : Bool}; {==}))); \{Succ: p => em2 => at3 => go2 => go2(p, at3); \{}}}; \{False: \{Zero: em2 => at3 => go2 => (+at2 = at3; %at2 : {Def.body(By.maybe(Bk.Def, _, m2 => Bk.Def, d, x2 => x2)) == Bk.Term.Ref{k} : Bk.Term}; Equal.cong(Name(), Bk.Term, x => Bk.Term.Ref{x}, n, k, name_first(n, T, Bk.Term.Ref{n}, True{}, d, k, at2, nm))); \{Succ: p => em2 => at3 => go2 => go2(p, at3); \{}}}; \{}}}; \{}}} : @m3: Maybe<&2, Bool> -> @r3: Nat -> @+em2: {Nm.Trie.get(Bool, n, s) == m3 : Maybe<&2, Bool>} -> @at3: {List.get(&2, Bk.Def, Sp.Small.put(m3, n, T, v, o, Sp.Small.defs(rest, s)), r3) == Some{d} : Maybe<&2, Bk.Def>} -> @go2: (@r3: Nat -> {List.get(&2, Bk.Def, Sp.Small.defs(rest, s), r3) == Some{d} : Maybe<&2, Bk.Def>} -> {Def.body(d) == Bk.Term.Ref{k} : Bk.Term}) -> {Def.body(d) == Bk.Term.Ref{k} : Bk.Term}}(Nm.Trie.get(Bool, n, s), r, {==}, at, r => a => head_at(rest, r, d, k, s, ek, nm, a))

def head_not(-G: Type, +ds: Defs(), +r: Nat, +k: Name(), +s: Small(), +ek: {Nm.Trie.get(Bool, k, s) == Some{False{}} : Maybe<&2, Bool>}, +ix: {Lv.Book.index(Sp.Small.defs(ds, s), k) == Some{r} : Maybe<&2, Nat>}, g: I.Good<Sp.Small.defs(ds, s), r>) -> G:
  match g:
    case I.Good{n, +T, +v, +o, +at, _, _, _, _, lv}:
      +nm : {n == k : Name()} = index_name(Sp.Small.defs(ds, s), r, k, Bk.Def{n, T, v, o}, at, ix)
      K.ff(G, (%He.head_dead(Sp.Small.defs(ds, s), r, k, ix) : {_ == True{} : Bool}; (%head_at(ds, r, Bk.Def{n, T, v, o}, k, s, ek, nm, at) : K.Yes(Lv.Def.is_live(Sp.Small.defs(ds, s), r, _)); lv)))

# the def is opaque in the book
# -----------------------------

def is_mine(b: Bool, c: Bool, h: K.Yes(Bool.and(Bool.or(b, False{}), c))) -> K.Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def opaque_small(ds: Defs(), +k: Name(), +s: Small(), +ek: {Nm.Trie.get(Bool, k, s) == Some{True{}} : Maybe<&2, Bool>}, h: K.Yes(Sl.Defs.is_opaque(Sp.Small.defs(ds, s), k))) -> K.Yes(Sl.Defs.is_opaque(ds, k)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +t4 = Sl.Defs.is_opaque(Sp.Small.defs(rest, s), k)
      -t3 = Sl.Defs.is_opaque(rest, k)
      +t2 = Th.Names.has([k], n)
      -t1 = K.Yes(Bool.or(Bool.and(t2, o), t3))
      {\{None: em2 => h2 => Bo.or.r(Bool.and(t2, o), t3, opaque_small(rest, k, s, ek, h2)); \{Some: \{True: em2 => h2 => K.or_map(Bool.and(t2, o), t4, t3, h2, x => opaque_small(rest, k, s, ek, x)); \{False: em2 => h2 => Ev.or_of(Bool.and(t2, True{}), t4, t1, h2, a => K.ff(t1, (%Equal.trans(Maybe<&2, Bool>, Some{False{}}, Nm.Trie.get(Bool, n, s), Some{True{}}, Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, s), Some{False{}}, em2), (%Np.name.eq(k, n, is_mine(Sd.Name.is_eq(k, n), True{}, a)) : {Nm.Trie.get(Bool, _, s) == Some{True{}} : Maybe<&2, Bool>}; ek)) : {Sd.Maybe.holds(Some{False{}}) == Sd.Maybe.holds(_) : Bool}; {==})), b => Bo.or.r(Bool.and(t2, o), t3, opaque_small(rest, k, s, ek, b))); \{}}}; \{}}} : @m2: Maybe<&2, Bool> -> @em2: {Nm.Trie.get(Bool, n, s) == m2 : Maybe<&2, Bool>} -> @h2: K.Yes(Sl.Defs.is_opaque(Sp.Small.put(m2, n, T, v, o, Sp.Small.defs(rest, s)), k)) -> t1}(Nm.Trie.get(Bool, n, s), {==}, h)

def none_opaque(ds: Defs(), +k: Name(), c: {Sl.Defs.count(ds, k) == 0n : Nat}, h: K.Yes(Sl.Defs.is_opaque(ds, k))) -> Empty:
  match ds:
    case Nil{}:
      K.ff(Empty, h)
    case Con{Bk.Def{+n, +T, _, +o}, +rest}:
      +c = c
      Ev.or_of(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k), Empty, h,
        a => one_named(n, Sl.Defs.count(rest, k), k, Equal.sym(Name(), k, n, Np.name.eq(k, n, is_mine(Sd.Name.is_eq(k, n), o, a))), c),
        b => none_opaque(rest, k, count_none(Sd.Name.is_eq(n, k), Sl.Defs.count(rest, k), c), b))

def flag_later(b: Bool, +rest: Defs(), +p: Nat, +k: Name(), -d: Bk.Def, +n: Name(), +o: Bool, +eb: {Sd.Name.is_eq(n, k) == b : Bool}, +nm: {L.Def.name(d) == k : Name()}, +at: {List.get(&2, Bk.Def, rest, p) == Some{d} : Maybe<&2, Bk.Def>}, c: {Te.if.count(b, rest, k) == 1n : Nat},
  h: K.Yes(Bool.or(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(rest, k))), go: {Sl.Defs.count(rest, k) == 1n : Nat} -> K.Yes(Sl.Defs.is_opaque(rest, k)) -> K.Yes(Se.Def.flag(rest, p))) -> K.Yes(Se.Def.flag(rest, p)):
  match b:
    case True{}:
      Empty.absurd(K.Yes(Se.Def.flag(rest, p)), none_there(rest, p, k, d, nm, at, (%c : {K.pred(1n+Sl.Defs.count(rest, k)) == K.pred(_) : Nat}; {==})))
    case False{}:
      +t1 = Sl.Defs.is_opaque(rest, k)
      go(c, Ev.or_of(Bool.and(Th.Names.has([k], n), o), t1, K.Yes(t1), h,
        a => K.ft(K.Yes(t1), (%eb : {True{} == _ : Bool}; Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%Np.name.eq(k, n, is_mine(Sd.Name.is_eq(k, n), o, a)) : K.Yes(Sd.Name.is_eq(_, k)); Np.name.refl(k))))),
        b => b))

# the only def of the name is the opaque one
def flag_once(ds: Defs(), i: Nat, +k: Name(), -d: Bk.Def, +nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, c: {Sl.Defs.count(ds, k) == 1n : Nat}, h: K.Yes(Sl.Defs.is_opaque(ds, k))) -> K.Yes(Se.Def.flag(ds, i)):
  match ds i:
    case Nil{} i:
      K.none.some(Bk.Def, K.Yes(Se.Def.flag(ds, i)), d, at)
    case Con{Bk.Def{+n, T, v, +o}, +r} 0n:
      +eb : K.Yes(Sd.Name.is_eq(n, k)) = (%Equal.sym(Name(), n, k, name_first(n, T, v, o, d, k, at, nm)) : K.Yes(Sd.Name.is_eq(_, k)); Np.name.refl(k))
      Ev.or_of(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(r, k), K.Yes(o), h, a => K.and.r(Th.Names.has([k], n), o, a), b => Empty.absurd(K.Yes(o), none_opaque(r, k, Equal.cong(Nat, Nat, x => K.pred(x), 1n+Sl.Defs.count(r, k), 1n, (%eb : {Sl.Defs.count.if(_, Sl.Defs.count(r, k)) == 1n : Nat}; c)), b)))
    case Con{Bk.Def{+n, T, _, +o}, +r} 1n++p:
      +at = at
      flag_later(Sd.Name.is_eq(n, k), r, p, k, d, n, o, {==}, nm, at, c, h, c2 => h2 => flag_once(r, p, k, d, nm, at, c2, h2))

def opaque_marked(m: Maybe<&2, Bool>, +bs: Defs(), +j: Nat, +ks: Names(), +ds: Defs(), +i: Nat, +k: Name(), +s: Small(), -d: Bk.Def, +f: L.Found<bs, j>, -db: Bk.Def, +nb: {L.Def.name(db) == k : Name()}, +ab: {List.get(&2, Bk.Def, bs, j) == Some{db} : Maybe<&2, Bk.Def>}, +hk: K.Yes(Th.Names.has(ks, k)),
  +closed: K.Yes(Te.within.keep(bs, ks)), +small: Hd.Heads(D.Defs.keep(bs, ks), Sp.Small.defs(ds, s)), +nm: {L.Def.name(d) == k : Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, +once: {Sl.Defs.count(ds, k) == 1n : Nat}, +hs: K.Yes(Maybe.is_some(&2, Bool, m)),
  +em: {Nm.Trie.get(Bool, k, s) == m : Maybe<&2, Bool>}, e: K.Yes(Sl.Defs.is_opaque(Sp.Small.defs(ds, s), k))) -> K.Yes(Se.Def.flag(ds, i)):
  match m:
    case None{}:
      K.ff(K.Yes(Se.Def.flag(ds, i)), hs)
    case Some{True{}}:
      flag_once(ds, i, k, d, nm, at, once, opaque_small(ds, k, s, em, e))
    case Some{False{}}:
      +g = La.found_fact(bs, j, f)
      +kb = kept_name(bs, j, ks, k, db, nb, ab, hk)
      +r = Pb.rank(bs, j, ks)
      head_not(K.Yes(Se.Def.flag(ds, i)), ds, r, k, s, em, index_heads(D.Defs.keep(bs, ks), Sp.Small.defs(ds, s), k, small, Some{r}, Pk.index_part(bs, j, ks, k, kb, hk, good_index(bs, j, k, db, nb, ab, g))),
        He.fact(D.Defs.keep(bs, ks), Sp.Small.defs(ds, s), small, r, Pk.part_good(bs, j, ks, kb, closed, f, g)))

def seal_known(+bs: Defs(), +j: Nat, +ks: Names(), +ds: Defs(), +i: Nat, +k: Name(), +s: Small(), -d: Bk.Def, +f: L.Found<bs, j>, -db: Bk.Def, +nb: {L.Def.name(db) == k : Name()}, +ab: {List.get(&2, Bk.Def, bs, j) == Some{db} : Maybe<&2, Bk.Def>}, +hk: K.Yes(Th.Names.has(ks, k)),
  +closed: K.Yes(Te.within.keep(bs, ks)), +small: Hd.Heads(D.Defs.keep(bs, ks), Sp.Small.defs(ds, s)), +nm: {L.Def.name(d) == k : Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, +once: {Sl.Defs.count(ds, k) == 1n : Nat}, +hs: K.Yes(Y.Marks.has(k, s)),
  sl: Se.Seal<bs, j, D.Defs.keep(bs, ks), Sp.Small.defs(ds, s), Sl.Defs.is_opaque(Sp.Small.defs(ds, s), k)>) -> Se.Seal<bs, j, D.Defs.keep(bs, ks), D.Defs.keep(ds, Js(ds, s)), Se.Def.flag(ds, i)>:
  match sl:
    case Se.Seal.opaque{e}:
      Se.Seal.opaque{opaque_marked(Nm.Trie.get(Bool, k, s), bs, j, ks, ds, i, k, s, d, f, db, nb, ab, hk, closed, small, nm, at, once, hs, {==}, e)}
    case Se.Seal.both{e, h}:
      Se.Seal.both{e, sealed_kept(ds, Se.Sealed(D.Defs.keep(bs, ks)), s, h)}
    case Se.Seal.whole{h}:
      Se.Seal.whole{sealed_kept(ds, D.Defs.keep(bs, ks), s, h)}

def stood_known(+ds: Defs(), +i: Nat, +k: Name(), -d: Bk.Def, +s: Small(), +nm: {L.Def.name(d) == k : Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, x: Sp.Stood<ds, k, s>) -> Sp.Known<ds, i>:
  match x:
    case Sp.Stood{+bs, +j, +ks, +f, Sp.Def.At{db, +ab, +nb}, +hk, +small, +closed, +once, sl}:
      +js = Js(ds, s)
      +hd = heads_kept(ds, D.Defs.keep(bs, ks), ds, s, Pb.within_self(Sl.Defs.names(ds)), small)
      +hj = js_name(bs, j, ks, js, ds, k, db, nb, ab, hk, hd)
      Sp.Known{bs, j, ks, js, f, kept_name(bs, j, ks, k, db, nb, ab, hk), kept_name(ds, i, js, k, d, nm, at, hj), (+ka = kept_name(bs, j, ks, k, db, nb, ab, hk); +kd = kept_name(ds, i, js, k, d, nm, at, hj); some_nat(Pb.rank(bs, j, ks), Pb.rank(ds, i, js), (%index_heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), k, hd, Some{Pb.rank(bs, j, ks)}, Pk.index_part(bs, j, ks, k, ka, hk, good_index(bs, j, k, db, nb, ab, La.found_fact(bs, j, f)))) : {_ == Some{Pb.rank(ds, i, js)} : Maybe<&2, Nat>}; Pk.index_part(ds, i, js, k, kd, hj, once_index(ds, i, k, d, nm, at, once))))), hd, closed,
        seal_known(bs, j, ks, ds, i, k, s, d, f, db, nb, ab, hk, closed, small, nm, at, once, K.and.r(Te.has.names(ds, k), Y.Marks.has(k, s), (%js_has(ds, s, k) : K.Yes(_); hj)), sl)}

# A 1 of the core that stays
# --------------------------
#
# Its book is the whole book ds, so all that the def rests on is there, with its bodies, and no def is a head

def mark_of(b: Bool) -> Maybe<&2, Bool>:
  match b:
    case True{}:
      Some{b}
    case False{}:
      None{}

# the marks of ks have a True for each name of ks, and nothing else
def get_marks(ks: Names(), +k: Name()) -> {Nm.Trie.get(Bool, k, V.Marks.of(ks)) == mark_of(Th.Names.has(ks, k)) : Maybe<&2, Bool>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      -t2 = Nm.Trie.set(Bool, j, Some{True{}}, V.Marks.of(rest))
      -t1 = Nm.Trie.get(Bool, k, V.Marks.of(Con{j, rest}))
      By.bool.of(Sd.Name.is_eq(k, j), b => {t1 == mark_of(Te.or.has3(j, k, rest)) : Maybe<&2, Bool>}, +eb => (+ek = Np.name.eq(k, j, eb); %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, (%Equal.sym(Name(), k, j, ek) : K.Yes(Sd.Name.is_eq(j, _)); Np.name.refl(j))) : {t1 == mark_of(Bool.or(_, Th.Names.has(rest, k))) : Maybe<&2, Bool>}; %Equal.sym(Name(), k, j, ek) : {Nm.Trie.get(Bool, _, t2) == Some{True{}} : Maybe<&2, Bool>}; Np.get.same(Bool, j, Some{True{}}, V.Marks.of(rest))), +eb => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, Np.name.sym(k, j, eb)) : {t1 == mark_of(Bool.or(_, Th.Names.has(rest, k))) : Maybe<&2, Bool>}; (%get_marks(rest, k) : {Nm.Trie.get(Bool, k, t2) == _ : Maybe<&2, Bool>}; Np.get.other(Bool, k, j, Some{True{}}, V.Marks.of(rest), eb))))

# the small book of the marks of ks has all of the defs of ks, with their bodies
def small_marks(ds: Defs(), +ks: Names()) -> {Sp.Small.defs(ds, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      -t1 = Sp.Small.defs(r, V.Marks.of(ks))
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, V.Marks.of(ks)), mark_of(Th.Names.has(ks, k)), get_marks(ks, k)) : {Sp.Small.put(_, k, T, v, o, t1) == D.Defs.keep(ds, ks) : Defs()}
      By.bool(Th.Names.has(ks, k), b => {Sp.Small.put(mark_of(b), k, T, v, o, t1) == Te.if.Def(b, k, T, v, o, r, ks) : Defs()}, (%small_marks(r, ks) : {Con{Bk.Def{k, T, v, o}, t1} == Con{Bk.Def{k, T, v, o}, _} : Defs()}; {==}), small_marks(r, ks))

# a 1 of the core that stays is a 1 of the small book of all that its def rests on
def kept_stood(+ds: Defs(), +k: Name(), x: Sp.Kept.At<ds, k>) -> Sp.Stood<ds, k, V.Marks.of(Sp.Kept.At.ks(ds, k, x))>:
  match x:
    case Sp.Kept.At{+bs, +j, +ks, f, at, hk, +small, closed, once, sl}:
      +t1 = D.Defs.keep(bs, ks)
      +s = V.Marks.of(ks)
      Sp.Stood{bs, j, ks, f, at, hk,
        (%Equal.sym(Defs(), Sp.Small.defs(ds, s), D.Defs.keep(ds, ks), small_marks(ds, ks)) : Hd.Heads(t1, _); %small : Hd.Heads(t1, _); Pk.heads_refl(t1)), closed, once,
        (%Equal.sym(Defs(), Sp.Small.defs(ds, s), D.Defs.keep(ds, ks), small_marks(ds, ks)) : Se.Seal<bs, j, t1, _, Sl.Defs.is_opaque(_, k)>; sl)}

# The ones of a book
# ------------------

def node_same(b: Bool, -j: Name(), -k: Name(), h: {Nm.Same.if(b, j, k) == True{} : Bool}) -> {Nm.Name.same(j, k) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.ff({Nm.Name.same(j, k) == True{} : Bool}, h)

def find_ok(ones: Nm.Trie<O.One>, -ds: Defs(), +b: U32, +h: U32, +k: Name(), ok: Sp.Ones.Ok(ds, ones)) -> Sp.One.Ok(ds, k, Nm.Trie.find(O.One, ones, b, h, k)):
  match ones ok:
    case Nm.Trie.empty{} _:
      Unit{}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi} Sp.And{o, Sp.And{l, r}}:
      {\{True: _ => eh2 => (%Np.same.eq(j, k, node_same(U32.is_eq(i, h), j, k, eh2)) : Sp.One.Ok(ds, _, v); o); \{False: \{True: eh2 => find_ok(lo, ds, U32.shr(b), h, k, l); \{False: eh2 => find_ok(hi, ds, U32.shr(b), h, k, r); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @eh2: {Nm.Node.has(i, j, h, k) == has2 : Bool} -> Sp.One.Ok(ds, k, Nm.Find.if(O.One, has2, zero2, v, u => Nm.Trie.find(O.One, lo, U32.shr(b), h, k), u => Nm.Trie.find(O.One, hi, U32.shr(b), h, k)))}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), {==})

def get_ok(+ones: Nm.Trie<O.One>, -ds: Defs(), +k: Name(), ok: Sp.Ones.Ok(ds, ones)) -> Sp.One.Ok(ds, k, Nm.Trie.get(O.One, k, ones)):
  Np.to.get(O.One, m => Sp.One.Ok(ds, k, m), k, ones, find_ok(ones, ds, Nm.Name.hash(k), Nm.Name.hash(k), k, ok))

def one_known(m: Maybe<&2, O.One>, +ds: Defs(), +i: Nat, +k: Name(), -d: Bk.Def, nm: {L.Def.name(d) == k : Name()}, at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: K.Yes(O.One.stands(m)), x: Sp.One.Ok(ds, k, m)) -> Sp.Known<ds, i>:
  match m:
    case None{}:
      K.ff(Sp.Known<ds, i>, h)
    case Some{O.One{_, _, False{}}}:
      K.ff(Sp.Known<ds, i>, h)
    case Some{O.One{+s, _, True{}}}:
      stood_known(ds, i, k, d, s, nm, at, x)
    case Some{O.One.kept{}}:
      match x:
        case Sp.Kept.At{+bs, +j, +ks, _, _, _, _, _, _, _}:
          stood_known(ds, i, k, d, V.Marks.of(ks), nm, at, kept_stood(ds, k, x))

def parts_known(ks: Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, h: K.Yes(V.Parts.all(ks, ps))) -> K.Yes(V.Known.all(ks, ps, os)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      -t1 = K.Yes(Bool.and(Te.or.has(ps, k, os), V.Known.all(rest, ps, os)))
      By.bool.of(V.Parts.has(ps, k), b => @h2: K.Yes(Bool.and(b, V.Parts.all(rest, ps))) -> t1, eb => h2 => (%Equal.sym(Bool, V.Parts.has(ps, k), True{}, eb) : K.Yes(Bool.and(Bool.or(_, O.Ones.has(os, k)), V.Known.all(rest, ps, os))); parts_known(rest, ps, os, h2)), eb => h2 => K.ff(t1, h2))(h)

def or_case(a: Bool, b: Bool, -G: Type, h: {Bool.or(a, b) == True{} : Bool}, f: {a == True{} : Bool} -> G, g: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(h)

def or_right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h
