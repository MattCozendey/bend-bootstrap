import Base
import ../shared/shared/syntax.bend as Sx
import ../shared/exec.bend as Ex
import ../i32/impl.bend as Old
import ./run_rel.bend as R

# Run: facts of lists and numbers
# ===============================
#
# The old model (Wasm/i32/impl.bend) indexes lists by Nat (List.get, List.set), the
# model (exec.bend) by U32 (Wasm.at, Wasm.put); old.x commutes with the list
# operations that both models use.

# Bool
# ----

def ft.empty(h: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool, False{}, True{}, h) : R.T(_)
  Unit{}

def ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, ft.empty(h))

def tf(-G: Type, h: {True{} == False{} : Bool}) -> G:
  Empty.absurd(G, ft.empty(Equal.sym(Bool, True{}, False{}, h)))

# Words
# -----

def fin.ff(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def fin.tf(-G: Type, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == True{} : Bool}) -> G:
  match c:
    case LT{}:
      ft(G, h)
    case EQ{}:
      ft(G, h)
    case GT{}:
      ft(G, h)

# a word minus 0, with no borrow in, is the word
def sub0(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), True{}, True{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{b, t}:
          match b:
            case False{}:
              %sub0(p, t) : {WCon{False{}, Word.adc(p, t, Word.zero(p), True{}, True{})} == WCon{False{}, _} : Word(1n+p)}
              {==}
            case True{}:
              %sub0(p, t) : {WCon{True{}, Word.adc(p, t, Word.zero(p), True{}, True{})} == WCon{True{}, _} : Word(1n+p)}
              {==}

# a word that compares equal to 0 is 0
def zero.nat(n: Nat, w: Word(n), h: {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == True{} : Bool}) -> {Word.to_nat(n, w) == 0n : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              fin.tf({Word.to_nat(1n+p, WCon{True{}, t}) == 0n : Nat}, Word.cmp(p, t, Word.zero(p)), h)
            case False{}:
              +c = Word.cmp(p, t, Word.zero(p))
              +e = zero.nat(p, t, Equal.trans(Bool, Cmp.is_eq(c), Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)), True{},
                Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)), Cmp.is_eq(c), fin.ff(c)), h))
              %Equal.sym(Nat, Word.to_nat(p, t), 0n, e) : {Nat.double(_) == 0n : Nat}
              {==}

# a word that is not 0 is one more than the word minus 1 (the borrow in)
def dec.nat(n: Nat, w: Word(n), h: {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}) ->
  {Word.to_nat(n, w) == 1n+Word.to_nat(n, Word.adc(n, w, Word.zero(n), True{}, False{})) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          tf({0n == 1n : Nat}, h)
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              %Equal.sym(Word(p), Word.adc(p, t, Word.zero(p), True{}, True{}), t, sub0(p, t)) :
                {1n+Nat.double(Word.to_nat(p, t)) == 1n+Nat.double(Word.to_nat(p, _)) : Nat}
              {==}
            case False{}:
              +c = Word.cmp(p, t, Word.zero(p))
              +e = dec.nat(p, t, Equal.trans(Bool, Cmp.is_eq(c), Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)), False{},
                Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)), Cmp.is_eq(c), fin.ff(c)), h))
              +k = Word.to_nat(p, Word.adc(p, t, Word.zero(p), True{}, False{}))
              %Equal.sym(Nat, Word.to_nat(p, t), 1n+k, e) : {Nat.double(_) == 2n+Nat.double(k) : Nat}
              {==}

# U32
# ---

def u32.zero(+i: U32, h: {U32.is_zero(i) == True{} : Bool}) -> {U32.to_nat(i) == 0n : Nat}:
  match i:
    case U32{w}:
      zero.nat(32n, w, h)

def u32.succ(+i: U32, h: {U32.is_zero(i) == False{} : Bool}) -> {U32.to_nat(i) == 1n+U32.to_nat(U32.sub(i, 1)) : Nat}:
  match i:
    case U32{w}:
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              %Equal.sym(Word(31n), Word.adc(31n, t, Word.zero(31n), True{}, True{}), t, sub0(31n, t)) :
                {1n+Nat.double(Word.to_nat(31n, t)) == 1n+Nat.double(Word.to_nat(31n, _)) : Nat}
              {==}
            case False{}:
              +c = Word.cmp(31n, t, Word.zero(31n))
              +e = dec.nat(31n, t, Equal.trans(Bool, Cmp.is_eq(c), Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)), False{},
                Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)), Cmp.is_eq(c), fin.ff(c)), h))
              +k = Word.to_nat(31n, Word.adc(31n, t, Word.zero(31n), True{}, False{}))
              %Equal.sym(Nat, Word.to_nat(31n, t), 1n+k, e) : {Nat.double(_) == 2n+Nat.double(k) : Nat}
              {==}

# Lists by index
# --------------

def at.get.con(
  -A: Data, x: A, rest: List<&2, A>, +i: U32, z: Bool, +ez: {U32.is_zero(i) == z : Bool},
  ih: {Ex.Wasm.at(A, rest, U32.sub(i, 1)) == List.get(&2, A, rest, U32.to_nat(U32.sub(i, 1))) : Maybe<&2, A>}
) -> {Ex.Wasm.at(A, Con{x, rest}, i) == List.get(&2, A, Con{x, rest}, U32.to_nat(i)) : Maybe<&2, A>}:
  match z:
    case True{}:
      %Equal.sym(Nat, U32.to_nat(i), 0n, u32.zero(i, ez)) :
        {Ex.Wasm.at(A, Con{x, rest}, i) == List.get(&2, A, Con{x, rest}, _) : Maybe<&2, A>}
      %Equal.sym(Bool, U32.is_zero(i), True{}, ez) :
        {Ex.Wasm.at.if(A, _, x, u => Ex.Wasm.at(A, rest, U32.sub(i, 1))) == Some{x} : Maybe<&2, A>}
      {==}
    case False{}:
      %Equal.sym(Nat, U32.to_nat(i), 1n+U32.to_nat(U32.sub(i, 1)), u32.succ(i, ez)) :
        {Ex.Wasm.at(A, Con{x, rest}, i) == List.get(&2, A, Con{x, rest}, _) : Maybe<&2, A>}
      %Equal.sym(Bool, U32.is_zero(i), False{}, ez) :
        {Ex.Wasm.at.if(A, _, x, u => Ex.Wasm.at(A, rest, U32.sub(i, 1))) == List.get(&2, A, rest, U32.to_nat(U32.sub(i, 1))) : Maybe<&2, A>}
      ih

# the item of index i, by U32, is the item of its Nat
def at.get(-A: Data, xs: List<&2, A>, +i: U32) -> {Ex.Wasm.at(A, xs, i) == List.get(&2, A, xs, U32.to_nat(i)) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      at.get.con(A, x, rest, i, U32.is_zero(i), {==}, at.get(A, rest, U32.sub(i, 1)))

def put.set.con(
  -A: Data, x: A, rest: List<&2, A>, +i: U32, +y: A, z: Bool, +ez: {U32.is_zero(i) == z : Bool},
  ih: {Ex.Wasm.put(A, rest, U32.sub(i, 1), y) == List.set(&2, A, rest, U32.to_nat(U32.sub(i, 1)), y) : List<&2, A>}
) -> {Ex.Wasm.put(A, Con{x, rest}, i, y) == List.set(&2, A, Con{x, rest}, U32.to_nat(i), y) : List<&2, A>}:
  match z:
    case True{}:
      %Equal.sym(Nat, U32.to_nat(i), 0n, u32.zero(i, ez)) :
        {Ex.Wasm.put(A, Con{x, rest}, i, y) == List.set(&2, A, Con{x, rest}, _, y) : List<&2, A>}
      %Equal.sym(Bool, U32.is_zero(i), True{}, ez) :
        {Ex.Wasm.put.if(A, _, x, y, rest, u => Ex.Wasm.put(A, rest, U32.sub(i, 1), y)) == Con{y, rest} : List<&2, A>}
      {==}
    case False{}:
      %Equal.sym(Nat, U32.to_nat(i), 1n+U32.to_nat(U32.sub(i, 1)), u32.succ(i, ez)) :
        {Ex.Wasm.put(A, Con{x, rest}, i, y) == List.set(&2, A, Con{x, rest}, _, y) : List<&2, A>}
      %Equal.sym(Bool, U32.is_zero(i), False{}, ez) :
        {Ex.Wasm.put.if(A, _, x, y, rest, u => Ex.Wasm.put(A, rest, U32.sub(i, 1), y)) ==
          Con{x, List.set(&2, A, rest, U32.to_nat(U32.sub(i, 1)), y)} : List<&2, A>}
      %ih : {Con{x, Ex.Wasm.put(A, rest, U32.sub(i, 1), y)} == Con{x, _} : List<&2, A>}
      {==}

# the items with y at index i, by U32, are the items with y at its Nat
def put.set(-A: Data, xs: List<&2, A>, +i: U32, +y: A) -> {Ex.Wasm.put(A, xs, i, y) == List.set(&2, A, xs, U32.to_nat(i), y) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      put.set.con(A, x, rest, i, y, U32.is_zero(i), {==}, put.set(A, rest, U32.sub(i, 1), y))

# Values
# ------

def get.old(ls: List<&2, Sx.Wasm.Value>, n: Nat) ->
  {R.old.value(Maybe.default(&2, Sx.Wasm.Value, List.get(&2, Sx.Wasm.Value, ls, n), Sx.Wasm.Value.i32{0})) ==
    Maybe.default(&2, U32, List.get(&2, U32, R.old.values(ls), n), 0) : U32}:
  match ls n:
    case Nil{} _:
      {==}
    case Con{v, r} 0n:
      {==}
    case Con{v, r} 1n+p:
      get.old(r, p)

def get.ok(ls: List<&2, Sx.Wasm.Value>, n: Nat, h: R.ok.values(ls)) ->
  R.ok.value(Maybe.default(&2, Sx.Wasm.Value, List.get(&2, Sx.Wasm.Value, ls, n), Sx.Wasm.Value.i32{0})):
  match ls n:
    case Nil{} _:
      Unit{}
    case Con{v, r} 0n:
      (a, b) = h
      a
    case Con{v, r} 1n+p:
      (a, b) = h
      get.ok(r, p, b)

def set.old(ls: List<&2, Sx.Wasm.Value>, n: Nat, +v: Sx.Wasm.Value) ->
  {R.old.values(List.set(&2, Sx.Wasm.Value, ls, n, v)) == List.set(&2, U32, R.old.values(ls), n, R.old.value(v)) : List<&2, U32>}:
  match ls n:
    case Nil{} _:
      {==}
    case Con{x, r} 0n:
      {==}
    case Con{x, r} 1n+p:
      %set.old(r, p, v) : {Con{R.old.value(x), R.old.values(List.set(&2, Sx.Wasm.Value, r, p, v))} == Con{R.old.value(x), _} : List<&2, U32>}
      {==}

def set.ok(ls: List<&2, Sx.Wasm.Value>, n: Nat, v: Sx.Wasm.Value, h: R.ok.values(ls), hv: R.ok.value(v)) ->
  R.ok.values(List.set(&2, Sx.Wasm.Value, ls, n, v)):
  match ls n:
    case Nil{} _:
      Unit{}
    case Con{x, r} 0n:
      (a, b) = h
      (hv, b)
    case Con{x, r} 1n+p:
      (a, b) = h
      (a, set.ok(r, p, v, b, hv))

def take.old(vs: List<&2, Sx.Wasm.Value>, n: Nat) ->
  {R.old.values(List.take(&2, Sx.Wasm.Value, vs, n)) == List.take(&2, U32, R.old.values(vs), n) : List<&2, U32>}:
  match vs n:
    case Nil{} _:
      {==}
    case Con{v, r} 0n:
      {==}
    case Con{v, r} 1n+p:
      %take.old(r, p) : {Con{R.old.value(v), R.old.values(List.take(&2, Sx.Wasm.Value, r, p))} == Con{R.old.value(v), _} : List<&2, U32>}
      {==}

def take.ok(vs: List<&2, Sx.Wasm.Value>, n: Nat, h: R.ok.values(vs)) -> R.ok.values(List.take(&2, Sx.Wasm.Value, vs, n)):
  match vs n:
    case Nil{} _:
      Unit{}
    case Con{v, r} 0n:
      Unit{}
    case Con{v, r} 1n+p:
      (a, b) = h
      (a, take.ok(r, p, b))

def drop.old(vs: List<&2, Sx.Wasm.Value>, n: Nat) ->
  {R.old.values(List.drop(&2, Sx.Wasm.Value, vs, n)) == List.drop(&2, U32, R.old.values(vs), n) : List<&2, U32>}:
  match vs n:
    case Nil{} _:
      {==}
    case Con{v, r} 0n:
      {==}
    case Con{v, r} 1n+p:
      drop.old(r, p)

def drop.ok(vs: List<&2, Sx.Wasm.Value>, n: Nat, h: R.ok.values(vs)) -> R.ok.values(List.drop(&2, Sx.Wasm.Value, vs, n)):
  match vs n:
    case Nil{} _:
      Unit{}
    case Con{v, r} 0n:
      h
    case Con{v, r} 1n+p:
      (a, b) = h
      drop.ok(r, p, b)

def append.old(xs: List<&2, Sx.Wasm.Value>, ys: List<&2, Sx.Wasm.Value>) ->
  {R.old.values(List.append(&2, Sx.Wasm.Value, xs, ys)) == List.append(&2, U32, R.old.values(xs), R.old.values(ys)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{v, r}:
      %append.old(r, ys) : {Con{R.old.value(v), R.old.values(List.append(&2, Sx.Wasm.Value, r, ys))} == Con{R.old.value(v), _} : List<&2, U32>}
      {==}

def append.ok(xs: List<&2, Sx.Wasm.Value>, ys: List<&2, Sx.Wasm.Value>, hx: R.ok.values(xs), hy: R.ok.values(ys)) ->
  R.ok.values(List.append(&2, Sx.Wasm.Value, xs, ys)):
  match xs:
    case Nil{}:
      hy
    case Con{v, r}:
      (a, b) = hx
      (a, append.ok(r, ys, b, hy))

def reverse.old(xs: List<&2, Sx.Wasm.Value>, acc: List<&2, Sx.Wasm.Value>) ->
  {R.old.values(List.reverse.go(&2, Sx.Wasm.Value, xs, acc)) == List.reverse.go(&2, U32, R.old.values(xs), R.old.values(acc)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{v, r}:
      reverse.old(r, Con{v, acc})

def reverse.ok(xs: List<&2, Sx.Wasm.Value>, acc: List<&2, Sx.Wasm.Value>, hx: R.ok.values(xs), ha: R.ok.values(acc)) ->
  R.ok.values(List.reverse.go(&2, Sx.Wasm.Value, xs, acc)):
  match xs:
    case Nil{}:
      ha
    case Con{v, r}:
      (a, b) = hx
      reverse.ok(r, Con{v, acc}, b, (a, ha))

def length.old(xs: List<&2, Sx.Wasm.Value>) ->
  {List.length(&2, U32, R.old.values(xs)) == List.length(&2, Sx.Wasm.Value, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{v, r}:
      %length.old(r) : {1n+List.length(&2, U32, R.old.values(r)) == 1n+_ : Nat}
      {==}

# the defaults of i32 locals are 0s
def defaults.old(ls: List<&2, Sx.Wasm.Valtype>, h: R.ok.i32s(ls)) ->
  {R.old.values(Ex.Wasm.defaults(ls)) == List.replicate(U32, List.length(&2, Sx.Wasm.Valtype, ls), 0) : List<&2, U32>}:
  match ls:
    case Nil{}:
      {==}
    case Con{t, r}:
      match t:
        case Sx.Wasm.Valtype.num{nt}:
          match nt:
            case Sx.Wasm.Numtype.i32{}:
              %defaults.old(r, h) : {Con{0, R.old.values(Ex.Wasm.defaults(r))} == Con{0, _} : List<&2, U32>}
              {==}
            case Sx.Wasm.Numtype.i64{}:
              match h:
            case Sx.Wasm.Numtype.f32{}:
              match h:
            case Sx.Wasm.Numtype.f64{}:
              match h:
        case Sx.Wasm.Valtype.v128{}:
          match h:
        case Sx.Wasm.Valtype.ref{_, _}:
          match h:

def defaults.ok(ls: List<&2, Sx.Wasm.Valtype>, h: R.ok.i32s(ls)) -> R.ok.values(Ex.Wasm.defaults(ls)):
  match ls:
    case Nil{}:
      Unit{}
    case Con{t, r}:
      match t:
        case Sx.Wasm.Valtype.num{nt}:
          match nt:
            case Sx.Wasm.Numtype.i32{}:
              (Unit{}, defaults.ok(r, h))
            case Sx.Wasm.Numtype.i64{}:
              match h:
            case Sx.Wasm.Numtype.f32{}:
              match h:
            case Sx.Wasm.Numtype.f64{}:
              match h:
        case Sx.Wasm.Valtype.v128{}:
          match h:
        case Sx.Wasm.Valtype.ref{_, _}:
          match h:

# Labels
# ------

def labels.drop.old(ls: List<&2, Ex.Wasm.Label>, n: Nat) ->
  {R.old.labels(List.drop(&2, Ex.Wasm.Label, ls, n)) == List.drop(&2, Old.Wasm.Label, R.old.labels(ls), n) : List<&2, Old.Wasm.Label>}:
  match ls n:
    case Nil{} _:
      {==}
    case Con{l, r} 0n:
      {==}
    case Con{l, r} 1n+p:
      labels.drop.old(r, p)

def labels.drop.ok(ls: List<&2, Ex.Wasm.Label>, n: Nat, h: R.ok.labels(ls)) -> R.ok.labels(List.drop(&2, Ex.Wasm.Label, ls, n)):
  match ls n:
    case Nil{} _:
      Unit{}
    case Con{l, r} 0n:
      h
    case Con{l, r} 1n+p:
      (a, b) = h
      labels.drop.ok(r, p, b)

# Types and functions
# -------------------

def types.at.con(
  t: Sx.Wasm.Functype, rest: List<&2, Sx.Wasm.Functype>, +i: U32, z: Bool, +ez: {U32.is_zero(i) == z : Bool},
  ih: {Old.Wasm.type.at(R.old.types(rest), U32.sub(i, 1)) ==
    Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), Ex.Wasm.at(Sx.Wasm.Functype, rest, U32.sub(i, 1))) : Maybe<&2, Old.Wasm.Type>}
) -> {Old.Wasm.type.at(R.old.types(Con{t, rest}), i) ==
    Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), Ex.Wasm.at(Sx.Wasm.Functype, Con{t, rest}, i)) : Maybe<&2, Old.Wasm.Type>}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(i), True{}, ez) :
        {Old.Wasm.type.at.if(_, R.old.functype(t), u => Old.Wasm.type.at(R.old.types(rest), U32.sub(i, 1))) ==
          Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u),
            Ex.Wasm.at.if(Sx.Wasm.Functype, _, t, u => Ex.Wasm.at(Sx.Wasm.Functype, rest, U32.sub(i, 1)))) : Maybe<&2, Old.Wasm.Type>}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_zero(i), False{}, ez) :
        {Old.Wasm.type.at.if(_, R.old.functype(t), u => Old.Wasm.type.at(R.old.types(rest), U32.sub(i, 1))) ==
          Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u),
            Ex.Wasm.at.if(Sx.Wasm.Functype, _, t, u => Ex.Wasm.at(Sx.Wasm.Functype, rest, U32.sub(i, 1)))) : Maybe<&2, Old.Wasm.Type>}
      ih

# the old type of index i is the old type of the type of index i
def types.at.old(ts: List<&2, Sx.Wasm.Functype>, +i: U32) ->
  {Old.Wasm.type.at(R.old.types(ts), i) ==
    Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), Ex.Wasm.at(Sx.Wasm.Functype, ts, i)) : Maybe<&2, Old.Wasm.Type>}:
  match ts:
    case Nil{}:
      {==}
    case Con{t, +rest}:
      types.at.con(t, rest, i, U32.is_zero(i), {==}, types.at.old(rest, U32.sub(i, 1)))

# the old type of a block type
def blocktype.old(ts: List<&2, Sx.Wasm.Functype>, bt: Sx.Wasm.Blocktype) ->
  {Old.Wasm.blocktype(R.old.types(ts), R.old.blocktype(bt)) ==
    Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), Ex.Wasm.blocktype(ts, bt)) : Maybe<&2, Old.Wasm.Type>}:
  match bt:
    case Sx.Wasm.Blocktype.empty{}:
      {==}
    case Sx.Wasm.Blocktype.value{t}:
      {==}
    case Sx.Wasm.Blocktype.index{x}:
      types.at.old(ts, x)

def funcs.at.con(
  f: Sx.Wasm.Func, rest: List<&2, Sx.Wasm.Func>, +i: U32, z: Bool, +ez: {U32.is_zero(i) == z : Bool},
  ih: {Old.Wasm.func.at(R.old.funcs(rest), U32.sub(i, 1)) ==
    Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u), Ex.Wasm.at(Sx.Wasm.Func, rest, U32.sub(i, 1))) : Maybe<&2, Old.Wasm.Func>}
) -> {Old.Wasm.func.at(R.old.funcs(Con{f, rest}), i) ==
    Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u), Ex.Wasm.at(Sx.Wasm.Func, Con{f, rest}, i)) : Maybe<&2, Old.Wasm.Func>}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(i), True{}, ez) :
        {Old.Wasm.func.at.if(_, R.old.func(f), u => Old.Wasm.func.at(R.old.funcs(rest), U32.sub(i, 1))) ==
          Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u),
            Ex.Wasm.at.if(Sx.Wasm.Func, _, f, u => Ex.Wasm.at(Sx.Wasm.Func, rest, U32.sub(i, 1)))) : Maybe<&2, Old.Wasm.Func>}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_zero(i), False{}, ez) :
        {Old.Wasm.func.at.if(_, R.old.func(f), u => Old.Wasm.func.at(R.old.funcs(rest), U32.sub(i, 1))) ==
          Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u),
            Ex.Wasm.at.if(Sx.Wasm.Func, _, f, u => Ex.Wasm.at(Sx.Wasm.Func, rest, U32.sub(i, 1)))) : Maybe<&2, Old.Wasm.Func>}
      ih

# the old function of index i is the old function of the function of index i
def funcs.at.old(fs: List<&2, Sx.Wasm.Func>, +i: U32) ->
  {Old.Wasm.func.at(R.old.funcs(fs), i) ==
    Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u), Ex.Wasm.at(Sx.Wasm.Func, fs, i)) : Maybe<&2, Old.Wasm.Func>}:
  match fs:
    case Nil{}:
      {==}
    case Con{f, +rest}:
      funcs.at.con(f, rest, i, U32.is_zero(i), {==}, funcs.at.old(rest, U32.sub(i, 1)))

# a function that, if any, is in the subset
def ok.mfunc(m: Maybe<&2, Sx.Wasm.Func>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{f}:
      R.ok.func(f)

def funcs.ok.con(
  f: Sx.Wasm.Func, rest: List<&2, Sx.Wasm.Func>, +i: U32, z: Bool, +ez: {U32.is_zero(i) == z : Bool},
  hf: R.ok.func(f), ih: ok.mfunc(Ex.Wasm.at(Sx.Wasm.Func, rest, U32.sub(i, 1)))
) -> ok.mfunc(Ex.Wasm.at(Sx.Wasm.Func, Con{f, rest}, i)):
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(i), True{}, ez) :
        ok.mfunc(Ex.Wasm.at.if(Sx.Wasm.Func, _, f, u => Ex.Wasm.at(Sx.Wasm.Func, rest, U32.sub(i, 1))))
      hf
    case False{}:
      %Equal.sym(Bool, U32.is_zero(i), False{}, ez) :
        ok.mfunc(Ex.Wasm.at.if(Sx.Wasm.Func, _, f, u => Ex.Wasm.at(Sx.Wasm.Func, rest, U32.sub(i, 1))))
      ih

def funcs.at.ok(fs: List<&2, Sx.Wasm.Func>, +i: U32, h: R.ok.funcs(fs)) -> ok.mfunc(Ex.Wasm.at(Sx.Wasm.Func, fs, i)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{f, +rest}:
      (a, b) = h
      funcs.ok.con(f, rest, i, U32.is_zero(i), {==}, a, funcs.at.ok(rest, U32.sub(i, 1), b))
