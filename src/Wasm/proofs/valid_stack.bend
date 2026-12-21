import Base
import ../shared/shared/syntax.bend as Sx
import ../i32/impl.bend as Old
import ../shared/valid.bend as Vd
import ./facts.bend as F
import ./valid_word.bend as W

# Stacks of i32
# =============
#
# How the old validator's state stands for the validator's (valid.bend): a
# height h for h i32 operands, a label's number of values k for k i32 types,
# m locals for m set i32 locals. Then what the validator does on such a state.

# Encoding
# --------

# k i32 types
def i32s(k: Nat) -> List<&2, Sx.Wasm.Valtype>:
  List.replicate(Sx.Wasm.Valtype, k, Vd.Wasm.valid.i32())

# h i32 operands
def ops(h: Nat) -> List<&2, Vd.Wasm.Operand>:
  List.replicate(Vd.Wasm.Operand, h, Vd.Wasm.Operand.val{Vd.Wasm.valid.i32()})

# m set i32 locals
def locs(m: Nat) -> List<&2, Vd.Wasm.Local>:
  List.replicate(Vd.Wasm.Local, m, Vd.Wasm.Local{True{}, Vd.Wasm.valid.i32()})

# h i32 operands over m locals, polymorphic below when poly holds
def stk(h: Nat, poly: Bool, m: Nat) -> Vd.Wasm.Stack:
  Vd.Wasm.Stack{ops(h), poly, locs(m)}

# the stack of the old height r
def stack(poly: Bool, m: Nat, r: Old.Wasm.Height) -> Vd.Wasm.Stack:
  match r:
    case Old.Wasm.Height.at{h}:
      stk(h, poly, m)
    case Old.Wasm.Height.any{}:
      Vd.Wasm.Stack{Nil{}, True{}, locs(m)}

def sims(poly: Bool, m: Nat, o: Maybe<&2, Old.Wasm.Height>) -> Maybe<&2, Vd.Wasm.Stack>:
  match o:
    case None{}:
      None{}
    case Some{r}:
      Some{stack(poly, m, r)}

# the labels of the old labels' numbers of values
def labels(lo: List<&2, Nat>) -> List<&2, List<&2, Sx.Wasm.Valtype>>:
  match lo:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{i32s(k), labels(rest)}

# the function type of an old type
def ft(t: Old.Wasm.Type) -> Sx.Wasm.Functype:
  match t:
    case Old.Wasm.Type{p, q}:
      Sx.Wasm.Functype{i32s(p), i32s(q)}

def fts(ts: List<&2, Old.Wasm.Type>) -> List<&2, Sx.Wasm.Functype>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{ft(t), fts(rest)}

# the type index of an old function
def ti(f: Old.Wasm.Func) -> U32:
  match f:
    case Old.Wasm.Func{x, _, _}:
      x

def tis(fs: List<&2, Old.Wasm.Func>) -> List<&2, U32>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{ti(f), tis(rest)}

# the first memory has 32-bit addresses
def has_mem(ms: List<&2, Sx.Wasm.Memtype>) -> Bool:
  match ms:
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, _}, _}:
      True{}
    case _:
      False{}

# Nat
# ---

def add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def add_succ_r(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_succ_r(p, b) : {1n+Nat.add(p, 1n+b) == 1n+_ : Nat}
      {==}

def add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add_succ_r(b, p)) : {1n+Nat.add(p, b) == _ : Nat}
      %add_comm(p, b) : {1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

def sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def add_sub(+p: Nat, +d: Nat) -> {Nat.sub(Nat.add(p, d), p) == d : Nat}:
  match p:
    case 0n:
      sub_zero(d)
    case 1n+q:
      add_sub(q, d)

# h >= k gives h = k + (h - k)
def sub_add(+h: Nat, +k: Nat, e: {Nat.is_ge(h, k) == True{} : Bool}) -> {Nat.add(k, Nat.sub(h, k)) == h : Nat}:
  match h:
    case 0n:
      match k:
        case 0n:
          {==}
        case 1n+q:
          F.ft({Nat.add(1n+q, Nat.sub(0n, 1n+q)) == 0n : Nat}, e)
    case 1n+g:
      match k:
        case 0n:
          {==}
        case 1n+q:
          %sub_add(g, q, e) : {1n+Nat.add(q, Nat.sub(g, q)) == 1n+_ : Nat}
          {==}

def eq_refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      eq_refl(p)

def eq_eq(+a: Nat, +b: Nat, e: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+q:
          F.ft({0n == 1n+q : Nat}, e)
    case 1n+p:
      match b:
        case 0n:
          F.ft({1n+p == 0n : Nat}, e)
        case 1n+q:
          %eq_eq(p, q, e) : {1n+p == 1n+_ : Nat}
          {==}

# Lists of copies
# ---------------

def revgo_rep(-A: Data, +k: Nat, +j: Nat, +x: A) ->
  {List.reverse.go(&2, A, List.replicate(A, k, x), List.replicate(A, j, x)) == List.replicate(A, Nat.add(k, j), x) : List<&2, A>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %add_succ_r(p, j) : {List.reverse.go(&2, A, List.replicate(A, p, x), List.replicate(A, 1n+j, x)) == List.replicate(A, _, x) : List<&2, A>}
      revgo_rep(A, p, 1n+j, x)

def rev_rep(-A: Data, +k: Nat, +x: A) -> {List.reverse(&2, A, List.replicate(A, k, x)) == List.replicate(A, k, x) : List<&2, A>}:
  %add_zero(k) : {List.reverse(&2, A, List.replicate(A, k, x)) == List.replicate(A, _, x) : List<&2, A>}
  revgo_rep(A, k, 0n, x)

def snoc_rep(-A: Data, k: Nat, +x: A) -> {List.append(&2, A, List.replicate(A, k, x), [x]) == List.replicate(A, 1n+k, x) : List<&2, A>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(List<&2, A>, List.append(&2, A, List.replicate(A, p, x), [x]), List.replicate(A, 1n+p, x), snoc_rep(A, p, x)) :
        {Con{x, _} == List.replicate(A, 2n+p, x) : List<&2, A>}
      {==}

def app_rep(-A: Data, a: Nat, +b: Nat, +x: A) ->
  {List.append(&2, A, List.replicate(A, a, x), List.replicate(A, b, x)) == List.replicate(A, Nat.add(a, b), x) : List<&2, A>}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(List<&2, A>, List.append(&2, A, List.replicate(A, p, x), List.replicate(A, b, x)), List.replicate(A, Nat.add(p, b), x), app_rep(A, p, b, x)) :
        {Con{x, _} == List.replicate(A, Nat.add(1n+p, b), x) : List<&2, A>}
      {==}

def len_rep(-A: Data, k: Nat, +x: A) -> {List.length(&2, A, List.replicate(A, k, x)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %len_rep(A, p, x) : {1n+List.length(&2, A, List.replicate(A, p, x)) == 1n+_ : Nat}
      {==}

def put.if.rep(
  -A: Data, b: Bool, +i: U32, +x: A, +p: Nat,
  ih: @j:U32 -> {Vd.Wasm.put(A, List.replicate(A, p, x), j, x) == List.replicate(A, p, x) : List<&2, A>}
) -> {Vd.Wasm.put.if(A, b, x, x, List.replicate(A, p, x), u => Vd.Wasm.put(A, List.replicate(A, p, x), U32.sub(i, 1), x)) ==
  List.replicate(A, 1n+p, x) : List<&2, A>}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(List<&2, A>, Vd.Wasm.put(A, List.replicate(A, p, x), U32.sub(i, 1), x), List.replicate(A, p, x), ih(U32.sub(i, 1))) :
        {Con{x, _} == List.replicate(A, 1n+p, x) : List<&2, A>}
      {==}

# setting a copy of x in copies of x changes nothing
def put_rep(-A: Data, m: Nat, +x: A, +i: U32) -> {Vd.Wasm.put(A, List.replicate(A, m, x), i, x) == List.replicate(A, m, x) : List<&2, A>}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      put.if.rep(A, U32.is_zero(i), i, x, p, j => put_rep(A, p, x, j))

# Stacks
# ------

# popping k i32s off k + d i32 operands leaves d
def popsgo(+canon: List<&2, U32>, k: Nat, +d: Nat, +poly: Bool, +L: List<&2, Vd.Wasm.Local>) ->
  {Vd.Wasm.valid.pops.go(canon, i32s(k), Vd.Wasm.Stack{ops(Nat.add(k, d)), poly, L}) == Some{Vd.Wasm.Stack{ops(d), poly, L}} : Maybe<&2, Vd.Wasm.Stack>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      popsgo(canon, p, d, poly, L)

def pops_ops(+c: Vd.Wasm.Ctx, +k: Nat, +d: Nat, +poly: Bool, +L: List<&2, Vd.Wasm.Local>) ->
  {Vd.Wasm.valid.pops(c, Vd.Wasm.Stack{ops(Nat.add(k, d)), poly, L}, i32s(k)) == Some{Vd.Wasm.Stack{ops(d), poly, L}} : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(List<&2, Sx.Wasm.Valtype>, List.reverse(&2, Sx.Wasm.Valtype, i32s(k)), i32s(k), rev_rep(Sx.Wasm.Valtype, k, Vd.Wasm.valid.i32())) :
    {Vd.Wasm.valid.pops.go(Vd.Wasm.Ctx.canon(c), _, Vd.Wasm.Stack{ops(Nat.add(k, d)), poly, L}) == Some{Vd.Wasm.Stack{ops(d), poly, L}} : Maybe<&2, Vd.Wasm.Stack>}
  popsgo(Vd.Wasm.Ctx.canon(c), k, d, poly, L)

# popping k i32s off k i32 operands leaves none
def pops_all(+c: Vd.Wasm.Ctx, +k: Nat, +poly: Bool, +L: List<&2, Vd.Wasm.Local>) ->
  {Vd.Wasm.valid.pops(c, Vd.Wasm.Stack{ops(k), poly, L}, i32s(k)) == Some{Vd.Wasm.Stack{Nil{}, poly, L}} : Maybe<&2, Vd.Wasm.Stack>}:
  %add_zero(k) : {Vd.Wasm.valid.pops(c, Vd.Wasm.Stack{ops(_), poly, L}, i32s(k)) == Some{Vd.Wasm.Stack{Nil{}, poly, L}} : Maybe<&2, Vd.Wasm.Stack>}
  pops_ops(c, k, 0n, poly, L)

def popsgo_poly(+canon: List<&2, U32>, k: Nat, +L: List<&2, Vd.Wasm.Local>) ->
  {Vd.Wasm.valid.pops.go(canon, i32s(k), Vd.Wasm.Stack{Nil{}, True{}, L}) == Some{Vd.Wasm.Stack{Nil{}, True{}, L}} : Maybe<&2, Vd.Wasm.Stack>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      popsgo_poly(canon, p, L)

# popping i32s off a polymorphic empty stack leaves it
def pops_poly(+c: Vd.Wasm.Ctx, +k: Nat, +L: List<&2, Vd.Wasm.Local>) ->
  {Vd.Wasm.valid.pops(c, Vd.Wasm.Stack{Nil{}, True{}, L}, i32s(k)) == Some{Vd.Wasm.Stack{Nil{}, True{}, L}} : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(List<&2, Sx.Wasm.Valtype>, List.reverse(&2, Sx.Wasm.Valtype, i32s(k)), i32s(k), rev_rep(Sx.Wasm.Valtype, k, Vd.Wasm.valid.i32())) :
    {Vd.Wasm.valid.pops.go(Vd.Wasm.Ctx.canon(c), _, Vd.Wasm.Stack{Nil{}, True{}, L}) == Some{Vd.Wasm.Stack{Nil{}, True{}, L}} : Maybe<&2, Vd.Wasm.Stack>}
  popsgo_poly(Vd.Wasm.Ctx.canon(c), k, L)

# pushing k i32s on d i32 operands gives k + d
def pushes_ops(+k: Nat, +d: Nat, +poly: Bool, +L: List<&2, Vd.Wasm.Local>) ->
  {Vd.Wasm.valid.pushes(i32s(k), Vd.Wasm.Stack{ops(d), poly, L}) == Vd.Wasm.Stack{ops(Nat.add(k, d)), poly, L} : Vd.Wasm.Stack}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %add_succ_r(p, d) : {Vd.Wasm.valid.pushes(i32s(p), Vd.Wasm.Stack{ops(1n+d), poly, L}) == Vd.Wasm.Stack{ops(_), poly, L} : Vd.Wasm.Stack}
      pushes_ops(p, 1n+d, poly, L)

# a block's instructions that end at the old results q end with its results
def end_ok(+c: Vd.Wasm.Ctx, +q: Nat, +m: Nat, r: Old.Wasm.Height, e: {Old.Wasm.valid.is_results(Some{r}, q) == True{} : Bool}) ->
  {Vd.Wasm.valid.is_end(c, Some{stack(False{}, m, r)}, i32s(q)) == True{} : Bool}:
  match r:
    case Old.Wasm.Height.at{+h}:
      %Equal.sym(Nat, h, q, eq_eq(h, q, e)) : {Vd.Wasm.valid.is_empty(Vd.Wasm.valid.pops(c, stk(_, False{}, m), i32s(q))) == True{} : Bool}
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.pops(c, stk(q, False{}, m), i32s(q)), Some{Vd.Wasm.Stack{Nil{}, False{}, locs(m)}},
        pops_all(c, q, False{}, locs(m))) : {Vd.Wasm.valid.is_empty(_) == True{} : Bool}
      {==}
    case Old.Wasm.Height.any{}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.pops(c, Vd.Wasm.Stack{Nil{}, True{}, locs(m)}, i32s(q)), Some{Vd.Wasm.Stack{Nil{}, True{}, locs(m)}},
        pops_poly(c, q, locs(m))) : {Vd.Wasm.valid.is_empty(_) == True{} : Bool}
      {==}

# Context
# -------

def label.if(
  b: Bool, +a: Nat, +k: Nat, +l: U32, +rest: List<&2, Nat>,
  e: {Old.Wasm.valid.label.if(b, a, u => Old.Wasm.valid.label(rest, U32.sub(l, 1))) == Some{k} : Maybe<&2, Nat>},
  ih: @j:U32 -> {Old.Wasm.valid.label(rest, j) == Some{k} : Maybe<&2, Nat>} ->
    {Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, labels(rest), j) == Some{i32s(k)} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}
) -> {Vd.Wasm.at.if(List<&2, Sx.Wasm.Valtype>, b, i32s(a), u => Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, labels(rest), U32.sub(l, 1))) ==
  Some{i32s(k)} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}:
  match b:
    case True{}:
      %W.some_inj(Nat, a, k, e) : {Some{i32s(a)} == Some{i32s(_)} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}
      {==}
    case False{}:
      ih(U32.sub(l, 1), e)

# the label l of k values is one of k i32s
def label_sim(lo: List<&2, Nat>, +l: U32, +k: Nat, e: {Old.Wasm.valid.label(lo, l) == Some{k} : Maybe<&2, Nat>}) ->
  {Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, labels(lo), l) == Some{i32s(k)} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}:
  match lo:
    case Nil{}:
      W.none_some(Nat, {Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, Nil{}, l) == Some{i32s(k)} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}, k, e)
    case Con{a, +rest}:
      label.if(U32.is_zero(l), a, k, l, rest, e, j => ej => label_sim(rest, j, k, ej))

def type.if(
  b: Bool, +t: Old.Wasm.Type, +u: Old.Wasm.Type, +x: U32, +rest: List<&2, Old.Wasm.Type>,
  e: {Old.Wasm.type.at.if(b, t, v => Old.Wasm.type.at(rest, U32.sub(x, 1))) == Some{u} : Maybe<&2, Old.Wasm.Type>},
  ih: @j:U32 -> {Old.Wasm.type.at(rest, j) == Some{u} : Maybe<&2, Old.Wasm.Type>} ->
    {Vd.Wasm.at(Sx.Wasm.Functype, fts(rest), j) == Some{ft(u)} : Maybe<&2, Sx.Wasm.Functype>}
) -> {Vd.Wasm.at.if(Sx.Wasm.Functype, b, ft(t), v => Vd.Wasm.at(Sx.Wasm.Functype, fts(rest), U32.sub(x, 1))) == Some{ft(u)} : Maybe<&2, Sx.Wasm.Functype>}:
  match b:
    case True{}:
      %W.some_inj(Old.Wasm.Type, t, u, e) : {Some{ft(t)} == Some{ft(_)} : Maybe<&2, Sx.Wasm.Functype>}
      {==}
    case False{}:
      ih(U32.sub(x, 1), e)

# the type x is the function type of the old type x
def type_sim(ots: List<&2, Old.Wasm.Type>, +x: U32, +u: Old.Wasm.Type, e: {Old.Wasm.type.at(ots, x) == Some{u} : Maybe<&2, Old.Wasm.Type>}) ->
  {Vd.Wasm.at(Sx.Wasm.Functype, fts(ots), x) == Some{ft(u)} : Maybe<&2, Sx.Wasm.Functype>}:
  match ots:
    case Nil{}:
      W.none_some(Old.Wasm.Type, {Vd.Wasm.at(Sx.Wasm.Functype, Nil{}, x) == Some{ft(u)} : Maybe<&2, Sx.Wasm.Functype>}, u, e)
    case Con{t, +rest}:
      type.if(U32.is_zero(x), t, u, x, rest, e, j => ej => type_sim(rest, j, u, ej))

def func.if(
  b: Bool, +f: Old.Wasm.Func, +g: Old.Wasm.Func, +x: U32, +rest: List<&2, Old.Wasm.Func>,
  e: {Old.Wasm.func.at.if(b, f, v => Old.Wasm.func.at(rest, U32.sub(x, 1))) == Some{g} : Maybe<&2, Old.Wasm.Func>},
  ih: @j:U32 -> {Old.Wasm.func.at(rest, j) == Some{g} : Maybe<&2, Old.Wasm.Func>} ->
    {Vd.Wasm.at(U32, tis(rest), j) == Some{ti(g)} : Maybe<&2, U32>}
) -> {Vd.Wasm.at.if(U32, b, ti(f), v => Vd.Wasm.at(U32, tis(rest), U32.sub(x, 1))) == Some{ti(g)} : Maybe<&2, U32>}:
  match b:
    case True{}:
      %W.some_inj(Old.Wasm.Func, f, g, e) : {Some{ti(f)} == Some{ti(_)} : Maybe<&2, U32>}
      {==}
    case False{}:
      ih(U32.sub(x, 1), e)

# the function x has the type index of the old function x
def func_sim(ofs: List<&2, Old.Wasm.Func>, +x: U32, +g: Old.Wasm.Func, e: {Old.Wasm.func.at(ofs, x) == Some{g} : Maybe<&2, Old.Wasm.Func>}) ->
  {Vd.Wasm.at(U32, tis(ofs), x) == Some{ti(g)} : Maybe<&2, U32>}:
  match ofs:
    case Nil{}:
      W.none_some(Old.Wasm.Func, {Vd.Wasm.at(U32, Nil{}, x) == Some{ti(g)} : Maybe<&2, U32>}, g, e)
    case Con{f, +rest}:
      func.if(U32.is_zero(x), f, g, x, rest, e, j => ej => func_sim(rest, j, g, ej))

def call.of(
  +c: Vd.Wasm.Ctx, +ots: List<&2, Old.Wasm.Type>, +ofs: List<&2, Old.Wasm.Func>, +x: U32, +u: Old.Wasm.Type,
  mf: Maybe<&2, Old.Wasm.Func>, ef: {Old.Wasm.func.at(ofs, x) == mf : Maybe<&2, Old.Wasm.Func>},
  et: {Vd.Wasm.Ctx.types(c) == fts(ots) : List<&2, Sx.Wasm.Functype>},
  ec: {Vd.Wasm.Ctx.funcs(c) == tis(ofs) : List<&2, U32>},
  e: {Maybe.bind(&2, Old.Wasm.Func, Old.Wasm.Type, mf, f => Old.Wasm.func.type.of(ots, f)) == Some{u} : Maybe<&2, Old.Wasm.Type>}
) -> {Vd.Wasm.valid.func(c, x) == Some{ft(u)} : Maybe<&2, Sx.Wasm.Functype>}:
  match mf:
    case None{}:
      W.none_some(Old.Wasm.Type, {Vd.Wasm.valid.func(c, x) == Some{ft(u)} : Maybe<&2, Sx.Wasm.Functype>}, u, e)
    case Some{Old.Wasm.Func{+t, +n, +b}}:
      %Equal.sym(List<&2, U32>, Vd.Wasm.Ctx.funcs(c), tis(ofs), ec) :
        {Vd.Wasm.valid.func.of(c, Vd.Wasm.at(U32, _, x)) == Some{ft(u)} : Maybe<&2, Sx.Wasm.Functype>}
      %Equal.sym(Maybe<&2, U32>, Vd.Wasm.at(U32, tis(ofs), x), Some{t}, func_sim(ofs, x, Old.Wasm.Func{t, n, b}, ef)) :
        {Vd.Wasm.valid.func.of(c, _) == Some{ft(u)} : Maybe<&2, Sx.Wasm.Functype>}
      %Equal.sym(List<&2, Sx.Wasm.Functype>, Vd.Wasm.Ctx.types(c), fts(ots), et) :
        {Vd.Wasm.at(Sx.Wasm.Functype, _, t) == Some{ft(u)} : Maybe<&2, Sx.Wasm.Functype>}
      type_sim(ots, t, u, e)

# a call of the old type u has the function type of u
def call_sim(
  +c: Vd.Wasm.Ctx, +ots: List<&2, Old.Wasm.Type>, +ofs: List<&2, Old.Wasm.Func>, +x: U32, +u: Old.Wasm.Type,
  et: {Vd.Wasm.Ctx.types(c) == fts(ots) : List<&2, Sx.Wasm.Functype>},
  ec: {Vd.Wasm.Ctx.funcs(c) == tis(ofs) : List<&2, U32>},
  e: {Old.Wasm.func.type(ots, ofs, x) == Some{u} : Maybe<&2, Old.Wasm.Type>}
) -> {Vd.Wasm.valid.func(c, x) == Some{ft(u)} : Maybe<&2, Sx.Wasm.Functype>}:
  call.of(c, ots, ofs, x, u, Old.Wasm.func.at(ofs, x), {==}, et, ec, e)

# memory x, of index 0, has 32-bit addresses when the first memory has
def mem_sim(mems: List<&2, Sx.Wasm.Memtype>, +x: U32, e1: {has_mem(mems) == True{} : Bool}, e2: {U32.is_zero(x) == True{} : Bool}) ->
  {Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, mems, x)) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}:
  match mems:
    case Nil{}:
      F.ft({Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, Nil{}, x)) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}, e1)
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, +l}, +rest}:
      %Equal.sym(Bool, U32.is_zero(x), True{}, e2) :
        {Vd.Wasm.valid.mem.of(Vd.Wasm.at.if(Sx.Wasm.Memtype, _, Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, l},
          u => Vd.Wasm.at(Sx.Wasm.Memtype, rest, U32.sub(x, 1)))) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
      {==}
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i64{}, l}, rest}:
      F.ft({Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i64{}, l}, rest}, x)) ==
        Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}, e1)

# h >= 1 + k gives k + (h - (1 + k)) = h - 1
def br_if_h(+h: Nat, +k: Nat, e: {Nat.is_ge(h, 1n+k) == True{} : Bool}) -> {Nat.add(k, Nat.sub(h, 1n+k)) == Nat.sub(h, 1n) : Nat}:
  +d = Nat.sub(h, 1n+k)
  %sub_add(h, 1n+k, e) : {Nat.add(k, d) == Nat.sub(_, 1n) : Nat}
  Equal.sym(Nat, Nat.sub(Nat.add(k, d), 0n), Nat.add(k, d), sub_zero(Nat.add(k, d)))

def pick_i32s(loop: Bool, -p: Nat, -q: Nat) ->
  {Bool.pick(List<&2, Sx.Wasm.Valtype>, loop, i32s(p), i32s(q)) == i32s(Bool.pick(Nat, loop, p, q)) : List<&2, Sx.Wasm.Valtype>}:
  match loop:
    case True{}:
      {==}
    case False{}:
      {==}

# instructions that end with q values, or after a branch, end
def res_some(mo: Maybe<&2, Old.Wasm.Height>, -q: Nat, e: {Old.Wasm.valid.is_results(mo, q) == True{} : Bool}) ->
  {Maybe.is_some(&2, Old.Wasm.Height, mo) == True{} : Bool}:
  match mo:
    case None{}:
      F.ft({Maybe.is_some(&2, Old.Wasm.Height, None{}) == True{} : Bool}, e)
    case Some{r}:
      {==}

# a block's instructions that end at the old results q end with its results
def end_sim(+c: Vd.Wasm.Ctx, +q: Nat, +m: Nat, mo: Maybe<&2, Old.Wasm.Height>, e: {Old.Wasm.valid.is_results(mo, q) == True{} : Bool}) ->
  {Vd.Wasm.valid.is_end(c, sims(False{}, m, mo), i32s(q)) == True{} : Bool}:
  match mo:
    case None{}:
      F.ft({Vd.Wasm.valid.is_end(c, sims(False{}, m, None{}), i32s(q)) == True{} : Bool}, e)
    case Some{r}:
      end_ok(c, q, m, r, e)
