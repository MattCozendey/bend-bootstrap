import Base
import ./request.bend as Request
import ../../../Book/impl.bend as B
import ../../Machine/impl.bend as M
import ../../Machine/shared.bend as K
import ../../impl.bend as C
import ../../need_big.bend as N
import ../../img_small.bend as G
import ../Nil/bounded.bend as Bound
import ../Nil/emit.bend as E
import ../impl.bend as F
import ../Nil/impl.bend as I
import ./words.bend as T
import ./install.bend as L

# At tag 6 the payload must agree. Every other token ignores it,
# including unknown tags which make both readers fail.
def token(t: Nat, +xs: List<&2, B.Item>, +x: Word(8n), +y: Word(8n),
  e: {T.pick(Nat.is_eq(t, 6n), x) == T.pick(Nat.is_eq(t, 6n), y) : Word(8n)}) ->
  {B.Book.read.token(t, xs, x) == B.Book.read.token(t, xs, y) : Maybe<List<&2, B.Item>>}:
  match t:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n:
      %e : {B.Book.read.byte(xs, x) == B.Book.read.byte(xs, _) : Maybe<List<&2, B.Item>>}
      {==}
    case 7n: {==}
    case 8n+_: {==}

def step(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), st: Maybe<List<&2, B.Item>>,
  et: {a == c : Word(8n)}, e: {T.pick(T.keep(c), b) == T.pick(T.keep(c), d) : Word(8n)}) ->
  {B.Book.read.step(st, a, b) == B.Book.read.step(st, c, d) : Maybe<List<&2, B.Item>>}:
  match st:
    case None{}: {==}
    case Some{+xs}:
      %Equal.sym(Word(8n), a, c, et) :
        {B.Book.read.token(Word.to_nat(8n, _), xs, b) == B.Book.read.token(Word.to_nat(8n, c), xs, d) : Maybe<List<&2, B.Item>>}
      token(Word.to_nat(8n, c), xs, b, d, e)

def read(input: List<&2, Word(8n)>, template: List<&2, Word(8n)>, st: Maybe<List<&2, B.Item>>,
  h: T.agrees(input, template)) ->
  {B.Book.read.go(input, st) == B.Book.read.go(template, st) : Maybe<List<&2, B.Def>>}:
  match input template:
    case Nil{} Nil{}: {==}
    case Con{+a, Con{+b, +xs}} Con{+c, Con{+d, +ys}}:
      match st:
        case None{}:
          (_, q) = h
          (_, rest) = q
          read(xs, ys, None{}, rest)
        case Some{+items}:
          (et, q) = h
          (e, rest) = q
          %Equal.sym(Maybe<List<&2, B.Item>>, B.Book.read.step(Some{items}, a, b), B.Book.read.step(Some{items}, c, d),
            step(a, b, c, d, Some{items}, et, e)) :
            {B.Book.read.go(xs, _) == B.Book.read.go(ys, B.Book.read.step(Some{items}, c, d)) : Maybe<List<&2, B.Def>>}
          read(xs, ys, B.Book.read.step(Some{items}, c, d), rest)
    case Nil{} Con{_, _}:
      Empty.absurd({B.Book.read.go(input, st) == B.Book.read.go(template, st) : Maybe<List<&2, B.Def>>}, h)
    case Con{_, Nil{}} Nil{}:
      Empty.absurd({B.Book.read.go(input, st) == B.Book.read.go(template, st) : Maybe<List<&2, B.Def>>}, h)
    case Con{_, Nil{}} Con{_, _}:
      Empty.absurd({B.Book.read.go(input, st) == B.Book.read.go(template, st) : Maybe<List<&2, B.Def>>}, h)
    case Con{_, Con{_, _}} Nil{}:
      Empty.absurd({B.Book.read.go(input, st) == B.Book.read.go(template, st) : Maybe<List<&2, B.Def>>}, h)
    case Con{_, Con{_, _}} Con{_, Nil{}}:
      Empty.absurd({B.Book.read.go(input, st) == B.Book.read.go(template, st) : Maybe<List<&2, B.Def>>}, h)

def length(input: List<&2, Word(8n)>, template: List<&2, Word(8n)>, h: T.agrees(input, template)) ->
  {List.length(&2, Word(8n), input) == List.length(&2, Word(8n), template) : Nat}:
  match input template:
    case Nil{} Nil{}: {==}
    case Con{_, Con{_, +xs}} Con{_, Con{_, +ys}}:
      (_, q) = h
      (_, rest) = q
      Equal.cong(Nat, Nat, n => 2n+n, List.length(&2, Word(8n), xs), List.length(&2, Word(8n), ys),
        length(xs, ys, rest))
    case Nil{} Con{_, _}:
      Empty.absurd({List.length(&2, Word(8n), input) == List.length(&2, Word(8n), template) : Nat}, h)
    case Con{_, Nil{}} Nil{}:
      Empty.absurd({List.length(&2, Word(8n), input) == List.length(&2, Word(8n), template) : Nat}, h)
    case Con{_, Nil{}} Con{_, _}:
      Empty.absurd({List.length(&2, Word(8n), input) == List.length(&2, Word(8n), template) : Nat}, h)
    case Con{_, Con{_, _}} Nil{}:
      Empty.absurd({List.length(&2, Word(8n), input) == List.length(&2, Word(8n), template) : Nat}, h)
    case Con{_, Con{_, _}} Con{_, Nil{}}:
      Empty.absurd({List.length(&2, Word(8n), input) == List.length(&2, Word(8n), template) : Nat}, h)

def succ(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(1n+a, 1n+b):
  h

def small(+input: List<&2, Word(8n)>, +template: List<&2, Word(8n)>, h: T.agrees(input, template),
  ok: {M.Img.small(template, 0) == True{} : Bool}) ->
  {M.Img.small(input, 0) == True{} : Bool}:
  +m = U32.to_nat(67108863)
  +l = List.length(&2, Word(8n), template)
  +n = List.length(&2, Word(8n), input)
  +h0 = G.small.le(template, 0, 67108863, {==}, G.le_zero_u32(67108863), ok)
  +h1 = N.le_rw_l(Nat.add(U32.to_nat(0), l), l, m, N.zero_add(l), h0)
  +h2 = N.le_rw_l(l, n, m, Equal.sym(Nat, n, l, length(input, template, h)), h1)
  +h3 = N.le_rw_r(1n+n, 1n+m, N.D(26n, 1n), N.val_M(), succ(n, m, h2))
  Bound.fits(input, M.Img.small(input, 0), h3, {==})

def success(+fuel: Nat, r: Maybe<List<&2, B.Def>>, ok: {L.accepted(r) == True{} : Bool}) ->
  {C.Compiler.fueled(fuel, True{}, r) == E.bytes() : List<&2, Word(8n)>}:
  match r:
    case None{}: Empty.absurd({C.Compiler.fueled(fuel, True{}, None{}) == E.bytes() : List<&2, Word(8n)>}, N.false_ne_true(ok))
    case Some{+ds}:
      %Equal.sym(Bool, L.accepted(Some{ds}), True{}, ok) :
        {C.Compiler.choose(ds, F.Fast.select(I.extend(_, fuel, ds))) == E.bytes() : List<&2, Word(8n)>}
      {==}

def agreement(+input: List<&2, Word(8n)>, +template: List<&2, Word(8n)>,
  +same: T.agrees(input, template), +eligible: {L.eligible(template) == True{} : Bool}) ->
  {Request.dispatch(input) == E.bytes() : List<&2, Word(8n)>}:
  +pass = M.Img.small(template, 0)
  +found = L.accepted(B.Book.read(template))
  +s = small(input, template, same, K.bool.and_l(pass, found, eligible))
  +same_read = read(input, template, Some{[]}, same)
  +ok : {L.accepted(B.Book.read(input)) == True{} : Bool} =
    (%Equal.sym(Maybe<List<&2, B.Def>>, B.Book.read(input), B.Book.read(template), same_read) :
      {L.accepted(_) == True{} : Bool}; K.bool.and_r(pass, found, eligible))
  %Equal.sym(List<&2, Word(8n)>, Request.dispatch(input), C.Compiler.compile(input), Request.accepted(input, ok)) :
    {_ == E.bytes() : List<&2, Word(8n)>}
  %Equal.sym(Bool, M.Img.small(input, 0), True{}, s) :
    {C.Compiler.fueled(C.Compiler.budget(input), _, B.Book.read(input)) == E.bytes() : List<&2, Word(8n)>}
  success(C.Compiler.budget(input), B.Book.read(input), ok)
