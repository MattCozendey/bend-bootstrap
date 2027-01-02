import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/decode.bend as De
import ../impl.bend as Sh
import ../../../../Shared/proofs/numop.bend as Q

# A reader of the words gets the instructions back
# ================================================

def Words() -> Data:
  List<&2, U32>

def Raws() -> Data:
  List<&2, De.Raw>

def Hdr(+op: U32, +n: Nat) -> U32:
  U32.or(U32.shln(U32.inc(U32.from_nat(n)), 16n), op)

def Hdr.one(+op: U32, +n: Nat) -> Bool:
  Bool.and(Bool.not(U32.is_eq(De.U32.shr16(Hdr(op, n)), 0)), Bool.and(Nat.is_eq(U32.to_nat(U32.sub(De.U32.shr16(Hdr(op, n)), 1)), n), Bool.and(U32.is_eq(U32.and(Hdr(op, n), 65535), op), Maybe.is_some(&2, Sx.Opc, Sx.Opc.of(op)))))

# what k says of n. The solver has n as a number then, so it asks k once for all equal n
def Nat.known(n: Nat, k: Nat -> Bool) -> Bool:
  match n:
    case 0n:
      k(0n)
    case 1n+p:
      Nat.known(p, m => k(1n+m))

def nat.known(n: Nat, -k: Nat -> Bool) -> {Nat.known(n, k) == k(n) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat.known(p, m => k(1n+m))

def Ok(ins: List<&2, Sh.Ins>) -> Bool:
  match ins:
    case Nil{}:
      True{}
    case Con{Sh.Ins{+op, +xs}, rest}:
      Bool.and(Nat.known(List.length(&2, U32, xs), n => Hdr.one(op, n)), Ok(rest))

def Raw.add(o: Maybe<&2, Sx.Opc>, xs: Words(), rs: Raws()) -> Raws():
  match o:
    case Some{x}:
      Con{De.Raw{x, xs}, rs}
    case None{}:
      rs

# the instructions as the reader has them, before rs
def Read(ins: List<&2, Sh.Ins>, rs: Raws()) -> Raws():
  match ins:
    case Nil{}:
      rs
    case Con{Sh.Ins{op, xs}, rest}:
      Read(rest, Raw.add(Sx.Opc.of(op), xs, rs))

# how many words they have, before n more
def Len(ins: List<&2, Sh.Ins>, n: Nat) -> Nat:
  match ins:
    case Nil{}:
      n
    case Con{Sh.Ins{_, xs}, rest}:
      Len(rest, 1n+Nat.add(List.length(&2, U32, xs), n))

def len(ins: List<&2, Sh.Ins>, +ws: Words()) -> {List.length(&2, U32, Sh.Ins.words(ins, ws)) == Len(ins, List.length(&2, U32, ws)) : Nat}:
  match ins:
    case Nil{}:
      {==}
    case Con{Sh.Ins{+op, +xs}, +rest}:
      %K.len.app(U32, xs, ws) : {List.length(&2, U32, Sh.Ins.words(rest, Con{Hdr(op, List.length(&2, U32, xs)), List.append(&2, U32, xs, ws)})) == Len(rest, 1n+_) : Nat}
      len(rest, Con{Hdr(op, List.length(&2, U32, xs)), List.append(&2, U32, xs, ws)})

# what the reader makes of the words when an instruction can begin there
def Next(ws: Words()) -> Maybe<&2, Raws()>:
  match ws:
    case Nil{}:
      Some{ws}
    case Con{+w, rest}:
      Bool.pick(Maybe<&2, Raws()>, U32.is_eq(De.U32.shr16(w), 0), None{}, De.Raws.go(rest, U32.to_nat(U32.sub(De.U32.shr16(w), 1)), U32.and(w, 65535), Nil{}))

def con.none(o: Maybe<&2, Sx.Opc>, xs: Words()) -> {De.Raw.con(o, xs, None{}) == None{} : Maybe<&2, Raws()>}:
  match o:
    case None{}:
      {==}
    case Some{_}:
      {==}

def con.pick(b: Bool, +o: Maybe<&2, Sx.Opc>, +xs: Words(), +m: Maybe<&2, Raws()>) ->
  {Bool.pick(Maybe<&2, Raws()>, b, None{}, De.Raw.con(o, xs, m)) == De.Raw.con(o, xs, Bool.pick(Maybe<&2, Raws()>, b, None{}, m)) : Maybe<&2, Raws()>}:
  match b:
    case True{}:
      Equal.sym(Maybe<&2, Raws()>, De.Raw.con(o, xs, None{}), None{}, con.none(o, xs))
    case False{}:
      {==}

def ended(ws: Words(), +n: U32, +xs: Words()) -> {De.Raws.go(ws, 0n, n, xs) == De.Raw.con(Sx.Opc.of(n), xs, Next(ws)) : Maybe<&2, Raws()>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      con.pick(U32.is_eq(De.U32.shr16(w), 0), Sx.Opc.of(n), xs, De.Raws.go(rest, U32.to_nat(U32.sub(De.U32.shr16(w), 1)), U32.and(w, 65535), Nil{}))

def operands(xs: Words(), +ws: Words(), +op: U32, +acc: Words()) ->
  {De.Raws.go(List.append(&2, U32, xs, ws), List.length(&2, U32, xs), op, acc) == De.Raws.go(ws, 0n, op, K.rev(U32, xs, acc)) : Maybe<&2, Raws()>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      operands(rest, ws, op, Con{x, acc})

def added(o: Maybe<&2, Sx.Opc>, +xs: Words(), +rs: Raws(), h: K.Yes(Maybe.is_some(&2, Sx.Opc, o))) ->
  {De.Raw.con(o, K.rev(U32, xs, Nil{}), Some{rs}) == Some{Raw.add(o, xs, rs)} : Maybe<&2, Raws()>}:
  match o:
    case None{}:
      K.ff({o == Some{rs} : Maybe<&2, Raws()>}, h)
    case Some{+x}:
      Equal.cong(Words(), Maybe<&2, Raws()>, ys => Some{Con{De.Raw{x, ys}, rs}}, K.rev(U32, K.rev(U32, xs, Nil{}), Nil{}), xs,
        (%K.app.nil(U32, xs) : {K.rev(U32, K.rev(U32, xs, Nil{}), Nil{}) == _ : Words()}; K.rev.rev(U32, xs, Nil{}, Nil{})))

def next(ins: List<&2, Sh.Ins>, +ws: Words(), +rs: Raws(), +h: K.Yes(Ok(ins)), e: {Next(ws) == Some{rs} : Maybe<&2, Raws()>}) ->
  {Next(Sh.Ins.words(ins, ws)) == Some{Read(ins, rs)} : Maybe<&2, Raws()>}:
  match ins:
    case Nil{}:
      e
    case Con{Sh.Ins{+op, +xs}, +rest}:
      -t4 = De.Raws.go(ws, 0n, op, K.rev(U32, xs, Nil{}))
      +t1 = Raw.add(Sx.Opc.of(op), xs, rs)
      +n = List.length(&2, U32, xs)
      +t2 = De.U32.shr16(Hdr(op, n))
      +b = Nat.known(n, m => Hdr.one(op, m))
      next(rest, Con{Hdr(op, n), List.append(&2, U32, xs, ws)}, t1, K.and.r(b, Ok(rest), h),
        (+n2 = List.length(&2, U32, xs); +b1 = Bool.not(U32.is_eq(t2, 0)); +b2 = Nat.is_eq(U32.to_nat(U32.sub(t2, 1)), n2); +b3 = U32.is_eq(U32.and(Hdr(op, n), 65535), op); +b4 = Maybe.is_some(&2, Sx.Opc, Sx.Opc.of(op)); -t3 = Bool.and(b3, b4); +h2 = K.and.r(b1, Bool.and(b2, t3), (%nat.known(n, m => Hdr.one(op, m)) : {_ == True{} : Bool}; K.and.l(b, Ok(rest), h))); +h3 = K.and.r(b2, t3, h2); %Equal.sym(Bool, U32.is_eq(t2, 0), False{}, K.not_has(U32.is_eq(t2, 0), K.and.l(b1, Bool.and(b2, t3), (%nat.known(n, m => Hdr.one(op, m)) : {_ == True{} : Bool}; K.and.l(b, Ok(rest), h))))) : {Bool.pick(Maybe<&2, Raws()>, _, None{}, De.Raws.go(List.append(&2, U32, xs, ws), U32.to_nat(U32.sub(t2, 1)), U32.and(Hdr(op, n), 65535), Nil{})) == Some{t1} : Maybe<&2, Raws()>}; %Equal.sym(Nat, U32.to_nat(U32.sub(t2, 1)), n2, K.eq.nat(U32.to_nat(U32.sub(t2, 1)), n2, K.and.l(b2, t3, h2))) : {De.Raws.go(List.append(&2, U32, xs, ws), _, U32.and(Hdr(op, n), 65535), Nil{}) == Some{t1} : Maybe<&2, Raws()>}; %Equal.sym(U32, U32.and(Hdr(op, n), 65535), op, Q.eq.of(U32.and(Hdr(op, n), 65535), op, K.and.l(b3, b4, h3))) : {De.Raws.go(List.append(&2, U32, xs, ws), n2, _, Nil{}) == Some{t1} : Maybe<&2, Raws()>}; %Equal.sym(Maybe<&2, Raws()>, De.Raws.go(List.append(&2, U32, xs, ws), n2, op, Nil{}), t4, operands(xs, ws, op, Nil{})) : {_ == Some{t1} : Maybe<&2, Raws()>}; %Equal.sym(Maybe<&2, Raws()>, t4, De.Raw.con(Sx.Opc.of(op), K.rev(U32, xs, Nil{}), Next(ws)), ended(ws, op, K.rev(U32, xs, Nil{}))) : {_ == Some{t1} : Maybe<&2, Raws()>}; %Equal.sym(Maybe<&2, Raws()>, Next(ws), Some{rs}, e) : {De.Raw.con(Sx.Opc.of(op), K.rev(U32, xs, Nil{}), _) == Some{t1} : Maybe<&2, Raws()>}; added(Sx.Opc.of(op), xs, rs, K.and.r(b3, b4, h3))))

# The first instruction that the reader gives ins none: it has the number 0
def raws(+ins: List<&2, Sh.Ins>, h: K.Yes(Ok(ins))) ->
  {De.Module.raws(Sh.Ins.words(ins, Nil{})) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Read(ins, Nil{})}} : Maybe<&2, Raws()>}:
  +t1 = Sh.Ins.words(ins, Nil{})
  %Equal.sym(Maybe<&2, Raws()>, De.Raws.go(t1, 0n, 0, Nil{}), De.Raw.con(Sx.Opc.of(0), Nil{}, Next(t1)), ended(t1, 0, Nil{})) :
    {_ == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Read(ins, Nil{})}} : Maybe<&2, Raws()>}
  %Equal.sym(Maybe<&2, Raws()>, Next(t1), Some{Read(ins, Nil{})}, next(ins, Nil{}, Nil{}, h, {==})) :
    {De.Raw.con(Sx.Opc.of(0), Nil{}, _) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Read(ins, Nil{})}} : Maybe<&2, Raws()>}
  {==}
