import Base
import ../../../../Shared/num/int.bend as I
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/value.bend as Vl
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./steps.bend as Sp
import ./spot.bend as Pl
import ../../../../Shared/proofs/nums.bend as Nu

# The operations of SPIR-V are those of a shader
# ==============================================

def Lits(m: Maybe<&2, U32>) -> Maybe<&2, Sx.Val>:
  Maybe.map(&2, U32, Sx.Val, x => Sp.Lit(x), m)

def Test(o: Sh.Bin, x: U32, y: U32) -> Bool:
  match o:
    case Sh.Bin.eq{}:
      U32.is_eq(x, y)
    case Sh.Bin.ne{}:
      U32.is_ne(x, y)
    case Sh.Bin.lt{}:
      U32.is_lt(x, y)
    case Sh.Bin.ge{}:
      U32.is_ge(x, y)
    case _:
      False{}

# what the instruction gives: a bool when the operation is a test
def Gives(is_test: Bool, o: Sh.Bin, +x: U32, +y: U32) -> Maybe<&2, Sx.Val>:
  match is_test:
    case True{}:
      Some{Sx.Val.bool{Test(o, x, y)}}
    case False{}:
      Lits(Me.Bin.eval(o, x, y))

def div.no(b: Bool, -x: Word(Nu.n32()), -k: Nat) -> {Vl.Int.shift.if(Nu.n32(), b, Sx.Opc.UDiv{}, x, k) == None{} : Maybe<&2, Word(Nu.n32())>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def mod.no(b: Bool, -x: Word(Nu.n32()), -k: Nat) -> {Vl.Int.shift.if(Nu.n32(), b, Sx.Opc.UMod{}, x, k) == None{} : Maybe<&2, Word(Nu.n32())>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# what an operation on integers gives, when nothing else would
def only(m: Maybe<&2, Word(Nu.n32())>, -s: Maybe<&2, Word(Nu.n32())>, h: {s == None{} : Maybe<&2, Word(Nu.n32())>}) ->
  {Maybe.or(&2, Sx.Val, Vl.Val.of_word32(m), Maybe.or(&2, Sx.Val, Vl.Val.of_bool(None{}), Vl.Val.of_word32(s))) == Lits(Me.Of(m)) : Maybe<&2, Sx.Val>}:
  match m:
    case Some{w}:
      {==}
    case None{}:
      %Equal.sym(Maybe<&2, Word(Nu.n32())>, s, None{}, h) : {Vl.Val.of_word32(_) == None{} : Maybe<&2, Sx.Val>}
      {==}

def shifted(m: Maybe<&2, Word(Nu.n32())>) -> {Vl.Val.of_word32(m) == Lits(Me.Of(m)) : Maybe<&2, Sx.Val>}:
  match m:
    case Some{w}:
      {==}
    case None{}:
      {==}

def bin(o: Sh.Bin, x: U32, y: U32, -t: Sx.Ty, -exact: Bool) ->
  {Vl.Val.apply(Tt.Bin.opc(o), [Sp.Lit(x), Sp.Lit(y)], Nil{}, t, exact) == Gives(Sh.Bin.is_test(o), o, x, y) : Maybe<&2, Sx.Val>}:
  match o x y:
    case Sh.Bin.add{} U32{+a} U32{+b}:
      {==}
    case Sh.Bin.sub{} U32{+a} U32{+b}:
      {==}
    case Sh.Bin.mul{} U32{+a} U32{+b}:
      {==}
    case Sh.Bin.div{} U32{+a} U32{+b}:
      only(I.Int.div_u(Nu.n32(), a, b), Vl.Int.shift(Nu.n32(), Sx.Opc.UDiv{}, a, Word.to_nat(Nu.n32(), b)), div.no(Nat.is_lt(Word.to_nat(Nu.n32(), b), Nu.n32()), a, Word.to_nat(Nu.n32(), b)))
    case Sh.Bin.mod{} U32{+a} U32{+b}:
      only(I.Int.rem_u(Nu.n32(), a, b), Vl.Int.shift(Nu.n32(), Sx.Opc.UMod{}, a, Word.to_nat(Nu.n32(), b)), mod.no(Nat.is_lt(Word.to_nat(Nu.n32(), b), Nu.n32()), a, Word.to_nat(Nu.n32(), b)))
    case Sh.Bin.and{} U32{+a} U32{+b}:
      {==}
    case Sh.Bin.or{} U32{+a} U32{+b}:
      {==}
    case Sh.Bin.xor{} U32{+a} U32{+b}:
      {==}
    case Sh.Bin.shl{} U32{+a} U32{+b}:
      shifted(Vl.Int.shift(Nu.n32(), Sx.Opc.ShiftLeftLogical{}, a, Word.to_nat(Nu.n32(), b)))
    case Sh.Bin.shr{} U32{+a} U32{+b}:
      shifted(Vl.Int.shift(Nu.n32(), Sx.Opc.ShiftRightLogical{}, a, Word.to_nat(Nu.n32(), b)))
    case Sh.Bin.eq{} U32{+a} U32{+b}:
      {==}
    case Sh.Bin.ne{} U32{+a} U32{+b}:
      {==}
    case Sh.Bin.lt{} U32{+a} U32{+b}:
      {==}
    case Sh.Bin.ge{} U32{+a} U32{+b}:
      {==}

# a test gives 1 or 0
def test(o: Sh.Bin, -x: U32, -y: U32, h: {Sh.Bin.is_test(o) == True{} : Bool}) -> {Me.Bin.eval(o, x, y) == Some{Me.Bit(Test(o, x, y))} : Maybe<&2, U32>}:
  match o:
    case Sh.Bin.eq{}:
      {==}
    case Sh.Bin.ne{}:
      {==}
    case Sh.Bin.lt{}:
      {==}
    case Sh.Bin.ge{}:
      {==}
    case Sh.Bin.add{}:
      Pl.no({Me.Bin.eval(Sh.Bin.add{}, x, y) == Some{0} : Maybe<&2, U32>}, h)
    case Sh.Bin.sub{}:
      Pl.no({Me.Bin.eval(Sh.Bin.sub{}, x, y) == Some{0} : Maybe<&2, U32>}, h)
    case Sh.Bin.mul{}:
      Pl.no({Me.Bin.eval(Sh.Bin.mul{}, x, y) == Some{0} : Maybe<&2, U32>}, h)
    case Sh.Bin.div{}:
      Pl.no({Me.Bin.eval(Sh.Bin.div{}, x, y) == Some{0} : Maybe<&2, U32>}, h)
    case Sh.Bin.mod{}:
      Pl.no({Me.Bin.eval(Sh.Bin.mod{}, x, y) == Some{0} : Maybe<&2, U32>}, h)
    case Sh.Bin.and{}:
      Pl.no({Me.Bin.eval(Sh.Bin.and{}, x, y) == Some{0} : Maybe<&2, U32>}, h)
    case Sh.Bin.or{}:
      Pl.no({Me.Bin.eval(Sh.Bin.or{}, x, y) == Some{0} : Maybe<&2, U32>}, h)
    case Sh.Bin.xor{}:
      Pl.no({Me.Bin.eval(Sh.Bin.xor{}, x, y) == Some{0} : Maybe<&2, U32>}, h)
    case Sh.Bin.shl{}:
      Pl.no({Me.Bin.eval(Sh.Bin.shl{}, x, y) == Some{0} : Maybe<&2, U32>}, h)
    case Sh.Bin.shr{}:
      Pl.no({Me.Bin.eval(Sh.Bin.shr{}, x, y) == Some{0} : Maybe<&2, U32>}, h)

def select(b: Bool, x: U32, y: U32, -t: Sx.Ty, -exact: Bool) ->
  {Vl.Val.apply(Sx.Opc.Select{}, [Sx.Val.bool{b}, Sp.Lit(x), Sp.Lit(y)], Nil{}, t, exact) == Some{Sp.Lit(Bool.pick(U32, b, x, y))} : Maybe<&2, Sx.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ones(x: U32, -k: Sx.Ty, -exact: Bool) -> {Vl.Val.apply(Sx.Opc.BitCount{}, [Sp.Lit(x)], Nil{}, k, exact) == Some{Sp.Lit(Me.Ones(x))} : Maybe<&2, Sx.Val>}:
  match x:
    case U32{w}:
      {==}

def extract(-v: Sx.Val, -more: List<&2, Sx.Val>, -t: Sx.Ty, -exact: Bool) ->
  {Vl.Val.apply(Sx.Opc.CompositeExtract{}, [Sx.Val.parts{Con{v, more}}], [0], t, exact) == Some{v} : Maybe<&2, Sx.Val>}:
  {==}

# whether a word is not 0
def not_zero(x: U32, -t: Sx.Ty, -exact: Bool) ->
  {Vl.Val.apply(Sx.Opc.INotEqual{}, [Sp.Lit(x), Sp.Lit(0)], Nil{}, t, exact) == Some{Sx.Val.bool{U32.is_ne(x, 0)}} : Maybe<&2, Sx.Val>}:
  match x:
    case U32{w}:
      {==}
