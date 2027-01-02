# Facts about Wasm: rules of the validator
# ========================================
#
# What the validator does with each instruction of our code, as an equation: the
# code Con{i, r} on the left, r on the right. An operand of ours has 64 bits or
# 32, a Bool. All locals of a function of ours, and its result, are as wide as
# each other (w): 64 bits, but 32 in the two functions that the host calls.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/valid.bend as Vd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ./index.bend as I
import ./code.bend as C
import ./items.bend as It
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/num/int.bend as Int
import ./terms.bend as Te

# Contexts
# --------

# what the validator knows of a module of ours: its types and the type of each
# function; the limits of its table and of its memory; how many globals it has;
# and what ref.func may name
type Cn is Data:
  Cn{ts: List<&2, It.Ty>, canon: List<&2, U32>, fs: List<&2, U32>, tl: Sx.Wasm.Limits, ml: Sx.Wasm.Limits, g: Nat, refs: List<&2, U32>}

def Global() -> Sx.Wasm.Globaltype:
  Sx.Wasm.Globaltype{True{}, C.i64()}

# in a function whose result is w wide, inside the labels lb
def Cx(n: Cn, +w: Bool, lb: List<&2, List<&2, Sx.Wasm.Valtype>>) -> Vd.Wasm.Ctx:
  match n:
    case Cn{ts, canon, fs, tl, ml, g, refs}:
      Vd.Wasm.Ctx{It.Tys.types(ts), canon, fs, [Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i32{}, tl, True{}, Sx.Wasm.Heaptype.func{}}], [Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, ml}, It.Far()],
        List.replicate(Sx.Wasm.Globaltype, g, Global()), Nil{}, [Sx.Wasm.Valtype.ref{False{}, Sx.Wasm.Heaptype.func{}}], 0, refs, lb, [It.Width.type(w)]}

# operands, top first
def O(b: Bool) -> Vd.Wasm.Operand:
  Vd.Wasm.Operand.val{It.Width.type(b)}

def Os(vs: List<&2, Bool>) -> List<&2, Vd.Wasm.Operand>:
  match vs:
    case Nil{}:
      vs
    case Con{b, rest}:
      Con{O(b), Os(rest)}

# k locals
def Local(w: Bool) -> Vd.Wasm.Local:
  Vd.Wasm.Local{True{}, It.Width.type(w)}

def Ls(w: Bool, k: Nat) -> List<&2, Vd.Wasm.Local>:
  List.replicate(Vd.Wasm.Local, k, Local(w))

def St(+w: Bool, vs: List<&2, Bool>, k: Nat) -> Vd.Wasm.Stack:
  Vd.Wasm.Stack{Os(vs), False{}, Ls(w, k)}

# where the code ended
def Dead(+w: Bool, k: Nat) -> Vd.Wasm.Stack:
  Vd.Wasm.Stack{Nil{}, True{}, Ls(w, k)}

def Code() -> Data:
  List<&2, Sx.Wasm.Instr>

def go(r: Code(), +n: Cn, +w: Bool, +lb: List<&2, List<&2, Sx.Wasm.Valtype>>, s: Vd.Wasm.Stack) -> Maybe<&2, Vd.Wasm.Stack>:
  Vd.Wasm.valid.go(r, Cx(n, w, lb), s)

def rep.at(-A: Data, +x: A, +k: Nat, +i: U32, +h: K.Yes(Nat.is_lt(U32.to_nat(i), k))) -> {Vd.Wasm.at(A, List.replicate(A, k, x), i) == Some{x} : Maybe<&2, A>}:
  %U321.back(i) : {Vd.Wasm.at(A, List.replicate(A, k, x), _) == Some{x} : Maybe<&2, A>}
  %I.get.rep(A, k, x, U32.to_nat(i), h) : {Vd.Wasm.at(A, List.replicate(A, k, x), U32.from_nat(U32.to_nat(i))) == _ : Maybe<&2, A>}
  I.vat(A, List.replicate(A, k, x), U32.to_nat(i), Dou.fits.u32(i))

def rep.put(-A: Data, +x: A, +k: Nat, +i: U32, +h: K.Yes(Nat.is_lt(U32.to_nat(i), k))) -> {Vd.Wasm.put(A, List.replicate(A, k, x), i, x) == List.replicate(A, k, x) : List<&2, A>}:
  %U321.back(i) : {Vd.Wasm.put(A, List.replicate(A, k, x), _, x) == List.replicate(A, k, x) : List<&2, A>}
  %I.set.same(A, List.replicate(A, k, x), U32.to_nat(i), x, I.get.rep(A, k, x, U32.to_nat(i), h)) : {Vd.Wasm.put(A, List.replicate(A, k, x), U32.from_nat(U32.to_nat(i)), x) == _ : List<&2, A>}
  I.vput(A, List.replicate(A, k, x), U32.to_nat(i), x, Dou.fits.u32(i))

# Instructions
# ------------

def const64(-x: Word(64n), n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{x}}, r}, n, w, lb, St(w, vs, k)) == go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{_, _, _, _, _, _, _}:
      {==}

def const32(-x: U32, n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{x}}, r}, n, w, lb, St(w, vs, k)) == go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{_, _, _, _, _, _, _}:
      {==}

def drop(-b: Bool, n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{C.Op.instr(C.Op.drop{}), r}, n, w, lb, St(w, Con{b, vs}, k)) == go(r, n, w, lb, St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{_, _, _, _, _, _, _}:
      {==}

# of two operands of 64 bits
def select(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{C.Op.instr(C.Op.select{}), r}, n, w, lb, St(w, Con{False{}, Con{True{}, Con{True{}, vs}}}, k)) == go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{_, _, _, _, _, _, _}:
      {==}

def eqz(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{C.Op.instr(C.Op.eqz{}), r}, n, w, lb, St(w, Con{True{}, vs}, k)) == go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{_, _, _, _, _, _, _}:
      {==}

def eqz32(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{C.Op.instr(C.Op.eqz32{}), r}, n, w, lb, St(w, Con{False{}, vs}, k)) == go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{_, _, _, _, _, _, _}:
      {==}

def wrap(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{C.Op.instr(C.Op.wrap{}), r}, n, w, lb, St(w, Con{True{}, vs}, k)) == go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{_, _, _, _, _, _, _}:
      {==}

def un(-o: Sx.Wasm.Unop, n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), h: K.Yes(Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o))) ->
  {go(Con{C.Op.instr(C.Op.un{o}), r}, n, w, lb, St(w, Con{True{}, vs}, k)) == go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      %Equal.sym(Bool, Vd.Wasm.valid.is_unop(Sx.Wasm.Numtype.i64{}, o), True{}, h) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.when(Sx.Wasm.Functype, _, Vd.Wasm.valid.op(1n, Sx.Wasm.Numtype.i64{}, Sx.Wasm.Numtype.i64{})), St(w, Con{True{}, vs}, k)), s => go(r, n, w, lb, s)) ==
          go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}
      {==}

def bin(-o: Sx.Wasm.Binop, n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), h: K.Yes(Vd.Wasm.valid.is_binop(True{}, o))) ->
  {go(Con{C.Op.instr(C.Op.bin{o}), r}, n, w, lb, St(w, Con{True{}, Con{True{}, vs}}, k)) == go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      %Equal.sym(Bool, Vd.Wasm.valid.is_binop(True{}, o), True{}, h) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.when(Sx.Wasm.Functype, _, Vd.Wasm.valid.op(2n, Sx.Wasm.Numtype.i64{}, Sx.Wasm.Numtype.i64{})), St(w, Con{True{}, Con{True{}, vs}}, k)), s => go(r, n, w, lb, s)) ==
          go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}
      {==}

def rel(-o: Sx.Wasm.Relop, n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), h: K.Yes(Vd.Wasm.valid.is_relop(True{}, o))) ->
  {go(Con{C.Op.instr(C.Op.rel{o}), r}, n, w, lb, St(w, Con{True{}, Con{True{}, vs}}, k)) == go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      %Equal.sym(Bool, Vd.Wasm.valid.is_relop(True{}, o), True{}, h) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.when(Sx.Wasm.Functype, _, Vd.Wasm.valid.op(2n, Sx.Wasm.Numtype.i64{}, Sx.Wasm.Numtype.i32{})), St(w, Con{True{}, Con{True{}, vs}}, k)), s => go(r, n, w, lb, s)) ==
          go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}
      {==}

def bin32(-o: Sx.Wasm.Binop, n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), h: K.Yes(Vd.Wasm.valid.is_binop(True{}, o))) ->
  {go(Con{C.Op.instr(C.Op.bin32{o}), r}, n, w, lb, St(w, Con{False{}, Con{False{}, vs}}, k)) == go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      %Equal.sym(Bool, Vd.Wasm.valid.is_binop(True{}, o), True{}, h) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.when(Sx.Wasm.Functype, _, Vd.Wasm.valid.op(2n, Sx.Wasm.Numtype.i32{}, Sx.Wasm.Numtype.i32{})), St(w, Con{False{}, Con{False{}, vs}}, k)), s => go(r, n, w, lb, s)) ==
          go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}
      {==}

def rel32(-o: Sx.Wasm.Relop, n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), h: K.Yes(Vd.Wasm.valid.is_relop(True{}, o))) ->
  {go(Con{C.Op.instr(C.Op.rel32{o}), r}, n, w, lb, St(w, Con{False{}, Con{False{}, vs}}, k)) == go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      %Equal.sym(Bool, Vd.Wasm.valid.is_relop(True{}, o), True{}, h) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.when(Sx.Wasm.Functype, _, Vd.Wasm.valid.op(2n, Sx.Wasm.Numtype.i32{}, Sx.Wasm.Numtype.i32{})), St(w, Con{False{}, Con{False{}, vs}}, k)), s => go(r, n, w, lb, s)) ==
          go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}
      {==}

def extend(s: Bool, n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{C.Op.instr(C.Op.extend{s}), r}, n, w, lb, St(w, Con{False{}, vs}, k)) == go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match s n:
    case True{} Cn{_, _, _, _, _, _, _}:
      {==}
    case False{} Cn{_, _, _, _, _, _, _}:
      {==}

# Locals and globals
# ------------------

def InLocals(i: U32, k: Nat) -> Data:
  K.Yes(Nat.is_lt(U32.to_nat(i), k))

def get(+i: U32, n: Cn, w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, +k: Nat, -r: Code(), +h: InLocals(i, k)) ->
  {go(Con{Sx.Wasm.Instr.local_get{i}, r}, n, w, lb, St(w, vs, k)) == go(r, n, w, lb, St(w, Con{w, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n w:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs} +w0:
      Equal.cong(Maybe<&2, Vd.Wasm.Local>, Maybe<&2, Vd.Wasm.Stack>, l => Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_get.of(l, St(w0, vs, k)), s => go(r, n, w0, lb, s)),
        Vd.Wasm.at(Vd.Wasm.Local, Ls(w0, k), i), Some{Local(w0)}, rep.at(Vd.Wasm.Local, Local(w0), k, i, h))

def set(+i: U32, n: Cn, w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, +k: Nat, -r: Code(), +h: InLocals(i, k)) ->
  {go(Con{Sx.Wasm.Instr.local_set{i}, r}, n, w, lb, St(w, Con{w, vs}, k)) == go(r, n, w, lb, St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n w:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs} True{}:
      +cn = {n : Cn}
      %Equal.sym(Maybe<&2, Vd.Wasm.Local>, Vd.Wasm.at(Vd.Wasm.Local, Ls(w, k), i), Some{Local(w)}, rep.at(Vd.Wasm.Local, Local(w), k, i, h)) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_set.of(Cx(cn, w, lb), _, St(w, Con{w, vs}, k), i, False{}), s => go(r, cn, w, lb, s)) == go(r, cn, w, lb, St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}
      Equal.cong(List<&2, Vd.Wasm.Local>, Maybe<&2, Vd.Wasm.Stack>, l => go(r, cn, w, lb, Vd.Wasm.Stack{Os(vs), False{}, l}),
        Vd.Wasm.put(Vd.Wasm.Local, Ls(w, k), i, Local(w)), Ls(w, k), rep.put(Vd.Wasm.Local, Local(w), k, i, h))
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs} False{}:
      +cn = {n : Cn}
      %Equal.sym(Maybe<&2, Vd.Wasm.Local>, Vd.Wasm.at(Vd.Wasm.Local, Ls(w, k), i), Some{Local(w)}, rep.at(Vd.Wasm.Local, Local(w), k, i, h)) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_set.of(Cx(cn, w, lb), _, St(w, Con{w, vs}, k), i, w), s => go(r, cn, w, lb, s)) == go(r, cn, w, lb, St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}
      Equal.cong(List<&2, Vd.Wasm.Local>, Maybe<&2, Vd.Wasm.Stack>, l => go(r, cn, w, lb, Vd.Wasm.Stack{Os(vs), w, l}),
        Vd.Wasm.put(Vd.Wasm.Local, Ls(w, k), i, Local(w)), Ls(w, k), rep.put(Vd.Wasm.Local, Local(w), k, i, h))

def tee(+i: U32, n: Cn, w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, +k: Nat, -r: Code(), +h: InLocals(i, k)) ->
  {go(Con{Sx.Wasm.Instr.local_tee{i}, r}, n, w, lb, St(w, Con{w, vs}, k)) == go(r, n, w, lb, St(w, Con{w, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n w:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs} True{}:
      +cn = {n : Cn}
      %Equal.sym(Maybe<&2, Vd.Wasm.Local>, Vd.Wasm.at(Vd.Wasm.Local, Ls(w, k), i), Some{Local(w)}, rep.at(Vd.Wasm.Local, Local(w), k, i, h)) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_set.of(Cx(cn, w, lb), _, St(w, Con{w, vs}, k), i, w), s => go(r, cn, w, lb, s)) == go(r, cn, w, lb, St(w, Con{w, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}
      Equal.cong(List<&2, Vd.Wasm.Local>, Maybe<&2, Vd.Wasm.Stack>, l => go(r, cn, w, lb, Vd.Wasm.Stack{Os(Con{w, vs}), False{}, l}),
        Vd.Wasm.put(Vd.Wasm.Local, Ls(w, k), i, Local(w)), Ls(w, k), rep.put(Vd.Wasm.Local, Local(w), k, i, h))
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs} False{}:
      +cn = {n : Cn}
      %Equal.sym(Maybe<&2, Vd.Wasm.Local>, Vd.Wasm.at(Vd.Wasm.Local, Ls(w, k), i), Some{Local(w)}, rep.at(Vd.Wasm.Local, Local(w), k, i, h)) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_set.of(Cx(cn, w, lb), _, St(w, Con{w, vs}, k), i, True{}), s => go(r, cn, w, lb, s)) == go(r, cn, w, lb, St(w, Con{w, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}
      Equal.cong(List<&2, Vd.Wasm.Local>, Maybe<&2, Vd.Wasm.Stack>, l => go(r, cn, w, lb, Vd.Wasm.Stack{Os(Con{w, vs}), w, l}),
        Vd.Wasm.put(Vd.Wasm.Local, Ls(w, k), i, Local(w)), Ls(w, k), rep.put(Vd.Wasm.Local, Local(w), k, i, h))

# the module has the global i
def InGlobals(i: U32, n: Cn) -> Data:
  match n:
    case Cn{_, _, _, _, _, g, _}:
      K.Yes(Nat.is_lt(U32.to_nat(i), g))

def reg(+i: U32, n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), h: InGlobals(i, n)) ->
  {go(Con{Sx.Wasm.Instr.global_get{i}, r}, n, w, lb, St(w, vs, k)) == go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      Equal.cong(Maybe<&2, Sx.Wasm.Globaltype>, Maybe<&2, Vd.Wasm.Stack>, l => Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.global_get.of(l), St(w, vs, k)), s => go(r, n, w, lb, s)),
        Vd.Wasm.at(Sx.Wasm.Globaltype, List.replicate(Sx.Wasm.Globaltype, g, Global()), i), Some{Global()}, rep.at(Sx.Wasm.Globaltype, Global(), g, i, h))

def reg_set(+i: U32, n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), h: InGlobals(i, n)) ->
  {go(Con{Sx.Wasm.Instr.global_set{i}, r}, n, w, lb, St(w, Con{True{}, vs}, k)) == go(r, n, w, lb, St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      Equal.cong(Maybe<&2, Sx.Wasm.Globaltype>, Maybe<&2, Vd.Wasm.Stack>, l => Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.global_set.of(l), St(w, Con{True{}, vs}, k)), s => go(r, n, w, lb, s)),
        Vd.Wasm.at(Sx.Wasm.Globaltype, List.replicate(Sx.Wasm.Globaltype, g, Global()), i), Some{Global()}, rep.at(Sx.Wasm.Globaltype, Global(), g, i, h))

# Memory
# ------

def offset(+o: U32) -> K.Yes(Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, H.W64(0, o))):
  -t1 = Int.Int.is_lt_u(64n, H.W64(0, o), H.W64(1, 0))
  %Equal.sym(Bool, U32.is_lt(0, 1), Bool.not(U32.is_ge(0, 1)), H.lt.ge(U32.cmp(0, 1))) : {t1 == _ : Bool}
  %H.is_ge.hi(0, o, 1) : {t1 == Bool.not(_) : Bool}
  H.lt.ge(Word.cmp(64n, H.W64(0, o), H.W64(1, 0)))

def aligned8() -> K.Yes(Vd.Wasm.valid.is_align(3, 64n)):
  {==}

def aligned1() -> K.Yes(Vd.Wasm.valid.is_align(0, 8n)):
  {==}

def arg8.is(-o: U32) -> {Sx.Wasm.Memarg{0, 3, H.W64(0, o)} == C.arg8(o) : Sx.Wasm.Memarg}:
  {==}

def arg1.is() -> {Sx.Wasm.Memarg{0, 0, H.W64(0, 0)} == C.arg1() : Sx.Wasm.Memarg}:
  {==}

# an access of b bits, for any memarg: the kernel in Lean computes is_align and is_offset of a
# number anew at each place of a goal with a variable
def load.at(+pk: Maybe<&2, Sx.Wasm.Pack>, +b: Nat, +al: U32, +off: Word(64n), n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), ep: {Vd.Wasm.valid.pack(Sx.Wasm.Numtype.i64{}, Vd.Wasm.valid.pack.bits(pk)) == Some{b} : Maybe<&2, Nat>},
  ea: K.Yes(Vd.Wasm.valid.is_align(al, b)), eo: K.Yes(Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, off))) ->
  {go(Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, pk, Sx.Wasm.Memarg{0, al, off}}, r}, n, w, lb, St(w, Con{False{}, vs}, k)) == go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      -t3 = St(w, Con{False{}, vs}, k)
      -t2 = Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, off)
      -t1 = go(r, n, w, lb, St(w, Con{True{}, vs}, k))
      %Equal.sym(Maybe<&2, Nat>, Vd.Wasm.valid.pack(Sx.Wasm.Numtype.i64{}, Vd.Wasm.valid.pack.bits(pk)), Some{b}, ep) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.memop(Cx(n, w, lb), Sx.Wasm.Memarg{0, al, off}, _, at => Sx.Wasm.Functype{[at], [Te.num.i64()]}), t3), s => go(r, n, w, lb, s)) ==
          t1 : Maybe<&2, Vd.Wasm.Stack>}
      %Equal.sym(Bool, Vd.Wasm.valid.is_align(al, b), True{}, ea) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.when(Sx.Wasm.Functype, Bool.and(_, t2), Sx.Wasm.Functype{[Vd.Wasm.valid.i32()], [Te.num.i64()]}), t3), s => go(r, n, w, lb, s)) ==
          t1 : Maybe<&2, Vd.Wasm.Stack>}
      %Equal.sym(Bool, t2, True{}, eo) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.when(Sx.Wasm.Functype, _, Sx.Wasm.Functype{[Vd.Wasm.valid.i32()], [Te.num.i64()]}), t3), s => go(r, n, w, lb, s)) ==
          t1 : Maybe<&2, Vd.Wasm.Stack>}
      {==}

def store.at(+pk: Maybe<&2, Nat>, +b: Nat, +al: U32, +off: Word(64n), n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), ep: {Vd.Wasm.valid.pack(Sx.Wasm.Numtype.i64{}, pk) == Some{b} : Maybe<&2, Nat>},
  ea: K.Yes(Vd.Wasm.valid.is_align(al, b)), eo: K.Yes(Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, off))) ->
  {go(Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, pk, Sx.Wasm.Memarg{0, al, off}}, r}, n, w, lb, St(w, Con{True{}, Con{False{}, vs}}, k)) == go(r, n, w, lb, St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      -t3 = Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, off)
      -t2 = go(r, n, w, lb, St(w, vs, k))
      -t1 = St(w, Con{True{}, Con{False{}, vs}}, k)
      %Equal.sym(Maybe<&2, Nat>, Vd.Wasm.valid.pack(Sx.Wasm.Numtype.i64{}, pk), Some{b}, ep) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.memop(Cx(n, w, lb), Sx.Wasm.Memarg{0, al, off}, _, at => Sx.Wasm.Functype{[at, Te.num.i64()], []}), t1), s => go(r, n, w, lb, s)) ==
          t2 : Maybe<&2, Vd.Wasm.Stack>}
      %Equal.sym(Bool, Vd.Wasm.valid.is_align(al, b), True{}, ea) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.when(Sx.Wasm.Functype, Bool.and(_, t3), Sx.Wasm.Functype{[Vd.Wasm.valid.i32(), Te.num.i64()], []}), t1), s => go(r, n, w, lb, s)) ==
          t2 : Maybe<&2, Vd.Wasm.Stack>}
      %Equal.sym(Bool, t3, True{}, eo) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(Cx(n, w, lb), Vd.Wasm.valid.when(Sx.Wasm.Functype, _, Sx.Wasm.Functype{[Vd.Wasm.valid.i32(), Te.num.i64()], []}), t1), s => go(r, n, w, lb, s)) ==
          t2 : Maybe<&2, Vd.Wasm.Stack>}
      {==}

def grow(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{Sx.Wasm.Instr.memory_grow{0}, r}, n, w, lb, St(w, Con{False{}, vs}, k)) == go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{_, _, _, _, _, _, _}:
      {==}

# the second memory
def arg.far.is() -> {Sx.Wasm.Memarg{1, 3, H.W64(0, 0)} == C.arg.far() : Sx.Wasm.Memarg}:
  {==}

def far_grow(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{Sx.Wasm.Instr.memory_grow{1}, r}, n, w, lb, St(w, Con{False{}, vs}, k)) == go(r, n, w, lb, St(w, Con{False{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{_, _, _, _, _, _, _}:
      {==}

# Calls
# -----

def Sig.of(ts: List<&2, It.Ty>, t: Maybe<&2, U32>) -> Maybe<&2, It.Ty>:
  match t:
    case Some{x}:
      Vd.Wasm.at(It.Ty, ts, x)
    case None{}:
      t

# the type of the function f; the type t
def Cn.sig(n: Cn, f: U32) -> Maybe<&2, It.Ty>:
  match n:
    case Cn{ts, _, fs, _, _, _, _}:
      Sig.of(ts, Vd.Wasm.at(U32, fs, f))

def Cn.type(n: Cn, t: U32) -> Maybe<&2, It.Ty>:
  match n:
    case Cn{ts, _, _, _, _, _, _}:
      Vd.Wasm.at(It.Ty, ts, t)

def Type.of(t: Maybe<&2, It.Ty>) -> Maybe<&2, Sx.Wasm.Functype>:
  Maybe.map(&2, It.Ty, Sx.Wasm.Functype, x => It.Ty.type(x), t)

def types.at(ts: List<&2, It.Ty>, +x: U32) -> {Vd.Wasm.at(Sx.Wasm.Functype, It.Tys.types(ts), x) == Type.of(Vd.Wasm.at(It.Ty, ts, x)) : Maybe<&2, Sx.Wasm.Functype>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      By.bool(U32.is_zero(x), zero => {Vd.Wasm.at.if(Sx.Wasm.Functype, zero, It.Ty.type(t), u => Vd.Wasm.at(Sx.Wasm.Functype, It.Tys.types(rest), U32.sub(x, 1))) == Type.of(Vd.Wasm.at.if(It.Ty, zero, t, u => Vd.Wasm.at(It.Ty, rest, U32.sub(x, 1)))) : Maybe<&2, Sx.Wasm.Functype>}, {==}, types.at(rest, U32.sub(x, 1)))

def func(+n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, +f: U32) -> {Vd.Wasm.valid.func(Cx(n, w, lb), f) == Type.of(Cn.sig(n, f)) : Maybe<&2, Sx.Wasm.Functype>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      By.maybe(U32, Vd.Wasm.at(U32, fs, f), t => {Vd.Wasm.valid.func.of(Cx(n, w, lb), t) == Type.of(Sig.of(ts, t)) : Maybe<&2, Sx.Wasm.Functype>}, {==}, +x => (%Equal.sym(List<&2, Sx.Wasm.Functype>, Vd.Wasm.Ctx.types(Cx(n, w, lb)), It.Tys.types(ts), {==}) : {Vd.Wasm.at(Sx.Wasm.Functype, _, x) == Type.of(Vd.Wasm.at(It.Ty, ts, x)) : Maybe<&2, Sx.Wasm.Functype>}; types.at(ts, x)))

def same.eq(a: Bool, b: Bool, h: K.Yes(Sd.Bool.is_eq(a, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({a == b : Bool}, h)
    case False{} True{}:
      K.ff({a == b : Bool}, h)

def Pops(p: Nat, +v: Bool, vs: List<&2, Bool>) -> Maybe<&2, List<&2, Bool>>:
  match p vs:
    case 0n us:
      Some{us}
    case 1n+_ Nil{}:
      None{}
    case 1n+q Con{b, us}:
      By.bool(Sd.Bool.is_eq(b, v), ok => Maybe<&2, List<&2, Bool>>, Pops(q, v, us), None{})

def Pops.st(r: Maybe<&2, List<&2, Bool>>, +l: List<&2, Vd.Wasm.Local>) -> Maybe<&2, Vd.Wasm.Stack>:
  Maybe.map(&2, List<&2, Bool>, Vd.Wasm.Stack, us => Vd.Wasm.Stack{Os(us), False{}, l}, r)

def pops.go(p: Nat, v: Bool, vs: List<&2, Bool>, -canon: List<&2, U32>, -l: List<&2, Vd.Wasm.Local>) ->
  {Vd.Wasm.valid.pops.go(canon, It.replicate.of2(p, v), Vd.Wasm.Stack{Os(vs), False{}, l}) == Pops.st(Pops(p, v, vs), l) : Maybe<&2, Vd.Wasm.Stack>}:
  match p v vs:
    case 0n _ _:
      {==}
    case 1n+_ True{} Nil{}:
      {==}
    case 1n+_ False{} Nil{}:
      {==}
    case 1n+q True{} Con{True{}, us}:
      pops.go(q, v, us, canon, l)
    case 1n+_ True{} Con{False{}, _}:
      {==}
    case 1n+_ False{} Con{True{}, _}:
      {==}
    case 1n+q False{} Con{False{}, us}:
      pops.go(q, v, us, canon, l)

def rev.snoc(xs: List<&2, Sx.Wasm.Valtype>, +y: Sx.Wasm.Valtype, +ys: List<&2, Sx.Wasm.Valtype>) ->
  {K.rev(Sx.Wasm.Valtype, List.append(&2, Sx.Wasm.Valtype, xs, [y]), ys) == Con{y, K.rev(Sx.Wasm.Valtype, xs, ys)} : List<&2, Sx.Wasm.Valtype>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      rev.snoc(rest, y, Con{x, ys})

# the parameters of a type, taken from the operands
def pops(+n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, +p: Nat, +v: Bool, +vs: List<&2, Bool>, +us: List<&2, Bool>, -l: List<&2, Vd.Wasm.Local>, e: {Pops(p, v, vs) == Some{us} : Maybe<&2, List<&2, Bool>>}) ->
  {Vd.Wasm.valid.pops(Cx(n, w, lb), Vd.Wasm.Stack{Os(vs), False{}, l}, It.replicate.of2(p, v)) == Some{Vd.Wasm.Stack{Os(us), False{}, l}} : Maybe<&2, Vd.Wasm.Stack>}:
  -t2 = It.replicate.of2(p, v)
  -t1 = Vd.Wasm.Ctx.canon(Cx(n, w, lb))
  %Equal.sym(List<&2, Sx.Wasm.Valtype>, List.reverse(&2, Sx.Wasm.Valtype, t2), t2, (+q = p; (%K.app.nil(Sx.Wasm.Valtype, It.replicate.of2(q, v)) : {List.reverse(&2, Sx.Wasm.Valtype, It.replicate.of2(q, v)) == _ : List<&2, Sx.Wasm.Valtype>}; K.rep.rev(Sx.Wasm.Valtype, q, It.Width.type(v), Nil{})))) :
    {Vd.Wasm.valid.pops.go(t1, _, Vd.Wasm.Stack{Os(vs), False{}, l}) == Some{Vd.Wasm.Stack{Os(us), False{}, l}} : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.pops.go(t1, t2, Vd.Wasm.Stack{Os(vs), False{}, l}), Pops.st(Pops(p, v, vs), l), pops.go(p, v, vs, t1, l)) :
    {_ == Some{Vd.Wasm.Stack{Os(us), False{}, l}} : Maybe<&2, Vd.Wasm.Stack>}
  %e : {Pops.st(Pops(p, v, vs), l) == Pops.st(_, l) : Maybe<&2, Vd.Wasm.Stack>}
  {==}

# Ends
# ----

def ret(n: Cn, w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{C.Op.instr(C.Op.return{}), r}, n, w, lb, St(w, Con{w, vs}, k)) == go(r, n, w, lb, Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n w:
    case Cn{_, _, _, _, _, _, _} True{}:
      {==}
    case Cn{_, _, _, _, _, _, _} False{}:
      {==}

def unreachable(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code()) ->
  {go(Con{C.Op.instr(C.Op.unreachable{}), r}, n, w, lb, St(w, vs, k)) == go(r, n, w, lb, Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{_, _, _, _, _, _, _}:
      {==}

# a tail call of a function of the type (ps) -> w, whose parameters are there
def last(+n: Cn, +w: Bool, +lb: List<&2, List<&2, Sx.Wasm.Valtype>>, +k: Nat, +r: Code(), +ps: List<&2, Sx.Wasm.Valtype>, +s: Vd.Wasm.Stack, -us: List<&2, Bool>,
  e: {Vd.Wasm.valid.pops(Cx(n, w, lb), s, ps) == Some{St(w, us, k)} : Maybe<&2, Vd.Wasm.Stack>}) ->
  {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.return_call(Cx(n, w, lb), Some{Sx.Wasm.Functype{ps, [It.Width.type(w)]}}, s), t => go(r, n, w, lb, t)) == go(r, n, w, lb, Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(Bool, Vd.Wasm.valid.is_subs(Vd.Wasm.Ctx.canon(Cx(n, w, lb)), [It.Width.type(w)], Vd.Wasm.Ctx.ret(Cx(n, w, lb))), True{}, {\{Cn: _ => _ => _ => _ => _ => _ => _ => \{True: {==}; \{False: {==}; \{}}}; \{}} : @n2: Cn -> @w2: Bool -> K.Yes(Vd.Wasm.valid.is_subs(Vd.Wasm.Ctx.canon(Cx(n2, w2, lb)), [It.Width.type(w2)], Vd.Wasm.Ctx.ret(Cx(n2, w2, lb))))}(n, w)) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.if(_, u => Vd.Wasm.valid.br(Cx(n, w, lb), Some{ps}, s)), t => go(r, n, w, lb, t)) == go(r, n, w, lb, Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}
  Equal.cong(Maybe<&2, Vd.Wasm.Stack>, Maybe<&2, Vd.Wasm.Stack>,
    m => Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.unreachable(b), m), t => go(r, n, w, lb, t)),
    Vd.Wasm.valid.pops(Cx(n, w, lb), s, ps), Some{St(w, us, k)}, e)

# Blocks
# ------

# the code xs of a block with the results rs
def Block(xs: Code(), +n: Cn, +w: Bool, +lb: List<&2, List<&2, Sx.Wasm.Valtype>>, k: Nat, +rs: List<&2, Sx.Wasm.Valtype>) -> Bool:
  Vd.Wasm.valid.is_end(Cx(n, w, Con{rs, lb}), go(xs, n, w, Con{rs, lb}, St(w, Nil{}, k)), rs)

def if(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), -a: Code(), -b: Code(),
  ha: K.Yes(Block(a, n, w, lb, k, [C.i64()])), hb: K.Yes(Block(b, n, w, lb, k, [C.i64()]))) ->
  {go(Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{C.i64()}, a, b}, r}, n, w, lb, St(w, Con{False{}, vs}, k)) == go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      -t1 = go(r, n, w, lb, St(w, Con{True{}, vs}, k))
      %Equal.sym(Bool, Block(a, n, w, lb, k, [C.i64()]), True{}, ha) :
        {Vd.Wasm.valid.if(Bool.and(_, Block(b, n, w, lb, k, [C.i64()])), u => t1) == t1 : Maybe<&2, Vd.Wasm.Stack>}
      Equal.cong(Bool, Maybe<&2, Vd.Wasm.Stack>, z => Vd.Wasm.valid.if(z, u => t1), Block(b, n, w, lb, k, [C.i64()]), True{}, hb)

# with no result, and no else
def when(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), -a: Code(), ha: K.Yes(Block(a, n, w, lb, k, Nil{}))) ->
  {go(Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, a, Nil{}}, r}, n, w, lb, St(w, Con{False{}, vs}, k)) == go(r, n, w, lb, St(w, vs, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      Equal.cong(Bool, Maybe<&2, Vd.Wasm.Stack>, z => Vd.Wasm.valid.if(Bool.and(z, True{}), u => go(r, n, w, lb, St(w, vs, k))), Block(a, n, w, lb, k, Nil{}), True{}, ha)

# the code xs of a loop with no words and one result: a branch to its label takes nothing
def Round(xs: Code(), +n: Cn, +w: Bool, +lb: List<&2, List<&2, Sx.Wasm.Valtype>>, k: Nat) -> Bool:
  Vd.Wasm.valid.is_end(Cx(n, w, Con{Nil{}, lb}), go(xs, n, w, Con{Nil{}, lb}, St(w, Nil{}, k)), [C.i64()])

def loop(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), -a: Code(), ha: K.Yes(Round(a, n, w, lb, k))) ->
  {go(Con{Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.value{C.i64()}, a}, r}, n, w, lb, St(w, vs, k)) == go(r, n, w, lb, St(w, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      Equal.cong(Bool, Maybe<&2, Vd.Wasm.Stack>, z => Vd.Wasm.valid.if(z, u => go(r, n, w, lb, St(w, Con{True{}, vs}, k))), Round(a, n, w, lb, k), True{}, ha)

# go on from the start of a loop
def br(n: Cn, -w: Bool, -lb: List<&2, List<&2, Sx.Wasm.Valtype>>, -vs: List<&2, Bool>, -k: Nat, -r: Code(), -d: U32, h: {Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d) == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}) ->
  {go(Con{Sx.Wasm.Instr.br{d}, r}, n, w, lb, St(w, vs, k)) == go(r, n, w, lb, Dead(w, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match n:
    case Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      +n0 = {n : Cn}
      Equal.cong(Maybe<&2, List<&2, Sx.Wasm.Valtype>>, Maybe<&2, Vd.Wasm.Stack>, m => Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.br(Cx(n0, w, lb), m, St(w, vs, k)), t => go(r, n0, w, lb, t)), Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, lb, d), Some{Nil{}}, h)
