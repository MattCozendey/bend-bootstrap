# Facts about Wasm: the code of an operation on floats is valid
# =============================================================

import Base
import ../../../../Shared/f32.bend as F32
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/valid.bend as Vd
import ../flo.bend as Fo
import ./blind.bend as Bl
import ./valid.bend as V

def Operands() -> Data:
  List<&2, Vd.Wasm.Operand>

def Num(t: Sx.Wasm.Numtype) -> Vd.Wasm.Operand:
  Vd.Wasm.Operand.val{Sx.Wasm.Valtype.num{t}}

def Float() -> Vd.Wasm.Operand:
  Num(Sx.Wasm.Numtype.f32{})

def St(os: Operands(), k: Nat) -> Vd.Wasm.Stack:
  Vd.Wasm.Stack{os, False{}, V.Ls(True{}, k)}

def Lb() -> Data:
  List<&2, List<&2, Sx.Wasm.Valtype>>

def Is(-r: V.Code(), -n: V.Cn, -lb: Lb(), -k: Nat, -os: Operands(), -r2: V.Code(), -os2: Operands()) -> Data:
  {V.go(r, n, True{}, lb, St(os, k)) == V.go(r2, n, True{}, lb, St(os2, k)) : Maybe<&2, Vd.Wasm.Stack>}

def then(-r: V.Code(), -n: V.Cn, -lb: Lb(), -k: Nat, -os: Operands(), -r2: V.Code(), -os2: Operands(), -r3: V.Code(), -os3: Operands(), a: Is(r, n, lb, k, os, r2, os2), b: Is(r2, n, lb, k, os2, r3, os3)) -> Is(r, n, lb, k, os, r3, os3):
  Equal.trans(Maybe<&2, Vd.Wasm.Stack>, V.go(r, n, True{}, lb, St(os, k)), V.go(r2, n, True{}, lb, St(os2, k)), V.go(r3, n, True{}, lb, St(os3, k)), a, b)

# what the instruction of o takes
def Flo.from(o: F32.Flo, os: Operands()) -> Operands():
  match o:
    case F32.Flo.add{}:
      Con{Float(), Con{Float(), os}}
    case F32.Flo.sub{}:
      Con{Float(), Con{Float(), os}}
    case F32.Flo.mul{}:
      Con{Float(), Con{Float(), os}}
    case F32.Flo.div{}:
      Con{Float(), Con{Float(), os}}
    case F32.Flo.convert{}:
      Con{Num(Sx.Wasm.Numtype.i32{}), os}
    case _:
      Con{Float(), os}

def op(o: F32.Flo, n: V.Cn, -lb: Lb(), -k: Nat, -os: Operands(), -r: V.Code()) -> Is(Con{Bl.Flo.instr(o), r}, n, lb, k, Flo.from(o, os), r, Con{Float(), os}):
  match o n:
    case F32.Flo.add{} V.Cn{_, _, _, _, _, _, _}:
      {==}
    case F32.Flo.sub{} V.Cn{_, _, _, _, _, _, _}:
      {==}
    case F32.Flo.mul{} V.Cn{_, _, _, _, _, _, _}:
      {==}
    case F32.Flo.div{} V.Cn{_, _, _, _, _, _, _}:
      {==}
    case F32.Flo.sqrt{} V.Cn{_, _, _, _, _, _, _}:
      {==}
    case F32.Flo.floor{} V.Cn{_, _, _, _, _, _, _}:
      {==}
    case F32.Flo.ceil{} V.Cn{_, _, _, _, _, _, _}:
      {==}
    case F32.Flo.trunc{} V.Cn{_, _, _, _, _, _, _}:
      {==}
    case F32.Flo.convert{} V.Cn{_, _, _, _, _, _, _}:
      {==}

# one of these takes the word, or the float, on the stack
def low(n: V.Cn, -t: U32, -lb: Lb(), -k: Nat, -os: Operands(), -r: V.Code()) -> Is(Con{Bl.Is.instr(Fo.Is.wrap{}, t), Con{Bl.Is.instr(Fo.Is.from{}, t), r}}, n, lb, k, Con{V.O(True{}), os}, r, Con{Float(), os}):
  match n:
    case V.Cn{_, _, _, _, _, _, _}:
      {==}

def wrap(n: V.Cn, -t: U32, -lb: Lb(), -k: Nat, -os: Operands(), -r: V.Code()) -> Is(Con{Bl.Is.instr(Fo.Is.wrap{}, t), r}, n, lb, k, Con{V.O(True{}), os}, r, Con{V.O(False{}), os}):
  match n:
    case V.Cn{_, _, _, _, _, _, _}:
      {==}

def bits(n: V.Cn, -t: U32, -lb: Lb(), -k: Nat, -os: Operands(), -r: V.Code()) -> Is(Con{Bl.Is.instr(Fo.Is.bits{}, t), Con{Bl.Is.instr(Fo.Is.wide{}, t), r}}, n, lb, k, Con{Float(), os}, r, Con{V.O(True{}), os}):
  match n:
    case V.Cn{_, _, _, _, _, _, _}:
      {==}

def num(n: V.Cn, +t: U32, -hi: U32, -lo: U32, -lb: Lb(), -k: Nat, -os: Operands(), -r: V.Code()) -> Is(Con{Bl.Is.instr(Fo.Is.num{hi, lo}, t), r}, n, lb, k, os, r, Con{V.O(True{}), os}):
  match n:
    case V.Cn{_, _, _, _, _, _, _}:
      {==}

def pick(n: V.Cn, +t: U32, -lb: Lb(), -k: Nat, -vs: List<&2, Bool>, -r: V.Code()) ->
  Is(Bl.Is.code([Fo.Is.num{0, 2147483647}, Fo.Is.and{}, Fo.Is.num{0, 2139095041}, Fo.Is.less{}, Fo.Is.pick{}], t, r), n, lb, k, V.Os(Con{True{}, Con{True{}, Con{True{}, vs}}}), r, V.Os(Con{True{}, vs})):
  match n:
    case V.Cn{_, _, _, _, _, _, _}:
      {==}

def canon(+n: V.Cn, +t: U32, +lb: Lb(), +k: Nat, +vs: List<&2, Bool>, +r: V.Code(), +h: V.InLocals(t, k)) -> Is(Bl.Is.code(Fo.Canon(), t, r), n, lb, k, Con{Float(), V.Os(vs)}, r, V.Os(Con{True{}, vs})):
  +one = {V.Os(Con{True{}, vs}) : Operands()}
  +two = {V.Os(Con{True{}, Con{True{}, vs}}) : Operands()}
  +tre = {V.Os(Con{True{}, Con{True{}, Con{True{}, vs}}}) : Operands()}
  +r1 = {Con{Bl.Is.instr(Fo.Is.tee{}, t), r} : V.Code()}
  +r2 = {Bl.Is.code([Fo.Is.num{0, 2147483647}, Fo.Is.and{}, Fo.Is.num{0, 2139095041}, Fo.Is.less{}, Fo.Is.pick{}], t, r1) : V.Code()}
  +r3 = {Con{Bl.Is.instr(Fo.Is.get{}, t), r2} : V.Code()}
  +r4 = {Con{Bl.Is.instr(Fo.Is.num{0, 2143289344}, t), r3} : V.Code()}
  +r5 = {Con{Bl.Is.instr(Fo.Is.tee{}, t), r4} : V.Code()}
  then(Bl.Is.code(Fo.Canon(), t, r), n, lb, k, Con{Float(), V.Os(vs)}, r5, one, r, one, bits(n, t, lb, k, V.Os(vs), r5),
    then(r5, n, lb, k, one, r4, one, r, one, V.tee(t, n, True{}, lb, vs, k, r4, h),
      then(r4, n, lb, k, one, r3, two, r, one, num(n, t, 0, 2143289344, lb, k, one, r3),
        then(r3, n, lb, k, two, r2, tre, r, one, V.get(t, n, True{}, lb, Con{True{}, Con{True{}, vs}}, k, r2, h),
          then(r2, n, lb, k, tre, r1, one, r, one, pick(n, t, lb, k, vs, r1), V.tee(t, n, True{}, lb, vs, k, r, h))))))

def one(+o: F32.Flo, +n: V.Cn, +t: U32, +lb: Lb(), +k: Nat, +vs: List<&2, Bool>, +os: Operands(), +r: V.Code(), +h: V.InLocals(t, k), ho: {Flo.from(o, V.Os(vs)) == Con{Float(), os} : Operands()}) ->
  Is(Bl.Is.code(Fo.Flo.one(o), t, r), n, lb, k, Con{V.O(True{}), os}, r, V.Os(Con{True{}, vs})):
  +r1 = {Bl.Is.code(Fo.Canon(), t, r) : V.Code()}
  +r2 = {Con{Bl.Flo.instr(o), r1} : V.Code()}
  then(Bl.Is.code(Fo.Flo.one(o), t, r), n, lb, k, Con{V.O(True{}), os}, r2, Con{Float(), os}, r, V.Os(Con{True{}, vs}), low(n, t, lb, k, os, r2),
    then(r2, n, lb, k, Con{Float(), os}, r1, Con{Float(), V.Os(vs)}, r, V.Os(Con{True{}, vs}),
      (%ho : Is(r2, n, lb, k, _, r1, Con{Float(), V.Os(vs)}); op(o, n, lb, k, V.Os(vs), r1) : Is(r2, n, lb, k, Con{Float(), os}, r1, Con{Float(), V.Os(vs)})),
      canon(n, t, lb, k, vs, r, h)))

# the local t takes the word on the stack
def set(+n: V.Cn, +t: U32, +lb: Lb(), +k: Nat, +vs: List<&2, Bool>, +r: V.Code(), +h: V.InLocals(t, k)) -> Is(Con{Bl.Is.instr(Fo.Is.set{}, t), r}, n, lb, k, V.Os(Con{True{}, vs}), r, V.Os(vs)):
  V.set(t, n, True{}, lb, vs, k, r, h)

# the word of the local t on any stack
def get(+n: V.Cn, +t: U32, +lb: Lb(), +k: Nat, +os: Operands(), +r: V.Code(), +h: V.InLocals(t, k)) -> Is(Con{Bl.Is.instr(Fo.Is.get{}, t), r}, n, lb, k, os, r, Con{V.O(True{}), os}):
  match n:
    case V.Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      Equal.cong(Maybe<&2, Vd.Wasm.Local>, Maybe<&2, Vd.Wasm.Stack>, l => Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_get.of(l, St(os, k)), s => V.go(r, V.Cn{ts, canon, fs, tl, ml, g, refs}, True{}, lb, s)),
        Vd.Wasm.at(Vd.Wasm.Local, V.Ls(True{}, k), t), Some{V.Local(True{})}, V.rep.at(Vd.Wasm.Local, V.Local(True{}), k, t, h))

def two(+o: F32.Flo, +n: V.Cn, +t: U32, +lb: Lb(), +k: Nat, +vs: List<&2, Bool>, +r: V.Code(), +h: V.InLocals(t, k), ho: {Flo.from(o, V.Os(vs)) == Con{Float(), Con{Float(), V.Os(vs)}} : Operands()}) ->
  Is(Bl.Is.code(Fo.Flo.two(o), t, r), n, lb, k, V.Os(Con{True{}, Con{True{}, vs}}), r, V.Os(Con{True{}, vs})):
  +e = {V.Os(Con{True{}, vs}) : Operands()}
  +fs = {Con{Float(), V.Os(vs)} : Operands()}
  +r1 = {Bl.Is.code(Fo.Flo.one(o), t, r) : V.Code()}
  +r2 = {Con{Bl.Is.instr(Fo.Is.get{}, t), r1} : V.Code()}
  +r3 = {Con{Bl.Is.instr(Fo.Is.wrap{}, t), Con{Bl.Is.instr(Fo.Is.from{}, t), r2}} : V.Code()}
  then(Bl.Is.code(Fo.Flo.two(o), t, r), n, lb, k, V.Os(Con{True{}, Con{True{}, vs}}), r3, e, r, e, set(n, t, lb, k, Con{True{}, vs}, r3, h),
    then(r3, n, lb, k, e, r2, fs, r, e, low(n, t, lb, k, V.Os(vs), r2),
      then(r2, n, lb, k, fs, r1, Con{V.O(True{}), fs}, r, e, get(n, t, lb, k, fs, r1, h), one(o, n, t, lb, k, vs, fs, r, h, ho))))

def convert(+n: V.Cn, +t: U32, +lb: Lb(), +k: Nat, +vs: List<&2, Bool>, +r: V.Code(), +h: V.InLocals(t, k)) ->
  Is(Bl.Is.code(Fo.Flo.code(F32.Flo.convert{}), t, r), n, lb, k, V.Os(Con{True{}, vs}), r, V.Os(Con{True{}, vs})):
  +e = {V.Os(Con{True{}, vs}) : Operands()}
  +r1 = {Con{Bl.Is.instr(Fo.Is.tee{}, t), r} : V.Code()}
  +r2 = {Con{Bl.Is.instr(Fo.Is.bits{}, t), Con{Bl.Is.instr(Fo.Is.wide{}, t), r1}} : V.Code()}
  +r3 = {Con{Bl.Flo.instr(F32.Flo.convert{}), r2} : V.Code()}
  then(Bl.Is.code(Fo.Flo.code(F32.Flo.convert{}), t, r), n, lb, k, e, r3, V.Os(Con{False{}, vs}), r, e, wrap(n, t, lb, k, V.Os(vs), r3),
    then(r3, n, lb, k, V.Os(Con{False{}, vs}), r2, Con{Float(), V.Os(vs)}, r, e, op(F32.Flo.convert{}, n, lb, k, V.Os(vs), r2),
      then(r2, n, lb, k, Con{Float(), V.Os(vs)}, r1, e, r, e, bits(n, t, lb, k, V.Os(vs), r1), V.tee(t, n, True{}, lb, vs, k, r, h))))

# the words that the code of o takes
def Takes(two: Bool, vs: List<&2, Bool>) -> List<&2, Bool>:
  match two:
    case True{}:
      Con{True{}, Con{True{}, vs}}
    case False{}:
      Con{True{}, vs}

def code(o: F32.Flo, +n: V.Cn, +t: U32, +lb: Lb(), +k: Nat, +vs: List<&2, Bool>, +r: V.Code(), +h: V.InLocals(t, k)) ->
  {V.go(Bl.Is.code(Fo.Flo.code(o), t, r), n, True{}, lb, V.St(True{}, Takes(F32.Flo.is_two(o), vs), k)) == V.go(r, n, True{}, lb, V.St(True{}, Con{True{}, vs}, k)) : Maybe<&2, Vd.Wasm.Stack>}:
  match o:
    case F32.Flo.add{}:
      two(F32.Flo.add{}, n, t, lb, k, vs, r, h, {==})
    case F32.Flo.sub{}:
      two(F32.Flo.sub{}, n, t, lb, k, vs, r, h, {==})
    case F32.Flo.mul{}:
      two(F32.Flo.mul{}, n, t, lb, k, vs, r, h, {==})
    case F32.Flo.div{}:
      two(F32.Flo.div{}, n, t, lb, k, vs, r, h, {==})
    case F32.Flo.sqrt{}:
      one(F32.Flo.sqrt{}, n, t, lb, k, vs, V.Os(vs), r, h, {==})
    case F32.Flo.floor{}:
      one(F32.Flo.floor{}, n, t, lb, k, vs, V.Os(vs), r, h, {==})
    case F32.Flo.ceil{}:
      one(F32.Flo.ceil{}, n, t, lb, k, vs, V.Os(vs), r, h, {==})
    case F32.Flo.trunc{}:
      one(F32.Flo.trunc{}, n, t, lb, k, vs, V.Os(vs), r, h, {==})
    case F32.Flo.convert{}:
      convert(n, t, lb, k, vs, r, h)
