# Link: each operation
# ====================
#
# mid and fin: the two parts of the code of any operation, when Native gives a result.

import Base
import ../../../../Shared/f32.bend as F32
import ./ops_flo.bend as Of
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./sim_op2.bend as Tw
import ./sim_prim.bend as Pn
import ./sim_prim2.bend as Pu
import ./good.bend as Go
import ./ops_word.bend as Wo
import ./ops_none.bend as No
import ./ops_adr.bend as Oa
import ./ops_arr.bend as Oy
import ./ops_tag.bend as Ot
import ./ops_nat.bend as On
import ./ops_u32.bend as Ou
import ./ops_div.bend as Od
import ./ops_u.bend as Ow
import ./ctors.bend as Ct
import ./finds.bend as Fi
import ./uses.bend as Us
import ./sim_tests.bend as Se
import ../../../../Program/impl.bend as Pg
import ../../shared/proofs/code.bend as C
import ../../Model/shared/shared/syntax.bend as Sx

# A Bool
# ------

def bit.if(a: Bool, b: Bool) -> {a == Maybe.default(&2, Bool, Pg.Program.unbit.if(a, b), False{}) : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# x is the constructor True when its bit is
def bit.of(x: Nt.Wd) -> {Ct.Bare(x, Nt.Name.bool(True{})) == Wo.Bit(x) : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{+k}:
      bit.if(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false()))
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def bit.value(x: Nt.Wd, h: {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}) -> {Ct.is_value(x) == True{} : Bool}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      h
    case Nt.Wd.hdr{_, _}:
      h
    case Nt.Wd.fwd{_}:
      h
    case Nt.Wd.adr{_}:
      h
    case Nt.Wd.num{_}:
      h
    case Nt.Wd.slot{_, _}:
      h
    case Nt.Wd.raw{_}:
      h
    case Nt.Wd.flat{_, _}:
      h
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def cons.some(u: Maybe<&2, Bool>, -c: Nat, -x0: Word(c), -w: Nt.Wd, e: {Nt.Op.cons.of(u, c, x0) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Maybe.is_some(&2, Bool, u) == True{} : Bool}:
  match u:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, None{}) == True{} : Bool}, w, e)

def cons.bit(y: Nt.Wd, +x: Nt.Wd, -w: Nt.Wd, +e: {Nt.Op.calc(Nt.Op.cons{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}:
  match y:
    case Nt.Wd.ptr{+t, +d, +a, +uw1678}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.ptr{t, d, a, uw1678}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ctor{+k}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.ctor{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.odd{+k}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.odd{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.lab{+k}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.lab{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.rfl{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.opq{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.nil{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.nat{c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      cons.some(Nt.Wd.bit(x), c, x0, w, (%No.cons(x, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Op.cons.of(Nt.Wd.bit(x), c, x0) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.u32{x0}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fun{+f}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.fun{f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.exp{+f}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.exp{f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.none{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.hdr{c, f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fwd{+a}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.fwd{a}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.adr{+a}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.adr{a}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.num{+c}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.num{c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.slot{a, c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.raw{+bs}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.raw{bs}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.flat{ws, pg}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1679}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.cons.no(x, Nt.Wd.arr{ax, sx, kx, uw1679}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))

def snoc.some(u: Maybe<&2, Bool>, -c: Nat, -x0: Word(c), -w: Nt.Wd, e: {Nt.Op.snoc.of(u, c, x0) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Maybe.is_some(&2, Bool, u) == True{} : Bool}:
  match u:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, None{}) == True{} : Bool}, w, e)

def snoc.bit(y: Nt.Wd, +x: Nt.Wd, -w: Nt.Wd, +e: {Nt.Op.calc(Nt.Op.snoc{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}:
  match y:
    case Nt.Wd.ptr{+t, +d, +a, +uw1680}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.ptr{t, d, a, uw1680}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.ctor{+k}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.ctor{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.odd{+k}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.odd{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.lab{+k}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.lab{k}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.rfl{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.opq{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.nil{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nat{+c}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.nat{c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{+c, +x0}:
      snoc.some(Nt.Wd.bit(x), c, x0, w, (%No.snoc(x, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Op.snoc.of(Nt.Wd.bit(x), c, x0) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.u32{x0}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fun{+f}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.fun{f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.exp{+f}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.exp{f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.none{}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.hdr{c, f}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fwd{+a}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.fwd{a}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.adr{+a}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.adr{a}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.num{+c}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.num{c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.slot{a, c}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.raw{+bs}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.raw{bs}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.flat{ws, pg}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1681}:
      K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, w, (%No.snoc.no(x, Nt.Wd.arr{ax, sx, kx, uw1681}, {==}) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))

# a value is no bytes of the host
def whole(x: Nt.Wd, -n: Nu.Nums, -hx: U32, -lx: U32, v: {Ct.is_value(x) == True{} : Bool}, w: Re.Is(n, x, hx, lx)) -> Re.Whole(n, x, hx, lx):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw1682}:
      w
    case Nt.Wd.ctor{+k}:
      w
    case Nt.Wd.odd{+k}:
      w
    case Nt.Wd.lab{+k}:
      w
    case Nt.Wd.rfl{}:
      w
    case Nt.Wd.opq{}:
      w
    case Nt.Wd.nil{}:
      w
    case Nt.Wd.nat{+c}:
      w
    case Nt.Wd.word{+c, +x0}:
      w
    case Nt.Wd.u32{+x0}:
      w
    case Nt.Wd.fun{+f}:
      w
    case Nt.Wd.exp{+f}:
      w
    case Nt.Wd.none{}:
      w
    case Nt.Wd.hdr{+c, +f}:
      w
    case Nt.Wd.fwd{+a}:
      w
    case Nt.Wd.adr{+a}:
      w
    case Nt.Wd.num{+c}:
      w
    case Nt.Wd.slot{+a, +c}:
      w
    case Nt.Wd.raw{+bs}:
      K.ff(Re.Whole(n, Nt.Wd.raw{bs}, hx, lx), v)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff(Re.Whole(n, Nt.Wd.flat{ws, pg}, hx, lx), v)
    case Nt.Wd.arr{_, _, _, _}:
      w

def bit.mid(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ut: Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), +s: {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}) ->
  Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(Wo.Bit(x))}, st}):
  +v = bit.value(x, s)
  %bit.of(x) : Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(_)}, st})
  %Fi.bare(x, Pc.Pl.n(p), hx, lx, m, whole(x, Pc.Pl.n(p), hx, lx, v, rx), v, Nt.Name.bool(True{}), ut) : Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(_)}, st})
  Pc.frag(p, Em.Put.bit(ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{0, Bool.to_u32(Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)))}, st}, h, l, r, {==}, {==})

# All operations
# --------------

# what mid leaves of the word x
def Prim.Mid(q: Nt.Prim, hx: U32, lx: U32) -> Fg.El:
  match q:
    case Nt.Prim.nat_mul{}:
      Fg.El.w{0, lx}
    case Nt.Prim.nat_div{}:
      Fg.El.w{0, lx}
    case Nt.Prim.nat_mod{}:
      Fg.El.w{0, lx}
    case Nt.Prim.u32_div{}:
      Fg.El.w{0, lx}
    case Nt.Prim.u32_mod{}:
      Fg.El.w{0, lx}
    case Nt.Prim.u32_shln{}:
      Fg.El.w{0, lx}
    case Nt.Prim.u32_shrn{}:
      Fg.El.w{0, lx}
    case Nt.Prim.u32_add{}:
      Fg.El.u{lx}
    case Nt.Prim.u32_sub{}:
      Fg.El.u{lx}
    case Nt.Prim.u32_mul{}:
      Fg.El.u{lx}
    case _:
      Fg.El.w{hx, lx}

def Mid(o: Nt.Op, x: Nt.Wd, hx: U32, lx: U32) -> Fg.El:
  match o:
    case Nt.Op.prim{q}:
      Prim.Mid(q, hx, lx)
    case Nt.Op.cons{}:
      Fg.El.w{0, Bool.to_u32(Wo.Bit(x))}
    case Nt.Op.snoc{}:
      Fg.El.w{0, Bool.to_u32(Wo.Bit(x))}
    case Nt.Op.build{}:
      Fg.El.w{U32.shln(lx, 7n), 0}
    case Nt.Op.move{}:
      Fg.El.w{hx, 0}
    case Nt.Op.size{}:
      Fg.El.w{0, U32.shrn(hx, 13n)}
    case _:
      Fg.El.w{hx, lx}

def prim.mid(q: Nt.Prim, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Pc.Runs(p, Em.Prim.mid(q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Prim.Mid(q, hx, lx), st}):
  match q:
    case Nt.Prim.nat_mul{}:
      Pn.low.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Prim.nat_div{}:
      Pn.low.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Prim.nat_mod{}:
      Pn.low.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Prim.u32_div{}:
      Pn.low.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Prim.u32_mod{}:
      Pn.low.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Prim.u32_shln{}:
      Pn.low.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Prim.u32_shrn{}:
      Pn.low.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Prim.u32_add{}:
      Pu.wrap(p, ps, hx, lx, st, h, l, r)
    case Nt.Prim.u32_sub{}:
      Pu.wrap(p, ps, hx, lx, st, h, l, r)
    case Nt.Prim.u32_mul{}:
      Pu.wrap(p, ps, hx, lx, st, h, l, r)
    case Nt.Prim.nat_add{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.nat_sub{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_and{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_or{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_xor{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.nat_double{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.nat_pred{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_not{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_inc{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_shl{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_shr{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_to_nat{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_count{+c0}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_from_nat{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_fit{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.word_u32{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.f32{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.u32_word{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.word_nat{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Prim.word_tail{_}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)

def mid(o: Nt.Op, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), g: Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)),
  +e: {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> Pc.Runs(p, Em.Op.mid(o, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(o, x, hx, lx), st}):
  match o:
    case Nt.Op.prim{q}:
      prim.mid(q, p, ps, hx, lx, st, h, l, r)
    case Nt.Op.cons{}:
      (ut, _) = g
      bit.mid(p, ps, x, hx, lx, st, h, l, r, m, rx, ut, cons.bit(y, x, w, K.p2.fst({Nt.Op.calc(Nt.Op.cons{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Go.calc(Nt.Op.cons{}, x, y, w, e))))
    case Nt.Op.snoc{}:
      (ut, _) = g
      bit.mid(p, ps, x, hx, lx, st, h, l, r, m, rx, ut, snoc.bit(y, x, w, K.p2.fst({Nt.Op.calc(Nt.Op.snoc{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Go.calc(Nt.Op.snoc{}, x, y, w, e))))
    case Nt.Op.build{}:
      Tw.build.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Op.move{}:
      Tw.move.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Op.size{}:
      Tw.size.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Op.plus{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.minus{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.at{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.span{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.add{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.sub{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.slot{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.q1{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.succ{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.to_u32{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.label{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.odd{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.data{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.adr{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.fwd{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.u32_of_num{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.half{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.words{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.mul{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.num{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.arr{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.share{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.keep{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.own{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.fresh{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.count{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.from{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.right{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.left{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)

def prim.fin(q: Nt.Prim, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Se.Second(Em.Op.is_two(Nt.Op.prim{q}), Pc.Pl.n(p), y, hy, ly),
  +e: {Nt.Op.calc(Nt.Op.prim{q}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{q}, Pc.Pl.t(p), ps), Se.Opnds(Em.Op.is_two(Nt.Op.prim{q}), hy, ly, Mid(Nt.Op.prim{q}, x, hx, lx), st), h, l, ps, w, st):
  match q:
    case Nt.Prim.nat_add{}:
      On.nat_add(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.nat_sub{}:
      On.nat_sub(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.nat_mul{}:
      On.nat_mul(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.nat_div{}:
      Od.nat_div(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.nat_mod{}:
      Od.nat_mod(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_div{}:
      Od.u32_div(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_mod{}:
      Od.u32_mod(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_add{}:
      Ou.u32_add(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_sub{}:
      Ou.u32_sub(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_mul{}:
      Ou.u32_mul(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_and{}:
      Ou.u32_and(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_or{}:
      Ou.u32_or(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_xor{}:
      Ou.u32_xor(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_shln{}:
      Ou.u32_shln(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_shrn{}:
      Ou.u32_shrn(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.nat_double{}:
      On.nat_double(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.nat_pred{}:
      On.nat_pred(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_not{}:
      Ou.u32_not(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_inc{}:
      Ou.u32_inc(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_shl{}:
      Ou.u32_shl(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_shr{}:
      Ou.u32_shr(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_to_nat{}:
      Ou.u32_to_nat(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_count{+c0}:
      Ou.u32_count(x, c0, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_from_nat{}:
      Ou.u32_from_nat(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_fit{+j}:
      Ou.u32_fit(x, y, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.word_u32{+j}:
      Ou.word_u32(x, y, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.f32{+o}:
      Of.fin(F32.Flo.is_two(o), o, x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx, {==}, ry, Of.reads(o, x, y, w, e))
    case Nt.Prim.u32_word{}:
      Ou.u32_word(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.word_nat{+j}:
      Ou.word_nat(x, y, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.word_tail{+j}:
      Ou.word_tail(x, y, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)

def fin(o: Nt.Op, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Se.Second(Em.Op.is_two(o), Pc.Pl.n(p), y, hy, ly),
  +e: {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Se.Opnds(Em.Op.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, w, st):
  match o:
    case Nt.Op.prim{q}:
      prim.fin(q, p, ps, x, y, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.plus{}:
      Oa.plus(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.minus{}:
      Oa.minus(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.at{}:
      Oa.at(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.span{}:
      Oa.span(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.add{}:
      Oa.add(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.sub{}:
      Oa.sub(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.slot{}:
      Oa.slot(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.half{}:
      Oa.half(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.words{}:
      Oa.words(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.build{}:
      Ot.build(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.move{}:
      Ot.move(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.q1{}:
      Ot.q1(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.succ{}:
      Ot.succ(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.label{}:
      Ot.label(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.odd{}:
      Ot.odd(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.data{}:
      Ot.data(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.adr{}:
      Ot.adr(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.fwd{}:
      Ot.fwd(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.u32_of_num{}:
      Ot.u32_of_num(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.cons{}:
      Wo.cons(y, x, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, e, f)
    case Nt.Op.snoc{}:
      Wo.snoc(y, x, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, e, f)
    case Nt.Op.to_u32{}:
      Wo.to_u32(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.size{}:
      Wo.size(y, x, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.mul{}:
      Oy.mul(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.num{}:
      Oy.num(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.arr{}:
      Oy.arr(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.share{}:
      Ow.share(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.fresh{}:
      Ow.fresh(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.keep{}:
      Ow.keep(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.own{}:
      Ow.own(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.count{}:
      Oy.count(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.from{}:
      Oy.from(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.right{}:
      Oy.right(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.left{}:
      Oy.left(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
