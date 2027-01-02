# Facts about Wasm: the code Canon is found
# =========================================

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/numop.bend as Q
import ./blind.bend as Bl
import ../flo.bend as Fo

def Code() -> Data:
  List<&2, Sx.Wasm.Instr>

def is_i32(t: Sx.Wasm.Numtype, h: {Bl.Num.is_i32(t) == True{} : Bool}) -> {t == Sx.Wasm.Numtype.i32{} : Sx.Wasm.Numtype}:
  match t:
    case Sx.Wasm.Numtype.i32{}:
      {==}
    case Sx.Wasm.Numtype.i64{}:
      K.ff({t == Sx.Wasm.Numtype.i32{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.f32{}:
      K.ff({t == Sx.Wasm.Numtype.i32{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.f64{}:
      K.ff({t == Sx.Wasm.Numtype.i32{} : Sx.Wasm.Numtype}, h)

def is_i64(t: Sx.Wasm.Numtype, h: {Bl.Num.is_i64(t) == True{} : Bool}) -> {t == Sx.Wasm.Numtype.i64{} : Sx.Wasm.Numtype}:
  match t:
    case Sx.Wasm.Numtype.i32{}:
      K.ff({t == Sx.Wasm.Numtype.i64{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.i64{}:
      {==}
    case Sx.Wasm.Numtype.f32{}:
      K.ff({t == Sx.Wasm.Numtype.i64{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.f64{}:
      K.ff({t == Sx.Wasm.Numtype.i64{} : Sx.Wasm.Numtype}, h)

def is_f32(t: Sx.Wasm.Numtype, h: {Bl.Num.is_f32(t) == True{} : Bool}) -> {t == Sx.Wasm.Numtype.f32{} : Sx.Wasm.Numtype}:
  match t:
    case Sx.Wasm.Numtype.i32{}:
      K.ff({t == Sx.Wasm.Numtype.f32{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.i64{}:
      K.ff({t == Sx.Wasm.Numtype.f32{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.f32{}:
      {==}
    case Sx.Wasm.Numtype.f64{}:
      K.ff({t == Sx.Wasm.Numtype.f32{} : Sx.Wasm.Numtype}, h)

def both(+a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> K.P2({a == True{} : Bool}, {b == True{} : Bool}):
  match a:
    case True{}:
      ({==}, h)
    case False{}:
      K.ff(K.P2({a == True{} : Bool}, {b == True{} : Bool}), h)

def cv(-t: Sx.Wasm.Numtype, -t2: Sx.Wasm.Numtype, +o: Sx.Wasm.Cvtop, -u: Sx.Wasm.Numtype, -u2: Sx.Wasm.Numtype, h: K.P2({t == t2 : Sx.Wasm.Numtype}, {u == u2 : Sx.Wasm.Numtype})) -> {Sx.Wasm.Instr.cvtop{t, o, u} == Sx.Wasm.Instr.cvtop{t2, o, u2} : Sx.Wasm.Instr}:
  (e, f) = h
  %Equal.sym(Sx.Wasm.Numtype, t, t2, e) : {Sx.Wasm.Instr.cvtop{_, o, u} == Sx.Wasm.Instr.cvtop{t2, o, u2} : Sx.Wasm.Instr}
  %Equal.sym(Sx.Wasm.Numtype, u, u2, f) : {Sx.Wasm.Instr.cvtop{t2, o, _} == Sx.Wasm.Instr.cvtop{t2, o, u2} : Sx.Wasm.Instr}
  {==}

def types.bits(+a: Sx.Wasm.Numtype, +c: Sx.Wasm.Numtype, h: K.P2({Bl.Num.is_i32(a) == True{} : Bool}, {Bl.Num.is_f32(c) == True{} : Bool})) -> K.P2({a == Sx.Wasm.Numtype.i32{} : Sx.Wasm.Numtype}, {c == Sx.Wasm.Numtype.f32{} : Sx.Wasm.Numtype}):
  (e, f) = h
  (is_i32(a, e), is_f32(c, f))

def types.wide(+a: Sx.Wasm.Numtype, +c: Sx.Wasm.Numtype, h: K.P2({Bl.Num.is_i64(a) == True{} : Bool}, {Bl.Num.is_i32(c) == True{} : Bool})) -> K.P2({a == Sx.Wasm.Numtype.i64{} : Sx.Wasm.Numtype}, {c == Sx.Wasm.Numtype.i32{} : Sx.Wasm.Numtype}):
  (e, f) = h
  (is_i64(a, e), is_i32(c, f))

def at.bits(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_bits(x) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}:
  match x:
    case Sx.Wasm.Instr.const{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.eqz{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.extend{_}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.wrap{}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.convert{_}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{+a, Sx.Wasm.Cvtop.reinterpret{}, +c}:
      cv(a, Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.reinterpret{}, c, Sx.Wasm.Numtype.f32{}, types.bits(a, c, both(Bl.Num.is_i32(a), Bl.Num.is_f32(c), h)))
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.trunc{_}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.trunc_sat{_}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.promote{}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.demote{}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vec{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_is_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_func{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.nop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unreachable{}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.drop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.select{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_tee{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.elem_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.load{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.store{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.data_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.block{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.loop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.if{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.try_table{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_if{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_table{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_non_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return{}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw_ref{}:
      K.ff({x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)

def at.wide(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_wide(x) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}:
  match x:
    case Sx.Wasm.Instr.const{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.eqz{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{+a, Sx.Wasm.Cvtop.extend{False{}}, +c}:
      cv(a, Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, c, Sx.Wasm.Numtype.i32{}, types.wide(a, c, both(Bl.Num.is_i64(a), Bl.Num.is_i32(c), h)))
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.extend{True{}}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.wrap{}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.convert{_}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.reinterpret{}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.trunc{_}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.trunc_sat{_}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.promote{}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.demote{}, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vec{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_is_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_func{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.nop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unreachable{}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.drop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.select{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_tee{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.elem_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.load{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.store{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.data_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.block{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.loop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.if{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.try_table{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_if{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_table{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_non_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return{}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw_ref{}:
      K.ff({x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)

def at.tee(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_tee(x, t) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}:
  match x:
    case Sx.Wasm.Instr.const{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.eqz{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vec{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_is_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_func{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.nop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unreachable{}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.drop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.select{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_tee{+u}:
      Equal.cong(U32, Sx.Wasm.Instr, q => Sx.Wasm.Instr.local_tee{q}, u, t, Q.eq.of(u, t, h))
    case Sx.Wasm.Instr.global_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.elem_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.load{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.store{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.data_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.block{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.loop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.if{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.try_table{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_if{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_table{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_non_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return{}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw_ref{}:
      K.ff({x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h)

def at.get(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_get(x, t) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}:
  match x:
    case Sx.Wasm.Instr.const{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.eqz{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vec{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_is_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_func{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.nop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unreachable{}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.drop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.select{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_get{+u}:
      Equal.cong(U32, Sx.Wasm.Instr, q => Sx.Wasm.Instr.local_get{q}, u, t, Q.eq.of(u, t, h))
    case Sx.Wasm.Instr.local_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_tee{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.elem_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.load{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.store{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.data_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.block{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.loop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.if{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.try_table{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_if{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_table{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_non_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return{}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw_ref{}:
      K.ff({x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h)

def at.num(x: Sx.Wasm.Instr, +t: U32, +hi: U32, +lo: U32, h: {Bl.Is.at_num(x, hi, lo) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}:
  match x:
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{+w}}:
      Equal.cong(Word(64n), Sx.Wasm.Instr, q => Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{q}}, w, H.W64(hi, lo), W.eq.word(64n, w, H.W64(hi, lo), W.is_eq.cmp(Word.cmp(64n, w, H.W64(hi, lo)), h)))
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.f32{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.f64{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.v128{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.null{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.func{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.exn{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.extern{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.eqz{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vec{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_is_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_func{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.nop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unreachable{}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.drop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.select{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_tee{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.elem_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.load{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.store{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.data_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.block{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.loop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.if{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.try_table{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_if{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_table{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_non_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return{}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw_ref{}:
      K.ff({x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h)

def at.and(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_and(x) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}:
  match x:
    case Sx.Wasm.Instr.const{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.add{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.sub{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.mul{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.div{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.rem{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{+a, Sx.Wasm.Binop.and{}}:
      Equal.cong(Sx.Wasm.Numtype, Sx.Wasm.Instr, q => Sx.Wasm.Instr.binop{q, Sx.Wasm.Binop.and{}}, a, Sx.Wasm.Numtype.i64{}, is_i64(a, h))
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.or{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.xor{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.shl{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.shr{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.rotl{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.rotr{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.fdiv{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.min{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.max{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.copysign{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.eqz{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vec{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_is_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_func{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.nop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unreachable{}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.drop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.select{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_tee{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.elem_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.load{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.store{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.data_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.block{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.loop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.if{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.try_table{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_if{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_table{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_non_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return{}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw_ref{}:
      K.ff({x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)

def at.less(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_less(x) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}:
  match x:
    case Sx.Wasm.Instr.const{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.eqz{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.eq{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.ne{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{+a, Sx.Wasm.Relop.lt{False{}}}:
      Equal.cong(Sx.Wasm.Numtype, Sx.Wasm.Instr, q => Sx.Wasm.Instr.relop{q, Sx.Wasm.Relop.lt{False{}}}, a, Sx.Wasm.Numtype.i64{}, is_i64(a, h))
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.lt{True{}}}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.gt{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.le{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.ge{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.flt{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.fgt{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.fle{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.fge{}}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vec{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_is_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_func{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.nop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unreachable{}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.drop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.select{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_tee{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.elem_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.load{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.store{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.data_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.block{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.loop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.if{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.try_table{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_if{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_table{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_non_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return{}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw_ref{}:
      K.ff({x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)

def at.pick(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_pick(x) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}:
  match x:
    case Sx.Wasm.Instr.const{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.binop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.eqz{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.relop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.cvtop{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vec{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_is_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.ref_func{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.nop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.unreachable{}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.drop{}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.select{None{}}:
      {==}
    case Sx.Wasm.Instr.select{Some{_}}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.local_tee{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.global_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_get{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_set{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.table_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.elem_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.load{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.store{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vload_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_size{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_grow{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_fill{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_copy{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.memory_init{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.data_drop{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.block{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.loop{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.if{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.try_table{_, _, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_if{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_table{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.br_on_non_null{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return{}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_ref{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw{_}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Instr.throw_ref{}:
      K.ff({x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)

def at.of(i: Fo.Is, +t: U32, +x: Sx.Wasm.Instr, h: {Bl.Is.at(i, t, x) == True{} : Bool}) -> {x == Bl.Is.instr(i, t) : Sx.Wasm.Instr}:
  match i:
    case Fo.Is.op{_}:
      K.ff({x == Bl.Is.instr(i, t) : Sx.Wasm.Instr}, h)
    case Fo.Is.wrap{}:
      K.ff({x == Bl.Is.instr(i, t) : Sx.Wasm.Instr}, h)
    case Fo.Is.from{}:
      K.ff({x == Bl.Is.instr(i, t) : Sx.Wasm.Instr}, h)
    case Fo.Is.set{}:
      K.ff({x == Bl.Is.instr(i, t) : Sx.Wasm.Instr}, h)
    case Fo.Is.bits{}:
      at.bits(x, t, h)
    case Fo.Is.wide{}:
      at.wide(x, t, h)
    case Fo.Is.tee{}:
      at.tee(x, t, h)
    case Fo.Is.get{}:
      at.get(x, t, h)
    case Fo.Is.num{+hi, +lo}:
      at.num(x, t, hi, lo, h)
    case Fo.Is.and{}:
      at.and(x, t, h)
    case Fo.Is.less{}:
      at.less(x, t, h)
    case Fo.Is.pick{}:
      at.pick(x, t, h)

def after.if(b: Bool, +js: List<&2, Fo.Is>, +i: Fo.Is, +t: U32, +x: Sx.Wasm.Instr, +k: Code(), +r: Code(), eb: {Bl.Is.at(i, t, x) == b : Bool}, h: {Bl.After.if(b, Bl.After(js, t, k)) == Some{r} : Maybe<&2, Code()>},
  ih: @g: {Bl.After(js, t, k) == Some{r} : Maybe<&2, Code()>} -> {k == Bl.Is.code(js, t, r) : Code()}) -> {Con{x, k} == Con{Bl.Is.instr(i, t), Bl.Is.code(js, t, r)} : Code()}:
  match b:
    case True{}:
      %Equal.sym(Sx.Wasm.Instr, x, Bl.Is.instr(i, t), at.of(i, t, x, eb)) : {Con{_, k} == Con{Bl.Is.instr(i, t), Bl.Is.code(js, t, r)} : Code()}
      Equal.cong(Code(), Code(), q => Con{Bl.Is.instr(i, t), q}, k, Bl.Is.code(js, t, r), ih(h))
    case False{}:
      K.none.some(Code(), {Con{x, k} == Con{Bl.Is.instr(i, t), Bl.Is.code(js, t, r)} : Code()}, r, h)

def after(js: List<&2, Fo.Is>, +t: U32, k: Code(), +r: Code(), h: {Bl.After(js, t, k) == Some{r} : Maybe<&2, Code()>}) -> {k == Bl.Is.code(js, t, r) : Code()}:
  match js k:
    case Nil{} +k2:
      K.some.inj(Code(), k2, r, h)
    case Con{_, _} Nil{}:
      K.none.some(Code(), {k == Bl.Is.code(js, t, r) : Code()}, r, h)
    case Con{+i, +j2} Con{+x, +k2}:
      after.if(Bl.Is.at(i, t, x), j2, i, t, x, k2, r, {==}, h, g => after(j2, t, k2, r, g))
