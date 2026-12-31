# Facts about Wasm: the code Canon is found
# =========================================

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/numop.bend as Q
import ./blind.bend as Bl
import ./view_wasm.bend as Vw
import ../flo.bend as Fo
import ../../../../Shared/proofs/nums.bend as Nu

def Code() -> Data:
  List<&2, Sx.Wasm.Instr>

def is_i32(t: Sx.Wasm.Numtype, h: {Bl.Num.is_i32(t) == True{} : Bool}) -> {t == Sx.Wasm.Numtype.i32{} : Sx.Wasm.Numtype}:
  match t:
    case Sx.Wasm.Numtype.i32{}: {==}
    case Sx.Wasm.Numtype.i64{}: K.ff({Sx.Wasm.Numtype.i64{} == Sx.Wasm.Numtype.i32{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.f32{}: K.ff({Sx.Wasm.Numtype.f32{} == Sx.Wasm.Numtype.i32{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.f64{}: K.ff({Sx.Wasm.Numtype.f64{} == Sx.Wasm.Numtype.i32{} : Sx.Wasm.Numtype}, h)

def is_i64(t: Sx.Wasm.Numtype, h: {Bl.Num.is_i64(t) == True{} : Bool}) -> {t == Sx.Wasm.Numtype.i64{} : Sx.Wasm.Numtype}:
  match t:
    case Sx.Wasm.Numtype.i32{}: K.ff({Sx.Wasm.Numtype.i32{} == Sx.Wasm.Numtype.i64{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.i64{}: {==}
    case Sx.Wasm.Numtype.f32{}: K.ff({Sx.Wasm.Numtype.f32{} == Sx.Wasm.Numtype.i64{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.f64{}: K.ff({Sx.Wasm.Numtype.f64{} == Sx.Wasm.Numtype.i64{} : Sx.Wasm.Numtype}, h)

def is_f32(t: Sx.Wasm.Numtype, h: {Bl.Num.is_f32(t) == True{} : Bool}) -> {t == Sx.Wasm.Numtype.f32{} : Sx.Wasm.Numtype}:
  match t:
    case Sx.Wasm.Numtype.i32{}: K.ff({Sx.Wasm.Numtype.i32{} == Sx.Wasm.Numtype.f32{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.i64{}: K.ff({Sx.Wasm.Numtype.i64{} == Sx.Wasm.Numtype.f32{} : Sx.Wasm.Numtype}, h)
    case Sx.Wasm.Numtype.f32{}: {==}
    case Sx.Wasm.Numtype.f64{}: K.ff({Sx.Wasm.Numtype.f64{} == Sx.Wasm.Numtype.f32{} : Sx.Wasm.Numtype}, h)

def cv(-t: Sx.Wasm.Numtype, -t2: Sx.Wasm.Numtype, +o: Sx.Wasm.Cvtop, -u: Sx.Wasm.Numtype, -u2: Sx.Wasm.Numtype, e: {t == t2 : Sx.Wasm.Numtype}, f: {u == u2 : Sx.Wasm.Numtype}) -> {Sx.Wasm.Instr.cvtop{t, o, u} == Sx.Wasm.Instr.cvtop{t2, o, u2} : Sx.Wasm.Instr}:
  %Equal.sym(Sx.Wasm.Numtype, t, t2, e) : {Sx.Wasm.Instr.cvtop{_, o, u} == Sx.Wasm.Instr.cvtop{t2, o, u2} : Sx.Wasm.Instr}
  %Equal.sym(Sx.Wasm.Numtype, u, u2, f) : {Sx.Wasm.Instr.cvtop{t2, o, _} == Sx.Wasm.Instr.cvtop{t2, o, u2} : Sx.Wasm.Instr}
  {==}

def at.bits.op(+a: Sx.Wasm.Numtype, o: Sx.Wasm.Cvtop, +c: Sx.Wasm.Numtype, +t: U32, +h: {Bl.Is.at_bits(Sx.Wasm.Instr.cvtop{a, o, c}) == True{} : Bool}) -> {Sx.Wasm.Instr.cvtop{a, o, c} == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}:
  match o:
    case Sx.Wasm.Cvtop.reinterpret{}:
      cv(a, Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.reinterpret{}, c, Sx.Wasm.Numtype.f32{}, is_i32(a, K.and.l(Bl.Num.is_i32(a), Bl.Num.is_f32(c), h)), is_f32(c, K.and.r(Bl.Num.is_i32(a), Bl.Num.is_f32(c), h)))
    case Sx.Wasm.Cvtop.extend{y0}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.extend{y0}, c} == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.wrap{}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.wrap{}, c} == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.convert{y0}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.convert{y0}, c} == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.trunc{y0}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.trunc{y0}, c} == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.trunc_sat{y0}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.trunc_sat{y0}, c} == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.promote{}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.promote{}, c} == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.demote{}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.demote{}, c} == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h)

def at.bits(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_bits(x) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}:
  Vw.Instr.at.b(5n, x, y => Bl.Is.at_bits(y), y => {y == Bl.Is.instr(Fo.Is.bits{}, t) : Sx.Wasm.Instr}, h, {==},
    a => o => c => g => at.bits.op(a, o, c, t, g))

def at.wide.op(+a: Sx.Wasm.Numtype, o: Sx.Wasm.Cvtop, +c: Sx.Wasm.Numtype, +t: U32, +h: {Bl.Is.at_wide(Sx.Wasm.Instr.cvtop{a, o, c}) == True{} : Bool}) -> {Sx.Wasm.Instr.cvtop{a, o, c} == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}:
  match o:
    case Sx.Wasm.Cvtop.extend{False{}}:
      cv(a, Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, c, Sx.Wasm.Numtype.i32{}, is_i64(a, K.and.l(Bl.Num.is_i64(a), Bl.Num.is_i32(c), h)), is_i32(c, K.and.r(Bl.Num.is_i64(a), Bl.Num.is_i32(c), h)))
    case Sx.Wasm.Cvtop.extend{True{}}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.extend{True{}}, c} == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.wrap{}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.wrap{}, c} == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.convert{y0}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.convert{y0}, c} == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.reinterpret{}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.reinterpret{}, c} == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.trunc{y0}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.trunc{y0}, c} == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.trunc_sat{y0}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.trunc_sat{y0}, c} == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.promote{}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.promote{}, c} == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Cvtop.demote{}: K.ff({Sx.Wasm.Instr.cvtop{a, Sx.Wasm.Cvtop.demote{}, c} == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h)

def at.wide(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_wide(x) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}:
  Vw.Instr.at.b(5n, x, y => Bl.Is.at_wide(y), y => {y == Bl.Is.instr(Fo.Is.wide{}, t) : Sx.Wasm.Instr}, h, {==},
    a => o => c => g => at.wide.op(a, o, c, t, g))

def at.tee(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_tee(x, t) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}:
  Vw.Instr.at.b(Nu.n17(), x, y => Bl.Is.at_tee(y, t), y => {y == Bl.Is.instr(Fo.Is.tee{}, t) : Sx.Wasm.Instr}, h, {==},
    u => g => Equal.cong(U32, Sx.Wasm.Instr, q => Sx.Wasm.Instr.local_tee{q}, u, t, Q.eq.of(u, t, g)))

def at.get(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_get(x, t) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}:
  Vw.Instr.at.b(15n, x, y => Bl.Is.at_get(y, t), y => {y == Bl.Is.instr(Fo.Is.get{}, t) : Sx.Wasm.Instr}, h, {==},
    u => g => Equal.cong(U32, Sx.Wasm.Instr, q => Sx.Wasm.Instr.local_get{q}, u, t, Q.eq.of(u, t, g)))

def at.num(x: Sx.Wasm.Instr, +t: U32, +hi: U32, +lo: U32, h: {Bl.Is.at_num(x, hi, lo) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}:
  Vw.Instr.at.b(0n, x, y => Bl.Is.at_num(y, hi, lo), y => {y == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, h, {==},
    v => g => Vw.Val.at.b(1n, v, v2 => Bl.Is.at_num(Sx.Wasm.Instr.const{v2}, hi, lo), v2 => {Sx.Wasm.Instr.const{v2} == Bl.Is.instr(Fo.Is.num{hi, lo}, t) : Sx.Wasm.Instr}, g, {==},
      w => g2 => Equal.cong(Word(Nu.n64()), Sx.Wasm.Instr, q => Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{q}}, w, H.W64(hi, lo), W.eq.word(Nu.n64(), w, H.W64(hi, lo), W.is_eq.cmp(Word.cmp(Nu.n64(), w, H.W64(hi, lo)), g2)))))

def at.and.op(+a: Sx.Wasm.Numtype, o: Sx.Wasm.Binop, +t: U32, h: {Bl.Is.at_and(Sx.Wasm.Instr.binop{a, o}) == True{} : Bool}) -> {Sx.Wasm.Instr.binop{a, o} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}:
  match o:
    case Sx.Wasm.Binop.and{}: Equal.cong(Sx.Wasm.Numtype, Sx.Wasm.Instr, q => Sx.Wasm.Instr.binop{q, Sx.Wasm.Binop.and{}}, a, Sx.Wasm.Numtype.i64{}, is_i64(a, h))
    case Sx.Wasm.Binop.add{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.add{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.sub{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.sub{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.mul{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.mul{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.div{y0}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.div{y0}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.rem{y0}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.rem{y0}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.or{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.or{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.xor{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.xor{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.shl{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.shl{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.shr{y0}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.shr{y0}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.rotl{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.rotl{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.rotr{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.rotr{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.fdiv{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.fdiv{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.min{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.min{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.max{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.max{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Binop.copysign{}: K.ff({Sx.Wasm.Instr.binop{a, Sx.Wasm.Binop.copysign{}} == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h)

def at.and(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_and(x) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}:
  Vw.Instr.at.b(2n, x, y => Bl.Is.at_and(y), y => {y == Bl.Is.instr(Fo.Is.and{}, t) : Sx.Wasm.Instr}, h, {==},
    a => o => g => at.and.op(a, o, t, g))

def at.less.op(+a: Sx.Wasm.Numtype, o: Sx.Wasm.Relop, +t: U32, h: {Bl.Is.at_less(Sx.Wasm.Instr.relop{a, o}) == True{} : Bool}) -> {Sx.Wasm.Instr.relop{a, o} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}:
  match o:
    case Sx.Wasm.Relop.lt{False{}}: Equal.cong(Sx.Wasm.Numtype, Sx.Wasm.Instr, q => Sx.Wasm.Instr.relop{q, Sx.Wasm.Relop.lt{False{}}}, a, Sx.Wasm.Numtype.i64{}, is_i64(a, h))
    case Sx.Wasm.Relop.lt{True{}}: K.ff({Sx.Wasm.Instr.relop{a, Sx.Wasm.Relop.lt{True{}}} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Relop.eq{}: K.ff({Sx.Wasm.Instr.relop{a, Sx.Wasm.Relop.eq{}} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Relop.ne{}: K.ff({Sx.Wasm.Instr.relop{a, Sx.Wasm.Relop.ne{}} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Relop.gt{y0}: K.ff({Sx.Wasm.Instr.relop{a, Sx.Wasm.Relop.gt{y0}} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Relop.le{y0}: K.ff({Sx.Wasm.Instr.relop{a, Sx.Wasm.Relop.le{y0}} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Relop.ge{y0}: K.ff({Sx.Wasm.Instr.relop{a, Sx.Wasm.Relop.ge{y0}} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Relop.flt{}: K.ff({Sx.Wasm.Instr.relop{a, Sx.Wasm.Relop.flt{}} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Relop.fgt{}: K.ff({Sx.Wasm.Instr.relop{a, Sx.Wasm.Relop.fgt{}} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Relop.fle{}: K.ff({Sx.Wasm.Instr.relop{a, Sx.Wasm.Relop.fle{}} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)
    case Sx.Wasm.Relop.fge{}: K.ff({Sx.Wasm.Instr.relop{a, Sx.Wasm.Relop.fge{}} == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h)

def at.less(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_less(x) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}:
  Vw.Instr.at.b(4n, x, y => Bl.Is.at_less(y), y => {y == Bl.Is.instr(Fo.Is.less{}, t) : Sx.Wasm.Instr}, h, {==},
    a => o => g => at.less.op(a, o, t, g))

def at.pick.val(m: Maybe<&2, Sx.Wasm.Valtype>, +t: U32, h: {Bl.Is.at_pick(Sx.Wasm.Instr.select{m}) == True{} : Bool}) -> {Sx.Wasm.Instr.select{m} == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}:
  match m:
    case None{}: {==}
    case Some{v}: K.ff({Sx.Wasm.Instr.select{Some{v}} == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h)

def at.pick(x: Sx.Wasm.Instr, +t: U32, h: {Bl.Is.at_pick(x) == True{} : Bool}) -> {x == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}:
  Vw.Instr.at.b(14n, x, y => Bl.Is.at_pick(y), y => {y == Bl.Is.instr(Fo.Is.pick{}, t) : Sx.Wasm.Instr}, h, {==},
    m => g => at.pick.val(m, t, g))

def at.of(i: Fo.Is, +t: U32, +x: Sx.Wasm.Instr, h: {Bl.Is.at(i, t, x) == True{} : Bool}) -> {x == Bl.Is.instr(i, t) : Sx.Wasm.Instr}:
  match i:
    case Fo.Is.op{+o}: K.ff({x == Bl.Is.instr(Fo.Is.op{o}, t) : Sx.Wasm.Instr}, h)
    case Fo.Is.wrap{}: K.ff({x == Bl.Is.instr(Fo.Is.wrap{}, t) : Sx.Wasm.Instr}, h)
    case Fo.Is.from{}: K.ff({x == Bl.Is.instr(Fo.Is.from{}, t) : Sx.Wasm.Instr}, h)
    case Fo.Is.set{}: K.ff({x == Bl.Is.instr(Fo.Is.set{}, t) : Sx.Wasm.Instr}, h)
    case Fo.Is.bits{}: at.bits(x, t, h)
    case Fo.Is.wide{}: at.wide(x, t, h)
    case Fo.Is.tee{}: at.tee(x, t, h)
    case Fo.Is.get{}: at.get(x, t, h)
    case Fo.Is.num{+hi, +lo}: at.num(x, t, hi, lo, h)
    case Fo.Is.and{}: at.and(x, t, h)
    case Fo.Is.less{}: at.less(x, t, h)
    case Fo.Is.pick{}: at.pick(x, t, h)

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
    case Nil{} +k2: K.some.inj(Code(), k2, r, h)
    case Con{i, j2} Nil{}: K.none.some(Code(), {Nil{} == Bl.Is.code(Con{i, j2}, t, r) : Code()}, r, h)
    case Con{+i, +j2} Con{+x, +k2}: after.if(Bl.Is.at(i, t, x), j2, i, t, x, k2, r, {==}, h, g => after(j2, t, k2, r, g))
