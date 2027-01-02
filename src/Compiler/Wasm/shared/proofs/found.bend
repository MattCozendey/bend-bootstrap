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
import ../../../../Shared/proofs/split.bend as By

def Code() -> Data:
  List<&2, Sx.Wasm.Instr>

def num.of(n: Nat) -> Sx.Wasm.Numtype:
  match n:
    case 0n:
      Sx.Wasm.Numtype.i32{}
    case 1n:
      Sx.Wasm.Numtype.i64{}
    case 2n:
      Sx.Wasm.Numtype.f32{}
    case _:
      Sx.Wasm.Numtype.f64{}

def num.back(t: Sx.Wasm.Numtype) -> {num.of(Bl.Num.code(t)) == t : Sx.Wasm.Numtype}:
  match t:
    case Sx.Wasm.Numtype.i32{}:
      {==}
    case Sx.Wasm.Numtype.i64{}:
      {==}
    case Sx.Wasm.Numtype.f32{}:
      {==}
    case Sx.Wasm.Numtype.f64{}:
      {==}

def num.eq(+a: Sx.Wasm.Numtype, +b: Sx.Wasm.Numtype, h: {Nat.is_eq(Bl.Num.code(a), Bl.Num.code(b)) == True{} : Bool}) -> {a == b : Sx.Wasm.Numtype}:
  %num.back(a) : {_ == b : Sx.Wasm.Numtype}
  %num.back(b) : {num.of(Bl.Num.code(a)) == _ : Sx.Wasm.Numtype}
  Equal.cong(Nat, Sx.Wasm.Numtype, n => num.of(n), Bl.Num.code(a), Bl.Num.code(b), K.eq.nat(Bl.Num.code(a), Bl.Num.code(b), h))

# the instruction of a piece
def back(p: Bl.Piece) -> Sx.Wasm.Instr:
  match p:
    case Bl.Piece{0n, t, u, _, _}:
      Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.reinterpret{}, u}
    case Bl.Piece{1n, t, u, _, _}:
      Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.extend{False{}}, u}
    case Bl.Piece{2n, _, _, i, _}:
      Sx.Wasm.Instr.local_tee{i}
    case Bl.Piece{3n, _, _, i, _}:
      Sx.Wasm.Instr.local_get{i}
    case Bl.Piece{4n, _, _, _, w}:
      Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{w}}
    case Bl.Piece{5n, t, _, _, _}:
      Sx.Wasm.Instr.binop{t, Sx.Wasm.Binop.and{}}
    case Bl.Piece{6n, t, _, _, _}:
      Sx.Wasm.Instr.relop{t, Sx.Wasm.Relop.lt{False{}}}
    case _:
      Sx.Wasm.Instr.select{None{}}

def Back(m: Maybe<&2, Bl.Piece>, x: Sx.Wasm.Instr) -> Data:
  match m:
    case Some{p}:
      {back(p) == x : Sx.Wasm.Instr}
    case None{}:
      Unit

def back.of(x: Sx.Wasm.Instr) -> Back(Bl.Piece.of(x), x):
  match x:
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{_}}:
      Unit{}
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{_}}:
      {==}
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.f32{_}}:
      Unit{}
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.f64{_}}:
      Unit{}
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.v128{_}}:
      Unit{}
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.null{_}}:
      Unit{}
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.func{_}}:
      Unit{}
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.exn{_}}:
      Unit{}
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.extern{_}}:
      Unit{}
    case Sx.Wasm.Instr.unop{_, _}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.add{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.sub{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.mul{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.div{_}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.rem{_}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.and{}}:
      {==}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.or{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.xor{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.shl{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.shr{_}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.rotl{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.rotr{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.fdiv{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.min{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.max{}}:
      Unit{}
    case Sx.Wasm.Instr.binop{_, Sx.Wasm.Binop.copysign{}}:
      Unit{}
    case Sx.Wasm.Instr.eqz{_}:
      Unit{}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.eq{}}:
      Unit{}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.ne{}}:
      Unit{}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.lt{False{}}}:
      {==}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.lt{True{}}}:
      Unit{}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.gt{_}}:
      Unit{}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.le{_}}:
      Unit{}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.ge{_}}:
      Unit{}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.flt{}}:
      Unit{}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.fgt{}}:
      Unit{}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.fle{}}:
      Unit{}
    case Sx.Wasm.Instr.relop{_, Sx.Wasm.Relop.fge{}}:
      Unit{}
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.extend{False{}}, _}:
      {==}
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.extend{True{}}, _}:
      Unit{}
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.wrap{}, _}:
      Unit{}
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.convert{_}, _}:
      Unit{}
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.reinterpret{}, _}:
      {==}
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.trunc{_}, _}:
      Unit{}
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.trunc_sat{_}, _}:
      Unit{}
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.promote{}, _}:
      Unit{}
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.demote{}, _}:
      Unit{}
    case Sx.Wasm.Instr.vec{_}:
      Unit{}
    case Sx.Wasm.Instr.ref_null{_}:
      Unit{}
    case Sx.Wasm.Instr.ref_is_null{}:
      Unit{}
    case Sx.Wasm.Instr.ref_as_non_null{}:
      Unit{}
    case Sx.Wasm.Instr.ref_func{_}:
      Unit{}
    case Sx.Wasm.Instr.nop{}:
      Unit{}
    case Sx.Wasm.Instr.unreachable{}:
      Unit{}
    case Sx.Wasm.Instr.drop{}:
      Unit{}
    case Sx.Wasm.Instr.select{None{}}:
      {==}
    case Sx.Wasm.Instr.select{Some{_}}:
      Unit{}
    case Sx.Wasm.Instr.local_get{_}:
      {==}
    case Sx.Wasm.Instr.local_set{_}:
      Unit{}
    case Sx.Wasm.Instr.local_tee{_}:
      {==}
    case Sx.Wasm.Instr.global_get{_}:
      Unit{}
    case Sx.Wasm.Instr.global_set{_}:
      Unit{}
    case Sx.Wasm.Instr.table_get{_}:
      Unit{}
    case Sx.Wasm.Instr.table_set{_}:
      Unit{}
    case Sx.Wasm.Instr.table_size{_}:
      Unit{}
    case Sx.Wasm.Instr.table_grow{_}:
      Unit{}
    case Sx.Wasm.Instr.table_fill{_}:
      Unit{}
    case Sx.Wasm.Instr.table_copy{_, _}:
      Unit{}
    case Sx.Wasm.Instr.table_init{_, _}:
      Unit{}
    case Sx.Wasm.Instr.elem_drop{_}:
      Unit{}
    case Sx.Wasm.Instr.load{_, _, _}:
      Unit{}
    case Sx.Wasm.Instr.store{_, _, _}:
      Unit{}
    case Sx.Wasm.Instr.vload{_, _}:
      Unit{}
    case Sx.Wasm.Instr.vload_lane{_, _, _}:
      Unit{}
    case Sx.Wasm.Instr.vstore{_}:
      Unit{}
    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
      Unit{}
    case Sx.Wasm.Instr.memory_size{_}:
      Unit{}
    case Sx.Wasm.Instr.memory_grow{_}:
      Unit{}
    case Sx.Wasm.Instr.memory_fill{_}:
      Unit{}
    case Sx.Wasm.Instr.memory_copy{_, _}:
      Unit{}
    case Sx.Wasm.Instr.memory_init{_, _}:
      Unit{}
    case Sx.Wasm.Instr.data_drop{_}:
      Unit{}
    case Sx.Wasm.Instr.block{_, _}:
      Unit{}
    case Sx.Wasm.Instr.loop{_, _}:
      Unit{}
    case Sx.Wasm.Instr.if{_, _, _}:
      Unit{}
    case Sx.Wasm.Instr.try_table{_, _, _}:
      Unit{}
    case Sx.Wasm.Instr.br{_}:
      Unit{}
    case Sx.Wasm.Instr.br_if{_}:
      Unit{}
    case Sx.Wasm.Instr.br_table{_, _}:
      Unit{}
    case Sx.Wasm.Instr.br_on_null{_}:
      Unit{}
    case Sx.Wasm.Instr.br_on_non_null{_}:
      Unit{}
    case Sx.Wasm.Instr.return{}:
      Unit{}
    case Sx.Wasm.Instr.call{_}:
      Unit{}
    case Sx.Wasm.Instr.call_ref{_}:
      Unit{}
    case Sx.Wasm.Instr.call_indirect{_, _}:
      Unit{}
    case Sx.Wasm.Instr.return_call{_}:
      Unit{}
    case Sx.Wasm.Instr.return_call_ref{_}:
      Unit{}
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      Unit{}
    case Sx.Wasm.Instr.throw{_}:
      Unit{}
    case Sx.Wasm.Instr.throw_ref{}:
      Unit{}

def piece.eq(p: Bl.Piece, q: Bl.Piece, h: {Bl.Piece.is_eq(p, q) == True{} : Bool}) -> {p == q : Bl.Piece}:
  match p q:
    case Bl.Piece{+k, +t, +u, +x, +w} Bl.Piece{+k2, +t2, +u2, +x2, +w2}:
      +a5 = Cmp.is_eq(Word.cmp(64n, w, w2))
      +a4 = Bool.and(U32.is_eq(x, x2), a5)
      +a3 = Bool.and(Nat.is_eq(Bl.Num.code(u), Bl.Num.code(u2)), a4)
      +a2 = Bool.and(Nat.is_eq(Bl.Num.code(t), Bl.Num.code(t2)), a3)
      +h1 = {h : {Bool.and(Nat.is_eq(k, k2), a2) == True{} : Bool}}
      +h2 = K.and.r(Nat.is_eq(k, k2), a2, h1)
      +h3 = K.and.r(Nat.is_eq(Bl.Num.code(t), Bl.Num.code(t2)), a3, h2)
      +h4 = K.and.r(Nat.is_eq(Bl.Num.code(u), Bl.Num.code(u2)), a4, h3)
      %K.eq.nat(k, k2, K.and.l(Nat.is_eq(k, k2), a2, h1)) : {Bl.Piece{k, t, u, x, w} == Bl.Piece{_, t2, u2, x2, w2} : Bl.Piece}
      %num.eq(t, t2, K.and.l(Nat.is_eq(Bl.Num.code(t), Bl.Num.code(t2)), a3, h2)) : {Bl.Piece{k, t, u, x, w} == Bl.Piece{k, _, u2, x2, w2} : Bl.Piece}
      %num.eq(u, u2, K.and.l(Nat.is_eq(Bl.Num.code(u), Bl.Num.code(u2)), a4, h3)) : {Bl.Piece{k, t, u, x, w} == Bl.Piece{k, t, _, x2, w2} : Bl.Piece}
      %Q.eq.of(x, x2, K.and.l(U32.is_eq(x, x2), a5, h4)) : {Bl.Piece{k, t, u, x, w} == Bl.Piece{k, t, u, _, w2} : Bl.Piece}
      %W.eq.word(64n, w, w2, W.is_eq.cmp(Word.cmp(64n, w, w2), K.and.r(U32.is_eq(x, x2), a5, h4))) : {Bl.Piece{k, t, u, x, w} == Bl.Piece{k, t, u, x, _} : Bl.Piece}
      {==}

def same.eq(p: Maybe<&2, Bl.Piece>, q: Maybe<&2, Bl.Piece>, +x: Sx.Wasm.Instr, +y: Sx.Wasm.Instr, h: {Bl.Piece.same(p, q) == True{} : Bool}, a: Back(p, x), b: Back(q, y)) -> {x == y : Sx.Wasm.Instr}:
  match p q:
    case Some{+r} Some{+s}:
      %a : {_ == y : Sx.Wasm.Instr}
      %b : {back(r) == _ : Sx.Wasm.Instr}
      Equal.cong(Bl.Piece, Sx.Wasm.Instr, v => back(v), r, s, piece.eq(r, s, h))
    case Some{_} None{}:
      K.ff({x == y : Sx.Wasm.Instr}, h)
    case None{} Some{_}:
      K.ff({x == y : Sx.Wasm.Instr}, h)
    case None{} None{}:
      K.ff({x == y : Sx.Wasm.Instr}, h)

# x is y, when the numbers say so
def is.at(+x: Sx.Wasm.Instr, +y: Sx.Wasm.Instr, h: {Bl.Piece.same(Bl.Piece.of(x), Bl.Piece.of(y)) == True{} : Bool}) -> {x == y : Sx.Wasm.Instr}:
  same.eq(Bl.Piece.of(x), Bl.Piece.of(y), x, y, h, back.of(x), back.of(y))

def after(js: List<&2, Fo.Is>, +t: U32, k: Code(), +r: Code(), h: {Bl.After(js, t, k) == Some{r} : Maybe<&2, Code()>}) -> {k == Bl.Is.code(js, t, r) : Code()}:
  match js k:
    case Nil{} +k2:
      K.some.inj(Code(), k2, r, h)
    case Con{_, _} Nil{}:
      K.none.some(Code(), {k == Bl.Is.code(js, t, r) : Code()}, r, h)
    case Con{+i, +j2} Con{+x, +k2}:
      By.bool.of(Bl.Is.at(i, t, x), b => @h2: {Bl.After.if(b, Bl.After(j2, t, k2)) == Some{r} : Maybe<&2, Code()>} -> {Con{x, k2} == Con{Bl.Is.instr(i, t), Bl.Is.code(j2, t, r)} : Code()}, eb => h2 => (%Equal.sym(Sx.Wasm.Instr, x, Bl.Is.instr(i, t), is.at(x, Bl.Is.instr(i, t), eb)) : {Con{_, k2} == Con{Bl.Is.instr(i, t), Bl.Is.code(j2, t, r)} : Code()}; Equal.cong(Code(), Code(), q => Con{Bl.Is.instr(i, t), q}, k2, Bl.Is.code(j2, t, r), after(j2, t, k2, r, h2))), eb => h2 => K.none.some(Code(), {Con{x, k2} == Con{Bl.Is.instr(i, t), Bl.Is.code(j2, t, r)} : Code()}, r, h2))(h)
