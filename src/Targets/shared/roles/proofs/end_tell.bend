# The message with a request, in the memory
# =========================================
#
# The bytes of the request are from the word a on, and the message goes past them, to the word p. The first word of the memory names it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/gc_input.bend as Gi
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_put.bend as P
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../codec.bend as Cd
import ../message.bend as Me
import ../main.bend as Ma
import ./field_spec.bend as S
import ./row_bytes.bend as Rb
import ./slots_run.bend as R
import ./message_fields.bend as Mf
import ./message_put.bend as Mp
import ./closed.bend as Cl
import ./end_text.bend as Et

# Expressions
# -----------

def sub.zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def u32.wd(u: U32) -> {Nt.Op.u32.of(True{}, u) == Some{S.Wd.u32(u)} : Maybe<&2, Nt.Wd>}:
  match u:
    case U32{_}:
      {==}

def wd.fit(u: U32) -> {Nt.Wd.fit(S.Wd.u32(u)) == Some{S.Wd.u32(u)} : Maybe<&2, Nt.Wd>}:
  match u:
    case U32{_}:
      {==}

def u32.op(+n: Nat, +y: Nt.Wd, +f: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.u32_of_num{}, Nt.Wd.num{n}, y) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}:
  +u = {U32.from_nat(n) : U32}
  %Equal.sym(Bool, Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), True{}, f) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.u32.of(_, u), w => Nt.Wd.fit(w)) == Some{S.Wd.u32(u)} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.u32.of(True{}, u), Some{S.Wd.u32(u)}, u32.wd(u)) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, _, w => Nt.Wd.fit(w)) == Some{S.Wd.u32(u)} : Maybe<&2, Nt.Wd>}
  wd.fit(u)

def mul.op(+a: Nat, +f: {Nt.Nat.fits8(a) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{a}, Nt.Wd.num{8n}) == Some{Nt.Wd.num{Db.eight(a)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nat, Nat.mul(8n, a), Db.eight(a), Et.eight.mul(a)) : {Nt.Op.fit(Nt.Nat.fits(_), Nt.Wd.num{_}) == Some{Nt.Wd.num{Db.eight(a)}} : Maybe<&2, Nt.Wd>}
  O.fit.yes(Nt.Wd.num{Db.eight(a)}, Nt.Nat.fits(Db.eight(a)), f)

def num.op(+a: Nat, +f: {Nt.Nat.fits(a) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{a}, Nt.Wd.adr{0n}) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}:
  %sub.zero(a) : {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{a}, Nt.Wd.adr{0n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.span(a, 0n, K.le.of_zero(a), (%Equal.sym(Nat, Nat.sub(a, 0n), a, sub.zero(a)) : {Nt.Nat.fits(_) == True{} : Bool}; f))

# the byte address of the word that the local 1 has
def address.exp(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +a: Nat, +get: {Nt.Wds.get(ls, 1n) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(a) == True{} : Bool}, +f8: {Nt.Nat.fits8(a) == True{} : Bool}) ->
  {Nt.State.exp(Ss.Here.state(h), Ma.Exp.address(Rt.L(1n)), ls) == Some{S.Wd.u32(U32.from_nat(Db.eight(a)))} : Maybe<&2, Nt.Wd>}:
  +e1 = Rt.Num(Rt.L(1n))
  +e2 = {Nt.Exp.op{Nt.Op.mul{}, e1, Rt.N(8n)} : Nt.Exp}
  +r = {Some{S.Wd.u32(U32.from_nat(Db.eight(a)))} : Maybe<&2, Nt.Wd>}
  Rk.exp.op(h, Nt.Op.u32_of_num{}, e2, Sl.Exp.any(), ls, Nt.Wd.num{Db.eight(a)}, Nt.Wd.none{}, r,
    Rk.exp.op(h, Nt.Op.mul{}, e1, Rt.N(8n), ls, Nt.Wd.num{a}, Nt.Wd.num{8n}, Some{Nt.Wd.num{Db.eight(a)}},
      Rk.exp.op(h, Nt.Op.span{}, Rt.L(1n), Rt.A(0n), ls, Nt.Wd.adr{a}, Nt.Wd.adr{0n}, Some{Nt.Wd.num{a}}, Rk.exp.loc(h, 1n, ls, Nt.Wd.adr{a}, get), Rk.exp.imm(h, Nt.Wd.adr{0n}, ls), num.op(a, f)),
      Rk.exp.imm(h, Nt.Wd.num{8n}, ls), mul.op(a, f8)), Rk.exp.imm(h, Nt.Wd.none{}, ls), u32.op(Db.eight(a), Nt.Wd.none{}, f8))

def length.exp(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +n: Nat, +get: {Nt.Wds.get(ls, 2n) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(n) == True{} : Bool}) ->
  {Nt.State.exp(Ss.Here.state(h), Ma.Exp.length(Rt.L(2n)), ls) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}:
  Rk.exp.op(h, Nt.Op.u32_of_num{}, Rt.L(2n), Sl.Exp.any(), ls, Nt.Wd.num{n}, Nt.Wd.none{}, Some{S.Wd.u32(U32.from_nat(n))}, Rk.exp.loc(h, 2n, ls, Nt.Wd.num{n}, get), Rk.exp.imm(h, Nt.Wd.none{}, ls), u32.op(n, Nt.Wd.none{}, f))
