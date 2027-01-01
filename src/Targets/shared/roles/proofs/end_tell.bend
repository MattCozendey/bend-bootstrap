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
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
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

# Bounds
# ------

def Cap.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old)) -> Ft.Cap(Gc.Pages.most(), Gc.Regs.end(r)):
  K.le.trans(Gc.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), Nat.mul(U32.to_nat(Gc.Pages.most()), Nt.Page.words()), Fr.end.cap(y, q, max, r, g, new, old, live), Fr.cap(y, q, max, r, g, new, old, live))

def few.fits(n: Nat, h: Gc.Le(n, 25n)) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Sg.fits.less(n, 25n, h, {==})

def len.fits(+a: Nat, +n: Nat) -> {Nt.Nat.fits(By.len(Et.Bytes(a, n))) == True{} : Bool}:
  few.fits(By.len(Et.Bytes(a, n)), Et.bytes.le(a, n))

# The run
# -------

def Tail.code(+b: Nat) -> Nt.Ins:
  Me.Tell.put(Me.Last.ask(), Me.Entry.request(Ma.Exp.address(Rt.L(1n)), Ma.Exp.length(Rt.L(2n))), Ma.Code.codec(b), Rt.L(5n), Rt.N(0n), 7n, x1 => _ => Ma.Ret.message(Rt.L(5n), x1))

def Tail.exps() -> List<&2, Nt.Exp>:
  Con{Cd.Fields.size(Me.Last.ask()), List.append(&2, Nt.Exp, Me.Last.ask(), Me.Entry.request(Ma.Exp.address(Rt.L(1n)), Ma.Exp.length(Rt.L(2n))))}

# the locals after Rt.ensure
def Tail.ls(+w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +p: Nat, +w6: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.adr{a}, Nt.Wd.num{n}, st1, w4, Nt.Wd.adr{p}, w6]

def gives(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +p: Nat, +w6: Nt.Wd, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +f8: {Nt.Nat.fits8(a) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}) ->
  Mp.Gives(Tail.exps(), Et.Nums(Db.eight(a), n), Rt.L(5n), Rt.N(0n), 7n, Nil{}, Tail.ls(w, a, n, st1, w4, p, w6), m, p, r, g):
  +va = {U32.from_nat(Db.eight(a)) : U32}
  +vn = {U32.from_nat(n) : U32}
  +b1 = S.Plus(Nil{}, S.Field(1))
  +b2 = S.Plus(b1, S.Field(0))
  +b3 = S.Plus(b2, S.Field(va))
  +b4 = S.Plus(b3, S.Field(vn))
  +l0 = Tail.ls(w, a, n, st1, w4, p, w6)
  +l1 = Nt.Wds.snoc(l0, Nt.Wd.num{By.len(b1)})
  +l2 = Nt.Wds.snoc(l1, Nt.Wd.num{By.len(b2)})
  +l3 = Nt.Wds.snoc(l2, Nt.Wd.num{By.len(b3)})
  ({==}, ({==}, (Mf.three.exp(R.St(S.Mem.with(b2, m, p), r, g), l2, Rt.L(5n), Rt.L(8n), Ma.Exp.address(Rt.L(1n)), Nt.Wd.adr{p}, Nt.Wd.num{By.len(b2)}, S.Wd.u32(va), {==}, {==}, address.exp(Ss.Here{S.Mem.with(b2, m, p), r, g, Nil{}, Nil{}}, l2, a, {==}, fa, f8)),
    (Mf.three.exp(R.St(S.Mem.with(b3, m, p), r, g), l3, Rt.L(5n), Rt.L(9n), Ma.Exp.length(Rt.L(2n)), Nt.Wd.adr{p}, Nt.Wd.num{By.len(b3)}, S.Wd.u32(vn), {==}, {==}, length.exp(Ss.Here{S.Mem.with(b3, m, p), r, g, Nil{}, Nil{}}, l3, n, {==}, fn)),
      ({==}, Unit{})))))

# the memory then. bs: the bytes of the message
def Mem.told(+bs: S.Bytes(), +m: List<&2, Nt.Wd>, +p: Nat) -> List<&2, Nt.Wd>:
  Nt.Wds.set(S.Mem.with(bs, m, p), 0n, Nt.Wd.slot{p, By.len(bs)})

# LEMMA: the code after Rt.ensure, with the steps for a field
def tail.run(+j: Nat, +gs: Cl.Funs(), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +n: Nat, +p: Nat, +two: Gc.Le(2n, p), +room: Gc.Le(Nat.add(8n, p), Gc.Regs.end(r)),
  +fa: {Nt.Nat.fits(a) == True{} : Bool}, +f8: {Nt.Nat.fits8(a) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w6: Nt.Wd) ->
  {Nt.Ins.run(6n+j, Tail.code(b), Tail.ls(w, a, n, st1, w4, p, w6), R.St(m, r, g), gs) == Nt.Res.ret{Nt.Status.more(), R.St(Mem.told(Et.Bytes(Db.eight(a), n), m, p), r, g)} : Nt.Res}:
  +vs = Et.Nums(Db.eight(a), n)
  +bs = Et.Bytes(Db.eight(a), n)
  +end = Gc.Regs.end(r)
  +l0 = Tail.ls(w, a, n, st1, w4, p, w6)
  +l5 = Mp.Locs(vs, Nil{}, l0)
  +m2 = S.Mem.with(bs, m, p)
  +sw = {Nt.Wd.slot{p, By.len(bs)} : Nt.Wd}
  +z = {Nt.Res.ret{Nt.Status.more(), R.St(Mem.told(bs, m, p), r, g)} : Nt.Res}
  +k = Nt.Byte.words(By.len(bs))
  +le = {K.le.trans(Nat.add(k, p), Nat.add(8n, p), end, L.le.right(k, 8n, p, Et.words.le(Db.eight(a), n)), room) : Gc.Le(Nat.add(k, p), end)}
  +pe = {K.le.trans(1n+p, Nat.add(8n, p), end, L.le.right(1n, 8n, p, {==}), room) : Gc.Le(1n+p, end)}
  Do.does.ok(Tail.code(b), 5n+j, l0, R.St(m, r, g), gs, z,
    Mp.put.does(Tail.exps(), vs, Ma.Code.codec(b), Rt.L(5n), Rt.N(0n), 7n, x1 => _ => Ma.Ret.message(Rt.L(5n), x1), Nil{}, l0, m, p, r, g, end, 5n+j, gs, z, fw, gives(m, r, g, w, a, n, st1, w4, p, w6, fa, f8, fn),
      (Gr.live.pages(y, q, max, r, g, new, old, live), (Cap.of(y, q, max, r, g, new, old, live), (two, le))), K.le.add(5n, j),
      (0n, (sw, (R.St(Mem.told(bs, m, p), r, g), ({==}, (Rk.exp.op(Ss.Here{m2, r, g, new, old}, Nt.Op.slot{}, Rt.L(5n), Rt.L(11n), l5, Nt.Wd.adr{p}, Nt.Wd.num{By.len(bs)}, Some{sw}, {==}, {==},
          Dz.slot.op(p, By.len(bs), P.to.eight(y, q, max, r, g, new, old, live, p, pe), len.fits(Db.eight(a), n))),
        (Hp.store(y, q, max, m2, r, g, new, old, live, 0n, sw, M.lt.of(0n, end, K.le.trans(1n, 1n+p, end, K.le.of_zero(p), pe)), {==}), (Nt.Status.more(), ({==}, {==}))))))))))
