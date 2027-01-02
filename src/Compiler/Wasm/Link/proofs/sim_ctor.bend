# Link: the code of a test of constructors does what the test says
# ================================================================
#
# For the constructors that can be numbers, the code looks for both forms. Each
# piece of the code gives one Bool of the halves of the word (finds.bend), and the whole is
# what Native says (shown.bend).

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Program/impl.bend as Pg
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./range.bend as Ra
import ./special.bend as Sp
import ./ctors.bend as Ct
import ./finds.bend as Fi
import ./place.bend as Pc
import ./short.bend as Sh
import ./seen.bend as Se
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By
import ./shown.bend as Wy
import ./uses.bend as Us

# The pieces
# ----------
#
# Of each piece: its code, and the Bool that it gives

def Fs() -> Data:
  List<&2, Fg.Fr>

def and32() -> Fg.Fr:
  Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.and{}}}}

def or32() -> Fg.Fr:
  Fg.Fr.as{C.As.op{C.Op.bin32{Sx.Wasm.Binop.or{}}}}

def lab.fs(+n: Nu.Nums, +k: Tb.Key()) -> Fs():
  [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.four{Nu.Lab(n, k)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}]

def lab.v(+n: Nu.Nums, +k: Tb.Key(), +hx: U32) -> Bool:
  U32.is_eq(U32.shrn(hx, 7n), Nu.Lab(n, k))

def packed.fs() -> Fs():
  [Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}]

def packed.v(+hx: U32, +lx: U32) -> Bool:
  U321.Lt(hx, lx, 8192, 0)

def own.fs(s: Nt.Special) -> Fs():
  match s:
    case Nt.Special.zero{}:
      [Fg.Fr.as{C.As.i64{2064, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}]
    case Nt.Special.succ{}:
      [Fg.Fr.as{C.As.i64{2064, 1}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 4294967295}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}]
    case Nt.Special.wnil{}:
      [Fg.Fr.as{C.As.i64{2320, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}]
    case Nt.Special.wcon{}:
      [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 19}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.sub{}}}}, Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}]
    case Nt.Special.u32{}:
      [Fg.Fr.as{C.As.i64{0, 39}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 17}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}]
    case Nt.Special.none{}:
      Nil{}

def own.v(s: Nt.Special, +hx: U32, +lx: U32) -> Bool:
  match s:
    case Nt.Special.zero{}:
      Bool.and(U32.is_eq(hx, 2064), U32.is_eq(lx, 0))
    case Nt.Special.succ{}:
      Ct.Next(hx, lx)
    case Nt.Special.wnil{}:
      Bool.and(U32.is_eq(hx, 2320), U32.is_eq(lx, 0))
    case Nt.Special.wcon{}:
      Ra.Range(U32.shrn(hx, 7n), 19, 32)
    case Nt.Special.u32{}:
      U32.is_eq(U32.shrn(hx, 7n), 17)
    case Nt.Special.none{}:
      False{}

def few.fs.if(few: Bool, +q: Nat) -> Fs():
  match few:
    case True{}:
      [Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 47}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, Tg.Count(1n+q)}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}]
    case False{}:
      [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}]

def few.fs(i: Nat) -> Fs():
  match i:
    case 0n:
      [Fg.Fr.as{C.As.i64{0, 32}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.shr{False{}}}}}, Fg.Fr.as{C.As.i64{0, 63}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.i64{0, 16}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}]
    case 1n+(+q):
      few.fs.if(Nat.is_lt(q, 15n), q)

def few.v.if(few: Bool, +q: Nat, +hx: U32, +lx: U32) -> Bool:
  match few:
    case True{}:
      U32.is_eq(U32.and(hx, 47), Tg.Count(1n+q))
    case False{}:
      U321.Lt(hx, lx, 0, 0)

def few.v(i: Nat, +hx: U32, +lx: U32) -> Bool:
  match i:
    case 0n:
      U32.is_eq(U32.and(hx, 63), 16)
    case 1n+(+q):
      few.v.if(Nat.is_lt(q, 15n), q, hx, lx)

def cell.fs.if(few: Bool, +q: Nat, +n: Nu.Nums, +k: Tb.Key()) -> Fs():
  match few:
    case True{}:
      [Fg.Fr.as{C.As.mask{C.Mask.no_data{}}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.and{}}}}, Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(n, k), Tg.Count(1n+q)), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}]
    case False{}:
      [Fg.Fr.as{C.As.i64{0, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}]

def cell.fs(i: Nat, +n: Nu.Nums, +k: Tb.Key()) -> Fs():
  match i:
    case 0n:
      [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(n, k), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}]
    case 1n+(+q):
      cell.fs.if(Nat.is_lt(q, 15n), q, n, k)

def cell.v.if(few: Bool, +q: Nat, +n: Nu.Nums, +k: Tb.Key(), +hx: U32, +lx: U32) -> Bool:
  match few:
    case True{}:
      Bool.and(U32.is_eq(U32.and(hx, 4294967215), Em.Hi(Nu.Lab(n, k), Tg.Count(1n+q))), U32.is_eq(U32.and(lx, 0), 0))
    case False{}:
      U321.Lt(hx, lx, 0, 0)

def cell.v(i: Nat, +n: Nu.Nums, +k: Tb.Key(), +hx: U32, +lx: U32) -> Bool:
  match i:
    case 0n:
      Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(n, k), 16)), U32.is_eq(lx, 0))
    case 1n+(+q):
      cell.v.if(Nat.is_lt(q, 15n), q, n, k, hx, lx)

# The code of the pieces
# ----------------------

def few.run(i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Sh.Fin(p, Em.Is.count(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, few.v(i, hx, lx), st):
  match i:
    case 0n:
      Pc.frag(p, Em.Is.count(0n, ps), ps, few.fs(0n), Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{few.v(0n, hx, lx)}, st}, h, l, r, {==}, {==})
    case 1n+(+q):
      By.bool(Nat.is_lt(q, 15n), few => Sh.Fin(p, Em.Is.count.if(few, 1n+q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, few.v.if(few, q, hx, lx), st), Pc.frag(p, Em.Is.count.if(True{}, 1n+q, ps), ps, few.fs.if(True{}, q), Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{few.v.if(True{}, q, hx, lx)}, st}, h, l, r, {==}, {==}), Pc.frag(p, Em.Is.count.if(False{}, 1n+q, ps), ps, few.fs.if(False{}, q), Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{few.v.if(False{}, q, hx, lx)}, st}, h, l, r, {==}, {==}))

def or.run(f: Bool, i: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Sh.Fin(p, Em.Is.fields.if(f, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Wy.or.few(f, packed.v(hx, lx), few.v(i, hx, lx)), st):
  match f i:
    case True{} 0n:
      Pc.frag(p, Em.Is.fields.if(True{}, 0n, Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, few.fs(0n), [or32()])})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(packed.v(hx, lx), few.v(0n, hx, lx))}, st}, hx, lx, r, {==}, {==})
    case True{} 1n+(+q):
      By.bool(Nat.is_lt(q, 15n), few => Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few, 1n+q, Em.Put.either(ps))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Bool.or(packed.v(hx, lx), few.v.if(few, q, hx, lx)), st), Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.either(ps))))), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, few.fs.if(True{}, q), [or32()])})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(packed.v(hx, lx), few.v.if(True{}, q, hx, lx))}, st}, hx, lx, r, {==}, {==}), Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.either(ps))))), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, few.fs.if(False{}, q), [or32()])})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(packed.v(hx, lx), few.v.if(False{}, q, hx, lx))}, st}, hx, lx, r, {==}, {==}))
    case False{} 0n:
      Pc.frag(p, Em.Is.fields.if(False{}, 0n, Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, few.fs(0n), [and32()])}})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(packed.v(hx, lx)), few.v(0n, hx, lx))}, st}, hx, lx, r, {==}, {==})
    case False{} 1n+(+q):
      By.bool(Nat.is_lt(q, 15n), few => Sh.Fin(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(few, 1n+q, Em.Put.both(ps)))))), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Bool.and(Bool.not(packed.v(hx, lx)), few.v.if(few, q, hx, lx)), st), Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(True{}, 1n+q, Em.Put.both(ps)))))), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, few.fs.if(True{}, q), [and32()])}})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(packed.v(hx, lx)), few.v.if(True{}, q, hx, lx))}, st}, hx, lx, r, {==}, {==}), Pc.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.get(Pc.Pl.t(p), Em.Is.count.if(False{}, 1n+q, Em.Put.both(ps)))))), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.as{C.As.op{C.Op.eqz32{}}}, Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, few.fs.if(False{}, q), [and32()])}})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.not(packed.v(hx, lx)), few.v.if(False{}, q, hx, lx))}, st}, hx, lx, r, {==}, {==}))

def cell.run(i: Nat, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Sh.Fin(p, Em.Is.cell(i, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, cell.v(i, Pc.Pl.n(p), k, hx, lx), st):
  match i:
    case 0n:
      Pc.frag(p, Em.Is.cell(0n, k, ps), ps, cell.fs(0n, Pc.Pl.n(p), k), Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{cell.v(0n, Pc.Pl.n(p), k, hx, lx)}, st}, h, l, r, {==}, {==})
    case 1n+(+q):
      By.bool(Nat.is_lt(q, 15n), few => Sh.Fin(p, Em.Is.cell.if(few, 1n+q, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, cell.v.if(few, q, Pc.Pl.n(p), k, hx, lx), st), Pc.frag(p, Em.Is.cell.if(True{}, 1n+q, k, ps), ps, cell.fs.if(True{}, q, Pc.Pl.n(p), k), Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{cell.v.if(True{}, q, Pc.Pl.n(p), k, hx, lx)}, st}, h, l, r, {==}, {==}), Pc.frag(p, Em.Is.cell.if(False{}, 1n+q, k, ps), ps, cell.fs.if(False{}, q, Pc.Pl.n(p), k), Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{cell.v.if(False{}, q, Pc.Pl.n(p), k, hx, lx)}, st}, h, l, r, {==}, {==}))

def ctor.run(s: Nt.Special, +k: Tb.Key(), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Sh.Fin(p, Em.Is.ctor(s, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Bool.or(own.v(s, hx, lx), lab.v(Pc.Pl.n(p), k, hx)), st):
  match s:
    case Nt.Special.zero{}:
      Pc.frag(p, Em.Is.ctor(Nt.Special.zero{}, k, Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, own.fs(Nt.Special.zero{}), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, lab.fs(Pc.Pl.n(p), k), Con{or32(), Nil{}})})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(own.v(Nt.Special.zero{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.succ{}:
      Pc.frag(p, Em.Is.ctor(Nt.Special.succ{}, k, Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, own.fs(Nt.Special.succ{}), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, lab.fs(Pc.Pl.n(p), k), Con{or32(), Nil{}})})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(own.v(Nt.Special.succ{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.wnil{}:
      Pc.frag(p, Em.Is.ctor(Nt.Special.wnil{}, k, Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, own.fs(Nt.Special.wnil{}), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, lab.fs(Pc.Pl.n(p), k), Con{or32(), Nil{}})})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(own.v(Nt.Special.wnil{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.wcon{}:
      Pc.frag(p, Em.Is.ctor(Nt.Special.wcon{}, k, Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, own.fs(Nt.Special.wcon{}), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, lab.fs(Pc.Pl.n(p), k), Con{or32(), Nil{}})})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(own.v(Nt.Special.wcon{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.u32{}:
      Pc.frag(p, Em.Is.ctor(Nt.Special.u32{}, k, Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, own.fs(Nt.Special.u32{}), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, lab.fs(Pc.Pl.n(p), k), Con{or32(), Nil{}})})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(own.v(Nt.Special.u32{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.none{}:
      Pc.frag(p, Em.Is.ctor(Nt.Special.none{}, k, Pc.Pl.t(p), ps), ps, lab.fs(Pc.Pl.n(p), k), Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.or(own.v(Nt.Special.none{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx))}, st}, h, l, r, {==}, {==})

def both.run(s: Nt.Special, +k: Tb.Key(), e: {Wy.name(s) == Some{k} : Maybe<&2, Tb.Key()>}, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Sh.Fin(p, Em.Is.exact.if(True{}, s, k, Em.Special.count(s), Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Bool.and(Bool.or(own.v(s, hx, lx), lab.v(Pc.Pl.n(p), k, hx)), Bool.or(packed.v(hx, lx), cell.v(Em.Special.count(s), Pc.Pl.n(p), k, hx, lx))), st):
  match s:
    case Nt.Special.zero{}:
      Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.zero{}, k, Em.Special.count(Nt.Special.zero{}), Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, own.fs(Nt.Special.zero{}), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, lab.fs(Pc.Pl.n(p), k), Con{or32(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, cell.fs(Em.Special.count(Nt.Special.zero{}), Pc.Pl.n(p), k), [or32(), and32()])})}})})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(own.v(Nt.Special.zero{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx)), Bool.or(packed.v(hx, lx), cell.v(Em.Special.count(Nt.Special.zero{}), Pc.Pl.n(p), k, hx, lx)))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.succ{}:
      Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.succ{}, k, Em.Special.count(Nt.Special.succ{}), Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, own.fs(Nt.Special.succ{}), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, lab.fs(Pc.Pl.n(p), k), Con{or32(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, cell.fs(Em.Special.count(Nt.Special.succ{}), Pc.Pl.n(p), k), [or32(), and32()])})}})})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(own.v(Nt.Special.succ{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx)), Bool.or(packed.v(hx, lx), cell.v(Em.Special.count(Nt.Special.succ{}), Pc.Pl.n(p), k, hx, lx)))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.wnil{}:
      Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.wnil{}, k, Em.Special.count(Nt.Special.wnil{}), Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, own.fs(Nt.Special.wnil{}), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, lab.fs(Pc.Pl.n(p), k), Con{or32(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, cell.fs(Em.Special.count(Nt.Special.wnil{}), Pc.Pl.n(p), k), [or32(), and32()])})}})})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(own.v(Nt.Special.wnil{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx)), Bool.or(packed.v(hx, lx), cell.v(Em.Special.count(Nt.Special.wnil{}), Pc.Pl.n(p), k, hx, lx)))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.wcon{}:
      Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.wcon{}, k, Em.Special.count(Nt.Special.wcon{}), Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, own.fs(Nt.Special.wcon{}), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, lab.fs(Pc.Pl.n(p), k), Con{or32(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, cell.fs(Em.Special.count(Nt.Special.wcon{}), Pc.Pl.n(p), k), [or32(), and32()])})}})})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(own.v(Nt.Special.wcon{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx)), Bool.or(packed.v(hx, lx), cell.v(Em.Special.count(Nt.Special.wcon{}), Pc.Pl.n(p), k, hx, lx)))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.u32{}:
      Pc.frag(p, Em.Is.exact.if(True{}, Nt.Special.u32{}, k, Em.Special.count(Nt.Special.u32{}), Pc.Pl.t(p), ps), ps, Con{Fg.Fr.tee{}, List.append(&2, Fg.Fr, own.fs(Nt.Special.u32{}), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, lab.fs(Pc.Pl.n(p), k), Con{or32(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, packed.fs(), Con{Fg.Fr.get{}, List.append(&2, Fg.Fr, cell.fs(Em.Special.count(Nt.Special.u32{}), Pc.Pl.n(p), k), [or32(), and32()])})}})})}, Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{Bool.and(Bool.or(own.v(Nt.Special.u32{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx)), Bool.or(packed.v(hx, lx), cell.v(Em.Special.count(Nt.Special.u32{}), Pc.Pl.n(p), k, hx, lx)))}, st}, hx, lx, r, {==}, {==})
    case Nt.Special.none{}:
      K.none.some(Tb.Key(), Sh.Fin(p, Em.Is.exact.if(True{}, Nt.Special.none{}, k, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Bool.and(Bool.or(own.v(Nt.Special.none{}, hx, lx), lab.v(Pc.Pl.n(p), k, hx)), Bool.or(packed.v(hx, lx), cell.v(Em.Special.count(Nt.Special.none{}), Pc.Pl.n(p), k, hx, lx))), st), k, e)

# What the pieces say of the word
# -------------------------------

def few.says(i: Nat, +x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}) -> {few.v(i, hx, lx) == Wy.Way.few(Wy.Way.of(x), i) : Bool}:
  match i:
    case 0n:
      Fi.plain(x, n, hx, lx, m, w, v)
    case 1n+(+q):
      By.bool.of(Nat.is_lt(q, 15n), few => {few.v.if(few, q, hx, lx) == Bool.and(Ct.Counts(x, 1n+q), few) : Bool},
        +g => Equal.trans(Bool, few.v.if(True{}, q, hx, lx), Ct.Counts(x, 1n+q), Bool.and(Ct.Counts(x, 1n+q), True{}), Fi.counts(x, n, hx, lx, m, w, v, 1n+q, g), Equal.sym(Bool, Bool.and(Ct.Counts(x, 1n+q), True{}), Ct.Counts(x, 1n+q), K.and.t(Ct.Counts(x, 1n+q)))),
        _ => Equal.trans(Bool, few.v.if(False{}, q, hx, lx), False{}, Bool.and(Ct.Counts(x, 1n+q), False{}), Fi.never(hx, lx), Equal.sym(Bool, Bool.and(Ct.Counts(x, 1n+q), False{}), False{}, K.and.f(Ct.Counts(x, 1n+q)))))

def and.turn(a: Bool, b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def cell.says(i: Nat, +x: Nt.Wd, +n: Nu.Nums, +k: Tb.Key(), g: Us.Knows(Em.Is.cell(i, k, Nil{}), n), +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}) -> {cell.v(i, n, k, hx, lx) == Bool.and(Ct.Lab(x, k), Wy.Way.few(Wy.Way.of(x), i)) : Bool}:
  match i:
    case 0n:
      (uk, _) = g
      Equal.trans(Bool, cell.v(0n, n, k, hx, lx), Bool.and(Ct.Plain(x), Ct.Lab(x, k)), Bool.and(Ct.Lab(x, k), Ct.Plain(x)), Fi.bare(x, n, hx, lx, m, w, v, k, uk), and.turn(Ct.Plain(x), Ct.Lab(x, k)))
    case 1n+(+q):
      By.bool.of(Nat.is_lt(q, 15n), few => @g: Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), n) -> {cell.v.if(few, q, n, k, hx, lx) == Bool.and(Ct.Lab(x, k), Bool.and(Ct.Counts(x, 1n+q), few)) : Bool},
        +g => \{Tuple: uk => _ => (%Equal.sym(Bool, Bool.and(Ct.Counts(x, 1n+q), True{}), Ct.Counts(x, 1n+q), K.and.t(Ct.Counts(x, 1n+q))) : {cell.v.if(True{}, q, n, k, hx, lx) == Bool.and(Ct.Lab(x, k), _) : Bool}; Fi.celled(x, n, hx, lx, m, w, v, k, uk, 1n+q, g))},
        _ => _ => (%Equal.sym(Bool, Bool.and(Ct.Counts(x, 1n+q), False{}), False{}, K.and.f(Ct.Counts(x, 1n+q))) : {cell.v.if(False{}, q, n, k, hx, lx) == Bool.and(Ct.Lab(x, k), _) : Bool}; Equal.trans(Bool, U321.Lt(hx, lx, 0, 0), False{}, Bool.and(Ct.Lab(x, k), False{}), Fi.never(hx, lx), Equal.sym(Bool, Bool.and(Ct.Lab(x, k), False{}), False{}, K.and.f(Ct.Lab(x, k))))))(g)

def own.says(s: Nt.Special, -k: Tb.Key(), e: {Wy.name(s) == Some{k} : Maybe<&2, Tb.Key()>}, +x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +m: Nu.Made(n), +w: Re.Whole(n, x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}) -> {own.v(s, hx, lx) == Ct.Is(s, x) : Bool}:
  match s:
    case Nt.Special.zero{}:
      Fi.zero(x, n, hx, lx, m, w, v)
    case Nt.Special.succ{}:
      Fi.succ(x, n, hx, lx, m, w, v)
    case Nt.Special.wnil{}:
      Fi.wnil(x, n, hx, lx, m, w, v)
    case Nt.Special.wcon{}:
      Fi.wcon(x, n, hx, lx, m, w, v)
    case Nt.Special.u32{}:
      Fi.u32(x, n, hx, lx, m, w, v)
    case Nt.Special.none{}:
      K.none.some(Tb.Key(), {False{} == Ct.Is(Nt.Special.none{}, x) : Bool}, k, e)

# The tests
# ---------

def ok.of(+x: Nt.Wd, +y: Nt.Wd, +k: Tb.Key(), +i: Nat, +n: Nu.Nums, o: Re.Ok(n, x)) -> Wy.Way.Ok(Wy.Way.of(x)):
  K.p2.fst(Wy.Way.Ok(Wy.Way.of(x)), K.P2({Nt.Test.calc(Nt.Test.ctor{k}, x, y) == Some{Nt.Label.is(Wy.Way.label(Wy.Way.of(x)), k)} : Maybe<&2, Bool>}, K.P2({Nt.Test.calc(Nt.Test.count{k, i}, x, y) == Wy.Way.count(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}, {Nt.Test.calc(Nt.Test.exact{k, i}, x, y) == Wy.Way.exact(Wy.Way.of(x), k, i) : Maybe<&2, Bool>})), Wy.shows(x, y, k, i, n, o))

def ctor.said(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Some{Nt.Label.is(Wy.Way.label(Wy.Way.of(x)), k)} == Some{b} : Maybe<&2, Bool>}:
  (%K.p2.fst({Nt.Test.calc(Nt.Test.ctor{k}, x, y) == Some{Nt.Label.is(Wy.Way.label(Wy.Way.of(x)), k)} : Maybe<&2, Bool>}, K.P2({Nt.Test.calc(Nt.Test.count{k, 0n}, x, y) == Wy.Way.count(Wy.Way.of(x), k, 0n) : Maybe<&2, Bool>}, {Nt.Test.calc(Nt.Test.exact{k, 0n}, x, y) == Wy.Way.exact(Wy.Way.of(x), k, 0n) : Maybe<&2, Bool>}), K.p2.snd(Wy.Way.Ok(Wy.Way.of(x)), K.P2({Nt.Test.calc(Nt.Test.ctor{k}, x, y) == Some{Nt.Label.is(Wy.Way.label(Wy.Way.of(x)), k)} : Maybe<&2, Bool>}, K.P2({Nt.Test.calc(Nt.Test.count{k, 0n}, x, y) == Wy.Way.count(Wy.Way.of(x), k, 0n) : Maybe<&2, Bool>}, {Nt.Test.calc(Nt.Test.exact{k, 0n}, x, y) == Wy.Way.exact(Wy.Way.of(x), k, 0n) : Maybe<&2, Bool>})), Wy.shows(x, y, k, 0n, Pc.Pl.n(p), Se.Whole.ok(Pc.Pl.n(p), x, hx, lx, w)))) : {_ == Some{b} : Maybe<&2, Bool>}; Wy.ran(Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.ctor{k}, x, y), b, e))

def count.said(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +i: Nat, e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Wy.Way.count(Wy.Way.of(x), k, i) == Some{b} : Maybe<&2, Bool>}:
  (%K.p2.fst({Nt.Test.calc(Nt.Test.count{k, i}, x, y) == Wy.Way.count(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}, {Nt.Test.calc(Nt.Test.exact{k, i}, x, y) == Wy.Way.exact(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}, K.p2.snd({Nt.Test.calc(Nt.Test.ctor{k}, x, y) == Some{Nt.Label.is(Wy.Way.label(Wy.Way.of(x)), k)} : Maybe<&2, Bool>}, K.P2({Nt.Test.calc(Nt.Test.count{k, i}, x, y) == Wy.Way.count(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}, {Nt.Test.calc(Nt.Test.exact{k, i}, x, y) == Wy.Way.exact(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}), K.p2.snd(Wy.Way.Ok(Wy.Way.of(x)), K.P2({Nt.Test.calc(Nt.Test.ctor{k}, x, y) == Some{Nt.Label.is(Wy.Way.label(Wy.Way.of(x)), k)} : Maybe<&2, Bool>}, K.P2({Nt.Test.calc(Nt.Test.count{k, i}, x, y) == Wy.Way.count(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}, {Nt.Test.calc(Nt.Test.exact{k, i}, x, y) == Wy.Way.exact(Wy.Way.of(x), k, i) : Maybe<&2, Bool>})), Wy.shows(x, y, k, i, Pc.Pl.n(p), Se.Whole.ok(Pc.Pl.n(p), x, hx, lx, w))))) : {_ == Some{b} : Maybe<&2, Bool>}; Wy.ran(Nt.Test.is_ok(Nt.Test.count{k, i}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.count{k, i}, x, y), b, e))

def exact.said(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +i: Nat, e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Wy.Way.exact(Wy.Way.of(x), k, i) == Some{b} : Maybe<&2, Bool>}:
  (%K.p2.snd({Nt.Test.calc(Nt.Test.count{k, i}, x, y) == Wy.Way.count(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}, {Nt.Test.calc(Nt.Test.exact{k, i}, x, y) == Wy.Way.exact(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}, K.p2.snd({Nt.Test.calc(Nt.Test.ctor{k}, x, y) == Some{Nt.Label.is(Wy.Way.label(Wy.Way.of(x)), k)} : Maybe<&2, Bool>}, K.P2({Nt.Test.calc(Nt.Test.count{k, i}, x, y) == Wy.Way.count(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}, {Nt.Test.calc(Nt.Test.exact{k, i}, x, y) == Wy.Way.exact(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}), K.p2.snd(Wy.Way.Ok(Wy.Way.of(x)), K.P2({Nt.Test.calc(Nt.Test.ctor{k}, x, y) == Some{Nt.Label.is(Wy.Way.label(Wy.Way.of(x)), k)} : Maybe<&2, Bool>}, K.P2({Nt.Test.calc(Nt.Test.count{k, i}, x, y) == Wy.Way.count(Wy.Way.of(x), k, i) : Maybe<&2, Bool>}, {Nt.Test.calc(Nt.Test.exact{k, i}, x, y) == Wy.Way.exact(Wy.Way.of(x), k, i) : Maybe<&2, Bool>})), Wy.shows(x, y, k, i, Pc.Pl.n(p), Se.Whole.ok(Pc.Pl.n(p), x, hx, lx, w))))) : {_ == Some{b} : Maybe<&2, Bool>}; Wy.ran(Nt.Test.is_ok(Nt.Test.exact{k, i}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.exact{k, i}, x, y), b, e))

def count.none(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +i: Nat, +o: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.count(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +ee = {(%Equal.sym(Bool, few.v(i, hx, lx), Wy.Way.few(Wy.Way.of(x), i), few.says(i, x, Pc.Pl.n(p), hx, lx, m, w, v)) : {_ == b : Bool};
      Wy.count.any(Wy.Way.of(x), k, i, b, ok.of(x, y, k, i, Pc.Pl.n(p), Se.Whole.ok(Pc.Pl.n(p), x, hx, lx, w)), Wy.never(Wy.Way.of(x), k, o), count.said(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, i, e))) : {few.v(i, hx, lx) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.count(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  few.run(i, p, ps, hx, lx, st, h, l, r)

def count.own(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +s: Nt.Special, +i: Nat, +e1: {Wy.name(s) == Some{k} : Maybe<&2, Tb.Key()>}, +e: {Nt.Test.run(Nt.Test.count{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.fields.if(Nat.is_eq(Em.Special.count(s), i), i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +ee = {(%Equal.sym(Bool, packed.v(hx, lx), Ct.Packed(x), Fi.packed(x, Pc.Pl.n(p), hx, lx, m, w, v)) : {Wy.or.few(Nat.is_eq(Em.Special.count(s), i), _, few.v(i, hx, lx)) == b : Bool};
      %Equal.sym(Bool, few.v(i, hx, lx), Wy.Way.few(Wy.Way.of(x), i), few.says(i, x, Pc.Pl.n(p), hx, lx, m, w, v)) : {Wy.or.few(Nat.is_eq(Em.Special.count(s), i), Ct.Packed(x), _) == b : Bool};
      Wy.count.own(Wy.Way.of(x), k, i, b, Nat.is_eq(Em.Special.count(s), i), ok.of(x, y, k, i, Pc.Pl.n(p), Se.Whole.ok(Pc.Pl.n(p), x, hx, lx, w)), Wy.same(Wy.Way.of(x), s, k, i, Nat.is_eq(Em.Special.count(s), i), e1, {==}), count.said(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, i, e))) : {Wy.or.few(Nat.is_eq(Em.Special.count(s), i), packed.v(hx, lx), few.v(i, hx, lx)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.fields.if(Nat.is_eq(Em.Special.count(s), i), i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  or.run(Nat.is_eq(Em.Special.count(s), i), i, p, ps, hx, lx, st, h, l, r)

def ctor.none(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), +uk: Nu.Used(Pc.Pl.n(p), k), +o: Sp.Other(k), +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(Nt.Special.none{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +ee = {(%Equal.sym(Bool, lab.v(Pc.Pl.n(p), k, hx), Ct.Lab(x, k), Fi.label(x, Pc.Pl.n(p), hx, lx, m, w, v, k, uk)) : {_ == b : Bool};
      Wy.ctor.any(Wy.Way.of(x), k, b, Wy.never(Wy.Way.of(x), k, o), ctor.said(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, e))) : {lab.v(Pc.Pl.n(p), k, hx) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.ctor(Nt.Special.none{}, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  ctor.run(Nt.Special.none{}, k, p, ps, hx, lx, st, h, l, r)

def key.of(s: Nt.Special, -k: Tb.Key(), e: {Wy.name(s) == Some{k} : Maybe<&2, Tb.Key()>}) -> {k == Wy.key(s) : Tb.Key()}:
  match s:
    case Nt.Special.zero{}:
      Equal.sym(Tb.Key(), Wy.key(Nt.Special.zero{}), k, K.some.inj(Tb.Key(), Wy.key(Nt.Special.zero{}), k, e))
    case Nt.Special.succ{}:
      Equal.sym(Tb.Key(), Wy.key(Nt.Special.succ{}), k, K.some.inj(Tb.Key(), Wy.key(Nt.Special.succ{}), k, e))
    case Nt.Special.wnil{}:
      Equal.sym(Tb.Key(), Wy.key(Nt.Special.wnil{}), k, K.some.inj(Tb.Key(), Wy.key(Nt.Special.wnil{}), k, e))
    case Nt.Special.wcon{}:
      Equal.sym(Tb.Key(), Wy.key(Nt.Special.wcon{}), k, K.some.inj(Tb.Key(), Wy.key(Nt.Special.wcon{}), k, e))
    case Nt.Special.u32{}:
      Equal.sym(Tb.Key(), Wy.key(Nt.Special.u32{}), k, K.some.inj(Tb.Key(), Wy.key(Nt.Special.u32{}), k, e))
    case Nt.Special.none{}:
      K.none.some(Tb.Key(), {k == Wy.key(Nt.Special.none{}) : Tb.Key()}, k, e)

def ctor.own(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_seen(x) == True{} : Bool}, +k: Tb.Key(), +s: Nt.Special, +uk: Nu.Used(Pc.Pl.n(p), k), +e1: {Wy.name(s) == Some{k} : Maybe<&2, Tb.Key()>}, +e: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.ctor(s, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +ee = {(%Equal.sym(Bool, own.v(s, hx, lx), Ct.Is(s, x), own.says(s, k, e1, x, Pc.Pl.n(p), hx, lx, m, w, v)) : {Bool.or(_, lab.v(Pc.Pl.n(p), k, hx)) == b : Bool};
      %Equal.sym(Bool, lab.v(Pc.Pl.n(p), k, hx), Ct.Lab(x, k), Fi.label(x, Pc.Pl.n(p), hx, lx, m, w, v, k, uk)) : {Bool.or(Ct.Is(s, x), _) == b : Bool};
      %key.of(s, k, e1) : {Bool.or(Wy.Way.is(Wy.Way.of(x), _), Ct.Lab(x, k)) == b : Bool};
      Wy.ctor.own(Wy.Way.of(x), k, b, ctor.said(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, e))) : {Bool.or(own.v(s, hx, lx), lab.v(Pc.Pl.n(p), k, hx)) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.ctor(s, k, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  ctor.run(s, k, p, ps, hx, lx, st, h, l, r)

def exact.any(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +i: Nat, +g: Us.Knows(Em.Is.cell(i, k, Nil{}), Pc.Pl.n(p)), o: Wy.Same(Wy.Way.of(x), k, i, False{}), +e: {Nt.Test.run(Nt.Test.exact{k, i}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.cell(i, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +ee = {(%Equal.sym(Bool, cell.v(i, Pc.Pl.n(p), k, hx, lx), Bool.and(Ct.Lab(x, k), Wy.Way.few(Wy.Way.of(x), i)), cell.says(i, x, Pc.Pl.n(p), k, g, hx, lx, m, w, v)) : {_ == b : Bool};
      Wy.exact.any(Wy.Way.of(x), k, i, b, ok.of(x, y, k, i, Pc.Pl.n(p), Se.Whole.ok(Pc.Pl.n(p), x, hx, lx, w)), o, exact.said(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, i, e))) : {cell.v(i, Pc.Pl.n(p), k, hx, lx) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.cell(i, k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  cell.run(i, k, p, ps, hx, lx, st, h, l, r)

def knows(i: Nat, +k: Tb.Key(), -n: Nu.Nums, uk: Nu.Used(n, k)) -> Us.Knows(Em.Is.cell(i, k, Nil{}), n):
  match i:
    case 0n:
      (uk, Unit{})
    case 1n+(+q):
      By.bool(Nat.is_lt(q, 15n), few => Us.Knows(Em.Is.cell.if(few, 1n+q, k, Nil{}), n), (uk, Unit{}), Unit{})

def exact.own(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +b: Bool, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +w: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +k: Tb.Key(), +s: Nt.Special, +uk: Nu.Used(Pc.Pl.n(p), k), +e1: {Wy.name(s) == Some{k} : Maybe<&2, Tb.Key()>}, +e: {Nt.Test.run(Nt.Test.exact{k, Em.Special.count(s)}, x, y) == Some{b} : Maybe<&2, Bool>}) -> Sh.Fin(p, Em.Is.exact.if(True{}, s, k, Em.Special.count(s), Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, b, st):
  +ee = {(%Equal.sym(Bool, own.v(s, hx, lx), Ct.Is(s, x), own.says(s, k, e1, x, Pc.Pl.n(p), hx, lx, m, w, Ct.seen(x, v))) : {Bool.and(Bool.or(_, lab.v(Pc.Pl.n(p), k, hx)), Bool.or(packed.v(hx, lx), cell.v(Em.Special.count(s), Pc.Pl.n(p), k, hx, lx))) == b : Bool};
      %Equal.sym(Bool, lab.v(Pc.Pl.n(p), k, hx), Ct.Lab(x, k), Fi.label(x, Pc.Pl.n(p), hx, lx, m, w, Ct.seen(x, v), k, uk)) : {Bool.and(Bool.or(Ct.Is(s, x), _), Bool.or(packed.v(hx, lx), cell.v(Em.Special.count(s), Pc.Pl.n(p), k, hx, lx))) == b : Bool};
      %Equal.sym(Bool, packed.v(hx, lx), Ct.Packed(x), Fi.packed(x, Pc.Pl.n(p), hx, lx, m, w, v)) : {Bool.and(Bool.or(Ct.Is(s, x), Ct.Lab(x, k)), Bool.or(_, cell.v(Em.Special.count(s), Pc.Pl.n(p), k, hx, lx))) == b : Bool};
      %Equal.sym(Bool, cell.v(Em.Special.count(s), Pc.Pl.n(p), k, hx, lx), Bool.and(Ct.Lab(x, k), Wy.Way.few(Wy.Way.of(x), Em.Special.count(s))), cell.says(Em.Special.count(s), x, Pc.Pl.n(p), k, knows(Em.Special.count(s), k, Pc.Pl.n(p), uk), hx, lx, m, w, v)) : {Bool.and(Bool.or(Ct.Is(s, x), Ct.Lab(x, k)), Bool.or(Ct.Packed(x), _)) == b : Bool};
      %key.of(s, k, e1) : {Bool.and(Bool.or(Wy.Way.is(Wy.Way.of(x), _), Ct.Lab(x, k)), Bool.or(Ct.Packed(x), Bool.and(Ct.Lab(x, k), Wy.Way.few(Wy.Way.of(x), Em.Special.count(s))))) == b : Bool};
      Wy.exact.own(Wy.Way.of(x), k, Em.Special.count(s), b, ok.of(x, y, k, Em.Special.count(s), Pc.Pl.n(p), Se.Whole.ok(Pc.Pl.n(p), x, hx, lx, w)), Wy.same(Wy.Way.of(x), s, k, Em.Special.count(s), True{}, e1, K.eq.refl(Em.Special.count(s))), exact.said(p, ps, x, y, hx, lx, st, h, l, b, r, m, w, v, k, Em.Special.count(s), e))) : {Bool.and(Bool.or(own.v(s, hx, lx), lab.v(Pc.Pl.n(p), k, hx)), Bool.or(packed.v(hx, lx), cell.v(Em.Special.count(s), Pc.Pl.n(p), k, hx, lx))) == b : Bool}}
  %ee : Sh.Fin(p, Em.Is.exact.if(True{}, s, k, Em.Special.count(s), Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, _, st)
  both.run(s, k, e1, p, ps, hx, lx, st, h, l, r)
