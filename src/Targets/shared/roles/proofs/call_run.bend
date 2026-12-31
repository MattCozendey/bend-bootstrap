# roles: the run of a helper at the word of an offer
# ==================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../Pair/body.bend as B
import ../worker.bend as Wk
import ../block.bend as Bl
import ./block_items.bend as I
import ./block_leaf.bend as Lf
import ./read_state.bend as St
import ./read_code.bend as Rc
import ./read_ctor.bend as Ct
import ./call_cell.bend as Ce

def At(+c: St.Ctx, +h: Nat, +m: I.Mem()) -> Nt.State:
  Hp.State.of(m, St.Rg(c, h), St.C.g(c))

# the code after the halves of the word are known
def start(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +sp: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7), +d: Nat, +eo: {St.C.o(c) == Wk.Read.call(d) : Nt.Ins}, +res: Nt.Res,
  go: Do.Does(Wk.Read.call(d), 1n+p, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{sp}, Nt.Wd.u32{lw}, Nt.Wd.u32{Lf.Bits(15)}, Nt.Wd.u32{cw}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c), res)) -> {Rc.Run(c, 2n+p, h, i, sp, m) == res : Nt.Res}:
  Rc.start(c, 1n+p, h, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(15), cw, elo, et, ec, site, res,
    Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, (%Equal.sym(Nt.Ins, St.C.o(c), Wk.Read.call(d), eo) : Do.Does(_, 1n+p, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{sp}, Nt.Wd.u32{lw}, Nt.Wd.u32{Lf.Bits(15)}, Nt.Wd.u32{cw}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c), res); go))})})})})})})})})})

# FACT: a reader that takes no call gives none
def quit(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +sp: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7), +eo: {St.C.o(c) == Bl.No() : Nt.Ins}) -> {Rc.Run(c, 2n+p, h, i, sp, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}:
  Rc.start(c, 1n+p, h, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(15), cw, elo, et, ec, site, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))},
    Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, (%Equal.sym(Nt.Ins, St.C.o(c), Bl.No(), eo) : Do.Does(_, 1n+p, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{sp}, Nt.Wd.u32{lw}, Nt.Wd.u32{Lf.Bits(15)}, Nt.Wd.u32{cw}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c), Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))}); (Nt.Wd.none{}, ({==}, {==}))))})})})})})})})})})

# the words for the function that knows the frames
def args(+w: Nt.Wd, +k: Nat, -x: Maybe<&2, Nt.Wd>, e: {x == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.cons(Some{w}, Nt.Wds.cons(x, Some{Nil{}})) == Some{[w, Nt.Wd.num{k}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.num{k}}, e) : {Nt.Wds.cons(Some{w}, Nt.Wds.cons(_, Some{Nil{}})) == Some{[w, Nt.Wd.num{k}]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def Finds(+c: St.Ctx, +p: Nat, +h: Nat, +m: I.Mem(), +d: Nat, +lw: Word(32n), +k: Nat, +w: Nt.Wd) -> Data:
  {Gc.Fn.run(1n+p, Nt.Fn.rt{Wk.Code.part(d)}, [Nt.Wd.u32{lw}, Nt.Wd.num{k}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{w, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}

# FACT: no cut
def none(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +sp: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7), +d: Nat, +eo: {St.C.o(c) == Wk.Read.call(d) : Nt.Ins}, +k: Nat, +ek: Ct.Num(cw, k), +found: Finds(c, p, h, m, d, lw, k, Wk.Part.none())) -> {Rc.Run(c, 2n+p, h, i, sp, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}:
  start(c, p, h, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, cw, elo, et, ec, site, d, eo, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))},
    ([Nt.Wd.u32{lw}, Nt.Wd.num{k}], (Wk.Part.none(), (Hp.State.of(m, St.Rg(c, h), St.C.g(c)), (args(Nt.Wd.u32{lw}, k, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), Ct.num.is(cw, k, ek)), (found, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))

# FACT: the cut g without values
def bare(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +sp: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7), +d: Nat, +eo: {St.C.o(c) == Wk.Read.call(d) : Nt.Ins}, +ek: Ct.Num(cw, 0n), +g: Nt.Fn, +found: Finds(c, p, h, m, d, lw, 0n, Nt.Wd.fun{g})) -> {Rc.Run(c, 2n+p, h, i, sp, m) == Nt.Res.ret{Nt.Wd.fun{g}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}:
  start(c, p, h, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, cw, elo, et, ec, site, d, eo, Nt.Res.ret{Nt.Wd.fun{g}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))},
    ([Nt.Wd.u32{lw}, Nt.Wd.num{0n}], (Nt.Wd.fun{g}, (Hp.State.of(m, St.Rg(c, h), St.C.g(c)), (args(Nt.Wd.u32{lw}, 0n, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), Ct.num.is(cw, 0n, ek)), (found, Inr{({==}, Inl{(Ct.num.test(Nt.Test.eq{}, 0n, 0n, True{}, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), Ct.num.is(cw, 0n, ek), {==}), (Nt.Wd.fun{g}, ({==}, {==})))})}))))))

def more(+k: Nat, -x: Maybe<&2, Nt.Wd>, e: {x == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(1n+k) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.add{}, x, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{1n+k}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.num{k}}, e) : {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{1n+k}} : Maybe<&2, Nt.Wd>}
  O.add(k, 1n, f)

def Cell(+a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.fun{}, False{}, a, False{}}

def moved(+c: St.Ctx, +h: Nat, +to: Nat, +m: I.Mem(), +w: Nt.Wd) -> {Nt.Res.ret{w, Nt.State.set(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Nt.Reg.hp(), Nt.Wd.adr{to})} == Nt.Res.ret{w, Hp.State.of(m, St.Rg(c, to), St.C.g(c))} : Nt.Res}:
  %St.at.at(St.C.r(c), h, to) : {Nt.Res.ret{w, Nt.State.set(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Nt.Reg.hp(), Nt.Wd.adr{to})} == Nt.Res.ret{w, Hp.State.of(m, _, St.C.g(c))} : Nt.Res}
  Equal.cong(Nt.State, Nt.Res, s => Nt.Res.ret{w, s}, Nt.State.set(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Nt.Reg.hp(), Nt.Wd.adr{to}), Hp.State.of(m, Hp.Regs.at(St.Rg(c, h), to), St.C.g(c)), Hp.set.hp(m, St.Rg(c, h), St.C.g(c), to))

# FACT: the cut g with 1 + e values, which end at the end of the stack: the cell starts at a
def full(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +a: Nat, +e: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, Nat.add(2n+e, a), m, b0, b1, b2, b3, b4, b5, b6, b7), +d: Nat, +eo: {St.C.o(c) == Wk.Read.call(d) : Nt.Ins}, +ek: Ct.Num(cw, 1n+e), +g: Nt.Fn, +found: Finds(c, p, h, m, d, lw, 1n+e, Nt.Wd.hdr{2n+e, g}), +two: Gc.Le(2n, a), +end: Gc.Le(Nat.add(2n+e, a), St.C.end(c))) ->
  {Rc.Run(c, 2n+p, h, i, Nat.add(2n+e, a), m) == Nt.Res.ret{Cell(a), Hp.State.of(Ce.Put(m, a, e, g), St.Rg(c, Nat.add(2n+e, a)), St.C.g(c))} : Nt.Res}:
  +x = Ct.num.is(cw, 1n+e, ek)
  +a1 = {K.le.trans(1n+a, 2n+Nat.add(e, a), St.C.end(c), L.le.up(1n+e, a), end) : Gc.Le(1n+a, St.C.end(c))}
  +fk = {Rc.low(c, 2n+e, K.le.trans(2n+e, Nat.add(2n+e, a), St.C.end(c), K.le.add(2n+e, a), end)) : {Nt.Nat.fits(2n+e) == True{} : Bool}}
  +fa = {Rc.low(c, a, K.le.trans(a, 1n+a, St.C.end(c), L.le.up(1n, a), a1)) : {Nt.Nat.fits(a) == True{} : Bool}}
  +f8 = {Ft.eight(a, St.C.end(c), Rc.cap.is(c), a1) : {Nt.Nat.fits8(a) == True{} : Bool}}
  start(c, p, h, i, Nat.add(2n+e, a), m, b0, b1, b2, b3, b4, b5, b6, b7, lw, cw, elo, et, ec, site, d, eo, Nt.Res.ret{Cell(a), Hp.State.of(Ce.Put(m, a, e, g), St.Rg(c, Nat.add(2n+e, a)), St.C.g(c))},
    ([Nt.Wd.u32{lw}, Nt.Wd.num{1n+e}], (Nt.Wd.hdr{2n+e, g}, (Hp.State.of(m, St.Rg(c, h), St.C.g(c)), (args(Nt.Wd.u32{lw}, 1n+e, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), x), (found, Inr{({==}, Inr{(Ct.num.test(Nt.Test.eq{}, 0n, 1n+e, False{}, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), x, {==}),
      (Nt.Wd.adr{a}, (Ct.minus.op(a, 2n+e, Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), Some{Nt.Wd.num{1n}}), more(1n+e, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), x, fk), fa),
        (a, (Nt.Wd.hdr{2n+e, g}, (Hp.State.of(Ce.Put(m, a, e, g), St.Rg(c, h), St.C.g(c)), ({==}, ({==}, (O.store(m, St.Rg(c, h), St.C.g(c), St.C.end(c), a, Nt.Wd.hdr{2n+e, g}, Rc.pages.is(c), a1, two),
          (Nt.Wd.adr{Nat.add(2n+e, a)}, ({==}, (Cell(a), (O.move(Nt.Cell.fun{}, False{}, Rt.Bottom.frame(), False{}, a, f8), moved(c, h, Nat.add(2n+e, a), Ce.Put(m, a, e, g), Cell(a)))))))))))))))})}))))))
