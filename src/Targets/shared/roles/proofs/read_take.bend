# roles: the runs of the code that reads a block at a pair, a list and a child
# ===========================================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../Pair/body.bend as B
import ../block.bend as Bl
import ./block_items.bend as I
import ./block_leaf.bend as Lf
import ./read_bytes.bend as Rb
import ./read_state.bend as St
import ./read_words.bend as Rw
import ./read_code.bend as Rc

# Values that are taken
# ---------------------

def fits.p(+c: St.Ctx, +p: Nat, h: Gc.Le(3n+p, St.C.end(c))) -> {Nt.Nat.fits(p) == True{} : Bool}:
  Rc.low(c, p, K.le.trans(p, 3n+p, St.C.end(c), L.le.up(3n, p), h))

def top.one(+p: Nat, +f: {Nt.Nat.fits(1n+p) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+p}, Nt.Wd.num{1n}) == Some{Nt.Wd.adr{1n+p}} : Maybe<&2, Nt.Wd>}:
  O.minus(2n+p, 1n, K.le.of_zero(1n+p), f)

# a load from the address that e gives
def load.of(+c: St.Ctx, +m: I.Mem(), -e: Maybe<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, he: {e == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, h: {Nt.Mem.load(m, Hp.Eng.pages(St.C.g(c)), Nt.Wd.adr{a}, 0n) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.load.run(m, Hp.Eng.pages(St.C.g(c)), e, 0n) == Some{w} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e, Some{Nt.Wd.adr{a}}, he) : {Nt.Exp.load.run(m, Hp.Eng.pages(St.C.g(c)), _, 0n) == Some{w} : Maybe<&2, Nt.Wd>}
  h

def two.words(+wa: Nt.Wd, +wb: Nt.Wd, -ea: Maybe<&2, Nt.Wd>, -eb: Maybe<&2, Nt.Wd>, ha: {ea == Some{wa} : Maybe<&2, Nt.Wd>}, hb: {eb == Some{wb} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.cons(ea, Nt.Wds.cons(eb, Some{Nil{}})) == Some{[wa, wb]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, ea, Some{wa}, ha) : {Nt.Wds.cons(_, Nt.Wds.cons(eb, Some{Nil{}})) == Some{[wa, wb]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, eb, Some{wb}, hb) : {Nt.Wds.cons(Some{wa}, Nt.Wds.cons(_, Some{Nil{}})) == Some{[wa, wb]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def loads(+c: St.Ctx, +m: I.Mem(), +a: Nat, +w: Nt.Wd, +lt: Gc.Le(1n+a, St.C.end(c)), +e: {Nt.Mem.get(m, a) == w : Nt.Wd}) -> {Nt.Mem.load(m, Hp.Eng.pages(St.C.g(c)), Nt.Wd.adr{a}, 0n) == Some{w} : Maybe<&2, Nt.Wd>}:
  Lf.load.is(m, Hp.Eng.pages(St.C.g(c)), St.C.end(c), a, 0n, w, Rc.pages.is(c), lt, e)

# the words after a new local
def snoc.app(ls: List<&2, Nt.Wd>, +w: Nt.Wd) -> {List.append(&2, Nt.Wd, ls, [w]) == Nt.Wds.snoc(ls, w) : List<&2, Nt.Wd>}:
  match ls:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ys => Con{x, ys}, List.append(&2, Nt.Wd, rest, [w]), Nt.Wds.snoc(rest, w), snoc.app(rest, w))

def snoc.push(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +sp: Nat, +m: I.Mem(), +rest: List<&2, Nt.Wd>, +v: Nt.Wd, +se: Nt.Exp, +e: Nt.Exp, +p: Nat, +fi: {Nt.Nat.fits(8n+i) == True{} : Bool}, +tp: Gc.Le(2n, p), +pe: Gc.Le(1n+p, St.C.end(c)),
  +hs: Rb.Is(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), se, List.append(&2, Nt.Wd, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{sp}], List.append(&2, Nt.Wd, rest, [v])), Nt.Wd.adr{p}), +hs1: Rb.Is(Hp.State.of(Nt.Wds.set(m, p, v), St.Rg(c, h), St.C.g(c)), se, List.append(&2, Nt.Wd, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{sp}], List.append(&2, Nt.Wd, rest, [v])), Nt.Wd.adr{p}), +he: Rb.Is(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), e, List.append(&2, Nt.Wd, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{sp}], List.append(&2, Nt.Wd, rest, [v])), v)) ->
  Do.Does(Bl.Read.push(St.C.b(c), se, e), q, Nt.Wds.snoc(List.append(&2, Nt.Wd, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{sp}], rest), v), Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c), Rc.Run(c, q, h, 8n+i, 1n+p, Nt.Wds.set(m, p, v))):
  %snoc.app(rest, v) : Do.Does(Bl.Read.push(St.C.b(c), se, e), q, List.append(&2, Nt.Wd, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{sp}], _), Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c), Rc.Run(c, q, h, 8n+i, 1n+p, Nt.Wds.set(m, p, v)))
  Rc.push(c, q, h, i, sp, m, List.append(&2, Nt.Wd, rest, [v]), se, e, p, v, fi, tp, pe, hs, hs1, he)

# a cell of the two values on top
def two(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +p: Nat, +m: I.Mem(), +rest: List<&2, Nt.Wd>, +t: Nt.Cell, +wa: Nt.Wd, +wb: Nt.Wd, +w: Nt.Wd, +m2: I.Mem(), +lr: {Nt.Wds.get(List.append(&2, Nt.Wd, List.append(&2, Nt.Wd, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{2n+p}], rest), [w]), 7n) == Some{w} : Maybe<&2, Nt.Wd>}, +fi: {Nt.Nat.fits(8n+i) == True{} : Bool}, +tp: Gc.Le(2n, p), +pe: Gc.Le(3n+p, St.C.end(c)),
  +ea: {Nt.Mem.get(m, p) == wa : Nt.Wd}, +eb: {Nt.Mem.get(m, 1n+p) == wb : Nt.Wd}, +made: {Nt.State.cell(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), t, [wa, wb]) == Nt.Made{w, Hp.State.of(m2, St.Rg(c, 2n+h), St.C.g(c))} : Nt.Made}) ->
  Do.Does(Bl.Read.two(St.C.b(c), t), q, List.append(&2, Nt.Wd, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{2n+p}], rest), Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c), Rc.Run(c, q, 2n+h, 8n+i, 1n+p, Nt.Wds.set(m2, p, w))):
  +ls = List.append(&2, Nt.Wd, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{2n+p}], rest)
  +f0 = fits.p(c, p, pe)
  +f1 = Rc.low(c, 1n+p, K.le.trans(1n+p, 3n+p, St.C.end(c), L.le.up(2n, 1n+p), pe))
  +p1 = {K.le.trans(1n+p, 3n+p, St.C.end(c), L.le.up(2n, 1n+p), pe) : Gc.Le(1n+p, St.C.end(c))}
  +p2 = {K.le.trans(2n+p, 3n+p, St.C.end(c), L.le.up(1n, 2n+p), pe) : Gc.Le(2n+p, St.C.end(c))}
  ([wa, wb], (w, (Hp.State.of(m2, St.Rg(c, 2n+h), St.C.g(c)), (two.words(wa, wb, Nt.Exp.load.run(m, Hp.Eng.pages(St.C.g(c)), Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+p}, Nt.Wd.num{2n}), 0n), Nt.Exp.load.run(m, Hp.Eng.pages(St.C.g(c)), Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+p}, Nt.Wd.num{1n}), 0n),
      load.of(c, m, Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+p}, Nt.Wd.num{2n}), p, wa, Lf.minus.two(p, f0), loads(c, m, p, wa, p1, ea)), load.of(c, m, Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+p}, Nt.Wd.num{1n}), 1n+p, wb, top.one(p, f1), loads(c, m, 1n+p, wb, p2, eb))), (made,
    snoc.push(c, q, 2n+h, i, 2n+p, m2, rest, w, Bl.Read.top(2n), Rt.L(7n), p, fi, tp, p1, Lf.minus.two(p, f0), Lf.minus.two(p, f0), lr))))))

def pair.q0(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +p: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 3 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7), +wa: Nt.Wd, +wb: Nt.Wd, +w: Nt.Wd, +m2: I.Mem(), +tp: Gc.Le(2n, p), +ea: {Nt.Mem.get(m, p) == wa : Nt.Wd}, +eb: {Nt.Mem.get(m, 1n+p) == wb : Nt.Wd}, +made: {Nt.State.cell(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Nt.Cell.pair{Bk.Quan.Q0{}}, [wa, wb]) == Nt.Made{w, Hp.State.of(m2, St.Rg(c, 2n+h), St.C.g(c))} : Nt.Made}) -> {Rc.Run(c, 1n+q, h, i, 2n+p, m) == Rc.Run(c, q, 2n+h, 8n+i, 1n+p, Nt.Wds.set(m2, p, w)) : Nt.Res}:
  Rc.start(c, q, h, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(3), cw, elo, et, ec, site, Rc.Run(c, q, 2n+h, 8n+i, 1n+p, Nt.Wds.set(m2, p, w)),
    Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, two(c, q, h, i, p, m, [Nt.Wd.u32{lw}, Nt.Wd.u32{Lf.Bits(3)}, Nt.Wd.u32{cw}], Nt.Cell.pair{Bk.Quan.Q0{}}, wa, wb, w, m2, {==}, Rc.site.fit(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site), tp, Rc.site.end(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site), ea, eb, made))})})})})

def pair.q1(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +p: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 4 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7), +wa: Nt.Wd, +wb: Nt.Wd, +w: Nt.Wd, +m2: I.Mem(), +tp: Gc.Le(2n, p), +ea: {Nt.Mem.get(m, p) == wa : Nt.Wd}, +eb: {Nt.Mem.get(m, 1n+p) == wb : Nt.Wd}, +made: {Nt.State.cell(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Nt.Cell.pair{Bk.Quan.Q1{}}, [wa, wb]) == Nt.Made{w, Hp.State.of(m2, St.Rg(c, 2n+h), St.C.g(c))} : Nt.Made}) -> {Rc.Run(c, 1n+q, h, i, 2n+p, m) == Rc.Run(c, q, 2n+h, 8n+i, 1n+p, Nt.Wds.set(m2, p, w)) : Nt.Res}:
  Rc.start(c, q, h, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(4), cw, elo, et, ec, site, Rc.Run(c, q, 2n+h, 8n+i, 1n+p, Nt.Wds.set(m2, p, w)),
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inl{({==}, two(c, q, h, i, p, m, [Nt.Wd.u32{lw}, Nt.Wd.u32{Lf.Bits(4)}, Nt.Wd.u32{cw}], Nt.Cell.pair{Bk.Quan.Q1{}}, wa, wb, w, m2, {==}, Rc.site.fit(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site), tp, Rc.site.end(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site), ea, eb, made))})})})})})

def pair.q2(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +p: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 5 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7), +wa: Nt.Wd, +wb: Nt.Wd, +w: Nt.Wd, +m2: I.Mem(), +tp: Gc.Le(2n, p), +ea: {Nt.Mem.get(m, p) == wa : Nt.Wd}, +eb: {Nt.Mem.get(m, 1n+p) == wb : Nt.Wd}, +made: {Nt.State.cell(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Nt.Cell.pair{Bk.Quan.Q2{}}, [wa, wb]) == Nt.Made{w, Hp.State.of(m2, St.Rg(c, 2n+h), St.C.g(c))} : Nt.Made}) -> {Rc.Run(c, 1n+q, h, i, 2n+p, m) == Rc.Run(c, q, 2n+h, 8n+i, 1n+p, Nt.Wds.set(m2, p, w)) : Nt.Res}:
  Rc.start(c, q, h, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(5), cw, elo, et, ec, site, Rc.Run(c, q, 2n+h, 8n+i, 1n+p, Nt.Wds.set(m2, p, w)),
    Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, Inr{({==}, two(c, q, h, i, p, m, [Nt.Wd.u32{lw}, Nt.Wd.u32{Lf.Bits(5)}, Nt.Wd.u32{cw}], Nt.Cell.pair{Bk.Quan.Q2{}}, wa, wb, w, m2, {==}, Rc.site.fit(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site), tp, Rc.site.end(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site), ea, eb, made))})})})})})

def le1(+c: St.Ctx, +p: Nat, h: Gc.Le(3n+p, St.C.end(c))) -> Gc.Le(1n+p, St.C.end(c)):
  K.le.trans(1n+p, 3n+p, St.C.end(c), L.le.up(2n, 1n+p), h)

def le2(+c: St.Ctx, +p: Nat, h: Gc.Le(3n+p, St.C.end(c))) -> Gc.Le(2n+p, St.C.end(c)):
  K.le.trans(2n+p, 3n+p, St.C.end(c), L.le.up(1n, 2n+p), h)

def nil.test(-l: Maybe<&2, Nt.Wd>, +wb: Nt.Wd, +t: Bool, e: {l == Some{wb} : Maybe<&2, Nt.Wd>}, h: {Nt.Test.run(Nt.Test.nil{}, wb, Nt.Wd.none{}) == Some{t} : Maybe<&2, Bool>}) -> {Nt.Exp.test.run(Nt.Test.nil{}, l, Some{Nt.Wd.none{}}) == Some{t} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, l, Some{wb}, e) : {Nt.Exp.test.run(Nt.Test.nil{}, _, Some{Nt.Wd.none{}}) == Some{t} : Maybe<&2, Bool>}
  h

# a list of one value is this value
def list.one(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +p: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 13 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7), +wa: Nt.Wd, +wb: Nt.Wd, +tp: Gc.Le(2n, p), +ea: {Nt.Mem.get(m, p) == wa : Nt.Wd}, +eb: {Nt.Mem.get(m, 1n+p) == wb : Nt.Wd}, +nt: {Nt.Test.run(Nt.Test.nil{}, wb, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Rc.Run(c, 1n+q, h, i, 2n+p, m) == Rc.Run(c, q, h, 8n+i, 1n+p, Nt.Wds.set(m, p, wa)) : Nt.Res}:
  +pe = Rc.site.end(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site)
  Rc.start(c, q, h, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(13), cw, elo, et, ec, site, Rc.Run(c, q, h, 8n+i, 1n+p, Nt.Wds.set(m, p, wa)),
    Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, Inl{(nil.test(Nt.Exp.load.run(m, Hp.Eng.pages(St.C.g(c)), Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+p}, Nt.Wd.num{1n}), 0n), wb, True{}, load.of(c, m, Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+p}, Nt.Wd.num{1n}), 1n+p, wb, top.one(p, Rc.low(c, 1n+p, le1(c, p, pe))), loads(c, m, 1n+p, wb, le2(c, p, pe), eb)), nt), Rc.push(c, q, h, i, 2n+p, m, [Nt.Wd.u32{lw}, Nt.Wd.u32{Lf.Bits(13)}, Nt.Wd.u32{cw}], Bl.Read.top(2n), Nt.Exp.load{Bl.Read.top(2n), 0n}, p, wa, Rc.site.fit(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site), tp, le1(c, p, pe), Lf.minus.two(p, fits.p(c, p, pe)), Lf.minus.two(p, fits.p(c, p, pe)), load.of(c, m, Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+p}, Nt.Wd.num{2n}), p, wa, Lf.minus.two(p, fits.p(c, p, pe)), loads(c, m, p, wa, le1(c, p, pe), ea))))})})})})})})

def list.two(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +p: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 13 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7), +wa: Nt.Wd, +wb: Nt.Wd, +w: Nt.Wd, +m2: I.Mem(), +tp: Gc.Le(2n, p), +ea: {Nt.Mem.get(m, p) == wa : Nt.Wd}, +eb: {Nt.Mem.get(m, 1n+p) == wb : Nt.Wd}, +made: {Nt.State.cell(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Nt.Cell.con{}, [wa, wb]) == Nt.Made{w, Hp.State.of(m2, St.Rg(c, 2n+h), St.C.g(c))} : Nt.Made}, +nt: {Nt.Test.run(Nt.Test.nil{}, wb, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Rc.Run(c, 1n+q, h, i, 2n+p, m) == Rc.Run(c, q, 2n+h, 8n+i, 1n+p, Nt.Wds.set(m2, p, w)) : Nt.Res}:
  +pe = Rc.site.end(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site)
  Rc.start(c, q, h, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(13), cw, elo, et, ec, site, Rc.Run(c, q, 2n+h, 8n+i, 1n+p, Nt.Wds.set(m2, p, w)),
    Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, Inr{(nil.test(Nt.Exp.load.run(m, Hp.Eng.pages(St.C.g(c)), Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+p}, Nt.Wd.num{1n}), 0n), wb, False{}, load.of(c, m, Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{2n+p}, Nt.Wd.num{1n}), 1n+p, wb, top.one(p, Rc.low(c, 1n+p, le1(c, p, pe))), loads(c, m, 1n+p, wb, le2(c, p, pe), eb)), nt), two(c, q, h, i, p, m, [Nt.Wd.u32{lw}, Nt.Wd.u32{Lf.Bits(13)}, Nt.Wd.u32{cw}], Nt.Cell.con{}, wa, wb, w, m2, {==}, Rc.site.fit(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site), tp, Rc.site.end(c, i, 2n+p, m, b0, b1, b2, b3, b4, b5, b6, b7, site), ea, eb, made))})})})})})})

# A child
# -------

def num.op(+w: Word(32n)) -> {Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{w}, Nt.Wd.none{}) == Some{Nt.Wd.num{U32.to_nat(U32{w})}} : Maybe<&2, Nt.Wd>}:
  O.fit.yes(Nt.Wd.num{U32.to_nat(U32{w})}, Nt.Nat.fits(U32.to_nat(U32{w})), Rc.nat.fits(U32{w}))

def child.exp(+c: St.Ctx, +m: I.Mem(), +lw: Word(32n), +t: Nat, +w: Nt.Wd, -e29: Maybe<&2, Nt.Wd>, h29: {e29 == Some{Nt.Wd.adr{t}} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(Nat.add(U32.to_nat(U32{lw}), t)) == True{} : Bool}, +ld: {Nt.Mem.load(m, Hp.Eng.pages(St.C.g(c)), Nt.Wd.adr{Nat.add(U32.to_nat(U32{lw}), t)}, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, +sh: Rw.Shares(w)) ->
  {Nt.Exp.op.run(Nt.Op.share{}, Nt.Exp.load.run(m, Hp.Eng.pages(St.C.g(c)), Nt.Exp.op.run(Nt.Op.plus{}, e29, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{lw}, Nt.Wd.none{})), 0n), Some{Nt.Wd.none{}}) == Some{Nt.Wd.with_u(w, False{})} : Maybe<&2, Nt.Wd>}:
  +k = U32.to_nat(U32{lw})
  %Equal.sym(Maybe<&2, Nt.Wd>, e29, Some{Nt.Wd.adr{t}}, h29) : {Nt.Exp.op.run(Nt.Op.share{}, Nt.Exp.load.run(m, Hp.Eng.pages(St.C.g(c)), Nt.Exp.op.run(Nt.Op.plus{}, _, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{lw}, Nt.Wd.none{})), 0n), Some{Nt.Wd.none{}}) == Some{Nt.Wd.with_u(w, False{})} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{lw}, Nt.Wd.none{}), Some{Nt.Wd.num{k}}, num.op(lw)) : {Nt.Exp.op.run(Nt.Op.share{}, Nt.Exp.load.run(m, Hp.Eng.pages(St.C.g(c)), Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{t}}, _), 0n), Some{Nt.Wd.none{}}) == Some{Nt.Wd.with_u(w, False{})} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{t}, Nt.Wd.num{k}), Some{Nt.Wd.adr{Nat.add(k, t)}}, O.plus(t, k, f)) : {Nt.Exp.op.run(Nt.Op.share{}, Nt.Exp.load.run(m, Hp.Eng.pages(St.C.g(c)), _, 0n), Some{Nt.Wd.none{}}) == Some{Nt.Wd.with_u(w, False{})} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(St.C.g(c)), Nt.Wd.adr{Nat.add(k, t)}, 0n), Some{w}, ld) : {Nt.Exp.op.run(Nt.Op.share{}, _, Some{Nt.Wd.none{}}) == Some{Nt.Wd.with_u(w, False{})} : Maybe<&2, Nt.Wd>}
  sh

def child(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +sp: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 17 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7), +t: Nat, +w: Nt.Wd, +l29: Gc.Le(30n, St.C.end(c)), +e29: {Nt.Mem.get(m, 29n) == Nt.Wd.adr{t} : Nt.Wd}, +le: Gc.Le(1n+Nat.add(U32.to_nat(U32{lw}), t), St.C.end(c)), +ew: {Nt.Mem.get(m, Nat.add(U32.to_nat(U32{lw}), t)) == w : Nt.Wd}, +sh: Rw.Shares(w)) ->
  {Rc.Run(c, 1n+q, h, i, sp, m) == Rc.Run(c, q, h, 8n+i, 1n+sp, Nt.Wds.set(m, sp, Nt.Wd.with_u(w, False{}))) : Nt.Res}:
  +k = Nat.add(U32.to_nat(U32{lw}), t)
  Rc.start(c, q, h, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(17), cw, elo, et, ec, site, Rc.Run(c, q, h, 8n+i, 1n+sp, Nt.Wds.set(m, sp, Nt.Wd.with_u(w, False{}))),
    Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, Rc.push(c, q, h, i, sp, m, [Nt.Wd.u32{lw}, Nt.Wd.u32{Lf.Bits(17)}, Nt.Wd.u32{cw}], Rt.L(3n), Rt.Op1(Nt.Op.share{}, Nt.Exp.load{Rt.Plus(Nt.Exp.load{Rt.A(Bl.Kids.at()), 0n}, Rt.Op1(Nt.Op.num{}, Rt.L(4n))), 0n}), sp, Nt.Wd.with_u(w, False{}), Rc.site.fit(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, site), Rc.site.two(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, site), Rc.site.end(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, site), {==}, {==}, child.exp(c, m, lw, t, w, Nt.Mem.load(m, Hp.Eng.pages(St.C.g(c)), Nt.Wd.adr{29n}, 0n), loads(c, m, 29n, Nt.Wd.adr{t}, l29, e29), Rc.low(c, k, K.le.trans(k, 1n+k, St.C.end(c), L.le.up(1n, k), le)), loads(c, m, k, w, le, ew), sh)))})})})})})})})})
