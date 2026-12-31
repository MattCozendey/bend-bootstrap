# roles: Native code that puts a word of a row
# ============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../codec.bend as Cd
import ./field_num.bend as D
import ./field_put.bend as P
import ./field_write.bend as W
import ./block_row.bend as R

def Mem() -> Data:
  List<&2, Nt.Wd>

# Places
# ------

# the byte i of the word k from a on
def At(+k: Nat, +i: Nat) -> Nat:
  Nat.add(i, Db.eight(k))

def place.go(k: Nat, +i: Nat, +a: Nat, base: @+b: Nat -> {Nt.Place.of(i, b) == Nt.Place{b, i} : Nt.Place}) -> {Nt.Place.of(Nat.add(Db.eight(k), i), a) == Nt.Place{Nat.add(k, a), i} : Nt.Place}:
  match k:
    case 0n:
      base(a)
    case 1n+(+p):
      %K.add.succ(p, a) : {Nt.Place.of(Nat.add(Db.eight(p), i), 1n+a) == Nt.Place{_, i} : Nt.Place}
      place.go(p, i, 1n+a, base)

def place.at(+k: Nat, +i: Nat, +a: Nat, base: @+b: Nat -> {Nt.Place.of(i, b) == Nt.Place{b, i} : Nt.Place}) -> {Nt.Place.of(At(k, i), a) == Nt.Place{Nat.add(k, a), i} : Nt.Place}:
  %Equal.sym(Nat, Nat.add(i, Db.eight(k)), Nat.add(Db.eight(k), i), K.add.comm(i, Db.eight(k))) : {Nt.Place.of(_, a) == Nt.Place{Nat.add(k, a), i} : Nt.Place}
  place.go(k, i, a, base)

def words.go(k: Nat, +i: Nat, h: {Nt.Byte.words(i) == 1n : Nat}) -> {Nt.Byte.words(Nat.add(Db.eight(k), i)) == 1n+k : Nat}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      Equal.cong(Nat, Nat, n => 1n+n, Nt.Byte.words(Nat.add(Db.eight(p), i)), 1n+p, words.go(p, i, h))

# the place after the byte i fits in a word
def fits(+k: Nat, +i: Nat, +a: Nat, +end: Nat, +c: Ft.Cap(Gc.Pages.most(), end), +two: Gc.Le(2n, a), +le: Gc.Le(1n+Nat.add(k, a), end), h: {Nt.Byte.words(1n+i) == 1n : Nat}) -> {Nt.Nat.fits(1n+At(k, i)) == True{} : Bool}:
  W.place.fits(At(k, i), a, end, c, two, (%Equal.sym(Nat, Nat.add(1n+i, Db.eight(k)), Nat.add(Db.eight(k), 1n+i), K.add.comm(1n+i, Db.eight(k))) : Gc.Le(Nat.add(Nt.Byte.words(_), a), end);
    %Equal.sym(Nat, Nt.Byte.words(Nat.add(Db.eight(k), 1n+i)), 1n+k, words.go(k, 1n+i, h)) : Gc.Le(Nat.add(_, a), end); le))

# Expressions
# -----------

def Is(+e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: Mem(), +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd) -> Data:
  {Nt.State.exp(Hp.State.of(m, r, g), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}

# e is w in each of the memories ms
def Each(+e: Nt.Exp, +ls: List<&2, Nt.Wd>, ms: List<&2, Mem()>, +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{+m, rest}:
      Gc.And(Is(e, ls, m, r, g, w), Each(e, ls, rest, r, g, w))

def skip(+x: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +m: Mem(), +r: Gc.Regs, +g: Hp.Eng, +n: Nat, h: Is(x, ls, m, r, g, Nt.Wd.num{n}), fit: {Nt.Nat.fits(Nat.add(i, n)) == True{} : Bool}) -> Is(Cd.Exp.skip(x, i), ls, m, r, g, Nt.Wd.num{Nat.add(i, n)}):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), x, ls), Some{Nt.Wd.num{n}}, h) : {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{i}}) == Some{Nt.Wd.num{Nat.add(i, n)}} : Maybe<&2, Nt.Wd>}
  O.add(n, i, fit)

def byte.low(+e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: Mem(), +r: Gc.Regs, +g: Hp.Eng, +w: Word(32n), h: Is(e, ls, m, r, g, Nt.Wd.u32{w})) -> Is(Cd.Byte.of(e), ls, m, r, g, Nt.Wd.word{8n, R.Part(U32{w}, 0n)}):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), e, ls), Some{Nt.Wd.u32{w}}, h) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_fit{8n}}, _, Some{Nt.Wd.none{}}) == Some{Nt.Wd.word{8n, R.Part(U32{w}, 0n)}} : Maybe<&2, Nt.Wd>}
  {==}

def byte.one(+e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: Mem(), +r: Gc.Regs, +g: Hp.Eng, +w: Word(32n), h: Is(e, ls, m, r, g, Nt.Wd.u32{w})) -> Is(Cd.Byte.of(Cd.Exp.right(e, 8n)), ls, m, r, g, Nt.Wd.word{8n, R.Part(U32{w}, 1n)}):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), e, ls), Some{Nt.Wd.u32{w}}, h) :
    {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_fit{8n}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, _, Some{Nt.Wd.nat{8n}}), Some{Nt.Wd.none{}}) == Some{Nt.Wd.word{8n, R.Part(U32{w}, 1n)}} : Maybe<&2, Nt.Wd>}
  {==}

def byte.two(+e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: Mem(), +r: Gc.Regs, +g: Hp.Eng, +w: Word(32n), h: Is(e, ls, m, r, g, Nt.Wd.u32{w})) -> Is(Cd.Byte.of(Cd.Exp.right(e, 16n)), ls, m, r, g, Nt.Wd.word{8n, R.Part(U32{w}, 2n)}):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), e, ls), Some{Nt.Wd.u32{w}}, h) :
    {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_fit{8n}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, _, Some{Nt.Wd.nat{16n}}), Some{Nt.Wd.none{}}) == Some{Nt.Wd.word{8n, R.Part(U32{w}, 2n)}} : Maybe<&2, Nt.Wd>}
  {==}

def byte.three(+e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: Mem(), +r: Gc.Regs, +g: Hp.Eng, +w: Word(32n), h: Is(e, ls, m, r, g, Nt.Wd.u32{w})) -> Is(Cd.Byte.of(Cd.Exp.right(e, 24n)), ls, m, r, g, Nt.Wd.word{8n, R.Part(U32{w}, 3n)}):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), e, ls), Some{Nt.Wd.u32{w}}, h) :
    {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_fit{8n}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, _, Some{Nt.Wd.nat{24n}}), Some{Nt.Wd.none{}}) == Some{Nt.Wd.word{8n, R.Part(U32{w}, 3n)}} : Maybe<&2, Nt.Wd>}
  {==}

# One byte
# --------

def put.if(-pa: Maybe<&2, Nt.Wd>, -px: Maybe<&2, Nt.Wd>, +a: Nat, +n: Nat, +p: Nt.Place, ea: {pa == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, ex: {px == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, e: {Nt.Place.of(n, a) == p : Nt.Place}) ->
  {Nt.Wd.place(pa, px) == Some{p} : Maybe<&2, Nt.Place>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, pa, Some{Nt.Wd.adr{a}}, ea) : {Nt.Wd.place(_, px) == Some{p} : Maybe<&2, Nt.Place>}
  %Equal.sym(Maybe<&2, Nt.Wd>, px, Some{Nt.Wd.num{n}}, ex) : {Nt.Wd.place(Some{Nt.Wd.adr{a}}, _) == Some{p} : Maybe<&2, Nt.Place>}
  Equal.cong(Nt.Place, Maybe<&2, Nt.Place>, q => Some{q}, Nt.Place.of(n, a), p, e)

# the memory of the word at p after some of its bytes
def Part(+m: Mem(), +p: Nat, xs: R.Bytes()) -> Mem():
  match xs:
    case Nil{}:
      m
    case Con{x, rest}:
      Nt.Wds.set(m, p, Nt.Wd.raw{Con{x, rest}})

def one(+pe: Nt.Exp, +xe: Nt.Exp, +ve: Nt.Exp, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +m: Mem(), +n: Mem(), +a: Nat, +x: Nat, +p: Nat, +i: Nat, +b: Word(8n), +lt: Gc.Le(1n+p, end), +two: Gc.Le(2n, p),
  ea: Is(pe, ls, m, r, g, Nt.Wd.adr{a}), ex: Is(xe, ls, m, r, g, Nt.Wd.num{x}), ev: Is(ve, ls, m, r, g, Nt.Wd.word{8n, b}), pl: {Nt.Place.of(x, a) == Nt.Place{p, i} : Nt.Place},
  put: P.Put(Nt.Place{p, i}, b, m, n), h: Do.Does(c, q, ls, Hp.State.of(n, r, g), fs, res)) -> Do.Does(Nt.Ins.put{pe, xe, ve, c}, q, ls, Hp.State.of(m, r, g), fs, res):
  (Nt.Place{p, i}, (b, (Hp.State.of(n, r, g), (put.if(Nt.State.exp(Hp.State.of(m, r, g), pe, ls), Nt.State.exp(Hp.State.of(m, r, g), xe, ls), a, x, Nt.Place{p, i}, ea, ex, pl),
    (ev, (P.state.at(Nt.Place{p, i}, b, m, n, r, g, end, ge, lt, two, put), h))))))

# One word
# --------

def Eight(+lo: Word(32n), +hi: Word(32n)) -> R.Bytes():
  [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n), R.Part(U32{hi}, 3n)]

# the memories before each byte
def Low.mems(+m: Mem(), +p: Nat, +lo: Word(32n)) -> List<&2, Mem()>:
  [m, Part(m, p, [R.Part(U32{lo}, 0n)]), Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n)]), Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n)])]

def High.mems(+m: Mem(), +p: Nat, +lo: Word(32n), +hi: Word(32n)) -> List<&2, Mem()>:
  +a = R.Part(U32{lo}, 0n)
  +b = R.Part(U32{lo}, 1n)
  +c = R.Part(U32{lo}, 2n)
  +d = R.Part(U32{lo}, 3n)
  [Part(m, p, [a, b, c, d]), Part(m, p, [a, b, c, d, R.Part(U32{hi}, 0n)]), Part(m, p, [a, b, c, d, R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n)]),
    Part(m, p, [a, b, c, d, R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n)])]

def half.low(+pe: Nt.Exp, +xe: Nt.Exp, +ve: Nt.Exp, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end),
  +m: Mem(), +a: Nat, +k: Nat, +lo: Word(32n), +two: Gc.Le(2n, a), +lt: Gc.Le(1n+Nat.add(k, a), end),
  ea: Each(pe, ls, Low.mems(m, Nat.add(k, a), lo), r, g, Nt.Wd.adr{a}), +ex: Each(xe, ls, Low.mems(m, Nat.add(k, a), lo), r, g, Nt.Wd.num{At(k, 0n)}), ev: Each(ve, ls, Low.mems(m, Nat.add(k, a), lo), r, g, Nt.Wd.u32{lo}),
  h: Do.Does(c, q, ls, Hp.State.of(Part(m, Nat.add(k, a), [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n)]), r, g), fs, res)) -> Do.Does(Cd.Half.put(pe, xe, ve, c), q, ls, Hp.State.of(m, r, g), fs, res):
  (+a0, (+a1, (+a2, (+a3, _)))) = ea
  (+x0, (+x1, (+x2, (+x3, _)))) = ex
  (+v0, (+v1, (+v2, (+v3, _)))) = ev
  +p = Nat.add(k, a)
  +low = {K.le.trans(2n, a, p, two, L.le.up(k, a)) : Gc.Le(2n, p)}
  one(pe, xe, Cd.Byte.of(ve), Nt.Ins.put{pe, Cd.Exp.skip(xe, 1n), Cd.Byte.of(Cd.Exp.right(ve, 8n)), Nt.Ins.put{pe, Cd.Exp.skip(xe, 2n), Cd.Byte.of(Cd.Exp.right(ve, 16n)), Nt.Ins.put{pe, Cd.Exp.skip(xe, 3n), Cd.Byte.of(Cd.Exp.right(ve, 24n)), c}}}, q, ls, fs, res, r, g, end, ge, m, Part(m, p, [R.Part(U32{lo}, 0n)]), a, At(k, 0n), p, 0n, R.Part(U32{lo}, 0n), lt, low,
    a0, x0, byte.low(ve, ls, m, r, g, lo, v0), place.at(k, 0n, a, +b => {==}), (Nt.Wd.raw{[R.Part(U32{lo}, 0n)]}, ({==}, {==})),
    one(pe, Cd.Exp.skip(xe, 1n), Cd.Byte.of(Cd.Exp.right(ve, 8n)), Nt.Ins.put{pe, Cd.Exp.skip(xe, 2n), Cd.Byte.of(Cd.Exp.right(ve, 16n)), Nt.Ins.put{pe, Cd.Exp.skip(xe, 3n), Cd.Byte.of(Cd.Exp.right(ve, 24n)), c}}, q, ls, fs, res, r, g, end, ge, Part(m, p, [R.Part(U32{lo}, 0n)]), Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n)]), a, At(k, 1n), p, 1n, R.Part(U32{lo}, 1n), lt, low,
    a1, skip(xe, 1n, ls, Part(m, p, [R.Part(U32{lo}, 0n)]), r, g, At(k, 0n), x1, fits(k, 0n, a, end, cap, two, lt, {==})), byte.one(ve, ls, Part(m, p, [R.Part(U32{lo}, 0n)]), r, g, lo, v1), place.at(k, 1n, a, +b => {==}), P.put.word(1n, R.Part(U32{lo}, 1n), m, p, [R.Part(U32{lo}, 0n)], [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n)], {==}),
    one(pe, Cd.Exp.skip(xe, 2n), Cd.Byte.of(Cd.Exp.right(ve, 16n)), Nt.Ins.put{pe, Cd.Exp.skip(xe, 3n), Cd.Byte.of(Cd.Exp.right(ve, 24n)), c}, q, ls, fs, res, r, g, end, ge, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n)]), Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n)]), a, At(k, 2n), p, 2n, R.Part(U32{lo}, 2n), lt, low,
    a2, skip(xe, 2n, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n)]), r, g, At(k, 0n), x2, fits(k, 1n, a, end, cap, two, lt, {==})), byte.two(ve, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n)]), r, g, lo, v2), place.at(k, 2n, a, +b => {==}), P.put.word(2n, R.Part(U32{lo}, 2n), m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n)], [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n)], {==}),
    one(pe, Cd.Exp.skip(xe, 3n), Cd.Byte.of(Cd.Exp.right(ve, 24n)), c, q, ls, fs, res, r, g, end, ge, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n)]), Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n)]), a, At(k, 3n), p, 3n, R.Part(U32{lo}, 3n), lt, low,
    a3, skip(xe, 3n, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n)]), r, g, At(k, 0n), x3, fits(k, 2n, a, end, cap, two, lt, {==})), byte.three(ve, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n)]), r, g, lo, v3), place.at(k, 3n, a, +b => {==}), P.put.word(3n, R.Part(U32{lo}, 3n), m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n)], [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n)], {==}),
    h))))

def half.high(+pe: Nt.Exp, +xe: Nt.Exp, +ve: Nt.Exp, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end),
  +m: Mem(), +a: Nat, +k: Nat, +lo: Word(32n), +hi: Word(32n), +two: Gc.Le(2n, a), +lt: Gc.Le(1n+Nat.add(k, a), end),
  ea: Each(pe, ls, High.mems(m, Nat.add(k, a), lo, hi), r, g, Nt.Wd.adr{a}), +ex: Each(xe, ls, High.mems(m, Nat.add(k, a), lo, hi), r, g, Nt.Wd.num{At(k, 4n)}), ev: Each(ve, ls, High.mems(m, Nat.add(k, a), lo, hi), r, g, Nt.Wd.u32{hi}),
  h: Do.Does(c, q, ls, Hp.State.of(Part(m, Nat.add(k, a), [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n), R.Part(U32{hi}, 3n)]), r, g), fs, res)) -> Do.Does(Cd.Half.put(pe, xe, ve, c), q, ls, Hp.State.of(Part(m, Nat.add(k, a), [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n)]), r, g), fs, res):
  (+a0, (+a1, (+a2, (+a3, _)))) = ea
  (+x0, (+x1, (+x2, (+x3, _)))) = ex
  (+v0, (+v1, (+v2, (+v3, _)))) = ev
  +p = Nat.add(k, a)
  +low = {K.le.trans(2n, a, p, two, L.le.up(k, a)) : Gc.Le(2n, p)}
  one(pe, xe, Cd.Byte.of(ve), Nt.Ins.put{pe, Cd.Exp.skip(xe, 1n), Cd.Byte.of(Cd.Exp.right(ve, 8n)), Nt.Ins.put{pe, Cd.Exp.skip(xe, 2n), Cd.Byte.of(Cd.Exp.right(ve, 16n)), Nt.Ins.put{pe, Cd.Exp.skip(xe, 3n), Cd.Byte.of(Cd.Exp.right(ve, 24n)), c}}}, q, ls, fs, res, r, g, end, ge, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n)]), Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n)]), a, At(k, 4n), p, 4n, R.Part(U32{hi}, 0n), lt, low,
    a0, x0, byte.low(ve, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n)]), r, g, hi, v0), place.at(k, 4n, a, +b => {==}), P.put.word(4n, R.Part(U32{hi}, 0n), m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n)], [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n)], {==}),
    one(pe, Cd.Exp.skip(xe, 1n), Cd.Byte.of(Cd.Exp.right(ve, 8n)), Nt.Ins.put{pe, Cd.Exp.skip(xe, 2n), Cd.Byte.of(Cd.Exp.right(ve, 16n)), Nt.Ins.put{pe, Cd.Exp.skip(xe, 3n), Cd.Byte.of(Cd.Exp.right(ve, 24n)), c}}, q, ls, fs, res, r, g, end, ge, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n)]), Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n)]), a, At(k, 5n), p, 5n, R.Part(U32{hi}, 1n), lt, low,
    a1, skip(xe, 1n, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n)]), r, g, At(k, 4n), x1, fits(k, 4n, a, end, cap, two, lt, {==})), byte.one(ve, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n)]), r, g, hi, v1), place.at(k, 5n, a, +b => {==}), P.put.word(5n, R.Part(U32{hi}, 1n), m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n)], [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n)], {==}),
    one(pe, Cd.Exp.skip(xe, 2n), Cd.Byte.of(Cd.Exp.right(ve, 16n)), Nt.Ins.put{pe, Cd.Exp.skip(xe, 3n), Cd.Byte.of(Cd.Exp.right(ve, 24n)), c}, q, ls, fs, res, r, g, end, ge, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n)]), Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n)]), a, At(k, 6n), p, 6n, R.Part(U32{hi}, 2n), lt, low,
    a2, skip(xe, 2n, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n)]), r, g, At(k, 4n), x2, fits(k, 5n, a, end, cap, two, lt, {==})), byte.two(ve, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n)]), r, g, hi, v2), place.at(k, 6n, a, +b => {==}), P.put.word(6n, R.Part(U32{hi}, 2n), m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n)], [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n)], {==}),
    one(pe, Cd.Exp.skip(xe, 3n), Cd.Byte.of(Cd.Exp.right(ve, 24n)), c, q, ls, fs, res, r, g, end, ge, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n)]), Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n), R.Part(U32{hi}, 3n)]), a, At(k, 7n), p, 7n, R.Part(U32{hi}, 3n), lt, low,
    a3, skip(xe, 3n, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n)]), r, g, At(k, 4n), x3, fits(k, 6n, a, end, cap, two, lt, {==})), byte.three(ve, ls, Part(m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n)]), r, g, hi, v3), place.at(k, 7n, a, +b => {==}), P.put.word(7n, R.Part(U32{hi}, 3n), m, p, [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n)], [R.Part(U32{lo}, 0n), R.Part(U32{lo}, 1n), R.Part(U32{lo}, 2n), R.Part(U32{lo}, 3n), R.Part(U32{hi}, 0n), R.Part(U32{hi}, 1n), R.Part(U32{hi}, 2n), R.Part(U32{hi}, 3n)], {==}),
    h))))
