# roles: the reader of a block gives the value of the block, or none at a word that it does not know
# ===================================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ../cut.bend as Cu
import ./block_spec.bend as S
import ./names_spec.bend as Ns
import ./block_items.bend as I
import ./read_good.bend as Gd
import ./read_bytes.bend as Rb
import ./read_state.bend as St
import ./read_code.bend as Rc
import ./read_step.bend as Sp
import ./read_go.bend as Go
import ./read_laws.bend as Lw

# The bytes of the row
# --------------------

def app.len(xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>) -> {By.len(List.append(&2, Word(8n), xs, ys)) == Nat.add(By.len(xs), By.len(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, n => 1n+n, By.len(List.append(&2, Word(8n), rest, ys)), Nat.add(By.len(rest), By.len(ys)), app.len(rest, ys))

def row.on(bs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, +x: Word(8n), +i: Nat, h: Sp.RowAt(bs, ys, i)) -> Sp.RowAt(bs, Con{x, ys}, 1n+i):
  match bs h:
    case Nil{} _: Unit{}
    case Con{+b, +rest} Tuple{e, more}: (e, row.on(rest, ys, x, 1n+i, more))

def row.own(bs: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>) -> Sp.RowAt(bs, List.append(&2, Word(8n), bs, zs), 0n):
  match bs:
    case Nil{}: Unit{}
    case Con{+b, +rest}: ({==}, row.on(rest, List.append(&2, Word(8n), rest, zs), b, 0n, row.own(rest, zs)))

def row.at(bs: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, +i: Nat, h: Sp.RowAt(bs, ys, i)) -> Sp.RowAt(bs, List.append(&2, Word(8n), xs, ys), Nat.add(i, By.len(xs))):
  match bs h:
    case Nil{} _: Unit{}
    case Con{+b, +rest} Tuple{+e, more}: ((%e : {By.at(List.append(&2, Word(8n), xs, ys), Nat.add(i, By.len(xs))) == _ : Maybe<&2, Word(8n)>}; Rb.at.plus(xs, ys, i)), row.at(rest, xs, ys, 1n+i, more))

def row.end(+xs: List<&2, Word(8n)>, +bs: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>) -> Gc.Le(Nat.add(By.len(xs), By.len(bs)), By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)))):
  %Equal.sym(Nat, By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs))), Nat.add(By.len(xs), By.len(List.append(&2, Word(8n), bs, zs))), app.len(xs, List.append(&2, Word(8n), bs, zs))) : Gc.Le(Nat.add(By.len(xs), By.len(bs)), _)
  %Equal.sym(Nat, By.len(List.append(&2, Word(8n), bs, zs)), Nat.add(By.len(bs), By.len(zs)), app.len(bs, zs)) : Gc.Le(Nat.add(By.len(xs), By.len(bs)), Nat.add(By.len(xs), _))
  L.lin([By.len(xs), By.len(bs), By.len(zs)], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==})

def cells(j: Nat, bs: List<&2, Word(8n)>, e: {By.len(bs) == Nat.mul(8n, j) : Nat}) -> {B.Cells.of(bs) == Some{Sp.Cs(bs)} : Maybe<&2, B.Cells()>}:
  match j bs e:
    case 0n Nil{} _: {==}
    case 0n Con{+x0, +r} e1: K.zero.succ({B.Cells.of(Con{x0, r}) == Some{Sp.Cs(Con{x0, r})} : Maybe<&2, B.Cells()>}, By.len(r), Equal.sym(Nat, 1n+By.len(r), 0n, e1))
    case 1n+(+j1) Nil{} +e1: Go.few({B.Cells.of(Nil{}) == Some{Sp.Cs(Nil{})} : Maybe<&2, B.Cells()>}, 0n, j1, {==}, e1)
    case 1n+(+j1) Con{+x0, Nil{}} +e1: Go.few({B.Cells.of(Con{x0, Nil{}}) == Some{Sp.Cs(Con{x0, Nil{}})} : Maybe<&2, B.Cells()>}, 1n, j1, {==}, e1)
    case 1n+(+j1) Con{+x0, Con{+x1, Nil{}}} +e1: Go.few({B.Cells.of(Con{x0, Con{x1, Nil{}}}) == Some{Sp.Cs(Con{x0, Con{x1, Nil{}}})} : Maybe<&2, B.Cells()>}, 2n, j1, {==}, e1)
    case 1n+(+j1) Con{+x0, Con{+x1, Con{+x2, Nil{}}}} +e1: Go.few({B.Cells.of(Con{x0, Con{x1, Con{x2, Nil{}}}}) == Some{Sp.Cs(Con{x0, Con{x1, Con{x2, Nil{}}}})} : Maybe<&2, B.Cells()>}, 3n, j1, {==}, e1)
    case 1n+(+j1) Con{+x0, Con{+x1, Con{+x2, Con{+x3, Nil{}}}}} +e1: Go.few({B.Cells.of(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}}) == Some{Sp.Cs(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}})} : Maybe<&2, B.Cells()>}, 4n, j1, {==}, e1)
    case 1n+(+j1) Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}} +e1: Go.few({B.Cells.of(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}}) == Some{Sp.Cs(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}})} : Maybe<&2, B.Cells()>}, 5n, j1, {==}, e1)
    case 1n+(+j1) Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}} +e1: Go.few({B.Cells.of(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}}) == Some{Sp.Cs(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}})} : Maybe<&2, B.Cells()>}, 6n, j1, {==}, e1)
    case 1n+(+j1) Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}} +e1: Go.few({B.Cells.of(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}}) == Some{Sp.Cs(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}})} : Maybe<&2, B.Cells()>}, 7n, j1, {==}, e1)
    case 1n+(+j1) Con{+a, Con{+b, Con{+c, Con{+d, Con{+e0, Con{+f, Con{+g, Con{+h, +rest}}}}}}}} +e1:
      %Equal.sym(Maybe<&2, B.Cells()>, B.Cells.of(rest), Some{Sp.Cs(rest)}, cells(j1, rest, Equal.cong(Nat, Nat, n => Sp.Minus(n), 8n+By.len(rest), 8n+Nat.mul(8n, j1), Equal.trans(Nat, 8n+By.len(rest), Nat.mul(8n, 1n+j1), 8n+Nat.mul(8n, j1), e1, Sp.eight(j1))))) :
        {Maybe.map(&2, B.Cells(), B.Cells(), ws => Con{B.Cell{B.Bytes.word(a, b, c, d), B.Bytes.word(e0, f, g, h)}, ws}, _) == Some{Con{B.Cell{B.Bytes.word(a, b, c, d), B.Bytes.word(e0, f, g, h)}, Sp.Cs(rest)}} : Maybe<&2, B.Cells()>}
      {==}

# a row that means something has a word
def some(n: Nat, bs: List<&2, Word(8n)>, +bn: B.Names, +kids: B.Vals(), +x: B.Item, e: {By.len(bs) == Nat.mul(8n, n) : Nat}, h: {B.Body.is(bn, kids, bs) == Some{x} : Maybe<&2, B.Item>}) -> Gc.Le(1n, n):
  match n bs e h:
    case 0n Nil{} _ h1: K.none.some(B.Item, Gc.Le(1n, 0n), x, h1)
    case 0n Con{_, +r} e1 _: K.zero.succ(Gc.Le(1n, 0n), By.len(r), Equal.sym(Nat, 1n+By.len(r), 0n, e1))
    case 1n+(+k) _ _ _: K.le.of_zero(k)

# The address of the row
# ----------------------

def Raw(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.raw{_}: True{}
    case _: False{}

def raw(bs: List<&2, Word(8n)>, i: Nat) -> {Raw(Nt.Mem.get(Nt.Bytes.words(bs), i)) == True{} : Bool}:
  match bs i:
    case Nil{} _: {==}
    case Con{+x0, Nil{}} 0n: {==}
    case Con{+x0, Nil{}} 1n+(+i1): {==}
    case Con{+x0, Con{+x1, Nil{}}} 0n: {==}
    case Con{+x0, Con{+x1, Nil{}}} 1n+(+i1): {==}
    case Con{+x0, Con{+x1, Con{+x2, Nil{}}}} 0n: {==}
    case Con{+x0, Con{+x1, Con{+x2, Nil{}}}} 1n+(+i1): {==}
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Nil{}}}}} 0n: {==}
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Nil{}}}}} 1n+(+i1): {==}
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}} 0n: {==}
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}} 1n+(+i1): {==}
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}} 0n: {==}
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}} 1n+(+i1): {==}
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}} 0n: {==}
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}} 1n+(+i1): {==}
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e0, Con{+f, Con{+g, Con{+h, +rest}}}}}}}} 0n: {==}
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e0, Con{+f, Con{+g, Con{+h, +rest}}}}}}}} 1n+(+i1): raw(rest, i1)

def words.get(k: Nat, +m: List<&2, Nt.Wd>, +a: Nat, i: Nat, lt: Gc.Le(1n+i, k)) -> {Nt.Mem.get(Hp.Mem.words(k, m, a), i) == Nt.Mem.get(m, Nat.add(i, a)) : Nt.Wd}:
  match k i lt:
    case 0n +i1 e: K.ff({Nt.Mem.get(Nil{}, i1) == Nt.Mem.get(m, Nat.add(i1, a)) : Nt.Wd}, e)
    case 1n+(+d) 0n _: {==}
    case 1n+(+d) 1n+(+i1) e:
      %K.add.succ(i1, a) : {Nt.Mem.get(Hp.Mem.words(d, m, 1n+a), i1) == Nt.Mem.get(m, _) : Nt.Wd}
      words.get(d, m, 1n+a, i1, e)

# the row does not go over the word for the children
def over(-d: Data, +all: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +a: Nat, +i: Nat, +t: Nat, +at: {Nat.add(i, a) == Bl.Kids.at() : Nat}, +lt: Gc.Le(1n+i, Nt.Byte.words(By.len(all))), +there: By.words(all, m, a), +w29: {Nt.Mem.get(m, Bl.Kids.at()) == Nt.Wd.adr{t} : Nt.Wd}) -> d:
  K.ff(d, (%w29 : {Raw(_) == True{} : Bool}; %at : {Raw(Nt.Mem.get(m, _)) == True{} : Bool}; %words.get(Nt.Byte.words(By.len(all)), m, a, i, lt) : {Raw(_) == True{} : Bool};
    %Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(Nt.Byte.words(By.len(all)), m, a), Nt.Bytes.words(all), there) : {Raw(Nt.Mem.get(_, i)) == True{} : Bool}; raw(all, i)))

# what Rc.Low says
def Low(+k: Nat, +a: Nat, +end: Nat) -> Data:
  Gc.Alt(Gc.Le(2n, a), Gc.And(Gc.Le(Nat.add(k, a), Bl.Kids.at()), Gc.Le(31n, end)))

def low.if(t: Bool, +all: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +a: Nat, +i: Nat, +t0: Nat, +end: Nat, +at: {Nat.add(i, a) == Bl.Kids.at() : Nat}, +there: By.words(all, m, a), +w29: {Nt.Mem.get(m, Bl.Kids.at()) == Nt.Wd.adr{t0} : Nt.Wd}, +top: Gc.Le(31n, end), +e: {Nat.is_lt(Bl.Kids.at(), Nat.add(Nt.Byte.words(By.len(all)), a)) == t : Bool}) -> Low(Nt.Byte.words(By.len(all)), a, end):
  match t e:
    case False{} +e1: Inr{(K.lt.not(Bl.Kids.at(), Nat.add(Nt.Byte.words(By.len(all)), a), e1), top)}
    case True{} +e1:
      over(Low(Nt.Byte.words(By.len(all)), a, end), all, m, a, i, t0, at, L.lin([i, a, Nt.Byte.words(By.len(all))], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.C{30n}, L.P{L.V{2n}, L.V{1n}}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.C{29n}}], (K.lt.le(Bl.Kids.at(), Nat.add(Nt.Byte.words(By.len(all)), a), e1), (L.le.eq(Nat.add(i, a), Bl.Kids.at(), at), Unit{})), {==}), there, w29)

def low(a: Nat, +all: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +t0: Nat, +end: Nat, +there: By.words(all, m, a), +w29: {Nt.Mem.get(m, Bl.Kids.at()) == Nt.Wd.adr{t0} : Nt.Wd}, +top: Gc.Le(31n, end)) -> Low(Nt.Byte.words(By.len(all)), a, end):
  match a there:
    case 0n +h: low.if(Nat.is_lt(Bl.Kids.at(), Nat.add(Nt.Byte.words(By.len(all)), 0n)), all, m, 0n, 29n, t0, end, {==}, h, w29, top, {==})
    case 1n +h: low.if(Nat.is_lt(Bl.Kids.at(), Nat.add(Nt.Byte.words(By.len(all)), 1n)), all, m, 1n, 28n, t0, end, {==}, h, w29, top, {==})
    case 2n+(+z) _: Inl{K.le.of_zero(z)}

# The start
# ---------

def place(+c: St.Ctx, +st: Gc.Le(1n, St.C.n(c))) -> Gc.Le(31n, St.C.end(c)):
  L.lin([St.C.n(c), St.C.s(c), St.C.end(c)], L.C{31n}, L.V{2n}, [L.F{L.C{1n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.C{30n}, L.V{1n}}], (st, (Sp.end.s(c), (St.low.s(c), Unit{}))), {==})

def free(+n: Nat, +s: Nat, +new: St.Spots(), +old: St.Spots(), +end: Nat, h: S.Room(n, s, new, old, end)) -> I.Free(s, Nat.add(n, s), new, old, end):
  (lo, (hi, (a, b))) = h
  +e = {(%K.add.comm(s, n) : {Nat.sub(_, s) == n : Nat}; K.sub.add(s, n)) : {Nat.sub(Nat.add(n, s), s) == n : Nat}}
  (lo, (hi, ((%Equal.sym(Nat, Nat.sub(Nat.add(n, s), s), n, e) : Hp.Spots.apart(new, s, _); a), (%Equal.sym(Nat, Nat.sub(Nat.add(n, s), s), n, e) : Hp.Spots.apart(old, s, _); b))))

def live.own(+c: St.Ctx) -> Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), St.Rg(c, St.C.hp(c)), St.C.g(c), St.C.new(c), St.C.old(c)):
  %Equal.sym(Gc.Regs, St.Rg(c, St.C.hp(c)), St.C.r(c), St.at.own(St.C.r(c))) : Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), _, St.C.g(c), St.C.new(c), St.C.old(c))
  St.C.live(c)

def inv(+c: St.Ctx, +there: By.words(St.C.all(c), St.C.m0(c), St.C.a(c)), +held: S.Kids.at(St.C.kids(c), St.C.m0(c), St.C.new(c), St.C.old(c), St.C.t(c))) -> St.Inv(c, St.C.hp(c), St.C.m0(c), St.C.new(c), St.C.old(c), Nil{}):
  ((live.own(c), (Ah.keeps.refl(St.C.m0(c), St.C.new(c), St.C.old(c)), free(St.C.n(c), St.C.s(c), St.C.new(c), St.C.old(c), St.C.end(c), St.room0(c)))),
    ((there, {==}), (held, (St.kids.word(c), Unit{}))))

def num(+c: St.Ctx, +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, St.C.n(c)), 32n), k)) -> St.Num(c, k, St.C.hp(c), St.C.n(c), 0n):
  (K.le.refl(St.C.hp(c)), (L.lin([St.C.hp(c), St.C.n(c)], L.P{L.V{0n}, L.P{L.C{0n}, L.V{1n}}}, L.P{L.V{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([Nat.mul(16n, St.C.n(c)), k], L.P{L.V{0n}, L.P{L.C{0n}, L.C{2n}}}, L.V{1n}, [L.F{L.P{L.V{0n}, L.C{32n}}, L.V{1n}}], (steps, Unit{}), {==})))

def mean(+bn: B.Names, +kids: B.Vals(), +bs: List<&2, Word(8n)>, +n: Nat, +x: B.Item, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +means: {B.Body.is(bn, kids, bs) == Some{x} : Maybe<&2, B.Item>}) -> Gd.Means(Sp.Cs(bs), bn, kids, Sp.Got(Nil{}, Sp.Cs(bs)), x):
  %cells(n, bs, size) : {B.Body.read(bn, kids, _) == Some{x} : Maybe<&2, B.Item>}
  means

def ctx(+fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +xs: List<&2, Word(8n)>, +bs: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>, +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), m, a), +s: Nat, +t: Nat, +places: S.Places(y, m, r, new, old, n, a, By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs))), s, t, List.length(&2, Fl.Val, kids)), +held: S.Kids.at(kids, m, new, old, t), +x: B.Item, +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{x} : Maybe<&2, B.Item>}, +good: {Gd.Item.ok(x) == True{} : Bool}, +u: Bool, +d: Nat, +cs: List<&2, Cu.Cut>, +ext: St.Ext(x, o, fs, ns, us, d, cs, r, y, n, s)) -> St.Ctx:
  St.Ctx{fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), a, n, Nat.add(By.len(xs), By.len(bs)), s, t, places, x, good, u, d, cs, ext}

def ok(+fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +xs: List<&2, Word(8n)>, +bs: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>, +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), m, a), +s: Nat, +t: Nat, +places: S.Places(y, m, r, new, old, n, a, By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs))), s, t, List.length(&2, Fl.Val, kids)), +held: S.Kids.at(kids, m, new, old, t), +x: B.Item, +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{x} : Maybe<&2, B.Item>}, +good: {Gd.Item.ok(x) == True{} : Bool}, +u: Bool, +d: Nat, +cs: List<&2, Cu.Cut>, +ext: St.Ext(x, o, fs, ns, us, d, cs, r, y, n, s), +kn: I.Cond(u, {S.Cells.are_known(Sp.Cs(bs)) == True{} : Bool}), +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k)) -> Sp.Ok(ctx(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, x, means, good, u, d, cs, ext), k, Gc.Regs.hp(r), By.len(xs), bs, n, Nil{}, m, new, old):
  +c = ctx(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, x, means, good, u, d, cs, ext)
  (inv(c, there, held), (num(c, k, steps), ((row.at(bs, xs, List.append(&2, Word(8n), bs, zs), 0n, row.own(bs, zs)), (K.add.comm(By.len(bs), By.len(xs)), (row.end(xs, bs, zs), (size,
    (low(a, List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), m, t, Gc.Regs.end(r), there, St.kids.word(c), place(c, some(n, bs, Ns.Names.of(ns, us), kids, x, size, means))), kn))))), mean(Ns.Names.of(ns, us), kids, bs, n, x, size, means))))

# all of it at once
def all(+fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +xs: List<&2, Word(8n)>, +bs: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>, +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), m, a), +s: Nat, +t: Nat, +places: S.Places(y, m, r, new, old, n, a, By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs))), s, t, List.length(&2, Fl.Val, kids)), +held: S.Kids.at(kids, m, new, old, t), +x: B.Item, +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{x} : Maybe<&2, B.Item>}, +good: {Gd.Item.ok(x) == True{} : Bool}, +u: Bool, +d: Nat, +cs: List<&2, Cu.Cut>, +ext: St.Ext(x, o, fs, ns, us, d, cs, r, y, n, s), +kn: I.Cond(u, {S.Cells.are_known(Sp.Cs(bs)) == True{} : Bool}), +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k)) -> Sp.Res(ctx(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, x, means, good, u, d, cs, ext), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)):
  +c = ctx(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, x, means, good, u, d, cs, ext)
  %St.at.own(r) : Sp.Res(c, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, _, g), fs))
  Go.go(k, c, k, K.le.refl(k), Gc.Regs.hp(r), By.len(xs), bs, n, Nil{}, m, new, old, ok(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, x, means, good, u, d, cs, ext, kn, k, steps))

def known.cells(+bs: List<&2, Word(8n)>, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +h: {S.Cells.are_known(Maybe.default(&2, B.Cells(), B.Cells.of(bs), Nil{})) == True{} : Bool}) -> {S.Cells.are_known(Sp.Cs(bs)) == True{} : Bool}:
  %cells(n, bs, size) : {S.Cells.are_known(Maybe.default(&2, B.Cells(), _, Nil{})) == True{} : Bool}
  h

# FACT: and the row and the words below the stack and the cells stay as they were
def full(+fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +xs: List<&2, Word(8n)>, +bs: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>, +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), m, a), +s: Nat, +t: Nat, +places: S.Places(y, m, r, new, old, n, a, By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs))), s, t, List.length(&2, Fl.Val, kids)), +held: S.Kids.at(kids, m, new, old, t), +x: Fl.Val, +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{B.Item.val{x}} : Maybe<&2, B.Item>}, +good: {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k)) -> Sp.Full(ctx(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.val{x}, means, good, False{}, 0n, Nil{}, Unit{}), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)):
  L.fst(Sp.Full(ctx(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.val{x}, means, good, False{}, 0n, Nil{}, Unit{}), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)), Unit, all(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.val{x}, means, good, False{}, 0n, Nil{}, Unit{}, Unit{}, k, steps))

def Lw.block.read(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, x, means, good, k, steps):
  Sp.took.of(ctx(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.val{x}, means, good, False{}, 0n, Nil{}, Unit{}), x, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs), full(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, x, means, good, k, steps))

def Lw.block.reads(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, x, means, good, k, steps, known):
  L.snd(Sp.Full(ctx(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.val{x}, means, good, True{}, 0n, Nil{}, Unit{}), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)), S.Gives(Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)), all(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.val{x}, means, good, True{}, 0n, Nil{}, Unit{}, known.cells(bs, n, size, known), k, steps))
