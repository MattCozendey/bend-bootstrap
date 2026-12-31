# roles: one word of a block, from one state of the reader to the next
# ===================================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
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
import ./block_spec.bend as S
import ../../../../Shared/proofs/u32.bend as U
import ./block_items.bend as I
import ./block_row.bend as R
import ./block_leaf.bend as Lf
import ./block_one.bend as On
import ./read_good.bend as Gd
import ./read_bytes.bend as Rb
import ./read_state.bend as St
import ./read_ops.bend as Op
import ./read_code.bend as Rc
import ./call_spec.bend as Cs1
import ../cut.bend as Cu
import ../block.bend as Bl
import ../../../Pair/partner.bend as Pa

def Bytes() -> Data:
  List<&2, Word(8n)>

# The cells of a row
# ------------------

def Cs(bs: Bytes()) -> B.Cells():
  match bs:
    case Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, rest}}}}}}}}: Con{B.Cell{B.Bytes.word(a, b, c, d), B.Bytes.word(e, f, g, h)}, Cs(rest)}
    case _: Nil{}

# the bytes bs are those of all from the place i on
def RowAt(bs: Bytes(), +all: Bytes(), +i: Nat) -> Data:
  match bs:
    case Nil{}: Unit
    case Con{+x, rest}: Gc.And({By.at(all, i) == Some{x} : Maybe<&2, Word(8n)>}, RowAt(rest, all, 1n+i))

# where the reader is: bs are the bytes that are left, of j words
def Where(+c: St.Ctx, +i: Nat, +bs: Bytes(), +j: Nat) -> Data:
  Gc.And(RowAt(bs, St.C.all(c), i), Gc.And({Nat.add(By.len(bs), i) == St.C.e(c) : Nat}, Gc.And(Gc.Le(St.C.e(c), By.len(St.C.all(c))), Gc.And({By.len(bs) == Nat.mul(8n, j) : Nat}, Gc.And(Rc.Low(c), I.Cond(St.C.u(c), {S.Cells.are_known(Cs(bs)) == True{} : Bool}))))))

def Got(+st: B.Stack(), +cs: B.Cells()) -> Gd.Got():
  Some{B.Got{st, cs}}

def Means(+c: St.Ctx, +cs: B.Cells(), +g: Gd.Got()) -> Data:
  Gd.Means(cs, St.C.bn(c), St.C.kids(c), g, St.C.x(c))

def Ok(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +bs: Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots()) -> Data:
  Gc.And(St.Inv(c, h, m, new, old, st), Gc.And(St.Num(c, q, h, j, St.Len(st)), Gc.And(Where(c, i, bs, j), Means(c, Cs(bs), Got(st, Cs(bs))))))

# the word w is what the row means
def Shows(x: B.Item, +cs: List<&2, Cu.Cut>, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +w: Nt.Wd) -> Data:
  match x:
    case B.Item.val{v}: Ah.Holds(Re.Tree.of(v), m, new, old, w)
    case B.Item.hole{}: Empty
    case B.Item.call{Pa.Offer{+f, +vs, _}}: Hp.Ex(Nt.Fn, k => Gc.And(Cs1.Cuts.has(cs, f, k, Fl.Val.length(vs)), Ah.Holds(Re.Tree.of(Fl.Val.fun{k, vs}), m, new, old, w)))

def Top.call(cs: List<&2, Cu.Cut>, +low: Nat, +top: Nat) -> Nat:
  match cs:
    case Nil{}: low
    case Con{_, _}: top

# where the cells can end: the cell of a call is in the stack
def Top(x: B.Item, +cs: List<&2, Cu.Cut>, +n: Nat, +hp: Nat, +s: Nat) -> Nat:
  match x:
    case B.Item.val{_}: Nat.add(n, hp)
    case B.Item.hole{}: Nat.add(n, hp)
    case B.Item.call{_}: Top.call(cs, Nat.add(n, hp), Nat.add(n, s))

def room.le(+r: Gc.Regs, +n: Nat, +s: Nat, +e: {Nat.add(n, Gc.Regs.hp(r)) == s : Nat}) -> Gc.Le(Nat.add(n, Gc.Regs.hp(r)), Nat.add(n, s)):
  K.le.trans(Nat.add(n, Gc.Regs.hp(r)), s, Nat.add(n, s), L.le.eq(Nat.add(n, Gc.Regs.hp(r)), s, e), L.le.up(n, s))

def call.le(cs: List<&2, Cu.Cut>, +r: Gc.Regs, +n: Nat, +s: Nat, -a: Data, h: Gc.Alt(Gc.And({cs == Nil{} : List<&2, Cu.Cut>}, a), {Nat.add(n, Gc.Regs.hp(r)) == s : Nat})) -> Gc.Le(Nat.add(n, Gc.Regs.hp(r)), Top.call(cs, Nat.add(n, Gc.Regs.hp(r)), Nat.add(n, s))):
  match cs h:
    case Nil{} _: K.le.refl(Nat.add(n, Gc.Regs.hp(r)))
    case Con{+x, +rest} Inl{Tuple{+e, _}}: K.none.some(Cu.Cut, Gc.Le(Nat.add(n, Gc.Regs.hp(r)), Nat.add(n, s)), x, Equal.cong(List<&2, Cu.Cut>, Maybe<&2, Cu.Cut>, l => List.get(&2, Cu.Cut, l, 0n), Nil{}, Con{x, rest}, Equal.sym(List<&2, Cu.Cut>, Con{x, rest}, Nil{}, e)))
    case Con{_, _} Inr{+e}: room.le(r, n, s, e)

def top.le(+c: St.Ctx, x: B.Item, e: St.Ext(x, St.C.o(c), St.C.fs(c), St.C.ns(c), St.C.us(c), St.C.d(c), St.C.cs(c), St.C.r(c), St.C.y(c), St.C.n(c), St.C.s(c))) -> Gc.Le(Nat.add(St.C.n(c), St.C.hp(c)), Top(x, St.C.cs(c), St.C.n(c), St.C.hp(c), St.C.s(c))):
  match x e:
    case B.Item.val{_} _: K.le.refl(Nat.add(St.C.n(c), St.C.hp(c)))
    case B.Item.hole{} _: K.le.refl(Nat.add(St.C.n(c), St.C.hp(c)))
    case B.Item.call{_} Inl{+a}: call.le(St.C.cs(c), St.C.r(c), St.C.n(c), St.C.s(c), {St.C.o(c) == Bl.No() : Nt.Ins}, Inl{a})
    case B.Item.call{_} Inr{Tuple{Tuple{+a, _}, _}}: call.le(St.C.cs(c), St.C.r(c), St.C.n(c), St.C.s(c), {St.C.o(c) == Bl.No() : Nt.Ins}, Inr{a})

# S.Took, and what stays as it was. The cells end where they did, or later
def Full.at(+c: St.Ctx, x: B.Item, +top: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(I.Mem(), n => Hp.Ex(Nat, h => Hp.Ex(St.Spots(), new2 => Hp.Ex(St.Spots(), old2 =>
    Gc.And({r == Nt.Res.ret{w, Hp.State.of(n, Hp.Regs.at(St.C.r(c), h), St.C.g(c))} : Nt.Res}, Gc.And(Gc.And(Gc.Le(St.C.hp(c), h), Gc.Le(h, top)), Gc.And(Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), Hp.Regs.at(St.C.r(c), h), St.C.g(c), new2, old2),
      Gc.And(Ah.Keeps(St.C.m0(c), St.C.new(c), St.C.old(c), n, new2, old2), Gc.And(Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Shows(x, St.C.cs(c), n, new2, old2, w)), St.Rows(c, n)))))))))))

def Full(+c: St.Ctx, +r: Nt.Res) -> Data:
  +x = St.C.x(c)
  Full.at(c, x, Top(x, St.C.cs(c), St.C.n(c), Gc.Regs.hp(St.C.r(c)), St.C.s(c)), r)

def took.of(+c: St.Ctx, +x: Fl.Val, +r: Nt.Res, h: Full.at(c, B.Item.val{x}, Nat.add(St.C.n(c), Gc.Regs.hp(St.C.r(c))), r)) -> S.Took(x, St.C.y(c), St.C.l(c), St.C.max(c), St.C.m0(c), St.C.new(c), St.C.old(c), St.C.r(c), St.C.g(c), St.C.n(c), r):
  match h:
    case Tuple{+w, Tuple{+n, Tuple{+h, Tuple{+new2, Tuple{+old2, Tuple{e, Tuple{Tuple{_, le}, Tuple{live, Tuple{keeps, Tuple{a, _}}}}}}}}}}:
      (w, (n, (h, (new2, (old2, (e, (le, (live, (keeps, a)))))))))

def Res(+c: St.Ctx, +r: Nt.Res) -> Data:
  Gc.And(Full(c, r), I.Cond(St.C.u(c), S.Gives(r)))

def Next(+c: St.Ctx, +p: Nat) -> Type:
  @+q: Nat -> @+le: Gc.Le(q, p) -> @+h: Nat -> @+i: Nat -> @+bs: Bytes() -> @+j: Nat -> @+st: B.Stack() -> @+m: I.Mem() -> @+new: St.Spots() -> @+old: St.Spots() -> @+ok: Ok(c, q, h, i, bs, j, st, m, new, old) -> Res(c, Rc.Run(c, q, h, i, Nat.add(St.Len(st), St.C.s(c)), m))

def move(+c: St.Ctx, +r: Nt.Res, +t: Nt.Res, e: {r == t : Nt.Res}, h: Res(c, t)) -> Res(c, r):
  %Equal.sym(Nt.Res, r, t, e) : Res(c, _)
  h

def absurd(u: Bool, -d: Data, h: I.Cond(u, Empty)) -> I.Cond(u, d):
  match u h:
    case True{} e: Empty.absurd(d, e)
    case False{} _: Unit{}

def top.of(+c: St.Ctx, +h: Nat, le: Gc.Le(h, Nat.add(St.C.n(c), St.C.hp(c)))) -> Gc.Le(h, Top(St.C.x(c), St.C.cs(c), St.C.n(c), St.C.hp(c), St.C.s(c))):
  K.le.trans(h, Nat.add(St.C.n(c), St.C.hp(c)), Top(St.C.x(c), St.C.cs(c), St.C.n(c), St.C.hp(c), St.C.s(c)), le, top.le(c, St.C.x(c), St.C.call(c)))

# FACT: the reader may give none
def none(+c: St.Ctx, +r: Nt.Res, +h: Nat, +j: Nat, +q: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), inv: St.Inv(c, h, m, new, old, st), num: St.Num(c, q, h, j, St.Len(st)), +e: {r == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}, no: I.Cond(St.C.u(c), Empty)) -> Res(c, r):
  match inv num:
    case Tuple{Tuple{live, Tuple{keeps, _}}, Tuple{rows, _}} Tuple{+lo, Tuple{+top, _}}:
      ((Nt.Wd.none{}, (m, (h, (new, (old, (e, ((lo, top.of(c, h, K.le.trans(h, Nat.add(h, Nat.add(St.Len(st), j)), Nat.add(St.C.n(c), St.C.hp(c)), K.le.add(h, Nat.add(St.Len(st), j)), top))), (live, (keeps, (Inl{{==}}, rows)))))))))), absurd(St.C.u(c), S.Gives(r), no))

# Numbers
# -------

def six(+j: Nat) -> {Nat.mul(16n, 1n+j) == 16n+Nat.mul(16n, j) : Nat}:
  Li.lineq([j], Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.mul{16n, Li.Ex.v{0n}}}, {==})

def steps.of(+j: Nat, +k: Nat, +q: Nat, h: Gc.Le(Nat.add(Nat.mul(16n, 1n+j), Nat.add(Nat.double(k), 2n)), q)) -> Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(Nat.double(k), 2n)), q):
  %six(j) : Gc.Le(Nat.add(_, Nat.add(Nat.double(k), 2n)), q)
  h

# a word that pushes a value. d: the steps that it takes
def num.push(+c: St.Ctx, +d: Nat, +q: Nat, +h: Nat, +j: Nat, +k: Nat, +few: Gc.Le(d, 14n), n: St.Num(c, Nat.add(d, q), h, 1n+j, k)) -> St.Num(c, q, h, j, 1n+k):
  (+lo, (+top, +st)) = n
  +s1 = steps.of(j, k, Nat.add(d, q), st)
  (lo, (L.lin([h, k, j, Nat.add(St.C.n(c), St.C.hp(c))], L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.C{1n}, L.V{2n}}}}, L.V{3n}}], (top, Unit{}), {==}),
    L.lin([Nat.mul(16n, j), Nat.double(k), d, q], L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.C{2n}}}, L.V{3n}, [L.F{L.V{2n}, L.C{14n}}, L.F{L.P{L.C{16n}, L.P{L.V{0n}, L.P{L.V{1n}, L.C{2n}}}}, L.P{L.V{2n}, L.V{3n}}}], (few, (s1, Unit{})), {==})))

# a cell of two values
def num.two(+c: St.Ctx, +q: Nat, +h: Nat, +j: Nat, +k: Nat, n: St.Num(c, 1n+q, h, 1n+j, 2n+k)) -> St.Num(c, q, 2n+h, j, 1n+k):
  (+lo, (+top, +st)) = n
  +s1 = steps.of(j, 2n+k, 1n+q, st)
  (K.le.succ(St.C.hp(c), 1n+h, K.le.succ(St.C.hp(c), h, lo)), (L.lin([h, k, j, Nat.add(St.C.n(c), St.C.hp(c))], L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}}, L.V{3n}}], (top, Unit{}), {==}),
    L.lin([Nat.mul(16n, j), Nat.double(k), q], L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.C{2n}}}, L.V{2n}, [L.F{L.P{L.C{16n}, L.P{L.V{0n}, L.P{L.P{L.C{4n}, L.V{1n}}, L.C{2n}}}}, L.P{L.C{1n}, L.V{2n}}}], (s1, Unit{}), {==})))

def num.one(+c: St.Ctx, +q: Nat, +h: Nat, +j: Nat, +k: Nat, n: St.Num(c, 1n+q, h, 1n+j, 2n+k)) -> St.Num(c, q, h, j, 1n+k):
  (+lo, (+top, +st)) = n
  +s1 = steps.of(j, 2n+k, 1n+q, st)
  (lo, (L.lin([h, k, j, Nat.add(St.C.n(c), St.C.hp(c))], L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}}, L.V{3n}}], (top, Unit{}), {==}),
    L.lin([Nat.mul(16n, j), Nat.double(k), q], L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.C{2n}}}, L.V{2n}, [L.F{L.P{L.C{16n}, L.P{L.V{0n}, L.P{L.P{L.C{4n}, L.V{1n}}, L.C{2n}}}}, L.P{L.C{1n}, L.V{2n}}}], (s1, Unit{}), {==})))

# there is room for a value more
def num.room(+c: St.Ctx, +q: Nat, +h: Nat, +j: Nat, +k: Nat, n: St.Num(c, q, h, 1n+j, k)) -> Gc.Le(1n+k, St.C.n(c)):
  (+lo, (+top, _)) = n
  L.lin([h, k, j, St.C.n(c), St.C.hp(c)], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [L.F{L.V{4n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.C{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.V{4n}}}], (lo, (top, Unit{})), {==})

# The word
# --------

def eight(+j: Nat) -> {Nat.mul(8n, 1n+j) == 8n+Nat.mul(8n, j) : Nat}:
  Equal.sym(Nat, 8n+Nat.mul(8n, j), Nat.mul(8n, 1n+j), R.eight(j))

def Minus(n: Nat) -> Nat:
  match n:
    case 8n+k: k
    case _: 0n

def known.next(u: Bool, +w: B.Cell, +cs: B.Cells(), h: I.Cond(u, {S.Cells.are_known(Con{w, cs}) == True{} : Bool})) -> I.Cond(u, {S.Cells.are_known(cs) == True{} : Bool}):
  match u w h:
    case True{} B.Cell{_, +hi} e: K.and.r(S.Tag.is_known(B.Word.tag(hi)), S.Cells.are_known(cs), e)
    case False{} _ _: Unit{}

def shift(n: Nat, +i: Nat) -> {Nat.add(n, 8n+i) == 8n+Nat.add(n, i) : Nat}:
  match n:
    case 0n: {==}
    case 1n+(+p): Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 8n+i), 8n+Nat.add(p, i), shift(p, i))

def end.of(+c: St.Ctx, h: S.Room(St.C.n(c), St.C.s(c), St.C.new(c), St.C.old(c), St.C.end(c))) -> Gc.Le(Nat.add(St.C.n(c), St.C.s(c)), St.C.end(c)):
  (_, (e, _)) = h
  e

def end.s(+c: St.Ctx) -> Gc.Le(Nat.add(St.C.n(c), St.C.s(c)), St.C.end(c)):
  end.of(c, St.room0(c))

# FACT: the place after the word
def where.next(+c: St.Ctx, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Bytes(), +j: Nat, w: Where(c, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j)) -> Where(c, 8n+i, rest, j):
  ((_, (_, (_, (_, (_, (_, (_, (_, row)))))))), (+e, (le, (+l, (two, kn))))) = w
  (row, (Equal.trans(Nat, Nat.add(By.len(rest), 8n+i), 8n+Nat.add(By.len(rest), i), St.C.e(c), shift(By.len(rest), i), e), (le,
    (Equal.cong(Nat, Nat, n => Minus(n), 8n+By.len(rest), 8n+Nat.mul(8n, j), Equal.trans(Nat, 8n+By.len(rest), Nat.mul(8n, 1n+j), 8n+Nat.mul(8n, j), l, eight(j))), (two, known.next(St.C.u(c), B.Cell{B.Bytes.word(b0, b1, b2, b3), B.Bytes.word(b4, b5, b6, b7)}, Cs(rest), kn))))))

def site(+c: St.Ctx, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +room: Gc.Le(1n+St.Len(st), St.C.n(c)), inv: St.Inv(c, h, m, new, old, st), w: Where(c, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, j)) -> Rc.Site(c, i, Nat.add(St.Len(st), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7):
  match inv w:
    case Tuple{_, Tuple{Tuple{row, _}, _}} Tuple{Tuple{+e0, Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+e4, Tuple{+e5, Tuple{+e6, Tuple{+e7, _}}}}}}}}, Tuple{+e, Tuple{+le, Tuple{_, Tuple{+two, _}}}}}:
      +s8 = {(%e : Gc.Le(8n+i, _); L.le.right(8n, 8n+By.len(rest), i, K.le.add(8n, By.len(rest)))) : Gc.Le(8n+i, St.C.e(c))}
      +sl = L.le.up(St.Len(st), St.C.s(c))
      (row, (I.less.ne(i, St.C.e(c), K.le.trans(1n+i, 8n+i, St.C.e(c), L.le.up(7n, 1n+i), s8)), (two, (K.le.trans(8n+i, St.C.e(c), By.len(St.C.all(c)), s8, le), ((e0, (e1, (e2, (e3, (e4, (e5, (e6, e7))))))),
        (K.le.trans(2n, St.C.s(c), Nat.add(St.Len(st), St.C.s(c)), K.le.trans(2n, 30n, St.C.s(c), {==}, St.low.s(c)), sl), K.le.trans(1n+Nat.add(St.Len(st), St.C.s(c)), Nat.add(St.C.n(c), St.C.s(c)), St.C.end(c), L.le.right(1n+St.Len(st), St.C.n(c), St.C.s(c), room), end.s(c))))))))

# The tag and the count of the law are those that the code has
# ------------------------------------------------------------

def of.nat(+x: U32, +t: Nat, e: {U32.to_nat(x) == t : Nat}) -> {x == U32.from_nat(t) : U32}:
  %e : {x == U32.from_nat(_) : U32}
  Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, U.back(x))

def tag.is(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +t: Nat, e: {B.Word.tag(B.Bytes.word(b4, b5, b6, b7)) == t : Nat}) -> {Sd.Byte.to_u32(b4) == U32.from_nat(t) : U32}:
  %Rb.tag(b4, b5, b6, b7) : {_ == U32.from_nat(t) : U32}
  of.nat(U32.and(B.Bytes.word(b4, b5, b6, b7), 255), t, e)

def bits(+x: U32) -> {x == U32{Lf.Bits(x)} : U32}:
  Equal.sym(U32, U32{Lf.Bits(x)}, x, On.of.bits(x))

def Lw(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n)) -> Word(32n):
  Lf.Bits(B.Bytes.word(b0, b1, b2, b3))

def Cw(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n)) -> Word(32n):
  Lf.Bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n))

# Parts of the state
# ------------------

def ok.inv(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Ok(c, p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old)) -> St.Inv(c, h, m, new, old, st):
  (a, _) = ok
  a

def ok.num(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Ok(c, p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old)) -> St.Num(c, p, h, 1n+j, St.Len(st)):
  (_, (a, _)) = ok
  a

def ok.where(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Ok(c, p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old)) -> Where(c, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j):
  (_, (_, (a, _))) = ok
  a

def ok.site(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Ok(c, p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old)) -> Rc.Site(c, i, Nat.add(St.Len(st), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7):
  site(c, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, 1n+j, st, m, new, old, num.room(c, p, h, j, St.Len(st), ok.num(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok)), ok.inv(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok), ok.where(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok))

# FACT: a word that pushes v, whose word is w, in d steps
def pushes(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +pp: Nat, +le: Gc.Le(p, pp), +d: Nat, +few: Gc.Le(d, 14n), +v: B.Item, +w: Nt.Wd, +hold: St.Itm(v, m, new, old, w), +ok: Ok(c, Nat.add(d, p), h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +mean: Means(c, Cs(rest), Got(Con{v, st}, Cs(rest))), next: Next(c, pp),
  e: {Rc.Run(c, Nat.add(d, p), h, i, Nat.add(St.Len(st), St.C.s(c)), m) == Rc.Run(c, p, h, 8n+i, 1n+Nat.add(St.Len(st), St.C.s(c)), Nt.Wds.set(m, Nat.add(St.Len(st), St.C.s(c)), w)) : Nt.Res}) -> Res(c, Rc.Run(c, Nat.add(d, p), h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  +q = Nat.add(d, p)
  +nm = ok.num(c, q, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok)
  move(c, Rc.Run(c, q, h, i, Nat.add(St.Len(st), St.C.s(c)), m), Rc.Run(c, p, h, 8n+i, 1n+Nat.add(St.Len(st), St.C.s(c)), Nt.Wds.set(m, Nat.add(St.Len(st), St.C.s(c)), w)), e,
    next(p, le, h, 8n+i, rest, j, Con{v, st}, Nt.Wds.set(m, Nat.add(St.Len(st), St.C.s(c)), w), new, old,
      (Op.push(c, h, m, new, old, st, v, w, num.room(c, q, h, j, St.Len(st), nm), hold, ok.inv(c, q, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok)), (num.push(c, d, p, h, j, St.Len(st), few, nm), (where.next(c, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, ok.where(c, q, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok)), mean)))))

def pushed(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +pp: Nat, +le: Gc.Le(p, pp), +d: Nat, +few: Gc.Le(d, 14n), +v: Fl.Val, +w: Nt.Wd, +hold: Ah.Holds(Re.Tree.of(v), m, new, old, w), +ok: Ok(c, Nat.add(d, p), h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +mean: Means(c, Cs(rest), Got(Con{B.Item.val{v}, st}, Cs(rest))), next: Next(c, pp),
  e: {Rc.Run(c, Nat.add(d, p), h, i, Nat.add(St.Len(st), St.C.s(c)), m) == Rc.Run(c, p, h, 8n+i, 1n+Nat.add(St.Len(st), St.C.s(c)), Nt.Wds.set(m, Nat.add(St.Len(st), St.C.s(c)), w)) : Nt.Res}) -> Res(c, Rc.Run(c, Nat.add(d, p), h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  pushes(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, pp, le, d, few, B.Item.val{v}, w, hold, ok, mean, next, e)

# FACT: a word where it gives none
def stopped(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Ok(c, p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +e: {Rc.Run(c, p, h, i, Nat.add(St.Len(st), St.C.s(c)), m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}, no: I.Cond(St.C.u(c), Empty)) -> Res(c, Rc.Run(c, p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  none(c, Rc.Run(c, p, h, i, Nat.add(St.Len(st), St.C.s(c)), m), h, 1n+j, p, st, m, new, old, ok.inv(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok), ok.num(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok), e, no)
