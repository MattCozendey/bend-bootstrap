# roles: the writer of a block at a value whose fields are written
# ================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_spec.bend as S
import ./names_spec.bend as Ns
import ./block_items.bend as I
import ./block_row.bend as R
import ./block_mean.bend as Me
import ./block_sense.bend as Se
import ./block_step.bend as St
import ./block_leaf.bend as Lf
import ./block_state.bend as T
import ./block_one.bend as On
import ./block_last.bend as La
import ./block_load.bend as Ld
import ./block_first.bend as Fi
import ./block_cell.bend as Cl

# one word for the value on top
def one(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Fl.Val, +lo: Word(32n), +hi: Word(32n), +ew: {T.Own(x) == 1n : Nat}, +pl: {Me.Cell.is_plain(T.Cell(lo, hi)) == True{} : Bool},
  +same: {Me.Push(T.C.bn(c), T.C.kids(c), T.Cell(lo, hi), T.Row(c, cs)) == Se.Op(x, T.C.bn(c), T.C.kids(c), T.Row(c, cs)) : Me.Got()}, +ok: T.Ok(c, 2n+q, Con{I.It.old{x}, js}, cs, m, n), next: T.Next(c, pp),
  e: {T.Run(c, 2n+q, Con{I.It.old{x}, js}, R.len(cs), m, n) == T.Run(c, q, js, 1n+R.len(cs), T.Put(c, R.len(cs), m, lo, hi), n) : Nt.Res}) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{x}, js}, R.len(cs), m, n)):
  T.res.move(c, T.Run(c, 2n+q, Con{I.It.old{x}, js}, R.len(cs), m, n), T.Run(c, q, js, 1n+R.len(cs), T.Put(c, R.len(cs), m, lo, hi), n), e,
    T.after.word(c, 2n, q, I.It.old{x}, js, cs, m, n, lo, hi, ew, T.own.one(x), {==}, pl, same, ok, +k => next(q, qp, js, St.Snoc(cs, T.Cell(lo, hi)), T.Put(c, R.len(cs), m, lo, hi), n, k)))

# Pairs
# -----

def pair.q0(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +y: Fl.Val, +w: Fl.Val, +ok: T.Ok(c, 2n+q, Con{I.It.old{Fl.Val.tup{Bk.Quan.Q0{}, y, w}}, js}, cs, m, n), next: T.Next(c, pp), +a: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q0{}, y, w}), a, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{1n} : Nt.Wd}) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.tup{Bk.Quan.Q0{}, y, w}}, js}, R.len(cs), m, n)):
  one(c, q, pp, qp, js, cs, m, n, Fl.Val.tup{Bk.Quan.Q0{}, y, w}, Lf.Bits(0), Lf.Bits(3), {==}, {==}, {==}, ok, next, La.pair.q0(c, q, R.len(cs), I.Top(js, T.C.z(c)), n, m, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q0{}, y, w}), a, o, On.lt(c, 2n+q, I.It.old{Fl.Val.tup{Bk.Quan.Q0{}, y, w}}, js, cs, m, n, ok), On.zt(c, js), On.te(c, 2n+q, I.It.old{Fl.Val.tup{Bk.Quan.Q0{}, y, w}}, js, cs, m, n, ok), ew, ef))

def pair.q1(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +y: Fl.Val, +w: Fl.Val, +ok: T.Ok(c, 2n+q, Con{I.It.old{Fl.Val.tup{Bk.Quan.Q1{}, y, w}}, js}, cs, m, n), next: T.Next(c, pp), +a: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, y, w}), a, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{1n} : Nt.Wd}) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.tup{Bk.Quan.Q1{}, y, w}}, js}, R.len(cs), m, n)):
  one(c, q, pp, qp, js, cs, m, n, Fl.Val.tup{Bk.Quan.Q1{}, y, w}, Lf.Bits(0), Lf.Bits(4), {==}, {==}, {==}, ok, next, La.pair.q1(c, q, R.len(cs), I.Top(js, T.C.z(c)), n, m, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, y, w}), a, o, On.lt(c, 2n+q, I.It.old{Fl.Val.tup{Bk.Quan.Q1{}, y, w}}, js, cs, m, n, ok), On.zt(c, js), On.te(c, 2n+q, I.It.old{Fl.Val.tup{Bk.Quan.Q1{}, y, w}}, js, cs, m, n, ok), ew, ef))

def pair.q2(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +y: Fl.Val, +w: Fl.Val, +ok: T.Ok(c, 2n+q, Con{I.It.old{Fl.Val.tup{Bk.Quan.Q2{}, y, w}}, js}, cs, m, n), next: T.Next(c, pp), +a: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q2{}, y, w}), a, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{1n} : Nt.Wd}) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.tup{Bk.Quan.Q2{}, y, w}}, js}, R.len(cs), m, n)):
  one(c, q, pp, qp, js, cs, m, n, Fl.Val.tup{Bk.Quan.Q2{}, y, w}, Lf.Bits(0), Lf.Bits(5), {==}, {==}, {==}, ok, next, La.pair.q2(c, q, R.len(cs), I.Top(js, T.C.z(c)), n, m, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q2{}, y, w}), a, o, On.lt(c, 2n+q, I.It.old{Fl.Val.tup{Bk.Quan.Q2{}, y, w}}, js, cs, m, n, ok), On.zt(c, js), On.te(c, 2n+q, I.It.old{Fl.Val.tup{Bk.Quan.Q2{}, y, w}}, js, cs, m, n, ok), ew, ef))

# Lists
# -----

def list.cell(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +y: Fl.Val, +w: Fl.Val, +t: {Se.Tail.is_cell(w) == True{} : Bool}, +ok: T.Ok(c, 2n+q, Con{I.It.old{Fl.Val.con{y, w}}, js}, cs, m, n), next: T.Next(c, pp), +a: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Nt.Cell.con{}, False{}, a, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{1n} : Nt.Wd}, +tl: {Nt.Exp.test.run(Nt.Test.con{}, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, a, o}, 1n), Some{Nt.Wd.none{}}) == Some{True{}} : Maybe<&2, Bool>}) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.con{y, w}}, js}, R.len(cs), m, n)):
  one(c, q, pp, qp, js, cs, m, n, Fl.Val.con{y, w}, Lf.Bits(0), Lf.Bits(13), (%Equal.sym(Bool, Se.Tail.is_cell(w), True{}, t) : {Bool.pick(Nat, _, 1n, 3n) == 1n : Nat}; {==}), {==},
    (%Equal.sym(Bool, Se.Tail.is_cell(w), True{}, t) : {Me.Push(T.C.bn(c), T.C.kids(c), T.Cell(Lf.Bits(0), Lf.Bits(13)), T.Row(c, cs)) == Me.Runs(Se.Row.con(_), T.C.bn(c), T.C.kids(c), T.Row(c, cs)) : Me.Got()}; {==}), ok, next,
    La.con.cell(c, q, R.len(cs), I.Top(js, T.C.z(c)), n, m, False{}, a, o, tl, On.lt(c, 2n+q, I.It.old{Fl.Val.con{y, w}}, js, cs, m, n, ok), On.zt(c, js), On.te(c, 2n+q, I.It.old{Fl.Val.con{y, w}}, js, cs, m, n, ok), ew, ef))

def At3(+cs: B.Cells()) -> B.Cells():
  St.Snoc(St.Snoc(St.Snoc(cs, T.Cell(Lf.Bits(0), Lf.Bits(12))), T.Cell(Lf.Bits(0), Lf.Bits(13))), T.Cell(Lf.Bits(0), Lf.Bits(13)))

def len.three(+cs: B.Cells()) -> {R.len(At3(cs)) == 3n+R.len(cs) : Nat}:
  +c1 = St.Snoc(cs, T.Cell(Lf.Bits(0), Lf.Bits(12)))
  +c2 = St.Snoc(c1, T.Cell(Lf.Bits(0), Lf.Bits(13)))
  Equal.trans(Nat, R.len(At3(cs)), 1n+R.len(c2), 3n+R.len(cs), St.len.snoc(c2, T.Cell(Lf.Bits(0), Lf.Bits(13))),
    Equal.cong(Nat, Nat, n => 1n+n, R.len(c2), 2n+R.len(cs), Equal.trans(Nat, R.len(c2), 1n+R.len(c1), 2n+R.len(cs), St.len.snoc(c1, T.Cell(Lf.Bits(0), Lf.Bits(13))),
      Equal.cong(Nat, Nat, n => 1n+n, R.len(c1), 1n+R.len(cs), St.len.snoc(cs, T.Cell(Lf.Bits(0), Lf.Bits(12)))))))

def runs.three(+cs: B.Cells(), +bn: B.Names, +kids: B.Vals(), +g: Me.Got()) -> {Me.Runs(At3(cs), bn, kids, g) == Me.Runs(Se.Row.con(False{}), bn, kids, Me.Runs(cs, bn, kids, g)) : Me.Got()}:
  +w1 = T.Cell(Lf.Bits(0), Lf.Bits(12))
  +w2 = T.Cell(Lf.Bits(0), Lf.Bits(13))
  +c1 = St.Snoc(cs, w1)
  +c2 = St.Snoc(c1, w2)
  %Equal.sym(Me.Got(), Me.Runs(At3(cs), bn, kids, g), Me.Push(bn, kids, w2, Me.Runs(c2, bn, kids, g)), T.runs.snoc(c2, w2, bn, kids, g)) : {_ == Me.Runs(Se.Row.con(False{}), bn, kids, Me.Runs(cs, bn, kids, g)) : Me.Got()}
  %Equal.sym(Me.Got(), Me.Runs(c2, bn, kids, g), Me.Push(bn, kids, w2, Me.Runs(c1, bn, kids, g)), T.runs.snoc(c1, w2, bn, kids, g)) : {Me.Push(bn, kids, w2, _) == Me.Runs(Se.Row.con(False{}), bn, kids, Me.Runs(cs, bn, kids, g)) : Me.Got()}
  %Equal.sym(Me.Got(), Me.Runs(c1, bn, kids, g), Me.Push(bn, kids, w1, Me.Runs(cs, bn, kids, g)), T.runs.snoc(cs, w1, bn, kids, g)) : {Me.Push(bn, kids, w2, Me.Push(bn, kids, w2, _)) == Me.Runs(Se.Row.con(False{}), bn, kids, Me.Runs(cs, bn, kids, g)) : Me.Got()}
  {==}

def inv.next(+c: T.Ctx, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +l: Nat, +hi: Word(32n), +el: {R.len(cs) == l : Nat}, +p: {Me.Cell.is_plain(T.Cell(Lf.Bits(0), hi)) == True{} : Bool}, +lt: Gc.Le(1n+l, T.C.k(c)), h: T.Inv(c, js, cs, m)) ->
  T.Inv(c, js, St.Snoc(cs, T.Cell(Lf.Bits(0), hi)), T.Put(c, l, m, Lf.Bits(0), hi)):
  %el : T.Inv(c, js, St.Snoc(cs, T.Cell(Lf.Bits(0), hi)), T.Put(c, _, m, Lf.Bits(0), hi))
  T.inv.word(c, js, cs, m, Lf.Bits(0), hi, p, (%Equal.sym(Nat, R.len(cs), l, el) : Gc.Le(1n+_, T.C.k(c)); lt), h)

def list.end(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +y: Fl.Val, +w: Fl.Val, +t: {Se.Tail.is_cell(w) == False{} : Bool}, +ok: T.Ok(c, 2n+q, Con{I.It.old{Fl.Val.con{y, w}}, js}, cs, m, n), next: T.Next(c, pp), +a: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Nt.Cell.con{}, False{}, a, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{1n} : Nt.Wd}, +tl: {Nt.Exp.test.run(Nt.Test.con{}, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, a, o}, 1n), Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.con{y, w}}, js}, R.len(cs), m, n)):
  +it = {I.It.old{Fl.Val.con{y, w}} : I.It}
  +l = R.len(cs)
  +nm = On.nums(c, 2n+q, Con{it, js}, cs, m, n, ok)
  +ow = {(%Equal.sym(Bool, Se.Tail.is_cell(w), False{}, t) : {Bool.pick(Nat, _, 1n, 3n) == 3n : Nat}; {==}) : {T.It.words(it) == 3n : Nat}}
  +l3 = {(%ow : Gc.Le(Nat.add(_, l), T.C.k(c)); T.room.one(c, 2n+q, it, js, l, n, nm)) : Gc.Le(3n+l, T.C.k(c))}
  +l2 = {K.le.trans(2n+l, 3n+l, T.C.k(c), L.le.up(1n, 2n+l), l3) : Gc.Le(2n+l, T.C.k(c))}
  +l1 = {K.le.trans(1n+l, 2n+l, T.C.k(c), L.le.up(1n, 1n+l), l2) : Gc.Le(1n+l, T.C.k(c))}
  +ze = {K.le.trans(T.C.z(c), T.C.hi(c), T.C.end(c), T.z.hi(c), T.hi.end(c)) : Gc.Le(T.C.z(c), T.C.end(c))}
  +w1 = T.Cell(Lf.Bits(0), Lf.Bits(12))
  +w2 = T.Cell(Lf.Bits(0), Lf.Bits(13))
  +c1 = St.Snoc(cs, w1)
  +c2 = St.Snoc(c1, w2)
  +m1 = T.Put(c, l, m, Lf.Bits(0), Lf.Bits(12))
  +m2 = T.Put(c, 1n+l, m1, Lf.Bits(0), Lf.Bits(13))
  +m3 = T.Put(c, 2n+l, m2, Lf.Bits(0), Lf.Bits(13))
  +e1 = {St.len.snoc(cs, w1) : {R.len(c1) == 1n+l : Nat}}
  +e2 = {Equal.trans(Nat, R.len(c2), 1n+R.len(c1), 2n+l, St.len.snoc(c1, w2), Equal.cong(Nat, Nat, n1 => 1n+n1, R.len(c1), 1n+l, e1)) : {R.len(c2) == 2n+l : Nat}}
  +iv = inv.next(c, js, c2, m2, 2n+l, Lf.Bits(13), e2, {==}, l3, inv.next(c, js, c1, m1, 1n+l, Lf.Bits(13), e1, {==}, l2, inv.next(c, js, cs, m, l, Lf.Bits(12), {==}, {==}, l1, Cl.tail.inv(c, it, js, cs, m, On.inv(c, 2n+q, Con{it, js}, cs, m, n, ok)))))
  +nu = {(%Equal.sym(Nat, R.len(At3(cs)), 3n+l, len.three(cs)) : T.Num(c, q, js, _, n); T.num.words(c, 2n, q, it, js, 3n, l, n, ow, (%ow : Gc.Le(_, T.Own(Fl.Val.con{y, w})); K.le.refl(T.Own(Fl.Val.con{y, w}))), {==}, nm)) : T.Num(c, q, js, R.len(At3(cs)), n)}
  +mn = {L.snd(T.Num(c, 2n+q, Con{it, js}, l, n), T.Mn(c, Con{it, js}, cs), L.snd(T.Inv(c, Con{it, js}, cs, m), Gc.And(T.Num(c, 2n+q, Con{it, js}, l, n), T.Mn(c, Con{it, js}, cs)), ok)) : T.Mn(c, Con{it, js}, cs)}
  +me = {(%Equal.sym(Me.Got(), T.Row(c, At3(cs)), Me.Runs(Se.Row.con(False{}), T.C.bn(c), T.C.kids(c), T.Row(c, cs)), runs.three(cs, T.C.bn(c), T.C.kids(c), Me.Start())) : {T.Mean(js, T.C.bn(c), T.C.kids(c), _) == T.C.i(c) : Me.Got()};
    %t : {T.Mean(js, T.C.bn(c), T.C.kids(c), Me.Runs(Se.Row.con(_), T.C.bn(c), T.C.kids(c), T.Row(c, cs))) == T.C.i(c) : Me.Got()}; mn) : T.Mn(c, js, At3(cs))}
  T.res.move(c, T.Run(c, 2n+q, Con{it, js}, l, m, n), T.Run(c, q, js, 3n+l, m3, n),
    La.con.end(c, q, R.len(cs), I.Top(js, T.C.z(c)), n, m, False{}, a, o, tl, K.le.trans(2n+Nat.add(l, T.C.a(c)), T.C.z(c), T.C.end(c), T.row.low(c, 1n+l, l2), ze), K.le.trans(3n+Nat.add(l, T.C.a(c)), T.C.z(c), T.C.end(c), T.row.low(c, 2n+l, l3), ze), On.lt(c, 2n+q, I.It.old{Fl.Val.con{y, w}}, js, cs, m, n, ok), On.zt(c, js), On.te(c, 2n+q, I.It.old{Fl.Val.con{y, w}}, js, cs, m, n, ok), ew, ef),
    (%len.three(cs) : T.Res(c, T.Run(c, q, js, _, m3, n)); next(q, qp, js, At3(cs), m3, n, (iv, (nu, me)))))

def list.if(t: Bool, +c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +y: Fl.Val, +w: Fl.Val, +e: {Se.Tail.is_cell(w) == t : Bool}, +ok: T.Ok(c, 2n+q, Con{I.It.old{Fl.Val.con{y, w}}, js}, cs, m, n), next: T.Next(c, pp), +a: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Nt.Cell.con{}, False{}, a, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{1n} : Nt.Wd}, tl: {Nt.Exp.test.run(Nt.Test.con{}, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, a, o}, 1n), Some{Nt.Wd.none{}}) == Some{t} : Maybe<&2, Bool>}) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.con{y, w}}, js}, R.len(cs), m, n)):
  match t e tl:
    case True{} +e1 +t1: list.cell(c, q, pp, qp, js, cs, m, n, y, w, e1, ok, next, a, o, ew, ef, t1)
    case False{} +e1 +t1: list.end(c, q, pp, qp, js, cs, m, n, y, w, e1, ok, next, a, o, ew, ef, t1)

# Constructors
# ------------

def tag.hi(f: Nat, few: Gc.Le(f, 15n)) -> {Me.Cell.is_plain(B.Cell{0, U32{La.Hi(f)}}) == True{} : Bool}:
  match f few:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n _: {==}
    case 9n _: {==}
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: {==}
    case 14n _: {==}
    case 15n _: {==}
    case 16n+(+i) no: K.ff({Me.Cell.is_plain(B.Cell{0, U32{La.Hi(16n+i)}}) == True{} : Bool}, no)

def read.hi(f: Nat, few: Gc.Le(f, 15n), one: Gc.Le(1n, f), +bn: B.Names, +kids: B.Vals(), +k: Nm.Name(), +v: Word(32n), +st: B.Stack(), +rest: B.Cells(), +e: {B.Names.label(bn, U32{v}) == Some{k} : Maybe<&2, Nm.Name()>}) -> {B.Word.read(bn, kids, B.Word.tag(U32{La.Hi(f)}), B.Word.count(U32{La.Hi(f)}), U32{v}, st, rest) == Se.Op.ctor(k, f, Some{B.Got{st, rest}}) : Me.Got()}:
  match f few one:
    case 0n _ no: K.ff({B.Word.read(bn, kids, B.Word.tag(U32{La.Hi(0n)}), B.Word.count(U32{La.Hi(0n)}), U32{v}, st, rest) == Se.Op.ctor(k, 0n, Some{B.Got{st, rest}}) : Me.Got()}, no)
    case 1n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(1n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 1n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 2n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 2n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 3n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(3n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 3n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 4n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(4n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 4n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 5n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(5n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 5n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 6n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(6n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 6n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 7n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(7n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 7n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 8n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(8n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 8n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 9n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(9n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 9n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 10n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(10n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 10n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 11n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(11n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 11n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 12n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(12n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 12n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 13n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(13n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 13n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 14n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(14n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 14n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 15n _ _:
      %Equal.sym(Maybe<&2, Nm.Name()>, B.Names.label(bn, U32{v}), Some{k}, e) : {B.Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, vs}, _), B.Stack.take(15n, st, False{}, Fl.Val.nil{}, Nil{})) == Se.Op.ctor(k, 15n, Some{B.Got{st, rest}}) : Me.Got()}
      {==}
    case 16n+(+i) no _: K.ff({B.Word.read(bn, kids, B.Word.tag(U32{La.Hi(16n+i)}), B.Word.count(U32{La.Hi(16n+i)}), U32{v}, st, rest) == Se.Op.ctor(k, 16n+i, Some{B.Got{st, rest}}) : Me.Got()}, no)

def push.hi(+f: Nat, +few: Gc.Le(f, 15n), +one: Gc.Le(1n, f), +bn: B.Names, +kids: B.Vals(), +k: Nm.Name(), +v: Word(32n), g: Me.Got(), +e: {B.Names.label(bn, U32{v}) == Some{k} : Maybe<&2, Nm.Name()>}) ->
  {Me.Push(bn, kids, T.Cell(v, La.Hi(f)), g) == Se.Op.ctor(k, f, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: read.hi(f, few, one, bn, kids, k, v, st, rest, e)
    case None{}: {==}

def key.un(+ks: List<&2, Nm.Name()>, +k: Nm.Name(), +no: On.Has(ks, k, False{}), h: {S.Names.has(ks, k) == True{} : Bool}) -> Empty:
  K.ff(Empty, Equal.trans(Bool, False{}, S.Names.has(ks, k), True{}, Equal.sym(Bool, S.Names.has(ks, k), False{}, no), h))

def stop(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +it: I.It, +ok: T.Ok(c, 2n+q, Con{it, js}, cs, m, n), e: {T.Run(c, 2n+q, Con{it, js}, R.len(cs), m, n) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, no: I.Cond(T.C.u(c), Empty)) -> T.Res(c, T.Run(c, 2n+q, Con{it, js}, R.len(cs), m, n)):
  T.none(c, T.Run(c, 2n+q, Con{it, js}, R.len(cs), m, n), Con{it, js}, cs, m, On.inv(c, 2n+q, Con{it, js}, cs, m, n, ok), e, no)

def ctor.if(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +k: Nm.Name(), +y: Fl.Val, +w: Fl.Val, +few: Gc.Le(1n+Se.Len(Se.List.of(w)), 15n), +ok: T.Ok(c, 2n+q, Con{I.It.old{Fl.Val.ctor{k, Fl.Val.con{y, w}}}, js}, cs, m, n), next: T.Next(c, pp), +a: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+Se.Len(Se.List.of(w))}, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.con{y, w}}), a, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{1n} : Nt.Wd}, +has: {Nt.Mem.has(a, Hp.Eng.pages(T.C.g(c))) == True{} : Bool}, h: On.Found(c, q, k, m)) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{k, Fl.Val.con{y, w}}}, js}, R.len(cs), m, n)):
  match h:
    case Tuple{+u, Tuple{+run, Inl{Tuple{+e, +no}}}}:
      stop(c, q, pp, qp, js, cs, m, n, I.It.old{Fl.Val.ctor{k, Fl.Val.con{y, w}}}, ok, La.ctor.no(c, q, R.len(cs), I.Top(js, T.C.z(c)), n, m, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.con{y, w}}), a, o, k, 1n+Se.Len(Se.List.of(w)), few, (%e : On.Finds(q, Bl.Code.label(T.C.b(c)), T.C.fs(c), _, k, Hp.State.of(m, T.C.r(c), T.C.g(c))); run), On.lt(c, 2n+q, I.It.old{Fl.Val.ctor{k, Fl.Val.con{y, w}}}, js, cs, m, n, ok), On.zt(c, js), On.te(c, 2n+q, I.It.old{Fl.Val.ctor{k, Fl.Val.con{y, w}}}, js, cs, m, n, ok), ew, ef),
        On.cond.map(T.C.u(c), {S.Names.has(T.C.ks(c), k) == True{} : Bool}, Empty, t => key.un(T.C.ks(c), k, no, t), On.goes(c, 2n+q, I.It.old{Fl.Val.ctor{k, Fl.Val.con{y, w}}}, js, cs, m, n, ok)))
    case Tuple{+u, Tuple{+run, Inr{Tuple{+v, Tuple{+e, +same}}}}}:
      one(c, q, pp, qp, js, cs, m, n, Fl.Val.ctor{k, Fl.Val.con{y, w}}, v, La.Hi(1n+Se.Len(Se.List.of(w))), {==}, tag.hi(1n+Se.Len(Se.List.of(w)), few), push.hi(1n+Se.Len(Se.List.of(w)), few, K.le.of_zero(Se.Len(Se.List.of(w))), T.C.bn(c), T.C.kids(c), k, v, T.Row(c, cs), same), ok, next,
        La.ctor(c, q, R.len(cs), I.Top(js, T.C.z(c)), n, m, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.con{y, w}}), a, o, k, 1n+Se.Len(Se.List.of(w)), few, v, has, (%e : On.Finds(q, Bl.Code.label(T.C.b(c)), T.C.fs(c), _, k, Hp.State.of(m, T.C.r(c), T.C.g(c))); run), On.lt(c, 2n+q, I.It.old{Fl.Val.ctor{k, Fl.Val.con{y, w}}}, js, cs, m, n, ok), On.zt(c, js), On.te(c, 2n+q, I.It.old{Fl.Val.ctor{k, Fl.Val.con{y, w}}}, js, cs, m, n, ok), ew, ef))

def steps(+c: T.Ctx, +q: Nat, +it: I.It, +js: I.Its(), +l: Nat, +n: Nat, +co: Gc.Le(2n, T.It.cost(it)), h: T.Num(c, 2n+q, Con{it, js}, l, n)) -> Gc.Le(1n+Ns.Names.count(T.C.ns(c)), q):
  (_, (_, +st)) = h
  L.lin([Ns.Names.count(T.C.ns(c)), q, T.It.cost(it), T.Cost(js), Nat.mul(5n, n)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.C{2n}, L.V{2n}}, L.F{L.P{L.P{L.V{2n}, L.V{3n}}, L.P{L.V{4n}, L.P{L.C{4n}, L.V{0n}}}}, L.P{L.C{2n}, L.V{1n}}}], (co, (st, Unit{})), {==})

# FACT: the writer at a value whose fields are written
# ----------------------------------------------------

def quan(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, u: Bk.Quan, +y: Fl.Val, +w: Fl.Val, +ok: T.Ok(c, 2n+q, Con{I.It.old{Fl.Val.tup{u, y, w}}, js}, cs, m, n), next: T.Next(c, pp), +a: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Nt.Cell.pair{u}, Fl.Val.is_data(Fl.Val.tup{u, y, w}), a, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{1n} : Nt.Wd}) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.tup{u, y, w}}, js}, R.len(cs), m, n)):
  match u ok next ew:
    case Bk.Quan.Q0{} +o1 n1 +e1: pair.q0(c, q, pp, qp, js, cs, m, n, y, w, o1, n1, a, o, e1, ef)
    case Bk.Quan.Q1{} +o1 n1 +e1: pair.q1(c, q, pp, qp, js, cs, m, n, y, w, o1, n1, a, o, e1, ef)
    case Bk.Quan.Q2{} +o1 n1 +e1: pair.q2(c, q, pp, qp, js, cs, m, n, y, w, o1, n1, a, o, e1, ef)

def has.at(+c: T.Ctx, +m: I.Mem(), +x: Fl.Val, +a: Nat, +o: Bool, h: Hp.Ex(Nt.Wd, w => Gc.And({Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), a, o}, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(Cl.FF(x)), m, T.C.new(c), T.C.old(c), w)))) -> {Nt.Mem.has(a, Hp.Eng.pages(T.C.g(c))) == True{} : Bool}:
  (+w, (e, _)) = h
  Ld.has(c, m, a, w, e)

def shape(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, x: Fl.Val, +good: Se.Good(x), +cell: Se.Is.cell(x), +ok: T.Ok(c, 2n+q, Con{I.It.old{x}, js}, cs, m, n), next: T.Next(c, pp), +a: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), a, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{1n} : Nt.Wd}, +hold: Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), a, o})) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{x}, js}, R.len(cs), m, n)):
  match x good cell ok next ew hold:
    case Fl.Val.tup{+u, +y, +w} _ _ +o1 n1 +e1 _: quan(c, q, pp, qp, js, cs, m, n, u, y, w, o1, n1, a, o, e1, ef)
    case Fl.Val.con{+y, +w} +g +k +o1 n1 +e1 +h1:
      list.if(Se.Tail.is_cell(w), c, q, pp, qp, js, cs, m, n, y, w, {==}, o1, n1, a, o, e1, ef, Fi.tail.ok(Fl.Val.con{y, w}, c, m, a, o, g, k, h1))
    case Fl.Val.ctor{+k, Fl.Val.con{+y, +w}} +g +ce +o1 n1 +e1 +h1:
      ctor.if(c, q, pp, qp, js, cs, m, n, k, y, w, Fi.ctor.few(k, Fl.Val.con{y, w}, g), o1, n1, a, o, e1, ef, has.at(c, m, Fl.Val.ctor{k, Fl.Val.con{y, w}}, a, o, Ld.loaded(c, m, Fl.Val.ctor{k, Fl.Val.con{y, w}}, a, o, 0n, y, h1, {==})),
        On.found(c, q, k, m, steps(c, q, I.It.old{Fl.Val.ctor{k, Fl.Val.con{y, w}}}, js, R.len(cs), n, {==}, On.nums(c, 2n+q, Con{I.It.old{Fl.Val.ctor{k, Fl.Val.con{y, w}}}, js}, cs, m, n, o1))))
    case Fl.Val.lab{+k9} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.lab{k9}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.rfl{} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.rfl{}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.opq{} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.opq{}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.nat{+n9} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.nat{n9}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.u32{+u9} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.u32{u9}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.word{+n9, +w9} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.word{n9, w9}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.odd{+k9} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.odd{k9}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.fun{+f9, +ws9} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.fun{f9, ws9}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.exp{+f9, +ws9} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.exp{f9, ws9}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.nil{} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.nil{}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.lab{+k9}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.lab{k9}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.rfl{}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.rfl{}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.opq{}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.opq{}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.tup{+q9, +x9, +y9}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.tup{q9, x9, y9}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.ctor{+k9, +ws9}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.ctor{k9, ws9}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.nat{+n9}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.nat{n9}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.u32{+u9}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.u32{u9}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.word{+n9, +w9}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.word{n9, w9}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.odd{+k9}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.odd{k9}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.fun{+f9, +ws9}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.fun{f9, ws9}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.exp{+f9, +ws9}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.exp{f9, ws9}}}, js}, R.len(cs), m, n)), e)
    case Fl.Val.ctor{+j9, Fl.Val.nil{}} _ e _ _ _ _: K.ff(T.Res(c, T.Run(c, 2n+q, Con{I.It.old{Fl.Val.ctor{j9, Fl.Val.nil{}}}, js}, R.len(cs), m, n)), e)

def ptr(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Fl.Val, +good: Se.Good(x), +cell: Se.Is.cell(x), +ok: T.Ok(c, 2n+q, Con{I.It.old{x}, js}, cs, m, n), next: T.Next(c, pp), +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{1n} : Nt.Wd}, +hold: Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), h: Hp.Ex(Nat, a => Hp.Ex(Bool, o => {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), a, o} : Nt.Wd}))) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{x}, js}, R.len(cs), m, n)):
  (+a, (+o, +ew)) = h
  shape(c, q, pp, qp, js, cs, m, n, x, good, cell, ok, next, a, o, ew, ef, (%ew : Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), _); hold))

def at(+c: T.Ctx, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Fl.Val, +ok: T.Ok(c, 2n+q, Con{I.It.old{x}, js}, cs, m, n), next: T.Next(c, pp), h: I.It.at(I.It.old{x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))))) -> T.Res(c, T.Run(c, 2n+q, Con{I.It.old{x}, js}, R.len(cs), m, n)):
  ((+good, +holds), ((+cell, +isp), +ef)) = h
  +hold = {(%Se.tree.is(x, good, cell) : Ah.Holds(_, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))); holds) : Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))}
  ptr(c, q, pp, qp, js, cs, m, n, x, good, cell, ok, next, ef, hold, Ah.pointer(Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), Ld.solid(c, m, x, Nt.Mem.get(m, I.Top(js, T.C.z(c))), isp, hold)))
