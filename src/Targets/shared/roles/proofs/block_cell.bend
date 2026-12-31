# roles: the writer of a block at a value with a cell
# ===================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ./block_spec.bend as S
import ./names_spec.bend as Ns
import ./block_items.bend as I
import ./block_row.bend as R
import ./block_mean.bend as Me
import ./block_sense.bend as Se
import ./block_leaf.bend as Lf
import ./block_state.bend as T
import ./block_one.bend as On
import ./block_run.bend as Ru
import ./block_count.bend as Co
import ./block_load.bend as Ld
import ./block_first.bend as Fi

def OldAt(+c: T.Ctx, +x: Fl.Val, +n: I.Mem(), +w: Nt.Wd, +fl: Nt.Wd) -> Data:
  I.It.at(I.It.old{x}, n, T.C.new(c), T.C.old(c), w, fl)

# the value stays on the stack, with its mark
def mark.of(+c: T.Ctx, +x: Fl.Val, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +good: Se.Good(x), +cell: Se.Is.cell(x), +p: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o} : Nt.Wd}, +hold: Ah.Holds(Re.Tree.of(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), +key: I.Cond(T.C.u(c), {I.Key.is(x, T.C.ks(c)) == True{} : Bool}),
  h: Gc.And(T.Inv(c, js, cs, Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n})), Ld.Keep(c, m, Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n})))) -> Gc.And(T.Inv(c, Con{I.It.old{x}, js}, cs, Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n})), Ld.Keep(c, m, Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n}))):
  ((+at, +more), +k) = h
  +t = I.Top(js, T.C.z(c))
  +n = Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n})
  +e = {Equal.sym(Nt.Wd, Nt.Mem.get(n, t), Nt.Mem.get(m, t), M.get.other(m, 1n+t, t, Nt.Wd.num{1n}, Ld.next.ne(t))) : {Nt.Mem.get(m, t) == Nt.Mem.get(n, t) : Nt.Wd}}
  +nw = {((good, Ah.keep(Re.Tree.of(x), m, T.C.new(c), T.C.old(c), n, T.C.new(c), T.C.old(c), k, Nt.Mem.get(m, t), hold)), ((cell, (%Equal.sym(Nt.Wd, Nt.Mem.get(m, t), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, ew) : {I.Wd.is_ptr(_) == True{} : Bool}; {==})), M.get.same(m, 1n+t, Nt.Wd.num{1n}))) : OldAt(c, x, n, Nt.Mem.get(m, t), Nt.Mem.get(n, 1n+t))}
  +top = {(%e : OldAt(c, x, n, _, Nt.Mem.get(n, 1n+t)); nw) : OldAt(c, x, n, Nt.Mem.get(n, t), Nt.Mem.get(n, 1n+t))}
  ((((top, key), at), more), k)

def room.len(+c: T.Ctx, +q: Nat, +js: I.Its(), +l: Nat, +n: Nat, h: T.Num(c, q, js, l, n)) -> Gc.Le(l, T.C.k(c)):
  (e, _) = h
  %e : Gc.Le(l, _)
  L.lin([T.Words(js), n, l], L.V{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==})

def room.more(+c: T.Ctx, +q: Nat, +js: I.Its(), +l: Nat, +n: Nat, h: T.Num(c, q, js, l, n)) -> Gc.Le(n, T.C.k(c)):
  (e, _) = h
  %e : Gc.Le(n, _)
  L.lin([T.Words(js), n, l], L.V{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==})

def k.end(+c: T.Ctx, +n: Nat, h: Gc.Le(n, T.C.k(c))) -> Gc.Le(n, T.C.end(c)):
  K.le.trans(n, T.C.k(c), T.C.end(c), h, K.le.trans(T.C.k(c), Nat.add(T.C.k(c), T.C.a(c)), T.C.end(c), K.le.add(T.C.k(c), T.C.a(c)), K.le.trans(Nat.add(T.C.k(c), T.C.a(c)), T.C.z(c), T.C.end(c), T.C.low(c), K.le.trans(T.C.z(c), T.C.hi(c), T.C.end(c), T.z.hi(c), T.hi.end(c)))))

def tail.inv(+c: T.Ctx, +it: I.It, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), h: T.Inv(c, Con{it, js}, cs, m)) -> T.Inv(c, js, cs, m):
  ((_, at), more) = h
  (at, more)

def Ys(+x: Fl.Val, +js: I.Its()) -> I.Its():
  Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js})

# a new value whose fields go on the stack
def cell.loop(+c: T.Ctx, +x: Fl.Val, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +y: Nat, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +good: Se.Good(x), +cell: Se.Is.cell(x), +p: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o} : Nt.Wd}, +hold: Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}), +go: I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}))),
  +num: T.Num(c, q, Ys(x, js), R.len(cs), y), +mean: T.Mn(c, Ys(x, js), cs), next: T.Next(c, pp), h: Gc.And(T.Inv(c, Con{I.It.old{x}, js}, cs, Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n})), Ld.Keep(c, m, Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n})))) ->
  T.Res(c, Ru.Push(c, Nat.add(1n+Se.Len(Se.Flds(x)), q), R.len(cs), I.Top(Con{I.It.old{x}, js}, T.C.z(c)), y, p, Se.Len(Se.Flds(x)), Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n}))):
  (+inv, +k) = h
  %Co.drop.all(Se.Flds(x)) : T.Res(c, Ru.Push(c, Nat.add(1n+Se.Len(Se.Flds(x)), q), R.len(cs), I.Top(Co.News(_, Con{I.It.old{x}, js}), T.C.z(c)), y, p, Se.Len(Se.Flds(x)), Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n})))
  Ld.loop(Se.Len(Se.Flds(x)), c, x, good, cell, p, o, js, cs, y, q, room.len(c, q, Ys(x, js), R.len(cs), y, num), T.top.hi(c, Ys(x, js), T.room.all(c, q, Ys(x, js), R.len(cs), y, num)), pp, qp, num, mean, K.le.refl(Se.Len(Se.Flds(x))), Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n}),
    (%Equal.sym(Co.Vals(), Co.Drop(Se.Len(Se.Flds(x)), Se.Flds(x)), Nil{}, Co.drop.all(Se.Flds(x))) : T.Inv(c, Co.News(_, Con{I.It.old{x}, js}), cs, Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n})); inv),
    Ah.keep(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n}), T.C.new(c), T.C.old(c), k, Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, hold), Ld.cond.keep(T.C.u(c), Ld.Tr(x), Co.Goes(Se.Flds(x), T.C.ks(c)), c, m, Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n}), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, k, go), next)

def mean.flds(+c: T.Ctx, +x: Fl.Val, +js: I.Its(), +cs: B.Cells(), +good: Se.Good(x), +cell: Se.Is.cell(x), h: T.Mn(c, Con{I.It.new{S.Entry.val{x}}, js}, cs)) -> T.Mn(c, Ys(x, js), cs):
  %Equal.sym(Me.Got(), T.Mean(Ys(x, js), T.C.bn(c), T.C.kids(c), T.Row(c, cs)), T.Mean(Con{I.It.old{x}, js}, T.C.bn(c), T.C.kids(c), Se.Push.all(Se.Flds(x), T.Row(c, cs))), Co.mean.news(Se.Flds(x), Con{I.It.old{x}, js}, T.C.bn(c), T.C.kids(c), T.Row(c, cs))) : {_ == T.C.i(c) : Me.Got()}
  %Equal.sym(Me.Got(), Se.Op(x, T.C.bn(c), T.C.kids(c), Se.Push.all(Se.Flds(x), T.Row(c, cs))), Se.Pushed(x, T.Row(c, cs)), Se.op.is(x, T.C.bn(c), T.C.kids(c), T.Row(c, cs), good, cell)) : {T.Mean(js, T.C.bn(c), T.C.kids(c), _) == T.C.i(c) : Me.Got()}
  h

def cell.go(+c: T.Ctx, +x: Fl.Val, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +y: Nat, +q: Nat, +pp: Nat, +qp: Gc.Le(q, pp), +good: Se.Good(x), +cell: Se.Is.cell(x), +p: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd}, +hold: Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}), +holdx: Ah.Holds(Re.Tree.of(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), +go: I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}))), +key: I.Cond(T.C.u(c), {I.Key.is(x, T.C.ks(c)) == True{} : Bool}),
  +w0: Nt.Wd, +e0: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, 0n) == Some{w0} : Maybe<&2, Nt.Wd>}, +ok: T.Ok(c, 1n+Nat.add(1n+Se.Len(Se.Flds(x)), q), Con{I.It.new{S.Entry.val{x}}, js}, cs, m, Nat.add(Co.Extra(x), y)), next: T.Next(c, pp)) ->
  T.Res(c, T.Run(c, 1n+Nat.add(1n+Se.Len(Se.Flds(x)), q), Con{I.It.new{S.Entry.val{x}}, js}, R.len(cs), m, Nat.add(Co.Extra(x), y))):
  +q1 = Nat.add(1n+Se.Len(Se.Flds(x)), q)
  +n = Nat.add(Co.Extra(x), y)
  +it = {I.It.new{S.Entry.val{x}} : I.It}
  +nm = On.nums(c, 1n+q1, Con{it, js}, cs, m, n, ok)
  +num = Fi.num.flds(c, x, js, q, R.len(cs), y, good, cell, nm)
  +mean = mean.flds(c, x, js, cs, good, cell, L.snd(T.Num(c, 1n+q1, Con{it, js}, R.len(cs), n), T.Mn(c, Con{it, js}, cs), L.snd(T.Inv(c, Con{it, js}, cs, m), Gc.And(T.Num(c, 1n+q1, Con{it, js}, R.len(cs), n), T.Mn(c, Con{it, js}, cs)), ok)))
  +sb = K.sub.add(Co.Extra(x), y)
  +te = On.te(c, 1n+q1, it, js, cs, m, n, ok)
  T.res.move(c, T.Run(c, 1n+q1, Con{it, js}, R.len(cs), m, n), Ru.Push(c, q1, R.len(cs), I.Top(Con{I.It.old{x}, js}, T.C.z(c)), y, p, Se.Len(Se.Flds(x)), Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n})),
    (%sb : {T.Run(c, 1n+q1, Con{it, js}, R.len(cs), m, n) == Ru.Push(c, q1, R.len(cs), I.Top(Con{I.It.old{x}, js}, T.C.z(c)), _, p, Se.Len(Se.Flds(x)), Nt.Wds.set(m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n})) : Nt.Res};
      Fi.first(x, c, good, cell, q1, R.len(cs), I.Top(js, T.C.z(c)), n, m, p, o, w0, On.lt(c, 1n+q1, it, js, cs, m, n, ok), On.zt(c, js), te, ew, ef, e0, Fi.tail.ok(x, c, m, p, o, good, cell, hold), K.le.add(Co.Extra(x), y),
        (%Equal.sym(Nat, Nat.sub(n, Co.Extra(x)), y, sb) : {Nt.Nat.fits(_) == True{} : Bool}; Ru.low(c, y, k.end(c, y, room.more(c, q, Ys(x, js), R.len(cs), y, num)))),
        Ru.low(c, p, K.le.trans(p, 1n+p, T.C.end(c), L.le.up(1n, p), Ld.bound(c, m, p, w0, e0))))),
    cell.loop(c, x, js, cs, m, y, q, pp, qp, good, cell, p, o, ew, hold, go, num, mean, next,
      mark.of(c, x, js, cs, m, good, cell, p, o, ew, holdx, key,
        Ld.store(c, js, cs, m, 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{1n}, room.len(c, q, Ys(x, js), R.len(cs), y, num), L.le.up(1n, I.Top(js, T.C.z(c))), T.top.hi(c, Con{it, js}, T.room.all(c, 1n+q1, Con{it, js}, R.len(cs), n, nm)),
          tail.inv(c, it, js, cs, m, On.inv(c, 1n+q1, Con{it, js}, cs, m, n, ok))))))

def enough(+c: T.Ctx, +x: Fl.Val, +js: I.Its(), +p: Nat, +l: Nat, +n: Nat, +cell: Se.Is.cell(x), +le: Gc.Le(Co.Extra(x), n), h: T.Num(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, l, n)) -> Gc.Le(1n+Se.Len(Se.Flds(x)), p):
  (_, (_, +st)) = h
  Fi.cost.one(Se.Len(Se.Flds(x)), Co.Extra(x), Nat.sub(n, Co.Extra(x)), T.Cost(js), Nat.add(4n, Ns.Names.count(T.C.ns(c))), p, Co.extra.len(x, cell),
    (%Equal.sym(Nat, Nat.add(Co.Extra(x), Nat.sub(n, Co.Extra(x))), n, K.le.sub(Co.Extra(x), n, le)) : Gc.Le(Nat.add(4n+T.Cost(js), Nat.add(Nat.mul(5n, _), Nat.add(4n, Ns.Names.count(T.C.ns(c))))), 1n+p); st))

# the first field
def FF.of(fs: Co.Vals()) -> Fl.Val:
  match fs:
    case Con{f, _}: f
    case Nil{}: Fl.Val.nil{}

def FF(x: Fl.Val) -> Fl.Val:
  FF.of(Se.Flds(x))

def ff.at(x: Fl.Val, cell: Se.Is.cell(x)) -> {Hp.Tree.at(Se.Trees(Se.Flds(x)), 0n) == Some{Re.Tree.of(FF(x))} : Maybe<&2, Gc.Tree>}:
  match x cell:
    case Fl.Val.tup{_, _, _} _: {==}
    case Fl.Val.con{_, _} _: {==}
    case Fl.Val.ctor{_, Fl.Val.con{_, _}} _: {==}
    case Fl.Val.lab{+k} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.lab{k})), 0n) == Some{Re.Tree.of(FF(Fl.Val.lab{k}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.rfl{} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.rfl{})), 0n) == Some{Re.Tree.of(FF(Fl.Val.rfl{}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.opq{} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.opq{})), 0n) == Some{Re.Tree.of(FF(Fl.Val.opq{}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.nat{+n} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.nat{n})), 0n) == Some{Re.Tree.of(FF(Fl.Val.nat{n}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.u32{+u} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.u32{u})), 0n) == Some{Re.Tree.of(FF(Fl.Val.u32{u}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.word{+n, +w} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.word{n, w})), 0n) == Some{Re.Tree.of(FF(Fl.Val.word{n, w}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.odd{+k} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.odd{k})), 0n) == Some{Re.Tree.of(FF(Fl.Val.odd{k}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.fun{+f, +ws} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.fun{f, ws})), 0n) == Some{Re.Tree.of(FF(Fl.Val.fun{f, ws}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.exp{+f, +ws} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.exp{f, ws})), 0n) == Some{Re.Tree.of(FF(Fl.Val.exp{f, ws}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.nil{} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.nil{})), 0n) == Some{Re.Tree.of(FF(Fl.Val.nil{}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.lab{+k}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.lab{k}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.lab{k}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.rfl{}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.rfl{}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.rfl{}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.opq{}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.opq{}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.opq{}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.tup{+q, +x, +y}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.ctor{+k, +ws}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.nat{+n}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.nat{n}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.nat{n}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.u32{+u}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.u32{u}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.u32{u}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.word{+n, +w}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.word{n, w}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.word{n, w}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.odd{+k}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.odd{k}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.odd{k}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.fun{+f, +ws}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.fun{f, ws}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.exp{+f, +ws}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.exp{f, ws}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}))} : Maybe<&2, Gc.Tree>}, e)
    case Fl.Val.ctor{+j, Fl.Val.nil{}} e: K.ff({Hp.Tree.at(Se.Trees(Se.Flds(Fl.Val.ctor{j, Fl.Val.nil{}})), 0n) == Some{Re.Tree.of(FF(Fl.Val.ctor{j, Fl.Val.nil{}}))} : Maybe<&2, Gc.Tree>}, e)

def cell.room(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Fl.Val, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, cs, m, n), next: T.Next(c, p), +good: Se.Good(x), +cell: Se.Is.cell(x), +a: Nat, +o: Bool, +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), a, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd}, +hold: Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), a, o}), +holdx: Ah.Holds(Re.Tree.of(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))),
  +go: I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), a, o}))), +key: I.Cond(T.C.u(c), {I.Key.is(x, T.C.ks(c)) == True{} : Bool}), h: Hp.Ex(Nt.Wd, w => Gc.And({Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), a, o}, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(FF(x)), m, T.C.new(c), T.C.old(c), w))), r: Gc.Alt(Gc.Le(Co.Extra(x), n), Gc.Le(1n+n, Co.Extra(x)))) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, R.len(cs), m, n)):
  match h r:
    case Tuple{+w0, Tuple{+e0, _}} Inl{+le}:
      +nm = On.nums(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, cs, m, n, ok)
      +lp = enough(c, x, js, p, R.len(cs), n, cell, le, nm)
      +q = Nat.sub(p, 1n+Se.Len(Se.Flds(x)))
      +y = Nat.sub(n, Co.Extra(x))
      +ep = K.le.sub(1n+Se.Len(Se.Flds(x)), p, lp)
      +en = K.le.sub(Co.Extra(x), n, le)
      %ep : T.Res(c, T.Run(c, 1n+_, Con{I.It.new{S.Entry.val{x}}, js}, R.len(cs), m, n))
      %en : T.Res(c, T.Run(c, 1n+Nat.add(1n+Se.Len(Se.Flds(x)), q), Con{I.It.new{S.Entry.val{x}}, js}, R.len(cs), m, _))
      cell.go(c, x, js, cs, m, y, q, p, K.sub.le(p, 1n+Se.Len(Se.Flds(x))), good, cell, a, o, ew, ef, hold, holdx, go, key, w0, e0,
        (%Equal.sym(Nat, Nat.add(1n+Se.Len(Se.Flds(x)), q), p, ep) : T.Ok(c, 1n+_, Con{I.It.new{S.Entry.val{x}}, js}, cs, m, Nat.add(Co.Extra(x), y)); %Equal.sym(Nat, Nat.add(Co.Extra(x), y), n, en) : T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, cs, m, _); ok), next)
    case Tuple{+w0, Tuple{+e0, _}} Inr{+less}:
      On.stop(c, p, js, cs, m, n, I.It.new{S.Entry.val{x}}, ok, Fi.first.no(x, c, good, cell, p, R.len(cs), I.Top(js, T.C.z(c)), n, m, a, o, w0, On.lt(c, 1n+p, I.It.new{S.Entry.val{x}}, js, cs, m, n, ok), On.zt(c, js), On.te(c, 1n+p, I.It.new{S.Entry.val{x}}, js, cs, m, n, ok), ew, ef, e0, Fi.tail.ok(x, c, m, a, o, good, cell, hold), less),
        Fi.full(c, x, js, 1n+p, R.len(cs), n, good, cell, less, On.nums(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, cs, m, n, ok)))

def go.split(u: Bool, +c: T.Ctx, +m: I.Mem(), +x: Fl.Val, +w: Nt.Wd, +good: Se.Good(x), +cell: Se.Is.cell(x), h: I.Cond(u, Gc.And({S.Val.goes(x, T.C.ks(c)) == True{} : Bool}, Gc.Holds(Re.Tree.of(x), m, T.C.new(c), T.C.old(c), w)))) ->
  I.Cond(u, Gc.And(Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), {I.Key.is(x, T.C.ks(c)) == True{} : Bool}), Gc.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), w))):
  match u h:
    case True{} Tuple{a, k}: (Co.flds.goes(x, T.C.ks(c), a, cell), (%Se.tree.is(x, good, cell) : Gc.Holds(_, m, T.C.new(c), T.C.old(c), w); k))
    case False{} _: Unit{}

def go.flds(u: Bool, -a: Data, -k: Data, -h1: Data, h: I.Cond(u, Gc.And(Gc.And(a, k), h1))) -> I.Cond(u, Gc.And(a, h1)):
  match u h:
    case True{} Tuple{Tuple{x, _}, y}: (x, y)
    case False{} _: Unit{}

def cell.ptr(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Fl.Val, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, cs, m, n), next: T.Next(c, p), +good: Se.Good(x), +cell: Se.Is.cell(x), +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd}, +hold: Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), +holdx: Ah.Holds(Re.Tree.of(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))),
  h: Hp.Ex(Nat, a => Hp.Ex(Bool, o => {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), a, o} : Nt.Wd}))) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, R.len(cs), m, n)):
  (+a, (+o, +ew)) = h
  +hw = {(%ew : Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), _); hold) : Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), a, o})}
  +gs = go.split(T.C.u(c), c, m, x, Nt.Mem.get(m, I.Top(js, T.C.z(c))), good, cell, On.goes(c, 1n+p, I.It.new{S.Entry.val{x}}, js, cs, m, n, ok))
  cell.room(c, p, js, cs, m, n, x, ok, next, good, cell, a, o, ew, ef, hw, holdx,
    (%ew : I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), _))); go.flds(T.C.u(c), Co.Goes(Se.Flds(x), T.C.ks(c)), {I.Key.is(x, T.C.ks(c)) == True{} : Bool}, Gc.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), gs)),
    Co.cond.snd(T.C.u(c), Co.Goes(Se.Flds(x), T.C.ks(c)), {I.Key.is(x, T.C.ks(c)) == True{} : Bool}, Co.cond.fst(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), {I.Key.is(x, T.C.ks(c)) == True{} : Bool}), Gc.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), gs)),
    Ld.loaded(c, m, x, a, o, 0n, FF(x), hw, ff.at(x, cell)), M.le.or(Co.Extra(x), n))

def flat.un(+c: T.Ctx, +m: I.Mem(), +x: Fl.Val, +w: Nt.Wd, +a: Nat, +s: Nat, +k: Nat, +u: Bool, -g: Data, +e: {w == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, h: Gc.And(g, Gc.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), w))) -> Empty:
  (_, y) = h
  (%e : Gc.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), _); y)

def cell.open(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Fl.Val, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, cs, m, n), next: T.Next(c, p), +good: Se.Good(x), +cell: Se.Is.cell(x), +ef: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd}, +hold: Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), +holdx: Ah.Holds(Re.Tree.of(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))),
  h: Gc.Alt(Ah.Flat(Ld.Tr(x), m, Nt.Mem.get(m, I.Top(js, T.C.z(c)))), Ah.Cell(Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))))) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, R.len(cs), m, n)):
  match h:
    case Inl{Tuple{_, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+e, _}}}}}}}:
      On.stop(c, p, js, cs, m, n, I.It.new{S.Entry.val{x}}, ok, Lf.arr.no(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, On.lt(c, 1n+p, I.It.new{S.Entry.val{x}}, js, cs, m, n, ok), On.zt(c, js), On.te(c, 1n+p, I.It.new{S.Entry.val{x}}, js, cs, m, n, ok), a, s, k, u, e, ef),
        On.cond.map(T.C.u(c), Gc.And(Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), {I.Key.is(x, T.C.ks(c)) == True{} : Bool}), Gc.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), Empty, y => flat.un(c, m, x, Nt.Mem.get(m, I.Top(js, T.C.z(c))), a, s, k, u, Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), {I.Key.is(x, T.C.ks(c)) == True{} : Bool}), e, y),
          go.split(T.C.u(c), c, m, x, Nt.Mem.get(m, I.Top(js, T.C.z(c))), good, cell, On.goes(c, 1n+p, I.It.new{S.Entry.val{x}}, js, cs, m, n, ok))))
    case Inr{k}:
      cell.ptr(c, p, js, cs, m, n, x, ok, next, good, cell, ef, hold, holdx, Ah.pointer(Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), k))

# FACT: the writer at a value with a cell
def cell.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Fl.Val, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, cs, m, n), next: T.Next(c, p), +cell: Se.Is.cell(x), h: I.It.at(I.It.new{S.Entry.val{x}}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))))) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +ef) = h
  +hold = {(%Se.tree.is(x, good, cell) : Ah.Holds(_, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))); holds) : Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))}
  cell.open(c, p, js, cs, m, n, x, ok, next, good, cell, ef, hold, holds, Ah.open(Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), hold))
