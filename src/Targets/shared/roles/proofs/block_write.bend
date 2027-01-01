# roles: the code that writes a block, proven
# ==========================================

import Base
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
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_spec.bend as S
import ./names_spec.bend as Ns
import ./block_items.bend as I
import ./block_row.bend as R
import ./block_mean.bend as Me
import ./block_sense.bend as Se
import ./block_state.bend as T
import ./block_one.bend as On
import ./block_cell.bend as Cl
import ./block_own.bend as Ow
import ./block_laws.bend as Lw

# A list of one value is this value
# ---------------------------------

def one.term(+x: Fl.Val, +h: Se.Good(Fl.Val.con{x, Fl.Val.nil{}})) -> Se.Term(x):
  Se.and.a(Fl.Val.is_term(x), Re.Val.is_good(x, Re.Place.value{}), True{}, h)

def one.good(+x: Fl.Val, +h: Se.Good(Fl.Val.con{x, Fl.Val.nil{}})) -> Se.Good(x):
  Se.and.b(Fl.Val.is_term(x), Re.Val.is_good(x, Re.Place.value{}), True{}, h)

def one.go(u: Bool, +c: T.Ctx, +x: Fl.Val, -k: Data, h: I.Cond(u, Gc.And({S.Val.goes(Fl.Val.con{x, Fl.Val.nil{}}, T.C.ks(c)) == True{} : Bool}, k))) -> I.Cond(u, Gc.And({S.Val.goes(x, T.C.ks(c)) == True{} : Bool}, k)):
  match u h:
    case True{} Tuple{a, d}: (K.and.l(S.Val.goes(x, T.C.ks(c)), True{}, a), d)
    case False{} _: Unit{}

def one.ok(+c: T.Ctx, +q: Nat, +x: Fl.Val, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +t: Se.Term(x), +good: Se.Good(x), h: T.Ok(c, q, Con{I.It.new{S.Entry.val{Fl.Val.con{x, Fl.Val.nil{}}}}, js}, cs, m, n)) -> T.Ok(c, q, Con{I.It.new{S.Entry.val{x}}, js}, cs, m, n):
  ((((((_, +holds), +fl), +go), +at), +more), ((+e, (+nd, +st)), +mean)) = h
  +s = {Equal.sym(Fl.Val, S.Val.sent(x), x, Se.term.same(x, t)) : {x == S.Val.sent(x) : Fl.Val}}
  ((((((good, holds), fl), one.go(T.C.u(c), c, x, Gc.Holds(Re.Tree.of(x), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), go)), at), more), ((e, ((%s : I.Cond(T.C.u(c), Gc.Le(Nat.add(Nat.add(S.Val.words(_, False{}), T.Need(js)), R.len(cs)), T.C.k(c))); nd), st)),
    (%s : {T.Mean(js, T.C.bn(c), T.C.kids(c), S.Item.push(B.Item.val{_}, T.Row(c, cs))) == T.C.i(c) : Me.Got()}; mean)))

# FACT: the writer at a new value
def new(x: Fl.Val, +c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, cs, m, n), next: T.Next(c, p), h: I.It.at(I.It.new{S.Entry.val{x}}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))))) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{x}}, js}, R.len(cs), m, n)):
  match x ok next h:
    case Fl.Val.lab{+k9} +o1 n1 h1: On.lab.at(c, p, js, cs, m, n, k9, o1, n1, h1)
    case Fl.Val.rfl{} +o1 n1 h1: On.rfl.at(c, p, js, cs, m, n, o1, n1, h1)
    case Fl.Val.opq{} +o1 n1 h1: On.opq.at(c, p, js, cs, m, n, o1, n1, h1)
    case Fl.Val.tup{+q9, +x9, +y9} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.tup{q9, x9, y9}, o1, n1, {==}, h1)
    case Fl.Val.ctor{+k9, Fl.Val.nil{}} +o1 n1 h1: On.ctor.at(c, p, js, cs, m, n, k9, o1, n1, h1)
    case Fl.Val.ctor{+k9, Fl.Val.con{+d1, +d2}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.ctor{k9, Fl.Val.con{d1, d2}}, o1, n1, {==}, h1)
    case Fl.Val.ctor{+k9, Fl.Val.lab{+k8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.lab{k8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.ctor{+k9, Fl.Val.rfl{}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.rfl{}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.ctor{+k9, Fl.Val.opq{}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.opq{}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.ctor{+k9, Fl.Val.tup{+q8, +x8, +y8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.tup{q8, x8, y8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.ctor{+k9, Fl.Val.ctor{+k8, +ws8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.ctor{k8, ws8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.ctor{+k9, Fl.Val.nat{+n8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.nat{n8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.ctor{+k9, Fl.Val.u32{+u8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.u32{u8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.ctor{+k9, Fl.Val.word{+n8, +w8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.word{n8, w8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.ctor{+k9, Fl.Val.odd{+k8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.odd{k8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.ctor{+k9, Fl.Val.fun{+f8, +ws8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.fun{f8, ws8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.ctor{+k9, Fl.Val.exp{+f8, +ws8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k9, Fl.Val.exp{f8, ws8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.nat{+n9} +o1 n1 h1: On.nat.at(c, p, js, cs, m, n, n9, o1, n1, h1)
    case Fl.Val.u32{U32{+u9}} +o1 n1 h1: On.u32.at(c, p, js, cs, m, n, u9, o1, n1, h1)
    case Fl.Val.word{+n9, +w9} +o1 n1 h1: On.word.at(c, p, js, cs, m, n, n9, w9, o1, n1, h1)
    case Fl.Val.odd{+k9} +o1 _ h1: On.odd.at(c, p, js, cs, m, n, k9, o1, h1)
    case Fl.Val.fun{+k9, Fl.Val.nil{}} +o1 _ h1: On.fun.at(c, p, js, cs, m, n, k9, o1, h1)
    case Fl.Val.fun{+k9, Fl.Val.con{+d1, +d2}} +o1 _ h1: On.fun.cell.at(c, p, js, cs, m, n, k9, d1, d2, o1, h1)
    case Fl.Val.fun{+k9, Fl.Val.lab{+k8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.lab{k8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.fun{+k9, Fl.Val.rfl{}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.rfl{}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.fun{+k9, Fl.Val.opq{}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.opq{}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.fun{+k9, Fl.Val.tup{+q8, +x8, +y8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.tup{q8, x8, y8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.fun{+k9, Fl.Val.ctor{+k8, +ws8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.ctor{k8, ws8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.fun{+k9, Fl.Val.nat{+n8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.nat{n8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.fun{+k9, Fl.Val.u32{+u8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.u32{u8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.fun{+k9, Fl.Val.word{+n8, +w8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.word{n8, w8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.fun{+k9, Fl.Val.odd{+k8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.odd{k8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.fun{+k9, Fl.Val.fun{+f8, +ws8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.fun{f8, ws8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.fun{+k9, Fl.Val.exp{+f8, +ws8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{k9, Fl.Val.exp{f8, ws8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.nil{}} +o1 _ h1: On.exp.at(c, p, js, cs, m, n, k9, o1, h1)
    case Fl.Val.exp{+k9, Fl.Val.con{+d1, +d2}} +o1 _ h1: On.exp.cell.at(c, p, js, cs, m, n, k9, d1, d2, o1, h1)
    case Fl.Val.exp{+k9, Fl.Val.lab{+k8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.lab{k8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.rfl{}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.rfl{}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.opq{}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.opq{}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.tup{+q8, +x8, +y8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.tup{q8, x8, y8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.ctor{+k8, +ws8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.ctor{k8, ws8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.nat{+n8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.nat{n8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.u32{+u8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.u32{u8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.word{+n8, +w8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.word{n8, w8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.odd{+k8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.odd{k8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.fun{+f8, +ws8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.fun{f8, ws8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.exp{+k9, Fl.Val.exp{+f8, +ws8}} _ _ Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{k9, Fl.Val.exp{f8, ws8}}}}, js}, R.len(cs), m, n)), no)
    case Fl.Val.nil{} +o1 n1 h1: On.nil.at(c, p, js, cs, m, n, o1, n1, h1)
    case Fl.Val.con{+a9, Fl.Val.nil{}} +o1 n1 Tuple{Tuple{+g1, +h1}, +f1}:
      new(a9, c, p, js, cs, m, n, one.ok(c, 1n+p, a9, js, cs, m, n, one.term(a9, g1), one.good(a9, g1), o1), n1, ((one.good(a9, g1), h1), f1))
    case Fl.Val.con{+a9, Fl.Val.lab{+k8}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.lab{k8}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.rfl{}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.rfl{}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.opq{}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.opq{}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.tup{+q8, +x8, +y8}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.tup{q8, x8, y8}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.ctor{+k8, +ws8}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.ctor{k8, ws8}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.nat{+n8}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.nat{n8}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.u32{+u8}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.u32{u8}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.word{+n8, +w8}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.word{n8, w8}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.odd{+k8}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.odd{k8}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.fun{+f8, +ws8}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.fun{f8, ws8}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.exp{+f8, +ws8}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.exp{f8, ws8}}, o1, n1, {==}, h1)
    case Fl.Val.con{+a9, Fl.Val.con{+d1, +d2}} +o1 n1 h1: Cl.cell.at(c, p, js, cs, m, n, Fl.Val.con{a9, Fl.Val.con{d1, d2}}, o1, n1, {==}, h1)

# All items
# ---------

def cost.no(+c: T.Ctx, +q: Nat, +it: I.It, +js: I.Its(), +l: Nat, +n: Nat, +few: Gc.Le(q, 1n), h: T.Num(c, q, Con{it, js}, l, n)) -> Empty:
  (_, (_, +st)) = h
  K.ff(Empty, L.lin([Ns.Names.count(T.C.ns(c)), q, T.It.cost(it), T.Cost(js), Nat.mul(5n, n)], L.C{1n}, L.C{0n}, [L.F{L.P{L.P{L.V{2n}, L.V{3n}}, L.P{L.V{4n}, L.P{L.C{4n}, L.V{0n}}}}, L.V{1n}}, L.F{L.V{1n}, L.C{1n}}], (st, (few, Unit{})), {==}))

def nums(+c: T.Ctx, +q: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, ok: T.Ok(c, q, js, cs, m, n)) -> T.Num(c, q, js, R.len(cs), n):
  On.nums(c, q, js, cs, m, n, ok)

# FACT: the run of the writer from each state
def go(pp: Nat, +c: T.Ctx, q: Nat, js: I.Its(), +le: Gc.Le(q, pp), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +ok: T.Ok(c, q, js, cs, m, n)) -> T.Res(c, T.Run(c, q, js, R.len(cs), m, n)):
  match pp q js le ok:
    case _ +q0 Nil{} _ +o1:
      T.finish.of(q0, c, cs, m, n, o1)
    case _ 0n Con{+it, +js1} _ +o1:
      Empty.absurd(T.Res(c, T.Run(c, 0n, Con{it, js1}, R.len(cs), m, n)), cost.no(c, 0n, it, js1, R.len(cs), n, {==}, nums(c, 0n, Con{it, js1}, cs, m, n, o1)))
    case 0n 1n+(+p) Con{+it, +js1} no _:
      K.ff(T.Res(c, T.Run(c, 1n+p, Con{it, js1}, R.len(cs), m, n)), no)
    case 1n+(+d) 1n+(+p) Con{I.It.new{S.Entry.val{+x}}, +js1} +l1 +o1:
      new(x, c, p, js1, cs, m, n, o1, +q1 => +l2 => +js2 => +cs2 => +m2 => +n2 => +o2 => go(d, c, q1, js2, K.le.trans(q1, p, d, l2, l1), cs2, m2, n2, o2), On.item(c, 1n+p, I.It.new{S.Entry.val{x}}, js1, cs, m, n, o1))
    case 1n+(+d) 1n+(+p) Con{I.It.new{S.Entry.hole{}}, +js1} +l1 +o1:
      On.hole(c, p, js1, cs, m, n, o1, +q1 => +l2 => +js2 => +cs2 => +m2 => +n2 => +o2 => go(d, c, q1, js2, K.le.trans(q1, p, d, l2, l1), cs2, m2, n2, o2))
    case 1n+(+d) 1n+(+p) Con{I.It.new{S.Entry.child{+i}}, +js1} +l1 +o1:
      On.child(c, p, js1, cs, m, n, i, o1, +q1 => +l2 => +js2 => +cs2 => +m2 => +n2 => +o2 => go(d, c, q1, js2, K.le.trans(q1, p, d, l2, l1), cs2, m2, n2, o2))
    case 1n+(+d) 1n+(+p) Con{I.It.new{S.Entry.offer{+t, +k}}, +js1} +l1 +o1:
      On.offer(c, p, js1, cs, m, n, t, k, o1, +q1 => +l2 => +js2 => +cs2 => +m2 => +n2 => +o2 => go(d, c, q1, js2, K.le.trans(q1, p, d, l2, l1), cs2, m2, n2, o2))
    case 1n+(+d) 1n+0n Con{I.It.old{+x}, +js1} _ +o1:
      Empty.absurd(T.Res(c, T.Run(c, 1n, Con{I.It.old{x}, js1}, R.len(cs), m, n)), cost.no(c, 1n, I.It.old{x}, js1, R.len(cs), n, {==}, nums(c, 1n, Con{I.It.old{x}, js1}, cs, m, n, o1)))
    case 1n+(+d) 2n+(+p) Con{I.It.old{+x}, +js1} +l1 +o1:
      Ow.at(c, p, 1n+p, L.le.up(1n, p), js1, cs, m, n, x, o1, +q1 => +l2 => +js2 => +cs2 => +m2 => +n2 => +o2 => go(d, c, q1, js2, K.le.trans(q1, 1n+p, d, l2, l1), cs2, m2, n2, o2), On.item(c, 2n+p, I.It.old{x}, js1, cs, m, n, o1))

# The start
# ---------

def Items(es: List<&2, S.Entry>) -> I.Its():
  match es:
    case Nil{}: Nil{}
    case Con{e, rest}: Con{I.It.new{e}, Items(rest)}

def cnt.items(es: List<&2, S.Entry>) -> {I.Cnt(Items(es)) == S.Count(es) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, n => 1n+n, I.Cnt(Items(rest)), S.Count(rest), cnt.items(rest))

def words.items(es: List<&2, S.Entry>) -> {T.Words(Items(es)) == S.Count(es) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, n => 1n+n, T.Words(Items(rest)), S.Count(rest), words.items(rest))

def Fours(es: List<&2, S.Entry>) -> Nat:
  match es:
    case Nil{}: 0n
    case Con{_, rest}: 4n+Fours(rest)

def cost.items(es: List<&2, S.Entry>) -> {T.Cost(Items(es)) == Fours(es) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, n => 4n+n, T.Cost(Items(rest)), Fours(rest), cost.items(rest))

def fours.le(es: List<&2, S.Entry>, +n: Nat) -> Gc.Le(Nat.add(Fours(es), Nat.mul(5n, n)), Nat.mul(5n, Nat.add(S.Count(es), n))):
  match es:
    case Nil{}: K.le.refl(Nat.mul(5n, n))
    case Con{_, +rest}:
      +x = Nat.add(S.Count(rest), n)
      +ih = {fours.le(rest, n) : Gc.Le(Nat.add(Fours(rest), Nat.mul(5n, n)), Nat.mul(5n, x))}
      +e = {Li.lineq([x], Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.mul{5n, Li.Ex.v{0n}}}, {==}) : {Nat.mul(5n, 1n+x) == 5n+Nat.mul(5n, x) : Nat}}
      %Equal.sym(Nat, Nat.mul(5n, 1n+x), 5n+Nat.mul(5n, x), e) : Gc.Le(4n+Nat.add(Fours(rest), Nat.mul(5n, n)), _)
      K.le.succ(Nat.add(Fours(rest), Nat.mul(5n, n)), Nat.mul(5n, x), ih)

def need.items(es: List<&2, S.Entry>) -> {T.Need(Items(es)) == S.Entries.words(es) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{S.Entry.val{+x}, +rest}: Equal.cong(Nat, Nat, n => Nat.add(S.Val.words(S.Val.sent(x), False{}), n), T.Need(Items(rest)), S.Entries.words(rest), need.items(rest))
    case Con{S.Entry.hole{}, +rest}: Equal.cong(Nat, Nat, n => 1n+n, T.Need(Items(rest)), S.Entries.words(rest), need.items(rest))
    case Con{S.Entry.child{_}, +rest}: Equal.cong(Nat, Nat, n => 1n+n, T.Need(Items(rest)), S.Entries.words(rest), need.items(rest))
    case Con{S.Entry.offer{_, _}, +rest}: Equal.cong(Nat, Nat, n => 1n+n, T.Need(Items(rest)), S.Entries.words(rest), need.items(rest))

def mean.items(es: List<&2, S.Entry>, +bn: B.Names, +kids: B.Vals(), +g: Me.Got()) -> {T.Mean(Items(es), bn, kids, g) == S.Entries.read(es, bn, kids, g) : Me.Got()}:
  match es:
    case Nil{}: {==}
    case Con{S.Entry.val{+x}, +rest}: mean.items(rest, bn, kids, S.Item.push(B.Item.val{S.Val.sent(x)}, g))
    case Con{S.Entry.hole{}, +rest}: mean.items(rest, bn, kids, S.Item.push(B.Item.hole{}, g))
    case Con{S.Entry.child{+i}, +rest}: mean.items(rest, bn, kids, S.Word.push(bn, kids, i, Bl.Tag.child(), g))
    case Con{S.Entry.offer{+t, +n}, +rest}: mean.items(rest, bn, kids, S.Word.push(bn, kids, t, S.Offer.high(n), g))

def Ks() -> Data:
  List<&2, Nm.Name()>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Goes(u: Bool, +es: List<&2, S.Entry>, +ks: Ks(), +m: I.Mem(), +new: Spots(), +old: Spots(), +s: Nat) -> Data:
  I.Cond(u, S.Entries.go(es, ks, m, new, old, s))

def go.here(u: Bool, e: S.Entry, +rest: List<&2, S.Entry>, +ks: Ks(), +m: I.Mem(), +new: Spots(), +old: Spots(), +t: Nat, h: Goes(u, Con{e, rest}, ks, m, new, old, 2n+t)) -> I.Cond(u, I.It.go(I.It.new{e}, ks, m, new, old, Nt.Mem.get(m, t))):
  match u e h:
    case False{} _ _: Unit{}
    case True{} S.Entry.val{_} Tuple{a, _}: a
    case True{} S.Entry.hole{} _: Unit{}
    case True{} S.Entry.child{_} _: Unit{}
    case True{} S.Entry.offer{_, _} _: Unit{}

def go.rest(u: Bool, e: S.Entry, +rest: List<&2, S.Entry>, +ks: Ks(), +m: I.Mem(), +new: Spots(), +old: Spots(), +t: Nat, h: Goes(u, Con{e, rest}, ks, m, new, old, 2n+t)) -> Goes(u, rest, ks, m, new, old, t):
  match u e h:
    case False{} _ _: Unit{}
    case True{} S.Entry.val{_} Tuple{_, d}: d
    case True{} S.Entry.hole{} d: d
    case True{} S.Entry.child{_} d: d
    case True{} S.Entry.offer{_, _} d: d

def at.items(es: List<&2, S.Entry>, +u: Bool, +ks: Ks(), +m: I.Mem(), +new: Spots(), +old: Spots(), +z: Nat, h: S.Entries.at(es, m, new, old, z, Nat.add(Nat.double(S.Count(es)), z)), +g: Goes(u, es, ks, m, new, old, Nat.add(Nat.double(S.Count(es)), z))) ->
  I.At(Items(es), u, ks, m, new, old, z):
  match es h g:
    case Nil{} _ _: Unit{}
    case Con{+e, +rest} Tuple{a, d} +g1:
      +t = Nat.add(Nat.double(S.Count(rest)), z)
      +c = {Equal.sym(Nat, I.Cnt(Items(rest)), S.Count(rest), cnt.items(rest)) : {S.Count(rest) == I.Cnt(Items(rest)) : Nat}}
      ((%c : Gc.And(I.It.at(I.It.new{e}, m, new, old, Nt.Mem.get(m, Nat.add(Nat.double(_), z)), Nt.Mem.get(m, 1n+Nat.add(Nat.double(_), z))), I.Cond(u, I.It.go(I.It.new{e}, ks, m, new, old, Nt.Mem.get(m, Nat.add(Nat.double(_), z)))));
        (a, go.here(u, e, rest, ks, m, new, old, t, g1))), at.items(rest, u, ks, m, new, old, z, d, go.rest(u, e, rest, ks, m, new, old, t, g1)))

def Mid(+k: Nat, +a: Nat, +z: Nat) -> Nat:
  Nat.add(Nat.double(k), Nat.sub(z, a))

def mid.sub(+k: Nat, +a: Nat, +z: Nat, +le: Gc.Le(a, z)) -> {Nat.sub(Nat.add(Nat.double(k), z), a) == Mid(k, a, z) : Nat}:
  +x = Mid(k, a, z)
  +e = {Equal.trans(Nat, Nat.add(a, x), Nat.add(Nat.double(k), Nat.add(a, Nat.sub(z, a))), Nat.add(Nat.double(k), z), K.add.swap(Nat.double(k), a, Nat.sub(z, a)), Equal.cong(Nat, Nat, n => Nat.add(Nat.double(k), n), Nat.add(a, Nat.sub(z, a)), z, K.le.sub(a, z, le))) : {Nat.add(a, x) == Nat.add(Nat.double(k), z) : Nat}}
  %e : {Nat.sub(_, a) == x : Nat}
  K.sub.add(a, x)

def mid.add(+k: Nat, +a: Nat, +z: Nat, +le: Gc.Le(a, z)) -> {Nat.add(Mid(k, a, z), a) == Nat.add(Nat.double(k), z) : Nat}:
  Equal.trans(Nat, Nat.add(Mid(k, a, z), a), Nat.add(Nat.double(k), Nat.add(Nat.sub(z, a), a)), Nat.add(Nat.double(k), z), K.add.assoc(Nat.double(k), Nat.sub(z, a), a), Equal.cong(Nat, Nat, n => Nat.add(Nat.double(k), n), Nat.add(Nat.sub(z, a), a), z, I.sub.up(a, z, le)))

def free.of(+k: Nat, +a: Nat, +z: Nat, +new: Spots(), +old: Spots(), +end: Nat, +le: Gc.Le(a, z), h: S.Room(Mid(k, a, z), a, new, old, end)) -> I.Free(a, Nat.add(Nat.double(k), z), new, old, end):
  (four, (+e, (+f1, +f2))) = h
  +s = {Equal.sym(Nat, Nat.sub(Nat.add(Nat.double(k), z), a), Mid(k, a, z), mid.sub(k, a, z, le)) : {Mid(k, a, z) == Nat.sub(Nat.add(Nat.double(k), z), a) : Nat}}
  (four, ((%mid.add(k, a, z, le) : Gc.Le(_, end); e), ((%s : Hp.Spots.apart(new, a, _); f1), (%s : Hp.Spots.apart(old, a, _); f2))))

def cond.items(u: Bool, +es: List<&2, S.Entry>, +k: Nat, h: I.Cond(u, Gc.Le(S.Entries.words(es), k))) -> I.Cond(u, Gc.Le(Nat.add(T.Need(Items(es)), 0n), k)):
  match u h:
    case False{} _: Unit{}
    case True{} +h1:
      %Equal.sym(Nat, T.Need(Items(es)), S.Entries.words(es), need.items(es)) : Gc.Le(Nat.add(_, 0n), k)
      %Equal.sym(Nat, Nat.add(S.Entries.words(es), 0n), S.Entries.words(es), K.add.zero(S.Entries.words(es))) : Gc.Le(_, k)
      h1

def sum.items(+x: Nat, +y: Nat, +w: Nat, +e: Nat, +k: Nat, +h: Gc.Le(Nat.add(x, y), w), +g: Gc.Le(Nat.add(w, e), k)) -> Gc.Le(Nat.add(x, Nat.add(y, e)), k):
  L.lin([x, y, w, e, k], L.P{L.V{0n}, L.P{L.V{1n}, L.V{3n}}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}], (h, (g, Unit{})), {==})

def num.items(+c: T.Ctx, +es: List<&2, S.Entry>, +n: Nat, +k: Nat, +ek: {Nat.add(S.Count(es), n) == T.C.k(c) : Nat}, +steps: Gc.Le(S.Steps(Nat.add(S.Count(es), n), T.C.ns(c)), k), +few: I.Cond(T.C.u(c), Gc.Le(S.Entries.words(es), T.C.k(c)))) -> T.Num(c, k, Items(es), 0n, n):
  ((%ek : {Nat.add(T.Words(Items(es)), Nat.add(n, 0n)) == _ : Nat}; %Equal.sym(Nat, T.Words(Items(es)), S.Count(es), words.items(es)) : {Nat.add(_, Nat.add(n, 0n)) == Nat.add(S.Count(es), n) : Nat};
      Equal.cong(Nat, Nat, x => Nat.add(S.Count(es), x), Nat.add(n, 0n), n, K.add.zero(n))),
    (cond.items(T.C.u(c), es, T.C.k(c), few),
      (%Equal.sym(Nat, T.Cost(Items(es)), Fours(es), cost.items(es)) : Gc.Le(Nat.add(_, T.Last(c, n)), k);
        sum.items(Fours(es), Nat.mul(5n, n), Nat.mul(5n, Nat.add(S.Count(es), n)), Nat.add(4n, Ns.Names.count(T.C.ns(c))), k, fours.le(es, n), steps))))

def start(+c: T.Ctx, +es: List<&2, S.Entry>, +n: Nat, +k: Nat, +ek: {Nat.add(S.Count(es), n) == T.C.k(c) : Nat}, +ei: {S.Entries.read(es, T.C.bn(c), T.C.kids(c), Me.Start()) == T.C.i(c) : Me.Got()},
  +at: S.Entries.at(es, T.C.m0(c), T.C.new(c), T.C.old(c), T.C.z(c), Nat.add(Nat.double(S.Count(es)), T.C.z(c))), +go1: Goes(T.C.u(c), es, T.C.ks(c), T.C.m0(c), T.C.new(c), T.C.old(c), Nat.add(Nat.double(S.Count(es)), T.C.z(c))), +steps: Gc.Le(S.Steps(Nat.add(S.Count(es), n), T.C.ns(c)), k), +few: I.Cond(T.C.u(c), Gc.Le(S.Entries.words(es), T.C.k(c)))) ->
  T.Ok(c, k, Items(es), Nil{}, T.C.m0(c), n):
  ((at.items(es, T.C.u(c), T.C.ks(c), T.C.m0(c), T.C.new(c), T.C.old(c), T.C.z(c), at, go1), ({==}, (Unit{}, ({==}, Ah.keeps.refl(T.C.m0(c), T.C.new(c), T.C.old(c)))))),
    (num.items(c, es, n, k, ek, steps, few), Equal.trans(Me.Got(), T.Mean(Items(es), T.C.bn(c), T.C.kids(c), Me.Start()), S.Entries.read(es, T.C.bn(c), T.C.kids(c), Me.Start()), T.C.i(c), mean.items(es, T.C.bn(c), T.C.kids(c), Me.Start()), ei)))

# all at once
def every(+fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +es: List<&2, S.Entry>, +n: Nat, +a: Nat, +z: Nat, +at: S.Entries.at(es, m, new, old, z, Nat.add(Nat.double(S.Count(es)), z)), +low: Gc.Le(Nat.add(Nat.add(S.Count(es), n), a), z), +room: S.Room(Mid(Nat.add(S.Count(es), n), a, z), a, new, old, Gc.Regs.end(r)), +k: Nat, +steps: Gc.Le(S.Steps(Nat.add(S.Count(es), n), ns), k), +u: Bool, +go1: Goes(u, es, Ns.Names.keys(ns), m, new, old, Nat.add(Nat.double(S.Count(es)), z)), +few: I.Cond(u, Gc.Le(S.Entries.words(es), Nat.add(S.Count(es), n)))) ->
  Gc.And(Gc.And(S.Wrote(S.Entries.item(es, Ns.Names.of(ns, us), kids), Ns.Names.of(ns, us), kids, m, new, old, r, g, a, Nat.add(S.Count(es), n), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)), I.Cond(u, S.Gives(Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)))), T.Rowed(Ns.Names.of(ns, us), kids, S.Entries.read(es, Ns.Names.of(ns, us), kids, Me.Start()), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs))):
  +c = {T.Ctx{fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, a, z, Nat.add(S.Count(es), n), low, free.of(Nat.add(S.Count(es), n), a, z, new, old, Gc.Regs.end(r), K.le.trans(a, Nat.add(Nat.add(S.Count(es), n), a), z, L.le.up(Nat.add(S.Count(es), n), a), low), room), S.Entries.read(es, Ns.Names.of(ns, us), kids, Me.Start()), u} : T.Ctx}
  %cnt.items(es) : Gc.And(Gc.And(S.Wrote(S.Entries.item(es, Ns.Names.of(ns, us), kids), Ns.Names.of(ns, us), kids, m, new, old, r, g, a, Nat.add(S.Count(es), n), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(_), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)), I.Cond(u, S.Gives(Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(_), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)))), T.Rowed(Ns.Names.of(ns, us), kids, S.Entries.read(es, Ns.Names.of(ns, us), kids, Me.Start()), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(_), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)))
  go(k, c, k, Items(es), K.le.refl(k), Nil{}, m, n, start(c, es, n, k, {==}, {==}, at, go1, steps, few))

# both laws at once
def all(+fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +es: List<&2, S.Entry>, +n: Nat, +a: Nat, +z: Nat, +at: S.Entries.at(es, m, new, old, z, Nat.add(Nat.double(S.Count(es)), z)), +low: Gc.Le(Nat.add(Nat.add(S.Count(es), n), a), z), +room: S.Room(Mid(Nat.add(S.Count(es), n), a, z), a, new, old, Gc.Regs.end(r)), +k: Nat, +steps: Gc.Le(S.Steps(Nat.add(S.Count(es), n), ns), k), +u: Bool, +go1: Goes(u, es, Ns.Names.keys(ns), m, new, old, Nat.add(Nat.double(S.Count(es)), z)), +few: I.Cond(u, Gc.Le(S.Entries.words(es), Nat.add(S.Count(es), n)))) ->
  Gc.And(S.Wrote(S.Entries.item(es, Ns.Names.of(ns, us), kids), Ns.Names.of(ns, us), kids, m, new, old, r, g, a, Nat.add(S.Count(es), n), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)), I.Cond(u, S.Gives(Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)))):
  L.fst(Gc.And(S.Wrote(S.Entries.item(es, Ns.Names.of(ns, us), kids), Ns.Names.of(ns, us), kids, m, new, old, r, g, a, Nat.add(S.Count(es), n), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)), I.Cond(u, S.Gives(Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)))), T.Rowed(Ns.Names.of(ns, us), kids, S.Entries.read(es, Ns.Names.of(ns, us), kids, Me.Start()), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)), every(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, es, n, a, z, at, low, room, k, steps, u, go1, few))

def Lw.block.write(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, es, n, a, z, at, low, room, k, steps):
  L.fst(S.Wrote(S.Entries.item(es, Ns.Names.of(ns, us), kids), Ns.Names.of(ns, us), kids, m, new, old, r, g, a, Nat.add(S.Count(es), n), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)), Unit, all(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, es, n, a, z, at, low, room, k, steps, False{}, Unit{}, Unit{}))

def Lw.block.writes(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, es, n, a, z, at, low, room, k, steps, go1, few):
  L.snd(S.Wrote(S.Entries.item(es, Ns.Names.of(ns, us), kids), Ns.Names.of(ns, us), kids, m, new, old, r, g, a, Nat.add(S.Count(es), n), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)), S.Gives(Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)), all(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, es, n, a, z, at, low, room, k, steps, True{}, go1, few))
