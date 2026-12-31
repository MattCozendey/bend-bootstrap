# roles: the reader of a block at all of its words
# ================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../block.bend as Bl
import ./block_spec.bend as S
import ./block_items.bend as I
import ./read_words.bend as Rw
import ./read_state.bend as St
import ./read_code.bend as Rc
import ./read_step.bend as Sp
import ./read_take.bend as Tk
import ./read_ctor.bend as Ct
import ./read_word.bend as Wo
import ./read_good.bend as Gd
import ../../../Pair/partner.bend as Pa

# The end of the row
# ------------------

def end.run(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +m: I.Mem(), +ei: {i == St.C.e(c) : Nat}, +le: Gc.Le(1n+St.C.s(c), St.C.end(c))) -> {Rc.Run(c, 1n+q, h, i, 1n+St.C.s(c), m) == Nt.Res.ret{Nt.Mem.get(m, St.C.s(c)), Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}:
  Do.fun.run(Bl.Fun.read(St.C.b(c), St.C.o(c)), q, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{1n+St.C.s(c)}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c), Nt.Res.ret{Nt.Mem.get(m, St.C.s(c)), Hp.State.of(m, St.Rg(c, h), St.C.g(c))}, Rc.read.of(St.C.ns(c), St.C.b(c), St.C.o(c), St.C.fs(c), St.C.linked(c)), {==},
    Inl{(O.some(Bool, Nat.is_eq(i, St.C.e(c)), True{}, (%ei : {Nat.is_eq(i, _) == True{} : Bool}; K.eq.refl(i))),
      (Nt.Mem.get(m, St.C.s(c)), (Tk.load.of(c, m, Nt.Exp.op.run(Nt.Op.minus{}, Some{Nt.Wd.adr{1n+St.C.s(c)}}, Some{Nt.Wd.num{1n}}), St.C.s(c), Nt.Mem.get(m, St.C.s(c)),
        Ct.minus.op(St.C.s(c), 1n, Some{Nt.Wd.num{1n}}, {==}, Rc.low(c, St.C.s(c), K.le.trans(St.C.s(c), 1n+St.C.s(c), St.C.end(c), L.le.up(1n, St.C.s(c)), le))), Tk.loads(c, m, St.C.s(c), Nt.Mem.get(m, St.C.s(c)), le, {==})), {==})))})

def cond.yes(u: Bool, -d: Data, h: d) -> I.Cond(u, d):
  match u:
    case True{}: h
    case False{}: Unit{}

def end.of(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +j: Nat, +v: Fl.Val, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ei: {i == St.C.e(c) : Nat}, +ev: {B.Item.val{v} == St.C.x(c) : B.Item}, inv: St.Inv(c, h, m, new, old, Con{B.Item.val{v}, Nil{}}), n: St.Num(c, 1n+q, h, j, 1n)) -> Sp.Res(c, Rc.Run(c, 1n+q, h, i, 1n+St.C.s(c), m)):
  match inv n:
    case Tuple{Tuple{+live, Tuple{+keeps, _}}, Tuple{+rows, Tuple{_, Tuple{_, Tuple{+hv, _}}}}} Tuple{+lo, Tuple{+top, _}}:
      +e = end.run(c, q, h, i, m, ei, L.lin([h, j, St.C.n(c), St.C.hp(c), St.C.s(c), St.C.end(c)], L.P{L.C{1n}, L.V{4n}}, L.V{5n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{3n}, L.V{0n}}, L.F{L.P{L.V{2n}, L.V{4n}}, L.V{5n}}], (top, (lo, (Sp.end.s(c), Unit{}))), {==}))
      ((%ev : Sp.Full.at(c, _, Sp.Top(_, St.C.cs(c), St.C.n(c), St.C.hp(c), St.C.s(c)), Rc.Run(c, 1n+q, h, i, 1n+St.C.s(c), m));
        (Nt.Mem.get(m, St.C.s(c)), (m, (h, (new, (old, (e, ((lo, L.lin([h, j, Nat.add(St.C.n(c), St.C.hp(c))], L.V{0n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}], (top, Unit{}), {==})), (live, (keeps, (Inr{hv}, rows))))))))))),
        cond.yes(St.C.u(c), S.Gives(Rc.Run(c, 1n+q, h, i, 1n+St.C.s(c), m)), (Nt.Mem.get(m, St.C.s(c)), (Hp.State.of(m, St.Rg(c, h), St.C.g(c)), (e, Rw.some(Re.Tree.of(v), m, new, old, Nt.Mem.get(m, St.C.s(c)), hv))))))

def end.call(+c: St.Ctx, +h: Nat, +t: Pa.Offer, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), -d: Data, inv: St.Inv(c, h, m, new, old, Con{B.Item.call{t}, Nil{}})) -> d:
  (_, (_, (_, (_, (e, _))))) = inv
  Empty.absurd(d, e)

# FACT: at the end of the row
def end(st: B.Stack(), +c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +j: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ei: {i == St.C.e(c) : Nat}, mean: Sp.Means(c, Nil{}, Sp.Got(st, Nil{})), inv: St.Inv(c, h, m, new, old, st), n: St.Num(c, 1n+q, h, j, St.Len(st))) -> Sp.Res(c, Rc.Run(c, 1n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match st mean inv n:
    case Con{B.Item.val{+v}, Nil{}} +e1 v1 n1: end.of(c, q, h, i, j, v, m, new, old, ei, Gd.kept.is(B.Item.val{v}, St.C.x(c), e1), v1, n1)
    case Nil{} +e1 _ _: K.none.some(B.Item, Sp.Res(c, Rc.Run(c, 1n+q, h, i, Nat.add(St.Len(Nil{}), St.C.s(c)), m)), St.C.x(c), e1)
    case Con{B.Item.val{+v1}, Con{+i1, +s1}} +e1 _ _: K.none.some(B.Item, Sp.Res(c, Rc.Run(c, 1n+q, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Con{i1, s1}}), St.C.s(c)), m)), St.C.x(c), e1)
    case Con{B.Item.hole{}, Nil{}} +e1 _ _: K.none.some(B.Item, Sp.Res(c, Rc.Run(c, 1n+q, h, i, Nat.add(St.Len(Con{B.Item.hole{}, Nil{}}), St.C.s(c)), m)), St.C.x(c), e1)
    case Con{B.Item.hole{}, Con{+i1, +s1}} +e1 _ _: K.none.some(B.Item, Sp.Res(c, Rc.Run(c, 1n+q, h, i, Nat.add(St.Len(Con{B.Item.hole{}, Con{i1, s1}}), St.C.s(c)), m)), St.C.x(c), e1)
    case Con{B.Item.call{+t1}, Con{+i1, +s1}} +e1 _ _: K.none.some(B.Item, Sp.Res(c, Rc.Run(c, 1n+q, h, i, Nat.add(St.Len(Con{B.Item.call{t1}, Con{i1, s1}}), St.C.s(c)), m)), St.C.x(c), e1)
    case Con{B.Item.call{+t1}, Nil{}} _ v1 _: end.call(c, h, t1, m, new, old, Sp.Res(c, Rc.Run(c, 1n+q, h, i, Nat.add(St.Len(Con{B.Item.call{t1}, Nil{}}), St.C.s(c)), m)), v1)

# All words
# ---------

def few(-d: Data, +k: Nat, +j: Nat, +lt: {Nat.is_lt(k, 8n) == True{} : Bool}, +e: {k == Nat.mul(8n, 1n+j) : Nat}) -> d:
  K.lt.zero(d, Nat.mul(8n, j), (%Equal.trans(Nat, k, Nat.mul(8n, 1n+j), 8n+Nat.mul(8n, j), e, Sp.eight(j)) : {Nat.is_lt(_, 8n) == True{} : Bool}; lt))

def size(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +bs: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Sp.Ok(c, q, h, i, bs, j, st, m, new, old)) -> {By.len(bs) == Nat.mul(8n, j) : Nat}:
  (_, (_, ((_, (_, (_, (e, _)))), _))) = ok
  e

def at.end(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Sp.Ok(c, 1n+q, h, i, Nil{}, 0n, st, m, new, old)) -> Sp.Res(c, Rc.Run(c, 1n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  (inv, (n, ((_, (+ei, _)), mean))) = ok
  end(st, c, q, h, i, 0n, m, new, old, ei, mean, inv, n)

def two(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +bs: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Sp.Ok(c, q, h, i, bs, j, st, m, new, old)) -> Gc.Le(2n, q):
  (_, ((_, (_, +s)), _)) = ok
  L.lin([Nat.mul(16n, j), Nat.double(St.Len(st)), q], L.C{2n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.C{2n}}}, L.V{2n}}], (s, Unit{}), {==})

def step(+c: St.Ctx, +q: Nat, next: Sp.Next(c, 1n+q), +h: Nat, +i: Nat, bs: Sp.Bytes(), j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), e: {By.len(bs) == Nat.mul(8n, j) : Nat}, +ok: Sp.Ok(c, 2n+q, h, i, bs, j, st, m, new, old)) -> Sp.Res(c, Rc.Run(c, 2n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match bs j e ok:
    case Nil{} 0n _ +o1: at.end(c, 1n+q, h, i, st, m, new, old, o1)
    case Con{_, +r} 0n e1 _: K.zero.succ(Sp.Res(c, Rc.Run(c, 2n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), By.len(r), Equal.sym(Nat, 1n+By.len(r), 0n, e1))
    case Nil{} 1n+(+j1) +e1 _: few(Sp.Res(c, Rc.Run(c, 2n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), 0n, j1, {==}, e1)
    case Con{+x0, Nil{}} 1n+(+j1) +e1 _: few(Sp.Res(c, Rc.Run(c, 2n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), 1n, j1, {==}, e1)
    case Con{+x0, Con{+x1, Nil{}}} 1n+(+j1) +e1 _: few(Sp.Res(c, Rc.Run(c, 2n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), 2n, j1, {==}, e1)
    case Con{+x0, Con{+x1, Con{+x2, Nil{}}}} 1n+(+j1) +e1 _: few(Sp.Res(c, Rc.Run(c, 2n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), 3n, j1, {==}, e1)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Nil{}}}}} 1n+(+j1) +e1 _: few(Sp.Res(c, Rc.Run(c, 2n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), 4n, j1, {==}, e1)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}} 1n+(+j1) +e1 _: few(Sp.Res(c, Rc.Run(c, 2n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), 5n, j1, {==}, e1)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}} 1n+(+j1) +e1 _: few(Sp.Res(c, Rc.Run(c, 2n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), 6n, j1, {==}, e1)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}} 1n+(+j1) +e1 _: few(Sp.Res(c, Rc.Run(c, 2n+q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), 7n, j1, {==}, e1)
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Con{+b4, Con{+b5, Con{+b6, Con{+b7, +rest}}}}}}}} 1n+(+j1) _ +o1: Wo.word(c, q, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j1, st, m, new, old, o1, next)

# FACT: the reader, from any word on
def go(k: Nat, +c: St.Ctx, +q: Nat, +le: Gc.Le(q, k), +h: Nat, +i: Nat, +bs: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, q, h, i, bs, j, st, m, new, old)) -> Sp.Res(c, Rc.Run(c, q, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match k q le ok:
    case _ 0n _ +o1: K.ff(Sp.Res(c, Rc.Run(c, 0n, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), two(c, 0n, h, i, bs, j, st, m, new, old, o1))
    case _ 1n _ +o1: K.ff(Sp.Res(c, Rc.Run(c, 1n, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), two(c, 1n, h, i, bs, j, st, m, new, old, o1))
    case 0n 2n+(+p) le1 _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), le1)
    case 1n+(+k1) 2n+(+p) +le1 +o1:
      step(c, p, +q2 => +le2 => +h2 => +i2 => +bs2 => +j2 => +st2 => +m2 => +new2 => +old2 => +ok2 => go(k1, c, q2, K.le.trans(q2, 1n+p, k1, le2, le1), h2, i2, bs2, j2, st2, m2, new2, old2, ok2),
        h, i, bs, j, st, m, new, old, size(c, 2n+p, h, i, bs, j, st, m, new, old, o1), o1)
