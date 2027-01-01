# roles: the runs of the writer of a block at a value with a cell
# ===============================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_items.bend as I
import ./block_put.bend as Pu
import ./block_step.bend as St
import ./block_leaf.bend as Lf
import ./block_state.bend as T

def ex.nil() -> {Some{Nil{}} == Some{Nil{}} : Maybe<&2, List<&2, Nt.Wd>>}:
  {==}

def ex.con(-e: Maybe<&2, Nt.Wd>, -es: Maybe<&2, List<&2, Nt.Wd>>, -w: Nt.Wd, -ws: List<&2, Nt.Wd>, a: {e == Some{w} : Maybe<&2, Nt.Wd>}, h: {es == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) -> {Nt.Wds.cons(e, es) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e, Some{w}, a) : {Nt.Wds.cons(_, es) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, es, Some{ws}, h) : {Nt.Wds.cons(Some{w}, _) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

# the other functions
# -------------------

def push.of(ns: Nm.Names, +b: Nat, +o: Nt.Ins, +fs: List<&2, Nt.Fun>, h: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.push(b)}) == Some{Bl.Fun.push(b)} : Maybe<&2, Nt.Fun>}:
  match ns h:
    case Nm.Names{_, _, _, _} Tuple{_, Tuple{e, _}}: e

def last.of(ns: Nm.Names, +b: Nat, +o: Nt.Ins, +fs: List<&2, Nt.Fun>, h: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.last(b)}) == Some{Bl.Fun.last(b)} : Maybe<&2, Nt.Fun>}:
  match ns h:
    case Nm.Names{_, _, _, _} Tuple{_, Tuple{_, Tuple{e, _}}}: e

def push.here(+c: T.Ctx) -> {Nt.Fun.find(T.C.fs(c), Nt.Fn.rt{Bl.Code.push(T.C.b(c))}) == Some{Bl.Fun.push(T.C.b(c))} : Maybe<&2, Nt.Fun>}:
  push.of(T.C.ns(c), T.C.b(c), T.C.o(c), T.C.fs(c), T.C.linked(c))

def last.here(+c: T.Ctx) -> {Nt.Fun.find(T.C.fs(c), Nt.Fn.rt{Bl.Code.last(T.C.b(c))}) == Some{Bl.Fun.last(T.C.b(c))} : Maybe<&2, Nt.Fun>}:
  last.of(T.C.ns(c), T.C.b(c), T.C.o(c), T.C.fs(c), T.C.linked(c))

def low(+c: T.Ctx, +n: Nat, h: Gc.Le(n, T.C.end(c))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.below(n, T.C.end(c), T.cap.is(c), h)

# a store at a place of the memory
def store(+c: T.Ctx, +m: I.Mem(), +p: Nat, +v: Nt.Wd, +two: Gc.Le(2n, p), +lt: Gc.Le(1n+p, T.C.end(c))) -> {Nt.State.store(Hp.State.of(m, T.C.r(c), T.C.g(c)), p, v) == Some{Hp.State.of(Nt.Wds.set(m, p, v), T.C.r(c), T.C.g(c))} : Maybe<&2, Nt.State>}:
  O.store(m, T.C.r(c), T.C.g(c), T.C.end(c), p, v, T.pages.is(c), lt, two)

# the run of Fun.push: s: the end of the stack, and i words from p on are still to come
def Push(+c: T.Ctx, +q: Nat, +l: Nat, +s: Nat, +n: Nat, +p: Nat, +i: Nat, +m: I.Mem()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.push(T.C.b(c))}, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{s}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{p}, Nt.Wd.num{i}], Hp.State.of(m, T.C.r(c), T.C.g(c)), T.C.fs(c))

# Before the fields
# -----------------

def L9(+c: T.Ctx, +l: Nat, +t: Nat, +n: Nat, +w: Nt.Wd, +f: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{t}, w, Nt.Wd.num{0n}, Nt.Wd.num{f}]

def size.pair(+e: Bk.Quan, w: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.pair{e}, w) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.word{_, _}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Wd.flat{_, _}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.raw{_}: {==}

def size.con(w: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.con{}, w) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.word{_, _}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Wd.flat{_, _}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.raw{_}: {==}

def size.ctor(+j: Nm.Name(), +f: Nat, w: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.ctor{j, f}, w) == Some{Nt.Wd.num{f}} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.word{_, _}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Wd.flat{_, _}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.raw{_}: {==}

def size.is(+t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +w: Nt.Wd, +n: Nat, -l: Maybe<&2, Nt.Wd>, e: {l == Some{w} : Maybe<&2, Nt.Wd>}, s: {Nt.Op.size.of(t, w) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, f: {Nt.Nat.fits(n) == True{} : Bool}) ->
  {Nt.Exp.op.run(Nt.Op.size{}, l, Some{Nt.Wd.ptr{t, d, a, o}}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, l, Some{w}, e) : {Nt.Exp.op.run(Nt.Op.size{}, _, Some{Nt.Wd.ptr{t, d, a, o}}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}
  O.size(t, d, a, o, w, n, s, f)

def rest.args(+a: Nat, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, -e4: Maybe<&2, Nt.Wd>, -e5: Maybe<&2, Nt.Wd>, h4: {e4 == Some{w4} : Maybe<&2, Nt.Wd>}, h5: {e5 == Some{w5} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(Some{w3}, Nt.Wds.cons(e4, Nt.Wds.cons(e5, Nt.Wds.cons(Some{w6}, Some{Nil{}})))))) == Some{[w1, w2, w3, w4, w5, w6]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e4, Some{w4}, h4) : {Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(Some{w3}, Nt.Wds.cons(_, Nt.Wds.cons(e5, Nt.Wds.cons(Some{w6}, Some{Nil{}})))))) == Some{[w1, w2, w3, w4, w5, w6]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e5, Some{w5}, h5) : {Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(Some{w3}, Nt.Wds.cons(Some{w4}, Nt.Wds.cons(_, Nt.Wds.cons(Some{w6}, Some{Nil{}})))))) == Some{[w1, w2, w3, w4, w5, w6]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def first.pair(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +e: Bk.Quan, +w0: Nt.Wd, +ex: Nat, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}, +e0: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, 0n) == Some{w0} : Maybe<&2, Nt.Wd>}, +el: {Nt.State.exp(Hp.State.of(m, T.C.r(c), T.C.g(c)), Bl.Exp.last(Rt.L(6n), Rt.N(4n), Rt.L(8n)), L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, 2n)) == Some{Nt.Wd.num{ex}} : Maybe<&2, Nt.Wd>}, +le: Gc.Le(ex, n), +fn: {Nt.Nat.fits(Nat.sub(n, ex)) == True{} : Bool}, +fp: {Nt.Nat.fits(p) == True{} : Bool}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Push(c, q, l, 2n+t, Nat.sub(n, ex), p, 2n, Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}:
  Lf.entry(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), q, l, t, n, m, lt, zt, te, Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, Nt.Wd.num{0n}, ew, ef, Push(c, q, l, 2n+t, Nat.sub(n, ex), p, 2n, Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})),
    Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, (Nt.Wd.num{2n}, (size.is(Nt.Cell.pair{e}, d, p, o, w0, 2n, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, 0n), e0, size.pair(e, w0), {==}), (Nt.Wd.num{ex}, (el, Inr{(O.less.no(n, ex, le), (1n+t, (Nt.Wd.num{1n}, (Hp.State.of(Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n}), T.C.r(c), T.C.g(c)), ({==}, ({==}, (store(c, m, 1n+t, Nt.Wd.num{1n}, K.le.trans(2n, T.C.a(c), 1n+t, T.two(c), K.le.trans(T.C.a(c), T.C.z(c), 1n+t, T.a.z(c), K.le.succ(T.C.z(c), t, zt))), te), ([Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{Nat.sub(n, ex)}, Nt.Wd.adr{p}, Nt.Wd.num{2n}], (ex.con(Nt.State.exp(Hp.State.of(Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n}), T.C.r(c), T.C.g(c)), Rt.L(0n), List.append(&2, Nt.Wd, L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, 2n), [Nt.Wd.num{ex}])), Nt.State.exps(Hp.State.of(Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n}), T.C.r(c), T.C.g(c)), [Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.Sub(Rt.L(4n), Rt.L(9n)), Rt.Op1(Nt.Op.adr{}, Rt.L(6n)), Rt.L(8n)], List.append(&2, Nt.Wd, L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, 2n), [Nt.Wd.num{ex}])), Nt.Wd.adr{T.C.a(c)}, [Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{Nat.sub(n, ex)}, Nt.Wd.adr{p}, Nt.Wd.num{2n}], {==}, rest.args(T.C.a(c), Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{Nat.sub(n, ex)}, Nt.Wd.adr{p}, Nt.Wd.num{2n}, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{n}, Nt.Wd.num{ex}), Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, Nt.Wd.none{}), O.sub(n, ex, le, fn), O.adr.ptr(Nt.Cell.pair{e}, d, p, o, Nt.Wd.none{}, fp))), {==})))))))))})))))})})})})})})

def first.pair.no(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +e: Bk.Quan, +w0: Nt.Wd, +ex: Nat, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}, +e0: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, 0n) == Some{w0} : Maybe<&2, Nt.Wd>}, +el: {Nt.State.exp(Hp.State.of(m, T.C.r(c), T.C.g(c)), Bl.Exp.last(Rt.L(6n), Rt.N(4n), Rt.L(8n)), L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, 2n)) == Some{Nt.Wd.num{ex}} : Maybe<&2, Nt.Wd>}, +less: Gc.Le(1n+n, ex)) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}:
  Lf.entry(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), q, l, t, n, m, lt, zt, te, Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))},
    Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, (Nt.Wd.num{2n}, (size.is(Nt.Cell.pair{e}, d, p, o, w0, 2n, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.pair{e}, d, p, o}, 0n), e0, size.pair(e, w0), {==}), (Nt.Wd.num{ex}, (el, Inl{(O.less.yes(n, ex, less), (Nt.Wd.none{}, ({==}, {==})))})))))})})})})})})

def first.con(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +w0: Nt.Wd, +ex: Nat, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.con{}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}, +e0: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, 0n) == Some{w0} : Maybe<&2, Nt.Wd>}, +el: {Nt.State.exp(Hp.State.of(m, T.C.r(c), T.C.g(c)), Bl.Exp.last(Rt.L(6n), Rt.N(4n), Rt.L(8n)), L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, 2n)) == Some{Nt.Wd.num{ex}} : Maybe<&2, Nt.Wd>}, +le: Gc.Le(ex, n), +fn: {Nt.Nat.fits(Nat.sub(n, ex)) == True{} : Bool}, +fp: {Nt.Nat.fits(p) == True{} : Bool}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Push(c, q, l, 2n+t, Nat.sub(n, ex), p, 2n, Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}:
  Lf.entry(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), q, l, t, n, m, lt, zt, te, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, Nt.Wd.num{0n}, ew, ef, Push(c, q, l, 2n+t, Nat.sub(n, ex), p, 2n, Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})),
    Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, (Nt.Wd.num{2n}, (size.is(Nt.Cell.con{}, d, p, o, w0, 2n, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, 0n), e0, size.con(w0), {==}), (Nt.Wd.num{ex}, (el, Inr{(O.less.no(n, ex, le), (1n+t, (Nt.Wd.num{1n}, (Hp.State.of(Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n}), T.C.r(c), T.C.g(c)), ({==}, ({==}, (store(c, m, 1n+t, Nt.Wd.num{1n}, K.le.trans(2n, T.C.a(c), 1n+t, T.two(c), K.le.trans(T.C.a(c), T.C.z(c), 1n+t, T.a.z(c), K.le.succ(T.C.z(c), t, zt))), te), ([Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{Nat.sub(n, ex)}, Nt.Wd.adr{p}, Nt.Wd.num{2n}], (ex.con(Nt.State.exp(Hp.State.of(Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n}), T.C.r(c), T.C.g(c)), Rt.L(0n), List.append(&2, Nt.Wd, L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, 2n), [Nt.Wd.num{ex}])), Nt.State.exps(Hp.State.of(Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n}), T.C.r(c), T.C.g(c)), [Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.Sub(Rt.L(4n), Rt.L(9n)), Rt.Op1(Nt.Op.adr{}, Rt.L(6n)), Rt.L(8n)], List.append(&2, Nt.Wd, L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, 2n), [Nt.Wd.num{ex}])), Nt.Wd.adr{T.C.a(c)}, [Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{Nat.sub(n, ex)}, Nt.Wd.adr{p}, Nt.Wd.num{2n}], {==}, rest.args(T.C.a(c), Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{Nat.sub(n, ex)}, Nt.Wd.adr{p}, Nt.Wd.num{2n}, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{n}, Nt.Wd.num{ex}), Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, Nt.Wd.none{}), O.sub(n, ex, le, fn), O.adr.ptr(Nt.Cell.con{}, d, p, o, Nt.Wd.none{}, fp))), {==})))))))))})))))})})})})})})

def first.con.no(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +w0: Nt.Wd, +ex: Nat, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.con{}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}, +e0: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, 0n) == Some{w0} : Maybe<&2, Nt.Wd>}, +el: {Nt.State.exp(Hp.State.of(m, T.C.r(c), T.C.g(c)), Bl.Exp.last(Rt.L(6n), Rt.N(4n), Rt.L(8n)), L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, 2n)) == Some{Nt.Wd.num{ex}} : Maybe<&2, Nt.Wd>}, +less: Gc.Le(1n+n, ex)) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}:
  Lf.entry(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), q, l, t, n, m, lt, zt, te, Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))},
    Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, (Nt.Wd.num{2n}, (size.is(Nt.Cell.con{}, d, p, o, w0, 2n, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, d, p, o}, 0n), e0, size.con(w0), {==}), (Nt.Wd.num{ex}, (el, Inl{(O.less.yes(n, ex, less), (Nt.Wd.none{}, ({==}, {==})))})))))})})})})})})

def first.ctor(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +j: Nm.Name(), +f: Nat, +ff: {Nt.Nat.fits(f) == True{} : Bool}, +w0: Nt.Wd, +ex: Nat, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}, +e0: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, 0n) == Some{w0} : Maybe<&2, Nt.Wd>}, +el: {Nt.State.exp(Hp.State.of(m, T.C.r(c), T.C.g(c)), Bl.Exp.last(Rt.L(6n), Rt.N(4n), Rt.L(8n)), L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, f)) == Some{Nt.Wd.num{ex}} : Maybe<&2, Nt.Wd>}, +le: Gc.Le(ex, n), +fn: {Nt.Nat.fits(Nat.sub(n, ex)) == True{} : Bool}, +fp: {Nt.Nat.fits(p) == True{} : Bool}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Push(c, q, l, 2n+t, Nat.sub(n, ex), p, f, Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}:
  Lf.entry(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), q, l, t, n, m, lt, zt, te, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, Nt.Wd.num{0n}, ew, ef, Push(c, q, l, 2n+t, Nat.sub(n, ex), p, f, Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})),
    Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, (Nt.Wd.num{f}, (size.is(Nt.Cell.ctor{j, f}, d, p, o, w0, f, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, 0n), e0, size.ctor(j, f, w0), ff), (Nt.Wd.num{ex}, (el, Inr{(O.less.no(n, ex, le), (1n+t, (Nt.Wd.num{1n}, (Hp.State.of(Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n}), T.C.r(c), T.C.g(c)), ({==}, ({==}, (store(c, m, 1n+t, Nt.Wd.num{1n}, K.le.trans(2n, T.C.a(c), 1n+t, T.two(c), K.le.trans(T.C.a(c), T.C.z(c), 1n+t, T.a.z(c), K.le.succ(T.C.z(c), t, zt))), te), ([Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{Nat.sub(n, ex)}, Nt.Wd.adr{p}, Nt.Wd.num{f}], (ex.con(Nt.State.exp(Hp.State.of(Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n}), T.C.r(c), T.C.g(c)), Rt.L(0n), List.append(&2, Nt.Wd, L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, f), [Nt.Wd.num{ex}])), Nt.State.exps(Hp.State.of(Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n}), T.C.r(c), T.C.g(c)), [Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.Sub(Rt.L(4n), Rt.L(9n)), Rt.Op1(Nt.Op.adr{}, Rt.L(6n)), Rt.L(8n)], List.append(&2, Nt.Wd, L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, f), [Nt.Wd.num{ex}])), Nt.Wd.adr{T.C.a(c)}, [Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{Nat.sub(n, ex)}, Nt.Wd.adr{p}, Nt.Wd.num{f}], {==}, rest.args(T.C.a(c), Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+t}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{Nat.sub(n, ex)}, Nt.Wd.adr{p}, Nt.Wd.num{f}, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{n}, Nt.Wd.num{ex}), Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, Nt.Wd.none{}), O.sub(n, ex, le, fn), O.adr.ptr(Nt.Cell.ctor{j, f}, d, p, o, Nt.Wd.none{}, fp))), {==})))))))))})))))})})})})})})

def first.ctor.no(+c: T.Ctx, +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +d: Bool, +p: Nat, +o: Bool, +j: Nm.Name(), +f: Nat, +ff: {Nt.Nat.fits(f) == True{} : Bool}, +w0: Nt.Wd, +ex: Nat, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}, +e0: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, 0n) == Some{w0} : Maybe<&2, Nt.Wd>}, +el: {Nt.State.exp(Hp.State.of(m, T.C.r(c), T.C.g(c)), Bl.Exp.last(Rt.L(6n), Rt.N(4n), Rt.L(8n)), L9(c, l, t, n, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, f)) == Some{Nt.Wd.num{ex}} : Maybe<&2, Nt.Wd>}, +less: Gc.Le(1n+n, ex)) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}:
  Lf.entry(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), q, l, t, n, m, lt, zt, te, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, Nt.Wd.num{0n}, ew, ef, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))},
    Inr{({==}, Inl{({==}, Inr{({==}, Inl{({==}, Inr{({==}, Inr{({==}, (Nt.Wd.num{f}, (size.is(Nt.Cell.ctor{j, f}, d, p, o, w0, f, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, p, o}, 0n), e0, size.ctor(j, f, w0), ff), (Nt.Wd.num{ex}, (el, Inl{(O.less.yes(n, ex, less), (Nt.Wd.none{}, ({==}, {==})))})))))})})})})})})

# The fields
# ----------

def push.end(+c: T.Ctx, +q: Nat, +l: Nat, +s: Nat, +n: Nat, +p: Nat, +m: I.Mem()) -> {Push(c, 1n+q, l, s, n, p, 0n, m) == Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, l, s, n, m) : Nt.Res}:
  Do.fun.run(Bl.Fun.push(T.C.b(c)), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{s}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{p}, Nt.Wd.num{0n}], Hp.State.of(m, T.C.r(c), T.C.g(c)), T.C.fs(c), Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), q, l, s, n, m), push.here(c), {==},
    Inl{({==}, (St.Args(T.C.a(c), l, s, T.C.z(c), n), ({==}, {==})))})

def less.one(+j: Nat, h: {Nt.Nat.fits(j) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+j}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}:
  %Lf.sub.zero(j) : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+j}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.sub(1n+j, 1n, K.le.of_zero(j), (%Equal.sym(Nat, Nat.sub(j, 0n), j, Lf.sub.zero(j)) : {Nt.Nat.fits(_) == True{} : Bool}; h))

def load.plus(+m: I.Mem(), +pages: Nat, +p: Nat, +j: Nat, +v: Nt.Wd, -a: Maybe<&2, Nt.Wd>, h: {a == Some{Nt.Wd.adr{Nat.add(j, p)}} : Maybe<&2, Nt.Wd>}, e: {Nt.Mem.load(m, pages, Nt.Wd.adr{p}, j) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.load.run(m, pages, a, 0n) == Some{v} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{Nt.Wd.adr{Nat.add(j, p)}}, h) : {Nt.Exp.load.run(m, pages, _, 0n) == Some{v} : Maybe<&2, Nt.Wd>}
  e

def push.args(+w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, -e2: Maybe<&2, Nt.Wd>, h2: {e2 == Some{w2} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(e2, Some{[w3, w4, w5, w6]}))) == Some{[w0, w1, w2, w3, w4, w5, w6]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e2, Some{w2}, h2) : {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(_, Some{[w3, w4, w5, w6]}))) == Some{[w0, w1, w2, w3, w4, w5, w6]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

# the field j, which is the word v, goes on the stack
def push.one(+c: T.Ctx, +q: Nat, +l: Nat, +s: Nat, +n: Nat, +p: Nat, +j: Nat, +m: I.Mem(), +v: Nt.Wd, +zs: Gc.Le(T.C.z(c), s), +se: Gc.Le(2n+s, T.C.end(c)), +jp: Gc.Le(1n+Nat.add(j, p), T.C.end(c)), +e: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.adr{p}, j) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Push(c, 1n+q, l, s, n, p, 1n+j, m) == Push(c, q, l, 2n+s, n, p, j, Nt.Wds.set(Nt.Wds.set(m, s, v), 1n+s, Nt.Wd.num{0n})) : Nt.Res}:
  +sw = {K.le.trans(2n, T.C.a(c), s, T.two(c), K.le.trans(T.C.a(c), T.C.z(c), s, T.a.z(c), zs)) : Gc.Le(2n, s)}
  +jl = {K.le.trans(j, 1n+Nat.add(j, p), T.C.end(c), K.le.succ(j, Nat.add(j, p), K.le.add(j, p)), jp) : Gc.Le(j, T.C.end(c))}
  +pl = {K.le.trans(Nat.add(j, p), 1n+Nat.add(j, p), T.C.end(c), L.le.up(1n, Nat.add(j, p)), jp) : Gc.Le(Nat.add(j, p), T.C.end(c))}
  Do.fun.run(Bl.Fun.push(T.C.b(c)), q, [Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{s}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{p}, Nt.Wd.num{1n+j}], Hp.State.of(m, T.C.r(c), T.C.g(c)), T.C.fs(c), Push(c, q, l, 2n+s, n, p, j, Nt.Wds.set(Nt.Wds.set(m, s, v), 1n+s, Nt.Wd.num{0n})), push.here(c), {==},
    Inr{({==}, (Nt.Wd.num{j}, (less.one(j, low(c, j, jl)),
      (s, (v, (Hp.State.of(Nt.Wds.set(m, s, v), T.C.r(c), T.C.g(c)), ({==}, (load.plus(m, Hp.Eng.pages(T.C.g(c)), p, j, v, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{p}, Nt.Wd.num{j}), O.plus(p, j, low(c, Nat.add(j, p), pl)), e), (store(c, m, s, v, sw, K.le.trans(1n+s, 2n+s, T.C.end(c), L.le.up(1n, 1n+s), se)),
        (1n+s, (Nt.Wd.num{0n}, (Hp.State.of(Nt.Wds.set(Nt.Wds.set(m, s, v), 1n+s, Nt.Wd.num{0n}), T.C.r(c), T.C.g(c)), ({==}, ({==}, (store(c, Nt.Wds.set(m, s, v), 1n+s, Nt.Wd.num{0n}, K.le.succ(2n, s, sw), se),
          ([Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+s}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{p}, Nt.Wd.num{j}], (push.args(Nt.Wd.adr{T.C.a(c)}, Nt.Wd.num{Pu.At(l, 0n)}, Nt.Wd.adr{2n+s}, Nt.Wd.adr{T.C.z(c)}, Nt.Wd.num{n}, Nt.Wd.adr{p}, Nt.Wd.num{j},
            Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{s}, Nt.Wd.num{2n}), O.plus(s, 2n, low(c, 2n+s, se))), {==})))))))))))))))))})
