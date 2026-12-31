# roles: the runs of the code that reads a block at a constructor
# ==============================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../Pair/body.bend as B
import ../codec.bend as Cd
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_items.bend as I
import ./block_leaf.bend as Lf
import ./read_state.bend as St
import ./read_words.bend as Rw
import ./read_code.bend as Rc
import ./read_take.bend as Tk

# The loop
# --------

# the run of Fun.ctor: k of the f words are in the cell, and fl says whether they are data
def Run(+c: St.Ctx, +h: Nat, +i: Nat, +p: Nat, +j: Nm.Name(), +f: Nat, +q: Nat, +k: Nat, +fl: Nat, +m: I.Mem()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.ctor(St.C.b(c))}, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{p}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.num{fl}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c))

def reg.hp(r: Gc.Regs, +h: Nat) -> {Nt.Wds.get(Gc.Regs.words(Hp.Regs.at(r, h)), 0n) == Some{Nt.Wd.adr{h}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def reg.set(r: Gc.Regs, g: Hp.Eng, +m: I.Mem(), +h: Nat, +x: Nat) -> {Nt.State.set(Hp.State.of(m, Hp.Regs.at(r, h), g), 0n, Nt.Wd.adr{x}) == Hp.State.of(m, Hp.Regs.at(r, x), g) : Nt.State}:
  match r g:
    case Gc.Regs{_, _, _, _, _, _, _, _} Hp.Eng{_, _, _}: {==}

def plus.of(-e: Maybe<&2, Nt.Wd>, +a: Nat, +k: Nat, h: {e == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +ft: {Nt.Nat.fits(Nat.add(k, a)) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.plus{}, e, Some{Nt.Wd.num{k}}) == Some{Nt.Wd.adr{Nat.add(k, a)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e, Some{Nt.Wd.adr{a}}, h) : {Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{k}}) == Some{Nt.Wd.adr{Nat.add(k, a)}} : Maybe<&2, Nt.Wd>}
  O.plus(a, k, ft)

# the flag after the word w
def Flag(+w: Nt.Wd, +fl: Nat) -> Nat:
  Bool.pick(Nat, Nt.Wd.is_data(w), fl, 0n)

def flag.if(b: Bool, +fl: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.num{fl}}, Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{Bool.pick(Nat, b, fl, 0n)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def two.args(+w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, -e6: Maybe<&2, Nt.Wd>, -e7: Maybe<&2, Nt.Wd>, h6: {e6 == Some{w6} : Maybe<&2, Nt.Wd>}, h7: {e7 == Some{w7} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(Some{w3}, Nt.Wds.cons(Some{w4}, Nt.Wds.cons(Some{w5}, Nt.Wds.cons(e6, Nt.Wds.cons(e7, Some{Nil{}})))))))) == Some{[w0, w1, w2, w3, w4, w5, w6, w7]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e6, Some{w6}, h6) : {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(Some{w3}, Nt.Wds.cons(Some{w4}, Nt.Wds.cons(Some{w5}, Nt.Wds.cons(_, Nt.Wds.cons(e7, Some{Nil{}})))))))) == Some{[w0, w1, w2, w3, w4, w5, w6, w7]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e7, Some{w7}, h7) : {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(Some{w3}, Nt.Wds.cons(Some{w4}, Nt.Wds.cons(Some{w5}, Nt.Wds.cons(Some{w6}, Nt.Wds.cons(_, Some{Nil{}})))))))) == Some{[w0, w1, w2, w3, w4, w5, w6, w7]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

# the machine can ask whether w is data
def Tested(+w: Nt.Wd) -> Data:
  {Nt.Test.run(Nt.Test.data{}, w, Nt.Wd.none{}) == Some{Nt.Wd.is_data(w)} : Maybe<&2, Bool>}

def tested(w: Nt.Wd, h: Rw.Shares(w)) -> Tested(w):
  match w h:
    case Nt.Wd.ptr{+x0, +x1, +x2, +x3} _: {==}
    case Nt.Wd.ctor{+x0} _: {==}
    case Nt.Wd.odd{+x0} _: {==}
    case Nt.Wd.lab{+x0} _: {==}
    case Nt.Wd.rfl{} _: {==}
    case Nt.Wd.opq{} _: {==}
    case Nt.Wd.nil{} _: {==}
    case Nt.Wd.nat{+x0} _: {==}
    case Nt.Wd.word{+x0, +x1} _: {==}
    case Nt.Wd.u32{+x0} _: {==}
    case Nt.Wd.fun{+x0} _: {==}
    case Nt.Wd.exp{+x0} _: {==}
    case Nt.Wd.none{} e: K.none.some(Nt.Wd, Tested(Nt.Wd.none{}), Nt.Wd.with_u(Nt.Wd.none{}, False{}), e)
    case Nt.Wd.fwd{+x0} e: K.none.some(Nt.Wd, Tested(Nt.Wd.fwd{x0}), Nt.Wd.with_u(Nt.Wd.fwd{x0}, False{}), e)
    case Nt.Wd.adr{+x0} e: K.none.some(Nt.Wd, Tested(Nt.Wd.adr{x0}), Nt.Wd.with_u(Nt.Wd.adr{x0}, False{}), e)
    case Nt.Wd.num{+x0} e: K.none.some(Nt.Wd, Tested(Nt.Wd.num{x0}), Nt.Wd.with_u(Nt.Wd.num{x0}, False{}), e)
    case Nt.Wd.arr{+x0, +x1, +x2, +x3} _: {==}
    case Nt.Wd.flat{+x0, +x1} e: K.none.some(Nt.Wd, Tested(Nt.Wd.flat{x0, x1}), Nt.Wd.with_u(Nt.Wd.flat{x0, x1}, False{}), e)
    case Nt.Wd.slot{+x0, +x1} e: K.none.some(Nt.Wd, Tested(Nt.Wd.slot{x0, x1}), Nt.Wd.with_u(Nt.Wd.slot{x0, x1}, False{}), e)
    case Nt.Wd.raw{+x0} e: K.none.some(Nt.Wd, Tested(Nt.Wd.raw{x0}), Nt.Wd.with_u(Nt.Wd.raw{x0}, False{}), e)
    case Nt.Wd.hdr{+x0, +x1} e: K.none.some(Nt.Wd, Tested(Nt.Wd.hdr{x0, x1}), Nt.Wd.with_u(Nt.Wd.hdr{x0, x1}, False{}), e)

def Tests(ws: List<&2, Nt.Wd>) -> Data:
  match ws:
    case Nil{}: Unit
    case Con{+w, rest}: Gc.And(Tested(w), Tests(rest))

def flag.op(+w: Nt.Wd, +fl: Nat, +h: Tested(w)) -> {Nt.Exp.if.run(Nt.Test.run(Nt.Test.data{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{fl}}, Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{Flag(w, fl)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.data{}, w, Nt.Wd.none{}), Some{Nt.Wd.is_data(w)}, h) : {Nt.Exp.if.run(_, Some{Nt.Wd.num{fl}}, Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{Flag(w, fl)}} : Maybe<&2, Nt.Wd>}
  flag.if(Nt.Wd.is_data(w), fl)

# one word goes from the stack to the cell
def one(+c: St.Ctx, +h: Nat, +i: Nat, +p: Nat, +j: Nm.Name(), +f: Nat, +q: Nat, +k: Nat, +fl: Nat, +m: I.Mem(), +w: Nt.Wd, +kf: Gc.Le(1n+k, f), +dt: Tested(w), +ew: {Nt.Mem.get(m, Nat.add(k, p)) == w : Nt.Wd}, +pe: Gc.Le(1n+Nat.add(k, p), St.C.end(c)), +he: Gc.Le(1n+Nat.add(k, h), St.C.end(c)), +th: Gc.Le(2n, Nat.add(k, h)), +ke: Gc.Le(1n+k, St.C.end(c))) ->
  {Run(c, h, i, p, j, f, 1n+q, k, fl, m) == Run(c, h, i, p, j, f, q, 1n+k, Flag(w, fl), Nt.Wds.set(m, Nat.add(k, h), w)) : Nt.Res}:
  +m1 = Nt.Wds.set(m, Nat.add(k, h), w)
  +ls = List.append(&2, Nt.Wd, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{p}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.num{fl}], [w])
  Do.fun.run(Bl.Fun.ctor(St.C.b(c)), q, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{p}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}, Nt.Wd.num{f}, Nt.Wd.num{k}, Nt.Wd.num{fl}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c), Run(c, h, i, p, j, f, q, 1n+k, Flag(w, fl), m1), Rc.ctor.of(St.C.ns(c), St.C.b(c), St.C.o(c), St.C.fs(c), St.C.linked(c)), {==},
    Inl{(O.less.yes(k, f, kf), (w, (Tk.load.of(c, m, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{p}}, Some{Nt.Wd.num{k}}), Nat.add(k, p), w, O.plus(p, k, Rc.low(c, Nat.add(k, p), K.le.trans(Nat.add(k, p), 1n+Nat.add(k, p), St.C.end(c), L.le.up(1n, Nat.add(k, p)), pe))), Tk.loads(c, m, Nat.add(k, p), w, pe, ew)),
      (Nat.add(k, h), (w, (Hp.State.of(m1, St.Rg(c, h), St.C.g(c)), (Rc.at.plus(Nt.State.exp(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.L(6n)), ls), Nat.add(k, h), plus.of(Nt.State.exp(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Rt.Reg(Nt.Reg.hp()), ls), h, k, reg.hp(St.C.r(c), h), Rc.low(c, Nat.add(k, h), K.le.trans(Nat.add(k, h), 1n+Nat.add(k, h), St.C.end(c), L.le.up(1n, Nat.add(k, h)), he)))),
        ({==}, (O.store(m, St.Rg(c, h), St.C.g(c), St.C.end(c), Nat.add(k, h), w, Rc.pages.is(c), he, th),
          ([Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{p}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}, Nt.Wd.num{f}, Nt.Wd.num{1n+k}, Nt.Wd.num{Flag(w, fl)}], (two.args(Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{p}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}, Nt.Wd.num{f}, Nt.Wd.num{1n+k}, Nt.Wd.num{Flag(w, fl)},
            Nt.State.exp(Hp.State.of(m1, St.Rg(c, h), St.C.g(c)), Cd.Exp.skip(Rt.L(6n), 1n), ls), Nt.State.exp(Hp.State.of(m1, St.Rg(c, h), St.C.g(c)), Nt.Exp.if{Nt.Test.data{}, Rt.L(8n), Sl.Exp.any(), Rt.L(7n), Rt.N(0n)}, ls), O.add(k, 1n, Rc.low(c, 1n+k, ke)), flag.op(w, fl, dt)), {==})))))))))))})

# the flag after some words
def Flags(ws: List<&2, Nt.Wd>, fl: Nat) -> Nat:
  match ws:
    case Nil{}: fl
    case Con{+w, rest}: Flags(rest, Bool.pick(Nat, Nt.Wd.is_data(w), fl, 0n))

# the cell and the values are not at the same place
def Away(+f: Nat, +h: Nat, +p: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(f, h), p), Gc.Le(Nat.add(f, p), h))

def away.words(+f: Nat, +h: Nat, +p: Nat, +k: Nat, +n: Nat, +m: I.Mem(), +w: Nt.Wd, +e: {Nat.add(1n+n, k) == f : Nat}, o: Away(f, h, p)) -> {Hp.Mem.words(n, Nt.Wds.set(m, Nat.add(k, h), w), 1n+Nat.add(k, p)) == Hp.Mem.words(n, m, 1n+Nat.add(k, p)) : List<&2, Nt.Wd>}:
  match o:
    case Inl{+x}: M.words.high(n, m, Nat.add(k, h), w, 1n+Nat.add(k, p), L.lin([k, h, p, f], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, [L.F{L.P{L.V{3n}, L.V{1n}}, L.V{2n}}], (x, Unit{}), {==}))
    case Inr{+x}: M.words.low(n, m, Nat.add(k, h), w, 1n+Nat.add(k, p), L.lin([k, h, p, f, n], L.P{L.V{4n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.P{L.V{3n}, L.V{2n}}, L.V{1n}}, L.F{L.P{L.P{L.C{1n}, L.V{4n}}, L.V{0n}}, L.V{3n}}], (x, (L.le.eq(Nat.add(1n+n, k), f, e), Unit{})), {==}))

# FACT: all of them
def all(n: Nat, +c: St.Ctx, +h: Nat, +i: Nat, +p: Nat, +j: Nm.Name(), +f: Nat, +q: Nat, +k: Nat, +fl: Nat, +m: I.Mem(), +e: {Nat.add(n, k) == f : Nat}, +o: Away(f, h, p), +pe: Gc.Le(Nat.add(f, p), St.C.end(c)), +he: Gc.Le(Nat.add(f, h), St.C.end(c)), +th: Gc.Le(2n, h), ts: Tests(Hp.Mem.words(n, m, Nat.add(k, p)))) ->
  {Run(c, h, i, p, j, f, Nat.add(n, q), k, fl, m) == Run(c, h, i, p, j, f, q, f, Flags(Hp.Mem.words(n, m, Nat.add(k, p)), fl), Nt.Mem.put(Hp.Mem.words(n, m, Nat.add(k, p)), m, Nat.add(k, h))) : Nt.Res}:
  match n e ts:
    case 0n +e0 _:
      %e0 : {Run(c, h, i, p, j, f, q, k, fl, m) == Run(c, h, i, p, j, f, q, _, fl, m) : Nt.Res}
      {==}
    case 1n+(+d) +e1 Tuple{+dt, +more}:
      +w = Nt.Mem.get(m, Nat.add(k, p))
      +m1 = Nt.Wds.set(m, Nat.add(k, h), w)
      +ws = Hp.Mem.words(d, m, 1n+Nat.add(k, p))
      +e2 = {Equal.trans(Nat, Nat.add(d, 1n+k), 1n+Nat.add(d, k), f, K.add.succ(d, k), e1) : {Nat.add(d, 1n+k) == f : Nat}}
      +kf = {L.lin([k, f, d], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (L.le.eq(Nat.add(1n+d, k), f, e1), Unit{}), {==}) : Gc.Le(1n+k, f)}
      +ih = {all(d, c, h, i, p, j, f, q, 1n+k, Flag(w, fl), m1, e2, o, pe, he, th, (%Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(d, m1, 1n+Nat.add(k, p)), ws, away.words(f, h, p, k, d, m, w, e1, o)) : Tests(_); more)) : {Run(c, h, i, p, j, f, Nat.add(d, q), 1n+k, Flag(w, fl), m1) == Run(c, h, i, p, j, f, q, f, Flags(Hp.Mem.words(d, m1, 1n+Nat.add(k, p)), Flag(w, fl)), Nt.Mem.put(Hp.Mem.words(d, m1, 1n+Nat.add(k, p)), m1, 1n+Nat.add(k, h))) : Nt.Res}}
      Equal.trans(Nt.Res, Run(c, h, i, p, j, f, 1n+Nat.add(d, q), k, fl, m), Run(c, h, i, p, j, f, Nat.add(d, q), 1n+k, Flag(w, fl), m1), Run(c, h, i, p, j, f, q, f, Flags(ws, Flag(w, fl)), Nt.Mem.put(ws, m1, 1n+Nat.add(k, h))),
        one(c, h, i, p, j, f, Nat.add(d, q), k, fl, m, w, kf, dt, {==}, K.le.trans(1n+Nat.add(k, p), Nat.add(f, p), St.C.end(c), L.le.right(1n+k, f, p, kf), pe), K.le.trans(1n+Nat.add(k, h), Nat.add(f, h), St.C.end(c), L.le.right(1n+k, f, h, kf), he),
          K.le.trans(2n, h, Nat.add(k, h), th, L.le.up(k, h)), K.le.trans(1n+k, f, St.C.end(c), kf, K.le.trans(f, Nat.add(f, h), St.C.end(c), K.le.add(f, h), he))),
        (%away.words(f, h, p, k, d, m, w, e1, o) : {Run(c, h, i, p, j, f, Nat.add(d, q), 1n+k, Flag(w, fl), m1) == Run(c, h, i, p, j, f, q, f, Flags(_, Flag(w, fl)), Nt.Mem.put(_, m1, 1n+Nat.add(k, h))) : Nt.Res}; ih))

# The end
# -------

def Is.one(+fl: Nat) -> Bool:
  Nat.is_eq(fl, 1n)

def Ptr(+j: Nm.Name(), +f: Nat, +d: Bool, +h: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.ctor{j, f}, d, h, True{}}

def move.op(+j: Nm.Name(), +f: Nat, +h: Nat, -e: Maybe<&2, Nt.Wd>, eh: {e == Some{Nt.Wd.adr{h}} : Maybe<&2, Nt.Wd>}, +f8: {Nt.Nat.fits8(h) == True{} : Bool}) ->
  {Nt.Exp.op.run(Nt.Op.fresh{}, Nt.Exp.op.run(Nt.Op.move{}, Some{Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}}, e), Some{Nt.Wd.none{}}) == Some{Ptr(j, f, False{}, h)} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e, Some{Nt.Wd.adr{h}}, eh) : {Nt.Exp.op.run(Nt.Op.fresh{}, Nt.Exp.op.run(Nt.Op.move{}, Some{Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}}, _), Some{Nt.Wd.none{}}) == Some{Ptr(j, f, False{}, h)} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.move{}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}, Nt.Wd.adr{h}), Some{Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, h, False{}}}, O.move(Nt.Cell.ctor{j, f}, False{}, 0n, False{}, h, f8)) :
    {Nt.Exp.op.run(Nt.Op.fresh{}, _, Some{Nt.Wd.none{}}) == Some{Ptr(j, f, False{}, h)} : Maybe<&2, Nt.Wd>}
  O.fit.yes(Ptr(j, f, False{}, h), Nt.Nat.fits8(h), f8)

def data.op(b: Bool, +j: Nm.Name(), +f: Nat, +h: Nat, +f8: {Nt.Nat.fits8(h) == True{} : Bool}) -> {Nt.Exp.if.run(Some{b}, Nt.Op.run(Nt.Op.data{}, Ptr(j, f, False{}, h), Nt.Wd.none{}), Some{Ptr(j, f, False{}, h)}) == Some{Ptr(j, f, b, h)} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}: O.fit.yes(Ptr(j, f, True{}, h), Nt.Nat.fits8(h), f8)
    case False{}: {==}

# FACT: the cell is made, and its word goes on the stack
def last(+c: St.Ctx, +h: Nat, +i: Nat, +p: Nat, +j: Nm.Name(), +f: Nat, +q: Nat, +fl: Nat, +m: I.Mem(), +fi: {Nt.Nat.fits(8n+i) == True{} : Bool}, +tp: Gc.Le(2n, p), +pe: Gc.Le(1n+p, St.C.end(c)), +he: Gc.Le(Nat.add(f, h), St.C.end(c)), +he1: Gc.Le(1n+h, St.C.end(c))) ->
  {Run(c, h, i, p, j, f, 1n+q, f, fl, m) == Rc.Run(c, q, Nat.add(f, h), 8n+i, 1n+p, Nt.Wds.set(m, p, Ptr(j, f, Is.one(fl), h))) : Nt.Res}:
  +f8 = {Ft.eight(h, St.C.end(c), Rc.cap.is(c), he1) : {Nt.Nat.fits8(h) == True{} : Bool}}
  +res = Rc.Run(c, q, Nat.add(f, h), 8n+i, 1n+p, Nt.Wds.set(m, p, Ptr(j, f, Is.one(fl), h)))
  +w0 = {Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}} : Nt.Wd}
  +ls = List.append(&2, Nt.Wd, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{p}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}, Nt.Wd.num{f}, Nt.Wd.num{f}, Nt.Wd.num{fl}], [Ptr(j, f, False{}, h)])
  Do.fun.run(Bl.Fun.ctor(St.C.b(c)), q, [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{p}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}, Nt.Wd.num{f}, Nt.Wd.num{f}, Nt.Wd.num{fl}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c), res, Rc.ctor.of(St.C.ns(c), St.C.b(c), St.C.o(c), St.C.fs(c), St.C.linked(c)), {==},
    Inr{(O.less.no(f, f, K.le.refl(f)), (Ptr(j, f, False{}, h), (move.op(j, f, h, Nt.State.exp(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Rt.Reg(Nt.Reg.hp()), [Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{p}, Nt.Wd.ptr{Nt.Cell.ctor{j, f}, False{}, 0n, False{}}, Nt.Wd.num{f}, Nt.Wd.num{f}, Nt.Wd.num{fl}]), reg.hp(St.C.r(c), h), f8),
      (Nt.Wd.adr{Nat.add(f, h)}, (plus.of(Nt.State.exp(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), Rt.Reg(Nt.Reg.hp()), ls), h, f, reg.hp(St.C.r(c), h), Rc.low(c, Nat.add(f, h), he)),
        (%Equal.sym(Nt.State, Nt.State.set(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), 0n, Nt.Wd.adr{Nat.add(f, h)}), Hp.State.of(m, St.Rg(c, Nat.add(f, h)), St.C.g(c)), reg.set(St.C.r(c), St.C.g(c), m, h, Nat.add(f, h))) :
          Do.Does(Bl.Read.push(St.C.b(c), Rt.L(3n), Nt.Exp.if{Nt.Test.eq{}, Rt.L(7n), Rt.N(1n), Rt.Op1(Nt.Op.data{}, Rt.L(8n)), Rt.L(8n)}), q, ls, _, St.C.fs(c), res);
          Rc.push(c, q, Nat.add(f, h), i, p, m, [w0, Nt.Wd.num{f}, Nt.Wd.num{f}, Nt.Wd.num{fl}, Ptr(j, f, False{}, h)], Rt.L(3n), Nt.Exp.if{Nt.Test.eq{}, Rt.L(7n), Rt.N(1n), Rt.Op1(Nt.Op.data{}, Rt.L(8n)), Rt.L(8n)}, p, Ptr(j, f, Is.one(fl), h), fi, tp, pe, {==}, {==}, data.op(Is.one(fl), j, f, h, f8))))))))})

# The word of a constructor
# -------------------------

def Num(+cw: Word(32n), +f: Nat) -> Data:
  {U32.to_nat(U32{cw}) == f : Nat}

def num.is(+cw: Word(32n), +f: Nat, +e: Num(cw, f)) -> {Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}) == Some{Nt.Wd.num{f}} : Maybe<&2, Nt.Wd>}:
  %e : {Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  Tk.num.op(cw)

def num.test(+o: Nt.Test, +n: Nat, +f: Nat, +t: Bool, -l: Maybe<&2, Nt.Wd>, e: {l == Some{Nt.Wd.num{f}} : Maybe<&2, Nt.Wd>}, h: {Nt.Test.run(o, Nt.Wd.num{f}, Nt.Wd.num{n}) == Some{t} : Maybe<&2, Bool>}) -> {Nt.Exp.test.run(o, l, Some{Nt.Wd.num{n}}) == Some{t} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, l, Some{Nt.Wd.num{f}}, e) : {Nt.Exp.test.run(o, _, Some{Nt.Wd.num{n}}) == Some{t} : Maybe<&2, Bool>}
  h

def none(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +sp: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7), +found: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{lw}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}) -> {Rc.Run(c, 1n+q, h, i, sp, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}:
  Rc.start(c, q, h, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(6), cw, elo, et, ec, site, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))}, Inl{({==}, ([Nt.Wd.u32{lw}], (Nt.Wd.none{}, (Hp.State.of(m, St.Rg(c, h), St.C.g(c)), ({==}, (found, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))})

def zero(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +sp: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7), +j: Nm.Name(), +found: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{lw}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{Nt.Wd.lab{j}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}, +e: Num(cw, 0n)) -> {Rc.Run(c, 1n+q, h, i, sp, m) == Rc.Run(c, q, h, 8n+i, 1n+sp, Nt.Wds.set(m, sp, Nt.Wd.ctor{j})) : Nt.Res}:
  Rc.start(c, q, h, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(6), cw, elo, et, ec, site, Rc.Run(c, q, h, 8n+i, 1n+sp, Nt.Wds.set(m, sp, Nt.Wd.ctor{j})),
    Inl{({==}, ([Nt.Wd.u32{lw}], (Nt.Wd.lab{j}, (Hp.State.of(m, St.Rg(c, h), St.C.g(c)), ({==}, (found, Inr{({==}, Inl{(num.test(Nt.Test.eq{}, 0n, 0n, True{}, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), num.is(cw, 0n, e), {==}), Rc.push(c, q, h, i, sp, m, [Nt.Wd.u32{lw}, Nt.Wd.u32{Lf.Bits(6)}, Nt.Wd.u32{cw}, Nt.Wd.lab{j}], Rt.L(3n), Nt.Exp.op{Nt.Op.build{}, Rt.L(7n), Rt.N(0n)}, sp, Nt.Wd.ctor{j}, Rc.site.fit(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, site), Rc.site.two(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, site), Rc.site.end(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, site), {==}, {==}, {==}))})}))))))})

# too many values
def many(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +sp: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7), +j: Nm.Name(), +found: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{lw}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{Nt.Wd.lab{j}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}, +f: Nat, +e: Num(cw, 16n+f)) -> {Rc.Run(c, 1n+q, h, i, sp, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}:
  Rc.start(c, q, h, i, sp, m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(6), cw, elo, et, ec, site, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))},
    Inl{({==}, ([Nt.Wd.u32{lw}], (Nt.Wd.lab{j}, (Hp.State.of(m, St.Rg(c, h), St.C.g(c)), ({==}, (found, Inr{({==}, Inr{(num.test(Nt.Test.eq{}, 0n, 16n+f, False{}, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), num.is(cw, 16n+f, e), {==}), Inr{(num.test(Nt.Test.lt{}, 16n, 16n+f, False{}, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), num.is(cw, 16n+f, e), O.less.no(16n+f, 16n, K.le.of_zero(f))), (Nt.Wd.none{}, ({==}, {==})))})})}))))))})

def build.op(+j: Nm.Name(), +f: Nat, +few: Gc.Le(1n+f, 15n), -l: Maybe<&2, Nt.Wd>, e: {l == Some{Nt.Wd.num{1n+f}} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.op.run(Nt.Op.build{}, Some{Nt.Wd.lab{j}}, l) == Some{Nt.Wd.ptr{Nt.Cell.ctor{j, 1n+f}, False{}, 0n, False{}}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, l, Some{Nt.Wd.num{1n+f}}, e) : {Nt.Exp.op.run(Nt.Op.build{}, Some{Nt.Wd.lab{j}}, _) == Some{Nt.Wd.ptr{Nt.Cell.ctor{j, 1n+f}, False{}, 0n, False{}}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Bool, Nat.is_lt(f, 15n), True{}, K.le.lt(f, 15n, few)) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.fit(_, Nt.Wd.ptr{Nt.Cell.ctor{j, 1n+f}, False{}, 0n, False{}}), w => Nt.Wd.fit(w)) == Some{Nt.Wd.ptr{Nt.Cell.ctor{j, 1n+f}, False{}, 0n, False{}}} : Maybe<&2, Nt.Wd>}
  {==}

def minus.op(+p: Nat, +f: Nat, -l: Maybe<&2, Nt.Wd>, e: {l == Some{Nt.Wd.num{f}} : Maybe<&2, Nt.Wd>}, +ft: {Nt.Nat.fits(p) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.minus{}, Some{Nt.Wd.adr{Nat.add(f, p)}}, l) == Some{Nt.Wd.adr{p}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, l, Some{Nt.Wd.num{f}}, e) : {Nt.Exp.op.run(Nt.Op.minus{}, Some{Nt.Wd.adr{Nat.add(f, p)}}, _) == Some{Nt.Wd.adr{p}} : Maybe<&2, Nt.Wd>}
  %K.sub.add(f, p) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{Nat.add(f, p)}, Nt.Wd.num{f}) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
  O.minus(Nat.add(f, p), f, K.le.add(f, p), (%Equal.sym(Nat, Nat.sub(Nat.add(f, p), f), p, K.sub.add(f, p)) : {Nt.Nat.fits(_) == True{} : Bool}; ft))

def three.args(+w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, -e3: Maybe<&2, Nt.Wd>, -e4: Maybe<&2, Nt.Wd>, -e5: Maybe<&2, Nt.Wd>, h3: {e3 == Some{w3} : Maybe<&2, Nt.Wd>}, h4: {e4 == Some{w4} : Maybe<&2, Nt.Wd>}, h5: {e5 == Some{w5} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(e3, Nt.Wds.cons(e4, Nt.Wds.cons(e5, Nt.Wds.cons(Some{w6}, Nt.Wds.cons(Some{w7}, Some{Nil{}})))))))) == Some{[w0, w1, w2, w3, w4, w5, w6, w7]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e3, Some{w3}, h3) : {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(_, Nt.Wds.cons(e4, Nt.Wds.cons(e5, Nt.Wds.cons(Some{w6}, Nt.Wds.cons(Some{w7}, Some{Nil{}})))))))) == Some{[w0, w1, w2, w3, w4, w5, w6, w7]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e4, Some{w4}, h4) : {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(Some{w3}, Nt.Wds.cons(_, Nt.Wds.cons(e5, Nt.Wds.cons(Some{w6}, Nt.Wds.cons(Some{w7}, Some{Nil{}})))))))) == Some{[w0, w1, w2, w3, w4, w5, w6, w7]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e5, Some{w5}, h5) : {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(Some{w3}, Nt.Wds.cons(Some{w4}, Nt.Wds.cons(_, Nt.Wds.cons(Some{w6}, Nt.Wds.cons(Some{w7}, Some{Nil{}})))))))) == Some{[w0, w1, w2, w3, w4, w5, w6, w7]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

# FACT: the word of a constructor starts the loop
def some(+f: Nat, +c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +p: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +lw: Word(32n), +cw: Word(32n), +elo: {B.Bytes.word(b0, b1, b2, b3) == U32{lw} : U32}, +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: {U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n) == U32{cw} : U32}, +site: Rc.Site(c, i, Nat.add(1n+f, p), m, b0, b1, b2, b3, b4, b5, b6, b7), +j: Nm.Name(), +found: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{lw}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{Nt.Wd.lab{j}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}, +few: Gc.Le(1n+f, 15n), +e: Num(cw, 1n+f), +fp: {Nt.Nat.fits(p) == True{} : Bool}) -> {Rc.Run(c, 1n+q, h, i, Nat.add(1n+f, p), m) == Run(c, h, i, p, j, 1n+f, q, 0n, 1n, m) : Nt.Res}:
  +en = num.is(cw, 1n+f, e)
  Rc.start(c, q, h, i, Nat.add(1n+f, p), m, b0, b1, b2, b3, b4, b5, b6, b7, lw, Lf.Bits(6), cw, elo, et, ec, site, Run(c, h, i, p, j, 1n+f, q, 0n, 1n, m),
    Inl{({==}, ([Nt.Wd.u32{lw}], (Nt.Wd.lab{j}, (Hp.State.of(m, St.Rg(c, h), St.C.g(c)), ({==}, (found, Inr{({==}, Inr{(num.test(Nt.Test.eq{}, 0n, 1n+f, False{}, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), en, {==}), Inl{(num.test(Nt.Test.lt{}, 16n, 1n+f, True{}, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), en, O.less.yes(1n+f, 16n, few)), ([Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{p}, Nt.Wd.ptr{Nt.Cell.ctor{j, 1n+f}, False{}, 0n, False{}}, Nt.Wd.num{1n+f}, Nt.Wd.num{0n}, Nt.Wd.num{1n}], (three.args(Nt.Wd.adr{St.C.a(c)}, Nt.Wd.num{i}, Nt.Wd.num{St.C.e(c)}, Nt.Wd.adr{p}, Nt.Wd.ptr{Nt.Cell.ctor{j, 1n+f}, False{}, 0n, False{}}, Nt.Wd.num{1n+f}, Nt.Wd.num{0n}, Nt.Wd.num{1n}, Nt.Exp.op.run(Nt.Op.minus{}, Some{Nt.Wd.adr{Nat.add(1n+f, p)}}, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{})), Nt.Exp.op.run(Nt.Op.build{}, Some{Nt.Wd.lab{j}}, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{})), Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), minus.op(p, 1n+f, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), en, fp), build.op(j, f, few, Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{cw}, Nt.Wd.none{}), en), en), {==})))})})}))))))})
