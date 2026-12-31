# roles: the code of a helper before and after a collection
# =========================================================
#
# Collect.first and Collect.then of ../worker.bend as runs. No function is called in them, so they take no steps. n: how many words the function f
# has, which are at the address a. The step goes on with f, or it ends with these words in a cell at Reg.hp.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_code.bend as Cd
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../worker.bend as Wo
import ../main.bend as Ma
import ./collect_run.bend as Cr
import ./collect_mid.bend as Cm
import ./powers.bend as Pw

def Ws() -> Data:
  List<&2, Nt.Wd>

def alloc.of(+b: Nat) -> {Wo.Code.alloc(b) == Nat.add(Wo.Code.alloc(0n), b) : Nat}:
  {==}

# FACT: the number of the first function of a helper comes back from that of Rt.alloc
def base.of(+b: Nat) -> {Wo.Code.base(Wo.Code.alloc(b)) == b : Nat}:
  %Equal.sym(Nat, Wo.Code.alloc(b), Nat.add(Wo.Code.alloc(0n), b), alloc.of(b)) : {Nat.sub(_, Wo.Code.alloc(0n)) == b : Nat}
  K.sub.add(Wo.Code.alloc(0n), b)

# The words of the cell
# ---------------------

def words.apart(k: Nat, +m: Ws(), +b: Nat, +w: Nt.Wd, +z: Nat, h: Gc.Alt(Gc.Le(Nat.add(k, z), b), Gc.Le(1n+b, z))) -> {Hp.Mem.words(k, Nt.Wds.set(m, b, w), z) == Hp.Mem.words(k, m, z) : Ws()}:
  match k h:
    case 0n _:
      {==}
    case 1n+(+p) Inl{+le}:
      %Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), z), Nt.Mem.get(m, z), Me.get.other(m, b, z, w, Me.ne.gt(b, z, L.lin([p, z, b], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==})))) :
        {Con{_, Hp.Mem.words(p, Nt.Wds.set(m, b, w), 1n+z)} == Con{Nt.Mem.get(m, z), Hp.Mem.words(p, m, 1n+z)} : Ws()}
      Equal.cong(Ws(), Ws(), l => Con{Nt.Mem.get(m, z), l}, Hp.Mem.words(p, Nt.Wds.set(m, b, w), 1n+z), Hp.Mem.words(p, m, 1n+z),
        words.apart(p, m, b, w, 1n+z, Inl{L.lin([p, z, b], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==})}))
    case 1n+(+p) Inr{+le}:
      %Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), z), Nt.Mem.get(m, z), Me.get.other(m, b, z, w, Me.ne.lt(b, z, le))) : {Con{_, Hp.Mem.words(p, Nt.Wds.set(m, b, w), 1n+z)} == Con{Nt.Mem.get(m, z), Hp.Mem.words(p, m, 1n+z)} : Ws()}
      Equal.cong(Ws(), Ws(), l => Con{Nt.Mem.get(m, z), l}, Hp.Mem.words(p, Nt.Wds.set(m, b, w), 1n+z), Hp.Mem.words(p, m, 1n+z), words.apart(p, m, b, w, 1n+z, Inr{K.le.trans(1n+b, z, 1n+z, le, L.le.up(1n, z))}))

# n words from i + a on, and their places from 2 + i + h on, have no word in common
def Far(+n: Nat, +i: Nat, +a: Nat, +h: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(n, Nat.add(i, a)), h), Gc.Le(Nat.add(n, Nat.add(2n+i, h)), a))

def far.next(+p: Nat, +i: Nat, +a: Nat, +h: Nat, f: Far(1n+p, i, a, h)) -> Far(p, 1n+i, a, h):
  match f:
    case Inl{+le}:
      Inl{L.lin([p, i, a, h], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}}], (le, Unit{}), {==})}
    case Inr{+le}:
      Inr{L.lin([p, i, a, h], L.P{L.V{0n}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{3n}}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{3n}}}}}, L.V{2n}}], (le, Unit{}), {==})}

# the word at 2 + i + h is not one of those that are still to copy
def far.one(+p: Nat, +i: Nat, +a: Nat, +h: Nat, f: Far(1n+p, i, a, h)) -> Gc.Alt(Gc.Le(Nat.add(p, 1n+Nat.add(i, a)), Nat.add(2n+i, h)), Gc.Le(1n+Nat.add(2n+i, h), 1n+Nat.add(i, a))):
  match f:
    case Inl{+le}:
      Inl{L.lin([p, i, a, h], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{3n}}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}}], (le, Unit{}), {==})}
    case Inr{+le}:
      Inr{L.lin([p, i, a, h], L.P{L.C{3n}, L.P{L.V{1n}, L.V{3n}}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{3n}}}}}, L.V{2n}}], (le, Unit{}), {==})}

# Words.keep: the cell is at h, in the local jc, and the words at a, in the local j
def keep.does(n: Nat, +i: Nat, +jc: Nat, +j: Nat, +d: Nt.Ins, +q: Nat, +ls: Ws(), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +fs: Cr.Fs(), +res: Nt.Res, +h: Nat, +a: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ih: Cm.Is(ls, jc, Nt.Wd.adr{h}), +ia: Cm.Is(ls, j, Nt.Wd.adr{a}),
  +lh: Gc.Le(Nat.add(n, Nat.add(2n+i, h)), end), +la: Gc.Le(Nat.add(n, Nat.add(i, a)), end), +far: Far(n, i, a, h), rest: D.Does(d, q, ls, Cr.St(Nt.Mem.put(Hp.Mem.words(n, m, Nat.add(i, a)), m, Nat.add(2n+i, h)), r, g), fs, res)) -> D.Does(Wo.Words.keep(n, Rt.L(jc), Rt.L(j), i, d), q, ls, Cr.St(m, r, g), fs, res):
  match n:
    case 0n:
      rest
    case 1n+(+p):
      +b = Nat.add(2n+i, h)
      +z = Nat.add(i, a)
      +w = Nt.Mem.get(m, z)
      +m1 = Nt.Wds.set(m, b, w)
      (b, (w, (Cr.St(m1, r, g), ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, jc), Some{Nt.Wd.adr{h}}, ih) : {Nt.Wd.plus(_, 2n+i) == Some{b} : Maybe<&2, Nat>}; {==}),
        ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, ia) : {Nt.Exp.load.run(m, Hp.Eng.pages(g), _, i) == Some{w} : Maybe<&2, Nt.Wd>}; O.load(m, Hp.Eng.pages(g), end, a, i, pg, L.le.skip(1n, p, z, end, la))),
          (O.store(m, r, g, end, b, w, pg, L.le.skip(1n, p, b, end, lh), K.le.add(2n, Nat.add(i, h))),
            keep.does(p, 1n+i, jc, j, d, q, ls, m1, r, g, fs, res, h, a, end, pg, ih, ia, L.le.slide(1n, p, b, end, lh), L.le.slide(1n, p, z, end, la), far.next(p, i, a, h, far),
              (%Equal.sym(Ws(), Hp.Mem.words(p, m1, 1n+z), Hp.Mem.words(p, m, 1n+z), words.apart(p, m, b, w, 1n+z, far.one(p, i, a, h, far))) : D.Does(d, q, ls, Cr.St(Nt.Mem.put(_, m1, 1n+b), r, g), fs, res); rest))))))))

# The code after the collection
# -----------------------------

# the function goes on in the next step of the code; or the step ends
def Stop.code(+b: Nat, +n: Nat) -> Nt.Ins:
  +a = {Rt.L(4n+n) : Nt.Exp}
  +c = {Rt.L(6n+n) : Nt.Exp}
  Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.store{c, 0n, Rt.W(Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wo.Code.resume(b, n)}}), Nt.Ins.store{c, 1n, Rt.L(1n+n),
    Wo.Words.keep(n, c, a, 0n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(c, Rt.N(2n+n)), Rt.Go(Wo.Code.finish(b), [Wo.Exp.cell(Nt.Cell.frame{}, c)])})}}}

def Turn.exp() -> Nt.Exp:
  Nt.Exp.if{Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Sl.Exp.any(), Ma.Low.get(Wo.Turns.at()), Rt.N(Wo.Turns.most())}

def Then.code(+b: Nat, +n: Nat) -> Nt.Ins:
  Wo.Base.set(Ma.Low.put(Wo.Turns.at(), Wo.Exp.inc(Ma.Low.get(Wo.Turns.at())), Rt.Lt(Turn.exp(), Rt.N(Wo.Turns.most()), Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(4n+n), 0n)}, Stop.code(b, n))))

# FACT
def then.code(+b: Nat, +n: Nat) -> {Wo.Collect.then(Wo.Code.alloc(b), n, Rt.L(4n+n)) == Then.code(b, n) : Nt.Ins}:
  Equal.cong(Nat, Nt.Ins, x => Then.code(x, n), Wo.Code.base(Wo.Code.alloc(b)), b, base.of(b))

# the memory after the two low words. i: how many collections there were before
def Low(+m: Ws(), +hp: Nat, +i: Nat) -> Ws():
  Nt.Wds.set(Nt.Wds.set(m, 39n, Nt.Wd.adr{hp}), 35n, Nt.Wd.num{1n+i})

# the words of the cell
def Cell(+b: Nat, +n: Nat, +f: Nt.Fn, +ws: Ws()) -> Ws():
  Con{Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wo.Code.resume(b, n)}}, Con{Nt.Wd.hdr{0n, f}, ws}}

def Cell.wd(+hp: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, hp, False{}}

# how it ends with 1 + q steps
def Ends(+b: Nat, +n: Nat, +f: Nt.Fn, +i: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +q: Nat, +fs: Cr.Fs(), +e: Nt.Res) -> Data:
  +hp = Gc.Regs.hp(r)
  +m2 = Low(m, hp, i)
  +ws = Hp.Mem.words(n, m2, a)
  Gc.Alt(Gc.And({e == Gc.Wd.run(q, Nt.Wd.hdr{0n, f}, ws, Cr.St(m2, r, g), fs) : Nt.Res}, Gc.Lt(1n+i, Wo.Turns.most())),
    {e == Gc.Fn.run(q, Nt.Fn.rt{Wo.Code.finish(b)}, [Cell.wd(hp)], Cr.St(Nt.Mem.put(Cell(b, n, f, ws), m2, hp), Hp.Regs.at(r, Nat.add(2n+n, hp)), g), fs) : Nt.Res})

def Pick(b: Bool, +x: Nat) -> Nat:
  match b:
    case True{}:
      x
    case False{}:
      Wo.Turns.most()

def pick.run(b: Bool, +x: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{Wo.Turns.most()}}) == Some{Nt.Wd.num{Pick(b, x)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.lt(b: Bool, +x: Nat, +h: {Nat.is_lt(Pick(b, x), Wo.Turns.most()) == True{} : Bool}) -> Gc.Lt(x, Wo.Turns.most()):
  match b h:
    case True{} h:
      h
    case False{} h:
      K.ft(Gc.Lt(x, Wo.Turns.most()), Equal.sym(Bool, False{}, True{}, h))

def hp.exp(+m: Ws(), r: Gc.Regs, +g: Hp.Eng, +ls: Ws()) -> {Nt.State.exp(Cr.St(m, r, g), Rt.Reg(Nt.Reg.hp()), ls) == Some{Nt.Wd.adr{Gc.Regs.hp(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# what stays the same in the run: where the memory ends, and the locals
def Fit(+n: Nat, +f: Nt.Fn, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +ls: Ws(), +end: Nat) -> Data:
  Gc.And(Cr.Ends(g, end), Gc.And(Gc.Le(40n, end), Gc.And(Gc.And(Cm.Is(ls, 1n+n, Nt.Wd.hdr{0n, f}), Gc.And(Cm.Is(ls, 4n+n, Nt.Wd.adr{a}), {Nv.Wds.length(ls) == 6n+n : Nat})),
    Gc.And(Gc.Le(Nat.add(n, a), end), Gc.And(Gc.Le(Nat.add(3n+n, Gc.Regs.hp(r)), end), Gc.And(Gc.Le(2n, Gc.Regs.hp(r)), Far(n, 0n, a, Gc.Regs.hp(r))))))))

# neither is the header, nor the word after it
def far.word(+n: Nat, +a: Nat, +h: Nat, f: Far(n, 0n, a, h)) -> Gc.Alt(Gc.Le(Nat.add(n, a), h), Gc.Le(1n+h, a)):
  match f:
    case Inl{le}:
      Inl{le}
    case Inr{+le}:
      Inr{L.lin([n, a, h], L.P{L.C{1n}, L.V{2n}}, L.V{1n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{2n}}}, L.V{1n}}], (le, Unit{}), {==})}

def far.word.two(+n: Nat, +a: Nat, +h: Nat, f: Far(n, 0n, a, h)) -> Gc.Alt(Gc.Le(Nat.add(n, a), 1n+h), Gc.Le(2n+h, a)):
  match f:
    case Inl{+le}:
      Inl{K.le.trans(Nat.add(n, a), h, 1n+h, le, L.le.up(1n, h))}
    case Inr{+le}:
      Inr{L.lin([n, a, h], L.P{L.C{2n}, L.V{2n}}, L.V{1n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{2n}}}, L.V{1n}}], (le, Unit{}), {==})}

# the pointer to the cell at h
def cell.exp(+m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +ls: Ws(), +j: Nat, +h: Nat, +at1: Cm.Is(ls, j, Nt.Wd.adr{h}), +f8: {Nt.Nat.fits8(h) == True{} : Bool}) -> {Nt.State.exps(Cr.St(m, r, g), [Wo.Exp.cell(Nt.Cell.frame{}, Rt.L(j))], ls) == Some{[Cell.wd(h)]} : Maybe<&2, Ws()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.adr{h}}, at1) : {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.move{}, Some{Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}}, _), Some{Nil{}}) == Some{[Cell.wd(h)]} : Maybe<&2, Ws()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.move{}, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}, Nt.Wd.adr{h}), Some{Cell.wd(h)}, O.move(Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}, h, f8)) : {Nt.Wds.cons(_, Some{Nil{}}) == Some{[Cell.wd(h)]} : Maybe<&2, Ws()>}
  {==}

def stop.does(+b: Nat, +n: Nat, +f: Nt.Fn, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +q: Nat, +fs: Cr.Fs(), +ls: Ws(), +end: Nat, fit: Fit(n, f, r, g, a, ls, end)) ->
  D.Does(Stop.code(b, n), q, ls, Cr.St(m, r, g), fs, Gc.Fn.run(q, Nt.Fn.rt{Wo.Code.finish(b)}, [Cell.wd(Gc.Regs.hp(r))], Cr.St(Nt.Mem.put(Cell(b, n, f, Hp.Mem.words(n, m, a)), m, Gc.Regs.hp(r)), Hp.Regs.at(r, Nat.add(2n+n, Gc.Regs.hp(r))), g), fs)):
  ((+pg, +cap), (_, ((+i1, (+i4, +len)), (+la, (+lh, (+two, +far)))))) = fit
  +h = Gc.Regs.hp(r)
  +l1 = Nt.Wds.snoc(ls, Nt.Wd.adr{h})
  +c1 = {Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wo.Code.resume(b, n)}} : Nt.Wd}
  +c2 = {Nt.Wd.hdr{0n, f} : Nt.Wd}
  +m1 = Nt.Wds.set(m, h, c1)
  +m2 = Nt.Wds.set(m1, 1n+h, c2)
  +m3 = Nt.Mem.put(Cell(b, n, f, Hp.Mem.words(n, m, a)), m, h)
  +p = Nat.add(2n+n, h)
  +res = Gc.Fn.run(q, Nt.Fn.rt{Wo.Code.finish(b)}, [Cell.wd(h)], Cr.St(m3, Hp.Regs.at(r, p), g), fs)
  +ih = {(%len : Cm.Is(l1, _, Nt.Wd.adr{h}); Cm.is.last(ls, Nt.Wd.adr{h})) : Cm.Is(l1, 6n+n, Nt.Wd.adr{h})}
  +ia = {Cm.is.snoc(ls, Nt.Wd.adr{h}, 4n+n, Nt.Wd.adr{a}, i4) : Cm.Is(l1, 4n+n, Nt.Wd.adr{a})}
  +if1 = {Cm.is.snoc(ls, Nt.Wd.adr{h}, 1n+n, c2, i1) : Cm.Is(l1, 1n+n, c2)}
  +e1 = {L.lin([n, h, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (lh, Unit{}), {==}) : Gc.Le(1n+h, end)}
  +e2 = {L.lin([n, h, end], L.P{L.C{2n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (lh, Unit{}), {==}) : Gc.Le(2n+h, end)}
  +e3 = {L.lin([n, h, end], L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (lh, Unit{}), {==}) : Gc.Le(Nat.add(n, 2n+h), end)}
  +fp = {Ft.below(p, end, cap, K.le.trans(p, 1n+p, end, L.le.up(1n, p), lh)) : {Nt.Nat.fits(p) == True{} : Bool}}
  +w1 = {words.apart(n, m, h, c1, a, far.word(n, a, h, far)) : {Hp.Mem.words(n, m1, a) == Hp.Mem.words(n, m, a) : Ws()}}
  +w2 = {words.apart(n, m1, 1n+h, c2, a, far.word.two(n, a, h, far)) : {Hp.Mem.words(n, m2, a) == Hp.Mem.words(n, m1, a) : Ws()}}
  +ew = {Equal.trans(Ws(), Hp.Mem.words(n, m2, a), Hp.Mem.words(n, m1, a), Hp.Mem.words(n, m, a), w2, w1) : {Hp.Mem.words(n, m2, a) == Hp.Mem.words(n, m, a) : Ws()}}
  +tail = {(Nt.Wd.adr{p}, (Cr.adr.plus(m3, r, g, l1, Rt.L(6n+n), h, 2n+n, ih, fp),
    (%Equal.sym(Nt.State, Nt.State.set(Cr.St(m3, r, g), Nt.Reg.hp(), Nt.Wd.adr{p}), Cr.St(m3, Hp.Regs.at(r, p), g), Hp.set.hp(m3, r, g, p)) : D.Does(Rt.Go(Wo.Code.finish(b), [Wo.Exp.cell(Nt.Cell.frame{}, Rt.L(6n+n))]), q, l1, _, fs, res);
      ([Cell.wd(h)], (cell.exp(m3, Hp.Regs.at(r, p), g, l1, 6n+n, h, ih, Ft.eight(h, end, cap, e1)), {==}))))) : D.Does(Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(6n+n), Rt.N(2n+n)), Rt.Go(Wo.Code.finish(b), [Wo.Exp.cell(Nt.Cell.frame{}, Rt.L(6n+n))])}, q, l1, Cr.St(m3, r, g), fs, res)}
  (Nt.Wd.adr{h}, (hp.exp(m, r, g, ls), (h, (c1, (Cr.St(m1, r, g), (Cr.adr.zero(m, r, g, l1, Rt.L(6n+n), h, ih), ({==}, (O.store(m, r, g, end, h, c1, pg, e1, two),
    (1n+h, (c2, (Cr.St(m2, r, g), ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(l1, 6n+n), Some{Nt.Wd.adr{h}}, ih) : {Nt.Wd.plus(_, 1n) == Some{1n+h} : Maybe<&2, Nat>}; {==}), (if1, (O.store(m1, r, g, end, 1n+h, c2, pg, e2, K.le.trans(2n, h, 1n+h, two, L.le.up(1n, h))),
      keep.does(n, 0n, 6n+n, 4n+n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(6n+n), Rt.N(2n+n)), Rt.Go(Wo.Code.finish(b), [Wo.Exp.cell(Nt.Cell.frame{}, Rt.L(6n+n))])}, q, l1, m2, r, g, fs, res, h, a, end, pg, ih, ia, e3, la, far,
        (%Equal.sym(Ws(), Hp.Mem.words(n, m2, a), Hp.Mem.words(n, m, a), ew) : D.Does(Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(6n+n), Rt.N(2n+n)), Rt.Go(Wo.Code.finish(b), [Wo.Exp.cell(Nt.Cell.frame{}, Rt.L(6n+n))])}, q, l1, Cr.St(Nt.Mem.put(_, m2, 2n+h), r, g), fs, res); tail))))))))))))))))

# The test
# --------

def turn.exp(+b: Bool, +x: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +ls: Ws(), +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(40n, end), +nil: {Nt.Test.run(Nt.Test.nil{}, Gc.Regs.next(r), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
  +hx: {Nt.Mem.get(m, 35n) == Nt.Wd.num{x} : Nt.Wd}) -> {Nt.State.exp(Cr.St(m, r, g), Turn.exp(), ls) == Some{Nt.Wd.num{Pick(b, x)}} : Maybe<&2, Nt.Wd>}:
  +l35 = {Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(35n), ls), Some{Nt.Mem.get(m, 35n)}, Some{Nt.Wd.num{x}}, O.load(m, Hp.Eng.pages(g), end, 35n, 0n, pg, K.le.trans(36n, 40n, end, {==}, le)), Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, w => Some{w}, Nt.Mem.get(m, 35n), Nt.Wd.num{x}, hx)) :
    {Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(35n), ls) == Some{Nt.Wd.num{x}} : Maybe<&2, Nt.Wd>}}
  +t = {Cd.test.get(Nt.Test.nil{}, Nt.State.exp(Cr.St(m, r, g), Rt.Reg(Nt.Reg.next()), ls), Gc.Regs.next(r), b, Cr.next.at(m, r, g, ls), nil) : {Nt.Exp.test.run(Nt.Test.nil{}, Nt.State.exp(Cr.St(m, r, g), Rt.Reg(Nt.Reg.next()), ls), Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}}
  %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.nil{}, Nt.State.exp(Cr.St(m, r, g), Rt.Reg(Nt.Reg.next()), ls), Some{Nt.Wd.none{}}), Some{b}, t) :
    {Nt.Exp.if.run(_, Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(35n), ls), Some{Nt.Wd.num{Wo.Turns.most()}}) == Some{Nt.Wd.num{Pick(b, x)}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(35n), ls), Some{Nt.Wd.num{x}}, l35) : {Nt.Exp.if.run(Some{b}, _, Some{Nt.Wd.num{Wo.Turns.most()}}) == Some{Nt.Wd.num{Pick(b, x)}} : Maybe<&2, Nt.Wd>}
  pick.run(b, x)

def num.lt(+x: Nat, +y: Nat) -> {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{x}, Nt.Wd.num{y}) == Some{Nat.is_lt(x, y)} : Maybe<&2, Bool>}:
  {==}

def turn.test(+b: Bool, +x: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +ls: Ws(), +e: {Nt.State.exp(Cr.St(m, r, g), Turn.exp(), ls) == Some{Nt.Wd.num{Pick(b, x)}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.test(Cr.St(m, r, g), Nt.Test.lt{}, Turn.exp(), Rt.N(Wo.Turns.most()), ls) == Some{Nat.is_lt(Pick(b, x), Wo.Turns.most())} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Turn.exp(), ls), Some{Nt.Wd.num{Pick(b, x)}}, e) : {Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.num{Wo.Turns.most()}}) == Some{Nat.is_lt(Pick(b, x), Wo.Turns.most())} : Maybe<&2, Bool>}
  num.lt(Pick(b, x), Wo.Turns.most())

# The run
# -------

def Ran(+c: Nt.Ins, +b: Nat, +n: Nat, +f: Nt.Fn, +i: Nat, +m0: Ws(), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +q: Nat, +ls: Ws(), +fs: Cr.Fs()) -> Data:
  Hp.Ex(Nt.Res, e => Gc.And(D.Does(c, q, ls, Cr.St(m, r, g), fs, e), Ends(b, n, f, i, m0, r, g, a, q, fs, e)))

# after the two low words. c: whether the function goes on
def last.does(c: Bool, +b: Nat, +n: Nat, +f: Nt.Fn, +i: Nat, +bn: Bool, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +q: Nat, +fs: Cr.Fs(), +ls: Ws(), +end: Nat, +fit: Fit(n, f, r, g, a, ls, end), +ec: {Nat.is_lt(Pick(bn, 1n+i), Wo.Turns.most()) == c : Bool},
  +t: {Nt.State.test(Cr.St(Low(m, Gc.Regs.hp(r), i), r, g), Nt.Test.lt{}, Turn.exp(), Rt.N(Wo.Turns.most()), ls) == Some{c} : Maybe<&2, Bool>}) ->
  Ran(Rt.Lt(Turn.exp(), Rt.N(Wo.Turns.most()), Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(4n+n), 0n)}, Stop.code(b, n)), b, n, f, i, m, Low(m, Gc.Regs.hp(r), i), r, g, a, q, ls, fs):
  match c fit ec t:
    case True{} Tuple{Tuple{+pg, _}, Tuple{_, Tuple{Tuple{+i1, Tuple{+i4, _}}, Tuple{+la, _}}}} +ec +t:
      +m2 = Low(m, Gc.Regs.hp(r), i)
      +ws = Hp.Mem.words(n, m2, a)
      (Gc.Wd.run(q, Nt.Wd.hdr{0n, f}, ws, Cr.St(m2, r, g), fs), (Inl{(t, (ws, (Nt.Wd.hdr{0n, f}, (Lo.loads(n, 4n+n, 0n, ls, m2, r, g, a, end, pg, i4, la), (i1, {==})))))}, Inl{({==}, pick.lt(bn, 1n+i, ec))}))
    case False{} +fit1 _ +t:
      +m2 = Low(m, Gc.Regs.hp(r), i)
      +p = Nat.add(2n+n, Gc.Regs.hp(r))
      (Gc.Fn.run(q, Nt.Fn.rt{Wo.Code.finish(b)}, [Cell.wd(Gc.Regs.hp(r))], Cr.St(Nt.Mem.put(Cell(b, n, f, Hp.Mem.words(n, m2, a)), m2, Gc.Regs.hp(r)), Hp.Regs.at(r, p), g), fs), (Inr{(t, stop.does(b, n, f, m2, r, g, a, q, fs, ls, end, fit1))}, Inr{{==}}))

def inc.exp(+m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +ls: Ws(), +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(40n, end), +i: Nat, +hi: {Nt.Mem.get(m, 35n) == Nt.Wd.num{i} : Nt.Wd}, +few: Gc.Lt(i, Wo.Turns.most())) ->
  {Nt.State.exp(Cr.St(m, r, g), Wo.Exp.inc(Ma.Low.get(35n)), ls) == Some{Nt.Wd.num{1n+i}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(35n), ls), Some{Nt.Mem.get(m, 35n)}, O.load(m, Hp.Eng.pages(g), end, 35n, 0n, pg, K.le.trans(36n, 40n, end, {==}, le))) : {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{1n+i}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, 35n), Nt.Wd.num{i}, hi) : {Nt.Exp.op.run(Nt.Op.add{}, Some{_}, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{1n+i}} : Maybe<&2, Nt.Wd>}
  O.add(i, 1n, Ft.fits.le(1n+i, 1024, K.lt.le(i, 1024n, few)))

def then.with(+b: Nat, +n: Nat, +f: Nt.Fn, +i: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +q: Nat, +fs: Cr.Fs(), +ls: Ws(), +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(40n, end), +hi: {Nt.Mem.get(m, 35n) == Nt.Wd.num{i} : Nt.Wd}, +few: Gc.Lt(i, Wo.Turns.most()),
  h: Ran(Rt.Lt(Turn.exp(), Rt.N(Wo.Turns.most()), Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(4n+n), 0n)}, Stop.code(b, n)), b, n, f, i, m, Low(m, Gc.Regs.hp(r), i), r, g, a, q, ls, fs)) -> Ran(Then.code(b, n), b, n, f, i, m, m, r, g, a, q, ls, fs):
  (+e, (does, ends)) = h
  +hp = Gc.Regs.hp(r)
  +m1 = Nt.Wds.set(m, 39n, Nt.Wd.adr{hp})
  +h1 = {Equal.trans(Nt.Wd, Nt.Mem.get(m1, 35n), Nt.Mem.get(m, 35n), Nt.Wd.num{i}, Me.get.other(m, 39n, 35n, Nt.Wd.adr{hp}, {==}), hi) : {Nt.Mem.get(m1, 35n) == Nt.Wd.num{i} : Nt.Wd}}
  (e, ((39n, (Nt.Wd.adr{hp}, (Cr.St(m1, r, g), ({==}, (hp.exp(m, r, g, ls), (O.store(m, r, g, end, 39n, Nt.Wd.adr{hp}, pg, le, {==}),
    (35n, (Nt.Wd.num{1n+i}, (Cr.St(Low(m, hp, i), r, g), ({==}, (inc.exp(m1, r, g, ls, end, pg, le, i, h1, few), (O.store(m1, r, g, end, 35n, Nt.Wd.num{1n+i}, pg, K.le.trans(36n, 40n, end, {==}, le), {==}), does)))))))))))), ends))

def fit.pages(-n: Nat, -f: Nt.Fn, -r: Gc.Regs, -g: Hp.Eng, -a: Nat, -ls: Ws(), -end: Nat, h: Fit(n, f, r, g, a, ls, end)) -> {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  ((e, _), _) = h
  e

def fit.low(-n: Nat, -f: Nt.Fn, -r: Gc.Regs, -g: Hp.Eng, -a: Nat, -ls: Ws(), -end: Nat, h: Fit(n, f, r, g, a, ls, end)) -> Gc.Le(40n, end):
  (_, (e, _)) = h
  e

def ran.ends(+b: Nat, +n: Nat, +f: Nt.Fn, +i: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +q: Nat, +fs: Cr.Fs(), +ls: Ws(), h: Ran(Then.code(b, n), b, n, f, i, m, m, r, g, a, q, ls, fs)) -> Ends(b, n, f, i, m, r, g, a, q, fs, Nt.Ins.run(1n+q, Wo.Collect.then(Wo.Code.alloc(b), n, Rt.L(4n+n)), ls, Cr.St(m, r, g), fs)):
  (+e, (does, ends)) = h
  %Equal.sym(Nt.Ins, Wo.Collect.then(Wo.Code.alloc(b), n, Rt.L(4n+n)), Then.code(b, n), then.code(b, n)) : Ends(b, n, f, i, m, r, g, a, q, fs, Nt.Ins.run(1n+q, _, ls, Cr.St(m, r, g), fs))
  %Equal.sym(Nt.Res, Nt.Ins.run(1n+q, Then.code(b, n), ls, Cr.St(m, r, g), fs), e, D.does.ok(Then.code(b, n), q, ls, Cr.St(m, r, g), fs, e, does)) : Ends(b, n, f, i, m, r, g, a, q, fs, _)
  ends

# LEMMA: the code after the collection, with 1 + q steps. bn: whether no call is done
def then.run(+b: Nat, +n: Nat, +f: Nt.Fn, +i: Nat, +bn: Bool, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +q: Nat, +fs: Cr.Fs(), +ls: Ws(), +end: Nat, +fit: Fit(n, f, r, g, a, ls, end), +nil: {Nt.Test.run(Nt.Test.nil{}, Gc.Regs.next(r), Nt.Wd.none{}) == Some{bn} : Maybe<&2, Bool>},
  +hi: {Nt.Mem.get(m, 35n) == Nt.Wd.num{i} : Nt.Wd}, +few: Gc.Lt(i, Wo.Turns.most())) -> Ends(b, n, f, i, m, r, g, a, q, fs, Nt.Ins.run(1n+q, Wo.Collect.then(Wo.Code.alloc(b), n, Rt.L(4n+n)), ls, Cr.St(m, r, g), fs)):
  +pg = {fit.pages(n, f, r, g, a, ls, end, fit) : {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  +le = {fit.low(n, f, r, g, a, ls, end, fit) : Gc.Le(40n, end)}
  +hp = Gc.Regs.hp(r)
  +m2 = Low(m, hp, i)
  +ex = {turn.exp(bn, 1n+i, m2, r, g, ls, end, pg, le, nil, Me.get.same(Nt.Wds.set(m, 39n, Nt.Wd.adr{hp}), 35n, Nt.Wd.num{1n+i})) : {Nt.State.exp(Cr.St(m2, r, g), Turn.exp(), ls) == Some{Nt.Wd.num{Pick(bn, 1n+i)}} : Maybe<&2, Nt.Wd>}}
  ran.ends(b, n, f, i, m, r, g, a, q, fs, ls, then.with(b, n, f, i, m, r, g, a, q, fs, ls, end, pg, le, hi, few,
    last.does(Nat.is_lt(Pick(bn, 1n+i), Wo.Turns.most()), b, n, f, i, bn, m, r, g, a, q, fs, ls, end, fit, {==}, turn.test(bn, 1n+i, m2, r, g, ls, ex))))

# The code before the collection
# ------------------------------

# how many words the call made, which is at most 2^30
def Small(+k: Nat) -> Data:
  Gc.Le(k, U32.to_nat(1073741824))

def First.exp() -> Nt.Exp:
  Nt.Exp.if{Nt.Test.eq{}, Ma.Low.get(Wo.Busy.at()), Rt.N(1n), Ma.Exp.least(Wo.Exp.made(), 1073741824n), Rt.N(0n)}

# no call runs, or one that made k words up to the last collection, and those from the address a on
def Counted(+m: Ws(), +r: Gc.Regs) -> Data:
  Gc.Alt({Nt.Mem.get(m, 33n) == Nt.Wd.num{0n} : Nt.Wd}, Gc.And({Nt.Mem.get(m, 33n) == Nt.Wd.num{1n} : Nt.Wd}, Gc.And(Hp.Ex(Nat, k => Gc.And({Nt.Mem.get(m, 38n) == Nt.Wd.num{k} : Nt.Wd}, Small(k))),
    Hp.Ex(Nat, a => Gc.And({Nt.Mem.get(m, 39n) == Nt.Wd.adr{a} : Nt.Wd}, Gc.Le(a, Gc.Regs.hp(r)))))))

def low.exp(+m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +ls: Ws(), +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +a: Nat, +le: Gc.Le(1n+a, end), +w: Nt.Wd, +h: {Nt.Mem.get(m, a) == w : Nt.Wd}) -> {Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(a), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  %h : {Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(a), ls) == Some{_} : Maybe<&2, Nt.Wd>}
  O.load(m, Hp.Eng.pages(g), end, a, 0n, pg, le)

def Least(c: Bool, +x: Nat) -> Nat:
  match c:
    case True{}:
      x
    case False{}:
      1073741824n

def least.run(c: Bool, +x: Nat) -> {Nt.Exp.if.run(Some{c}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{1073741824n}}) == Some{Nt.Wd.num{Least(c, x)}} : Maybe<&2, Nt.Wd>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def most.is() -> {1073741824n == U32.to_nat(1073741824) : Nat}:
  Pw.number(1073741824n, Nat.add(Nat.add(6n, 12n), 12n), 1073741824, Pw.product(Nat.add(6n, 12n), 12n, 262144n, 4096n, Pw.product(6n, 12n, 64n, 4096n, {==}, {==}), {==}), {==}, {==})

# a is n by another name
def small.at(+n: Nat, +a: Nat, e: {n == a : Nat}, h: Small(n)) -> Small(a):
  %e : Small(_)
  h

def small.lt(+x: Nat, h: {Nat.is_lt(x, 1073741824n) == True{} : Bool}) -> Small(x):
  %most.is() : Gc.Le(x, _)
  K.le.trans(x, 1n+x, 1073741824n, L.le.up(1n, x), K.lt.le(x, 1073741824n, h))

def small.most(-u: Unit) -> Small(1073741824n):
  %most.is() : Gc.Le(1073741824n, _)
  K.le.refl(1073741824n)

def least.small(c: Bool, +x: Nat, +h: {Nat.is_lt(x, 1073741824n) == c : Bool}) -> Small(Least(c, x)):
  match c h:
    case True{} +h:
      small.at(x, Least(True{}, x), {==}, small.lt(x, h))
    case False{} _:
      small.at(1073741824n, Least(False{}, x), {==}, small.most(Unit{}))

def First(+m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +ls: Ws()) -> Data:
  Hp.Ex(Nat, k => Gc.And({Nt.State.exp(Cr.St(m, r, g), First.exp(), ls) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, Small(k)))

# with x words
def first.least(+m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +ls: Ws(), +x: Nat, +h33: {Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(33n), ls) == Some{Nt.Wd.num{1n}} : Maybe<&2, Nt.Wd>}, +hx: {Nt.State.exp(Cr.St(m, r, g), Wo.Exp.made(), ls) == Some{Nt.Wd.num{x}} : Maybe<&2, Nt.Wd>}) -> First(m, r, g, ls):
  +c = Nat.is_lt(x, 1073741824n)
  (Least(c, x), ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(33n), ls), Some{Nt.Wd.num{1n}}, h33) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, _, Some{Nt.Wd.num{1n}}), Nt.State.exp(Cr.St(m, r, g), Ma.Exp.least(Wo.Exp.made(), 1073741824n), ls), Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{Least(c, x)}} : Maybe<&2, Nt.Wd>};
    %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Wo.Exp.made(), ls), Some{Nt.Wd.num{x}}, hx) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.num{1073741824n}}), _, Some{Nt.Wd.num{1073741824n}}) == Some{Nt.Wd.num{Least(c, x)}} : Maybe<&2, Nt.Wd>};
      least.run(c, x)), least.small(c, x, {==})))

def made.sum(+k: Nat, +s: Nat, +hp: Nat, +end: Nat, +sm: Small(k), +le: Gc.Le(s, hp), +he: Gc.Le(hp, end)) -> Gc.Le(Nat.add(s, k), Nat.add(U32.to_nat(Gc.Ask.most()), Nat.add(end, end))):
  %K.add.comm(k, s) : Gc.Le(_, Nat.add(U32.to_nat(Gc.Ask.most()), Nat.add(end, end)))
  Ft.near.sum(k, s, U32.to_nat(Gc.Ask.most()), end, Ft.ask.le(k, sm), K.le.trans(s, hp, end, le, he))

def made.exp(+m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +ls: Ws(), +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +le: Gc.Le(40n, end), +he: Gc.Le(Gc.Regs.hp(r), end), +k: Nat, +h38: {Nt.Mem.get(m, 38n) == Nt.Wd.num{k} : Nt.Wd}, +sm: Small(k), +a: Nat, +h39: {Nt.Mem.get(m, 39n) == Nt.Wd.adr{a} : Nt.Wd}, +la: Gc.Le(a, Gc.Regs.hp(r))) ->
  {Nt.State.exp(Cr.St(m, r, g), Wo.Exp.made(), ls) == Some{Nt.Wd.num{Nat.add(Nat.sub(Gc.Regs.hp(r), a), k)}} : Maybe<&2, Nt.Wd>}:
  +hp = Gc.Regs.hp(r)
  +s = Nat.sub(hp, a)
  +sh = {K.sub.le(hp, a) : Gc.Le(s, hp)}
  +l38 = low.exp(m, r, g, ls, end, pg, 38n, K.le.trans(39n, 40n, end, {==}, le), Nt.Wd.num{k}, h38)
  +l39 = low.exp(m, r, g, ls, end, pg, 39n, le, Nt.Wd.adr{a}, h39)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(38n), ls), Some{Nt.Wd.num{k}}, l38) : {Nt.Exp.op.run(Nt.Op.add{}, _, Nt.Exp.op.run(Nt.Op.span{}, Nt.State.exp(Cr.St(m, r, g), Rt.Reg(Nt.Reg.hp()), ls), Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(39n), ls))) == Some{Nt.Wd.num{Nat.add(s, k)}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Rt.Reg(Nt.Reg.hp()), ls), Some{Nt.Wd.adr{hp}}, hp.exp(m, r, g, ls)) : {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{k}}, Nt.Exp.op.run(Nt.Op.span{}, _, Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(39n), ls))) == Some{Nt.Wd.num{Nat.add(s, k)}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(39n), ls), Some{Nt.Wd.adr{a}}, l39) : {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{k}}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{hp}}, _)) == Some{Nt.Wd.num{Nat.add(s, k)}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{hp}, Nt.Wd.adr{a}), Some{Nt.Wd.num{s}}, O.span(hp, a, la, Ft.below(s, end, cap, K.le.trans(s, hp, end, sh, he)))) : {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{k}}, _) == Some{Nt.Wd.num{Nat.add(s, k)}} : Maybe<&2, Nt.Wd>}
  O.add(k, s, Ft.near(Nat.add(s, k), end, cap, made.sum(k, s, hp, end, sm, sh, he)))

# LEMMA: what the code before the collection writes in the word 38
def first.exp(+m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +ls: Ws(), +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +le: Gc.Le(40n, end), +he: Gc.Le(Gc.Regs.hp(r), end), h: Counted(m, r)) -> First(m, r, g, ls):
  match h:
    case Inl{+z}:
      (0n, ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Ma.Low.get(33n), ls), Some{Nt.Wd.num{0n}}, low.exp(m, r, g, ls, end, pg, 33n, K.le.trans(34n, 40n, end, {==}, le), Nt.Wd.num{0n}, z)) :
        {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, _, Some{Nt.Wd.num{1n}}), Nt.State.exp(Cr.St(m, r, g), Ma.Exp.least(Wo.Exp.made(), 1073741824n), ls), Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}; {==}), K.le.of_zero(U32.to_nat(1073741824))))
    case Inr{Tuple{+o, Tuple{Tuple{+k, Tuple{+h38, +sm}}, Tuple{+a, Tuple{+h39, +la}}}}}:
      first.least(m, r, g, ls, Nat.add(Nat.sub(Gc.Regs.hp(r), a), k), low.exp(m, r, g, ls, end, pg, 33n, K.le.trans(34n, 40n, end, {==}, le), Nt.Wd.num{1n}, o), made.exp(m, r, g, ls, end, pg, cap, le, he, k, h38, sm, a, h39, la))
