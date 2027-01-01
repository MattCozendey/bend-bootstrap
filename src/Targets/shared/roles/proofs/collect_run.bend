# roles: the steps of a collection of a role
# ==========================================
#
# The parts of the functions of collect.bend, each as a run that ends with res when the code after it does.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Runtime/proofs/gc_back.bend as Bk
import ../slots.bend as Ss
import ../collect.bend as Co
import ./slots_table.bend as T
import ./slots_run.bend as R

def Ws() -> Data:
  List<&2, Nt.Wd>

def Fs() -> Data:
  List<&2, Nt.Fun>

def St(+m: Ws(), +r: Sp.Regs, +g: Hp.Eng) -> Nt.State:
  Hp.State.of(m, r, g)

# the memory of g ends at end
def Ends(+g: Hp.Eng, +end: Nat) -> Data:
  Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end))

# the expression e is the address a
def Adr(+m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ls: Ws(), +e: Nt.Exp, +a: Nat) -> Data:
  {Nt.State.exp(St(m, r, g), e, ls) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}

def adr.plus(+m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ls: Ws(), +e: Nt.Exp, +a: Nat, +n: Nat, h: Adr(m, r, g, ls, e, a), f: {Nt.Nat.fits(Nat.add(n, a)) == True{} : Bool}) -> Adr(m, r, g, ls, Rt.Plus(e, Rt.N(n)), Nat.add(n, a)):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(St(m, r, g), e, ls), Some{Nt.Wd.adr{a}}, h) : {Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{n}}) == Some{Nt.Wd.adr{Nat.add(n, a)}} : Maybe<&2, Nt.Wd>}
  O.plus(a, n, f)

def adr.zero(+m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ls: Ws(), +e: Nt.Exp, +a: Nat, h: Adr(m, r, g, ls, e, a)) -> {Nt.Wd.plus(Nt.State.exp(St(m, r, g), e, ls), 0n) == Some{a} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(St(m, r, g), e, ls), Some{Nt.Wd.adr{a}}, h) : {Nt.Wd.plus(_, 0n) == Some{a} : Maybe<&2, Nat>}
  {==}

def next.at(+m: Ws(), r: Sp.Regs, +g: Hp.Eng, +ls: Ws()) -> {Nt.State.exp(St(m, r, g), Rt.Reg(Nt.Reg.next()), ls) == Some{Sp.Regs.next(r)} : Maybe<&2, Nt.Wd>}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# The words of a function
# -----------------------

def save.does(vs: Ws(), +q: Nat, +j: Nat, +i: Nat, +c: Nt.Ins, +ls: Ws(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Fs(), +res: Nt.Res, +a: Nat, +end: Nat, +ends: Ends(g, end), +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
  h: Lo.Gets(ls, i, vs), +le: Sp.Le(Nat.add(Nv.Wds.length(vs), Nat.add(i, a)), end), +two: Sp.Le(2n, a), rest: D.Does(c, q, ls, St(Nt.Mem.put(vs, m, Nat.add(i, a)), r, g), fs, res)) -> D.Does(Rt.Ins.save(Nv.Wds.length(vs), Rt.L(j), i, c), q, ls, St(m, r, g), fs, res):
  match vs h:
    case Nil{} _:
      rest
    case Con{+v, +more} Tuple{e, h1}:
      +b = Nat.add(i, a)
      +k = Nv.Wds.length(more)
      +pg = L.fst({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends)
      (b, (v, (St(Nt.Wds.set(m, b, v), r, g), ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, at) : {Nt.Wd.plus(_, i) == Some{b} : Maybe<&2, Nat>}; {==}), (e,
        (O.store(m, r, g, end, b, v, pg, L.le.skip(1n, k, b, end, le), K.le.trans(2n, a, b, two, L.le.up(i, a))),
          save.does(more, q, j, 1n+i, c, ls, Nt.Wds.set(m, b, v), r, g, fs, res, a, end, ends, at, h1, L.le.slide(1n, k, b, end, le), two, rest)))))))

# The roots of the role
# ---------------------

# the memory with Reg.next at p, and the u values of the slots, which are at v, after it
def Saved(+m: Ws(), +w: Nt.Wd, +p: Nat, +v: Nat, +u: Nat) -> Ws():
  Cp.Copied(u, Nt.Wds.set(m, p, w), v, 1n+p)

def roots.save(+q: Nat, +s: Ss.Slots, +e: Nt.Exp, +c: Nt.Ins, +ls: Ws(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Fs(), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}, +res: Nt.Res, +p: Nat, +u: Nat, +end: Nat, +ends: Ends(g, end),
  +e0: Adr(m, r, g, ls, e, p), +e1: Adr(Nt.Wds.set(m, p, Sp.Regs.next(r)), r, g, ls, e, p), +used: T.Used(m, u), +low: Sp.Le(32n, Ss.Slots.values(s)), +vp: Sp.Le(Nat.add(u, Ss.Slots.values(s)), p), +pe: Sp.Le(Nat.add(u, 1n+p), end), +hq: Sp.Le(1n+u, q),
  rest: D.Does(c, q, Nt.Wds.snoc(ls, Nt.Wd.num{0n}), St(Saved(m, Sp.Regs.next(r), p, Ss.Slots.values(s), u), r, g), fs, res)) -> D.Does(Co.Roots.save(s, e, c), q, ls, St(m, r, g), fs, res):
  +w = Sp.Regs.next(r)
  +v = Ss.Slots.values(s)
  +m1 = Nt.Wds.set(m, p, w)
  +pg = L.fst({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends)
  +cap = {L.snd({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends) : Ft.Cap(Sp.Pages.most(), end)}
  +l32 = K.le.trans(32n, v, p, low, K.le.trans(v, Nat.add(u, v), p, L.le.up(u, v), vp))
  +p1 = K.le.trans(1n+p, Nat.add(u, 1n+p), end, L.le.up(u, 1n+p), pe)
  +fp = Ft.below(1n+p, end, cap, p1)
  +two = K.le.trans(2n, 32n, p, {==}, l32)
  (p, (w, (St(m1, r, g), (adr.zero(m, r, g, ls, e, p, e0), (next.at(m, r, g, ls), (O.store(m, r, g, end, p, w, pg, p1, two),
    ([Nt.Wd.adr{v}, Nt.Wd.adr{1n+p}, Nt.Wd.num{u}], (Nt.Wd.num{0n}, (St(Saved(m, w, p, v, u), r, g),
      (Cp.three(Some{Nt.Wd.adr{v}}, Nt.State.exp(St(m1, r, g), Rt.Plus(e, Rt.N(1n)), ls), Nt.State.exp(St(m1, r, g), Ss.Exp.used(), ls), Nt.Wd.adr{v}, Nt.Wd.adr{1n+p}, Nt.Wd.num{u}, {==}, adr.plus(m1, r, g, ls, e, p, 1n, e1, fp),
          R.used.exp(m1, r, g, end, pg, K.le.trans(32n, p, end, l32, K.le.trans(p, 1n+p, end, L.le.up(1n, p), p1)), u, ls, R.used.keep(m, p, w, u, l32, used))),
        (Cp.copy.run(q, u, m1, r, g, fs, found, v, 1n+p, end, pg, cap, (K.le.trans(Nat.add(u, v), p, 1n+p, vp, L.le.up(1n, p)), pe), K.le.trans(2n, p, 1n+p, two, L.le.up(1n, p)), hq), rest)))))))))))

# the memory with the u values from 1 + p on back at v
def Loaded(+m: Ws(), +p: Nat, +v: Nat, +u: Nat) -> Ws():
  Cp.Copied(u, m, 1n+p, v)

def set.does(+m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd, +c: Nt.Ins, +q: Nat, +ls: Ws(), +fs: Fs(), +res: Nt.Res, h: D.Does(c, q, ls, St(m, Hp.Regs.keep(r, w), g), fs, res)) -> D.Does(c, q, ls, Nt.State.set(St(m, r, g), Nt.Reg.next(), w), fs, res):
  %Equal.sym(Nt.State, Nt.State.set(St(m, r, g), Nt.Reg.next(), w), St(m, Hp.Regs.keep(r, w), g), Hp.set.next(m, r, g, w)) : D.Does(c, q, ls, _, fs, res)
  h

def roots.load(+q: Nat, +s: Ss.Slots, +e: Nt.Exp, +c: Nt.Ins, +ls: Ws(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Fs(), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}, +res: Nt.Res, +p: Nat, +u: Nat, +end: Nat, +ends: Ends(g, end),
  +e0: Adr(m, r, g, ls, e, p), +e1: Adr(m, Hp.Regs.keep(r, Nt.Mem.get(m, p)), g, ls, e, p), +used: T.Used(m, u), +low: Sp.Le(32n, Ss.Slots.values(s)), +vp: Sp.Le(Nat.add(u, Ss.Slots.values(s)), p), +pe: Sp.Le(Nat.add(u, 1n+p), end), +hq: Sp.Le(1n+u, q),
  rest: D.Does(c, q, Nt.Wds.snoc(ls, Nt.Wd.num{0n}), St(Loaded(m, p, Ss.Slots.values(s), u), Hp.Regs.keep(r, Nt.Mem.get(m, p)), g), fs, res)) -> D.Does(Co.Roots.load(s, e, c), q, ls, St(m, r, g), fs, res):
  +w = Nt.Mem.get(m, p)
  +v = Ss.Slots.values(s)
  +r1 = Hp.Regs.keep(r, w)
  +pg = L.fst({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends)
  +cap = {L.snd({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends) : Ft.Cap(Sp.Pages.most(), end)}
  +l32 = K.le.trans(32n, v, p, low, K.le.trans(v, Nat.add(u, v), p, L.le.up(u, v), vp))
  +p1 = K.le.trans(1n+p, Nat.add(u, 1n+p), end, L.le.up(u, 1n+p), pe)
  +fp = Ft.below(1n+p, end, cap, p1)
  +body = {Nt.Ins.call{Rt.Rt.copy(), [Rt.Plus(e, Rt.N(1n)), Rt.A(v), Ss.Exp.used()], c} : Nt.Ins}
  (w, ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(St(m, r, g), e, ls), Some{Nt.Wd.adr{p}}, e0) : {Nt.Exp.load.run(m, Hp.Eng.pages(g), _, 0n) == Some{w} : Maybe<&2, Nt.Wd>}; O.load(m, Hp.Eng.pages(g), end, p, 0n, pg, p1)),
    set.does(m, r, g, w, body, q, ls, fs, res, ([Nt.Wd.adr{1n+p}, Nt.Wd.adr{v}, Nt.Wd.num{u}], (Nt.Wd.num{0n}, (St(Loaded(m, p, v, u), r1, g),
      (Cp.three(Nt.State.exp(St(m, r1, g), Rt.Plus(e, Rt.N(1n)), ls), Some{Nt.Wd.adr{v}}, Nt.State.exp(St(m, r1, g), Ss.Exp.used(), ls), Nt.Wd.adr{1n+p}, Nt.Wd.adr{v}, Nt.Wd.num{u}, adr.plus(m, r1, g, ls, e, p, 1n, e1, fp), {==},
          R.used.exp(m, r1, g, end, pg, K.le.trans(32n, p, end, l32, K.le.trans(p, 1n+p, end, L.le.up(1n, p), p1)), u, ls, used)),
        (Bk.back.run(q, u, m, r1, g, fs, found, 1n+p, v, end, pg, cap, (K.le.trans(Nat.add(u, v), p, 1n+p, vp, L.le.up(1n, p)), pe), K.le.trans(2n, 32n, v, {==}, low), hq), rest))))))))
