# roles: from the save of the roots to their load
# ===============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_code.bend as Cd
import ../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../slots.bend as Ss
import ../collect.bend as Co
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./collect_run.bend as Cr

def Ws() -> Data:
  List<&2, Nt.Wd>

# Locals
# ------

def Is(+ls: Ws(), +j: Nat, +w: Nt.Wd) -> Data:
  {Nt.Wds.get(ls, j) == Some{w} : Maybe<&2, Nt.Wd>}

# a new local changes none
def is.snoc(ls: Ws(), +x: Nt.Wd, j: Nat, +w: Nt.Wd, h: Is(ls, j, w)) -> Is(Nt.Wds.snoc(ls, x), j, w):
  match ls j h:
    case Nil{} 0n h:
      K.none.some(Nt.Wd, Is([x], 0n, w), w, h)
    case Nil{} 1n+(+p) h:
      K.none.some(Nt.Wd, Is([x], 1n+p, w), w, h)
    case Con{_, _} 0n h:
      h
    case Con{_, +rest} 1n+(+p) h:
      is.snoc(rest, x, p, w, h)

def is.last(ls: Ws(), +x: Nt.Wd) -> Is(Nt.Wds.snoc(ls, x), Nv.Wds.length(ls), x):
  match ls:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      is.last(rest, x)

def len.snoc(ls: Ws(), +x: Nt.Wd) -> {Nv.Wds.length(Nt.Wds.snoc(ls, x)) == 1n+Nv.Wds.length(ls) : Nat}:
  match ls:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(Nt.Wds.snoc(rest, x)), 1n+Nv.Wds.length(rest), len.snoc(rest, x))

# the locals after the save, and after the collection
def Ls1(+ls: Ws()) -> Ws():
  Nt.Wds.snoc(ls, Nt.Wd.num{0n})

def Ls2(+ls: Ws(), +w: Nt.Wd) -> Ws():
  Nt.Wds.snoc(Ls1(ls), w)

def is.two(+ls: Ws(), +j: Nat, +w: Nt.Wd, +e: {Nv.Wds.length(ls) == 1n+j : Nat}) -> Is(Ls2(ls, w), 2n+j, w):
  +e2 = {Equal.trans(Nat, Nv.Wds.length(Ls1(ls)), 1n+Nv.Wds.length(ls), 2n+j, len.snoc(ls, Nt.Wd.num{0n}), Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(ls), 1n+j, e)) : {Nv.Wds.length(Ls1(ls)) == 2n+j : Nat}}
  %e2 : Is(Ls2(ls, w), _, w)
  is.last(Ls1(ls), w)

# The address of the roots of the role
# ------------------------------------

# the local j, and n words more; a function without words (plain) takes the local as it is
def At(plain: Bool, +j: Nat, +n: Nat) -> Nt.Exp:
  match plain:
    case True{}:
      Rt.L(j)
    case False{}:
      Rt.Plus(Rt.L(j), Rt.N(n))

def At.fine(plain: Bool, +n: Nat) -> Data:
  match plain:
    case True{}:
      {n == 0n : Nat}
    case False{}:
      Unit

def at.adr(plain: Bool, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ls: Ws(), +j: Nat, +n: Nat, +a: Nat, fine: At.fine(plain, n), +f: {Nt.Nat.fits(Nat.add(n, a)) == True{} : Bool}, +h: Is(ls, j, Nt.Wd.adr{a})) -> Cr.Adr(m, r, g, ls, At(plain, j, n), Nat.add(n, a)):
  match plain fine:
    case True{} +e:
      %Equal.sym(Nat, n, 0n, e) : Cr.Adr(m, r, g, ls, Rt.L(j), Nat.add(_, a))
      h
    case False{} _:
      Cr.adr.plus(m, r, g, ls, Rt.L(j), a, n, h, f)

# The code
# --------

# v: what the function gives when there is no more memory
def Code.found(plain: Bool, +j: Nat, +n: Nat, +s: Ss.Slots, +v: Nt.Wd, +c: Nt.Ins) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(2n+j), Rt.Ret(v), Co.Roots.load(s, At(plain, 2n+j, n), c))

def Code.tidy(plain: Bool, +j: Nat, +n: Nat, +s: Ss.Slots, +room: Nt.Exp, +v: Nt.Wd, +c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.tidy(), [Rt.L(j), Co.Roots.size(n), room, Rt.Reg(Nt.Reg.full())], Code.found(plain, j, n, s, v, c)}

def Code(+plain: Bool, +j: Nat, +n: Nat, +s: Ss.Slots, +room: Nt.Exp, +v: Nt.Wd, +c: Nt.Ins) -> Nt.Ins:
  Co.Roots.save(s, At(plain, j, n), Code.tidy(plain, j, n, s, room, v, c))

# how many words the roots have
def Size(+n: Nat, +u: Nat) -> Nat:
  1n+Nat.add(n, u)

def size.exp(+m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ls: Ws(), +n: Nat, +u: Nat, +end: Nat, +ends: Cr.Ends(g, end), +l32: Sp.Le(32n, end), +used: T.Used(m, u), +le: Sp.Le(Size(n, u), end)) ->
  {Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(n), ls) == Some{Nt.Wd.num{Size(n, u)}} : Maybe<&2, Nt.Wd>}:
  +pg = L.fst({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends)
  +cap = {L.snd({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends) : Ft.Cap(Sp.Pages.most(), end)}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Cr.St(m, r, g), Ss.Exp.used(), ls), Some{Nt.Wd.num{u}}, R.used.exp(m, r, g, end, pg, l32, u, ls, used)) : {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{1n+n}}) == Some{Nt.Wd.num{Size(n, u)}} : Maybe<&2, Nt.Wd>}
  O.add(u, 1n+n, Ft.below(Size(n, u), end, cap, le))

# what the two runs need
def Fine(+q: Nat, +fs: Cr.Fs(), +s: Ss.Slots, +u: Nat) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}, Sp.And(Sp.Le(32n, Ss.Slots.values(s)), Sp.Le(1n+u, q)))

# the roots of the role are at a, and end below end
def Placed(+s: Ss.Slots, +n: Nat, +u: Nat, +a: Nat, +end: Nat) -> Data:
  Sp.And(Sp.Le(Nat.add(u, Ss.Slots.values(s)), a), Sp.Le(Nat.add(Size(n, u), a), end))

def placed.end(+n: Nat, +u: Nat, +a: Nat, +end: Nat, +h: Sp.Le(Nat.add(Size(n, u), a), end)) -> Sp.Le(Nat.add(u, 1n+Nat.add(n, a)), end):
  L.lin([n, u, a, end], L.P{L.V{1n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}}, L.V{3n}, [L.F{L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.V{3n}}], (h, Unit{}), {==})

def placed.first(+n: Nat, +u: Nat, +a: Nat, +end: Nat, +h: Sp.Le(Nat.add(Size(n, u), a), end)) -> Sp.Le(Nat.add(n, a), end):
  L.lin([n, u, a, end], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.V{3n}}], (h, Unit{}), {==})

# The save, and the call
# ----------------------

def tidy.exps(+m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ls: Ws(), +j: Nat, +n: Nat, +u: Nat, +room: Nt.Exp, +a: Nat, +top: Nat, ej: Is(ls, j, Nt.Wd.adr{top}), es: {Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(n), ls) == Some{Nt.Wd.num{Size(n, u)}} : Maybe<&2, Nt.Wd>},
  er: {Nt.State.exp(Cr.St(m, r, g), room, ls) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(Cr.St(m, r, g), [Rt.L(j), Co.Roots.size(n), room, Rt.Reg(Nt.Reg.full())], ls) == Some{Ti.Words(top, Size(n, u), a, Rs.Regs.full(r))} : Maybe<&2, List<&2, Nt.Wd>>}:
  Cd.four(Nt.Wds.get(ls, j), Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(n), ls), Nt.State.exp(Cr.St(m, r, g), room, ls), Nt.State.exp(Cr.St(m, r, g), Rt.Reg(Nt.Reg.full()), ls), Nt.Wd.adr{top}, Nt.Wd.num{Size(n, u)}, Nt.Wd.num{a}, Nt.Wd.adr{Rs.Regs.full(r)}, ej, es, er, Cd.full.at(m, r, g, ls))

# the used slots after the save
def used.saved(+m: Ws(), +w: Nt.Wd, +p: Nat, +v: Nat, +u: Nat, +n: Nat, +l32: Sp.Le(32n, p), +h: T.Used(m, n)) -> T.Used(Cr.Saved(m, w, p, v, u), n):
  +m1 = Nt.Wds.set(m, p, w)
  Equal.trans(Nt.Wd, Nt.Mem.get(Cr.Saved(m, w, p, v, u), 31n), Nt.Mem.get(m1, 31n), Nt.Wd.num{n}, Me.get.low(Hp.Mem.words(u, m1, v), m1, 1n+p, 31n, K.le.trans(32n, p, 1n+p, l32, L.le.up(1n, p))), R.used.keep(m, p, w, n, l32, h))

# LEMMA: up to what the collection gives, the word w in the state t
def save.does(+plain: Bool, +q: Nat, +j: Nat, +n: Nat, +pf: At.fine(plain, n), +s: Ss.Slots, +room: Nt.Exp, +v: Nt.Wd, +c: Nt.Ins, +ls: Ws(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Cr.Fs(), +res: Nt.Res, +u: Nat, +fine: Fine(q, fs, s, u), +a: Nat, +top: Nat, +end: Nat, +ends: Cr.Ends(g, end), +pl: Placed(s, n, u, top, end),
  +used: T.Used(m, u), +ej: Is(ls, j, Nt.Wd.adr{top}), +er: {Nt.State.exp(Cr.St(Cr.Saved(m, Sp.Regs.next(r), Nat.add(n, top), Ss.Slots.values(s), u), r, g), room, Ls1(ls)) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}, +w: Nt.Wd, +t: Nt.State,
  +run: {Ti.Tidy(q, top, Size(n, u), a, Rs.Regs.full(r), Cr.St(Cr.Saved(m, Sp.Regs.next(r), Nat.add(n, top), Ss.Slots.values(s), u), r, g), fs) == Nt.Res.ret{w, t} : Nt.Res}, rest: D.Does(Code.found(plain, j, n, s, v, c), q, Ls2(ls, w), t, fs, res)) ->
  D.Does(Code(plain, j, n, s, room, v, c), q, ls, Cr.St(m, r, g), fs, res):
  (found, (low, hq)) = fine
  (vt, te) = pl
  +p = Nat.add(n, top)
  +val = Ss.Slots.values(s)
  +w0 = Sp.Regs.next(r)
  +m1 = Cr.Saved(m, w0, p, val, u)
  +cap = {L.snd({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends) : Ft.Cap(Sp.Pages.most(), end)}
  +pe = placed.first(n, u, top, end, te)
  +fp = Ft.below(p, end, cap, pe)
  +l32 = K.le.trans(32n, val, top, low, K.le.trans(val, Nat.add(u, val), top, L.le.up(u, val), vt))
  +lp = K.le.trans(32n, top, p, l32, L.le.up(n, top))
  +j1 = is.snoc(ls, Nt.Wd.num{0n}, j, Nt.Wd.adr{top}, ej)
  Cr.roots.save(q, s, At(plain, j, n), Code.tidy(plain, j, n, s, room, v, c), ls, m, r, g, fs, found, res, p, u, end, ends, at.adr(plain, m, r, g, ls, j, n, top, pf, fp, ej), at.adr(plain, Nt.Wds.set(m, p, w0), r, g, ls, j, n, top, pf, fp, ej), used, low,
    K.le.trans(Nat.add(u, val), top, p, vt, L.le.up(n, top)), placed.end(n, u, top, end, te), hq,
    (Ti.Words(top, Size(n, u), a, Rs.Regs.full(r)), (w, (t, (tidy.exps(m1, r, g, Ls1(ls), j, n, u, room, a, top, j1,
      size.exp(m1, r, g, Ls1(ls), n, u, end, ends, K.le.trans(32n, p, end, lp, pe), used.saved(m, w0, p, val, u, u, lp, used), K.le.trans(Size(n, u), Nat.add(Size(n, u), top), end, K.le.add(Size(n, u), top), te)), er), (run, rest))))))

# LEMMA: there is no more memory
def none.does(+plain: Bool, +q: Nat, +j: Nat, +n: Nat, +s: Ss.Slots, +v: Nt.Wd, +c: Nt.Ins, +ls: Ws(), +el: {Nv.Wds.length(ls) == 1n+j : Nat}, t: Nt.State, +fs: Cr.Fs()) -> D.Does(Code.found(plain, j, n, s, v, c), q, Ls2(ls, Nt.Wd.none{}), t, fs, Nt.Res.ret{v, t}):
  match t:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      Inl{(Cd.test.get(Nt.Test.none{}, Nt.Wds.get(Ls2(ls, Nt.Wd.none{}), 2n+j), Nt.Wd.none{}, True{}, is.two(ls, j, Nt.Wd.none{}, el), {==}), (v, ({==}, {==})))}

# LEMMA: the roots are at b, and the code c goes on
def load.does(+plain: Bool, +q: Nat, +j: Nat, +n: Nat, +pf: At.fine(plain, n), +s: Ss.Slots, +v: Nt.Wd, +c: Nt.Ins, +ls: Ws(), +el: {Nv.Wds.length(ls) == 1n+j : Nat}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Cr.Fs(), +res: Nt.Res, +u: Nat, +fine: Fine(q, fs, s, u), +b: Nat, +end: Nat, +ends: Cr.Ends(g, end), +pl: Placed(s, n, u, b, end),
  +used: T.Used(m, u), rest: D.Does(c, q, Nt.Wds.snoc(Ls2(ls, Nt.Wd.adr{b}), Nt.Wd.num{0n}), Cr.St(Cr.Loaded(m, Nat.add(n, b), Ss.Slots.values(s), u), Hp.Regs.keep(r, Nt.Mem.get(m, Nat.add(n, b))), g), fs, res)) ->
  D.Does(Code.found(plain, j, n, s, v, c), q, Ls2(ls, Nt.Wd.adr{b}), Cr.St(m, r, g), fs, res):
  (found, (low, hq)) = fine
  (vt, te) = pl
  +l2 = Ls2(ls, Nt.Wd.adr{b})
  +p = Nat.add(n, b)
  +val = Ss.Slots.values(s)
  +cap = {L.snd({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends) : Ft.Cap(Sp.Pages.most(), end)}
  +fp = Ft.below(p, end, cap, placed.first(n, u, b, end, te))
  +eb = is.two(ls, j, Nt.Wd.adr{b}, el)
  Inr{(Cd.test.get(Nt.Test.none{}, Nt.Wds.get(l2, 2n+j), Nt.Wd.adr{b}, False{}, eb, {==}),
    Cr.roots.load(q, s, At(plain, 2n+j, n), c, l2, m, r, g, fs, found, res, p, u, end, ends, at.adr(plain, m, r, g, l2, 2n+j, n, b, pf, fp, eb), at.adr(plain, m, Hp.Regs.keep(r, Nt.Mem.get(m, p)), g, l2, 2n+j, n, b, pf, fp, eb), used, low,
      K.le.trans(Nat.add(u, val), b, p, vt, L.le.up(n, b)), placed.end(n, u, b, end, te), hq, rest))}
