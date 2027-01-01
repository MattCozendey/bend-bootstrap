# roles: a helper notes what became of a call
# ===========================================
#
# The code of Fun.pack after the writer: a note, with an entry when there is a block, and then the next call that is done.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../codec.bend as Cd
import ../main.bend as Ma
import ../worker.bend as Wk
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./said_put.bend as Sp
import ./said_ask.bend as Sa
import ./offer_fields.bend as Of
import ./pack_write.bend as Pw
import ./pack_words.bend as Pd

# The code
# --------

def Key() -> Nt.Exp:
  Rt.Op1(Nt.Op.u32_of_num{}, Rt.L(5n))

def Ticket() -> Nt.Exp:
  Nt.Exp.load{Rt.L(0n), 2n}

def Next.none(+b: Nat) -> Nt.Ins:
  Rt.Go(Wk.Code.pack(b), [Nt.Exp.load{Rt.L(0n), 1n}, Wk.Exp.back(Rt.L(1n), 2n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)])

def None.code(+b: Nat) -> Nt.Ins:
  Wk.Words.store([Cd.Exp.u32(5), Ticket()], Wk.Exp.back(Rt.L(1n), 2n), 0n, Next.none(b))

def Next.ready(+b: Nat) -> Nt.Ins:
  Rt.Go(Wk.Code.pack(b), [Nt.Exp.load{Rt.L(0n), 1n}, Wk.Exp.back(Rt.L(1n), 3n), Rt.Plus(Rt.L(2n), Rt.N(5n)), Rt.Plus(Rt.L(3n), Rt.Op1(Nt.Op.words{}, Rt.L(7n))), Rt.L(4n), Wk.Exp.inc(Rt.L(5n))])

def Entry() -> List<&2, Nt.Exp>:
  [Wk.Exp.address(Rt.L(3n)), Wk.Exp.length(Rt.L(7n)), Cd.Exp.u32(2), Key(), Cd.Exp.u32(0)]

def Ready.code(+b: Nat) -> Nt.Ins:
  Wk.Words.store([Cd.Exp.u32(4), Ticket(), Key()], Wk.Exp.back(Rt.L(1n), 3n), 0n, Wk.Words.store(Entry(), Rt.L(2n), 0n, Next.ready(b)))

def After(+b: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(7n), None.code(b), Ready.code(b))

# the run of Fun.pack
def Args(+w: Nt.Wd, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat) -> T.Mem():
  [w, Nt.Wd.adr{h}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}]

def Pack(+b: Nat, +q: Nat, +w: Nt.Wd, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.pack(b)}, Args(w, h, e, p, mid, k), R.St(m, r, g), fs)

def Locs(+a: Nat, +u: Bool, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat, +v: Nt.Wd) -> T.Mem():
  Nt.Wds.snoc(Pw.Locs(a, u, h, e, p, mid, k), v)

# Without a block
# ---------------

def None.nums(+t: U32) -> Rb.Us():
  [5, t]

def None.mem(+m: T.Mem(), +h: Nat, +t: U32) -> T.Mem():
  Nt.Mem.put(Pd.Wds(None.nums(t)), m, h)

# a word of the frame after a store past it
def load.at(+m: T.Mem(), +n: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +a: Nat, +u: Bool, +i: Nat, +tl: T.Mem(), +le: Gc.Le(1n+Nat.add(i, a), end), +same: {Nt.Mem.get(n, Nat.add(i, a)) == Nt.Mem.get(m, Nat.add(i, a)) : Nt.Wd}, +v: Nt.Wd, +h: {Nt.Mem.get(m, Nat.add(i, a)) == v : Nt.Wd}) ->
  {Nt.State.exp(R.St(n, r, g), Nt.Exp.load{Rt.L(0n), i}, Con{Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, tl}) == Some{v} : Maybe<&2, Nt.Wd>}:
  +ls = {Con{Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, tl} : T.Mem()}
  %h : {Nt.State.exp(R.St(n, r, g), Nt.Exp.load{Rt.L(0n), i}, ls) == Some{_} : Maybe<&2, Nt.Wd>}
  %same : {Nt.State.exp(R.St(n, r, g), Nt.Exp.load{Rt.L(0n), i}, ls) == Some{_} : Maybe<&2, Nt.Wd>}
  Pw.load.exp(n, r, g, end, pg, a, u, i, tl, le)

def back.exp(+h: Nat, +n: Nat, +b: Nat, +s: {Nat.sub(h, n) == b : Nat}, +le: Gc.Le(n, h), +f: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{h}, Nt.Wd.num{n}) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  %s : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{h}, Nt.Wd.num{n}) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
  O.minus(h, n, le, (%Equal.sym(Nat, Nat.sub(h, n), b, s) : {Nt.Nat.fits(_) == True{} : Bool}; f))

# LEMMA: the writer gave none. The head starts at 3 + h
def none.does(+b: Nat, +t: U32, +a: Nat, +u: Bool, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +before: Gc.Le(5n+a, h), +le: Gc.Le(3n+h, end),
  +ht: {Nt.Mem.get(m, 2n+a) == S.Wd.u32(t) : Nt.Wd}, +q: Nat, +fs: R.Funs()) ->
  Do.Does(After(b), q, Locs(a, u, 3n+h, e, p, mid, k, Nt.Wd.none{}), R.St(m, r, g), fs, Pack(b, q, Nt.Mem.get(m, 1n+a), 1n+h, e, p, mid, k, None.mem(m, 1n+h, t), r, g, fs)):
  +ls = Locs(a, u, 3n+h, e, p, mid, k, Nt.Wd.none{})
  +tl = {[Nt.Wd.adr{3n+h}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}, Nt.Wd.num{0n}, Nt.Wd.none{}] : T.Mem()}
  +x = {1n+h : Nat}
  +ws = Pd.Wds(None.nums(t))
  +m1 = {Nt.Wds.set(m, x, S.Wd.u32(5)) : T.Mem()}
  +n = None.mem(m, x, t)
  +xe = {K.le.trans(x, 3n+h, end, L.le.up(2n, x), le) : Gc.Le(x, end)}
  +fx = {Ft.below(x, end, cap, xe) : {Nt.Nat.fits(x) == True{} : Bool}}
  +ae = {K.le.trans(5n+a, 3n+h, end, K.le.trans(5n+a, h, 3n+h, before, L.le.up(3n, h)), le) : Gc.Le(5n+a, end)}
  +l2 = {K.le.trans(3n+a, h, x, K.le.trans(3n+a, 5n+a, h, L.le.up(2n, 3n+a), before), L.le.up(1n, h)) : Gc.Le(3n+a, x)}
  +l1 = {K.le.trans(2n+a, 3n+a, x, L.le.up(1n, 2n+a), l2) : Gc.Le(2n+a, x)}
  +s = {Nt.Exp.load{Rt.L(0n), 1n} : Nt.Exp}
  +w = Nt.Mem.get(m, 1n+a)
  +hx = {back.exp(3n+h, 2n, x, K.sub.zero(x), {==}, fx) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{3n+h}, Nt.Wd.num{2n}) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}}
  Inl{({==}, Pd.store.does([Cd.Exp.u32(5), Ticket()], ws, Wk.Exp.back(Rt.L(1n), 2n), 0n, x, Next.none(b), ls, m, r, g, end, pg, q, fs, Pack(b, q, w, x, e, p, mid, k, n, r, g, fs), Inr{(1n, (2n, (3n+h, ({==}, ({==}, (K.sub.zero(x), ({==}, fx)))))))},
    K.le.trans(2n, 3n+a, x, {==}, l2), le, (Of.u32.imm(5, R.St(m, r, g), ls), (load.at(m, m1, r, g, end, pg, a, u, 2n, tl, K.le.trans(3n+a, 5n+a, end, L.le.up(2n, 3n+a), ae), Me.get.other(m, x, 2n+a, S.Wd.u32(5), Me.ne.gt(x, 2n+a, l2)), S.Wd.u32(t), ht), Unit{})),
    (Args(w, x, e, p, mid, k), (Gl.cons.to(Nt.State.exp(R.St(n, r, g), s, ls), Nt.State.exps(R.St(n, r, g), [Wk.Exp.back(Rt.L(1n), 2n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)], ls), w, [Nt.Wd.adr{x}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}],
        load.at(m, n, r, g, end, pg, a, u, 1n, tl, K.le.trans(2n+a, 5n+a, end, L.le.up(3n, 2n+a), ae), Me.get.low(ws, m, x, 1n+a, l1), w, {==}),
        Gl.cons.to(Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{3n+h}, Nt.Wd.num{2n}), Some{[Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}]}, Nt.Wd.adr{x}, [Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}], hx, {==})), {==}))))}

# With one
# --------

def Ready.nums(+t: U32, +k: Nat) -> Rb.Us():
  [4, t, U32.from_nat(k)]

def Entry.nums(+p: Nat, +l: Nat, +k: Nat) -> Rb.Us():
  [U32.from_nat(Nat.mul(8n, p)), U32.from_nat(l), 2, U32.from_nat(k), 0]

def Ready.mem(+m: T.Mem(), +h: Nat, +e: Nat, +t: U32, +p: Nat, +l: Nat, +k: Nat) -> T.Mem():
  Nt.Mem.put(Pd.Wds(Entry.nums(p, l, k)), Nt.Mem.put(Pd.Wds(Ready.nums(t, k)), m, h), e)

def ready.note(+b: Nat, +t: U32, +a: Nat, +u: Bool, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat, +l: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +before: Gc.Le(5n+a, h), +le: Gc.Le(3n+h, e), +ep: Gc.Le(5n+e, end), +pe: Gc.Le(1n+Nat.add(Nt.Byte.words(l), p), end),
  +ht: {Nt.Mem.get(m, 2n+a) == S.Wd.u32(t) : Nt.Wd}, +fl: {Nt.Nat.fits(l) == True{} : Bool}, +fk: {Nt.Nat.fits(1n+k) == True{} : Bool}, +f0: {Nt.Nat.fits(k) == True{} : Bool}, +q: Nat, +fs: R.Funs()) -> Pd.Gives([Cd.Exp.u32(4), Ticket(), Key()], Pd.Wds(Ready.nums(t, k)), Locs(a, u, 3n+h, e, p, mid, k, Nt.Wd.num{l}), m, r, g, h):
  +ls = Locs(a, u, 3n+h, e, p, mid, k, Nt.Wd.num{l})
  +tl = {[Nt.Wd.adr{3n+h}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}, Nt.Wd.num{0n}, Nt.Wd.num{l}] : T.Mem()}
  +v = {U32.from_nat(k) : U32}
  +j = Nt.Byte.words(l)
  +p2 = {Nat.add(j, p) : Nat}
  +ws = Pd.Wds(Ready.nums(t, k))
  +vs = Pd.Wds(Entry.nums(p, l, k))
  +m1 = {Nt.Wds.set(m, h, S.Wd.u32(4)) : T.Mem()}
  +m2 = {Nt.Wds.set(m1, 1n+h, S.Wd.u32(t)) : T.Mem()}
  +n = {Nt.Mem.put(ws, m, h) : T.Mem()}
  +n1 = {Nt.Wds.set(n, e, S.Wd.u32(U32.from_nat(Nat.mul(8n, p)))) : T.Mem()}
  +n2 = {Nt.Wds.set(n1, 1n+e, S.Wd.u32(U32.from_nat(l))) : T.Mem()}
  +n3 = {Nt.Wds.set(n2, 2n+e, S.Wd.u32(2)) : T.Mem()}
  +n4 = {Nt.Wds.set(n3, 3n+e, S.Wd.u32(v)) : T.Mem()}
  +o = Ready.mem(m, h, e, t, p, l, k)
  +ee = {K.le.trans(e, 5n+e, end, L.le.up(5n, e), ep) : Gc.Le(e, end)}
  +he = {K.le.trans(3n+h, e, end, le, ee) : Gc.Le(3n+h, end)}
  +fh = {Ft.below(h, end, cap, K.le.trans(h, 3n+h, end, L.le.up(3n, h), he)) : {Nt.Nat.fits(h) == True{} : Bool}}
  +ae = {K.le.trans(5n+a, 3n+h, end, K.le.trans(5n+a, h, 3n+h, before, L.le.up(3n, h)), he) : Gc.Le(5n+a, end)}
  +l2 = {K.le.trans(3n+a, 5n+a, h, L.le.up(2n, 3n+a), before) : Gc.Le(3n+a, h)}
  +l1 = {K.le.trans(2n+a, 3n+a, h, L.le.up(1n, 2n+a), l2) : Gc.Le(2n+a, h)}
  +h2 = {K.le.trans(2n, 3n+a, h, {==}, l2) : Gc.Le(2n, h)}
  +hx = {K.le.trans(h, 3n+h, e, L.le.up(3n, h), le) : Gc.Le(h, e)}
  +p1 = {K.le.trans(1n+p, 1n+p2, end, L.le.up(j, p), pe) : Gc.Le(1n+p, end)}
  +fp = {Ft.below(p, end, cap, K.le.trans(p, 1n+p, end, L.le.up(1n, p), p1)) : {Nt.Nat.fits(p) == True{} : Bool}}
  +fp2 = {Ft.below(p2, end, cap, K.le.trans(p2, 1n+p2, end, L.le.up(1n, p2), pe)) : {Nt.Nat.fits(p2) == True{} : Bool}}
  +fj = {Ft.below(j, end, cap, K.le.trans(j, 1n+p2, end, L.lin([j, p], L.V{0n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), pe)) : {Nt.Nat.fits(j) == True{} : Bool}}
  +fm = {Sa.eight.fits(p, Ft.eight(p, end, cap, p1)) : {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}}
  +w = Nt.Mem.get(m, 1n+a)
  +hb = {back.exp(3n+h, 3n, h, K.sub.zero(h), K.le.of_zero(h), fh) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{3n+h}, Nt.Wd.num{3n}) == Some{Nt.Wd.adr{h}} : Maybe<&2, Nt.Wd>}}
  +g1 = {Equal.trans(Nt.Wd, Nt.Mem.get(o, 1n+a), Nt.Mem.get(n, 1n+a), w, Me.get.low(vs, n, e, 1n+a, K.le.trans(2n+a, h, e, l1, hx)), Me.get.low(ws, m, h, 1n+a, l1)) : {Nt.Mem.get(o, 1n+a) == w : Nt.Wd}}
  (Of.u32.imm(4, R.St(m, r, g), ls), (load.at(m, m1, r, g, end, pg, a, u, 2n, tl, K.le.trans(3n+a, 5n+a, end, L.le.up(2n, 3n+a), ae), Me.get.other(m, h, 2n+a, S.Wd.u32(4), Me.ne.gt(h, 2n+a, l2)), S.Wd.u32(t), ht), (Sp.u32.exp(m2, r, g, ls, Rt.L(5n), k, {==}, f0), Unit{})))

def ready.entry(+b: Nat, +t: U32, +a: Nat, +u: Bool, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat, +l: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +before: Gc.Le(5n+a, h), +le: Gc.Le(3n+h, e), +ep: Gc.Le(5n+e, end), +pe: Gc.Le(1n+Nat.add(Nt.Byte.words(l), p), end),
  +ht: {Nt.Mem.get(m, 2n+a) == S.Wd.u32(t) : Nt.Wd}, +fl: {Nt.Nat.fits(l) == True{} : Bool}, +fk: {Nt.Nat.fits(1n+k) == True{} : Bool}, +f0: {Nt.Nat.fits(k) == True{} : Bool}, +q: Nat, +fs: R.Funs()) -> Pd.Gives(Entry(), Pd.Wds(Entry.nums(p, l, k)), Locs(a, u, 3n+h, e, p, mid, k, Nt.Wd.num{l}), Nt.Mem.put(Pd.Wds(Ready.nums(t, k)), m, h), r, g, e):
  +ls = Locs(a, u, 3n+h, e, p, mid, k, Nt.Wd.num{l})
  +tl = {[Nt.Wd.adr{3n+h}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}, Nt.Wd.num{0n}, Nt.Wd.num{l}] : T.Mem()}
  +v = {U32.from_nat(k) : U32}
  +j = Nt.Byte.words(l)
  +p2 = {Nat.add(j, p) : Nat}
  +ws = Pd.Wds(Ready.nums(t, k))
  +vs = Pd.Wds(Entry.nums(p, l, k))
  +m1 = {Nt.Wds.set(m, h, S.Wd.u32(4)) : T.Mem()}
  +m2 = {Nt.Wds.set(m1, 1n+h, S.Wd.u32(t)) : T.Mem()}
  +n = {Nt.Mem.put(ws, m, h) : T.Mem()}
  +n1 = {Nt.Wds.set(n, e, S.Wd.u32(U32.from_nat(Nat.mul(8n, p)))) : T.Mem()}
  +n2 = {Nt.Wds.set(n1, 1n+e, S.Wd.u32(U32.from_nat(l))) : T.Mem()}
  +n3 = {Nt.Wds.set(n2, 2n+e, S.Wd.u32(2)) : T.Mem()}
  +n4 = {Nt.Wds.set(n3, 3n+e, S.Wd.u32(v)) : T.Mem()}
  +o = Ready.mem(m, h, e, t, p, l, k)
  +ee = {K.le.trans(e, 5n+e, end, L.le.up(5n, e), ep) : Gc.Le(e, end)}
  +he = {K.le.trans(3n+h, e, end, le, ee) : Gc.Le(3n+h, end)}
  +fh = {Ft.below(h, end, cap, K.le.trans(h, 3n+h, end, L.le.up(3n, h), he)) : {Nt.Nat.fits(h) == True{} : Bool}}
  +ae = {K.le.trans(5n+a, 3n+h, end, K.le.trans(5n+a, h, 3n+h, before, L.le.up(3n, h)), he) : Gc.Le(5n+a, end)}
  +l2 = {K.le.trans(3n+a, 5n+a, h, L.le.up(2n, 3n+a), before) : Gc.Le(3n+a, h)}
  +l1 = {K.le.trans(2n+a, 3n+a, h, L.le.up(1n, 2n+a), l2) : Gc.Le(2n+a, h)}
  +h2 = {K.le.trans(2n, 3n+a, h, {==}, l2) : Gc.Le(2n, h)}
  +hx = {K.le.trans(h, 3n+h, e, L.le.up(3n, h), le) : Gc.Le(h, e)}
  +p1 = {K.le.trans(1n+p, 1n+p2, end, L.le.up(j, p), pe) : Gc.Le(1n+p, end)}
  +fp = {Ft.below(p, end, cap, K.le.trans(p, 1n+p, end, L.le.up(1n, p), p1)) : {Nt.Nat.fits(p) == True{} : Bool}}
  +fp2 = {Ft.below(p2, end, cap, K.le.trans(p2, 1n+p2, end, L.le.up(1n, p2), pe)) : {Nt.Nat.fits(p2) == True{} : Bool}}
  +fj = {Ft.below(j, end, cap, K.le.trans(j, 1n+p2, end, L.lin([j, p], L.V{0n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), pe)) : {Nt.Nat.fits(j) == True{} : Bool}}
  +fm = {Sa.eight.fits(p, Ft.eight(p, end, cap, p1)) : {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}}
  +w = Nt.Mem.get(m, 1n+a)
  +hb = {back.exp(3n+h, 3n, h, K.sub.zero(h), K.le.of_zero(h), fh) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{3n+h}, Nt.Wd.num{3n}) == Some{Nt.Wd.adr{h}} : Maybe<&2, Nt.Wd>}}
  +g1 = {Equal.trans(Nt.Wd, Nt.Mem.get(o, 1n+a), Nt.Mem.get(n, 1n+a), w, Me.get.low(vs, n, e, 1n+a, K.le.trans(2n+a, h, e, l1, hx)), Me.get.low(ws, m, h, 1n+a, l1)) : {Nt.Mem.get(o, 1n+a) == w : Nt.Wd}}
  (Sa.address.exp(n, r, g, ls, Rt.L(3n), p, {==}, fp, fm), (Sp.u32.exp(n1, r, g, ls, Rt.L(7n), l, {==}, fl), (Of.u32.imm(2, R.St(n2, r, g), ls), (Sp.u32.exp(n3, r, g, ls, Rt.L(5n), k, {==}, f0), (Of.u32.imm(0, R.St(n4, r, g), ls), Unit{})))))

def ready.next(+b: Nat, +t: U32, +a: Nat, +u: Bool, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat, +l: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +before: Gc.Le(5n+a, h), +le: Gc.Le(3n+h, e), +ep: Gc.Le(5n+e, end), +pe: Gc.Le(1n+Nat.add(Nt.Byte.words(l), p), end),
  +ht: {Nt.Mem.get(m, 2n+a) == S.Wd.u32(t) : Nt.Wd}, +fl: {Nt.Nat.fits(l) == True{} : Bool}, +fk: {Nt.Nat.fits(1n+k) == True{} : Bool}, +f0: {Nt.Nat.fits(k) == True{} : Bool}, +q: Nat, +fs: R.Funs()) -> Do.Does(Next.ready(b), q, Locs(a, u, 3n+h, e, p, mid, k, Nt.Wd.num{l}), R.St(Ready.mem(m, h, e, t, p, l, k), r, g), fs, Pack(b, q, Nt.Mem.get(m, 1n+a), h, 5n+e, Nat.add(Nt.Byte.words(l), p), mid, 1n+k, Ready.mem(m, h, e, t, p, l, k), r, g, fs)):
  +ls = Locs(a, u, 3n+h, e, p, mid, k, Nt.Wd.num{l})
  +tl = {[Nt.Wd.adr{3n+h}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}, Nt.Wd.num{0n}, Nt.Wd.num{l}] : T.Mem()}
  +v = {U32.from_nat(k) : U32}
  +j = Nt.Byte.words(l)
  +p2 = {Nat.add(j, p) : Nat}
  +ws = Pd.Wds(Ready.nums(t, k))
  +vs = Pd.Wds(Entry.nums(p, l, k))
  +m1 = {Nt.Wds.set(m, h, S.Wd.u32(4)) : T.Mem()}
  +m2 = {Nt.Wds.set(m1, 1n+h, S.Wd.u32(t)) : T.Mem()}
  +n = {Nt.Mem.put(ws, m, h) : T.Mem()}
  +n1 = {Nt.Wds.set(n, e, S.Wd.u32(U32.from_nat(Nat.mul(8n, p)))) : T.Mem()}
  +n2 = {Nt.Wds.set(n1, 1n+e, S.Wd.u32(U32.from_nat(l))) : T.Mem()}
  +n3 = {Nt.Wds.set(n2, 2n+e, S.Wd.u32(2)) : T.Mem()}
  +n4 = {Nt.Wds.set(n3, 3n+e, S.Wd.u32(v)) : T.Mem()}
  +o = Ready.mem(m, h, e, t, p, l, k)
  +ee = {K.le.trans(e, 5n+e, end, L.le.up(5n, e), ep) : Gc.Le(e, end)}
  +he = {K.le.trans(3n+h, e, end, le, ee) : Gc.Le(3n+h, end)}
  +fh = {Ft.below(h, end, cap, K.le.trans(h, 3n+h, end, L.le.up(3n, h), he)) : {Nt.Nat.fits(h) == True{} : Bool}}
  +ae = {K.le.trans(5n+a, 3n+h, end, K.le.trans(5n+a, h, 3n+h, before, L.le.up(3n, h)), he) : Gc.Le(5n+a, end)}
  +l2 = {K.le.trans(3n+a, 5n+a, h, L.le.up(2n, 3n+a), before) : Gc.Le(3n+a, h)}
  +l1 = {K.le.trans(2n+a, 3n+a, h, L.le.up(1n, 2n+a), l2) : Gc.Le(2n+a, h)}
  +h2 = {K.le.trans(2n, 3n+a, h, {==}, l2) : Gc.Le(2n, h)}
  +hx = {K.le.trans(h, 3n+h, e, L.le.up(3n, h), le) : Gc.Le(h, e)}
  +p1 = {K.le.trans(1n+p, 1n+p2, end, L.le.up(j, p), pe) : Gc.Le(1n+p, end)}
  +fp = {Ft.below(p, end, cap, K.le.trans(p, 1n+p, end, L.le.up(1n, p), p1)) : {Nt.Nat.fits(p) == True{} : Bool}}
  +fp2 = {Ft.below(p2, end, cap, K.le.trans(p2, 1n+p2, end, L.le.up(1n, p2), pe)) : {Nt.Nat.fits(p2) == True{} : Bool}}
  +fj = {Ft.below(j, end, cap, K.le.trans(j, 1n+p2, end, L.lin([j, p], L.V{0n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), pe)) : {Nt.Nat.fits(j) == True{} : Bool}}
  +fm = {Sa.eight.fits(p, Ft.eight(p, end, cap, p1)) : {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}}
  +w = Nt.Mem.get(m, 1n+a)
  +hb = {back.exp(3n+h, 3n, h, K.sub.zero(h), K.le.of_zero(h), fh) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{3n+h}, Nt.Wd.num{3n}) == Some{Nt.Wd.adr{h}} : Maybe<&2, Nt.Wd>}}
  +g1 = {Equal.trans(Nt.Wd, Nt.Mem.get(o, 1n+a), Nt.Mem.get(n, 1n+a), w, Me.get.low(vs, n, e, 1n+a, K.le.trans(2n+a, h, e, l1, hx)), Me.get.low(ws, m, h, 1n+a, l1)) : {Nt.Mem.get(o, 1n+a) == w : Nt.Wd}}
  (Args(w, h, 5n+e, p2, mid, 1n+k), (Gl.cons.to(Nt.State.exp(R.St(o, r, g), Nt.Exp.load{Rt.L(0n), 1n}, ls), Nt.State.exps(R.St(o, r, g), [Wk.Exp.back(Rt.L(1n), 3n), Rt.Plus(Rt.L(2n), Rt.N(5n)), Rt.Plus(Rt.L(3n), Rt.Op1(Nt.Op.words{}, Rt.L(7n))), Rt.L(4n), Wk.Exp.inc(Rt.L(5n))], ls), w, [Nt.Wd.adr{h}, Nt.Wd.adr{5n+e}, Nt.Wd.adr{p2}, Nt.Wd.adr{mid}, Nt.Wd.num{1n+k}],
          load.at(m, o, r, g, end, pg, a, u, 1n, tl, K.le.trans(2n+a, 5n+a, end, L.le.up(3n, 2n+a), ae), g1, w, {==}),
          Gl.cons.to(Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{3n+h}, Nt.Wd.num{3n}), Nt.State.exps(R.St(o, r, g), [Rt.Plus(Rt.L(2n), Rt.N(5n)), Rt.Plus(Rt.L(3n), Rt.Op1(Nt.Op.words{}, Rt.L(7n))), Rt.L(4n), Wk.Exp.inc(Rt.L(5n))], ls), Nt.Wd.adr{h}, [Nt.Wd.adr{5n+e}, Nt.Wd.adr{p2}, Nt.Wd.adr{mid}, Nt.Wd.num{1n+k}], hb,
            Gl.cons.to(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{e}, Nt.Wd.num{5n}), Nt.State.exps(R.St(o, r, g), [Rt.Plus(Rt.L(3n), Rt.Op1(Nt.Op.words{}, Rt.L(7n))), Rt.L(4n), Wk.Exp.inc(Rt.L(5n))], ls), Nt.Wd.adr{5n+e}, [Nt.Wd.adr{p2}, Nt.Wd.adr{mid}, Nt.Wd.num{1n+k}], O.plus(e, 5n, Ft.below(5n+e, end, cap, ep)),
              Gl.cons.to(Nt.State.exp(R.St(o, r, g), Rt.Plus(Rt.L(3n), Rt.Op1(Nt.Op.words{}, Rt.L(7n))), ls), Nt.State.exps(R.St(o, r, g), [Rt.L(4n), Wk.Exp.inc(Rt.L(5n))], ls), Nt.Wd.adr{p2}, [Nt.Wd.adr{mid}, Nt.Wd.num{1n+k}],
                Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{p}}, Nt.Op.run(Nt.Op.words{}, Nt.Wd.num{l}, Nt.Wd.none{}), Nt.Wd.adr{p}, Nt.Wd.num{j}, Some{Nt.Wd.adr{p2}}, {==}, O.fit.yes(Nt.Wd.num{j}, Nt.Nat.fits(j), fj), O.plus(p, j, fp2)),
                Gl.cons.to(Some{Nt.Wd.adr{mid}}, Nt.State.exps(R.St(o, r, g), [Wk.Exp.inc(Rt.L(5n))], ls), Nt.Wd.adr{mid}, [Nt.Wd.num{1n+k}], {==}, Gl.cons.to(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{k}, Nt.Wd.num{1n}), Some{Nil{}}, Nt.Wd.num{1n+k}, Nil{}, O.add(k, 1n, fk), {==})))))), {==}))

# LEMMA: the writer gave a block of l bytes
def ready.does(+b: Nat, +t: U32, +a: Nat, +u: Bool, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat, +l: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +before: Gc.Le(5n+a, h), +le: Gc.Le(3n+h, e), +ep: Gc.Le(5n+e, end), +pe: Gc.Le(1n+Nat.add(Nt.Byte.words(l), p), end),
  +ht: {Nt.Mem.get(m, 2n+a) == S.Wd.u32(t) : Nt.Wd}, +fl: {Nt.Nat.fits(l) == True{} : Bool}, +fk: {Nt.Nat.fits(1n+k) == True{} : Bool}, +f0: {Nt.Nat.fits(k) == True{} : Bool}, +q: Nat, +fs: R.Funs()) ->
  Do.Does(After(b), q, Locs(a, u, 3n+h, e, p, mid, k, Nt.Wd.num{l}), R.St(m, r, g), fs, Pack(b, q, Nt.Mem.get(m, 1n+a), h, 5n+e, Nat.add(Nt.Byte.words(l), p), mid, 1n+k, Ready.mem(m, h, e, t, p, l, k), r, g, fs)):
  +ls = Locs(a, u, 3n+h, e, p, mid, k, Nt.Wd.num{l})
  +tl = {[Nt.Wd.adr{3n+h}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}, Nt.Wd.num{0n}, Nt.Wd.num{l}] : T.Mem()}
  +v = {U32.from_nat(k) : U32}
  +j = Nt.Byte.words(l)
  +p2 = {Nat.add(j, p) : Nat}
  +ws = Pd.Wds(Ready.nums(t, k))
  +vs = Pd.Wds(Entry.nums(p, l, k))
  +m1 = {Nt.Wds.set(m, h, S.Wd.u32(4)) : T.Mem()}
  +m2 = {Nt.Wds.set(m1, 1n+h, S.Wd.u32(t)) : T.Mem()}
  +n = {Nt.Mem.put(ws, m, h) : T.Mem()}
  +n1 = {Nt.Wds.set(n, e, S.Wd.u32(U32.from_nat(Nat.mul(8n, p)))) : T.Mem()}
  +n2 = {Nt.Wds.set(n1, 1n+e, S.Wd.u32(U32.from_nat(l))) : T.Mem()}
  +n3 = {Nt.Wds.set(n2, 2n+e, S.Wd.u32(2)) : T.Mem()}
  +n4 = {Nt.Wds.set(n3, 3n+e, S.Wd.u32(v)) : T.Mem()}
  +o = Ready.mem(m, h, e, t, p, l, k)
  +ee = {K.le.trans(e, 5n+e, end, L.le.up(5n, e), ep) : Gc.Le(e, end)}
  +he = {K.le.trans(3n+h, e, end, le, ee) : Gc.Le(3n+h, end)}
  +fh = {Ft.below(h, end, cap, K.le.trans(h, 3n+h, end, L.le.up(3n, h), he)) : {Nt.Nat.fits(h) == True{} : Bool}}
  +ae = {K.le.trans(5n+a, 3n+h, end, K.le.trans(5n+a, h, 3n+h, before, L.le.up(3n, h)), he) : Gc.Le(5n+a, end)}
  +l2 = {K.le.trans(3n+a, 5n+a, h, L.le.up(2n, 3n+a), before) : Gc.Le(3n+a, h)}
  +l1 = {K.le.trans(2n+a, 3n+a, h, L.le.up(1n, 2n+a), l2) : Gc.Le(2n+a, h)}
  +h2 = {K.le.trans(2n, 3n+a, h, {==}, l2) : Gc.Le(2n, h)}
  +hx = {K.le.trans(h, 3n+h, e, L.le.up(3n, h), le) : Gc.Le(h, e)}
  +p1 = {K.le.trans(1n+p, 1n+p2, end, L.le.up(j, p), pe) : Gc.Le(1n+p, end)}
  +fp = {Ft.below(p, end, cap, K.le.trans(p, 1n+p, end, L.le.up(1n, p), p1)) : {Nt.Nat.fits(p) == True{} : Bool}}
  +fp2 = {Ft.below(p2, end, cap, K.le.trans(p2, 1n+p2, end, L.le.up(1n, p2), pe)) : {Nt.Nat.fits(p2) == True{} : Bool}}
  +fj = {Ft.below(j, end, cap, K.le.trans(j, 1n+p2, end, L.lin([j, p], L.V{0n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), pe)) : {Nt.Nat.fits(j) == True{} : Bool}}
  +fm = {Sa.eight.fits(p, Ft.eight(p, end, cap, p1)) : {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}}
  +w = Nt.Mem.get(m, 1n+a)
  +hb = {back.exp(3n+h, 3n, h, K.sub.zero(h), K.le.of_zero(h), fh) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{3n+h}, Nt.Wd.num{3n}) == Some{Nt.Wd.adr{h}} : Maybe<&2, Nt.Wd>}}
  +g1 = {Equal.trans(Nt.Wd, Nt.Mem.get(o, 1n+a), Nt.Mem.get(n, 1n+a), w, Me.get.low(vs, n, e, 1n+a, K.le.trans(2n+a, h, e, l1, hx)), Me.get.low(ws, m, h, 1n+a, l1)) : {Nt.Mem.get(o, 1n+a) == w : Nt.Wd}}
  Inr{({==}, Pd.store.does([Cd.Exp.u32(4), Ticket(), Key()], ws, Wk.Exp.back(Rt.L(1n), 3n), 0n, h, Wk.Words.store(Entry(), Rt.L(2n), 0n, Next.ready(b)), ls, m, r, g, end, pg, q, fs, Pack(b, q, w, h, 5n+e, p2, mid, 1n+k, o, r, g, fs), Inr{(1n, (3n, (3n+h, ({==}, ({==}, (K.sub.zero(h), (K.le.of_zero(h), fh)))))))}, h2, he,
    ready.note(b, t, a, u, h, e, p, mid, k, l, m, r, g, end, pg, cap, before, le, ep, pe, ht, fl, fk, f0, q, fs),
    Pd.store.does(Entry(), vs, Rt.L(2n), 0n, e, Next.ready(b), ls, n, r, g, end, pg, q, fs, Pack(b, q, w, h, 5n+e, p2, mid, 1n+k, o, r, g, fs), Inl{(2n, ({==}, {==}))}, K.le.trans(2n, h, e, h2, hx), ep,
      ready.entry(b, t, a, u, h, e, p, mid, k, l, m, r, g, end, pg, cap, before, le, ep, pe, ht, fl, fk, f0, q, fs), ready.next(b, t, a, u, h, e, p, mid, k, l, m, r, g, end, pg, cap, before, le, ep, pe, ht, fl, fk, f0, q, fs))))}
