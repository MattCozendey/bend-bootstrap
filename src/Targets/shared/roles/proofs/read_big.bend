# roles: the reader of a block at a constructor with fields
# =========================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/double.bend as Du
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_spec.bend as S
import ./block_items.bend as I
import ./read_good.bend as Gd
import ./read_state.bend as St
import ./read_ops.bend as Op
import ./read_code.bend as Rc
import ./read_ctor.bend as Ct
import ./read_step.bend as Sp
import ./read_tags.bend as Tg
import ./read_held.bend as Hd
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Ls
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr

# The run
# -------

def run.of(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +p: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +k: Nm.Name(), +f: Nat, +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), 1n+f), +few: Gc.Le(1n+f, 15n), +o: Ct.Away(1n+f, h, p), +pe: Gc.Le(Nat.add(1n+f, p), St.C.end(c)), +he: Gc.Le(Nat.add(1n+f, h), St.C.end(c)), +th: Gc.Le(2n, h), +tp: Gc.Le(2n, p), +ts: Ct.Tests(Hp.Mem.words(1n+f, m, p)), +site: Rc.Site(c, i, Nat.add(1n+f, p), m, b0, b1, b2, b3, b4, b5, b6, b7), +found: {Gc.Fn.run(Nat.add(1n+f, 1n+q), Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{Nt.Wd.lab{k}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}) -> {Rc.Run(c, 1n+Nat.add(1n+f, 1n+q), h, i, Nat.add(1n+f, p), m) == Rc.Run(c, q, Nat.add(1n+f, h), 8n+i, 1n+p, Nt.Wds.set(Nt.Mem.put(Hp.Mem.words(1n+f, m, p), m, h), p, Ct.Ptr(k, 1n+f, Nt.Wd.all_data(Hp.Mem.words(1n+f, m, p)), h))) : Nt.Res}:
  +ft = Rc.low(c, p, K.le.trans(p, Nat.add(1n+f, p), St.C.end(c), L.le.up(1n+f, p), pe))
  +pe1 = {L.lin([p, f, St.C.end(c)], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.V{2n}}], (pe, Unit{}), {==}) : Gc.Le(1n+p, St.C.end(c))}
  +he1 = {L.lin([h, f, St.C.end(c)], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.V{2n}}], (he, Unit{}), {==}) : Gc.Le(1n+h, St.C.end(c))}
  +e1 = {Ct.some(f, c, Nat.add(1n+f, 1n+q), h, i, p, m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), site, k, found, few, ec, ft) : {Rc.Run(c, 1n+Nat.add(1n+f, 1n+q), h, i, Nat.add(1n+f, p), m) == Ct.Run(c, h, i, p, k, 1n+f, Nat.add(1n+f, 1n+q), 0n, 1n, m) : Nt.Res}}
  +e2 = {Ct.all(1n+f, c, h, i, p, k, 1n+f, 1n+q, 0n, 1n, m, K.add.zero(1n+f), o, pe, he, th, ts) : {Ct.Run(c, h, i, p, k, 1n+f, Nat.add(1n+f, 1n+q), 0n, 1n, m) == Ct.Run(c, h, i, p, k, 1n+f, 1n+q, 1n+f, Ct.Flags(Hp.Mem.words(1n+f, m, p), 1n), Nt.Mem.put(Hp.Mem.words(1n+f, m, p), m, h)) : Nt.Res}}
  +e3 = {Ct.last(c, h, i, p, k, 1n+f, q, Ct.Flags(Hp.Mem.words(1n+f, m, p), 1n), Nt.Mem.put(Hp.Mem.words(1n+f, m, p), m, h), Rc.site.fit(c, i, Nat.add(1n+f, p), m, b0, b1, b2, b3, b4, b5, b6, b7, site), tp, pe1, he, he1) : {Ct.Run(c, h, i, p, k, 1n+f, 1n+q, 1n+f, Ct.Flags(Hp.Mem.words(1n+f, m, p), 1n), Nt.Mem.put(Hp.Mem.words(1n+f, m, p), m, h)) == Rc.Run(c, q, Nat.add(1n+f, h), 8n+i, 1n+p, Nt.Wds.set(Nt.Mem.put(Hp.Mem.words(1n+f, m, p), m, h), p, Ct.Ptr(k, 1n+f, Ct.Is.one(Ct.Flags(Hp.Mem.words(1n+f, m, p), 1n)), h))) : Nt.Res}}
  %Hd.flags(Hp.Mem.words(1n+f, m, p)) : {Rc.Run(c, 1n+Nat.add(1n+f, 1n+q), h, i, Nat.add(1n+f, p), m) == Rc.Run(c, q, Nat.add(1n+f, h), 8n+i, 1n+p, Nt.Wds.set(Nt.Mem.put(Hp.Mem.words(1n+f, m, p), m, h), p, Ct.Ptr(k, 1n+f, _, h))) : Nt.Res}
  %e3 : {Rc.Run(c, 1n+Nat.add(1n+f, 1n+q), h, i, Nat.add(1n+f, p), m) == _ : Nt.Res}
  %e2 : {Rc.Run(c, 1n+Nat.add(1n+f, 1n+q), h, i, Nat.add(1n+f, p), m) == _ : Nt.Res}
  e1

# FACT: the run of the word of a constructor, for the place z of the stack and the steps 2 + n
def run(+c: St.Ctx, +q: Nat, +h: Nat, +i: Nat, +p: Nat, +m: I.Mem(), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +k: Nm.Name(), +f: Nat, +n: Nat, +z: Nat, +en: {Nat.add(1n+f, q) == n : Nat}, +ez: {z == Nat.add(1n+f, p) : Nat}, +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), 1n+f), +few: Gc.Le(1n+f, 15n), +o: Ct.Away(1n+f, h, p), +pe: Gc.Le(Nat.add(1n+f, p), St.C.end(c)), +he: Gc.Le(Nat.add(1n+f, h), St.C.end(c)), +th: Gc.Le(2n, h), +tp: Gc.Le(2n, p), +ts: Ct.Tests(Hp.Mem.words(1n+f, m, p)), +site: Rc.Site(c, i, z, m, b0, b1, b2, b3, b4, b5, b6, b7), +found: {Gc.Fn.run(1n+n, Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{Nt.Wd.lab{k}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}) -> {Rc.Run(c, 2n+n, h, i, z, m) == Rc.Run(c, q, Nat.add(1n+f, h), 8n+i, 1n+p, Nt.Wds.set(Nt.Mem.put(Hp.Mem.words(1n+f, m, p), m, h), p, Ct.Ptr(k, 1n+f, Nt.Wd.all_data(Hp.Mem.words(1n+f, m, p)), h))) : Nt.Res}:
  +e4 = {Equal.trans(Nat, Nat.add(1n+f, 1n+q), 2n+Nat.add(f, q), 1n+n, Equal.cong(Nat, Nat, x => 1n+x, Nat.add(f, 1n+q), 1n+Nat.add(f, q), K.add.succ(f, q)), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(1n+f, q), n, en)) : {Nat.add(1n+f, 1n+q) == 1n+n : Nat}}
  %Equal.sym(Nat, z, Nat.add(1n+f, p), ez) : {Rc.Run(c, 2n+n, h, i, _, m) == Rc.Run(c, q, Nat.add(1n+f, h), 8n+i, 1n+p, Nt.Wds.set(Nt.Mem.put(Hp.Mem.words(1n+f, m, p), m, h), p, Ct.Ptr(k, 1n+f, Nt.Wd.all_data(Hp.Mem.words(1n+f, m, p)), h))) : Nt.Res}
  %e4 : {Rc.Run(c, 1n+_, h, i, Nat.add(1n+f, p), m) == Rc.Run(c, q, Nat.add(1n+f, h), 8n+i, 1n+p, Nt.Wds.set(Nt.Mem.put(Hp.Mem.words(1n+f, m, p), m, h), p, Ct.Ptr(k, 1n+f, Nt.Wd.all_data(Hp.Mem.words(1n+f, m, p)), h))) : Nt.Res}
  run.of(c, q, h, i, p, m, b0, b1, b2, b3, b4, b5, b6, b7, k, f, et, ec, few, o, pe, he, th, tp, ts, (%ez : Rc.Site(c, i, _, m, b0, b1, b2, b3, b4, b5, b6, b7); site), (%Equal.sym(Nat, Nat.add(1n+f, 1n+q), 1n+n, e4) : {Gc.Fn.run(_, Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{Nt.Wd.lab{k}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}; found))

# Numbers
# -------

def le.double(f: Nat) -> Gc.Le(f, Nat.double(f)):
  match f:
    case 0n: {==}
    case 1n+(+g): K.le.succ(g, Nat.double(g), le.double(g))

def steps(+f: Nat, +j: Nat, +k: Nat, +p: Nat, +l: Nat, el: {l == 1n+Nat.add(f, k) : Nat}, h: Gc.Le(Nat.add(Nat.mul(16n, 1n+j), Nat.add(Nat.double(l), 2n)), 2n+p)) -> Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+Nat.add(Nat.double(f), Nat.double(k)), 2n)), 2n+p):
  %Du.double.add(f, k) : Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+_, 2n)), 2n+p)
  Sp.steps.of(j, 1n+Nat.add(f, k), 2n+p, (%el : Gc.Le(Nat.add(Nat.mul(16n, 1n+j), Nat.add(Nat.double(_), 2n)), 2n+p); h))

# the steps after the cell
def left(+f: Nat, +j: Nat, +k: Nat, +p: Nat, +s: Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+Nat.add(Nat.double(f), Nat.double(k)), 2n)), 2n+p)) -> {Nat.add(1n+f, Nat.sub(p, 1n+f)) == p : Nat}:
  K.le.sub(1n+f, p, L.lin([f, p, Nat.mul(16n, j), Nat.double(f), Nat.double(k)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{16n}, L.P{L.V{2n}, L.P{L.P{L.C{2n}, L.P{L.V{3n}, L.V{4n}}}, L.C{2n}}}}, L.P{L.C{2n}, L.V{1n}}}, L.F{L.V{0n}, L.V{3n}}], (s, (le.double(f), Unit{})), {==}))

def num.next(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +el: {St.Len(st) == 1n+Nat.add(f, St.Len(s0)) : Nat}, +lo: Gc.Le(St.C.hp(c), h), +top: Gc.Le(Nat.add(h, Nat.add(1n+Nat.add(f, St.Len(s0)), 1n+j)), Nat.add(St.C.n(c), St.C.hp(c))), +sp: Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+Nat.add(Nat.double(f), Nat.double(St.Len(s0))), 2n)), 2n+p), +eq: {Nat.add(1n+f, Nat.sub(p, 1n+f)) == p : Nat}) -> St.Num(c, Nat.sub(p, 1n+f), Nat.add(1n+f, h), j, 1n+St.Len(s0)):
  (L.lin([St.C.hp(c), h, f], L.V{0n}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (lo, Unit{}), {==}), (L.lin([h, f, St.Len(s0), j, Nat.add(St.C.n(c), St.C.hp(c))], L.P{L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{1n}, L.V{3n}}}}, L.V{4n}}], (top, Unit{}), {==}),
    L.lin([f, p, Nat.mul(16n, j), Nat.double(f), Nat.double(St.Len(s0)), Nat.sub(p, 1n+f)], L.P{L.V{2n}, L.P{L.P{L.C{2n}, L.V{4n}}, L.C{2n}}}, L.V{5n}, [L.F{L.P{L.C{16n}, L.P{L.V{2n}, L.P{L.P{L.C{2n}, L.P{L.V{3n}, L.V{4n}}}, L.C{2n}}}}, L.P{L.C{2n}, L.V{1n}}}, L.F{L.V{0n}, L.V{3n}}, L.F{L.V{1n}, L.P{L.P{L.C{1n}, L.V{0n}}, L.V{5n}}}], (sp, (le.double(f), (L.le.eq(p, Nat.add(1n+f, Nat.sub(p, 1n+f)), Equal.sym(Nat, Nat.add(1n+f, Nat.sub(p, 1n+f)), p, eq)), Unit{}))), {==})))

def next.le(+f: Nat, +p: Nat, +eq: {Nat.add(1n+f, Nat.sub(p, 1n+f)) == p : Nat}) -> Gc.Le(Nat.sub(p, 1n+f), 1n+p):
  L.lin([f, p, Nat.sub(p, 1n+f)], L.V{2n}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.V{1n}}], (L.le.eq(Nat.add(1n+f, Nat.sub(p, 1n+f)), p, eq), Unit{}), {==})

# the cell is not where the values are
def away(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +lo: Gc.Le(St.C.hp(c), h), +top: Gc.Le(Nat.add(h, Nat.add(1n+Nat.add(f, St.Len(s0)), 1n+j)), Nat.add(St.C.n(c), St.C.hp(c))), +sp: Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+Nat.add(Nat.double(f), Nat.double(St.Len(s0))), 2n)), 2n+p), o: S.Apart(St.C.n(c), St.C.hp(c), St.C.n(c), St.C.s(c))) -> Ct.Away(1n+f, h, Nat.add(St.Len(s0), St.C.s(c))):
  match o:
    case Inl{+x}: Inl{L.lin([h, f, St.Len(s0), j, St.C.n(c), St.C.hp(c), St.C.s(c)], L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.P{L.V{2n}, L.V{6n}}, [L.F{L.P{L.V{4n}, L.V{5n}}, L.V{6n}}, L.F{L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{1n}, L.V{3n}}}}, L.P{L.V{4n}, L.V{5n}}}], (x, (top, Unit{})), {==})}
    case Inr{+x}: Inr{L.lin([h, f, St.Len(s0), j, St.C.n(c), St.C.hp(c), St.C.s(c)], L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.V{2n}, L.V{6n}}}, L.V{0n}, [L.F{L.P{L.V{4n}, L.V{6n}}, L.V{5n}}, L.F{L.V{5n}, L.V{0n}}, L.F{L.V{5n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{1n}, L.V{3n}}}}, L.P{L.V{4n}, L.V{5n}}}], (x, (lo, (lo, (top, Unit{})))), {==})}

def stack.room(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +lo: Gc.Le(St.C.hp(c), h), +top: Gc.Le(Nat.add(h, Nat.add(1n+Nat.add(f, St.Len(s0)), 1n+j)), Nat.add(St.C.n(c), St.C.hp(c))), +sp: Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+Nat.add(Nat.double(f), Nat.double(St.Len(s0))), 2n)), 2n+p)) -> Gc.Le(1n+St.Len(s0), St.C.n(c)):
  L.lin([h, f, St.Len(s0), j, St.C.n(c), St.C.hp(c)], L.P{L.C{1n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{1n}, L.V{3n}}}}, L.P{L.V{4n}, L.V{5n}}}, L.F{L.V{5n}, L.V{0n}}], (top, (lo, Unit{})), {==})

def stack.end(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +lo: Gc.Le(St.C.hp(c), h), +top: Gc.Le(Nat.add(h, Nat.add(1n+Nat.add(f, St.Len(s0)), 1n+j)), Nat.add(St.C.n(c), St.C.hp(c))), +sp: Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+Nat.add(Nat.double(f), Nat.double(St.Len(s0))), 2n)), 2n+p)) -> Gc.Le(Nat.add(1n+f, Nat.add(St.Len(s0), St.C.s(c))), St.C.end(c)):
  L.lin([h, f, St.Len(s0), j, St.C.n(c), St.C.hp(c), St.C.s(c), St.C.end(c)], L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.V{2n}, L.V{6n}}}, L.V{7n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{1n}, L.V{3n}}}}, L.P{L.V{4n}, L.V{5n}}}, L.F{L.V{5n}, L.V{0n}}, L.F{L.P{L.V{4n}, L.V{6n}}, L.V{7n}}], (top, (lo, (Sp.end.s(c), Unit{}))), {==})

def cell.fits(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +lo: Gc.Le(St.C.hp(c), h), +top: Gc.Le(Nat.add(h, Nat.add(1n+Nat.add(f, St.Len(s0)), 1n+j)), Nat.add(St.C.n(c), St.C.hp(c))), +sp: Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+Nat.add(Nat.double(f), Nat.double(St.Len(s0))), 2n)), 2n+p)) -> Gc.Le(Nat.add(M.len(Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c)))), h), Nat.add(St.C.n(c), St.C.hp(c))):
  %Equal.sym(Nat, M.len(Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c)))), 1n+f, Ls.len.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c)))) : Gc.Le(Nat.add(_, h), Nat.add(St.C.n(c), St.C.hp(c)))
  L.lin([h, f, St.Len(s0), j, Nat.add(St.C.n(c), St.C.hp(c))], L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{1n}, L.V{3n}}}}, L.V{4n}}], (top, Unit{}), {==})

def most.end(+c: St.Ctx) -> Gc.Le(Hp.Regs.most(St.C.y(c), St.C.r(c)), St.C.end(c)):
  L.snd(Gc.Le(4n, St.C.end(c)), Gc.Le(Hp.Regs.most(St.C.y(c), St.C.r(c)), St.C.end(c)), Ce.end.of(St.C.y(c), St.C.fit(c), St.C.r(c), St.C.new(c), St.C.old(c), Wr.live.fit(St.C.y(c), St.C.l(c), St.C.max(c), St.C.r(c), St.C.g(c), St.C.new(c), St.C.old(c), St.C.live(c))))

def heap.end(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +lo: Gc.Le(St.C.hp(c), h), +top: Gc.Le(Nat.add(h, Nat.add(1n+Nat.add(f, St.Len(s0)), 1n+j)), Nat.add(St.C.n(c), St.C.hp(c))), +sp: Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+Nat.add(Nat.double(f), Nat.double(St.Len(s0))), 2n)), 2n+p)) -> Gc.Le(Nat.add(1n+f, h), St.C.end(c)):
  L.lin([h, f, St.Len(s0), j, Nat.add(St.C.n(c), St.C.hp(c)), St.C.end(c), Hp.Regs.most(St.C.y(c), St.C.r(c))], L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.V{5n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{1n}, L.V{3n}}}}, L.V{4n}}, L.F{L.V{4n}, L.V{6n}}, L.F{L.V{6n}, L.V{5n}}], (top, (St.most(c), (most.end(c), Unit{}))), {==})

def low.two(+c: St.Ctx, +k: Nat) -> Gc.Le(2n, Nat.add(k, St.C.s(c))):
  K.le.trans(2n, St.C.s(c), Nat.add(k, St.C.s(c)), K.le.trans(2n, 30n, St.C.s(c), {==}, St.low.s(c)), L.le.up(k, St.C.s(c)))

def low.heap(+c: St.Ctx, +h: Nat, +lo: Gc.Le(St.C.hp(c), h)) -> Gc.Le(2n, h):
  K.le.trans(2n, St.C.hp(c), h, K.le.trans(2n, 30n, St.C.hp(c), {==}, St.low.h(c)), lo)

def place(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +el: {St.Len(st) == 1n+Nat.add(f, St.Len(s0)) : Nat}) -> {Nat.add(St.Len(st), St.C.s(c)) == Nat.add(1n+f, Nat.add(St.Len(s0), St.C.s(c))) : Nat}:
  %Equal.sym(Nat, St.Len(st), 1n+Nat.add(f, St.Len(s0)), el) : {Nat.add(_, St.C.s(c)) == Nat.add(1n+f, Nat.add(St.Len(s0), St.C.s(c))) : Nat}
  K.add.assoc(1n+f, St.Len(s0), St.C.s(c))

# The state after it
# ------------------

def celled(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +k: Nm.Name(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +el: {St.Len(st) == 1n+Nat.add(f, St.Len(s0)) : Nat}, +lo: Gc.Le(St.C.hp(c), h), +top: Gc.Le(Nat.add(h, Nat.add(1n+Nat.add(f, St.Len(s0)), 1n+j)), Nat.add(St.C.n(c), St.C.hp(c))), +sp: Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+Nat.add(Nat.double(f), Nat.double(St.Len(s0))), 2n)), 2n+p), +eq: {Nat.add(1n+f, Nat.sub(p, 1n+f)) == p : Nat}, +mean: Sp.Means(c, Sp.Cs(rest), Sp.Got(Con{B.Item.val{Fl.Val.ctor{k, vs}}, s0}, Sp.Cs(rest))),
  +te: {Gc.Tree.cell{Nt.Cell.ctor{k, 1n+f}, Nt.Wd.all_data(Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c)))), Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{k, vs}) : Gc.Tree}, +run: {Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m) == Rc.Run(c, Nat.sub(p, 1n+f), Nat.add(1n+f, h), 8n+i, 1n+Nat.add(St.Len(s0), St.C.s(c)), Nt.Wds.set(Nt.Mem.put(Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c))), m, h), Nat.add(St.Len(s0), St.C.s(c)), Ct.Ptr(k, 1n+f, Nt.Wd.all_data(Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c)))), h))) : Nt.Res},
  h1: Op.Celled(c, h, m, new, old, s0, Nt.Cell.ctor{k, 1n+f}, Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c))), Re.Val.tree(vs, True{}))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  (+n2, (+o2, (_, (+inv2, +hold)))) = h1
  +w = {Ct.Ptr(k, 1n+f, Nt.Wd.all_data(Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c)))), h) : Nt.Wd}
  +m2 = Nt.Mem.put(Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c))), m, h)
  +y = {Fl.Val.ctor{k, vs} : Fl.Val}
  Sp.move(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m), Rc.Run(c, Nat.sub(p, 1n+f), Nat.add(1n+f, h), 8n+i, 1n+Nat.add(St.Len(s0), St.C.s(c)), Nt.Wds.set(m2, Nat.add(St.Len(s0), St.C.s(c)), w)), run,
    next(Nat.sub(p, 1n+f), next.le(f, p, eq), Nat.add(1n+f, h), 8n+i, rest, j, Con{B.Item.val{y}, s0}, Nt.Wds.set(m2, Nat.add(St.Len(s0), St.C.s(c)), w), n2, o2,
      (Op.push(c, Nat.add(1n+f, h), m2, n2, o2, s0, B.Item.val{y}, w, stack.room(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, lo, top, sp), (%te : Ah.Holds(_, m2, n2, o2, w); hold), (%Ls.len.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c))) : St.Inv(c, Nat.add(_, h), m2, n2, o2, s0); inv2)),
        (num.next(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, el, lo, top, sp, eq), (Sp.where.next(c, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Sp.ok.where(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok)), mean)))))

def inv.rest(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +hs: St.Stk(s0, m, new, old, St.C.s(c)), iv: St.Inv(c, h, m, new, old, st)) -> St.Inv(c, h, m, new, old, s0):
  (heap, (row, (kids, (w29, _)))) = iv
  (heap, (row, (kids, (w29, hs))))

def live.of(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), iv: St.Inv(c, h, m, new, old, st)) -> Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), St.Rg(c, h), St.C.g(c), new, old):
  ((live, _), _) = iv
  live

def made.of(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +k: Nm.Name(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), 1n+f), +el: {St.Len(st) == 1n+Nat.add(f, St.Len(s0)) : Nat}, +lo: Gc.Le(St.C.hp(c), h), +top: Gc.Le(Nat.add(h, Nat.add(1n+Nat.add(f, St.Len(s0)), 1n+j)), Nat.add(St.C.n(c), St.C.hp(c))), +sp: Gc.Le(16n+Nat.add(Nat.mul(16n, j), Nat.add(2n+Nat.add(Nat.double(f), Nat.double(St.Len(s0))), 2n)), 2n+p), +hs: St.Stk(s0, m, new, old, St.C.s(c)), +ln: {Fl.Val.length(vs) == 1n+f : Nat}, +hall: Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c)))), +mean: Sp.Means(c, Sp.Cs(rest), Sp.Got(Con{B.Item.val{Fl.Val.ctor{k, vs}}, s0}, Sp.Cs(rest))), +found: {Gc.Fn.run(1n+p, Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{Nt.Wd.lab{k}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}, +few: Gc.Le(1n+f, 15n), h1: Hd.Facts(vs, Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c))))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  (+ed, +ts) = h1
  +eq = left(f, j, St.Len(s0), p, sp)
  +cl = {Op.cell(c, h, m, new, old, s0, Nt.Cell.ctor{k, 1n+f}, Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c))), Re.Val.tree(vs, True{}), K.le.trans(St.Len(s0), 1n+St.Len(s0), St.C.n(c), L.le.up(1n, St.Len(s0)), stack.room(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, lo, top, sp)), lo, cell.fits(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, lo, top, sp), hall, Hd.shape(k, f, few, m, Nat.add(St.Len(s0), St.C.s(c))), inv.rest(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, hs, Sp.ok.inv(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok))) : Op.Celled(c, h, m, new, old, s0, Nt.Cell.ctor{k, 1n+f}, Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c))), Re.Val.tree(vs, True{}))}
  celled(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, k, ok, next, el, lo, top, sp, eq, mean, Hd.tree(k, vs, f, ln, Nt.Wd.all_data(Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c)))), ed),
    run(c, Nat.sub(p, 1n+f), h, i, Nat.add(St.Len(s0), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7, k, f, p, Nat.add(St.Len(st), St.C.s(c)), eq, place(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, el), et, ec, few, away(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, lo, top, sp, St.heap.stack(c)), stack.end(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, lo, top, sp), heap.end(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, lo, top, sp), low.heap(c, h, lo), low.two(c, St.Len(s0)), ts, Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok), found), cl)

def top.good(+c: St.Ctx, +cs: B.Cells(), +y: Fl.Val, +s0: B.Stack(), +mean: Sp.Means(c, cs, Sp.Got(Con{B.Item.val{y}, s0}, cs))) -> {Gd.Good(y) == True{} : Bool}:
  K.and.l(Gd.Good(y), Gd.Stack.ok(s0), Gd.ok(cs, St.C.bn(c), St.C.kids(c), Con{B.Item.val{y}, s0}, cs, St.C.x(c), St.C.good(c), mean))

def few.of(+vs: Fl.Val, +f: Nat, +ln: {Fl.Val.length(vs) == 1n+f : Nat}, +g: {Nat.is_lt(Fl.Val.length(vs), 16n) == True{} : Bool}) -> Gc.Le(1n+f, 15n):
  %ln : Gc.Le(_, 15n)
  K.lt.le(Fl.Val.length(vs), 16n, g)

def made(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +vs: Fl.Val, +s0: B.Stack(), +k: Nm.Name(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), 1n+f), +el: {St.Len(st) == 1n+Nat.add(f, St.Len(s0)) : Nat}, +hs: St.Stk(s0, m, new, old, St.C.s(c)), +ln: {Fl.Val.length(vs) == 1n+f : Nat}, +hall: Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(1n+f, m, Nat.add(St.Len(s0), St.C.s(c)))), +mean: Sp.Means(c, Sp.Cs(rest), Sp.Got(Con{B.Item.val{Fl.Val.ctor{k, vs}}, s0}, Sp.Cs(rest))), +found: {Gc.Fn.run(1n+p, Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{Nt.Wd.lab{k}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}, nm: St.Num(c, 2n+p, h, 1n+j, St.Len(st))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  (+lo, (+top0, +sp0)) = nm
  +top = {(%el : Gc.Le(Nat.add(h, Nat.add(_, 1n+j)), Nat.add(St.C.n(c), St.C.hp(c))); top0) : Gc.Le(Nat.add(h, Nat.add(1n+Nat.add(f, St.Len(s0)), 1n+j)), Nat.add(St.C.n(c), St.C.hp(c)))}
  +sp = steps(f, j, St.Len(s0), p, St.Len(st), el, sp0)
  +g = top.good(c, Sp.Cs(rest), Fl.Val.ctor{k, vs}, s0, mean)
  made.of(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, k, ok, next, et, ec, el, lo, top, sp, hs, ln, hall, mean, found, few.of(vs, f, ln, K.and.l(Nat.is_lt(Fl.Val.length(vs), 16n), Gd.Fields(vs), g)),
    Hd.facts(vs, 1n+f, Nat.add(St.Len(s0), St.C.s(c)), St.C.y(c), St.C.fit(c), St.C.l(c), St.C.max(c), m, St.Rg(c, h), St.C.g(c), new, old, live.of(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, Sp.ok.inv(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok)), K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Gd.Fields(vs), g), ln, hall))

def named(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +k: Nm.Name(), t: Maybe<&2, B.Took>, +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), 1n+f), +mean: Sp.Means(c, Sp.Cs(rest), B.Got.with(Sp.Cs(rest), vs1 => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k1 => Fl.Val.ctor{k1, vs1}, Some{k}), t)), +found: {Gc.Fn.run(1n+p, Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{Nt.Wd.lab{k}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}, tk: Hd.Taken(1n+f, St.Len(st), t, m, new, old, St.C.s(c))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match t mean tk:
    case None{} +m1 _: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Some{B.Took{+vs, _, +s0}} +m1 Tuple{+el, Tuple{+hs, Tuple{+ln, +hall}}}: made(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, vs, s0, k, ok, next, et, ec, el, hs, ln, hall, m1, found, Sp.ok.num(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok))

def no.name(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, t: Maybe<&2, B.Took>, mean: Sp.Means(c, Sp.Cs(rest), B.Got.with(Sp.Cs(rest), vs1 => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k1 => Fl.Val.ctor{k1, vs1}, None{}), t))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match t mean:
    case None{} +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Some{B.Took{+vs, _, +s1}} +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)

def stk.of(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, iv: St.Inv(c, h, m, new, old, st)) -> St.Stk(st, m, new, old, St.C.s(c)):
  (_, (_, (_, (_, hs)))) = iv
  hs

def ctor.of(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), 1n+f), +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 6n, 1n+f, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest))), h1: Tg.Named(c, p, h, m, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match h1:
    case Tuple{+w, Tuple{Inl{Tuple{_, +l}}, _}}:
      no.name(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, B.Stack.take(1n+f, st, False{}, Fl.Val.nil{}, Nil{}), (%l : Sp.Means(c, Sp.Cs(rest), B.Got.with(Sp.Cs(rest), vs1 => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k1 => Fl.Val.ctor{k1, vs1}, _), B.Stack.take(1n+f, st, False{}, Fl.Val.nil{}, Nil{}))); %Sp.bits(B.Bytes.word(b0, b1, b2, b3)) : Sp.Means(c, Sp.Cs(rest), B.Got.with(Sp.Cs(rest), vs1 => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k1 => Fl.Val.ctor{k1, vs1}, B.Names.label(St.C.bn(c), _)), B.Stack.take(1n+f, st, False{}, Fl.Val.nil{}, Nil{}))); mean))
    case Tuple{+w, Tuple{Inr{Tuple{+k, Tuple{+e, +l}}}, +run1}}:
      named(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, k, B.Stack.take(1n+f, st, False{}, Fl.Val.nil{}, Nil{}), ok, next, et, ec, (%l : Sp.Means(c, Sp.Cs(rest), B.Got.with(Sp.Cs(rest), vs1 => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k1 => Fl.Val.ctor{k1, vs1}, _), B.Stack.take(1n+f, st, False{}, Fl.Val.nil{}, Nil{}))); %Sp.bits(B.Bytes.word(b0, b1, b2, b3)) : Sp.Means(c, Sp.Cs(rest), B.Got.with(Sp.Cs(rest), vs1 => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k1 => Fl.Val.ctor{k1, vs1}, B.Names.label(St.C.bn(c), _)), B.Stack.take(1n+f, st, False{}, Fl.Val.nil{}, Nil{}))); mean), (%e : {Gc.Fn.run(1n+p, Nt.Fn.rt{Bl.Code.name(St.C.b(c))}, [Nt.Wd.u32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}], Hp.State.of(m, St.Rg(c, h), St.C.g(c)), St.C.fs(c)) == Nt.Res.ret{_, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}; run1),
        Hd.take(1n+f, st, False{}, m, new, old, St.C.s(c), stk.of(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, Sp.ok.inv(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok))))

# FACT: the word of a constructor with fields
def ctor(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nat, +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 6 : U32}, +ec: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), 1n+f), +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 6n, 1n+f, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  ctor.of(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, f, ok, next, et, ec, mean, Tg.named(c, p, h, m, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)))
