# roles: a helper ends its step
# =============================
#
# The code of Fun.pack when no call is left: the last word goes in front of the notes, and the message goes past the blocks.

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
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Ro
import ../../../Pair/body.bend as B
import ../message.bend as Ms
import ../worker.bend as Wk
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_bytes.bend as Mb
import ./said_base.bend as Sb
import ./said_put.bend as Sp
import ./offer_fields.bend as Of
import ./offer_levels.bend as Lv
import ./pack_spec.bend as Ps
import ./pack_words.bend as Pd
import ./pack_step.bend as Pp

# How long the message is
# -----------------------

def Five(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      5n+Five(p)

def fives.le(vs: Rb.Us(), n: Nat, +h: Gc.Le(Mf.len(vs), n)) -> Gc.Le(Sb.Fives(vs), Five(n)):
  match vs n h:
    case Nil{} n _:
      K.le.of_zero(Five(n))
    case Con{_, +rest} 1n+(+p) +h:
      fives.le(rest, p, h)
    case Con{+v, +rest} 0n +h:
      K.ff(Gc.Le(Sb.Fives(Con{v, rest}), 0n), h)

# all fields, with the one for the length of the head
def Fields() -> Nat:
  513n

def Asks() -> Nat:
  Nat.mul(8n, Wk.Done.most())

def told.len(+hs: Rb.Us(), +es: Rb.Us(), +h: Gc.Le(Nat.add(Mf.len(hs), Mf.len(es)), Fields())) -> Gc.Le(By.len(Rb.Told(hs, es)), Nat.add(Five(Fields()), 5n)):
  +vs = {List.append(&2, U32, hs, es) : Rb.Us()}
  +f = S.Field(U32.from_nat(Rb.Total(hs, 0n)))
  K.le.trans(By.len(Rb.Told(hs, es)), Nat.add(Sb.Fives(vs), By.len(f)), Nat.add(Five(Fields()), 5n), Sb.end.five(vs, f),
    L.le.both(Sb.Fives(vs), Five(Fields()), By.len(f), 5n, fives.le(vs, Fields(), (%Equal.sym(Nat, Mf.len(vs), Nat.add(Mf.len(hs), Mf.len(es)), Pd.app.len(hs, es)) : Gc.Le(_, Fields()); h)), Sb.field.five(U32.from_nat(Rb.Total(hs, 0n)))))

def tell.fits(+ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +h: Gc.Le(1n+Mf.len(Mb.Notes.nums(ns)), Fields()), +fe: Mb.Entries.fits(es)) -> Mb.Tell.fits(Ro.Tell{es, ns, Ro.Last.go{}}):
  +hs = {Con{7, Mb.Notes.nums(ns)} : Rb.Us()}
  (Sp.names.fit(hs, Ft.upto.of(Sb.Fives(hs), Gc.Ask.most(), K.le.trans(Sb.Fives(hs), Five(Fields()), U32.to_nat(Gc.Ask.most()), fives.le(hs, Fields(), h), Ft.upto.le(Five(Fields()), Gc.Ask.most(), ({==}, {==}))))), (Unit{}, fe))

# The code
# --------

def Last(+b: Nat) -> Nt.Ins:
  Nt.Ins.call{Ms.Code.tell(Wk.Code.tell(b)), [Rt.L(3n), Wk.Exp.back(Rt.L(1n), 1n), Rt.Span(Wk.Exp.back(Rt.L(1n), 1n), Rt.L(4n)), Rt.Span(Rt.L(4n), Rt.L(2n))], Nt.Ins.store{Rt.A(0n), 0n, Nt.Exp.op{Nt.Op.slot{}, Rt.L(3n), Rt.L(7n)}, Rt.Ret(Nt.Status.more())}}

def span.exp(+a: Nat, +b: Nat, +n: Nat, +e: {Nat.add(n, b) == a : Nat}, +f: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{a}, Nt.Wd.adr{b}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  +s = {(%e : {Nat.sub(_, b) == n : Nat}; %K.add.comm(b, n) : {Nat.sub(_, b) == n : Nat}; K.sub.add(b, n)) : {Nat.sub(a, b) == n : Nat}}
  %s : {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{a}, Nt.Wd.adr{b}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.span(a, b, (%e : Gc.Le(b, _); L.le.up(n, b)), (%Equal.sym(Nat, Nat.sub(a, b), n, s) : {Nt.Nat.fits(_) == True{} : Bool}; f))

# LEMMA: the message goes to the address p. The head starts at 1 + x
def last.does(+b: Nat, +hs: Rb.Us(), +gs: Rb.Us(), +x: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +q: Nat, +fs: R.Funs(),
  +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>},
  +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +ws: Mf.Words(Con{7, List.append(&2, U32, hs, gs)}, m, x), +eh: {Nat.add(Mf.len(hs), 1n+x) == mid : Nat}, +eg: {Nat.add(Mf.len(gs), mid) == e : Nat}, +few: Gc.Le(1n+Nat.add(Mf.len(hs), Mf.len(gs)), Fields()), +ep: Gc.Le(e, p), +two: Gc.Le(2n, p), +pe: Gc.Le(1n+p, end),
  +room: S.Room(Rb.Told(Con{7, hs}, gs), p, end, g), +f8: {Nt.Nat.fits8(p) == True{} : Bool}, +steps: Gc.Le(Nat.add(Fields(), 7n), q)) ->
  Do.Does(Last(b), q, [Nt.Wd.nil{}, Nt.Wd.adr{1n+x}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}, Nt.Wd.num{0n}], R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(Rb.Told(Con{7, hs}, gs), m, p), r, g)}):
  +ls = {[Nt.Wd.nil{}, Nt.Wd.adr{1n+x}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}, Nt.Wd.num{0n}] : T.Mem()}
  +h7 = {Con{7, hs} : Rb.Us()}
  +i = Mf.len(hs)
  +j = Mf.len(gs)
  +xs = Rb.Told(h7, gs)
  +total = {(%eg : {Nat.add(1n+Nat.add(i, j), x) == _ : Nat}; %eh : {Nat.add(1n+Nat.add(i, j), x) == Nat.add(j, _) : Nat}; L.ring([i, j, x], L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.P{L.V{1n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{2n}}}}, {==}, {==})) : {Nat.add(1n+Nat.add(i, j), x) == e : Nat}}
  +all = {(%Equal.sym(Nat, Nat.add(1n+Nat.add(i, j), x), e, total) : Gc.Le(_, p); ep) : Gc.Le(Nat.add(1n+Nat.add(i, j), x), p)}
  +e7 = {(%eh : {Nat.add(1n+i, x) == _ : Nat}; Equal.sym(Nat, Nat.add(i, 1n+x), 1n+Nat.add(i, x), K.add.succ(i, x))) : {Nat.add(1n+i, x) == mid : Nat}}
  +fx = {Ft.below(x, end, cap, K.le.trans(x, p, end, K.le.trans(x, Nat.add(1n+Nat.add(i, j), x), p, L.le.up(1n+Nat.add(i, j), x), all), K.le.trans(p, 1n+p, end, L.le.up(1n, p), pe))) : {Nt.Nat.fits(x) == True{} : Bool}}
  +fi = {Sp.fits.few(1n+i, Fields(), K.le.trans(1n+i, 1n+Nat.add(i, j), Fields(), K.le.add(i, j), few), ({==}, {==})) : {Nt.Nat.fits(1n+i) == True{} : Bool}}
  +fj = {Sp.fits.few(j, Fields(), K.le.trans(j, 1n+Nat.add(i, j), Fields(), K.le.trans(j, Nat.add(i, j), 1n+Nat.add(i, j), L.le.up(i, j), L.le.up(1n, Nat.add(i, j))), few), ({==}, {==})) : {Nt.Nat.fits(j) == True{} : Bool}}
  +bx = {Pp.back.exp(1n+x, 1n, x, K.sub.zero(x), K.le.of_zero(x), fx) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+x}, Nt.Wd.num{1n}) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}}
  +fl = {Sp.fits.few(By.len(xs), Nat.add(Five(Fields()), 5n), told.len(h7, gs, few), ({==}, {==})) : {Nt.Nat.fits(By.len(xs)) == True{} : Bool}}
  +m2 = {S.Mem.with(xs, m, p) : T.Mem()}
  ([Nt.Wd.adr{p}, Nt.Wd.adr{x}, Nt.Wd.num{1n+i}, Nt.Wd.num{j}], (Nt.Wd.num{By.len(xs)}, (R.St(m2, r, g),
    (Gl.cons.to(Some{Nt.Wd.adr{p}}, Nt.State.exps(R.St(m, r, g), [Wk.Exp.back(Rt.L(1n), 1n), Rt.Span(Wk.Exp.back(Rt.L(1n), 1n), Rt.L(4n)), Rt.Span(Rt.L(4n), Rt.L(2n))], ls), Nt.Wd.adr{p}, [Nt.Wd.adr{x}, Nt.Wd.num{1n+i}, Nt.Wd.num{j}], {==},
      Gl.cons.to(Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+x}, Nt.Wd.num{1n}), Nt.State.exps(R.St(m, r, g), [Rt.Span(Wk.Exp.back(Rt.L(1n), 1n), Rt.L(4n)), Rt.Span(Rt.L(4n), Rt.L(2n))], ls), Nt.Wd.adr{x}, [Nt.Wd.num{1n+i}, Nt.Wd.num{j}], bx,
        Gl.cons.to(Nt.State.exp(R.St(m, r, g), Rt.Span(Wk.Exp.back(Rt.L(1n), 1n), Rt.L(4n)), ls), Nt.State.exps(R.St(m, r, g), [Rt.Span(Rt.L(4n), Rt.L(2n))], ls), Nt.Wd.num{1n+i}, [Nt.Wd.num{j}],
          Ao.op.at(Nt.Op.span{}, Some{Nt.Wd.adr{mid}}, Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+x}, Nt.Wd.num{1n}), Nt.Wd.adr{mid}, Nt.Wd.adr{x}, Some{Nt.Wd.num{1n+i}}, {==}, bx, span.exp(mid, x, 1n+i, e7, fi)),
          Gl.cons.to(Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{e}, Nt.Wd.adr{mid}), Some{Nil{}}, Nt.Wd.num{j}, Nil{}, span.exp(e, mid, j, eg, fj), {==})))),
    (Mf.tell.run(q, h7, gs, p, x, m, r, g, end, Wk.Code.tell(b), Wk.Code.codec(b), fs, ft, fz, ff, fw, ws, all, pe, room, K.le.trans(Nat.add(1n+Nat.add(i, j), 7n), Nat.add(Fields(), 7n), q, L.le.right(1n+Nat.add(i, j), Fields(), 7n, few), steps)),
      (0n, (Sb.Slot(xs, p), (R.St(Sb.Sent(xs, m, p), r, g), ({==}, (O.fit.yes(Sb.Slot(xs, p), Nt.Nat.fits8(p) && Nt.Nat.fits(By.len(xs)), K.and.i(Nt.Nat.fits8(p), Nt.Nat.fits(By.len(xs)), f8, fl)),
        (Sb.store.zero(m2, r, g, end, Sb.Slot(xs, p), pg, K.le.trans(1n, 1n+p, end, K.le.of_zero(p), pe)), (Nt.Status.more(), ({==}, {==})))))))))))))
