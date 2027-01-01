# roles: main says that it offers
# ===============================
#
# The last part of Fun.offer: the ticket gets its slot, the message goes right after the block, and the call A waits in Reg.next.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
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
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_put.bend as Dp
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../Pair/role.bend as Ro
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../main.bend as Ma
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_put.bend as Mp
import ./message_bytes.bend as Mb
import ./commands_evict.bend as Ev
import ./said_base.bend as Sb
import ./said_put.bend as Sp
import ./said_rows.bend as Sr
import ./offer_fields.bend as Of
import ./offer_open.bend as Op

# What it says
# ------------

# the block of l bytes at the address p, with the ticket t
def Tell(+t: Nat, +p: Nat, +l: Nat) -> Ro.Tell:
  Ro.Tell{[Ro.Entry.block{Ro.Spot{Nat.mul(8n, p), l}, 0, Nil{}}], [Ro.Note.fork{None{}, U32.from_nat(t), 0}], Ro.Last.go{}}

def Heads(+t: Nat) -> Rb.Us():
  [7, 2, U32.from_nat(t), 0]

def Rests(+p: Nat, +l: Nat) -> Rb.Us():
  [U32.from_nat(Nat.mul(8n, p)), U32.from_nat(l), 2, 0, 0]

def fits(+t: Nat, +p: Nat, +l: Nat, +f8: {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}, +fl: {Nt.Nat.fits(l) == True{} : Bool}) -> Mb.Tell.fits(Tell(t, p, l)):
  (Sp.names.fit(Heads(t), ({==}, {==})), (Unit{}, (((Sp.fits.of(Nat.mul(8n, p), f8), (Sp.fits.of(l, fl), {==})), {==}), Unit{})))

# The end of the step
# -------------------

def plus.len(bs: S.Bytes(), +cs: S.Bytes()) -> {By.len(S.Plus(bs, cs)) == Nat.add(By.len(bs), By.len(cs)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, By.len(S.Plus(rest, cs)), Nat.add(By.len(rest), By.len(cs)), plus.len(rest, cs))

def Kept(+m: T.Mem(), +t: Nat) -> T.Mem():
  Nt.Wds.set(Nt.Wds.set(m, 26n, Nt.Wd.num{1n+t}), 30n, Nt.Wd.num{1n})

# the memory after the step: the block bs of k words is at p, and the message cs after it
def Final(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +cs: S.Bytes(), +k: Nat, +t: Nat) -> T.Mem():
  Nt.Wds.set(Kept(S.Mem.with(S.Plus(bs, cs), m, p), t), 0n, Nt.Wd.slot{Nat.add(k, p), By.len(cs)})

def at.exp(+bs: S.Bytes(), +k: Nat, +p: Nat, +w: Sr.Eights(bs, k), +f: {Nt.Nat.fits(Nat.add(k, p)) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.at{}, Nt.Wd.adr{p}, Nt.Wd.num{By.len(bs)}) == Some{Nt.Wd.adr{Nat.add(k, p)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Place, Nt.Place.of(By.len(bs), p), Nt.Place{Nat.add(k, p), 0n}, Sr.eights.place(bs, k, p, w)) : {Nt.Wd.fit(Nt.Place.adr(_)) == Some{Nt.Wd.adr{Nat.add(k, p)}} : Maybe<&2, Nt.Wd>}
  O.fit.yes(Nt.Wd.adr{Nat.add(k, p)}, Nt.Nat.fits(Nat.add(k, p)), f)

def rest.exp(+bs: S.Bytes(), +cs: S.Bytes(), +f: {Nt.Nat.fits(By.len(cs)) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{By.len(S.Plus(bs, cs))}, Nt.Wd.num{By.len(bs)}) == Some{Nt.Wd.num{By.len(cs)}} : Maybe<&2, Nt.Wd>}:
  +n = By.len(bs)
  +j = By.len(cs)
  %Equal.sym(Nat, By.len(S.Plus(bs, cs)), Nat.add(n, j), plus.len(bs, cs)) : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{_}, Nt.Wd.num{n}) == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}
  %K.sub.add(n, j) : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{Nat.add(n, j)}, Nt.Wd.num{n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.sub(Nat.add(n, j), n, K.le.add(n, j), (%Equal.sym(Nat, Nat.sub(Nat.add(n, j), n), j, K.sub.add(n, j)) : {Nt.Nat.fits(_) == True{} : Bool}; f))

def loc.exp(+s: Nt.State, +ls: T.Mem(), +i: Nat, +w: Nt.Wd, +h: Of.Is(ls, i, w)) -> {Nt.State.exp(s, Rt.L(i), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      h

# LEMMA: the code after the message. x: the expression that gives the place after it
def sent.does(+n: Nat, +x: Nt.Exp, +i: Nat, +ls: T.Mem(), +bs: S.Bytes(), +cs: S.Bytes(), +k: Nat, +m: T.Mem(), +p: Nat, +t: Nat, +c: Nt.Wd, r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +ex: {x == Rt.L(i) : Nt.Exp}, +ix: Of.Is(ls, i, Nt.Wd.num{By.len(S.Plus(bs, cs))}), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ie: Of.Is(ls, 9n+n, Nt.Wd.num{By.len(bs)}), +ic: Of.Is(ls, 4n+n, c), +ht: {Nt.Mem.get(S.Mem.with(S.Plus(bs, cs), m, p), 26n) == Nt.Wd.num{t} : Nt.Wd},
  +ft: {Nt.Nat.fits(1n+t) == True{} : Bool}, +w: Sr.Eights(bs, k), +fk: {Nt.Nat.fits(Nat.add(k, p)) == True{} : Bool}, +f8: {Nt.Nat.fits8(Nat.add(k, p)) == True{} : Bool}, +fc: {Nt.Nat.fits(By.len(cs)) == True{} : Bool}) ->
  Do.Does(Op.Sent(n, x), q, ls, R.St(S.Mem.with(S.Plus(bs, cs), m, p), r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Final(m, p, bs, cs, k, t), Hp.Regs.keep(r, c), g)}):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end2, +nx}:
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end2, nx} : Gc.Regs}
      +r2 = {Gc.Regs{hp, lim, from, to, top, full, end2, c} : Gc.Regs}
      +m0 = {S.Mem.with(S.Plus(bs, cs), m, p) : T.Mem()}
      +m1 = {Nt.Wds.set(m0, 26n, Nt.Wd.num{1n+t}) : T.Mem()}
      +m2 = Kept(m0, t)
      +a = {Nat.add(k, p) : Nat}
      +sl = {Nt.Wd.slot{a, By.len(cs)} : Nt.Wd}
      +e27 = {K.le.trans(27n, 39n, end, {==}, low) : Gc.Le(27n, end)}
      %Equal.sym(Nt.Exp, x, Rt.L(i), ex) : Do.Does(Op.Sent(n, _), q, ls, R.St(m0, rs, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Final(m, p, bs, cs, k, t), r2, g)})
      (26n, (Nt.Wd.num{1n+t}, (R.St(m1, rs, g), ({==}, (Ao.op.at(Nt.Op.add{}, Nt.State.exp(R.St(m0, rs, g), Ma.Low.get(26n), ls), Some{Nt.Wd.num{1n}}, Nt.Wd.num{t}, Nt.Wd.num{1n}, Some{Nt.Wd.num{1n+t}}, Sp.low.exp(m0, rs, g, end, pg, ls, 26n, t, e27, ht), {==}, O.add(t, 1n, ft)),
        (O.store(m0, rs, g, end, 26n, Nt.Wd.num{1n+t}, pg, e27, {==}),
          (30n, (Nt.Wd.num{1n}, (R.St(m2, rs, g), ({==}, ({==}, (O.store(m1, rs, g, end, 30n, Nt.Wd.num{1n}, pg, K.le.trans(31n, 39n, end, {==}, low), {==}),
            (c, (ic, (0n, (sl, (R.St(Final(m, p, bs, cs, k, t), r2, g), ({==},
              (Ao.op.at(Nt.Op.slot{}, Nt.State.exp(R.St(m2, r2, g), Nt.Exp.op{Nt.Op.at{}, Op.P(n), Op.End(n)}, ls), Nt.State.exp(R.St(m2, r2, g), Rt.Sub(Rt.L(i), Op.End(n)), ls), Nt.Wd.adr{a}, Nt.Wd.num{By.len(cs)}, Some{sl},
                Ao.op.at(Nt.Op.at{}, Nt.Wds.get(ls, 5n+n), Nt.Wds.get(ls, 9n+n), Nt.Wd.adr{p}, Nt.Wd.num{By.len(bs)}, Some{Nt.Wd.adr{a}}, ip, ie, at.exp(bs, k, p, w, fk)),
                Ao.op.at(Nt.Op.sub{}, Nt.Wds.get(ls, i), Nt.Wds.get(ls, 9n+n), Nt.Wd.num{By.len(S.Plus(bs, cs))}, Nt.Wd.num{By.len(bs)}, Some{Nt.Wd.num{By.len(cs)}}, ix, ie, rest.exp(bs, cs, fc)),
                O.fit.yes(sl, Nt.Nat.fits8(a) && Nt.Nat.fits(By.len(cs)), K.and.i(Nt.Nat.fits8(a), Nt.Nat.fits(By.len(cs)), f8, fc))),
              (Sb.store.zero(m2, r2, g, end, sl, pg, K.le.trans(1n, 39n, end, {==}, low)), (Nt.Status.more(), ({==}, {==}))))))))))))))))))))))

# The message
# -----------

def Head.has(+t: Nat, +ls: T.Mem(), +m: T.Mem(), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +ft: {Nt.Nat.fits(t) == True{} : Bool}) -> Of.Fields(Op.Head(), Heads(t), ls, m):
  (Inl{{==}}, (Inl{{==}}, (Inr{Inl{(t, (({==}, {==}), (ht, ft)))}}, (Inl{{==}}, Unit{}))))

def Entry.has(+n: Nat, +p: Nat, +l: Nat, +ls: T.Mem(), +m: T.Mem(), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ie: Of.Is(ls, 9n+n, Nt.Wd.num{l}), +fp: {Nt.Nat.fits(p) == True{} : Bool}, +f8: {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}, +fl: {Nt.Nat.fits(l) == True{} : Bool}) -> Of.Fields(Op.Entry(n), Rests(p, l), ls, m):
  (Inr{Inr{Inl{(5n+n, (p, (({==}, {==}), (ip, (fp, f8)))))}}}, (Inr{Inr{Inr{Inl{(9n+n, (l, (({==}, {==}), (ie, fl))))}}}}, (Inr{Inr{Inr{Inr{({==}, {==})}}}}, (Inl{{==}}, (Inl{{==}}, Unit{})))))

def all.has(+n: Nat, +t: Nat, +p: Nat, +l: Nat, +ls: T.Mem(), +m: T.Mem(), h: Of.Fields(Op.Head(), Heads(t), ls, m), g: Of.Fields(Op.Entry(n), Rests(p, l), ls, m)) -> Of.Fields(List.append(&2, Nt.Exp, Op.Head(), Op.Entry(n)), List.append(&2, U32, Heads(t), Rests(p, l)), ls, m):
  (a, (b, (c, (d, _)))) = h
  (a, (b, (c, (d, g))))

def Vs(+t: Nat, +p: Nat, +l: Nat) -> Rb.Us():
  Sp.Nums(Tell(t, p, l))

# LEMMA: Tell.put puts this message after the block, and the step ends. The memory m has the block at p
def tell.end(+b: Nat, +n: Nat, +ls: T.Mem(), +bs: S.Bytes(), +k: Nat, +m: T.Mem(), +p: Nat, +t: Nat, +c: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ie: Of.Is(ls, 9n+n, Nt.Wd.num{By.len(bs)}), +ic: Of.Is(ls, 4n+n, c), +lt: Gc.Le(27n, p), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +ft: {Nt.Nat.fits(1n+t) == True{} : Bool}, +w: Sr.Eights(bs, k),
  +fk: {Nt.Nat.fits(Nat.add(k, p)) == True{} : Bool}, +f8: {Nt.Nat.fits8(Nat.add(k, p)) == True{} : Bool}, +fits: Mb.Tell.fits(Tell(t, p, By.len(bs))),
  h: Hp.Ex(Nat, i => Gc.And({Mp.Place(Vs(t, p, By.len(bs)), Op.End(n), 11n+n) == Rt.L(i) : Nt.Exp}, Of.Is(Mp.Locs(Vs(t, p, By.len(bs)), bs, ls), i, Nt.Wd.num{By.len(Rb.End(Vs(t, p, By.len(bs)), bs))})))) ->
  Do.Does(Op.Sent(n, Mp.Place(Vs(t, p, By.len(bs)), Op.End(n), 11n+n)), q, Mp.Locs(Vs(t, p, By.len(bs)), bs, ls), R.St(S.Mem.with(Rb.End(Vs(t, p, By.len(bs)), bs), m, p), r, g), fs,
    Nt.Res.ret{Nt.Status.more(), R.St(Final(m, p, bs, Ro.Tell.bytes(Tell(t, p, By.len(bs))), k, t), Hp.Regs.keep(r, c), g)}):
  match h:
    case Tuple{+i, Tuple{+ex, +ix}}:
      +l = By.len(bs)
      +vs = Vs(t, p, l)
      +cs = Ro.Tell.bytes(Tell(t, p, l))
      +e = {Sp.nums.after(Tell(t, p, l), bs, fits) : {Rb.End(vs, bs) == S.Plus(bs, cs) : S.Bytes()}}
      +x = {Mp.Place(vs, Op.End(n), 11n+n) : Nt.Exp}
      +z = {Nt.Res.ret{Nt.Status.more(), R.St(Final(m, p, bs, cs, k, t), Hp.Regs.keep(r, c), g)} : Nt.Res}
      +fc = {(%Sp.nums.are(Tell(t, p, l), fits) : {Nt.Nat.fits(By.len(_)) == True{} : Bool}; Sp.fits.few(By.len(Rb.End(vs, Nil{})), 50n, Sb.end.five(vs, Nil{}), ({==}, {==}))) : {Nt.Nat.fits(By.len(cs)) == True{} : Bool}}
      %Equal.sym(S.Bytes(), Rb.End(vs, bs), S.Plus(bs, cs), e) : Do.Does(Op.Sent(n, x), q, Mp.Locs(vs, bs, ls), R.St(S.Mem.with(_, m, p), r, g), fs, z)
      sent.does(n, x, i, Mp.Locs(vs, bs, ls), bs, cs, k, m, p, t, c, r, g, end, pg, low, q, fs, ex, (%e : Of.Is(Mp.Locs(vs, bs, ls), i, Nt.Wd.num{By.len(_)}); ix), Of.locs.old(vs, bs, ls, 5n+n, Nt.Wd.adr{p}, ip), Of.locs.old(vs, bs, ls, 9n+n, Nt.Wd.num{l}, ie), Of.locs.old(vs, bs, ls, 4n+n, c, ic),
        Sp.with.low(S.Plus(bs, cs), m, p, 26n, Nt.Wd.num{t}, lt, ht), ft, w, fk, f8, fc)

def tell.does(+b: Nat, +n: Nat, +ls: T.Mem(), +len: {Nv.Wds.length(ls) == 11n+n : Nat}, +bs: S.Bytes(), +k: Nat, +m: T.Mem(), +p: Nat, +t: Nat, +c: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ie: Of.Is(ls, 9n+n, Nt.Wd.num{By.len(bs)}), +ic: Of.Is(ls, 4n+n, c), +lt: Gc.Le(27n, p), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +ft: {Nt.Nat.fits(1n+t) == True{} : Bool}, +f0: {Nt.Nat.fits(t) == True{} : Bool}, +w: Sr.Eights(bs, k),
  +fk: {Nt.Nat.fits(Nat.add(k, p)) == True{} : Bool}, +f8: {Nt.Nat.fits8(Nat.add(k, p)) == True{} : Bool}, +fp: {Nt.Nat.fits(p) == True{} : Bool}, +fm: {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}, +fl: {Nt.Nat.fits(By.len(bs)) == True{} : Bool},
  +has: By.words(bs, m, p), +room: S.Room(Rb.End(Vs(t, p, By.len(bs)), bs), p, end, g), +steps: Gc.Le(5n, q)) ->
  Do.Does(Op.Tell(b, n), q, ls, R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Final(m, p, bs, Ro.Tell.bytes(Tell(t, p, By.len(bs))), k, t), Hp.Regs.keep(r, c), g)}):
  +l = By.len(bs)
  +vs = Vs(t, p, l)
  +us = {List.append(&2, U32, Heads(t), Rests(p, l)) : Rb.Us()}
  +es = {List.append(&2, Nt.Exp, Op.Head(), Op.Entry(n)) : List<&2, Nt.Exp>}
  +v = {U32.from_nat(Mp.Long(Heads(t))) : U32}
  +b1 = S.Plus(bs, S.Field(v))
  +w1 = {Nt.Wd.num{By.len(b1)} : Nt.Wd}
  +ls1 = Nt.Wds.snoc(ls, w1)
  +mm = {S.Mem.with(bs, m, p) : T.Mem()}
  +z = {Nt.Res.ret{Nt.Status.more(), R.St(Final(m, p, bs, Ro.Tell.bytes(Tell(t, p, l)), k, t), Hp.Regs.keep(r, c), g)} : Nt.Res}
  +e27 = {K.le.trans(27n, 39n, end, {==}, low) : Gc.Le(27n, end)}
  +fields = {all.has(n, t, p, l, ls, m, Head.has(t, ls, m, ht, f0), Entry.has(n, p, l, ls, m, ip, ie, fp, fm, fl)) : Of.Fields(es, us, ls, m)}
  %Sr.with.same(bs, m, p, has) : Do.Does(Op.Tell(b, n), q, ls, R.St(_, r, g), fs, z)
  Mp.put.does(Con{Cd.Fields.size(Op.Head()), es}, vs, Ma.Code.codec(b), Op.P(n), Op.End(n), 11n+n, x => _ => Op.Sent(n, x), bs, ls, m, p, r, g, end, q, fs, z, fw,
    (Mf.three.exp(R.St(mm, r, g), ls, Op.P(n), Op.End(n), Cd.Fields.size(Op.Head()), Nt.Wd.adr{p}, Nt.Wd.num{l}, S.Wd.u32(v), ip, ie, Mp.size.exp(Op.Head(), Heads(t), R.St(mm, r, g), ls, Of.fields.nums(Op.Head(), Heads(t), ls, m, mm, r, g, end, pg, e27, Sp.with.low(bs, m, p, 26n, Nt.Mem.get(m, 26n), lt, {==}), Head.has(t, ls, m, ht, f0)))),
      Of.fields.give(es, us, 5n+n, Rt.L(11n+n), 12n+n, b1, ls1, m, p, r, g, end, pg, e27, lt, Of.snoc.old(ls, 5n+n, Nt.Wd.adr{p}, w1, ip), (%len : Of.Is(ls1, _, w1); Of.snoc.new(ls, w1)),
        Equal.trans(Nat, Nv.Wds.length(ls1), 1n+Nv.Wds.length(ls), 12n+n, Of.snoc.len(ls, w1), Equal.cong(Nat, Nat, j => 1n+j, Nv.Wds.length(ls), 11n+n, len)), Of.fields.snoc(es, us, ls, m, w1, fields))),
    room, steps, tell.end(b, n, ls, bs, k, m, p, t, c, r, g, end, pg, low, q, fs, ip, ie, ic, lt, ht, ft, w, fk, f8, fits(t, p, l, fm, fl), Of.locs.new(us, v, bs, ls, 11n+n, len, Op.End(n))))
