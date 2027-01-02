# Link: the instructions that change something
# ============================================
#
# A move is one step of a run that changes the locals, the registers or the memory: from
# the start of the code xs to the start of the code after it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/index.bend as I
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
import ../../shared/proofs/locals.bend as Lc
import ./nums.bend as Nu
import ./low.bend as Lo
import ./place.bend as Pc
import ./steps.bend as Ps
import ../../shared/proofs/mem.bend as Mem
import ./terms.bend as Te

# a run before the code xs, with the operands st on base, and the halves h and l in the
# local t of ls
def Pos(e: S.Env, +n: Nu.Nums, xs: Pc.Is(), st: Pc.Els(), base: Pc.Values(), +ls: Pc.Values(), +t: U32, h: U32, l: U32, s: Ex.Wasm.Store) -> R.Cfg:
  Fg.Pos(e, Lo.Low.code(xs, n), st, base, ls, t, h, l, s)

def Pos.Env(bs: List<&2, Ex.Wasm.Label>, callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>, n: Nu.Nums, xs: Pc.Is(), base: Pc.Values(), ls: Pc.Values(), t: U32, h: U32, l: U32, o: Ms.Out, gl: List<&2, Sx.Wasm.Value>, pages: Nat, mem: Ms.Two, oks: List<&2, Bool>) -> R.Cfg:
  Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))


def Cost(xs: Pc.Is(), +n: Nu.Nums, +z: Nat) -> Nat:
  Co.Cost(Lo.Low.code(xs, n), z)

# from the code xs to the code ys
def Goes(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -d: R.Cfg, -xs: Pc.Is(), -ys: Pc.Is(), -n: Nu.Nums, -z: Nat) -> Data:
  R.Goes(fx, c, d, Cost(xs, n, z), Cost(ys, n, z))

# Lists of values
# ---------------

def set.swap(ls: Pc.Values(), i: Nat, j: Nat, +v: Sx.Wasm.Value, +w: Sx.Wasm.Value, h: K.No(Nat.is_eq(i, j))) ->
  {List.set(&2, Sx.Wasm.Value, Te.set.of2(ls, i, v), j, w) == List.set(&2, Sx.Wasm.Value, Te.set.of2(ls, j, w), i, v) : Pc.Values()}:
  match ls i j:
    case Nil{} _ _:
      {==}
    case Con{_, _} 0n 0n:
      K.ft({List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, 0n, v), 0n, w) == List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, 0n, w), 0n, v) : Pc.Values()}, h)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{+x, +rest} 1n++p 1n++q:
      %set.swap(rest, p, q, v, w, h) : {Con{x, List.set(&2, Sx.Wasm.Value, Te.set.of2(rest, p, v), q, w)} == Con{x, _} : Pc.Values()}
      {==}

# a write to the local i, whatever is in the local t
def put.swap(+ls: Pc.Values(), +t: U32, +i: Nat, +v: Sx.Wasm.Value, +w: Sx.Wasm.Value, +fi: K.Yes(N.fits(32n, i)), +ne: K.No(Nat.is_eq(U32.to_nat(t), i))) ->
  {Ex.Wasm.put(Sx.Wasm.Value, Fg.put(ls, t, v), U32.from_nat(i), w) == Fg.put(Te.set.of2(ls, i, w), t, v) : Pc.Values()}:
  +t2 = Te.set.of2(ls, i, w)
  +j = U32.to_nat(t)
  +t1 = Te.set.of2(ls, j, v)
  %Equal.sym(Pc.Values(), Fg.put(ls, t, v), t1, Lc.put.set(ls, t, v)) : {Ex.Wasm.put(Sx.Wasm.Value, _, U32.from_nat(i), w) == Fg.put(t2, t, v) : Pc.Values()}
  %Equal.sym(Pc.Values(), Ex.Wasm.put(Sx.Wasm.Value, t1, U32.from_nat(i), w), List.set(&2, Sx.Wasm.Value, t1, i, w), I.put(Sx.Wasm.Value, t1, i, w, fi)) :
    {_ == Fg.put(t2, t, v) : Pc.Values()}
  %Equal.sym(Pc.Values(), Fg.put(t2, t, v), List.set(&2, Sx.Wasm.Value, t2, j, v), Lc.put.set(t2, t, v)) :
    {List.set(&2, Sx.Wasm.Value, t1, i, w) == _ : Pc.Values()}
  set.swap(ls, j, i, v, w, ne)

# Locals and registers
# --------------------

# local.set
def set(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +s: Ex.Wasm.Store, +i: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(),
  +fi: K.Yes(N.fits(32n, i)), +ne: K.No(Nat.is_eq(U32.to_nat(t), i))) ->
  Goes(fx, Pos(e, n, Em.Put.set(U32.from_nat(i), ys), Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s), Pos(e, n, ys, st, base, List.set(&2, Sx.Wasm.Value, ls, i, Ps.Value(hi, lo)), t, h, l, s), Em.Put.set(U32.from_nat(i), ys), ys, n, z):
  +k = Lo.Low.code(ys, n)
  -t1 = Fg.Pos(e, Con{C.As.set{U32.from_nat(i)}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s)
  +v = Ps.Value(hi, lo)
  -t2 = Fg.Pos(e, k, st, base, Te.set.of2(ls, i, v), t, h, l, s)
  R.one(fx, t1, t2, Co.Cost(k, z),
    (%put.swap(ls, t, i, Ps.Value(h, l), v, fi, ne) : {R.Cfg.step(fx, t1) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(st, base), _, s) : R.Cfg};
     S.set(fx, e, U32.from_nat(i), v, C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Ps.Value(h, l)), s)
     : {R.Cfg.step(fx, t1) == t2 : R.Cfg}))

def reg_set(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +i: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(),
  +fi: K.Yes(N.fits(32n, i))) ->
  Goes(fx, Pos(e, n, Con{Em.Instr.reg_set{U32.from_nat(i)}, ys}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Pos(e, n, ys, st, base, ls, t, h, l, Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, i, Ps.Value(hi, lo)), pages, mem, oks)), Con{Em.Instr.reg_set{U32.from_nat(i)}, ys}, ys, n, z):
  -t4 = U32.from_nat(i)
  +t3 = Ms.St(o, gl, pages, mem, oks)
  +k = Lo.Low.code(ys, n)
  +v = Ps.Value(hi, lo)
  -t2 = Ms.St(o, Te.set.of2(gl, i, v), pages, mem, oks)
  +s = t3
  -t1 = Fg.Pos(e, Con{C.As.reg_set{t4}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s)
  R.one(fx, t1, Fg.Pos(e, k, st, base, ls, t, h, l, t2), Co.Cost(k, z),
    (%{(%Equal.sym(Pc.Values(), Ex.Wasm.Store.globals(t3), gl, Ms.st.globals(o, gl, pages, mem, oks)) : {Ex.Wasm.Store.with_globals(t3, Ex.Wasm.put(Sx.Wasm.Value, _, t4, v)) == t2 : Ex.Wasm.Store}; %Equal.sym(Pc.Values(), Ex.Wasm.put(Sx.Wasm.Value, gl, t4, v), Te.set.of2(gl, i, v), I.put(Sx.Wasm.Value, gl, i, v, fi)) : {Ex.Wasm.Store.with_globals(t3, _) == t2 : Ex.Wasm.Store}; Ms.st.with_globals(o, gl, pages, mem, oks, Te.set.of2(gl, i, v))) : {Ex.Wasm.Store.with_globals(t3, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(t3), t4, v)) == t2 : Ex.Wasm.Store}} : {R.Cfg.step(fx, t1) == Fg.Pos(e, k, st, base, ls, t, h, l, _) : R.Cfg};
     S.reg_set(fx, e, t4, v, C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Ps.Value(h, l)), s)
     : {R.Cfg.step(fx, t1) == Fg.Pos(e, k, st, base, ls, t, h, l, t2) : R.Cfg}))

# i64.store of a word at the address 8a, as an i32, with the offset 8i
def store32(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +a: Nat, +i: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(),
  +few: A.Few(pages), +has: A.Has(pages, Nat.add(a, i))) ->
  Goes(fx, Pos(e, n, Con{Em.Instr.store{U32.from_nat(Q.times2(3n, i))}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
    Pos(e, n, ys, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Mem.set(Nat.add(a, i), mem, H.W64(hi, lo)), oks)), Con{Em.Instr.store{U32.from_nat(Q.times2(3n, i))}, ys}, ys, n, z):
  -t11 = N.from(64n, Q.times2(3n, a))
  -t10 = A.Pages(pages, Ms.Two.b(mem))
  +t9 = Ms.St(o, gl, pages, mem, oks)
  -t6 = Ms.Num(Q.times2(3n, a))
  -t5 = C.arg8(U32.from_nat(Q.times2(3n, i)))
  +t4 = Ms.has.fits.sum(pages, a, i, few, has)
  +t14 = N.fits.add(32n, Q.times2(3n, a), Q.times2(3n, i), t4)
  +t12 = N.fits.part(Q.times2(3n, a), 32n, Q.times2(3n, i), t4)
  -t1 = Fg.Vals(st, base)
  +k = Lo.Low.code(ys, n)
  -t13 = C.As.code(k, Nil{})
  +vs = Fg.put(ls, t, Ps.Value(h, l))
  +s = t9
  +x = U32.from_nat(Q.times2(3n, i))
  +y = U32.from_nat(Q.times2(3n, a))
  +w = H.W64(hi, lo)
  -t2 = Ms.Mem.set(Nat.add(a, i), mem, w)
  -t7 = Ms.St(o, gl, pages, t2, oks)
  R.one(fx, Fg.Pos(e, Con{C.As.store{x}, k}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, st}}, base, ls, t, h, l, s), Fg.Pos(e, k, st, base, ls, t, h, l, t7), Co.Cost(k, z),
    (%{{==} : {S.At(e, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, t5}, t13}, Con{S.V(H.W64(hi, lo)), Con{t6, t1}}, vs, s) == S.At(e, C.As.code(Con{C.As.store{U32.from_nat(Q.times2(3n, i))}, k}, Nil{}), Fg.Vals(Con{Fg.El.w{hi, lo}, Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}}, base), vs, s) : R.Cfg}} : {R.Cfg.step(fx, _) == S.At(e, t13, t1, vs, t7) : R.Cfg};
     Ms.plain(fx, e, Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, t5}, Ex.Wasm.exec.store(None{}, t5, Con{S.V(w), Con{t6, t1}}, t9), t13, Con{S.V(w), Con{t6, t1}}, t1, vs, t9, t7, {==}, labels => results => {==}, {\{Ms.Out: +ts => +es => +ds => +xs => +bits => (-t8: Ex.Wasm.Plain = Ex.Wasm.Plain.ok{t1, Ms.St(Ms.Out{ts, es, ds, xs, bits}, gl, pages, t2, oks)}; (-t3 = Ms.St(Ms.Out{ts, es, ds, xs, bits}, gl, pages, mem, oks); (%Equal.sym(Word(64n), Ex.Wasm.addr(t6), t11, Ms.addr(Q.times2(3n, a), t14)) : {Ex.Wasm.stored(Mm.Wasm.Mem.store(8n, t10, _, H.W64(0, U32.from_nat(Q.times2(3n, i))), w), 0, t1, t3) == t8 : Ex.Wasm.Plain}; %Equal.sym(Word(64n), H.W64(0, U32.from_nat(Q.times2(3n, i))), N.from(64n, Q.times2(3n, i)), Q.wide(Q.times2(3n, i), t12)) : {Ex.Wasm.stored(Mm.Wasm.Mem.store(8n, t10, t11, _, w), 0, t1, t3) == t8 : Ex.Wasm.Plain}; (%A.store.word(a, i, pages, Ms.Two.b(mem), w, Ms.few.fits(pages, few), N.fits.more(32n, 32n, Q.times2(3n, a), t14), N.fits.more(32n, 32n, Q.times2(3n, i), t12), has) : {Ex.Wasm.stored(Mm.Wasm.Mem.store(8n, t10, t11, N.from(64n, Q.times2(3n, i)), w), 0, t1, t3) == Ex.Wasm.stored(_, 0, t1, t3) : Ex.Wasm.Plain}; {==})))); \{}} : @o2: Ms.Out -> {Ex.Wasm.exec.store(None{}, t5, Con{S.V(w), Con{t6, t1}}, Ms.St(o2, gl, pages, mem, oks)) == Ex.Wasm.Plain.ok{t1, Ms.St(o2, gl, pages, t2, oks)} : Ex.Wasm.Plain}}(o))
     : {R.Cfg.step(fx, S.At(e, C.As.code(Con{C.As.store{x}, k}, Nil{}), Fg.Vals(Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, st}}, base), vs, s)) == S.At(e, t13, t1, vs, t7) : R.Cfg}))

# the register hp: the local i and its global get the word on the stack
def both(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +i: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(),
  +fi: K.Yes(N.fits(32n, i)), +ne: K.No(Nat.is_eq(U32.to_nat(t), i))) ->
  Goes(fx, Pos(e, n, Em.Put.tee(U32.from_nat(i), Con{Em.Instr.reg_set{0}, ys}), Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
    Pos(e, n, ys, st, base, List.set(&2, Sx.Wasm.Value, ls, i, Ps.Value(hi, lo)), t, h, l, Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, 0n, Ps.Value(hi, lo)), pages, mem, oks)), Em.Put.tee(U32.from_nat(i), Con{Em.Instr.reg_set{0}, ys}), ys, n, z):
  -t4: Fg.El = Fg.El.w{hi, lo}
  -t2 = Ms.St(o, gl, pages, mem, oks)
  +zs = {Con{Em.Instr.reg_set{0}, ys} : Pc.Is()}
  +ls2 = {List.set(&2, Sx.Wasm.Value, ls, i, Ps.Value(hi, lo)) : Pc.Values()}
  R.trans(fx, Pos(e, n, Em.Put.tee(U32.from_nat(i), zs), Con{t4, st}, base, ls, t, h, l, t2), Pos(e, n, zs, Con{t4, st}, base, ls2, t, h, l, t2),
    Pos(e, n, ys, st, base, ls2, t, h, l, Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, 0n, Ps.Value(hi, lo)), pages, mem, oks)), Cost(Em.Put.tee(U32.from_nat(i), zs), n, z), Cost(zs, n, z), Cost(ys, n, z),
    (+k = Lo.Low.code(zs, n); -t1 = Fg.Pos(e, Con{C.As.tee{U32.from_nat(i)}, k}, Con{t4, st}, base, ls, t, h, l, t2); +v = Ps.Value(hi, lo); -t3 = Fg.Pos(e, k, Con{t4, st}, base, Te.set.of2(ls, i, v), t, h, l, t2); R.one(fx, t1, t3, Co.Cost(k, z), (%put.swap(ls, t, i, Ps.Value(h, l), v, fi, ne) : {R.Cfg.step(fx, t1) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(Con{t4, st}, base), _, t2) : R.Cfg}; S.tee(fx, e, U32.from_nat(i), v, C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Ps.Value(h, l)), t2) : {R.Cfg.step(fx, t1) == t3 : R.Cfg}))), reg_set(fx, e, n, z, base, ls2, t, h, l, o, gl, pages, mem, oks, 0n, hi, lo, ys, st, {==}))
