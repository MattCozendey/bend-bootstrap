# Link: the instructions that change something
# ============================================
#
# A move is one step of a run that changes the locals, the registers or the memory: from
# the start of the code xs to the start of the code after it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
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
import ../../../../Shared/proofs/nums.bend as Nms

# a run before the code xs, with the operands st on base, and the halves h and l in the
# local t of ls
def Pos(e: S.Env, +n: Nu.Nums, xs: Pc.Is(), st: Pc.Els(), base: Pc.Values(), +ls: Pc.Values(), +t: U32, h: U32, l: U32, s: Ex.Wasm.Store) -> R.Cfg:
  Fg.Pos(e, Lo.Low.code(xs, n), st, base, ls, t, h, l, s)

def Cost(xs: Pc.Is(), +n: Nu.Nums, +z: Nat) -> Nat:
  Co.Cost(Lo.Low.code(xs, n), z)

# from the code xs to the code ys
def Goes(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -d: R.Cfg, -xs: Pc.Is(), -ys: Pc.Is(), -n: Nu.Nums, -z: Nat) -> Data:
  R.Goes(fx, c, d, Cost(xs, n, z), Cost(ys, n, z))

# Lists of values
# ---------------

def set.swap(ls: Pc.Values(), i: Nat, j: Nat, +v: Sx.Wasm.Value, +w: Sx.Wasm.Value, h: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, i, v), j, w) == List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, j, w), i, v) : Pc.Values()}:
  match ls i j:
    case Nil{} _ _:
      {==}
    case Con{+x, +rest} 0n 0n:
      K.ft({List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, Con{x, rest}, 0n, v), 0n, w) == List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, Con{x, rest}, 0n, w), 0n, v) : Pc.Values()}, h)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{+x, +rest} 1n++p 1n++q:
      Equal.cong(Pc.Values(), Pc.Values(), l => Con{x, l}, List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, rest, p, v), q, w), List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, rest, q, w), p, v), set.swap(rest, p, q, v, w, h))

# a write to the local i, whatever is in the local t
def put.swap(+ls: Pc.Values(), +t: U32, +i: Nat, +v: Sx.Wasm.Value, +w: Sx.Wasm.Value, +fi: {N.fits(Nms.n32(), i) == True{} : Bool}, +ne: {Nat.is_eq(U32.to_nat(t), i) == False{} : Bool}) ->
  {Ex.Wasm.put(Sx.Wasm.Value, Fg.put(ls, t, v), U32.from_nat(i), w) == Fg.put(List.set(&2, Sx.Wasm.Value, ls, i, w), t, v) : Pc.Values()}:
  +j = U32.to_nat(t)
  %Equal.sym(Pc.Values(), Fg.put(ls, t, v), List.set(&2, Sx.Wasm.Value, ls, j, v), Lc.put.set(ls, t, v)) : {Ex.Wasm.put(Sx.Wasm.Value, _, U32.from_nat(i), w) == Fg.put(List.set(&2, Sx.Wasm.Value, ls, i, w), t, v) : Pc.Values()}
  %Equal.sym(Pc.Values(), Ex.Wasm.put(Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, j, v), U32.from_nat(i), w), List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, j, v), i, w), I.put(Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, j, v), i, w, fi)) :
    {_ == Fg.put(List.set(&2, Sx.Wasm.Value, ls, i, w), t, v) : Pc.Values()}
  %Equal.sym(Pc.Values(), Fg.put(List.set(&2, Sx.Wasm.Value, ls, i, w), t, v), List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, i, w), j, v), Lc.put.set(List.set(&2, Sx.Wasm.Value, ls, i, w), t, v)) :
    {List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, j, v), i, w) == _ : Pc.Values()}
  set.swap(ls, j, i, v, w, ne)

# Locals and registers
# --------------------

# local.set
def set(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +s: Ex.Wasm.Store, +i: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(),
  +fi: {N.fits(Nms.n32(), i) == True{} : Bool}, +ne: {Nat.is_eq(U32.to_nat(t), i) == False{} : Bool}) ->
  Goes(fx, Pos(e, n, Em.Put.set(U32.from_nat(i), ys), Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s), Pos(e, n, ys, st, base, List.set(&2, Sx.Wasm.Value, ls, i, Ps.Value(hi, lo)), t, h, l, s), Em.Put.set(U32.from_nat(i), ys), ys, n, z):
  +k = Lo.Low.code(ys, n)
  +v = Ps.Value(hi, lo)
  R.one(fx, Fg.Pos(e, Con{C.As.set{U32.from_nat(i)}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s), Fg.Pos(e, k, st, base, List.set(&2, Sx.Wasm.Value, ls, i, v), t, h, l, s), Co.Cost(k, z),
    (%put.swap(ls, t, i, Ps.Value(h, l), v, fi, ne) : {R.Cfg.step(fx, Fg.Pos(e, Con{C.As.set{U32.from_nat(i)}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s)) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(st, base), _, s) : R.Cfg};
     S.set(fx, e, U32.from_nat(i), v, C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Ps.Value(h, l)), s)
     : {R.Cfg.step(fx, Fg.Pos(e, Con{C.As.set{U32.from_nat(i)}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s)) == Fg.Pos(e, k, st, base, List.set(&2, Sx.Wasm.Value, ls, i, v), t, h, l, s) : R.Cfg}))

# local.tee: the word stays on the stack
def tee(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +s: Ex.Wasm.Store, +i: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(),
  +fi: {N.fits(Nms.n32(), i) == True{} : Bool}, +ne: {Nat.is_eq(U32.to_nat(t), i) == False{} : Bool}) ->
  Goes(fx, Pos(e, n, Em.Put.tee(U32.from_nat(i), ys), Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s), Pos(e, n, ys, Con{Fg.El.w{hi, lo}, st}, base, List.set(&2, Sx.Wasm.Value, ls, i, Ps.Value(hi, lo)), t, h, l, s), Em.Put.tee(U32.from_nat(i), ys), ys, n, z):
  +k = Lo.Low.code(ys, n)
  +v = Ps.Value(hi, lo)
  R.one(fx, Fg.Pos(e, Con{C.As.tee{U32.from_nat(i)}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s), Fg.Pos(e, k, Con{Fg.El.w{hi, lo}, st}, base, List.set(&2, Sx.Wasm.Value, ls, i, v), t, h, l, s), Co.Cost(k, z),
    (%put.swap(ls, t, i, Ps.Value(h, l), v, fi, ne) : {R.Cfg.step(fx, Fg.Pos(e, Con{C.As.tee{U32.from_nat(i)}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s)) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(Con{Fg.El.w{hi, lo}, st}, base), _, s) : R.Cfg};
     S.tee(fx, e, U32.from_nat(i), v, C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Ps.Value(h, l)), s)
     : {R.Cfg.step(fx, Fg.Pos(e, Con{C.As.tee{U32.from_nat(i)}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s)) == Fg.Pos(e, k, Con{Fg.El.w{hi, lo}, st}, base, List.set(&2, Sx.Wasm.Value, ls, i, v), t, h, l, s) : R.Cfg}))

# global.set
def regs.set(+o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +i: Nat, +v: Sx.Wasm.Value, +fi: {N.fits(Nms.n32(), i) == True{} : Bool}) ->
  {Ex.Wasm.Store.with_globals(Ms.St(o, gl, pages, mem, oks), Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(Ms.St(o, gl, pages, mem, oks)), U32.from_nat(i), v)) == Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, i, v), pages, mem, oks) : Ex.Wasm.Store}:
  %Equal.sym(Pc.Values(), Ex.Wasm.Store.globals(Ms.St(o, gl, pages, mem, oks)), gl, Ms.st.globals(o, gl, pages, mem, oks)) :
    {Ex.Wasm.Store.with_globals(Ms.St(o, gl, pages, mem, oks), Ex.Wasm.put(Sx.Wasm.Value, _, U32.from_nat(i), v)) == Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, i, v), pages, mem, oks) : Ex.Wasm.Store}
  %Equal.sym(Pc.Values(), Ex.Wasm.put(Sx.Wasm.Value, gl, U32.from_nat(i), v), List.set(&2, Sx.Wasm.Value, gl, i, v), I.put(Sx.Wasm.Value, gl, i, v, fi)) :
    {Ex.Wasm.Store.with_globals(Ms.St(o, gl, pages, mem, oks), _) == Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, i, v), pages, mem, oks) : Ex.Wasm.Store}
  Ms.st.with_globals(o, gl, pages, mem, oks, List.set(&2, Sx.Wasm.Value, gl, i, v))

def reg_set(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +i: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(),
  +fi: {N.fits(Nms.n32(), i) == True{} : Bool}) ->
  Goes(fx, Pos(e, n, Con{Em.Instr.reg_set{U32.from_nat(i)}, ys}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Pos(e, n, ys, st, base, ls, t, h, l, Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, i, Ps.Value(hi, lo)), pages, mem, oks)), Con{Em.Instr.reg_set{U32.from_nat(i)}, ys}, ys, n, z):
  +k = Lo.Low.code(ys, n)
  +v = Ps.Value(hi, lo)
  +s = Ms.St(o, gl, pages, mem, oks)
  R.one(fx, Fg.Pos(e, Con{C.As.reg_set{U32.from_nat(i)}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s), Fg.Pos(e, k, st, base, ls, t, h, l, Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, i, v), pages, mem, oks)), Co.Cost(k, z),
    (%regs.set(o, gl, pages, mem, oks, i, v, fi) : {R.Cfg.step(fx, Fg.Pos(e, Con{C.As.reg_set{U32.from_nat(i)}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s)) == Fg.Pos(e, k, st, base, ls, t, h, l, _) : R.Cfg};
     S.reg_set(fx, e, U32.from_nat(i), v, C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Ps.Value(h, l)), s)
     : {R.Cfg.step(fx, Fg.Pos(e, Con{C.As.reg_set{U32.from_nat(i)}, k}, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s)) == Fg.Pos(e, k, st, base, ls, t, h, l, Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, i, v), pages, mem, oks)) : R.Cfg}))

# Memory
# ------

def pos.store(-en: S.Env, -i: Nat, -a: Nat, -hi: U32, -lo: U32, -k: List<&2, C.As>, -st: Pc.Els(), -base: Pc.Values(), -vs: Pc.Values(), -s: Ex.Wasm.Store) ->
  {S.At(en, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i)))}, C.As.code(k, Nil{})}, Con{S.V(H.W64(hi, lo)), Con{Ms.Num(Q.times2(3n, a)), Fg.Vals(st, base)}}, vs, s) ==
    S.At(en, C.As.code(Con{C.As.store{U32.from_nat(Q.times2(3n, i))}, k}, Nil{}), Fg.Vals(Con{Fg.El.w{hi, lo}, Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}}, base), vs, s) : R.Cfg}:
  {==}

# i64.store of a word at the address 8a, as an i32, with the offset 8i
def store32(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +a: Nat, +i: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(),
  +few: A.Few(pages), +has: A.Has(pages, Nat.add(a, i))) ->
  Goes(fx, Pos(e, n, Con{Em.Instr.store{U32.from_nat(Q.times2(3n, i))}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
    Pos(e, n, ys, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Mem.set(Nat.add(a, i), mem, H.W64(hi, lo)), oks)), Con{Em.Instr.store{U32.from_nat(Q.times2(3n, i))}, ys}, ys, n, z):
  +k = Lo.Low.code(ys, n)
  +vs = Fg.put(ls, t, Ps.Value(h, l))
  +s = Ms.St(o, gl, pages, mem, oks)
  +x = U32.from_nat(Q.times2(3n, i))
  +y = U32.from_nat(Q.times2(3n, a))
  +w = H.W64(hi, lo)
  R.one(fx, Fg.Pos(e, Con{C.As.store{x}, k}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, st}}, base, ls, t, h, l, s), Fg.Pos(e, k, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Mem.set(Nat.add(a, i), mem, w), oks)), Co.Cost(k, z),
    (%pos.store(e, i, a, hi, lo, k, st, base, vs, s) : {R.Cfg.step(fx, _) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, Ms.St(o, gl, pages, Ms.Mem.set(Nat.add(a, i), mem, w), oks)) : R.Cfg};
     Ms.store(fx, e, o, gl, pages, mem, oks, a, i, w, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, few, has)
     : {R.Cfg.step(fx, S.At(e, C.As.code(Con{C.As.store{x}, k}, Nil{}), Fg.Vals(Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, st}}, base), vs, s)) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, Ms.St(o, gl, pages, Ms.Mem.set(Nat.add(a, i), mem, w), oks)) : R.Cfg}))

def fits.parts(+pages: Nat, +a: Nat, +i: Nat, +few: A.Few(pages), +has: A.Has(pages, Nat.add(a, i))) -> K.P2({N.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}, {N.fits(Nms.n32(), Q.times2(3n, i)) == True{} : Bool}):
  +f = Ms.has.fits.sum(pages, a, i, few, has)
  (N.fits.add(Nms.n32(), Q.times2(3n, a), Q.times2(3n, i), f), N.fits.part(Q.times2(3n, a), Nms.n32(), Q.times2(3n, i), f))

# the same, for the numbers as Emit writes them
def store(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +a: Nat, +i: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(),
  +few: A.Few(pages), +has: A.Has(pages, Nat.add(a, i))) ->
  Goes(fx, Pos(e, n, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a)}, st}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
    Pos(e, n, ys, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Mem.set(Nat.add(a, i), mem, H.W64(hi, lo)), oks)), Con{Em.Instr.store{Em.Eight(i)}, ys}, ys, n, z):
  +f = fits.parts(pages, a, i, few, has)
  %Equal.sym(U32, Em.Eight(i), U32.from_nat(Q.times2(3n, i)), Ps.eight(i, K.p2.snd({N.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}, {N.fits(Nms.n32(), Q.times2(3n, i)) == True{} : Bool}, f))) :
    Goes(fx, Pos(e, n, Con{Em.Instr.store{_}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a)}, st}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
      Pos(e, n, ys, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Mem.set(Nat.add(a, i), mem, H.W64(hi, lo)), oks)), Con{Em.Instr.store{_}, ys}, ys, n, z)
  %Equal.sym(U32, Em.Eight(a), U32.from_nat(Q.times2(3n, a)), Ps.eight(a, K.p2.fst({N.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}, {N.fits(Nms.n32(), Q.times2(3n, i)) == True{} : Bool}, f))) :
    Goes(fx, Pos(e, n, Con{Em.Instr.store{U32.from_nat(Q.times2(3n, i))}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{_}, st}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
      Pos(e, n, ys, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Mem.set(Nat.add(a, i), mem, H.W64(hi, lo)), oks)), Con{Em.Instr.store{U32.from_nat(Q.times2(3n, i))}, ys}, ys, n, z)
  store32(fx, e, n, z, base, ls, t, h, l, o, gl, pages, mem, oks, a, i, hi, lo, ys, st, few, has)

def pos.store8(-en: S.Env, -b0: Bool, -b1: Bool, -b2: Bool, -j: Nat, -hi: U32, -lo: U32, -k: List<&2, C.As>, -st: Pc.Els(), -base: Pc.Values(), -vs: Pc.Values(), -s: Ex.Wasm.Store) ->
  {S.At(en, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, C.As.code(k, Nil{})}, Con{S.V(H.W64(hi, lo)), Con{Ms.Num(A.Addr(b0, b1, b2, j)), Fg.Vals(st, base)}}, vs, s) ==
    S.At(en, C.As.code(Con{C.As.store8{}, k}, Nil{}), Fg.Vals(Con{Fg.El.w{hi, lo}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, st}}, base), vs, s) : R.Cfg}:
  {==}

# i64.store8 of a byte in the word j
def store8(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +hi: U32, +b: Word(8n), +ys: Pc.Is(), +st: Pc.Els(),
  +few: A.Few(pages), +has: A.Has(pages, j)) ->
  Goes(fx, Pos(e, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, Ms.Byte(b)}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, st}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
    Pos(e, n, ys, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Mem.byte.set(b0, b1, b2, j, mem, b), oks)), Con{Em.Instr.store8{}, ys}, ys, n, z):
  +k = Lo.Low.code(ys, n)
  +vs = Fg.put(ls, t, Ps.Value(h, l))
  +s = Ms.St(o, gl, pages, mem, oks)
  +y = U32.from_nat(A.Addr(b0, b1, b2, j))
  +lo = Ms.Byte(b)
  R.one(fx, Fg.Pos(e, Con{C.As.store8{}, k}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, st}}, base, ls, t, h, l, s), Fg.Pos(e, k, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Mem.byte.set(b0, b1, b2, j, mem, b), oks)), Co.Cost(k, z),
    (%pos.store8(e, b0, b1, b2, j, hi, lo, k, st, base, vs, s) : {R.Cfg.step(fx, _) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, Ms.St(o, gl, pages, Ms.Mem.byte.set(b0, b1, b2, j, mem, b), oks)) : R.Cfg};
     %Ms.byte.low(hi, b) : {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{8n}, C.arg1()}, C.As.code(k, Nil{})}, Con{S.V(H.W64(hi, lo)), Con{Ms.Num(A.Addr(b0, b1, b2, j)), Fg.Vals(st, base)}}, vs, s)) ==
       S.At(e, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, Ms.St(o, gl, pages, Ms.Mem.byte.set(b0, b1, b2, j, mem, _), oks)) : R.Cfg};
     Ms.store8(fx, e, o, gl, pages, mem, oks, b0, b1, b2, j, H.W64(hi, lo), C.As.code(k, Nil{}), Fg.Vals(st, base), vs, few, has)
     : {R.Cfg.step(fx, S.At(e, C.As.code(Con{C.As.store8{}, k}, Nil{}), Fg.Vals(Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, st}}, base), vs, s)) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, Ms.St(o, gl, pages, Ms.Mem.byte.set(b0, b1, b2, j, mem, b), oks)) : R.Cfg}))

# the register hp: the local i and its global get the word on the stack
def both(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +i: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(),
  +fi: {N.fits(Nms.n32(), i) == True{} : Bool}, +ne: {Nat.is_eq(U32.to_nat(t), i) == False{} : Bool}) ->
  Goes(fx, Pos(e, n, Em.Put.tee(U32.from_nat(i), Con{Em.Instr.reg_set{0}, ys}), Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
    Pos(e, n, ys, st, base, List.set(&2, Sx.Wasm.Value, ls, i, Ps.Value(hi, lo)), t, h, l, Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, 0n, Ps.Value(hi, lo)), pages, mem, oks)), Em.Put.tee(U32.from_nat(i), Con{Em.Instr.reg_set{0}, ys}), ys, n, z):
  +zs = {Con{Em.Instr.reg_set{0}, ys} : Pc.Is()}
  +ls2 = {List.set(&2, Sx.Wasm.Value, ls, i, Ps.Value(hi, lo)) : Pc.Values()}
  R.trans(fx, Pos(e, n, Em.Put.tee(U32.from_nat(i), zs), Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Pos(e, n, zs, Con{Fg.El.w{hi, lo}, st}, base, ls2, t, h, l, Ms.St(o, gl, pages, mem, oks)),
    Pos(e, n, ys, st, base, ls2, t, h, l, Ms.St(o, List.set(&2, Sx.Wasm.Value, gl, 0n, Ps.Value(hi, lo)), pages, mem, oks)), Cost(Em.Put.tee(U32.from_nat(i), zs), n, z), Cost(zs, n, z), Cost(ys, n, z),
    tee(fx, e, n, z, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks), i, hi, lo, zs, st, fi, ne), reg_set(fx, e, n, z, base, ls2, t, h, l, o, gl, pages, mem, oks, 0n, hi, lo, ys, st, {==}))

# The second memory
# -----------------

def pos.far.store(-en: S.Env, -a: Nat, -hi: U32, -lo: U32, -k: List<&2, C.As>, -st: Pc.Els(), -base: Pc.Values(), -vs: Pc.Values(), -s: Ex.Wasm.Store) ->
  {S.At(en, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, C.As.code(k, Nil{})}, Con{S.V(H.W64(hi, lo)), Con{Ms.Num(Q.times2(3n, a)), Fg.Vals(st, base)}}, vs, s) ==
    S.At(en, C.As.code(Con{C.As.far_store{}, k}, Nil{}), Fg.Vals(Con{Fg.El.w{hi, lo}, Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}}, base), vs, s) : R.Cfg}:
  {==}

def pos.far.load(-en: S.Env, -a: Nat, -k: List<&2, C.As>, -st: Pc.Els(), -base: Pc.Values(), -vs: Pc.Values(), -s: Ex.Wasm.Store) ->
  {S.At(en, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, C.As.code(k, Nil{})}, Con{Ms.Num(Q.times2(3n, a)), Fg.Vals(st, base)}, vs, s) ==
    S.At(en, C.As.code(Con{C.As.far_load{}, k}, Nil{}), Fg.Vals(Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}, base), vs, s) : R.Cfg}:
  {==}

# i64.load of the word at the address 8a, as Emit writes it
def far.load(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +a: Nat, +ys: Pc.Is(), +st: Pc.Els(), +few: A.Few(Ms.Two.q(mem)), +has: A.Has(Ms.Two.q(mem), a)) ->
  Goes(fx, Pos(e, n, Con{Em.Instr.flat_load{}, ys}, Con{Fg.El.u{Em.Eight(a)}, st}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
    Pos(e, n, ys, Con{Fg.El.w{H.hi(A.Mem.word(a, Ms.Two.f(mem))), H.lo(A.Mem.word(a, Ms.Two.f(mem)))}, st}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Con{Em.Instr.flat_load{}, ys}, ys, n, z):
  +k = Lo.Low.code(ys, n)
  +vs = Fg.put(ls, t, Ps.Value(h, l))
  +s = Ms.St(o, gl, pages, mem, oks)
  +y = U32.from_nat(Q.times2(3n, a))
  +v = A.Mem.word(a, Ms.Two.f(mem))
  %Equal.sym(U32, Em.Eight(a), U32.from_nat(Q.times2(3n, a)), Ps.eight(a, Ms.has.fits(Ms.Two.q(mem), a, few, has))) :
    Goes(fx, Pos(e, n, Con{Em.Instr.flat_load{}, ys}, Con{Fg.El.u{_}, st}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
      Pos(e, n, ys, Con{Fg.El.w{H.hi(v), H.lo(v)}, st}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Con{Em.Instr.flat_load{}, ys}, ys, n, z)
  R.one(fx, Fg.Pos(e, Con{C.As.far_load{}, k}, Con{Fg.El.u{y}, st}, base, ls, t, h, l, s), Fg.Pos(e, k, Con{Fg.El.w{H.hi(v), H.lo(v)}, st}, base, ls, t, h, l, s), Co.Cost(k, z),
    (%pos.far.load(e, a, k, st, base, vs, s) : {R.Cfg.step(fx, _) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(Con{Fg.El.w{H.hi(v), H.lo(v)}, st}, base), vs, s) : R.Cfg};
     %Equal.sym(Word(Nms.n64()), H.W64(H.hi(v), H.lo(v)), v, H.eta(v)) : {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg.far()}, C.As.code(k, Nil{})}, Con{Ms.Num(Q.times2(3n, a)), Fg.Vals(st, base)}, vs, s)) == S.At(e, C.As.code(k, Nil{}), Con{S.V(_), Fg.Vals(st, base)}, vs, s) : R.Cfg};
     Ms.far.load(fx, e, o, gl, pages, mem, oks, a, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, few, has)
     : {R.Cfg.step(fx, S.At(e, C.As.code(Con{C.As.far_load{}, k}, Nil{}), Fg.Vals(Con{Fg.El.u{y}, st}, base), vs, s)) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(Con{Fg.El.w{H.hi(v), H.lo(v)}, st}, base), vs, s) : R.Cfg}))

# i64.store of a word there
def far.store(-fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +o: Ms.Out, +gl: Pc.Values(), +pages: Nat, +mem: Ms.Two, +oks: List<&2, Bool>, +a: Nat, +hi: U32, +lo: U32, +ys: Pc.Is(), +st: Pc.Els(), +few: A.Few(Ms.Two.q(mem)), +has: A.Has(Ms.Two.q(mem), a)) ->
  Goes(fx, Pos(e, n, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a)}, st}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
    Pos(e, n, ys, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.far(mem, A.Mem.set(a, Ms.Two.f(mem), H.W64(hi, lo))), oks)), Con{Em.Instr.flat_store{}, ys}, ys, n, z):
  +k = Lo.Low.code(ys, n)
  +vs = Fg.put(ls, t, Ps.Value(h, l))
  +s = Ms.St(o, gl, pages, mem, oks)
  +y = U32.from_nat(Q.times2(3n, a))
  +w = H.W64(hi, lo)
  %Equal.sym(U32, Em.Eight(a), U32.from_nat(Q.times2(3n, a)), Ps.eight(a, Ms.has.fits(Ms.Two.q(mem), a, few, has))) :
    Goes(fx, Pos(e, n, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{_}, st}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)),
      Pos(e, n, ys, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.far(mem, A.Mem.set(a, Ms.Two.f(mem), H.W64(hi, lo))), oks)), Con{Em.Instr.flat_store{}, ys}, ys, n, z)
  R.one(fx, Fg.Pos(e, Con{C.As.far_store{}, k}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, st}}, base, ls, t, h, l, s), Fg.Pos(e, k, st, base, ls, t, h, l, Ms.St(o, gl, pages, Ms.Two.far(mem, A.Mem.set(a, Ms.Two.f(mem), w)), oks)), Co.Cost(k, z),
    (%pos.far.store(e, a, hi, lo, k, st, base, vs, s) : {R.Cfg.step(fx, _) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, Ms.St(o, gl, pages, Ms.Two.far(mem, A.Mem.set(a, Ms.Two.f(mem), w)), oks)) : R.Cfg};
     Ms.far.store(fx, e, o, gl, pages, mem, oks, a, w, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, few, has)
     : {R.Cfg.step(fx, S.At(e, C.As.code(Con{C.As.far_store{}, k}, Nil{}), Fg.Vals(Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, st}}, base), vs, s)) == S.At(e, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, Ms.St(o, gl, pages, Ms.Two.far(mem, A.Mem.set(a, Ms.Two.f(mem), w)), oks)) : R.Cfg}))
