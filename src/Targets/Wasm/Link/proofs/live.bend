# Link: the state at a point of a code
# ====================================
#
# Live: the locals, the registers and the memory of a run are those of Native (Sa.Sees), and
# what does not change in a function: which local is for what, and the most pages.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/index.bend as I
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/frag.bend as Fg
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/grow.bend as Gw
import ./nums.bend as Nu
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./does.bend as Do
import ../../../../Shared/proofs/nums.bend as Nms

# Which local is for what
# -----------------------

# the local for the register hp, when it has one, is the one after t; there is one there
def HpAt(hp: Em.Hp, +t: U32, +ls: Pc.Values()) -> Data:
  match hp:
    case Em.Hp.global{}:
      {Nat.is_lt(1n+U32.to_nat(t), Sa.LenV(ls)) == True{} : Bool}
    case Em.Hp.local{+h, _}:
      K.P2({U32.to_nat(h) == 1n+U32.to_nat(t) : Nat}, {Nat.is_lt(U32.to_nat(h), Sa.LenV(ls)) == True{} : Bool})

def Shape(+hp: Em.Hp, +ws: Sa.Wds(), +ls: Pc.Values(), +t: U32) -> Data:
  K.P2({Nat.is_le(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, K.P2(Fg.InLocals(t, ls), HpAt(hp, t, ls)))

# m, gs, pages, max: the state of Native
def Live(+fx: Ex.Wasm.Fixed, +n: Nu.Nums, +hp: Em.Hp, +ws: Sa.Wds(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat) -> Data:
  K.P2(Sa.Locs(ws, ls, n), K.P2(Sa.Regs(hp, gs, gl, ls, n), K.P2(Sa.Mems(m, 0n, Ms.Two.b(mem), n), K.P2(Sa.Within(m, pages, max, mem, n), K.P2({Nat.is_le(pages, max) == True{} : Bool},
    K.P2(Do.Fixed(fx, gs, max), Shape(hp, ws, ls, t)))))))

# What an expression needs
# ------------------------

def few.of(+pages: Nat, +max: Nat, +lim: Nat, +h: {Nat.is_le(pages, max) == True{} : Bool}, +e: {max == lim : Nat}, +f: A.Few(lim)) -> A.Few(pages):
  A.few.in(pages, K.le.trans(pages, lim, U32.to_nat(65536), (%e : {Nat.is_le(pages, _) == True{} : Bool}; h : {Nat.is_le(pages, lim) == True{} : Bool}), A.few.le(lim, f)))

def few(-fx: Ex.Wasm.Fixed, +pages: Nat, +max: Nat, +lim: Word(Nms.n64()), +el: {Ex.Wasm.Fixed.pages(fx) == lim : Word(Nms.n64())}, h: {Nat.is_le(pages, max) == True{} : Bool}, e: {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}) -> A.Few(pages):
  few.of(pages, max, Gw.Limit(lim), h, (%el : {max == Gw.Limit(_) : Nat}; e : {max == Gw.Limit(lim) : Nat}), Gw.limit.few(lim))

def next.ne(+a: Nat, +b: Nat, e: {b == 1n+a : Nat}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  %Equal.sym(Nat, b, 1n+a, e) : {Nat.is_eq(a, _) == False{} : Bool}
  K.lt.ne(a, 1n+a, K.lt.next(a))

def apart(hp: Em.Hp, +t: U32, -ls: Pc.Values(), h: HpAt(hp, t, ls)) -> Sa.Hp.apart(hp, t):
  match hp:
    case Em.Hp.global{}:
      Unit{}
    case Em.Hp.local{+j, _}:
      (e, _) = h
      next.ne(U32.to_nat(t), U32.to_nat(j), e)

# The next local
# --------------

def hold.set(j: Nat, +g: Nt.Wd, +i: Nat, +k: Nat, +ls: Pc.Values(), -n: Nu.Nums, +v: Sx.Wasm.Value, +ne: {Nat.is_eq(k, i) == False{} : Bool}, h: Sa.Hold.of(j, g, i, ls, n)) -> Sa.Hold.of(j, g, i, List.set(&2, Sx.Wasm.Value, ls, k, v), n):
  match j:
    case 0n:
      (+hi, h1) = h
      (+lo, h2) = h1
      (e, r) = h2
      (hi, (lo, (Equal.trans(Maybe<&2, Sx.Wasm.Value>, List.get(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, k, v), i), List.get(&2, Sx.Wasm.Value, ls, i), Some{Ps.Value(hi, lo)}, I.get.other(Sx.Wasm.Value, ls, k, i, v, ne), e), r)))
    case 1n++q:
      (+a, h0) = h
      (eg, h1) = h0
      (+hi, h2) = h1
      (+lo, h3) = h2
      (e, r) = h3
      (a, (eg, (hi, (lo, (Equal.trans(Maybe<&2, Sx.Wasm.Value>, List.get(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, k, v), i), List.get(&2, Sx.Wasm.Value, ls, i), Some{Ps.Value(hi, lo)}, I.get.other(Sx.Wasm.Value, ls, k, i, v, ne), e), r)))))

# a write to a local that is not the one of the register hp
def Apart(hp: Em.Hp, +k: Nat) -> Data:
  match hp:
    case Em.Hp.global{}:
      Unit
    case Em.Hp.local{h, _}:
      {Nat.is_eq(k, U32.to_nat(h)) == False{} : Bool}

def when.set(b: Bool, +i: Nat, +k: Nat, +ls: Pc.Values(), +v: Sx.Wasm.Value, -x: Sx.Wasm.Value, ne: {Nat.is_eq(k, i) == False{} : Bool}, h: Sa.When(b, Sa.At(ls, i, x))) -> Sa.When(b, Sa.At(List.set(&2, Sx.Wasm.Value, ls, k, v), i, x)):
  match b:
    case False{}:
      Unit{}
    case True{}:
      %h :
        {List.get(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, k, v), i) == _ : Maybe<&2, Sx.Wasm.Value>}
      I.get.other(Sx.Wasm.Value, ls, k, i, v, ne)

def hp.set(hp: Em.Hp, +g: Nt.Wd, +k: Nat, -x: Sx.Wasm.Value, +ls: Pc.Values(), -n: Nu.Nums, +v: Sx.Wasm.Value, +ne: Apart(hp, k), h: Sa.Hold(hp, g, x, ls, n)) -> Sa.Hold(hp, g, x, List.set(&2, Sx.Wasm.Value, ls, k, v), n):
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{+j, +k0}:
      (e, h0) = h
      (+q, h1) = h0
      (a, h2) = h1
      (b, h3) = h2
      (when.set(U32.is_zero(k0), U32.to_nat(j), k, ls, v, x, ne, e), (q, (a, (b, hold.set(q, g, U32.to_nat(j), k, ls, n, v, ne, h3)))))

def regs.set(+hp: Em.Hp, gs: Sa.Wds(), gl: Pc.Values(), +k: Nat, +ls: Pc.Values(), -n: Nu.Nums, +v: Sx.Wasm.Value, ne: Apart(hp, k), h: Sa.Regs(hp, gs, gl, ls, n)) -> Sa.Regs(hp, gs, gl, List.set(&2, Sx.Wasm.Value, ls, k, v), n):
  match gs gl:
    case Con{+g, _} Con{+x, _}:
      (a, b) = h
      (hp.set(hp, g, k, x, ls, n, v, ne, a), b)
    case Nil{} _:
      h
    case Con{_, _} Nil{}:
      h

def below.ne(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}, e: {c == 1n+b : Nat}) -> {Nat.is_eq(a, c) == False{} : Bool}:
  %Equal.sym(Nat, c, 1n+b, e) : {Nat.is_eq(a, _) == False{} : Bool}
  K.lt.ne(a, 1n+b, K.le.lt(a, 1n+b, h))

# the local k <= t is not the one of the register hp
def hp.below(hp: Em.Hp, +t: U32, -ls: Pc.Values(), +k: Nat, +l: {Nat.is_le(k, U32.to_nat(t)) == True{} : Bool}, h: HpAt(hp, t, ls)) -> Apart(hp, k):
  match hp:
    case Em.Hp.global{}:
      Unit{}
    case Em.Hp.local{+j, _}:
      (e, _) = h
      below.ne(k, U32.to_nat(t), U32.to_nat(j), l, e)

def at.set(hp: Em.Hp, +t: U32, +ls: Pc.Values(), +k: Nat, +v: Sx.Wasm.Value, h: HpAt(hp, t, ls)) -> HpAt(hp, t, List.set(&2, Sx.Wasm.Value, ls, k, v)):
  match hp:
    case Em.Hp.global{}:
      %Equal.sym(Nat, Sa.LenV(List.set(&2, Sx.Wasm.Value, ls, k, v)), Sa.LenV(ls), I.set.len(Sx.Wasm.Value, ls, k, v)) : {Nat.is_lt(1n+U32.to_nat(t), _) == True{} : Bool}
      h
    case Em.Hp.local{+j, _}:
      (a, b) = h
      (a, (%Equal.sym(Nat, Sa.LenV(List.set(&2, Sx.Wasm.Value, ls, k, v)), Sa.LenV(ls), I.set.len(Sx.Wasm.Value, ls, k, v)) : {Nat.is_lt(U32.to_nat(j), _) == True{} : Bool}; b : {Nat.is_lt(U32.to_nat(j), Sa.LenV(List.set(&2, Sx.Wasm.Value, ls, k, v))) == True{} : Bool}))

# there are two locals after the words
def at.room(hp: Em.Hp, +t: U32, +ls: Pc.Values(), h: HpAt(hp, t, ls)) -> {Nat.is_lt(1n+U32.to_nat(t), Sa.LenV(ls)) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{+j, _}:
      (a, b) = h
      %a : {Nat.is_lt(_, Sa.LenV(ls)) == True{} : Bool}
      b

# the code binds the word w: it is in the next local
def bind(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, +hp: Em.Hp, +ws: Sa.Wds(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), +gs: Sa.Wds(), -pages: Nat, -max: Nat, +w: Nt.Wd, +v: Sx.Wasm.Value,
  hv: Sa.Val(n, w, v), +l: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Live(fx, n, hp, Nt.Wds.snoc(ws, w), List.set(&2, Sx.Wasm.Value, ls, Sa.Len(ws), v), t, gl, mem, m, gs, pages, max):
  (h1, k1) = h
  (h2, k2) = k1
  (h3, k3) = k2
  (h4, k4) = k3
  (h5, k5) = k4
  (h6, k6) = k5
  (_, k7) = k6
  (x8, x9) = k7
  +h8 = {x8 : Fg.InLocals(t, ls)}
  +h9 = {x9 : HpAt(hp, t, ls)}
  +i = Sa.Len(ws)
  +us = List.set(&2, Sx.Wasm.Value, ls, i, v)
  (Sa.locs.snoc(ws, ls, n, w, v, h1, K.lt.le.lt(i, U32.to_nat(t), Sa.LenV(ls), l, K.lt.weak(U32.to_nat(t), Sa.LenV(ls), h8)), hv),
    (regs.set(hp, gs, gl, i, ls, n, v, hp.below(hp, t, ls, i, K.lt.weak(i, U32.to_nat(t), l), h9), h2), (h3, (h4, (h5, (h6,
      ((%Equal.sym(Nat, Sa.Len(Nt.Wds.snoc(ws, w)), 1n+i, Sa.snoc.len(ws, w)) : {Nat.is_le(_, U32.to_nat(t)) == True{} : Bool}; K.lt.le(i, U32.to_nat(t), l) : {Nat.is_le(Sa.Len(Nt.Wds.snoc(ws, w)), U32.to_nat(t)) == True{} : Bool}),
        ((%Equal.sym(Nat, Sa.LenV(us), Sa.LenV(ls), I.set.len(Sx.Wasm.Value, ls, i, v)) : {Nat.is_lt(U32.to_nat(t), _) == True{} : Bool}; h8 : Fg.InLocals(t, us)), at.set(hp, t, ls, i, v, h9)))))))))

# What the state gives
# --------------------

def locs(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Sa.Locs(ws, ls, n):
  (a, _) = h
  a

def regs(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Sa.Regs(hp, gs, gl, ls, n):
  (_, k1) = h
  (a, _) = k1
  a

def mems(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Sa.Mems(m, 0n, Ms.Two.b(mem), n):
  (_, k1) = h
  (_, k2) = k1
  (a, _) = k2
  a

def in(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Sa.Within(m, pages, max, mem, n):
  (_, k1) = h
  (_, k2) = k1
  (_, k3) = k2
  (a, _) = k3
  a

def in.first(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Sa.InMem(m, 0n, pages):
  K.p2.fst(Sa.InMem(m, 0n, pages), K.P2(A.Has(pages, Nt.Flat.at()), Sa.Arrays(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n)), in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, h))

def most(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) ->
  K.P2({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}):
  (_, k1) = h
  (_, k2) = k1
  (_, k3) = k2
  (_, k4) = k3
  (a, k5) = k4
  (b, _) = k5
  (c, _) = b
  (a, c)

def fixed(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Do.Fixed(fx, gs, max):
  (_, k1) = h
  (_, k2) = k1
  (_, k3) = k2
  (_, k4) = k3
  (_, k5) = k4
  (a, _) = k5
  a

# the state after a change, from its parts
def make(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat,
  a: Sa.Locs(ws, ls, n), b: Sa.Regs(hp, gs, gl, ls, n), c: Sa.Mems(m, 0n, Ms.Two.b(mem), n), d: Sa.Within(m, pages, max, mem, n), e: {Nat.is_le(pages, max) == True{} : Bool}, f: Do.Fixed(fx, gs, max), s: Shape(hp, ws, ls, t)) -> Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max):
  (a, (b, (c, (d, (e, (f, s))))))

def shape(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Shape(hp, ws, ls, t):
  (_, k1) = h
  (_, k2) = k1
  (_, k3) = k2
  (_, k4) = k3
  (_, k5) = k4
  (_, a) = k5
  a

def shape.tmp(-hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, h: Shape(hp, ws, ls, t)) -> {Nat.is_le(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}:
  (a, _) = h
  a

def shape.ready(-hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, h: Shape(hp, ws, ls, t)) -> Fg.InLocals(t, ls):
  (_, b) = h
  (a, _) = b
  a

def shape.hp(-hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, h: Shape(hp, ws, ls, t)) -> HpAt(hp, t, ls):
  (_, b) = h
  (_, a) = b
  a

def ready(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Fg.InLocals(t, ls):
  shape.ready(hp, ws, ls, t, shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, h))

# a memory never has too many pages
def few.pages(-fx: Ex.Wasm.Fixed, +pages: Nat, +max: Nat, h: K.P2({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}), +lim: Word(Nms.n64()), +el: {Ex.Wasm.Fixed.pages(fx) == lim : Word(Nms.n64())}) -> A.Few(pages):
  (a, b) = h
  few(fx, pages, max, lim, el, a, b)

def is_few(+fx: Ex.Wasm.Fixed, -n: Nu.Nums, -hp: Em.Hp, -ws: Sa.Wds(), -ls: Pc.Values(), -t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), +pages: Nat, +max: Nat, h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> A.Few(pages):
  few.pages(fx, pages, max, most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, h), Ex.Wasm.Fixed.pages(fx), {==})

# what an expression sees at this point, whatever is around its code
def sees(-fx: Ex.Wasm.Fixed, -n: Nu.Nums, +hp: Em.Hp, +ws: Sa.Wds(), +ls: Pc.Values(), +t: U32, -gl: Pc.Values(), -mem: Ms.Two, -m: Sa.Wds(), -gs: Sa.Wds(), -pages: Nat, -max: Nat, -o: Ms.Out, -z: Nat, -e: S.Env, -base: Pc.Values(), -oks: List<&2, Bool>,
  +h: Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> Sa.Sees(Pc.Pl{fx, o, n, z, e, base, ls, t, gl, pages, mem, oks}, hp, ws, m, gs, pages):
  +s = shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, h)
  ({==}, (locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, h), (regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, h), (mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, h),
    (shape.tmp(hp, ws, ls, t, s), apart(hp, t, ls, shape.hp(hp, ws, ls, t, s)))))))
