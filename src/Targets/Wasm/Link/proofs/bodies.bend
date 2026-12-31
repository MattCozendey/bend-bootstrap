# Link: a valid function of the program is a valid function of the module
# =======================================================================
#
# When 32 bits hold the size of its code (body).

import Base
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/read.bend as R
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/valid.bend as V
import ../../shared/proofs/typed.bend as T
import ../../shared/proofs/modvalid.bend as Mv
import ./nums.bend as Nu
import ./low.bend as Lo
import ./adds.bend as Ad
import ./exprs.bend as Ex
import ./fits.bend as Fi
import ./codes.bend as Co
import ./size.bend as Si
import ./locals.bend as Lc
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nms

# Numbers
# -------

def fits.max(b: Bool, +x: Nat, +y: Nat, +w: Nat, e: {Nat.is_lt(x, y) == b : Bool}, hx: {N.fits(w, x) == True{} : Bool}, hy: {N.fits(w, y) == True{} : Bool}) -> {N.fits(w, Nat.max(x, y)) == True{} : Bool}:
  match b:
    case True{}:
      %Mx.max.lt(x, y, e) : {N.fits(w, _) == True{} : Bool}
      hy
    case False{}:
      %Mx.max.ge(x, y, e) : {N.fits(w, _) == True{} : Bool}
      hx

def add.le(+a: Nat, +b: Nat, +m: Nat, h: {Nat.is_le(a, m) == True{} : Bool}, g: {Nat.is_le(b, m) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, b), Nat.add(m, m)) == True{} : Bool}:
  K.le.trans(Nat.add(a, b), Nat.add(a, m), Nat.add(m, m), K.le.mono(a, b, m, g), (%K.add.comm(m, a) : {Nat.is_le(_, Nat.add(m, m)) == True{} : Bool}; K.le.mono(m, a, m, h) : {Nat.is_le(Nat.add(a, m), Nat.add(m, m)) == True{} : Bool}))

# the sum of two numbers of w bits has one bit more
def fits.sum(+a: Nat, +b: Nat, +w: Nat, +h: {N.fits(w, a) == True{} : Bool}, +g: {N.fits(w, b) == True{} : Bool}) -> {N.fits(1n+w, Nat.add(a, b)) == True{} : Bool}:
  +m = Nat.max(a, b)
  N.fits.le(1n+w, Nat.add(a, b), Nat.double(m), (%Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Q.twice(m)) : {Nat.is_le(Nat.add(a, b), _) == True{} : Bool}; add.le(a, b, m, Mx.max.l(a, b), Mx.max.r(a, b)) : {Nat.is_le(Nat.add(a, b), Nat.double(m)) == True{} : Bool}),
    Q.fits.double(m, w, fits.max(Nat.is_lt(a, b), a, b, w, {==}, h, g)))

# the words of a function, and two locals more
def words.fit(+n: Nat, h: {Nat.is_lt(n, Nt.Fun.limit()) == True{} : Bool}) -> {N.fits(Nms.n31(), 2n+n) == True{} : Bool}:
  N.fits.le(Nms.n31(), 2n+n, 1n+Nt.Fun.limit(), K.le.both(1n+n, Nt.Fun.limit(), K.lt.le(n, Nt.Fun.limit(), h)), N.fits.pred(Nms.n31(), 1n+Nt.Fun.limit(), (%{{==} : {Nat.add(Nms.n16(), 15n) == Nms.n31() : Nat}} : {N.fits(_, 2n+Nt.Fun.limit()) == True{} : Bool}; Nh.limit.fits.at(15n))))

# Sizes
# -----

def Body.xs(b: Em.Body) -> List<&2, Em.Instr>:
  match b:
    case Em.Body{_, _, xs}:
      xs

def locals.le(ls: Maybe<&2, U32>, +r: List<&2, Word(8n)>) -> {Nat.is_le(F.len(r), F.len(F.Locals.bytes(ls, r))) == True{} : Bool}:
  match ls:
    case None{}:
      K.le.succ(F.len(r), F.len(r), K.le.refl(F.len(r)))
    case Some{+k}:
      +s = L.Uleb(k, U321.Put(126, r))
      K.le.succ(F.len(r), F.len(s), K.le.trans(F.len(r), 1n+F.len(r), F.len(s), K.le.succ(F.len(r), F.len(r), K.le.refl(F.len(r))), F.skips.le(s, U321.Put(126, r), R.skip.uleb(k, U321.Put(126, r)))))

# a function has two bytes or more for each local that it sets
def sets.le(b: Em.Body, +n: Nu.Nums) -> {Nat.is_le(Nat.double(Ad.Sets(Body.xs(b))), F.len(F.Fn.body(Lo.Low.fn(b, n), Nil{}))) == True{} : Bool}:
  match b:
    case Em.Body{_, +ls, +xs}:
      +s = C.As.bytes(Lo.Low.code(xs, n), U321.Put(11, Nil{}))
      +m = Nat.double(Ad.Sets(xs))
      K.le.trans(m, Nat.add(m, 1n), F.len(F.Locals.bytes(ls, s)), K.le.add(m, 1n), K.le.trans(Nat.add(m, 1n), F.len(s), F.len(F.Locals.bytes(ls, s)), Si.sets(xs, n, U321.Put(11, Nil{})), locals.le(ls, s)))

# What a function needs
# ---------------------

# the number of registers, the labels, and the program in the module, for any locals
def Here(+cn: V.Cn, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +w: Nat) -> Data:
  K.P2(Nu.Made(n), K.P2({Ex.Cn.regs(cn) == 8n : Nat}, Co.Good(fs, Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}}, w)))

def here.good(+cn: V.Cn, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +w: Nat, +l: Ad.Lim, +lb: T.Labels(), h: Here(cn, n, fs, w)) -> Co.Good(fs, Ad.Cx{cn, n, l, lb}, w):
  (_, r) = h
  (_, g) = r
  g

def here.type(+cn: V.Cn, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +w: Nat, +m: Nat, h: Here(cn, n, fs, w), e: {Nat.is_lt(m, w) == True{} : Bool}) -> {V.Cn.type(cn, Em.Type.words(m)) == Some{It.Ty{m, True{}}} : Maybe<&2, It.Ty>}:
  (_, r) = h
  (_, g) = r
  (_, t) = g
  (a, _) = t
  Fi.type.at(Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}}, w, m, a, e)

# The form of a function
# ----------------------

# the code c in a function that holds r
def Inner(r: Em.Seen, +n: U32, +c: Nt.Ins, +me: Em.Self) -> List<&2, Em.Instr>:
  match r:
    case Em.Seen{+m, False{}}:
      Em.Ins.code(c, n, Em.At{m, Em.Hp.global{}}, me)
    case Em.Seen{+m, True{}}:
      +h = U32.inc(m)
      Con{Em.Instr.reg{0}, Em.Put.set(h, Em.Ins.code(c, n, Em.At{m, Em.Hp.local{h, 0}}, me))}

# the function f of k words is a loop or not
def Me(b: Bool, f: Nt.Fn, k: Nat) -> Em.Self:
  match b:
    case True{}:
      Em.Self.loop{f, k, 0n}
    case False{}:
      Em.Self.none{}

def Wrap(b: Bool, xs: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  match b:
    case True{}:
      [Em.Instr.loop{xs}]
    case False{}:
      xs

def Seen.locals(r: Em.Seen) -> U32:
  match r:
    case Em.Seen{m, _}:
      m

def Shape(+b: Bool, +r: Em.Seen, +f: Nt.Fn, +k: Nat, +n: U32, +c: Nt.Ins) -> Em.Body:
  Em.Body{Em.Type.words(k), Some{U32.add(2, U32.sub(Seen.locals(r), n))}, Wrap(b, Inner(r, n, c, Me(b, f, k)))}

def shape.body(r: Em.Seen, +t: U32, +n: U32, +c: Nt.Ins) -> {Em.Fun.body(r, t, n, c) == Em.Body{t, Some{U32.add(2, U32.sub(Seen.locals(r), n))}, Inner(r, n, c, Em.Self.none{})} : Em.Body}:
  match r:
    case Em.Seen{_, False{}}:
      {==}
    case Em.Seen{_, True{}}:
      {==}

def shape.loop(r: Em.Seen, +t: U32, +n: U32, +c: Nt.Ins, +me: Em.Self) -> {Em.Loop.body(r, t, n, c, me) == Em.Body{t, Some{U32.add(2, U32.sub(Seen.locals(r), n))}, [Em.Instr.loop{Inner(r, n, c, me)}]} : Em.Body}:
  match r:
    case Em.Seen{_, False{}}:
      {==}
    case Em.Seen{_, True{}}:
      {==}

def shape.of(b: Bool, +f: Nt.Fn, +k: Nat, +n: U32, +c: Nt.Ins) -> {Em.Fun.of(b, f, k, n, c) == Shape(b, Em.Ins.seen(c, n, Em.Seen{0, False{}}), f, k, n, c) : Em.Body}:
  match b:
    case True{}:
      shape.loop(Em.Ins.seen(c, n, Em.Seen{0, False{}}), Em.Type.words(k), n, c, Em.Self.loop{f, k, 0n})
    case False{}:
      shape.body(Em.Ins.seen(c, n, Em.Seen{0, False{}}), Em.Type.words(k), n, c)

def IsLoop(+f: Nt.Fn, +k: Nat, +c: Nt.Ins) -> Bool:
  Em.Fn.loops(f, k) && Em.Ins.again(c, f, k)

def shape(+f: Nt.Fn, +k: Nat, +c: Nt.Ins) -> {Em.Fun.put(Nt.Fun{f, k, c}) == Shape(IsLoop(f, k, c), Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}), f, k, U32.from_nat(k), c) : Em.Body}:
  shape.of(IsLoop(f, k, c), f, k, U32.from_nat(k), c)

# where the code c is
def In(b: Bool, +cx: Ad.Cx) -> Ad.Cx:
  match b:
    case True{}:
      Ad.Cx.again(cx)
    case False{}:
      cx

def me(b: Bool, +f: Nt.Fn, +k: Nat, -cx: Ad.Cx) -> Co.Me(Me(b, f, k), In(b, cx), k):
  match b:
    case True{}:
      ({==}, ({==}, K.le.refl(k)))
    case False{}:
      Unit{}

def and.true(a: Bool, h: {a == True{} : Bool}) -> {Bool.and(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def wrap(b: Bool, +xs: List<&2, Em.Instr>, +cx: Ad.Cx, +j: Nat, h: Ad.Whole(xs, In(b, cx), j)) -> Ad.Whole(Wrap(b, xs), cx, j):
  match b:
    case True{}:
      (h1, r1) = h
      (h2, r2) = r1
      (h3, h4) = r2
      (Equal.cong(Bool, Bool, z => T.Ends.one(T.when(z, Some{T.Out.live{[True{}]}}), True{}), T.Ends.one(Ad.Typed(xs, Ad.Cx.again(cx), Nil{}), True{}), True{}, h1), (and.true(Ad.Seen(xs, cx), h2), (and.true(Ad.Fits(xs, cx), h3),
        (%Equal.sym(Nat, Nat.add(Ad.Sets(xs), 0n), Ad.Sets(xs), K.add.zero(Ad.Sets(xs))) : {Nat.is_le(j, _) == True{} : Bool}; h4))))
    case False{}:
      h

# The code of a function
# ----------------------

# at the start of a code of n words
def start(b: Bool, +cn: V.Cn, +n: Nu.Nums, -fs: List<&2, Nt.Fun>, -w: Nat, +l: Ad.Lim, +lb: T.Labels(), +t: U32, +hp: Em.Hp, +m: Nat, h: Here(cn, n, fs, w), ht: Ad.Has(t, Ad.Cx{cn, n, l, lb}), hh: Ex.Hp.ok(hp, Ad.Cx{cn, n, l, lb}), hl: Ex.Locals(m, l)) ->
  Ex.Ok(Em.At{t, hp}, In(b, Ad.Cx{cn, n, l, lb}), m):
  match b:
    case True{}:
      (a, r) = h
      (e, _) = r
      ((ht, a), (hh, (e, hl)))
    case False{}:
      (a, r) = h
      (e, _) = r
      ((ht, a), (hh, (e, hl)))

def good(b: Bool, +cn: V.Cn, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +w: Nat, +l: Ad.Lim, +lb: T.Labels(), h: Here(cn, n, fs, w)) -> Co.Good(fs, In(b, Ad.Cx{cn, n, l, lb}), w):
  match b:
    case True{}:
      here.good(cn, n, fs, w, l, Con{Nil{}, lb}, h)
    case False{}:
      here.good(cn, n, fs, w, l, lb, h)

def room(b: Bool, -c: Nt.Ins, -n: Nat, -cx: Ad.Cx, -p: Bool, h: {Co.Ins.room(c, n, Ad.Cx.l(cx), p) == True{} : Bool}) -> {Co.Ins.room(c, n, Ad.Cx.l(In(b, cx)), p) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      h

# c passes the checks, with the register hp in its global or in the local after m
def global(+b: Bool, +f: Nt.Fn, +c: Nt.Ins, +n: Nat, +m: U32, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +l: Ad.Lim, +lb: T.Labels(), +h: Here(cn, ns, fs, w), +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool},
  ht: {Ad.Lim.has(l, m) == True{} : Bool}, hl: Ex.Locals(n, l), r: {Co.Ins.room(c, n, l, False{}) == True{} : Bool}) -> Ad.Whole(Wrap(b, Inner(Em.Seen{m, False{}}, U32.from_nat(n), c, Me(b, f, n))), Ad.Cx{cn, ns, l, lb}, Co.Ins.binds(c)):
  +cx = {Ad.Cx{cn, ns, l, lb} : Ad.Cx}
  +hp = {Em.Hp.global{} : Em.Hp}
  wrap(b, Em.Ins.code(c, U32.from_nat(n), Em.At{m, hp}, Me(b, f, n)), cx, Co.Ins.binds(c),
    Co.code(c, m, hp, n, In(b, cx), fs, ds, d, w, Me(b, f, n), me(b, f, n, cx), start(b, cn, ns, fs, w, l, lb, m, hp, n, h, ht, Unit{}, hl), good(b, cn, ns, fs, w, l, lb, h), v, room(b, c, n, cx, False{}, r)))

def has(b: Bool, -i: U32, -cx: Ad.Cx, h: Ad.Has(i, cx)) -> Ad.Has(i, In(b, cx)):
  match b:
    case True{}:
      h
    case False{}:
      h

def local(+b: Bool, +f: Nt.Fn, +c: Nt.Ins, +n: Nat, +m: U32, +j: U32, +ej: {U32.inc(m) == j : U32}, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +l: Ad.Lim, +lb: T.Labels(), +h: Here(cn, ns, fs, w), +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool},
  ht: {Ad.Lim.has(l, m) == True{} : Bool}, +hj: {Ad.Lim.has(l, j) == True{} : Bool}, hl: Ex.Locals(n, l), r: {Co.Ins.room(c, n, l, True{}) == True{} : Bool}) -> Ad.Whole(Wrap(b, Inner(Em.Seen{m, True{}}, U32.from_nat(n), c, Me(b, f, n))), Ad.Cx{cn, ns, l, lb}, Co.Ins.binds(c)):
  +cx = {Ad.Cx{cn, ns, l, lb} : Ad.Cx}
  +hp = {Em.Hp.local{j, 0} : Em.Hp}
  +ci = In(b, cx)
  +q = Em.Ins.code(c, U32.from_nat(n), Em.At{m, hp}, Me(b, f, n))
  +ok = start(b, cn, ns, fs, w, l, lb, m, hp, n, h, ht, hj, hl)
  +z = {Con{Em.Instr.reg{0}, Em.Put.set(j, q)} : List<&2, Em.Instr>}
  %Equal.sym(U32, U32.inc(m), j, ej) : Ad.Whole(Wrap(b, Con{Em.Instr.reg{0}, Em.Put.set(_, Em.Ins.code(c, U32.from_nat(n), Em.At{m, Em.Hp.local{_, 0}}, Me(b, f, n)))}), cx, Co.Ins.binds(c))
  wrap(b, z, cx, Co.Ins.binds(c), Ad.whole.add(z, q, ci, Co.Ins.binds(c),
    Ad.then(z, Em.Put.set(j, q), q, Nil{}, [True{}], Nil{}, ci, Ex.reg(0, Em.Put.set(j, q), Nil{}, ci, {==}, {==}, Ex.ok.regs(Em.At{m, hp}, ci, n, ok)), Ex.set(j, q, Nil{}, ci, has(b, j, cx, hj))),
    Co.code(c, m, hp, n, ci, fs, ds, d, w, Me(b, f, n), me(b, f, n, cx), ok, good(b, cn, ns, fs, w, l, lb, h), v, room(b, c, n, cx, True{}, r))))

# Counting the locals
# -------------------

def whole.sets(-xs: List<&2, Em.Instr>, -c: Ad.Cx, -m: Nat, h: Ad.Whole(xs, c, m)) -> {Nat.is_le(m, Ad.Sets(xs)) == True{} : Bool}:
  (_, a) = h
  (_, b) = a
  (_, d) = b
  d

# the code sets a local for each one that c binds
def binds(r: Em.Seen, +b: Bool, +f: Nt.Fn, +c: Nt.Ins, +n: Nat, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +h: Here(cn, ns, fs, w), +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool},
  +e: {Lc.Seen.cells(r) == Lc.Cells(c, False{}) : Bool}) -> {Nat.is_le(Co.Ins.binds(c), Ad.Sets(Wrap(b, Inner(r, U32.from_nat(n), c, Me(b, f, n))))) == True{} : Bool}:
  match r:
    case Em.Seen{+m, False{}}:
      whole.sets(Wrap(b, Inner(Em.Seen{m, False{}}, U32.from_nat(n), c, Me(b, f, n))), Ad.Cx{cn, ns, Ad.Lim.none{}, Nil{}}, Co.Ins.binds(c), global(b, f, c, n, m, cn, ns, fs, ds, d, w, Ad.Lim.none{}, Nil{}, h, v, {==}, Unit{},
        Lc.free(c, n, False{}, False{}, (%e : {Lc.Imp(_, False{}) == True{} : Bool}; {==} : {Lc.Imp(Lc.Cells(c, False{}), False{}) == True{} : Bool}))))
    case Em.Seen{+m, True{}}:
      whole.sets(Wrap(b, Inner(Em.Seen{m, True{}}, U32.from_nat(n), c, Me(b, f, n))), Ad.Cx{cn, ns, Ad.Lim.none{}, Nil{}}, Co.Ins.binds(c), local(b, f, c, n, m, U32.inc(m), {==}, cn, ns, fs, ds, d, w, Ad.Lim.none{}, Nil{}, h, v, {==}, {==}, Unit{},
        Lc.free(c, n, False{}, True{}, (%e : {Lc.Imp(_, True{}) == True{} : Bool}; {==} : {Lc.Imp(Lc.Cells(c, False{}), True{}) == True{} : Bool}))))

def double.le(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  %Equal.sym(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), Q.cmp.even(a, b)) : {Cmp.is_le(_) == True{} : Bool}
  h

# so 31 bits hold their number
def few(+f: Nt.Fn, +c: Nt.Ins, +n: Nat, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +h: Here(cn, ns, fs, w), +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool},
  +s: {N.fits(Nms.n32(), F.len(F.Fn.body(Lo.Low.fn(Em.Fun.put(Nt.Fun{f, n, c}), ns), Nil{}))) == True{} : Bool}) -> {N.fits(Nms.n31(), Co.Ins.binds(c)) == True{} : Bool}:
  +r = Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}})
  +p = IsLoop(f, n, c)
  +b = Shape(p, r, f, n, U32.from_nat(n), c)
  +z = F.len(F.Fn.body(Lo.Low.fn(b, ns), Nil{}))
  +x = Nat.double(Co.Ins.binds(c))
  +y = Nat.double(Ad.Sets(Body.xs(b)))
  Q.fits.unbit(False{}, Co.Ins.binds(c), Nms.n31(), N.fits.le(Nms.n32(), x, z, K.le.trans(x, y, z, double.le(Co.Ins.binds(c), Ad.Sets(Body.xs(b)), binds(r, p, f, c, n, cn, ns, fs, ds, d, w, h, v, Lc.seen.cells(c, U32.from_nat(n), Em.Seen{0, False{}}))), sets.le(b, ns)),
    (%shape(f, n, c) : {N.fits(Nms.n32(), F.len(F.Fn.body(Lo.Low.fn(_, ns), Nil{}))) == True{} : Bool}; s)))

# A function
# ----------

# the function f of the module is valid, and its numbers fit their forms
def Fine(+f: F.Fn, +cn: V.Cn) -> Data:
  K.P2({Mv.Fn.valid(f, cn) == True{} : Bool}, {F.Fn.ok(f) == True{} : Bool})

# how many locals Emit declares besides the words
def declared(+m: Nat, +n: Nat, +h: {Nat.is_le(n, m) == True{} : Bool}, +f: {N.fits(Nms.n32(), 2n+m) == True{} : Bool}) -> {Nat.add(n, U32.to_nat(U32.add(2, U32.sub(U32.from_nat(m), U32.from_nat(n))))) == 2n+m : Nat}:
  +j = Nat.sub(m, n)
  +e = {Equal.trans(U32, U32.add(2, U32.sub(U32.from_nat(m), U32.from_nat(n))), U32{Word.add(Nms.n32(), N.from(Nms.n32(), 2n), N.from(Nms.n32(), j))}, U32.from_nat(2n+j),
    (%Equal.sym(U32, U32.from_nat(m), U32{N.from(Nms.n32(), m)}, N.u32.from(m)) : {U32.add(2, U32.sub(_, U32.from_nat(n))) == U32{Word.add(Nms.n32(), N.from(Nms.n32(), 2n), N.from(Nms.n32(), j))} : U32};
      %Equal.sym(U32, U32.from_nat(n), U32{N.from(Nms.n32(), n)}, N.u32.from(n)) : {U32.add(2, U32.sub(U32{N.from(Nms.n32(), m)}, _)) == U32{Word.add(Nms.n32(), N.from(Nms.n32(), 2n), N.from(Nms.n32(), j))} : U32};
      Equal.cong(Word(Nms.n32()), U32, x => U32{Word.add(Nms.n32(), N.from(Nms.n32(), 2n), x)}, Word.sub(Nms.n32(), N.from(Nms.n32(), m), N.from(Nms.n32(), n)), N.from(Nms.n32(), j), N.sub.le(m, n, Nms.n32(), h))
        : {U32.add(2, U32.sub(U32.from_nat(m), U32.from_nat(n))) == U32{Word.add(Nms.n32(), N.from(Nms.n32(), 2n), N.from(Nms.n32(), j))} : U32}),
    (%Equal.sym(U32, U32.from_nat(2n+j), U32{N.from(Nms.n32(), 2n+j)}, N.u32.from(2n+j)) : {U32{Word.add(Nms.n32(), N.from(Nms.n32(), 2n), N.from(Nms.n32(), j))} == _ : U32};
      Equal.cong(Word(Nms.n32()), U32, x => U32{x}, Word.add(Nms.n32(), N.from(Nms.n32(), 2n), N.from(Nms.n32(), j)), N.from(Nms.n32(), 2n+j), N.add(2n, j, Nms.n32())) : {U32{Word.add(Nms.n32(), N.from(Nms.n32(), 2n), N.from(Nms.n32(), j))} == U32.from_nat(2n+j) : U32}))
    : {U32.add(2, U32.sub(U32.from_nat(m), U32.from_nat(n))) == U32.from_nat(2n+j) : U32}}
  %Equal.sym(U32, U32.add(2, U32.sub(U32.from_nat(m), U32.from_nat(n))), U32.from_nat(2n+j), e) : {Nat.add(n, U32.to_nat(_)) == 2n+m : Nat}
  +s = {K.le.sub(n, m, h) : {Nat.add(n, j) == m : Nat}}
  +q = {Equal.trans(Nat, Nat.add(n, 2n+j), 2n+Nat.add(n, j), 2n+m, Equal.trans(Nat, Nat.add(n, 2n+j), 1n+Nat.add(n, 1n+j), 2n+Nat.add(n, j), K.add.succ(n, 1n+j), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, 1n+j), 1n+Nat.add(n, j), K.add.succ(n, j))),
    Equal.cong(Nat, Nat, x => 2n+x, Nat.add(n, j), m, s)) : {Nat.add(n, 2n+j) == 2n+m : Nat}}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+j)), 2n+j, U321.to.from(2n+j, N.fits.le(Nms.n32(), 2n+j, 2n+m, (%q : {Nat.is_le(2n+j, _) == True{} : Bool}; %K.add.comm(2n+j, n) : {Nat.is_le(2n+j, _) == True{} : Bool}; K.le.add(2n+j, n) : {Nat.is_le(2n+j, 2n+m) == True{} : Bool}), f))) :
    {Nat.add(n, _) == 2n+m : Nat}
  q

# from the check of its code
def fine.of(+xs: List<&2, Em.Instr>, +l: U32, +n: Nat, +k: Nat, +ty: U32, +cn: V.Cn, +ns: Nu.Nums, -j: Nat, ht: {V.Cn.type(cn, ty) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}, hk: {Nat.add(n, U32.to_nat(l)) == k : Nat},
  h: Ad.Whole(xs, Ad.Cx{cn, ns, Ad.Lim.at{k}, [[C.i64()]]}, j)) -> Fine(Lo.Low.fn(Em.Body{ty, Some{l}, xs}, ns), cn):
  (h1, h2) = h
  (h3, h4) = h2
  (h5, _) = h4
  +ys = Lo.Low.code(xs, ns)
  ((%Equal.sym(Maybe<&2, It.Ty>, V.Cn.type(cn, ty), Some{It.Ty{n, True{}}}, ht) : {Mv.Sig.valid(_, Some{l}, ys, cn) == True{} : Bool};
      %Equal.sym(Nat, Nat.add(n, U32.to_nat(l)), k, hk) : {Mv.Code.valid(ys, cn, True{}, _) == True{} : Bool};
      K.and.i(T.Ends.one(T.As.typed(ys, cn, True{}, [[C.i64()]], Nil{}), True{}), T.As.seen(ys, cn, k), h1, (%Equal.sym(Bool, T.As.seen(ys, cn, k), Ad.Seen(xs, Ad.Cx{cn, ns, Ad.Lim.at{k}, [[C.i64()]]}), Si.seen(xs, cn, ns, k, [[C.i64()]])) : {_ == True{} : Bool}; h3 : {T.As.seen(ys, cn, k) == True{} : Bool}))
      : {Mv.Fn.valid(Lo.Low.fn(Em.Body{ty, Some{l}, xs}, ns), cn) == True{} : Bool}), h5)

def imp.true(a: Bool) -> {Lc.Imp(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def body.check(b: Bool, +p: Bool, +g: Nt.Fn, +c: Nt.Ins, +n: Nat, +m: Nat, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +h: Here(cn, ns, fs, w), +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool},
  +e: {Lc.Cells(c, False{}) == b : Bool}, +hm: {Nat.is_lt(U32.to_nat(U32.from_nat(m)), 2n+m) == True{} : Bool}, +hj: {Nat.is_lt(U32.to_nat(U32.from_nat(1n+m)), 2n+m) == True{} : Bool}, +hs: Ex.Locals(n, Ad.Lim.at{2n+m}),
  +ll: {Nat.is_le(Lc.Last(c, n, 0n), 2n+m) == True{} : Bool}) -> Ad.Whole(Wrap(p, Inner(Em.Seen{U32.from_nat(m), b}, U32.from_nat(n), c, Me(p, g, n))), Ad.Cx{cn, ns, Ad.Lim.at{2n+m}, [[C.i64()]]}, Co.Ins.binds(c)):
  match b:
    case False{}:
      global(p, g, c, n, U32.from_nat(m), cn, ns, fs, ds, d, w, Ad.Lim.at{2n+m}, [[C.i64()]], h, v, hm, hs,
        Lc.room(c, n, 0n, False{}, 2n+m, False{}, ll, (%Equal.sym(Bool, Lc.Cells(c, False{}), False{}, e) : {Lc.Imp(_, False{}) == True{} : Bool}; {==} : {Lc.Imp(Lc.Cells(c, False{}), False{}) == True{} : Bool})))
    case True{}:
      local(p, g, c, n, U32.from_nat(m), U32.from_nat(1n+m), {==}, cn, ns, fs, ds, d, w, Ad.Lim.at{2n+m}, [[C.i64()]], h, v, hm, hj, hs, Lc.room(c, n, 0n, False{}, 2n+m, True{}, ll, imp.true(Lc.Cells(c, False{}))))

# m: how many locals there are at the end of the longest way
def body.if(+b: Bool, +p: Bool, +g: Nt.Fn, +c: Nt.Ins, +n: Nat, +m: Nat, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +h: Here(cn, ns, fs, w), +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool},
  ht: {V.Cn.type(cn, Em.Type.words(n)) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}, +e: {Lc.Cells(c, False{}) == b : Bool}, +hm: {Lc.Last(c, n, 0n) == m : Nat}, +f: {N.fits(Nms.n32(), 2n+m) == True{} : Bool}, +hn: {Nat.is_le(n, m) == True{} : Bool}) ->
  Fine(Lo.Low.fn(Shape(p, Em.Seen{U32.from_nat(m), b}, g, n, U32.from_nat(n), c), ns), cn):
  +k: Nat = 2n+m
  +t = U32.from_nat(m)
  +l = U32.add(2, U32.sub(t, U32.from_nat(n)))
  +lt = {K.le.lt(m, k, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m))) : {Nat.is_lt(m, k) == True{} : Bool}}
  +hs = {(K.le.trans(n, m, k, hn, K.le.succ(m, 1n+m, K.le.succ(m, m, K.le.refl(m)))), f) : Ex.Locals(n, Ad.Lim.at{k})}
  +ll = {(%Equal.sym(Nat, Lc.Last(c, n, 0n), m, hm) : {Nat.is_lt(_, k) == True{} : Bool}; lt : {Nat.is_lt(Lc.Last(c, n, 0n), k) == True{} : Bool}) : {Nat.is_lt(Lc.Last(c, n, 0n), k) == True{} : Bool}}
  fine.of(Wrap(p, Inner(Em.Seen{t, b}, U32.from_nat(n), c, Me(p, g, n))), l, n, k, Em.Type.words(n), cn, ns, Co.Ins.binds(c), ht, declared(m, n, hn, f),
    body.check(b, p, g, c, n, m, cn, ns, fs, ds, d, w, h, v, e, Ex.has.at(m, k, lt, f), Ex.has.at(1n+m, k, K.le.lt(1n+m, k, K.le.refl(k)), f), hs, K.lt.weak(Lc.Last(c, n, 0n), k, ll)))

def two(+a: Nat, +b: Nat) -> {Nat.add(a, 2n+b) == 2n+Nat.add(a, b) : Nat}:
  Equal.trans(Nat, Nat.add(a, 2n+b), 1n+Nat.add(a, 1n+b), 2n+Nat.add(a, b), K.add.succ(a, 1n+b), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)))

# the function d of the program fs
def fun(d: Nt.Fun, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +w: Nat, +h: Here(cn, ns, fs, w), +hd: {Nt.Fun.all_valid([d], fs, ds) == True{} : Bool}, +hw: {Fi.Below([d], w) == True{} : Bool},
  +s: {N.fits(Nms.n32(), F.len(F.Fn.body(Lo.Low.fn(Em.Fun.put(d), ns), Nil{}))) == True{} : Bool}) -> Fine(Lo.Low.fn(Em.Fun.put(d), ns), cn):
  match d:
    case Nt.Fun{+f, +n, +c}:
      +dp = Nt.Fn.depth(f, ds)
      +lm = Nat.is_lt(n, Nt.Fun.limit())
      +va = Nt.Ins.is_valid(c, n, fs, ds, dp)
      +no = Nt.Fun.all_valid(Nil{}, fs, ds)
      +h1 = K.and.l(lm && va, no, (%Nh.all.con(f, n, c, Nil{}, fs, ds) : {_ == True{} : Bool}; hd))
      +hl = K.and.l(lm, va, h1)
      +v = K.and.r(lm, va, h1)
      +ht = here.type(cn, ns, fs, w, n, h, K.and.l(Nat.is_lt(n, w), True{}, hw))
      +b = Co.Ins.binds(c)
      +x = Nat.add(b, n)
      +fb = few(f, c, n, cn, ns, fs, ds, dp, w, h, v, s)
      +m = Lc.Last(c, n, 0n)
      +z = {Nat.add(b, 2n+n) : Nat}
      +fz = {fits.sum(b, 2n+n, Nms.n31(), fb, words.fit(n, hl)) : {N.fits(Nms.n32(), z) == True{} : Bool}}
      +ml = Lc.last.le(c, n, 0n, x, K.le.refl(x), K.le.of_zero(x))
      +fm = {N.fits.le(Nms.n32(), 2n+m, z, (%Equal.sym(Nat, z, 2n+x, two(b, n)) : {Nat.is_le(2n+m, _) == True{} : Bool}; ml : {Nat.is_le(2n+m, z) == True{} : Bool}), fz) : {N.fits(Nms.n32(), 2n+m) == True{} : Bool}}
      +fx = {N.fits.le(Nms.n32(), x, z, (%Equal.sym(Nat, z, 2n+x, two(b, n)) : {Nat.is_le(x, _) == True{} : Bool}; K.le.succ(x, 1n+x, K.le.succ(x, x, K.le.refl(x))) : {Nat.is_le(x, z) == True{} : Bool}), fz) : {N.fits(Nms.n32(), x) == True{} : Bool}}
      +p = IsLoop(f, n, c)
      %Equal.sym(Em.Body, Em.Fun.put(Nt.Fun{f, n, c}), Shape(p, Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(0n), False{}}), f, n, U32.from_nat(n), c), shape(f, n, c)) : Fine(Lo.Low.fn(_, ns), cn)
      %Equal.sym(Em.Seen, Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(0n), False{}}), Em.Seen{U32.from_nat(m), Lc.Cells(c, False{})}, Lc.count(c, n, 0n, False{}, x, K.le.refl(x), K.le.of_zero(x), fx)) :
        Fine(Lo.Low.fn(Shape(p, _, f, n, U32.from_nat(n), c), ns), cn)
      body.if(Lc.Cells(c, False{}), p, f, c, n, m, cn, ns, fs, ds, dp, w, h, v, ht, {==}, {==}, fm, Lc.last.n(c, n, 0n))
