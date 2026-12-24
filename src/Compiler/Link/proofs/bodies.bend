# Link: a valid function of the program is a valid function of the module
# =======================================================================
#
# When 32 bits hold the size of its code (body).

import Base
import ../../Native/impl.bend as Nt
import ../../Native/proofs/head.bend as Nh
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/leb.bend as L
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/read.bend as R
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/typed.bend as T
import ../../shared/wasm/modvalid.bend as Mv
import ./nums.bend as Nu
import ./low.bend as Lo
import ./adds.bend as Ad
import ./exprs.bend as Ex
import ./fits.bend as Fi
import ./codes.bend as Co
import ./size.bend as Si
import ./locals.bend as Lc

# Numbers
# -------

def fits.max(b: Bool, +x: Nat, +y: Nat, +w: Nat, e: {Nat.is_lt(x, y) == b : Bool}, hx: {N.fits(w, x) == True{} : Bool}, hy: {N.fits(w, y) == True{} : Bool}) -> {N.fits(w, Nat.max(x, y)) == True{} : Bool}:
  match b:
    case True{}:
      %Lc.max.lt(x, y, e) : {N.fits(w, _) == True{} : Bool}
      hy
    case False{}:
      %Lc.max.ge(x, y, e) : {N.fits(w, _) == True{} : Bool}
      hx

def add.le(+a: Nat, +b: Nat, +m: Nat, h: {Nat.is_le(a, m) == True{} : Bool}, g: {Nat.is_le(b, m) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, b), Nat.add(m, m)) == True{} : Bool}:
  K.le.trans(Nat.add(a, b), Nat.add(a, m), Nat.add(m, m), K.le.mono(a, b, m, g), (%K.add.comm(m, a) : {Nat.is_le(_, Nat.add(m, m)) == True{} : Bool}; K.le.mono(m, a, m, h) : {Nat.is_le(Nat.add(a, m), Nat.add(m, m)) == True{} : Bool}))

# the sum of two numbers of w bits has one bit more
def fits.sum(+a: Nat, +b: Nat, +w: Nat, +h: {N.fits(w, a) == True{} : Bool}, +g: {N.fits(w, b) == True{} : Bool}) -> {N.fits(1n+w, Nat.add(a, b)) == True{} : Bool}:
  +m = Nat.max(a, b)
  N.fits.le(1n+w, Nat.add(a, b), Nat.double(m), (%Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Q.twice(m)) : {Nat.is_le(Nat.add(a, b), _) == True{} : Bool}; add.le(a, b, m, Lc.max.l(a, b), Lc.max.r(a, b)) : {Nat.is_le(Nat.add(a, b), Nat.double(m)) == True{} : Bool}),
    Q.fits.double(m, w, fits.max(Nat.is_lt(a, b), a, b, w, {==}, h, g)))

# the words of a function, and two locals more
def words.fit(+n: Nat, h: {Nat.is_lt(n, Nt.Fun.limit()) == True{} : Bool}) -> {N.fits(31n, 2n+n) == True{} : Bool}:
  N.fits.le(31n, 2n+n, 1n+Nt.Fun.limit(), K.le.both(1n+n, Nt.Fun.limit(), K.lt.le(n, Nt.Fun.limit(), h)), N.fits.pred(31n, 1n+Nt.Fun.limit(), (%{{==} : {Nat.add(16n, 15n) == 31n : Nat}} : {N.fits(_, 2n+Nt.Fun.limit()) == True{} : Bool}; Nh.limit.fits.at(15n))))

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
      +s = L.Uleb(k, L.Put(126, r))
      K.le.succ(F.len(r), F.len(s), K.le.trans(F.len(r), 1n+F.len(r), F.len(s), K.le.succ(F.len(r), F.len(r), K.le.refl(F.len(r))), F.skips.le(s, L.Put(126, r), R.skip.uleb(k, L.Put(126, r)))))

# a function has two bytes or more for each local that it sets
def sets.le(b: Em.Body, +n: Nu.Nums) -> {Nat.is_le(Nat.double(Ad.Sets(Body.xs(b))), F.len(F.Fn.body(Lo.Low.fn(b, n), Nil{}))) == True{} : Bool}:
  match b:
    case Em.Body{_, +ls, +xs}:
      +s = C.As.bytes(Lo.Low.code(xs, n), L.Put(11, Nil{}))
      +m = Nat.double(Ad.Sets(xs))
      K.le.trans(m, Nat.add(m, 1n), F.len(F.Locals.bytes(ls, s)), K.le.add(m, 1n), K.le.trans(Nat.add(m, 1n), F.len(s), F.len(F.Locals.bytes(ls, s)), Si.sets(xs, n, L.Put(11, Nil{})), locals.le(ls, s)))

# What a function needs
# ---------------------

# the number of registers, the labels, and the program in the module, for any locals
def Here(+cn: V.Cn, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +w: Nat) -> Data:
  K.P2(Nu.Made(n), K.P2({Ex.Cn.regs(cn) == 8n : Nat}, Co.Good(fs, Ad.Cx{cn, n, Ad.Lim.none{}}, w)))

def funs.lim(fs: List<&2, Nt.Fun>, +cn: V.Cn, +n: Nu.Nums, +l: Ad.Lim, h: Fi.Funs(fs, Ad.Cx{cn, n, Ad.Lim.none{}})) -> Fi.Funs(fs, Ad.Cx{cn, n, l}):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{Nt.Fn.def{+s, +k, +u}, +m, _}, +rest}:
      (a, b) = h
      (a, funs.lim(rest, cn, n, l, b))
    case Con{Nt.Fun{Nt.Fn.rt{+u}, +m, _}, +rest}:
      (a, b) = h
      (a, funs.lim(rest, cn, n, l, b))

def good.lim(+fs: List<&2, Nt.Fun>, +cn: V.Cn, +n: Nu.Nums, +w: Nat, +l: Ad.Lim, h: Co.Good(fs, Ad.Cx{cn, n, Ad.Lim.none{}}, w)) -> Co.Good(fs, Ad.Cx{cn, n, l}, w):
  (a, b) = h
  (funs.lim(fs, cn, n, l, a), b)

def here.good(+cn: V.Cn, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +w: Nat, +l: Ad.Lim, h: Here(cn, n, fs, w)) -> Co.Good(fs, Ad.Cx{cn, n, l}, w):
  (_, r) = h
  (_, g) = r
  good.lim(fs, cn, n, w, l, g)

def here.type(+cn: V.Cn, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +w: Nat, +m: Nat, h: Here(cn, n, fs, w), e: {Nat.is_lt(m, w) == True{} : Bool}) -> {V.Cn.type(cn, Em.Type.words(m)) == Some{It.Ty{m, True{}}} : Maybe<&2, It.Ty>}:
  (_, r) = h
  (_, g) = r
  (_, t) = g
  (a, _) = t
  Fi.type.at(Ad.Cx{cn, n, Ad.Lim.none{}}, w, m, a, e)

# at the start of a code of n words
def start(+cn: V.Cn, +n: Nu.Nums, -fs: List<&2, Nt.Fun>, -w: Nat, +l: Ad.Lim, +t: U32, +hp: Em.Hp, +m: Nat, h: Here(cn, n, fs, w), ht: Ad.Has(t, Ad.Cx{cn, n, l}), hh: Ex.Hp.ok(hp, Ad.Cx{cn, n, l}), hl: Ex.Locals(m, l)) ->
  Ex.Ok(Em.At{t, hp}, Ad.Cx{cn, n, l}, m):
  (a, r) = h
  (b, _) = r
  ((ht, a), (hh, (b, hl)))

# Counting the locals
# -------------------

def whole.sets(-xs: List<&2, Em.Instr>, -c: Ad.Cx, -m: Nat, h: Ad.Whole(xs, c, m)) -> {Nat.is_le(m, Ad.Sets(xs)) == True{} : Bool}:
  (_, a) = h
  (_, b) = a
  (_, d) = b
  d

# the code sets a local for each one that c binds
def binds(r: Em.Seen, +c: Nt.Ins, +n: Nat, +ty: U32, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +h: Here(cn, ns, fs, w), +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool},
  +e: {Lc.Seen.cells(r) == Lc.Cells(c, False{}) : Bool}) -> {Nat.is_le(Co.Ins.binds(c), Ad.Sets(Body.xs(Em.Fun.body(r, ty, U32.from_nat(n), c)))) == True{} : Bool}:
  match r:
    case Em.Seen{+m, False{}}:
      +cx = {Ad.Cx{cn, ns, Ad.Lim.none{}} : Ad.Cx}
      +hp = {Em.Hp.global{} : Em.Hp}
      whole.sets(Em.Ins.put(c, U32.from_nat(n), Em.At{m, hp}), cx, Co.Ins.binds(c), Co.code(c, m, hp, n, cx, fs, ds, d, w, start(cn, ns, fs, w, Ad.Lim.none{}, m, hp, n, h, {==}, Unit{}, Unit{}), here.good(cn, ns, fs, w, Ad.Lim.none{}, h), v,
        Lc.free(c, n, False{}, False{}, (%e : {Lc.Imp(_, False{}) == True{} : Bool}; {==} : {Lc.Imp(Lc.Cells(c, False{}), False{}) == True{} : Bool}))))
    case Em.Seen{+m, True{}}:
      +cx = {Ad.Cx{cn, ns, Ad.Lim.none{}} : Ad.Cx}
      +j = U32.inc(m)
      +hp = {Em.Hp.local{j, 0} : Em.Hp}
      +q = Em.Ins.put(c, U32.from_nat(n), Em.At{m, hp})
      K.le.succ(Co.Ins.binds(c), Ad.Sets(q), whole.sets(q, cx, Co.Ins.binds(c), Co.code(c, m, hp, n, cx, fs, ds, d, w, start(cn, ns, fs, w, Ad.Lim.none{}, m, hp, n, h, {==}, {==}, Unit{}), here.good(cn, ns, fs, w, Ad.Lim.none{}, h), v,
        Lc.free(c, n, False{}, True{}, (%e : {Lc.Imp(_, True{}) == True{} : Bool}; {==} : {Lc.Imp(Lc.Cells(c, False{}), True{}) == True{} : Bool})))))

def double.le(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  %Equal.sym(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), Q.cmp.even(a, b)) : {Cmp.is_le(_) == True{} : Bool}
  h

# so 31 bits hold their number
def few(+c: Nt.Ins, +n: Nat, +ty: U32, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +h: Here(cn, ns, fs, w), +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool},
  +s: {N.fits(32n, F.len(F.Fn.body(Lo.Low.fn(Em.Fun.body(Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}}), ty, U32.from_nat(n), c), ns), Nil{}))) == True{} : Bool}) -> {N.fits(31n, Co.Ins.binds(c)) == True{} : Bool}:
  +r = Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}})
  +b = Em.Fun.body(r, ty, U32.from_nat(n), c)
  +z = F.len(F.Fn.body(Lo.Low.fn(b, ns), Nil{}))
  +x = Nat.double(Co.Ins.binds(c))
  +y = Nat.double(Ad.Sets(Body.xs(b)))
  Q.fits.unbit(False{}, Co.Ins.binds(c), 31n, N.fits.le(32n, x, z, K.le.trans(x, y, z, double.le(Co.Ins.binds(c), Ad.Sets(Body.xs(b)), binds(r, c, n, ty, cn, ns, fs, ds, d, w, h, v, Lc.seen.cells(c, U32.from_nat(n), Em.Seen{0, False{}}))), sets.le(b, ns)), s))

# A function
# ----------

# the function f of the module is valid, and its numbers fit their forms
def Fine(+f: F.Fn, +cn: V.Cn) -> Data:
  K.P2({Mv.Fn.valid(f, cn) == True{} : Bool}, {F.Fn.ok(f) == True{} : Bool})

# how many locals Emit declares besides the words
def declared(+m: Nat, +n: Nat, +h: {Nat.is_le(n, m) == True{} : Bool}, +f: {N.fits(32n, 2n+m) == True{} : Bool}) -> {Nat.add(n, U32.to_nat(U32.add(2, U32.sub(U32.from_nat(m), U32.from_nat(n))))) == 2n+m : Nat}:
  +j = Nat.sub(m, n)
  +e = {Equal.trans(U32, U32.add(2, U32.sub(U32.from_nat(m), U32.from_nat(n))), U32{Word.add(32n, N.from(32n, 2n), N.from(32n, j))}, U32.from_nat(2n+j),
    (%Equal.sym(U32, U32.from_nat(m), U32{N.from(32n, m)}, N.u32.from(m)) : {U32.add(2, U32.sub(_, U32.from_nat(n))) == U32{Word.add(32n, N.from(32n, 2n), N.from(32n, j))} : U32};
      %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.add(2, U32.sub(U32{N.from(32n, m)}, _)) == U32{Word.add(32n, N.from(32n, 2n), N.from(32n, j))} : U32};
      Equal.cong(Word(32n), U32, x => U32{Word.add(32n, N.from(32n, 2n), x)}, Word.sub(32n, N.from(32n, m), N.from(32n, n)), N.from(32n, j), N.sub.le(m, n, 32n, h))
        : {U32.add(2, U32.sub(U32.from_nat(m), U32.from_nat(n))) == U32{Word.add(32n, N.from(32n, 2n), N.from(32n, j))} : U32}),
    (%Equal.sym(U32, U32.from_nat(2n+j), U32{N.from(32n, 2n+j)}, N.u32.from(2n+j)) : {U32{Word.add(32n, N.from(32n, 2n), N.from(32n, j))} == _ : U32};
      Equal.cong(Word(32n), U32, x => U32{x}, Word.add(32n, N.from(32n, 2n), N.from(32n, j)), N.from(32n, 2n+j), N.add(2n, j, 32n)) : {U32{Word.add(32n, N.from(32n, 2n), N.from(32n, j))} == U32.from_nat(2n+j) : U32}))
    : {U32.add(2, U32.sub(U32.from_nat(m), U32.from_nat(n))) == U32.from_nat(2n+j) : U32}}
  %Equal.sym(U32, U32.add(2, U32.sub(U32.from_nat(m), U32.from_nat(n))), U32.from_nat(2n+j), e) : {Nat.add(n, U32.to_nat(_)) == 2n+m : Nat}
  +s = {K.le.sub(n, m, h) : {Nat.add(n, j) == m : Nat}}
  +q = {Equal.trans(Nat, Nat.add(n, 2n+j), 2n+Nat.add(n, j), 2n+m, Equal.trans(Nat, Nat.add(n, 2n+j), 1n+Nat.add(n, 1n+j), 2n+Nat.add(n, j), K.add.succ(n, 1n+j), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, 1n+j), 1n+Nat.add(n, j), K.add.succ(n, j))),
    Equal.cong(Nat, Nat, x => 2n+x, Nat.add(n, j), m, s)) : {Nat.add(n, 2n+j) == 2n+m : Nat}}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+j)), 2n+j, I.to.from(2n+j, N.fits.le(32n, 2n+j, 2n+m, (%q : {Nat.is_le(2n+j, _) == True{} : Bool}; %K.add.comm(2n+j, n) : {Nat.is_le(2n+j, _) == True{} : Bool}; K.le.add(2n+j, n) : {Nat.is_le(2n+j, 2n+m) == True{} : Bool}), f))) :
    {Nat.add(n, _) == 2n+m : Nat}
  q

# from the check of its code
def fine.of(+xs: List<&2, Em.Instr>, +l: U32, +n: Nat, +k: Nat, +ty: U32, +cn: V.Cn, +ns: Nu.Nums, -j: Nat, ht: {V.Cn.type(cn, ty) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}, hk: {Nat.add(n, U32.to_nat(l)) == k : Nat},
  h: Ad.Whole(xs, Ad.Cx{cn, ns, Ad.Lim.at{k}}, j)) -> Fine(Lo.Low.fn(Em.Body{ty, Some{l}, xs}, ns), cn):
  (h1, h2) = h
  (h3, h4) = h2
  (h5, _) = h4
  +ys = Lo.Low.code(xs, ns)
  ((%Equal.sym(Maybe<&2, It.Ty>, V.Cn.type(cn, ty), Some{It.Ty{n, True{}}}, ht) : {Mv.Sig.valid(_, Some{l}, ys, cn) == True{} : Bool};
      %Equal.sym(Nat, Nat.add(n, U32.to_nat(l)), k, hk) : {Mv.Code.valid(ys, cn, True{}, _) == True{} : Bool};
      K.and.i(T.Ends.one(T.As.typed(ys, cn, True{}, Nil{}), True{}), T.As.seen(ys, cn, k), h1, (%Equal.sym(Bool, T.As.seen(ys, cn, k), Ad.Seen(xs, Ad.Cx{cn, ns, Ad.Lim.at{k}}), Si.seen(xs, cn, ns, k)) : {_ == True{} : Bool}; h3 : {T.As.seen(ys, cn, k) == True{} : Bool}))
      : {Mv.Fn.valid(Lo.Low.fn(Em.Body{ty, Some{l}, xs}, ns), cn) == True{} : Bool}), h5)

def imp.true(a: Bool) -> {Lc.Imp(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# m: how many locals there are at the end of the longest way
def body.if(b: Bool, +c: Nt.Ins, +n: Nat, +m: Nat, +ty: U32, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +h: Here(cn, ns, fs, w), +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool},
  ht: {V.Cn.type(cn, ty) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}, +e: {Lc.Cells(c, False{}) == b : Bool}, +hm: {Lc.Last(c, n, 0n) == m : Nat}, +f: {N.fits(32n, 2n+m) == True{} : Bool}, +hn: {Nat.is_le(n, m) == True{} : Bool}) ->
  Fine(Lo.Low.fn(Em.Fun.body(Em.Seen{U32.from_nat(m), b}, ty, U32.from_nat(n), c), ns), cn):
  match b:
    case False{}:
      +k: Nat = 2n+m
      +cx = {Ad.Cx{cn, ns, Ad.Lim.at{k}} : Ad.Cx}
      +t = U32.from_nat(m)
      +l = U32.add(2, U32.sub(t, U32.from_nat(n)))
      +lt = {K.le.lt(m, k, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m))) : {Nat.is_lt(m, k) == True{} : Bool}}
      +hs = {(K.le.trans(n, m, k, hn, K.le.succ(m, 1n+m, K.le.succ(m, m, K.le.refl(m)))), f) : Ex.Locals(n, Ad.Lim.at{k})}
      +ll = {(%Equal.sym(Nat, Lc.Last(c, n, 0n), m, hm) : {Nat.is_lt(_, k) == True{} : Bool}; lt : {Nat.is_lt(Lc.Last(c, n, 0n), k) == True{} : Bool}) : {Nat.is_lt(Lc.Last(c, n, 0n), k) == True{} : Bool}}
      +hp = {Em.Hp.global{} : Em.Hp}
      fine.of(Em.Ins.put(c, U32.from_nat(n), Em.At{t, hp}), l, n, k, ty, cn, ns, Co.Ins.binds(c), ht, declared(m, n, hn, f), Co.code(c, t, hp, n, cx, fs, ds, d, w, start(cn, ns, fs, w, Ad.Lim.at{k}, t, hp, n, h, Ex.has.at(m, k, lt, f), Unit{}, hs),
        here.good(cn, ns, fs, w, Ad.Lim.at{k}, h), v, Lc.room(c, n, 0n, False{}, k, False{}, K.lt.weak(Lc.Last(c, n, 0n), k, ll), (%Equal.sym(Bool, Lc.Cells(c, False{}), False{}, e) : {Lc.Imp(_, False{}) == True{} : Bool}; {==} : {Lc.Imp(Lc.Cells(c, False{}), False{}) == True{} : Bool}))))
    case True{}:
      +k: Nat = 2n+m
      +cx = {Ad.Cx{cn, ns, Ad.Lim.at{k}} : Ad.Cx}
      +t = U32.from_nat(m)
      +l = U32.add(2, U32.sub(t, U32.from_nat(n)))
      +lt = {K.le.lt(m, k, K.le.succ(1n+m, 1n+m, K.le.refl(1n+m))) : {Nat.is_lt(m, k) == True{} : Bool}}
      +hs = {(K.le.trans(n, m, k, hn, K.le.succ(m, 1n+m, K.le.succ(m, m, K.le.refl(m)))), f) : Ex.Locals(n, Ad.Lim.at{k})}
      +ll = {(%Equal.sym(Nat, Lc.Last(c, n, 0n), m, hm) : {Nat.is_lt(_, k) == True{} : Bool}; lt : {Nat.is_lt(Lc.Last(c, n, 0n), k) == True{} : Bool}) : {Nat.is_lt(Lc.Last(c, n, 0n), k) == True{} : Bool}}
      +j = U32.from_nat(1n+m)
      +hp = {Em.Hp.local{j, 0} : Em.Hp}
      +q = Em.Ins.put(c, U32.from_nat(n), Em.At{t, hp})
      +hj = Ex.has.at(1n+m, k, K.le.lt(1n+m, k, K.le.refl(k)), f)
      +ok = start(cn, ns, fs, w, Ad.Lim.at{k}, t, hp, n, h, Ex.has.at(m, k, lt, f), hj, hs)
      fine.of(Con{Em.Instr.reg{0}, Em.Put.set(j, q)}, l, n, k, ty, cn, ns, Co.Ins.binds(c), ht, declared(m, n, hn, f), Ad.whole.add(Con{Em.Instr.reg{0}, Em.Put.set(j, q)}, q, cx, Co.Ins.binds(c),
        Ad.then(Con{Em.Instr.reg{0}, Em.Put.set(j, q)}, Em.Put.set(j, q), q, Nil{}, [True{}], Nil{}, cx, Ex.reg(0, Em.Put.set(j, q), Nil{}, cx, {==}, {==}, Ex.ok.regs(Em.At{t, hp}, cx, n, ok)), Ex.set(j, q, Nil{}, cx, hj)),
        Co.code(c, t, hp, n, cx, fs, ds, d, w, ok, here.good(cn, ns, fs, w, Ad.Lim.at{k}, h), v, Lc.room(c, n, 0n, False{}, k, True{}, K.lt.weak(Lc.Last(c, n, 0n), k, ll), imp.true(Lc.Cells(c, False{}))))))

def two(+a: Nat, +b: Nat) -> {Nat.add(a, 2n+b) == 2n+Nat.add(a, b) : Nat}:
  Equal.trans(Nat, Nat.add(a, 2n+b), 1n+Nat.add(a, 1n+b), 2n+Nat.add(a, b), K.add.succ(a, 1n+b), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)))

# the function d of the program fs
def fun(d: Nt.Fun, +cn: V.Cn, +ns: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +w: Nat, +h: Here(cn, ns, fs, w), +hd: {Nt.Fun.all_valid([d], fs, ds) == True{} : Bool}, +hw: {Fi.Below([d], w) == True{} : Bool},
  +s: {N.fits(32n, F.len(F.Fn.body(Lo.Low.fn(Em.Fun.put(d), ns), Nil{}))) == True{} : Bool}) -> Fine(Lo.Low.fn(Em.Fun.put(d), ns), cn):
  match d:
    case Nt.Fun{+f, +n, +c}:
      +dp = Nt.Fn.depth(f, ds)
      +lm = Nat.is_lt(n, Nt.Fun.limit())
      +va = Nt.Ins.is_valid(c, n, fs, ds, dp)
      +no = Nt.Fun.all_valid(Nil{}, fs, ds)
      +h1 = K.and.l(lm && va, no, (%Nh.all.con(f, n, c, Nil{}, fs, ds) : {_ == True{} : Bool}; hd))
      +hl = K.and.l(lm, va, h1)
      +v = K.and.r(lm, va, h1)
      +ty = Em.Type.words(n)
      +cx = {Ad.Cx{cn, ns, Ad.Lim.none{}} : Ad.Cx}
      +ht = here.type(cn, ns, fs, w, n, h, K.and.l(Nat.is_lt(n, w), True{}, hw))
      +b = Co.Ins.binds(c)
      +x = Nat.add(b, n)
      +fb = few(c, n, ty, cn, ns, fs, ds, dp, w, h, v, s)
      +m = Lc.Last(c, n, 0n)
      +z = {Nat.add(b, 2n+n) : Nat}
      +fz = {fits.sum(b, 2n+n, 31n, fb, words.fit(n, hl)) : {N.fits(32n, z) == True{} : Bool}}
      +ml = Lc.last.le(c, n, 0n, x, K.le.refl(x), K.le.of_zero(x))
      +fm = {N.fits.le(32n, 2n+m, z, (%Equal.sym(Nat, z, 2n+x, two(b, n)) : {Nat.is_le(2n+m, _) == True{} : Bool}; ml : {Nat.is_le(2n+m, z) == True{} : Bool}), fz) : {N.fits(32n, 2n+m) == True{} : Bool}}
      +fx = {N.fits.le(32n, x, z, (%Equal.sym(Nat, z, 2n+x, two(b, n)) : {Nat.is_le(x, _) == True{} : Bool}; K.le.succ(x, 1n+x, K.le.succ(x, x, K.le.refl(x))) : {Nat.is_le(x, z) == True{} : Bool}), fz) : {N.fits(32n, x) == True{} : Bool}}
      %Equal.sym(Em.Seen, Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(0n), False{}}), Em.Seen{U32.from_nat(m), Lc.Cells(c, False{})}, Lc.count(c, n, 0n, False{}, x, K.le.refl(x), K.le.of_zero(x), fx)) :
        Fine(Lo.Low.fn(Em.Fun.body(_, ty, U32.from_nat(n), c), ns), cn)
      body.if(Lc.Cells(c, False{}), c, n, m, ty, cn, ns, fs, ds, dp, w, h, v, ht, {==}, {==}, fm, Lc.last.n(c, n, 0n))
