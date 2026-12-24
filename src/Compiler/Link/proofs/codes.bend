# Link: the code of a valid function is valid
# ===========================================
#
# code: what Emit makes of a code that Nt.Ins.is_valid allows passes the checks of the
# facts about Wasm (T.As.typed, T.As.seen, C.As.ok), in a module that has its functions
# and types. It also sets a local for each one that the code binds: so the size of a
# module says that their number is small.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/fixed.bend as Fx
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/typed.bend as T
import ./nums.bend as Nu
import ./adds.bend as Ad
import ./words.bend as Wo
import ./tests.bend as Te
import ./exprs.bend as Ex
import ./fits.bend as Fi
import ./cells.bend as Ce

def Is() -> Data:
  Ad.Is()

# Room
# ----

# the local n is there
def Lim.at(l: Ad.Lim, n: Nat) -> Bool:
  match l:
    case Ad.Lim.at{k}:
      Nat.is_lt(n, k)
    case Ad.Lim.none{}:
      True{}

# the locals that c binds from n on are there, and it makes cells only when the register
# hp is in a local
def Ins.room(c: Nt.Ins, +n: Nat, +l: Ad.Lim, +hp: Bool) -> Bool:
  match c:
    case Nt.Ins.let{_, c2}:
      Lim.at(l, n) && Ins.room(c2, 1n+n, l, hp)
    case Nt.Ins.if{_, _, _, h, m}:
      Ins.room(h, n, l, hp) && Ins.room(m, n, l, hp)
    case Nt.Ins.cell{_, _, c2}:
      hp && (Lim.at(l, n) && Ins.room(c2, 1n+n, l, hp))
    case Nt.Ins.call{_, _, c2}:
      Lim.at(l, n) && Ins.room(c2, 1n+n, l, hp)
    case Nt.Ins.fix{_, _, _, _, _, _, c2}:
      Lim.at(l, n) && Ins.room(c2, 1n+n, l, hp)
    case Nt.Ins.store{_, _, _, c2}:
      Ins.room(c2, n, l, hp)
    case Nt.Ins.set{_, _, c2}:
      Ins.room(c2, n, l, hp)
    case Nt.Ins.put{_, _, _, c2}:
      Ins.room(c2, n, l, hp)
    case Nt.Ins.grow{_, c2}:
      Lim.at(l, n) && Ins.room(c2, 1n+n, l, hp)
    case Nt.Ins.flat_get{_, c2}:
      Lim.at(l, n) && Ins.room(c2, 1n+n, l, hp)
    case Nt.Ins.flat_set{_, _, c2}:
      Ins.room(c2, n, l, hp)
    case Nt.Ins.flat_grow{_, c2}:
      Lim.at(l, n) && Ins.room(c2, 1n+n, l, hp)
    case _:
      True{}

# how many locals c binds, on all its ways
def Ins.binds(c: Nt.Ins) -> Nat:
  match c:
    case Nt.Ins.let{_, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.if{_, _, _, h, m}:
      Nat.add(Ins.binds(h), Ins.binds(m))
    case Nt.Ins.cell{_, _, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.call{_, _, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.fix{_, _, _, _, _, _, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.store{_, _, _, c2}:
      Ins.binds(c2)
    case Nt.Ins.set{_, _, c2}:
      Ins.binds(c2)
    case Nt.Ins.put{_, _, _, c2}:
      Ins.binds(c2)
    case Nt.Ins.grow{_, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.flat_get{_, c2}:
      1n+Ins.binds(c2)
    case Nt.Ins.flat_set{_, _, c2}:
      Ins.binds(c2)
    case Nt.Ins.flat_grow{_, c2}:
      1n+Ins.binds(c2)
    case _:
      0n

# What stays
# ----------

def step(-t: U32, -hp: Em.Hp, -hp2: Em.Hp, -c: Ad.Cx, -n: Nat, -m: Nat, h: Ex.Ok(Em.At{t, hp}, c, n), p: Ex.Hp.ok(hp2, c), l: Ex.Locals(m, Ad.Cx.l(c))) -> Ex.Ok(Em.At{t, hp2}, c, m):
  (a, r) = h
  (_, s) = r
  (b, _) = s
  (a, (p, (b, l)))

def next.lim(+n: Nat, l: Ad.Lim, h: Ex.Locals(n, l), +b: {Lim.at(l, n) == True{} : Bool}) -> Ex.Locals(1n+n, l):
  match l:
    case Ad.Lim.at{+k}:
      (_, f) = h
      (K.lt.le(n, k, b), f)
    case Ad.Lim.none{}:
      Unit{}

# one more local
def next(+n: Nat, +c: Ad.Cx, h: Ex.Locals(n, Ad.Cx.l(c)), b: {Lim.at(Ad.Cx.l(c), n) == True{} : Bool}) -> Ex.Locals(1n+n, Ad.Cx.l(c)):
  next.lim(n, Ad.Cx.l(c), h, b)

def new.lim(+n: Nat, l: Ad.Lim, h: Ex.Locals(n, l), +b: {Lim.at(l, n) == True{} : Bool}) -> {Ad.Lim.has(l, U32.from_nat(n)) == True{} : Bool}:
  match l:
    case Ad.Lim.at{+k}:
      (_, f) = h
      Ex.has.at(n, k, b, f)
    case Ad.Lim.none{}:
      {==}

# its number
def new(+n: Nat, +c: Ad.Cx, h: Ex.Locals(n, Ad.Cx.l(c)), b: {Lim.at(Ad.Cx.l(c), n) == True{} : Bool}) -> Ad.Has(U32.from_nat(n), c):
  new.lim(n, Ad.Cx.l(c), h, b)

def past.ok(hp: Em.Hp, -n: Nat, -c: Ad.Cx, h: Ex.Hp.ok(hp, c)) -> Ex.Hp.ok(Em.Hp.past(hp, n), c):
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{_, _}:
      h

def whole.ok(hp: Em.Hp, -c: Ad.Cx, h: Ex.Hp.ok(hp, c)) -> Ex.Hp.ok(Em.Hp.whole(hp), c):
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{_, _}:
      h

def past.local(hp: Em.Hp, -n: Nat) -> {Ce.Hp.is_local(Em.Hp.past(hp, n)) == Ce.Hp.is_local(hp) : Bool}:
  match hp:
    case Em.Hp.global{}:
      {==}
    case Em.Hp.local{_, _}:
      {==}

def whole.local(hp: Em.Hp) -> {Ce.Hp.is_local(Em.Hp.whole(hp)) == Ce.Hp.is_local(hp) : Bool}:
  match hp:
    case Em.Hp.global{}:
      {==}
    case Em.Hp.local{_, _}:
      {==}

# the program fs is in the module, whose types are those of fewer than w words
def Good(fs: List<&2, Nt.Fun>, +c: Ad.Cx, +w: Nat) -> Data:
  K.P2(Fi.Funs(fs, c), K.P2(Fi.Types(c, w), {Fi.Below(fs, w) == True{} : Bool}))

def good.fn(+fs: List<&2, Nt.Fun>, +c: Ad.Cx, -w: Nat, +f: Nt.Fn, +n: Nat, h: Good(fs, c, w), v: {Nt.Fun.is_in(fs, f, n) == True{} : Bool}) -> Fi.Typed(f, n, c):
  (a, _) = h
  Fi.funs(fs, f, n, c, a, v)

def good.type(+fs: List<&2, Nt.Fun>, +c: Ad.Cx, +w: Nat, +n: Nat, h: Good(fs, c, w), v: {Nt.Fun.any_takes(fs, n) == True{} : Bool}) -> {V.Cn.type(Ad.Cx.cn(c), Em.Type.words(n)) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}:
  (_, r) = h
  (a, b) = r
  Fi.type.at(c, w, n, a, Fi.takes(fs, n, w, v, b))

# Ends
# ----

# go on with a function: it takes all that is on the stack
def tail.end(+n: Nat, -r: Maybe<&2, T.Out>, -s: Maybe<&2, It.Ty>, h: {s == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}, e: {r == T.Tail.typed(s, True{}, Ce.Ones(n, Nil{})) : Maybe<&2, T.Out>}) -> {T.Ends.one(r, True{}) == True{} : Bool}:
  %Equal.sym(Maybe<&2, T.Out>, r, T.Tail.typed(s, True{}, Ce.Ones(n, Nil{})), e) : {T.Ends.one(_, True{}) == True{} : Bool}
  %Equal.sym(Maybe<&2, It.Ty>, s, Some{It.Ty{n, True{}}}, h) : {T.Ends.one(T.Tail.typed(_, True{}, Ce.Ones(n, Nil{})), True{}) == True{} : Bool}
  %Equal.sym(Maybe<&2, Ad.Vs()>, V.Pops(n, True{}, Ce.Ones(n, Nil{})), Some{Nil{}}, Ce.ones.pops(n, Nil{})) : {T.Ends.one(T.when(True{}, T.Tail.after(_)), True{}) == True{} : Bool}
  {==}

# the last instructions ps of a code, from the operands vs on
def End(-ps: Is(), -vs: Ad.Vs(), -c: Ad.Cx) -> Data:
  K.P2({T.Ends.one(Ad.Typed(ps, c, vs), True{}) == True{} : Bool}, K.P2({Ad.Seen(ps, c) == True{} : Bool}, {Ad.Fits(ps, c) == True{} : Bool}))

def jump.end(f: Nt.Fn, +n: Nat, +c: Ad.Cx, h: Fi.Typed(f, n, c)) -> End([Em.Instr.jump{f, U32.from_nat(n)}], Ce.Ones(n, Nil{}), c):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      (h1, h2) = h
      +x = Nu.Fun(Ad.Cx.n(c), s, k, u)
      (tail.end(n, Ad.Typed([Em.Instr.jump{Nt.Fn.def{s, k, u}, U32.from_nat(n)}], c, Ce.Ones(n, Nil{})), V.Cn.sig(Ad.Cx.cn(c), x), h1, {==}), ({==}, Ad.and(Fx.small(x), True{}, True{}, h2, {==})))
    case Nt.Fn.rt{+u}:
      (tail.end(n, Ad.Typed([Em.Instr.jump{Nt.Fn.rt{u}, U32.from_nat(n)}], c, Ce.Ones(n, Nil{})), V.Cn.sig(Ad.Cx.cn(c), U32.from_nat(u)), h, {==}), ({==}, {==}))

def goto.end(+n: Nat, +c: Ad.Cx, h: {V.Cn.type(Ad.Cx.cn(c), Em.Type.words(n)) == Some{It.Ty{n, True{}}} : Maybe<&2, It.Ty>}) -> End(Em.Put.wrap([Em.Instr.goto{Em.Type.words(n)}]), Con{True{}, Ce.Ones(n, Nil{})}, c):
  (tail.end(n, Ad.Typed(Em.Put.wrap([Em.Instr.goto{Em.Type.words(n)}]), c, Con{True{}, Ce.Ones(n, Nil{})}), V.Cn.type(Ad.Cx.cn(c), Em.Type.words(n)), h, {==}), ({==}, {==}))

def end.of(+xs: Is(), -ps: Is(), -vs: Ad.Vs(), -c: Ad.Cx, p: Ad.Adds(xs, ps, Nil{}, vs, c), h: End(ps, vs, c)) -> Ad.Whole(xs, c, 0n):
  (p1, p2) = p
  (p3, p4) = p2
  (p5, _) = p4
  (h1, h2) = h
  (h3, h4) = h2
  (Equal.trans(Bool, T.Ends.one(Ad.Typed(xs, c, Nil{}), True{}), T.Ends.one(Ad.Typed(ps, c, vs), True{}), True{}, Equal.cong(Maybe<&2, T.Out>, Bool, m => T.Ends.one(m, True{}), Ad.Typed(xs, c, Nil{}), Ad.Typed(ps, c, vs), p1), h1),
    (Equal.trans(Bool, Ad.Seen(xs, c), Ad.Seen(ps, c), True{}, p3, h3), (Equal.trans(Bool, Ad.Fits(xs, c), Ad.Fits(ps, c), True{}, p5, h4), K.le.of_zero(Ad.Sets(xs)))))

# Codes
# -----

def Test.ok(o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +n: Nat) -> Bool:
  Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n)

def test(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +v: {Test.ok(o, x, y, n) == True{} : Bool}) -> Ad.Adds(Em.Test.put(o, x, y, at, ps), ps, Nil{}, [False{}], c):
  +vo = Nt.Test.is_valid(o)
  +vx = Nt.Exp.is_valid(x, n)
  +vy = Nt.Exp.is_valid(y, n)
  +t = Em.At.tmp(at)
  +fin = Em.Test.fin(o, t, ps)
  Ex.test(o, x, y, at, ps, Nil{}, c, Ex.ok.tmp(at, c, n, h), Ex.put(x, at, Em.Test.mid(o, t, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), fin)), Nil{}, c, n, h, K.and.r(vo, vx, K.and.l(vo && vx, vy, v))),
    Ex.put(y, at, fin, [Te.Test.wide(o)], c, n, h, K.and.r(vo && vx, vy, v)))
# the code c, whose next local is n
def code(c: Nt.Ins, +t: U32, +hp: Em.Hp, +n: Nat, +cx: Ad.Cx, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +h: Ex.Ok(Em.At{t, hp}, cx, n), +g: Good(fs, cx, w),
  +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool}, +r: {Ins.room(c, n, Ad.Cx.l(cx), Ce.Hp.is_local(hp)) == True{} : Bool}) -> Ad.Whole(Em.Ins.put(c, U32.from_nat(n), Em.At{t, hp}), cx, Ins.binds(c)):
  match c:
    case Nt.Ins.let{+e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.put(c2, U32.from_nat(1n+n), at)
      +s = Em.Put.set(U32.from_nat(n), q)
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      Ad.whole.bind(Em.Exp.put(e, at, s), U32.from_nat(n), q, cx, Ins.binds(c2), Ex.put(e, at, s, Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)), new(n, cx, lc, lt),
        code(c2, t, hp, 1n+n, cx, fs, ds, d, w, step(t, hp, hp, cx, n, 1n+n, h, Ex.ok.hp(at, cx, n, h), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +qa = Em.Ins.put(a, U32.from_nat(n), at)
      +qb = Em.Ins.put(b, U32.from_nat(n), at)
      +s = Em.Put.if(qa, qb, Nil{})
      Ad.whole.if(Em.Test.put(o, x, y, at, s), qa, qb, cx, Ins.binds(a), Ins.binds(b), test(o, x, y, at, s, cx, n, h, K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(a, n, fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(a, n, fs, ds, d), Nt.Ins.is_valid(b, n, fs, ds, d), v))),
        code(a, t, hp, n, cx, fs, ds, d, w, h, g, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(a, n, fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(a, n, fs, ds, d), Nt.Ins.is_valid(b, n, fs, ds, d), v)), K.and.l(Ins.room(a, n, k, l), Ins.room(b, n, k, l), r)), code(b, t, hp, n, cx, fs, ds, d, w, h, g, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(a, n, fs, ds, d), Nt.Ins.is_valid(b, n, fs, ds, d), v), K.and.r(Ins.room(a, n, k, l), Ins.room(b, n, k, l), r)))
    case Nt.Ins.cell{+ty, +es, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +hp2 = Em.Hp.past(hp, List.length(&2, Nt.Exp, es))
      +q = Em.Ins.put(c2, U32.from_nat(1n+n), Em.At{t, hp2})
      +s = Em.Put.set(U32.from_nat(n), q)
      +r2 = K.and.r(l, Lim.at(k, n) && Ins.room(c2, 1n+n, k, l), r)
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r2)
      Ad.whole.bind(Em.Cell.put(ty, es, at, s), U32.from_nat(n), q, cx, Ins.binds(c2), Ce.cell(ty, es, at, s, Nil{}, cx, n, h, K.and.l(l, Lim.at(k, n) && Ins.room(c2, 1n+n, k, l), r), K.and.l(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)), new(n, cx, lc, lt),
        code(c2, t, hp2, 1n+n, cx, fs, ds, d, w, step(t, hp, hp2, cx, n, 1n+n, h, past.ok(hp, List.length(&2, Nt.Exp, es), cx, Ex.ok.hp(at, cx, n, h)), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), (%Equal.sym(Bool, Ce.Hp.is_local(hp2), l, past.local(hp, List.length(&2, Nt.Exp, es))) : {Ins.room(c2, 1n+n, k, _) == True{} : Bool}; K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r2) : {Ins.room(c2, 1n+n, k, Ce.Hp.is_local(hp2)) == True{} : Bool})))
    case Nt.Ins.call{+u, +es, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +hp2 = Em.Hp.whole(hp)
      +q = Em.Ins.put(c2, U32.from_nat(1n+n), Em.At{t, hp2})
      +s = Em.Put.set(U32.from_nat(n), q)
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      Ad.whole.bind(Em.Call.put(u, es, at, s), U32.from_nat(n), q, cx, Ins.binds(c2), Ce.call(u, es, at, s, Nil{}, cx, n, h, good.fn(fs, cx, w, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es), g, K.and.l(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), K.and.r(Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)))), K.and.l(Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v))), new(n, cx, lc, lt),
        code(c2, t, hp2, 1n+n, cx, fs, ds, d, w, step(t, hp, hp2, cx, n, 1n+n, h, whole.ok(hp, cx, Ex.ok.hp(at, cx, n, h)), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), (%Equal.sym(Bool, Ce.Hp.is_local(hp2), l, whole.local(hp)) : {Ins.room(c2, 1n+n, k, _) == True{} : Bool}; K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r) : {Ins.room(c2, 1n+n, k, Ce.Hp.is_local(hp2)) == True{} : Bool})))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +hp2 = Em.Hp.whole(hp)
      +q = Em.Ins.put(c2, U32.from_nat(1n+n), Em.At{t, hp2})
      +s = Em.Put.set(U32.from_nat(n), q)
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      +fl = Em.Hp.fill(hp, Nil{})
      +nd = Em.Need.put(t, Nil{})
      +qa = Em.Exp.put(a, at, fl)
      +qb = Em.Call.put(u, es, at, nd)
      +i = Em.Put.if(qa, qb, s)
      +wa = Ad.whole.of(qa, cx, Ad.then(qa, fl, Nil{}, Nil{}, [True{}], [True{}], cx, Ex.put(a, at, fl, Nil{}, cx, n, h, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v))))), Ce.fill(hp, Nil{}, [True{}], cx, Ex.ok.hp(at, cx, n, h), Ex.ok.regs(at, cx, n, h))))
      +wb = Ad.whole.of(qb, cx, Ad.then(qb, nd, Nil{}, Nil{}, [True{}], [True{}], cx, Ce.call(u, es, at, nd, Nil{}, cx, n, h, good.fn(fs, cx, w, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es), g, K.and.l(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)))), K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)))), Ce.need(t, Nil{}, Nil{}, cx, Ex.ok.tmp(at, cx, n, h))))
      Ad.whole.bind(Em.Test.put(o, x, y, at, i), U32.from_nat(n), q, cx, Ins.binds(c2), Ad.then(Em.Test.put(o, x, y, at, i), i, s, Nil{}, [False{}], [True{}], cx, test(o, x, y, at, i, cx, n, h, K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v))))), Ad.if(qa, qb, s, Nil{}, cx, 0n, 0n, wa, wb)), new(n, cx, lc, lt),
        code(c2, t, hp2, 1n+n, cx, fs, ds, d, w, step(t, hp, hp2, cx, n, 1n+n, h, whole.ok(hp, cx, Ex.ok.hp(at, cx, n, h)), next(n, cx, lc, lt)), g, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), (%Equal.sym(Bool, Ce.Hp.is_local(hp2), l, whole.local(hp)) : {Ins.room(c2, 1n+n, k, _) == True{} : Bool}; K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r) : {Ins.room(c2, 1n+n, k, Ce.Hp.is_local(hp2)) == True{} : Bool})))
    case Nt.Ins.store{+a, +i, +e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.put(c2, U32.from_nat(n), at)
      +s = {Con{Em.Instr.store{Em.Eight(i)}, q} : Is()}
      +z = Em.Exp.put(e, at, s)
      Ad.whole.add(Em.Exp.put(a, at, Em.Put.wrap(z)), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(a, at, Em.Put.wrap(z)), Em.Put.wrap(z), q, Nil{}, [True{}], Nil{}, cx, Ex.put(a, at, Em.Put.wrap(z), Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), Ad.then(Em.Put.wrap(z), z, q, [True{}], [False{}], Nil{}, cx, ({==}, ({==}, ({==}, (0n, {==})))), Ad.then(z, s, q, [False{}], [True{}, False{}], Nil{}, cx, Ex.put(e, at, s, [False{}], cx, n, h, K.and.r(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), ({==}, ({==}, ({==}, (0n, {==}))))))),
        code(c2, t, hp, n, cx, fs, ds, d, w, h, g, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v), r))
    case Nt.Ins.set{0n, +e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +hp2 = Em.Hp.whole(hp)
      +q = Em.Ins.put(c2, U32.from_nat(n), Em.At{t, hp2})
      +s = Em.Hp.set(hp, q)
      Ad.whole.add(Em.Exp.put(e, at, s), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(e, at, s), s, q, Nil{}, [True{}], Nil{}, cx, Ex.put(e, at, s, Nil{}, cx, n, h, K.and.r(Nat.is_lt(0n, 8n), Nt.Exp.is_valid(e, n), K.and.l(Nat.is_lt(0n, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), Ce.hp.set(hp, q, Nil{}, cx, Ex.ok.hp(at, cx, n, h), Ex.ok.regs(at, cx, n, h))),
        code(c2, t, hp2, n, cx, fs, ds, d, w, step(t, hp, hp2, cx, n, n, h, whole.ok(hp, cx, Ex.ok.hp(at, cx, n, h)), lc), g, K.and.r(Nat.is_lt(0n, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v), (%Equal.sym(Bool, Ce.Hp.is_local(hp2), l, whole.local(hp)) : {Ins.room(c2, n, k, _) == True{} : Bool}; r : {Ins.room(c2, n, k, Ce.Hp.is_local(hp2)) == True{} : Bool})))
    case Nt.Ins.set{1n++i, +e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.put(c2, U32.from_nat(n), at)
      +s = {Con{Em.Instr.reg_set{U32.from_nat(1n+i)}, q} : Is()}
      +li = K.lt.le(i, 7n, K.and.l(Nat.is_lt(1n+i, 8n), Nt.Exp.is_valid(e, n), K.and.l(Nat.is_lt(1n+i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v)))
      Ad.whole.add(Em.Exp.put(e, at, s), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(e, at, s), s, q, Nil{}, [True{}], Nil{}, cx, Ex.put(e, at, s, Nil{}, cx, n, h, K.and.r(Nat.is_lt(1n+i, 8n), Nt.Exp.is_valid(e, n), K.and.l(Nat.is_lt(1n+i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), Ex.reg_set(U32.from_nat(1n+i), q, Nil{}, cx, Wo.each(~Ex.Reg.low, 6n, i, {==}, li), Wo.each(~Ex.Reg.byte, 6n, i, {==}, li), Ex.ok.regs(at, cx, n, h))),
        code(c2, t, hp, n, cx, fs, ds, d, w, h, g, K.and.r(Nat.is_lt(1n+i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v), r))
    case Nt.Ins.put{+a, +x, +e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.put(c2, U32.from_nat(n), at)
      +s = {Con{Em.Instr.store8{}, q} : Is()}
      +z = Em.Exp.put(e, at, s)
      +y = Em.Put.add(Em.Put.wrap(z))
      +b = Em.Exp.put(x, at, y)
      Ad.whole.add(Em.Exp.put(a, at, b), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(a, at, b), b, q, Nil{}, [True{}], Nil{}, cx, Ex.put(a, at, b, Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(x, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v)))), Ad.then(b, y, q, [True{}], [True{}, True{}], Nil{}, cx, Ex.put(x, at, y, [True{}], cx, n, h, K.and.r(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(x, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v)))), Ad.then(y, z, q, [True{}, True{}], [False{}], Nil{}, cx, ({==}, ({==}, ({==}, (0n, {==})))), Ad.then(z, s, q, [False{}], [True{}, False{}], Nil{}, cx, Ex.put(e, at, s, [False{}], cx, n, h, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), ({==}, ({==}, ({==}, (0n, {==})))))))),
        code(c2, t, hp, n, cx, fs, ds, d, w, h, g, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v), r))
    case Nt.Ins.grow{+e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.put(c2, U32.from_nat(1n+n), at)
      +s = Em.Put.set(U32.from_nat(n), q)
      +z = Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, s)})
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      Ad.whole.bind(Em.Exp.put(e, at, z), U32.from_nat(n), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(e, at, z), z, s, Nil{}, [True{}], [True{}], cx, Ex.put(e, at, z, Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)), ({==}, ({==}, ({==}, (0n, {==}))))), new(n, cx, lc, lt),
        code(c2, t, hp, 1n+n, cx, fs, ds, d, w, step(t, hp, hp, cx, n, 1n+n, h, Ex.ok.hp(at, cx, n, h), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)))
    case Nt.Ins.jump{+f, +es}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +j = List.length(&2, Nt.Exp, es)
      +s = {[Em.Instr.jump{f, U32.from_nat(j)}] : Is()}
      end.of(Em.Hp.save(hp, Em.Exp.puts(es, at, s)), s, Ce.Ones(j, Nil{}), cx, Ad.then(Em.Hp.save(hp, Em.Exp.puts(es, at, s)), Em.Exp.puts(es, at, s), s, Nil{}, Nil{}, Ce.Ones(j, Nil{}), cx, Ce.save(hp, Em.Exp.puts(es, at, s), Nil{}, cx, Ex.ok.hp(at, cx, n, h), Ex.ok.regs(at, cx, n, h)), Ce.puts(es, at, s, Nil{}, cx, n, h, K.and.l(Nt.Exp.all_valid(es, n), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), K.and.l(Nt.Exp.all_valid(es, n) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), v)))), jump.end(f, j, cx, good.fn(fs, cx, w, f, j, g, K.and.r(Nt.Exp.all_valid(es, n), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), K.and.l(Nt.Exp.all_valid(es, n) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), v)))))
    case Nt.Ins.goto{+e, +es}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +j = List.length(&2, Nt.Exp, es)
      +s = Em.Put.wrap([Em.Instr.goto{Em.Type.words(j)}])
      +z = Em.Exp.put(e, at, s)
      end.of(Em.Hp.save(hp, Em.Exp.puts(es, at, z)), s, Con{True{}, Ce.Ones(j, Nil{})}, cx, Ad.then(Em.Hp.save(hp, Em.Exp.puts(es, at, z)), Em.Exp.puts(es, at, z), s, Nil{}, Nil{}, Con{True{}, Ce.Ones(j, Nil{})}, cx, Ce.save(hp, Em.Exp.puts(es, at, z), Nil{}, cx, Ex.ok.hp(at, cx, n, h), Ex.ok.regs(at, cx, n, h)), Ad.then(Em.Exp.puts(es, at, z), z, s, Nil{}, Ce.Ones(j, Nil{}), Con{True{}, Ce.Ones(j, Nil{})}, cx, Ce.puts(es, at, z, Nil{}, cx, n, h, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), K.and.l(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), v)))), Ex.put(e, at, s, Ce.Ones(j, Nil{}), cx, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), K.and.l(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), v)))))), goto.end(j, cx, good.type(fs, cx, w, j, g, K.and.r(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), K.and.l(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), v)))))
    case Nt.Ins.ret{+e}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +s = Em.Exp.put(e, at, Nil{})
      Ad.whole.of(Em.Hp.save(hp, s), cx, Ad.then(Em.Hp.save(hp, s), s, Nil{}, Nil{}, Nil{}, [True{}], cx, Ce.save(hp, s, Nil{}, cx, Ex.ok.hp(at, cx, n, h), Ex.ok.regs(at, cx, n, h)), Ex.put(e, at, Nil{}, Nil{}, cx, n, h, v)))
    case Nt.Ins.trap{}:
      ({==}, ({==}, ({==}, {==})))
    case Nt.Ins.flat_grow{+e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.put(c2, U32.from_nat(1n+n), at)
      +s = Em.Put.set(U32.from_nat(n), q)
      +z = Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, s)})
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      Ad.whole.bind(Em.Exp.put(e, at, z), U32.from_nat(n), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(e, at, z), z, s, Nil{}, [True{}], [True{}], cx, Ex.put(e, at, z, Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)), ({==}, ({==}, ({==}, (0n, {==}))))), new(n, cx, lc, lt),
        code(c2, t, hp, 1n+n, cx, fs, ds, d, w, step(t, hp, hp, cx, n, 1n+n, h, Ex.ok.hp(at, cx, n, h), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)))
    case Nt.Ins.flat_set{+a, +e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.put(c2, U32.from_nat(n), at)
      +s = {Con{Em.Instr.flat_store{}, q} : Is()}
      +z = Em.Exp.put(e, at, s)
      Ad.whole.add(Em.Exp.put(a, at, Em.Put.wrap(z)), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(a, at, Em.Put.wrap(z)), Em.Put.wrap(z), q, Nil{}, [True{}], Nil{}, cx, Ex.put(a, at, Em.Put.wrap(z), Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), Ad.then(Em.Put.wrap(z), z, q, [True{}], [False{}], Nil{}, cx, ({==}, ({==}, ({==}, (0n, {==})))), Ad.then(z, s, q, [False{}], [True{}, False{}], Nil{}, cx, Ex.put(e, at, s, [False{}], cx, n, h, K.and.r(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), ({==}, ({==}, ({==}, (0n, {==}))))))),
        code(c2, t, hp, n, cx, fs, ds, d, w, h, g, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v), r))
    case Nt.Ins.flat_get{+e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.put(c2, U32.from_nat(1n+n), at)
      +s = Em.Put.set(U32.from_nat(n), q)
      +z = Em.Put.wrap(Con{Em.Instr.flat_load{}, s})
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      Ad.whole.bind(Em.Exp.put(e, at, z), U32.from_nat(n), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(e, at, z), z, s, Nil{}, [True{}], [True{}], cx, Ex.put(e, at, z, Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)), ({==}, ({==}, ({==}, (0n, {==}))))), new(n, cx, lc, lt),
        code(c2, t, hp, 1n+n, cx, fs, ds, d, w, step(t, hp, hp, cx, n, 1n+n, h, Ex.ok.hp(at, cx, n, h), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)))
