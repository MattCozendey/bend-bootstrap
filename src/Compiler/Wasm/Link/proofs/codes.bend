# Link: the code of a valid function is valid
# ===========================================
#
# code: what Emit makes of a code that Nt.Ins.is_valid allows passes the checks of the
# facts about Wasm (T.As.typed, T.As.seen, C.As.ok), in a module that has its functions
# and types. It also sets a local for each one that the code binds: so the size of a
# module says that their number is small.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/valid.bend as Vd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/index.bend as I
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/valid.bend as V
import ../../shared/proofs/typed.bend as T
import ./nums.bend as Nu
import ./adds.bend as Ad
import ./words.bend as Wo
import ./tests.bend as Te
import ./exprs.bend as Ex
import ./fits.bend as Fi
import ./cells.bend as Ce
import ../../../../Shared/proofs/split.bend as By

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

# one more local
def next(+n: Nat, +c: Ad.Cx, h: Ex.Locals(n, Ad.Cx.l(c)), b: {Lim.at(Ad.Cx.l(c), n) == True{} : Bool}) -> Ex.Locals(1n+n, Ad.Cx.l(c)):
  {\{Ad.Lim.at: +k => \{Tuple: _ => f => +b2 => (K.lt.le(n, k, b2), f); \{}}; \{Ad.Lim.none: h2 => +b2 => Unit{}; \{}}} : @l2: Ad.Lim -> @h2: Ex.Locals(n, l2) -> @+b2: {Lim.at(l2, n) == True{} : Bool} -> Ex.Locals(1n+n, l2)}(Ad.Cx.l(c), h, b)

# its number
def new(+n: Nat, +c: Ad.Cx, h: Ex.Locals(n, Ad.Cx.l(c)), b: {Lim.at(Ad.Cx.l(c), n) == True{} : Bool}) -> Ad.Has(U32.from_nat(n), c):
  {\{Ad.Lim.at: +k => \{Tuple: _ => f => +b2 => Ex.has.at(n, k, b2, f); \{}}; \{Ad.Lim.none: h2 => +b2 => {==}; \{}}} : @l2: Ad.Lim -> @h2: Ex.Locals(n, l2) -> @+b2: {Lim.at(l2, n) == True{} : Bool} -> {Ad.Lim.has(l2, U32.from_nat(n)) == True{} : Bool}}(Ad.Cx.l(c), h, b)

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

# Starting again
# --------------

# the function of me has its loop d blocks out, and its words in the first locals of n
def Me(me: Em.Self, +cx: Ad.Cx, +n: Nat) -> Data:
  match me:
    case Em.Self.none{}:
      Unit
    case Em.Self.loop{_, +k, +d}:
      K.P2({N.fits(32n, d) == True{} : Bool}, K.P2({List.get(&2, List<&2, Sx.Wasm.Valtype>, Ad.Cx.b(cx), d) == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}, {Nat.is_le(k, n) == True{} : Bool}))

def me.next(me: Em.Self, -cx: Ad.Cx, +n: Nat, h: Me(me, cx, n)) -> Me(me, cx, 1n+n):
  match me:
    case Em.Self.none{}:
      Unit{}
    case Em.Self.loop{_, +k, _}:
      (a, r) = h
      (b, c) = r
      (a, (b, K.le.succ(k, n, c)))

def me.in(me: Em.Self, -cx: Ad.Cx, -n: Nat, h: Me(me, cx, n)) -> Me(Em.Self.in(me), Ad.Cx.in(cx), n):
  match me:
    case Em.Self.none{}:
      Unit{}
    case Em.Self.loop{+f, +k, +d}:
      (_, r) = h
      (b, c) = r
      By.bool.of(Nat.is_lt(d, 100n), b2 => Me(Em.Self.if(b2, f, k, 1n+d), Ad.Cx.in(cx), n), +e => (N.fits.le(32n, 1n+d, 100n, K.lt.le(d, 100n, e), {==}), (b, c)), +e => Unit{})

# the word of the local i
def loc.is(e: Nt.Exp, +i: Nat, h: {Em.Loc.is(e, i) == True{} : Bool}) -> {e == Nt.Exp.loc{i} : Nt.Exp}:
  match e:
    case Nt.Exp.loc{+j}:
      Equal.cong(Nat, Nt.Exp, x => Nt.Exp.loc{x}, j, i, K.eq.nat(j, i, h))
    case Nt.Exp.imm{_}:
      K.ff({e == Nt.Exp.loc{i} : Nt.Exp}, h)
    case Nt.Exp.reg{_}:
      K.ff({e == Nt.Exp.loc{i} : Nt.Exp}, h)
    case Nt.Exp.load{+x, +j}:
      K.ff({Nt.Exp.load{x, j} == Nt.Exp.loc{i} : Nt.Exp}, h)
    case Nt.Exp.field{+k, +x, +j}:
      K.ff({Nt.Exp.field{k, x, j} == Nt.Exp.loc{i} : Nt.Exp}, h)
    case Nt.Exp.byte{+x, +y}:
      K.ff({Nt.Exp.byte{x, y} == Nt.Exp.loc{i} : Nt.Exp}, h)
    case Nt.Exp.op{+o, +x, +y}:
      K.ff({Nt.Exp.op{o, x, y} == Nt.Exp.loc{i} : Nt.Exp}, h)
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      K.ff({Nt.Exp.if{o, x, y, a, b} == Nt.Exp.loc{i} : Nt.Exp}, h)

# how many of the words es are not in the locals from i on
def News(es: List<&2, Nt.Exp>, +i: Nat) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{+e, rest}:
      +m = News(rest, 1n+i)
      Bool.pick(Nat, Em.Loc.is(e, i), m, 1n+m)

def news.push(es: List<&2, Nt.Exp>, +i: Nat, +at: Em.At, +ps: Is(), +us: Ad.Vs(), +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}) -> Ad.Adds(Em.News.push(es, i, at, ps), ps, us, Ce.Ones(News(es, i), us), c):
  match es:
    case Nil{}:
      Ad.none(ps, us, c)
    case Con{+e, +rest}:
      +q = Em.News.push(rest, 1n+i, at, ps)
      By.bool(Em.Loc.is(e, i), b => Ad.Adds(Em.New.push(b, e, at, q), ps, us, Ce.Ones(Bool.pick(Nat, b, News(rest, 1n+i), 1n+News(rest, 1n+i)), us), c), news.push(rest, 1n+i, at, ps, us, c, n, h, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v)), Ad.then(Em.Exp.put(e, at, q), q, ps, us, Con{True{}, us}, Ce.Ones(News(rest, 1n+i), Con{True{}, us}), c, Ex.put(e, at, q, us, c, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v)), news.push(rest, 1n+i, at, ps, Con{True{}, us}, c, n, h, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), v))))

def news.set(es: List<&2, Nt.Exp>, +i: Nat, +ps: Is(), +us: Ad.Vs(), +c: Ad.Cx, +n: Nat, +l: Ex.Locals(n, Ad.Cx.l(c)), +h: {Nat.is_le(Nat.add(List.length(&2, Nt.Exp, es), i), n) == True{} : Bool}) ->
  Ad.Adds(Em.News.set(es, i, ps), ps, Ce.Ones(News(es, i), us), us, c):
  match es:
    case Nil{}:
      Ad.none(ps, us, c)
    case Con{+e, +rest}:
      +j = List.length(&2, Nt.Exp, rest)
      +b = Em.Loc.is(e, i)
      By.bool(b, b2 => @g: (@+vs: Ad.Vs() -> Ad.Adds(Em.News.set(rest, 1n+i, Em.New.set(b, i, ps)), Em.New.set(b2, i, ps), Ce.Ones(News(rest, 1n+i), vs), vs, c)) -> Ad.Adds(Em.News.set(rest, 1n+i, Em.New.set(b, i, ps)), ps, Ce.Ones(Bool.pick(Nat, b2, News(rest, 1n+i), 1n+News(rest, 1n+i)), us), us, c), g => g(us), g => Ad.then(Em.News.set(rest, 1n+i, Em.New.set(b, i, ps)), Em.Put.set(U32.from_nat(i), ps), ps, Ce.Ones(News(rest, 1n+i), Con{True{}, us}), Con{True{}, us}, us, c, g(Con{True{}, us}), Ex.set(U32.from_nat(i), ps, us, c, Ex.has(i, n, c, K.le.lt(i, n, K.le.trans(1n+i, 1n+Nat.add(j, i), n, (%K.add.comm(i, j) : {Nat.is_le(i, _) == True{} : Bool}; K.le.add(i, j) : {Nat.is_le(1n+i, 1n+Nat.add(j, i)) == True{} : Bool}), h)), l))))(+vs => news.set(rest, 1n+i, Em.New.set(b, i, ps), vs, c, n, l, (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), K.add.succ(j, i)) : {Nat.is_le(_, n) == True{} : Bool}; h : {Nat.is_le(Nat.add(j, 1n+i), n) == True{} : Bool})))

def jump.all(+f: Nt.Fn, +es: List<&2, Nt.Exp>, +at: Em.At, +c: Ad.Cx, +n: Nat, +h: Ex.Ok(at, c, n), +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}, g: Fi.Typed(f, List.length(&2, Nt.Exp, es), c)) -> Ad.Whole(Em.Exp.puts(es, at, [Em.Instr.jump{f}]), c, 0n):
  +j = List.length(&2, Nt.Exp, es)
  +s = {[Em.Instr.jump{f}] : Is()}
  end.of(Em.Exp.puts(es, at, s), s, Ce.Ones(j, Nil{}), c, Ce.puts(es, at, s, Nil{}, c, n, h, v), {\{Nt.Fn.def: +s2 => +k => +u => \{Tuple: h1 => h2 => (+x = Nu.Fun(Ad.Cx.n(c), s2, k, u); (tail.end(j, Ad.Typed([Em.Instr.jump{Nt.Fn.def{s2, k, u}}], c, Ce.Ones(j, Nil{})), V.Cn.sig(Ad.Cx.cn(c), x), h1, {==}), ({==}, Ad.and(Fx.small(x), True{}, True{}, h2, {==})))); \{}}; \{Nt.Fn.rt: +u => h3 => (tail.end(j, Ad.Typed([Em.Instr.jump{Nt.Fn.rt{u}}], c, Ce.Ones(j, Nil{})), V.Cn.sig(Ad.Cx.cn(c), U32.from_nat(u)), h3, {==}), ({==}, {==})); \{}}} : @f2: Nt.Fn -> @h3: Fi.Typed(f2, j, c) -> End([Em.Instr.jump{f2}], Ce.Ones(j, Nil{}), c)}(f, g))

def jump.put(me: Em.Self, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +at: Em.At, +c: Ad.Cx, +n: Nat, +hm: Me(me, c, n), +h: Ex.Ok(at, c, n), +v: {Nt.Exp.all_valid(es, n) == True{} : Bool}, g: Fi.Typed(f, List.length(&2, Nt.Exp, es), c)) -> Ad.Whole(Em.Jump.put(me, f, es, at), c, 0n):
  match me:
    case Em.Self.none{}:
      jump.all(f, es, at, c, n, h, v, g)
    case Em.Self.loop{+f0, +k, +d}:
      {\{True: +e2 => \{Tuple: a => \{Tuple: l => q => (+j = List.length(&2, Nt.Exp, es); +s = {[Em.Instr.br{U32.from_nat(d)}] : Is()}; +z = Em.News.set(es, 0n, s); +us = Ce.Ones(News(es, 0n), Nil{}); end.of(Em.News.push(es, 0n, at, z), s, Nil{}, c, Ad.then(Em.News.push(es, 0n, at, z), z, s, Nil{}, us, Nil{}, c, news.push(es, 0n, at, z, Nil{}, c, n, h, v), news.set(es, 0n, s, Nil{}, c, n, Ex.ok.locals(at, c, n, h), (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : {Nat.is_le(_, n) == True{} : Bool}; %K.eq.nat(k, j, K.and.l(Nat.is_eq(k, j), Nt.Fn.is_eq(f0, f), e2)) : {Nat.is_le(_, n) == True{} : Bool}; q : {Nat.is_le(Nat.add(j, 0n), n) == True{} : Bool}))), (Equal.cong(Maybe<&2, List<&2, Sx.Wasm.Valtype>>, Bool, m => T.Ends.one(T.Br.typed(m), True{}), Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, Ad.Cx.b(c), U32.from_nat(d)), Some{Nil{}}, Equal.trans(Maybe<&2, List<&2, Sx.Wasm.Valtype>>, Vd.Wasm.at(List<&2, Sx.Wasm.Valtype>, Ad.Cx.b(c), U32.from_nat(d)), List.get(&2, List<&2, Sx.Wasm.Valtype>, Ad.Cx.b(c), d), Some{Nil{}}, I.vat(List<&2, Sx.Wasm.Valtype>, Ad.Cx.b(c), d, a), l)), ({==}, {==})))); \{}}; \{}}; \{False: +e2 => +hm2 => jump.all(f, es, at, c, n, h, v, g); \{}}} : @b2: Bool -> @+e2: {Em.Self.is(f0, k, f, List.length(&2, Nt.Exp, es)) == b2 : Bool} -> @+hm2: Me(Em.Self.loop{f0, k, d}, c, n) -> Ad.Whole(Em.Jump.if(b2, f, es, d, at), c, 0n)}(Em.Self.is(f0, k, f, List.length(&2, Nt.Exp, es)), {==}, hm)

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
def code(c: Nt.Ins, +t: U32, +hp: Em.Hp, +n: Nat, +cx: Ad.Cx, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +w: Nat, +me: Em.Self, +hm: Me(me, cx, n), +h: Ex.Ok(Em.At{t, hp}, cx, n), +g: Good(fs, cx, w),
  +v: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool}, +r: {Ins.room(c, n, Ad.Cx.l(cx), Ce.Hp.is_local(hp)) == True{} : Bool}) -> Ad.Whole(Em.Ins.code(c, U32.from_nat(n), Em.At{t, hp}, me), cx, Ins.binds(c)):
  match c:
    case Nt.Ins.let{+e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.code(c2, U32.from_nat(1n+n), at, me)
      +s = Em.Put.set(U32.from_nat(n), q)
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      Ad.whole.bind(Em.Exp.put(e, at, s), U32.from_nat(n), q, cx, Ins.binds(c2), Ex.put(e, at, s, Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)), new(n, cx, lc, lt),
        code(c2, t, hp, 1n+n, cx, fs, ds, d, w, me, me.next(me, cx, n, hm), step(t, hp, hp, cx, n, 1n+n, h, Ex.ok.hp(at, cx, n, h), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +qa = Em.Ins.code(a, U32.from_nat(n), at, Em.Self.in(me))
      +qb = Em.Ins.code(b, U32.from_nat(n), at, Em.Self.in(me))
      +s = Em.Put.if(qa, qb, Nil{})
      Ad.whole.if(Em.Test.put(o, x, y, at, s), qa, qb, cx, Ins.binds(a), Ins.binds(b), test(o, x, y, at, s, cx, n, h, K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(a, n, fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(a, n, fs, ds, d), Nt.Ins.is_valid(b, n, fs, ds, d), v))),
        code(a, t, hp, n, Ad.Cx.in(cx), fs, ds, d, w, Em.Self.in(me), me.in(me, cx, n, hm), h, g, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(a, n, fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(a, n, fs, ds, d), Nt.Ins.is_valid(b, n, fs, ds, d), v)), K.and.l(Ins.room(a, n, k, l), Ins.room(b, n, k, l), r)), code(b, t, hp, n, Ad.Cx.in(cx), fs, ds, d, w, Em.Self.in(me), me.in(me, cx, n, hm), h, g, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(a, n, fs, ds, d), Nt.Ins.is_valid(b, n, fs, ds, d), v), K.and.r(Ins.room(a, n, k, l), Ins.room(b, n, k, l), r)))
    case Nt.Ins.cell{+ty, +es, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +hp2 = Em.Hp.past(hp, List.length(&2, Nt.Exp, es))
      +q = Em.Ins.code(c2, U32.from_nat(1n+n), Em.At{t, hp2}, me)
      +s = Em.Put.set(U32.from_nat(n), q)
      +r2 = K.and.r(l, Lim.at(k, n) && Ins.room(c2, 1n+n, k, l), r)
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r2)
      Ad.whole.bind(Em.Cell.put(ty, es, at, s), U32.from_nat(n), q, cx, Ins.binds(c2), Ce.cell(ty, es, at, s, Nil{}, cx, n, h, K.and.l(l, Lim.at(k, n) && Ins.room(c2, 1n+n, k, l), r), K.and.l(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)), new(n, cx, lc, lt),
        code(c2, t, hp2, 1n+n, cx, fs, ds, d, w, me, me.next(me, cx, n, hm), step(t, hp, hp2, cx, n, 1n+n, h, past.ok(hp, List.length(&2, Nt.Exp, es), cx, Ex.ok.hp(at, cx, n, h)), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), (%Equal.sym(Bool, Ce.Hp.is_local(hp2), l, past.local(hp, List.length(&2, Nt.Exp, es))) : {Ins.room(c2, 1n+n, k, _) == True{} : Bool}; K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r2) : {Ins.room(c2, 1n+n, k, Ce.Hp.is_local(hp2)) == True{} : Bool})))
    case Nt.Ins.call{+u, +es, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +hp2 = Em.Hp.whole(hp)
      +q = Em.Ins.code(c2, U32.from_nat(1n+n), Em.At{t, hp2}, me)
      +s = Em.Put.set(U32.from_nat(n), q)
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      Ad.whole.bind(Em.Call.put(u, es, at, s), U32.from_nat(n), q, cx, Ins.binds(c2), Ce.call(u, es, at, s, Nil{}, cx, n, h, good.fn(fs, cx, w, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es), g, K.and.l(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), K.and.r(Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)))), K.and.l(Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v))), new(n, cx, lc, lt),
        code(c2, t, hp2, 1n+n, cx, fs, ds, d, w, me, me.next(me, cx, n, hm), step(t, hp, hp2, cx, n, 1n+n, h, whole.ok(hp, cx, Ex.ok.hp(at, cx, n, h)), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), (%Equal.sym(Bool, Ce.Hp.is_local(hp2), l, whole.local(hp)) : {Ins.room(c2, 1n+n, k, _) == True{} : Bool}; K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r) : {Ins.room(c2, 1n+n, k, Ce.Hp.is_local(hp2)) == True{} : Bool})))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +hp2 = Em.Hp.whole(hp)
      +q = Em.Ins.code(c2, U32.from_nat(1n+n), Em.At{t, hp2}, me)
      +s = Em.Put.set(U32.from_nat(n), q)
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      +fl = Em.Hp.fill(hp, Nil{})
      +nd = Em.Need.put(t, Nil{})
      +qa = Em.Exp.put(a, at, fl)
      +qb = Em.Call.put(u, es, at, nd)
      +i = Em.Put.if(qa, qb, s)
      +wa = Ad.whole.of(qa, Ad.Cx.in(cx), Ad.then(qa, fl, Nil{}, Nil{}, [True{}], [True{}], Ad.Cx.in(cx), Ex.put(a, at, fl, Nil{}, Ad.Cx.in(cx), n, h, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v))))), Ce.fill(hp, Nil{}, [True{}], Ad.Cx.in(cx), Ex.ok.hp(at, cx, n, h), Ex.ok.regs(at, cx, n, h))))
      +wb = Ad.whole.of(qb, Ad.Cx.in(cx), Ad.then(qb, nd, Nil{}, Nil{}, [True{}], [True{}], Ad.Cx.in(cx), Ce.call(u, es, at, nd, Nil{}, Ad.Cx.in(cx), n, h, good.fn(fs, cx, w, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es), g, K.and.l(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)))), K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)))), Ce.need(t, Nil{}, Nil{}, Ad.Cx.in(cx), Ex.ok.tmp(at, cx, n, h))))
      Ad.whole.bind(Em.Test.put(o, x, y, at, i), U32.from_nat(n), q, cx, Ins.binds(c2), Ad.then(Em.Test.put(o, x, y, at, i), i, s, Nil{}, [False{}], [True{}], cx, test(o, x, y, at, i, cx, n, h, K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v))))), Ad.if(qa, qb, s, Nil{}, cx, 0n, 0n, wa, wb)), new(n, cx, lc, lt),
        code(c2, t, hp2, 1n+n, cx, fs, ds, d, w, me, me.next(me, cx, n, hm), step(t, hp, hp2, cx, n, 1n+n, h, whole.ok(hp, cx, Ex.ok.hp(at, cx, n, h)), next(n, cx, lc, lt)), g, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), (%Equal.sym(Bool, Ce.Hp.is_local(hp2), l, whole.local(hp)) : {Ins.room(c2, 1n+n, k, _) == True{} : Bool}; K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r) : {Ins.room(c2, 1n+n, k, Ce.Hp.is_local(hp2)) == True{} : Bool})))
    case Nt.Ins.store{+a, +i, +e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.code(c2, U32.from_nat(n), at, me)
      +s = {Con{Em.Instr.store{Em.Eight(i)}, q} : Is()}
      +z = Em.Exp.put(e, at, s)
      Ad.whole.add(Em.Exp.put(a, at, Em.Put.wrap(z)), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(a, at, Em.Put.wrap(z)), Em.Put.wrap(z), q, Nil{}, [True{}], Nil{}, cx, Ex.put(a, at, Em.Put.wrap(z), Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), Ad.then(Em.Put.wrap(z), z, q, [True{}], [False{}], Nil{}, cx, ({==}, ({==}, ({==}, (0n, {==})))), Ad.then(z, s, q, [False{}], [True{}, False{}], Nil{}, cx, Ex.put(e, at, s, [False{}], cx, n, h, K.and.r(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), ({==}, ({==}, ({==}, (0n, {==}))))))),
        code(c2, t, hp, n, cx, fs, ds, d, w, me, hm, h, g, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v), r))
    case Nt.Ins.set{0n, +e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +hp2 = Em.Hp.whole(hp)
      +q = Em.Ins.code(c2, U32.from_nat(n), Em.At{t, hp2}, me)
      +s = Em.Hp.set(hp, q)
      Ad.whole.add(Em.Exp.put(e, at, s), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(e, at, s), s, q, Nil{}, [True{}], Nil{}, cx, Ex.put(e, at, s, Nil{}, cx, n, h, K.and.r(Nat.is_lt(0n, 8n), Nt.Exp.is_valid(e, n), K.and.l(Nat.is_lt(0n, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), Ce.hp.set(hp, q, Nil{}, cx, Ex.ok.hp(at, cx, n, h), Ex.ok.regs(at, cx, n, h))),
        code(c2, t, hp2, n, cx, fs, ds, d, w, me, hm, step(t, hp, hp2, cx, n, n, h, whole.ok(hp, cx, Ex.ok.hp(at, cx, n, h)), lc), g, K.and.r(Nat.is_lt(0n, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v), (%Equal.sym(Bool, Ce.Hp.is_local(hp2), l, whole.local(hp)) : {Ins.room(c2, n, k, _) == True{} : Bool}; r : {Ins.room(c2, n, k, Ce.Hp.is_local(hp2)) == True{} : Bool})))
    case Nt.Ins.set{1n++i, +e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.code(c2, U32.from_nat(n), at, me)
      +s = {Con{Em.Instr.reg_set{U32.from_nat(1n+i)}, q} : Is()}
      +li = K.lt.le(i, 7n, K.and.l(Nat.is_lt(1n+i, 8n), Nt.Exp.is_valid(e, n), K.and.l(Nat.is_lt(1n+i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v)))
      Ad.whole.add(Em.Exp.put(e, at, s), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(e, at, s), s, q, Nil{}, [True{}], Nil{}, cx, Ex.put(e, at, s, Nil{}, cx, n, h, K.and.r(Nat.is_lt(1n+i, 8n), Nt.Exp.is_valid(e, n), K.and.l(Nat.is_lt(1n+i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), Ex.reg_set(U32.from_nat(1n+i), q, Nil{}, cx, Wo.each(~Ex.Reg.low, 6n, i, {==}, li), Wo.each(~Ex.Reg.byte, 6n, i, {==}, li), Ex.ok.regs(at, cx, n, h))),
        code(c2, t, hp, n, cx, fs, ds, d, w, me, hm, h, g, K.and.r(Nat.is_lt(1n+i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v), r))
    case Nt.Ins.put{+a, +x, +e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.code(c2, U32.from_nat(n), at, me)
      +s = {Con{Em.Instr.store8{}, q} : Is()}
      +z = Em.Exp.put(e, at, s)
      +y = Em.Put.add(Em.Put.wrap(z))
      +b = Em.Exp.put(x, at, y)
      Ad.whole.add(Em.Exp.put(a, at, b), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(a, at, b), b, q, Nil{}, [True{}], Nil{}, cx, Ex.put(a, at, b, Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(x, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v)))), Ad.then(b, y, q, [True{}], [True{}, True{}], Nil{}, cx, Ex.put(x, at, y, [True{}], cx, n, h, K.and.r(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(x, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v)))), Ad.then(y, z, q, [True{}, True{}], [False{}], Nil{}, cx, ({==}, ({==}, ({==}, (0n, {==})))), Ad.then(z, s, q, [False{}], [True{}, False{}], Nil{}, cx, Ex.put(e, at, s, [False{}], cx, n, h, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), ({==}, ({==}, ({==}, (0n, {==})))))))),
        code(c2, t, hp, n, cx, fs, ds, d, w, me, hm, h, g, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v), r))
    case Nt.Ins.grow{+e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.code(c2, U32.from_nat(1n+n), at, me)
      +s = Em.Put.set(U32.from_nat(n), q)
      +z = Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, s)})
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      Ad.whole.bind(Em.Exp.put(e, at, z), U32.from_nat(n), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(e, at, z), z, s, Nil{}, [True{}], [True{}], cx, Ex.put(e, at, z, Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)), ({==}, ({==}, ({==}, (0n, {==}))))), new(n, cx, lc, lt),
        code(c2, t, hp, 1n+n, cx, fs, ds, d, w, me, me.next(me, cx, n, hm), step(t, hp, hp, cx, n, 1n+n, h, Ex.ok.hp(at, cx, n, h), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)))
    case Nt.Ins.jump{+f, +es}:
      +at = {Em.At{t, hp} : Em.At}
      +j = List.length(&2, Nt.Exp, es)
      +vj = K.and.l(Nt.Exp.all_valid(es, n) && Nt.Fun.is_in(fs, f, j), Nat.is_le(Nt.Fn.depth(f, ds), d), v)
      +s = Em.Jump.put(me, f, es, at)
      Ad.whole.add(Em.Hp.save(hp, s), s, cx, 0n, Ce.save(hp, s, Nil{}, cx, Ex.ok.hp(at, cx, n, h), Ex.ok.regs(at, cx, n, h)),
        jump.put(me, f, es, at, cx, n, hm, h, K.and.l(Nt.Exp.all_valid(es, n), Nt.Fun.is_in(fs, f, j), vj), good.fn(fs, cx, w, f, j, g, K.and.r(Nt.Exp.all_valid(es, n), Nt.Fun.is_in(fs, f, j), vj))))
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
      +q = Em.Ins.code(c2, U32.from_nat(1n+n), at, me)
      +s = Em.Put.set(U32.from_nat(n), q)
      +z = Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, s)})
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      Ad.whole.bind(Em.Exp.put(e, at, z), U32.from_nat(n), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(e, at, z), z, s, Nil{}, [True{}], [True{}], cx, Ex.put(e, at, z, Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)), ({==}, ({==}, ({==}, (0n, {==}))))), new(n, cx, lc, lt),
        code(c2, t, hp, 1n+n, cx, fs, ds, d, w, me, me.next(me, cx, n, hm), step(t, hp, hp, cx, n, 1n+n, h, Ex.ok.hp(at, cx, n, h), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)))
    case Nt.Ins.flat_set{+a, +e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.code(c2, U32.from_nat(n), at, me)
      +s = {Con{Em.Instr.flat_store{}, q} : Is()}
      +z = Em.Exp.put(e, at, s)
      Ad.whole.add(Em.Exp.put(a, at, Em.Put.wrap(z)), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(a, at, Em.Put.wrap(z)), Em.Put.wrap(z), q, Nil{}, [True{}], Nil{}, cx, Ex.put(a, at, Em.Put.wrap(z), Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), Ad.then(Em.Put.wrap(z), z, q, [True{}], [False{}], Nil{}, cx, ({==}, ({==}, ({==}, (0n, {==})))), Ad.then(z, s, q, [False{}], [True{}, False{}], Nil{}, cx, Ex.put(e, at, s, [False{}], cx, n, h, K.and.r(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v))), ({==}, ({==}, ({==}, (0n, {==}))))))),
        code(c2, t, hp, n, cx, fs, ds, d, w, me, hm, h, g, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), v), r))
    case Nt.Ins.flat_get{+e, +c2}:
      +at = {Em.At{t, hp} : Em.At}
      +k = Ad.Cx.l(cx)
      +l = Ce.Hp.is_local(hp)
      +lc = Ex.ok.locals(at, cx, n, h)
      +q = Em.Ins.code(c2, U32.from_nat(1n+n), at, me)
      +s = Em.Put.set(U32.from_nat(n), q)
      +z = Em.Put.wrap(Con{Em.Instr.flat_load{}, s})
      +lt = K.and.l(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)
      Ad.whole.bind(Em.Exp.put(e, at, z), U32.from_nat(n), q, cx, Ins.binds(c2), Ad.then(Em.Exp.put(e, at, z), z, s, Nil{}, [True{}], [True{}], cx, Ex.put(e, at, z, Nil{}, cx, n, h, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v)), ({==}, ({==}, ({==}, (0n, {==}))))), new(n, cx, lc, lt),
        code(c2, t, hp, 1n+n, cx, fs, ds, d, w, me, me.next(me, cx, n, hm), step(t, hp, hp, cx, n, 1n+n, h, Ex.ok.hp(at, cx, n, h), next(n, cx, lc, lt)), g, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), v), K.and.r(Lim.at(k, n), Ins.room(c2, 1n+n, k, l), r)))
