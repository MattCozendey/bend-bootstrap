# roles: the code that reads a field
# ==================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../codec.bend as Cd
import ./field_spec.bend as S
import ./field_num.bend as D
import ./field_go.bend as G
import ./field_write.bend as W
import ./field_value.bend as V

# The bytes
# ---------

def at.next(bs: S.Bytes(), +b: Word(8n), +ys: S.Bytes()) -> {By.at(S.Plus(bs, Con{b, ys}), By.len(bs)) == Some{b} : Maybe<&2, Word(8n)>}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      at.next(rest, b, ys)

# the byte of x, and those that come after it
def First(+x: U32, +more: Bool) -> Word(8n):
  D.Digit(D.Lo(x), more)

# the bytes bs, then the field of x, then cs
def All(+bs: S.Bytes(), +x: U32, +cs: S.Bytes()) -> S.Bytes():
  S.Plus(bs, S.Plus(S.Field(x), cs))

def all.last(+bs: S.Bytes(), +x: U32, +cs: S.Bytes(), +h: {Nat.is_lt(U32.to_nat(x), 128n) == True{} : Bool}) -> {All(bs, x, cs) == S.Plus(bs, Con{First(x, False{}), cs}) : S.Bytes()}:
  %K.p2.snd({D.Low(x) == U32.to_nat(x) : Nat}, {D.Byte(x) == D.Digit(D.Lo(x), False{}) : Word(8n)}, V.digit.last(x, h)) : {All(bs, x, cs) == S.Plus(bs, Con{_, cs}) : S.Bytes()}
  Equal.cong(S.Bytes(), S.Bytes(), f => S.Plus(bs, S.Plus(f, cs)), S.Field(x), [D.Byte(x)], W.field.last(x, h))

def all.more(+bs: S.Bytes(), +x: U32, +cs: S.Bytes(), +h: {Nat.is_lt(U32.to_nat(x), 128n) == False{} : Bool}) ->
  {All(bs, x, cs) == S.Plus(bs, Con{First(x, True{}), S.Plus(S.Field(U32.shrn(x, 7n)), cs)}) : S.Bytes()}:
  %D.byte.more(x) : {All(bs, x, cs) == S.Plus(bs, Con{_, S.Plus(S.Field(U32.shrn(x, 7n)), cs)}) : S.Bytes()}
  Equal.cong(S.Bytes(), S.Bytes(), f => S.Plus(bs, S.Plus(f, cs)), S.Field(x), Con{W.Low(x), S.Field(U32.shrn(x, 7n))}, W.field.more(x, h))

# the same bytes, with the first one of the field before it
def all.next(+bs: S.Bytes(), +x: U32, +cs: S.Bytes(), +h: {Nat.is_lt(U32.to_nat(x), 128n) == False{} : Bool}) -> {All(bs, x, cs) == All(Db.snoc(bs, First(x, True{})), U32.shrn(x, 7n), cs) : S.Bytes()}:
  +b = First(x, True{})
  +ys = S.Plus(S.Field(U32.shrn(x, 7n)), cs)
  Equal.trans(S.Bytes(), All(bs, x, cs), S.Plus(bs, Con{b, ys}), S.Plus(Db.snoc(bs, b), ys), all.more(bs, x, cs, h), Equal.sym(S.Bytes(), S.Plus(Db.snoc(bs, b), ys), S.Plus(bs, Con{b, ys}), K.app.assoc(Word(8n), bs, [b], ys)))

# the place after the field
def end.last(+bs: S.Bytes(), +x: U32, +h: {Nat.is_lt(U32.to_nat(x), 128n) == True{} : Bool}) -> {1n+By.len(bs) == By.len(S.Plus(bs, S.Field(x))) : Nat}:
  %W.plus.last(bs, x, h) : {1n+By.len(bs) == By.len(_) : Nat}
  Equal.sym(Nat, By.len(Db.snoc(bs, D.Byte(x))), 1n+By.len(bs), Db.snoc.len(bs, D.Byte(x)))

def end.more(+bs: S.Bytes(), +x: U32, +h: {Nat.is_lt(U32.to_nat(x), 128n) == False{} : Bool}) -> {S.Plus(Db.snoc(bs, First(x, True{})), S.Field(U32.shrn(x, 7n))) == S.Plus(bs, S.Field(x)) : S.Bytes()}:
  %D.byte.more(x) : {S.Plus(Db.snoc(bs, _), S.Field(U32.shrn(x, 7n))) == S.Plus(bs, S.Field(x)) : S.Bytes()}
  W.plus.more(bs, x, h)

# The words
# ---------

def Args(+a: Nat, +n: Nat, +s: Nat, +c: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{a}, Nt.Wd.num{n}, Nt.Wd.u32{V.W32(s)}, Nt.Wd.u32{V.W32(c)}]

# the word of the byte b
def Got(+b: Word(8n)) -> Nt.Wd:
  S.Wd.u32(D.Num(b))

def byte.get(+bs: S.Bytes(), +b: Word(8n), +ys: S.Bytes(), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +a: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(S.Plus(bs, Con{b, ys}))), a), end), +there: By.words(S.Plus(bs, Con{b, ys}), m, a), +s: Nat, +c: Nat) ->
  {Nt.State.exp(Hp.State.of(m, r, g), Cd.Byte.get(Nt.Exp.loc{0n}, Nt.Exp.loc{1n}), Args(a, By.len(bs), s, c)) == Some{Got(b)} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.byte(m, Hp.Eng.pages(g), Nt.Place.of(By.len(bs), a)), Some{Nt.Wd.word{8n, b}},
    By.byte.at(By.len(bs), S.Plus(bs, Con{b, ys}), b, m, Hp.Eng.pages(g), end, a, e, le, at.next(bs, b, ys), there)) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.word_u32{8n}}, _, Some{Nt.Wd.none{}}) == Some{Got(b)} : Maybe<&2, Nt.Wd>}
  {==}

def Sum(+s: Nat, +c: Nat, +x: U32) -> Nat:
  Nat.add(s, Nat.mul(D.Low(x), c))

def value.word(+s: Nat, +c: Nat, +x: U32, +more: Bool, +k: Nat, h: {V.Value(s, c, x, more) == V.U(k) : U32}) -> {Some{S.Wd.u32(V.Value(s, c, x, more))} == Some{Nt.Wd.u32{V.W32(k)}} : Maybe<&2, Nt.Wd>}:
  Equal.cong(U32, Maybe<&2, Nt.Wd>, y => Some{S.Wd.u32(y)}, V.Value(s, c, x, more), V.U(k), h)

def test(+x: U32, +more: Bool) -> {Some{U32.is_lt(D.Num(First(x, more)), 128)} == Some{Bool.not(more)} : Maybe<&2, Bool>}:
  O.some(Bool, U32.is_lt(D.Num(First(x, more)), 128), Bool.not(more), D.num.last(D.Lo(x), more))

def args(+a: Nat, +n: Nat, +s: Nat, +c: Nat, h: {Nt.Nat.fits(1n+n) == True{} : Bool}) ->
  {Nt.Wds.cons(Some{Nt.Wd.adr{a}}, Nt.Wds.cons(Nt.Op.fit(Nt.Nat.fits(1n+n), Nt.Wd.num{1n+n}), Nt.Wds.cons(Some{Nt.Wd.u32{V.W32(s)}}, Nt.Wds.cons(Some{S.Wd.u32(U32.mul(V.U(c), 128))}, Some{Nil{}}))))
    == Some{Args(a, 1n+n, s, Nat.mul(128n, c))} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Bool, Nt.Nat.fits(1n+n), True{}, h) : {Nt.Wds.cons(Some{Nt.Wd.adr{a}}, Nt.Wds.cons(Nt.Op.fit(_, Nt.Wd.num{1n+n}), Nt.Wds.cons(Some{Nt.Wd.u32{V.W32(s)}}, Nt.Wds.cons(Some{S.Wd.u32(U32.mul(V.U(c), 128))}, Some{Nil{}}))))
    == Some{Args(a, 1n+n, s, Nat.mul(128n, c))} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(U32, U32.mul(V.U(c), 128), V.U(Nat.mul(128n, c)), V.mul.next(c)) : {Some{[Nt.Wd.adr{a}, Nt.Wd.num{1n+n}, Nt.Wd.u32{V.W32(s)}, S.Wd.u32(_)]} == Some{Args(a, 1n+n, s, Nat.mul(128n, c))} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

# The run
# -------

# n: the place after the field, k: the number
def End(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +n: Nat, +k: Nat) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.u32{V.W32(k)}, Hp.State.of(Nt.Wds.set(m, 24n, Nt.Wd.num{n}), r, g)}

def All.sum(+s: Nat, +c: Nat, +x: U32) -> Nat:
  Nat.add(s, Nat.mul(U32.to_nat(x), c))

def Goal(+q: Nat, +b: Nat, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +bs: S.Bytes(), +x: U32, +s: Nat, +c: Nat, +n: Nat, +k: Nat) -> Data:
  {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.read(b)}, Args(a, By.len(bs), s, c), Hp.State.of(m, r, g), fs) == End(m, r, g, n, k) : Nt.Res}

def turned(+q: Nat, +b: Nat, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +bs: S.Bytes(), +y: Word(8n), +x: U32, +s: Nat, +c: Nat, +n: Nat, +k: Nat, h: Goal(q, b, fs, m, r, g, a, Db.snoc(bs, y), x, s, c, n, k)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.read(b)}, Args(a, 1n+By.len(bs), s, c), Hp.State.of(m, r, g), fs) == End(m, r, g, n, k) : Nt.Res}:
  %Db.snoc.len(bs, y) : {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.read(b)}, Args(a, _, s, c), Hp.State.of(m, r, g), fs) == End(m, r, g, n, k) : Nt.Res}
  h

def Next(+k: Nat, +q: Nat, +b: Nat, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +end: Nat, +cs: S.Bytes()) -> Type:
  @+j: Nat -> @+bs: S.Bytes() -> @+x: U32 -> @+s: Nat -> @+c: Nat -> {k == 1n+j : Nat} -> G.Few(j, x) -> Gc.Le(Nat.add(Nt.Byte.words(By.len(All(bs, x, cs))), a), end) -> By.words(All(bs, x, cs), m, a) ->
    Goal(q, b, fs, m, r, g, a, bs, x, s, c, By.len(S.Plus(bs, S.Field(x))), All.sum(s, c, x))

def body(t: Bool, k: Nat, +q: Nat, +b: Nat, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +cap: Ft.Cap(Gc.Pages.most(), end), +two: Gc.Le(2n, a), +at: Gc.Le(25n, end), +cs: S.Bytes(), +bs: S.Bytes(), +x: U32, +s: Nat, +c: Nat, +few: G.Few(k, x), +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(All(bs, x, cs))), a), end),
  +there: By.words(All(bs, x, cs), m, a), +h: {Nat.is_lt(U32.to_nat(x), 128n) == t : Bool}, go: Next(k, q, b, fs, m, r, g, a, end, cs)) ->
  Do.Does(Do.Fun.body(Cd.Fun.field.read(b)), q, Args(a, By.len(bs), s, c), Hp.State.of(m, r, g), fs, End(m, r, g, By.len(S.Plus(bs, S.Field(x))), All.sum(s, c, x))):
  match t k:
    case True{} _:
      +y = First(x, False{})
      +n = By.len(bs)
      +v = All.sum(s, c, x)
      +i = all.last(bs, x, cs, h)
      +le1 = {(%i : Gc.Le(Nat.add(Nt.Byte.words(By.len(_)), a), end); le) : Gc.Le(Nat.add(Nt.Byte.words(By.len(S.Plus(bs, Con{y, cs}))), a), end)}
      +th1 = {(%i : By.words(_, m, a); there) : By.words(S.Plus(bs, Con{y, cs}), m, a)}
      +le2 = W.room.one(bs, y, cs, a, end, (%Equal.sym(S.Bytes(), S.Plus(Db.snoc(bs, y), cs), S.Plus(bs, Con{y, cs}), K.app.assoc(Word(8n), bs, [y], cs)) : Gc.Le(Nat.add(Nt.Byte.words(By.len(_)), a), end); le1))
      +fit = W.place.fits(n, a, end, cap, two, le2)
      (Got(y), (byte.get(bs, y, cs, m, r, g, end, a, e, le1, th1, s, c), (Nt.Wd.u32{V.W32(v)}, (value.word(s, c, x, False{}, v, V.value.last(s, c, x, h)),
        Inl{(test(x, False{}), (24n, (Nt.Wd.num{1n+n}, (Hp.State.of(Nt.Wds.set(m, 24n, Nt.Wd.num{1n+n}), r, g), ({==}, (O.fit.yes(Nt.Wd.num{1n+n}, Nt.Nat.fits(1n+n), fit), (O.store(m, r, g, end, 24n, Nt.Wd.num{1n+n}, e, at, {==}),
          (Nt.Wd.u32{V.W32(v)}, ({==}, Equal.cong(Nat, Nt.Res, j => End(m, r, g, j, v), 1n+n, By.len(S.Plus(bs, S.Field(x))), end.last(bs, x, h)))))))))))}))))
    case False{} 0n:
      K.ft(Do.Does(Do.Fun.body(Cd.Fun.field.read(b)), q, Args(a, By.len(bs), s, c), Hp.State.of(m, r, g), fs, End(m, r, g, By.len(S.Plus(bs, S.Field(x))), All.sum(s, c, x))),
        Equal.trans(Bool, True{}, Nat.is_lt(U32.to_nat(x), 128n), False{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(x), 128n), True{}, G.few.last(x, few)), h))
    case False{} 1n+(+j):
      +y = First(x, True{})
      +n = By.len(bs)
      +u = U32.shrn(x, 7n)
      +ys = S.Plus(S.Field(u), cs)
      +v = Sum(s, c, x)
      +d = Nat.mul(128n, c)
      +i = all.more(bs, x, cs, h)
      +i2 = all.next(bs, x, cs, h)
      +le1 = {(%i : Gc.Le(Nat.add(Nt.Byte.words(By.len(_)), a), end); le) : Gc.Le(Nat.add(Nt.Byte.words(By.len(S.Plus(bs, Con{y, ys}))), a), end)}
      +th1 = {(%i : By.words(_, m, a); there) : By.words(S.Plus(bs, Con{y, ys}), m, a)}
      +le3 = {(%i2 : Gc.Le(Nat.add(Nt.Byte.words(By.len(_)), a), end); le) : Gc.Le(Nat.add(Nt.Byte.words(By.len(All(Db.snoc(bs, y), u, cs))), a), end)}
      +th3 = {(%i2 : By.words(_, m, a); there) : By.words(All(Db.snoc(bs, y), u, cs), m, a)}
      +fit = W.place.fits(n, a, end, cap, two, W.room.one(bs, y, ys, a, end, le3))
      (Got(y), (byte.get(bs, y, ys, m, r, g, end, a, e, le1, th1, s, c), (Nt.Wd.u32{V.W32(v)}, (value.word(s, c, x, True{}, v, V.value.is(s, c, x, True{})),
        Inr{(test(x, True{}), (Args(a, 1n+n, v, d), (args(a, n, v, c, fit),
          turned(q, b, fs, m, r, g, a, bs, y, u, v, d, By.len(S.Plus(bs, S.Field(x))), All.sum(s, c, x),
            (%V.next.is(s, c, x) : {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.read(b)}, Args(a, By.len(Db.snoc(bs, y)), v, d), Hp.State.of(m, r, g), fs) == Nt.Res.ret{S.Wd.u32(_), Hp.State.of(Nt.Wds.set(m, 24n, Nt.Wd.num{By.len(S.Plus(bs, S.Field(x)))}), r, g)} : Nt.Res};
             %end.more(bs, x, h) : Goal(q, b, fs, m, r, g, a, Db.snoc(bs, y), u, v, d, By.len(_), All.sum(v, d, u));
             go(j, Db.snoc(bs, y), u, v, d, {==}, G.few.next(j, x, few), le3, th3))))))}))))

def go(q: Nat, +k: Nat, +b: Nat, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Cd.Code.field.read(b)}) == Some{Cd.Fun.field.read(b)} : Maybe<&2, Nt.Fun>}, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +end: Nat,
  +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +two: Gc.Le(2n, a), +at: Gc.Le(25n, end), +cs: S.Bytes(), +bs: S.Bytes(), +x: U32, +s: Nat, +c: Nat, +few: G.Few(k, x),
  +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(All(bs, x, cs))), a), end), +there: By.words(All(bs, x, cs), m, a), +steps: Gc.Le(1n+k, q)) ->
  Goal(q, b, fs, m, r, g, a, bs, x, s, c, By.len(S.Plus(bs, S.Field(x))), All.sum(s, c, x)):
  match q:
    case 0n:
      K.ff(Goal(0n, b, fs, m, r, g, a, bs, x, s, c, By.len(S.Plus(bs, S.Field(x))), All.sum(s, c, x)), steps)
    case 1n+(+p):
      Do.fun.run(Cd.Fun.field.read(b), p, Args(a, By.len(bs), s, c), Hp.State.of(m, r, g), fs, End(m, r, g, By.len(S.Plus(bs, S.Field(x))), All.sum(s, c, x)), found, {==},
        body(Nat.is_lt(U32.to_nat(x), 128n), k, p, b, fs, m, r, g, a, end, e, cap, two, at, cs, bs, x, s, c, few, le, there, {==},
          +j => +b2 => +y => +s2 => +c2 => ek => +f2 => +l2 => +t2 => go(p, j, b, fs, found, m, r, g, a, end, e, cap, two, at, cs, b2, y, s2, c2, f2, l2, t2, (%ek : Gc.Le(_, p); steps))))

def one(+v: U32) -> {V.U(All.sum(0n, 1n, v)) == v : U32}:
  %Equal.sym(Nat, Nat.mul(U32.to_nat(v), 1n), U32.to_nat(v), Li.mul.one(U32.to_nat(v))) : {V.U(_) == v : U32}
  V.u.to(v)

def S.field.read(fs, b, found, m, r, g, a, end, bs, v, cs, room, there, at, q, steps):
  match room:
    case Tuple{+e, Tuple{+c, Tuple{+two, +le}}}:
      %one(v) : {Gc.Fn.run(q, Nt.Fn.rt{Cd.Code.field.read(b)}, Args(a, By.len(bs), 0n, 1n), Hp.State.of(m, r, g), fs)
        == Nt.Res.ret{S.Wd.u32(_), Hp.State.of(Nt.Wds.set(m, 24n, Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))}), r, g)} : Nt.Res}
      go(q, 4n, b, fs, found, m, r, g, a, end, e, c, two, at, cs, bs, v, 0n, 1n, G.few.all(v), le, there, steps)
