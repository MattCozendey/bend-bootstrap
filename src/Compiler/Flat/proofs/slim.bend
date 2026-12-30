# flat: the naive code of a term is slim
# ======================================
#
# A block captures at most one value, a pair, a function or a thunk is given back at once, the
# code after a push soon makes a call, and a constructor has fewer than 16 fields (By.Slim).
# The count of bytes.bend is for such codes.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./bytes.bend as By
import ../../../Shared/proofs/nums.bend as Nu

def Me() -> Data:
  Maybe<&2, List<&2, Word(8n)>>

def Out.slim(o: Nv.Out) -> Data:
  match o:
    case Nv.Out{_, c, r, a, _}:
      K.P2(By.Slim(c), K.P2(By.Slim(r), By.Slim(a)))

# c soon makes a call. This is so for the codes of a term that no argument waits for
def Soon(c: Cd.Code) -> Data:
  By.Ok(Nat.is_lt(By.Code.saves(c), 4n))

def Out.soon(o: Nv.Out) -> Data:
  match o:
    case Nv.Out{_, c, r, a, _}:
      K.P2(Soon(c), K.P2(Soon(r), Soon(a)))

def Res.soon(ds: List<&2, Nv.Pend>, me: Me(), o: Nv.Out) -> Data:
  match ds me:
    case Nil{} None{}:
      Out.soon(o)
    case _ _:
      By.Ok(True{})

def Res(+ds: List<&2, Nv.Pend>, +me: Me(), +o: Nv.Out) -> Data:
  K.P2(Out.slim(o), Res.soon(ds, me, o))

# Codes that soon make a call
# ---------------------------

# none of these takes a pair apart
def Light(ops: List<&2, Nv.Op>) -> Data:
  match ops:
    case Nil{}:
      By.Ok(True{})
    case Con{Nv.Op.unpair{_}, _}:
      By.Ok(False{})
    case Con{_, rest}:
      Light(rest)

def Ops.light(o: Nv.Ops) -> Data:
  match o:
    case Nv.Ops{ops, _, _}:
      Light(ops)

def rebuild.light(xs: List<&2, Cd.Atom>, +b: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, h: Light(ops)) -> Ops.light(Nv.Ops.rebuild(xs, b, n, ops)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      rebuild.light(rest, Cd.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops}, h)

def trim.light(a: List<&2, Bool>, b: List<&2, Bool>, r: Nat, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +xs: List<&2, Cd.Atom>, h: Light(ops)) -> Ops.light(Nv.Ops.trim.go(a, b, r, e, n, ops, xs)):
  match a b r:
    case Nil{} _ 0n:
      rebuild.light(xs, e, n, ops, h)
    case Con{True{}, _} _ 0n:
      rebuild.light(xs, e, n, ops, h)
    case Con{False{}, _} _ 0n:
      rebuild.light(xs, e, n, ops, h)
    case Nil{} _ 1n+_:
      rebuild.light(xs, Cd.Atom.nil{}, n, ops, h)
    case Con{True{}, +a2} +b2 1n+(+r2):
      trim.light(a2, Nv.Mask.tail(b2), 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}, h)
    case Con{False{}, +a2} Con{True{}, +b2} 1n+(+r2):
      trim.light(a2, b2, r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs, h)
    case Con{False{}, +a2} Con{False{}, +b2} 1n+(+r2):
      trim.light(a2, b2, 1n+r2, e, n, ops, xs, h)
    case Con{False{}, +a2} Nil{} 1n+(+r2):
      trim.light(a2, Nil{}, 1n+r2, e, n, ops, xs, h)

def entry.light(p: Nat, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, h: Light(ops)) -> Ops.light(Nv.Ops.entry(p, e, n, ops)):
  match p:
    case 0n:
      h
    case 1n+(+q):
      entry.light(q, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, h)

def max.lt(n: Nat, h: By.Ok(Nat.is_lt(n, 4n))) -> By.Ok(Nat.is_lt(Nat.max(1n, n), 4n)):
  match n:
    case 0n:
      {==}
    case 1n+_:
      h

def ops.soon(ops: List<&2, Nv.Op>, +c: Cd.Code, l: Light(ops), h: Soon(c)) -> Soon(Nv.Ops.code(ops, c)):
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, +rest}:
      ops.soon(rest, Cd.Code.open{a, c}, l, max.lt(By.Code.saves(c), h))
    case Con{Nv.Op.con{+a, +b}, +rest}:
      ops.soon(rest, Cd.Code.con{a, b, c}, l, {==})
    case Con{Nv.Op.unpair{+a}, +rest}:
      K.ff(Soon(Nv.Ops.code(Con{Nv.Op.unpair{a}, rest}, c)), l)

def enter.soon(ds: List<&2, Nv.Pend>, me: Me(), -a: Cd.Atom, -p: Cd.Atom, -c: Cd.Code, h: Soon(c)) -> Soon(Nv.Code.enter(ds, me, a, p, c)):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{_, _} _:
      h

def ops.enter.soon(+me: Me(), o: Nv.Ops, +ds: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code, l: Ops.light(o), h: Soon(c)) -> Soon(Nv.Ops.enter(me, o, ds, p, c)):
  match o:
    case Nv.Ops{+ops, +a, _}:
      ops.soon(ops, Nv.Code.enter(ds, me, a, p, c), l, enter.soon(ds, me, a, p, c, h))

def trim.soon(+me: Me(), +a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code, h: Soon(c)) -> Soon(Nv.Code.trim(me, a, b, e, n, ds, p, c)):
  ops.enter.soon(me, Nv.Ops.trim(a, b, e, n, Nil{}), ds, p, c, trim.light(a, b, Nv.Mask.gone(a, b), e, n, Nil{}, Nil{}, {==}), h)

def wait.of.soon(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, l: Ops.light(o)) -> Soon(Nv.Code.wait.of(o, a, b, f, c)):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      ops.soon(ops, Cd.Code.push{f, [x], Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)}, l, {==})

def wait.soon(+a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code) -> Soon(Nv.Code.wait(a, b, f, c)):
  wait.of.soon(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c, trim.light(a, b, Nv.Mask.gone(a, b), Nv.Atom.e(), 1n, Nil{}, Nil{}, {==}))

# Lists and environments
# ----------------------

def ops.code(ops: List<&2, Nv.Op>, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Ops.code(ops, c)):
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, rest}:
      ops.code(rest, Cd.Code.open{a, c}, h)
    case Con{Nv.Op.con{+a, +b}, rest}:
      ops.code(rest, Cd.Code.con{a, b, c}, h)
    case Con{Nv.Op.unpair{+a}, rest}:
      ops.code(rest, Cd.Code.unpair{a, c}, h)

def enter(ds: List<&2, Nv.Pend>, me: Me(), -a: Cd.Atom, -p: Cd.Atom, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Code.enter(ds, me, a, p, c)):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{_, _} _:
      h

def ops.enter(+me: Me(), o: Nv.Ops, +ds: List<&2, Nv.Pend>, -p: Cd.Atom, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Ops.enter(me, o, ds, p, c)):
  match o:
    case Nv.Ops{ops, +a, _}:
      ops.code(ops, Nv.Code.enter(ds, me, a, p, c), enter(ds, me, a, p, c, h))

def trim(+me: Me(), +a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, -p: Cd.Atom, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Code.trim(me, a, b, e, n, ds, p, c)):
  ops.enter(me, Nv.Ops.trim(a, b, e, n, Nil{}), ds, p, c, h)

def wait.of(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, -f: Cd.Code, +c: Cd.Code, hf: By.Slim(f), hc: By.Slim(c), g: Soon(c)) -> By.Slim(Nv.Code.wait.of(o, a, b, f, c)):
  match o:
    case Nv.Ops{ops, +x, +n}:
      ops.code(ops, Cd.Code.push{f, [x], Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)}, (({==}, trim.soon(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c, g)), (hf, trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c, hc))))

def wait(+a: List<&2, Bool>, +b: List<&2, Bool>, -f: Cd.Code, +c: Cd.Code, hf: By.Slim(f), hc: By.Slim(c), g: Soon(c)) -> By.Slim(Nv.Code.wait(a, b, f, c)):
  wait.of(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c, hf, hc, g)

def then(-f: Cd.Code, -c: Cd.Code, hf: By.Slim(f), hc: By.Slim(c), g: Soon(c)) -> By.Slim(Nv.Code.then(f, c)):
  (({==}, g), (hf, hc))

# Terms that take no argument
# ---------------------------

def leaf.of(o: Nv.Ops, -t: Bool, -c: Cd.Code, h: By.Slim(c), g: Soon(c)) -> By.Slim(Nv.Pend.leaf.of(o, t, c)):
  match o:
    case Nv.Ops{ops, +p, _}:
      ops.code(ops, Cd.Code.push{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [p], Cd.Code.cut{[Nv.Atom.e()], c}}, (({==}, g), ({==}, h)))

def leaf(ds: List<&2, Nv.Pend>, me: Me(), -c: Cd.Code, h: By.Slim(c), g: Soon(c)) -> By.Slim(Nv.Pend.leaf(ds, me, c)):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{+d, +rest} _:
      leaf.of(Nv.Pend.args.ops(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}), Nv.Pend.is_raw(Con{d, rest}), c, h, g)

def value(-s: List<&2, Bool>, -c: Cd.Code, +h: By.Slim(c)) -> Out.slim(Nv.Out.value(s, c)):
  (h, (h, {==}))

def run(-s: List<&2, Bool>, -c: Cd.Code, +h: By.Slim(c)) -> Out.slim(Nv.Out.run(s, c)):
  (h, ((({==}, {==}), h), {==}))

def leaf.with(+ds: List<&2, Nv.Pend>, +me: Me(), o: Nv.Out, h: Out.slim(o), g: Out.soon(o)) -> Out.slim(Nv.Out.leaf.with(ds, me, o)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (i, _) = h
      (j, _) = g
      value(s, Nv.Pend.leaf(ds, me, c), leaf(ds, me, c, i, j))

def out.leaf(ds: List<&2, Nv.Pend>, me: Me(), o: Nv.Out, h: Out.slim(o), g: Out.soon(o)) -> Res(ds, me, Nv.Out.leaf(ds, me, o)):
  match ds me:
    case Nil{} None{}:
      (h, g)
    case Nil{} Some{+k}:
      (leaf.with(Nil{}, Some{k}, o, h, g), {==})
    case Con{+d, +rest} +me0:
      (leaf.with(Con{d, rest}, me0, o, h, g), {==})

# Functions
# ---------

def fun.out(ds: List<&2, Nv.Pend>, me: Me(), -dead: Bool, -s: List<&2, Bool>, -c: Cd.Code, h: By.Slim(c)) -> Res(ds, me, Nv.Fun.out(ds, me, dead, s, c)):
  match ds me:
    case Nil{} None{}:
      (value(s, Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, (({==}, {==}), h)), ({==}, ({==}, {==})))
    case Nil{} Some{+k}:
      (value(s, Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{k, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}, (h, {==})), {==})
    case Con{_, _} _:
      (value(s, c, h), {==})

def lam.data(q: Bk.Quan, -x: Cd.Atom, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Lam.data(q, x, c)):
  match q:
    case Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def lam.bind(+me: Me(), +q: Bk.Quan, +s: List<&2, Bool>, +x: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, -p: Cd.Atom, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Lam.bind(me, q, s, x, n, ds, p, c)):
  +o = Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{})
  lam.data(q, x, Nv.Ops.enter(me, o, ds, p, c), ops.enter(me, o, ds, p, c, h))

def expect(dead: Bool, -a: Cd.Atom, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Code.expect(dead, a, c)):
  match dead:
    case True{}:
      (h, {==})
    case False{}:
      ({==}, h)

def lam.code(+me: Me(), +q: Bk.Quan, ds: List<&2, Nv.Pend>, +s: List<&2, Bool>, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Lam.code(me, q, ds, s, c)):
  match ds:
    case Con{Nv.Pend.arg{_}, +rest}:
      expect(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n}, Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)}, lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c, h))
    case Con{Nv.Pend.two{+t}, +rest}:
      lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c, h)
    case Con{Nv.Pend.field{_}, +rest}:
      lam.bind(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c, h)
    case Con{Nv.Pend.fields{_, _}, _}:
      {==}
    case Nil{}:
      {==}

def lam.out(+me: Me(), +ds: List<&2, Nv.Pend>, +q: Bk.Quan, b: Nv.Out, h: Out.slim(b)) -> Res(ds, me, Nv.Lam.out(me, ds, q, b)):
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      (i, _) = h
      fun.out(ds, me, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me, q, Nv.Pend.some(ds), s, c), lam.code(me, q, Nv.Pend.some(ds), s, c, i))

def prj.code(ds: List<&2, Nv.Pend>, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Prj.code(ds, c)):
  match ds:
    case Con{Nv.Pend.arg{_}, _}:
      ({==}, h)
    case Con{Nv.Pend.two{_}, _}:
      h
    case Con{Nv.Pend.fields{1n+_, _}, _}:
      h
    case Con{Nv.Pend.fields{0n, _}, _}:
      {==}
    case Con{Nv.Pend.field{_}, _}:
      {==}
    case Nil{}:
      {==}

def prj.out(+me: Me(), +ds: List<&2, Nv.Pend>, b: Nv.Out, h: Out.slim(b)) -> Res(ds, me, Nv.Prj.out(me, ds, b)):
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      (i, _) = h
      fun.out(ds, me, False{}, s, Nv.Prj.code(Nv.Pend.some(ds), c), prj.code(Nv.Pend.some(ds), c, i))

# Matches
# -------

def case.code(+me: Me(), o: Nv.Ops, +s: List<&2, Bool>, +s2: List<&2, Bool>, +ds: List<&2, Nv.Pend>, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Mat.case.code(me, o, s, s2, ds, c)):
  match o:
    case Nv.Ops{ops, +p, +n}:
      ops.code(ops, Nv.Code.trim(me, s, s2, Nv.Atom.e(), n, ds, p, c), trim(me, s, s2, Nv.Atom.e(), n, ds, p, c, h))

# a match on a constructor has fewer than 16 fields
def Few(o: Nv.Mode) -> Data:
  match o:
    case Nv.Mode.case{n}:
      {Nat.is_lt(n, Nu.n16()) == True{} : Bool}
    case _:
      {True{} == True{} : Bool}

def few.case(few: Bool, -n: Nat, e: {Nat.is_lt(n, Nu.n16()) == few : Bool}) -> Few(Nv.Mat.mode.case(few, n)):
  match few:
    case True{}:
      e
    case False{}:
      {==}

def few(ds: List<&2, Nv.Pend>, n: Maybe<&2, Nat>) -> Few(Nv.Mat.mode(ds, n)):
  match ds n:
    case Con{Nv.Pend.arg{_}, _} _:
      {==}
    case Con{Nv.Pend.two{_}, _} Some{+m}:
      few.case(Nat.is_lt(m, Nu.n16()), m, {==})
    case Con{Nv.Pend.two{_}, _} None{}:
      {==}
    case Con{Nv.Pend.fields{0n, _}, _} _:
      {==}
    case Con{Nv.Pend.fields{1n+_, _}, _} _:
      {==}
    case Con{Nv.Pend.field{_}, _} _:
      {==}
    case Nil{} _:
      {==}

def mat.code(+me: Me(), o: Nv.Mode, -k: List<&2, Word(8n)>, +ds: List<&2, Nv.Pend>, +sh: List<&2, Bool>, -ch: Cd.Code, +sm: List<&2, Bool>, -cm: Cd.Code, ok: Few(o), h: By.Slim(ch), m: By.Slim(cm)) ->
  By.Slim(Nv.Mat.code(me, o, k, ds, sh, ch, sm, cm)):
  match o:
    case Nv.Mode.one{}:
      ({==}, (trim(me, sh, sm, Nv.Atom.e(), 7n, Nv.Mat.hit(Nv.Mode.one{}, ds), Cd.Atom.loc{6n}, ch, h), trim(me, sm, sh, Nv.Atom.e(), 7n, Nv.Mat.miss(Nv.Mode.one{}, ds), Nv.Atom.p(), cm, m)))
    case Nv.Mode.two{}:
      (trim(me, sh, sm, Nv.Atom.e(), 9n, Nv.Mat.hit(Nv.Mode.two{}, ds), Cd.Atom.loc{8n}, ch, h), trim(me, sm, sh, Nv.Atom.e(), 11n, Nv.Mat.miss(Nv.Mode.two{}, ds), Cd.Atom.loc{10n}, cm, m))
    case Nv.Mode.case{+n}:
      (ok, (case.code(me, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, Nv.Mat.hit(Nv.Mode.case{n}, ds), ch, h), trim(me, sm, sh, Nv.Atom.e(), 5n, Nv.Mat.miss(Nv.Mode.case{n}, ds), Nv.Atom.p(), cm, m)))
    case Nv.Mode.unit{}:
      enter(Nv.Mat.hit(Nv.Mode.unit{}, ds), me, Nv.Atom.e(), Nv.Atom.p(), ch, h)
    case Nv.Mode.none{}:
      {==}

def mat.out(+me: Me(), +ds: List<&2, Nv.Pend>, +o: Nv.Mode, -k: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out, ok: Few(o), h: Out.slim(a), m: Out.slim(b)) -> Res(ds, me, Nv.Mat.out(me, ds, o, k, a, b)):
  match a b:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (i, _) = h
      (j, _) = m
      fun.out(ds, me, False{}, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm), mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm, ok, i, j))

# Applications
# ------------

def arg.enter(+me: Me(), o: Nv.Ops, -dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, -x: Cd.Atom, +ds: List<&2, Nv.Pend>, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Call.arg.enter(me, o, dead, s, v, x, ds, c)):
  match o:
    case Nv.Ops{ops, +p, +n}:
      ops.code(ops, Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c)}}, trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c, h))

def arg.found(+me: Me(), o: Nv.Ops, -dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Call.arg.found(me, o, dead, s, v, t, ds, c)):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      arg.enter(me, Nv.Pend.args.ops(ds, Nv.Atom.p(), n, ops), dead, s, v, x, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, c, h)

def arg.code(+me: Me(), v: Maybe<&2, Nat>, -dead: Bool, +s: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, -c: Cd.Code, h: By.Slim(c)) -> By.Slim(Nv.Call.arg.code(me, v, dead, s, t, ds, c)):
  match v:
    case Some{+i}:
      arg.found(me, Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), dead, s, Nv.Mask.one(i), t, ds, c, h)
    case None{}:
      arg.found(me, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, s, Nil{}, t, ds, c, h)

# with no argument that waits, the code soon makes a call
def Arg.soon(ds: List<&2, Nv.Pend>, c: Cd.Code) -> Data:
  match ds:
    case Nil{}:
      Soon(c)
    case Con{_, _}:
      By.Ok(True{})

def found.soon(+me: Me(), o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +t: Bool, ds: List<&2, Nv.Pend>, +c: Cd.Code, l: Ops.light(o)) -> Arg.soon(ds, Nv.Call.arg.found(me, o, dead, s, v, t, ds, c)):
  match o ds:
    case Nv.Ops{+ops, +x, +n} Nil{}:
      ops.soon(ops, Cd.Code.con{x, Nv.Atom.p(), Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, Con{Nv.Pend.arg{t}, Nil{}}, Cd.Atom.loc{1n+n}, c)}}, l, {==})
    case Nv.Ops{_, _, _} Con{_, _}:
      {==}

def arg.soon(+me: Me(), v: Maybe<&2, Nat>, +dead: Bool, +s: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, +c: Cd.Code) -> Arg.soon(ds, Nv.Call.arg.code(me, v, dead, s, t, ds, c)):
  match v:
    case Some{+i}:
      found.soon(me, Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), dead, s, Nv.Mask.one(i), t, ds, c, entry.light(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}, {==}))
    case None{}:
      found.soon(me, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, s, Nil{}, t, ds, c, {==})

def arg.out(ds: List<&2, Nv.Pend>, me: Me(), -s: List<&2, Bool>, -c: Cd.Code, h: By.Slim(c), g: Arg.soon(ds, c)) -> Res(ds, me, Nv.Call.arg.out(ds, me, s, c)):
  match ds me:
    case Nil{} None{}:
      (run(s, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.nil{}, Cd.Atom.nil{}], c}, h), (g, ({==}, {==})))
    case Nil{} Some{_}:
      (value(s, c, h), {==})
    case Con{_, _} _:
      (value(s, c, h), {==})

def spine.call(ds: List<&2, Bool>, -l: Cd.Atom, +n: Nat, -k: List<&2, Word(8n)>, +as: List<&2, Cd.Atom>) -> By.Slim(Nv.Spine.call(ds, l, n, k, as)):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, k, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}})

def spine.args(ds: List<&2, Bool>, +sf: List<&2, Bool>, +a: Cd.Code, +sx: List<&2, Bool>, -x: Cd.Code, h: By.Slim(a), g: By.Slim(x), +ja: Soon(a), +jx: Soon(x)) -> By.Slim(Nv.Spine.args(ds, sf, a, sx, x)):
  match ds:
    case Nil{}:
      (({==}, jx), ({==}, g))
    case Con{_, _}:
      wait(sx, sf, Nv.Code.then(Nv.Spine.next(), x), a, then(Nv.Spine.next(), x, {==}, g, jx), h, ja)

def spine.args.soon(ds: List<&2, Bool>, +sf: List<&2, Bool>, +a: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code) -> Soon(Nv.Spine.args(ds, sf, a, sx, x)):
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      wait.soon(sx, sf, Nv.Code.then(Nv.Spine.next(), x), a)

def spine.run(ds: List<&2, Bool>, -k: List<&2, Word(8n)>, +d: Bool, -a: Cd.Code, -x: Cd.Code, h: By.Slim(a), g: By.Slim(x), +ja: Soon(a), +jx: Soon(x)) -> By.Slim(Nv.Spine.run(ds, k, d, a, x)):
  match ds:
    case Nil{}:
      (({==}, jx), ({==}, g))
    case Con{+e, +rest}:
      (({==}, ja), (spine.call(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}), h))

def spine.run.soon(ds: List<&2, Bool>, -k: List<&2, Word(8n)>, -d: Bool, -a: Cd.Code, -x: Cd.Code) -> Soon(Nv.Spine.run(ds, k, d, a, x)):
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a term with no argument that waits: slim, and it soon makes a call
def Both(+o: Nv.Out) -> Data:
  K.P2(Out.slim(o), Out.soon(o))

def spine.out(+ds: List<&2, Bool>, -k: List<&2, Word(8n)>, -r: Nat, +d: Bool, -s: List<&2, Bool>, -a: Cd.Code, -x: Cd.Code, +h: By.Slim(a), g: By.Slim(x), +ja: Soon(a), jx: Soon(x)) ->
  Both(Nv.Spine.out(ds, k, r, d, s, a, x)):
  +y = spine.run(ds, k, d, a, x, h, g, ja, jx)
  ((y, ((({==}, {==}), y), h)), (spine.run.soon(ds, k, d, a, x), ({==}, ja)))

def run.both(-s: List<&2, Bool>, -c: Cd.Code, h: By.Slim(c), g: Soon(c)) -> Both(Nv.Out.run(s, c)):
  (run(s, c, h), (g, ({==}, {==})))

def app.run(+dead: Bool, +sf: List<&2, Bool>, +cf: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, f: By.Slim(cf), g: By.Slim(x), jf: Soon(cf), jx: Soon(x)) ->
  Both(Nv.Out.run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf))):
  +w = {Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
  run.both(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(w, x), cf), wait(sx, sf, Nv.Code.then(w, x), cf, then(w, x, {==}, g, jx), f, jf), wait.soon(sx, sf, Nv.Code.then(w, x), cf))

def run.out(+dead: Bool, p: Nv.Spine, +sf: List<&2, Bool>, +cf: Cd.Code, +af: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, f: By.Slim(cf), a: By.Slim(af), +g: By.Slim(x), jf: Soon(cf), ja: Soon(af), +jx: Soon(x)) ->
  Both(Nv.Call.run.out(dead, p, sf, cf, af, sx, x)):
  match p:
    case Nv.Spine.of{+k, +ds, 1n+r}:
      spine.out(ds, k, r, dead, Nv.Mask.or(sf, sx), Nv.Spine.args(ds, sf, af, sx, x), x, spine.args(ds, sf, af, sx, x, a, g, ja, jx), g, spine.args.soon(ds, sf, af, sx, x), jx)
    case Nv.Spine.of{_, _, 0n}:
      app.run(dead, sf, cf, sx, x, f, g, jf, jx)
    case Nv.Spine.none{}:
      app.run(dead, sf, cf, sx, x, f, g, jf, jx)

def pick(raw: Bool, -c: Cd.Code, -r: Cd.Code, h: By.Slim(c), g: By.Slim(r)) -> By.Slim(Nv.Code.pick(raw, c, r)):
  match raw:
    case True{}:
      g
    case False{}:
      h

def pick.soon(raw: Bool, -c: Cd.Code, -r: Cd.Code, h: Soon(c), g: Soon(r)) -> Soon(Nv.Code.pick(raw, c, r)):
  match raw:
    case True{}:
      g
    case False{}:
      h

# what the parts of an application are: the argument waits for none, and the function only when
# it runs
def Call.soon(o: Nv.Call, f: Nv.Out) -> Data:
  match o:
    case Nv.Call.arg{_, _}:
      By.Ok(True{})
    case Nv.Call.run{}:
      Out.soon(f)

def app.out(+me: Me(), o: Nv.Call, +dead: Bool, +ds: List<&2, Nv.Pend>, f: Nv.Out, x: Nv.Out, h: Out.slim(f), g: Out.slim(x), w: Call.soon(o, f), z: Out.soon(x)) -> Res(ds, me, Nv.App.out(me, o, dead, ds, f, x)):
  match o f x:
    case Nv.Call.arg{+v, +t} Nv.Out{+s, +c, _, _, _} _:
      (i, _) = h
      arg.out(ds, me, Nv.Call.arg.needs(v, s), Nv.Call.arg.code(me, v, dead, s, t, ds, c), arg.code(me, v, dead, s, t, ds, c, i), arg.soon(me, v, dead, s, t, ds, c))
    case Nv.Call.run{} Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      (i, h2) = h
      (_, a) = h2
      (l, g2) = g
      (m, _) = g2
      (wc, w2) = w
      (_, wa) = w2
      (zc, z2) = z
      (zr, _) = z2
      +y = Nv.Code.pick(dead, cx, rx)
      +r = run.out(dead, p, sf, cf, af, sx, y, i, a, pick(dead, cx, rx, l, m), wc, wa, pick.soon(dead, cx, rx, zc, zr))
      +q = Nv.Call.run.out(dead, p, sf, cf, af, sx, y)
      out.leaf(ds, me, q, K.p2.fst(Out.slim(q), Out.soon(q), r), K.p2.snd(Out.slim(q), Out.soon(q), r))

# Other terms
# -----------

def var.out(-i: Nat, t: Maybe<&2, Bool>) -> Both(Nv.Var.out(i, t)):
  match t:
    case Some{False{}}:
      (({==}, ({==}, {==})), ({==}, ({==}, {==})))
    case Some{True{}}:
      (({==}, ({==}, {==})), ({==}, ({==}, {==})))
    case None{}:
      (({==}, ({==}, {==})), ({==}, ({==}, {==})))

def ref.out(+k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>) -> Both(Nv.Ref.out(k, g)):
  match g:
    case Some{Nv.Sig.fun{_}}:
      (({==}, ({==}, {==})), ({==}, ({==}, {==})))
    case Some{Nv.Sig.run{}}:
      run.both(Nil{}, Cd.Code.jump{k}, {==}, {==})
    case None{}:
      run.both(Nil{}, Cd.Code.stuck{}, {==}, {==})

# a constant
def ret.out(-a: Cd.Atom) -> Both(Nv.Out.value(Nil{}, Cd.Code.ret{a})):
  (({==}, ({==}, {==})), ({==}, ({==}, {==})))

def ann.out(x: Nv.Out, h: Both(x)) -> Both(Nv.Ann.out(x)):
  match x:
    case Nv.Out{+s, +c, _, _, _}:
      (h1, h2) = h
      (i, _) = h1
      (j, _) = h2
      run.both(s, c, i, j)

# a frame that binds the value it waited for
def let.code(+q: Bk.Quan, +sf: List<&2, Bool>, +cf: Cd.Code, +sv: List<&2, Bool>, +cv: Cd.Code, f: By.Slim(cf), v: By.Slim(cv), g: Soon(cv)) ->
  Both(Nv.Out.run(Nv.Mask.or(Nv.Mask.tail(sf), sv), Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv))):
  +w = Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf)
  run.both(Nv.Mask.or(Nv.Mask.tail(sf), sv), Nv.Code.wait(Nv.Mask.tail(sf), sv, w, cv), wait(Nv.Mask.tail(sf), sv, w, cv, lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, f), v, g), wait.soon(Nv.Mask.tail(sf), sv, w, cv))

def let.dead(has: Bool, +sf: List<&2, Bool>, +cf: Cd.Code, +sv: List<&2, Bool>, +rv: Cd.Code, f: By.Slim(cf), v: By.Slim(rv), jf: Soon(cf), jv: Soon(rv)) -> Both(Nv.Let.dead(has, sf, cf, sv, rv)):
  match has:
    case True{}:
      let.code(Bk.Quan.Q0{}, sf, cf, sv, rv, f, v, jv)
    case False{}:
      run.both(Nv.Mask.tail(sf), cf, f, jf)

def let.out(q: Bk.Quan, v: Nv.Out, f: Nv.Out, h: Both(v), g: Both(f)) -> Both(Nv.Let.out(q, v, f)):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (h1, h2) = h
      (_, h3) = h1
      (i, _) = h3
      (_, h4) = h2
      (k, _) = h4
      (g1, g2) = g
      (j, _) = g1
      (l, _) = g2
      let.dead(Nv.Mask.head(sf), sf, cf, sv, rv, j, i, l, k)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (h1, h2) = h
      (i, _) = h1
      (k, _) = h2
      (g1, _) = g
      (j, _) = g1
      let.code(Bk.Quan.Q1{}, sf, cf, sv, cv, j, i, k)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (h1, h2) = h
      (i, _) = h1
      (k, _) = h2
      (g1, _) = g
      (j, _) = g1
      let.code(Bk.Quan.Q2{}, sf, cf, sv, cv, j, i, k)

def tup.of(v: Maybe<&2, Cd.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, +ca: Cd.Code, +ra: Cd.Code, +sb: List<&2, Bool>, +cb: Cd.Code, +rb: Cd.Code, h: By.Slim(ca), +i: By.Slim(ra), j: By.Slim(cb), l: By.Slim(rb), h2: Soon(ca), +i2: Soon(ra), j2: Soon(cb), l2: Soon(rb)) ->
  Both(Nv.Tup.out.of(v, q, sa, ca, ra, sb, cb, rb)):
  match v:
    case Some{_}:
      (({==}, ({==}, {==})), ({==}, ({==}, {==})))
    case None{}:
      +d = Cd.Quan.is_dead(q)
      +w = Cd.Code.pair_b(q)
      ((wait(sb, sa, Nv.Code.then(w, cb), Nv.Code.pick(d, ca, ra), then(w, cb, {==}, j, j2), pick(d, ca, ra, h, i), pick.soon(d, ca, ra, h2, i2)), (wait(sb, sa, Nv.Code.then(w, rb), ra, then(w, rb, {==}, l, l2), i, i2), {==})),
        (wait.soon(sb, sa, Nv.Code.then(w, cb), Nv.Code.pick(d, ca, ra)), (wait.soon(sb, sa, Nv.Code.then(w, rb), ra), {==})))

def tup.out(+q: Bk.Quan, a: Nv.Out, b: Nv.Out, h: Both(a), g: Both(b)) -> Both(Nv.Tup.out(q, a, b)):
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      (h1, h2) = h
      (i, h3) = h1
      (j, _) = h3
      (i2, h4) = h2
      (j2, _) = h4
      (g1, g2) = g
      (l, g3) = g1
      (m, _) = g3
      (l2, g4) = g2
      (m2, _) = g4
      tup.of(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, i, j, l, m, i2, j2, l2, m2)

def rwt.out(a: Nv.Out, b: Nv.Out, h: Both(a), g: Both(b)) -> Both(Nv.Rwt.out(a, b)):
  match a b:
    case Nv.Out{+se, +ce, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (h1, h2) = h
      (i, _) = h1
      (k, _) = h2
      (g1, _) = g
      (j, _) = g1
      +w = {Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], cf}} : Cd.Code}
      run.both(Nv.Mask.or(se, sf), Nv.Code.wait(sf, se, w, ce), wait(sf, se, w, ce, j, i, k), wait.soon(sf, se, w, ce))

def min.out(a: Nv.Out, b: Nv.Out, h: Both(a), g: Both(b)) -> Both(Nv.Min.out(a, b)):
  match a b:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      (h1, h2) = h
      (i, _) = h1
      (k, _) = h2
      (g1, g2) = g
      (j, _) = g1
      (l, _) = g2
      +w = {Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
      run.both(Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, Nv.Code.then(w, cb), ca), wait(sb, sa, Nv.Code.then(w, cb), ca, then(w, cb, {==}, j, l), i, k), wait.soon(sb, sa, Nv.Code.then(w, cb), ca))

# Terms
# -----

def leaf.res(+ds: List<&2, Nv.Pend>, +me: Me(), +o: Nv.Out, h: Both(o)) -> Res(ds, me, Nv.Out.leaf(ds, me, o)):
  (i, j) = h
  out.leaf(ds, me, o, i, j)

# the function of an application: it waits for no argument when it runs
def call.soon(o: Nv.Call, +ds: List<&2, Nv.Pend>, +me: Me(), +f: Nv.Out, h: Res(Nv.Call.args(o, ds), Nv.Call.in_tree(o, me), f)) -> K.P2(Out.slim(f), Call.soon(o, f)):
  match o:
    case Nv.Call.arg{_, _}:
      (i, _) = h
      (i, {==})
    case Nv.Call.run{}:
      h

def app.res(+me: Me(), +o: Nv.Call, +dead: Bool, +ds: List<&2, Nv.Pend>, +f: Nv.Out, +x: Nv.Out, h: K.P2(Out.slim(f), Call.soon(o, f)), g: Both(x)) -> Res(ds, me, Nv.App.out(me, o, dead, ds, f, x)):
  (i, j) = h
  (l, m) = g
  app.out(me, o, dead, ds, f, x, i, l, j, m)

def slim(-ds: List<&2, Nv.Pend>, -me: Me(), -o: Nv.Out, h: Res(ds, me, o)) -> Out.slim(o):
  K.p2.fst(Out.slim(o), Res.soon(ds, me, o), h)

def term.out(+sg: Nm.Trie<Nv.Sig>, t: Bk.Term, +tn: List<&2, Bool>, +me: Me(), +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>) -> Res(ds, me, Nv.Term.out(sg, t, tn, me, hd, ds)):
  match t:
    case Bk.Term.Var{+i}:
      +g = List.get(&2, Bool, tn, i)
      leaf.res(ds, me, Nv.Var.out(i, g), var.out(i, g))
    case Bk.Term.Ref{+k}:
      +g = Nm.Trie.get(Nv.Sig, k, sg)
      leaf.res(ds, me, Nv.Ref.out(k, g), ref.out(k, g))
    case Bk.Term.Ann{+x, _}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      leaf.res(ds, me, Nv.Ann.out(a), ann.out(a, term.out(sg, x, tn, None{}, None{}, Nil{})))
    case Bk.Term.Let{+q, +v, +f}:
      +tn2 = {Con{Cd.Quan.is_dead(q), tn} : List<&2, Bool>}
      +a = Nv.Term.out(sg, v, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, f, tn2, None{}, None{}, Nil{})
      leaf.res(ds, me, Nv.Let.out(q, a, b), let.out(q, a, b, term.out(sg, v, tn, None{}, None{}, Nil{}), term.out(sg, f, tn2, None{}, None{}, Nil{})))
    case Bk.Term.Min{+x, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      leaf.res(ds, me, Nv.Min.out(a, b), min.out(a, b, term.out(sg, x, tn, None{}, None{}, Nil{}), term.out(sg, y, tn, None{}, None{}, Nil{})))
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(ds)
      +ds2 = Nv.Lam.rest(ds1)
      +tn2 = {Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn} : List<&2, Bool>}
      +a = Nv.Term.out(sg, b, tn2, me, None{}, ds2)
      lam.out(me, ds, q, a, slim(ds2, me, a, term.out(sg, b, tn2, me, None{}, ds2)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      +a = Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds))
      app.res(me, o, dead, ds, a, Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), call.soon(o, ds, me, a, term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds))), term.out(sg, x, tn, None{}, None{}, Nil{}))
    case Bk.Term.Tup{+q, +x, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      leaf.res(ds, me, Nv.Tup.out(q, a, b), tup.out(q, a, b, term.out(sg, x, tn, None{}, None{}, Nil{}), term.out(sg, y, tn, None{}, None{}, Nil{})))
    case Bk.Term.Prj{+h}:
      +ds2 = Nv.Prj.rest(Nv.Pend.some(ds))
      +a = Nv.Term.out(sg, h, tn, me, None{}, ds2)
      prj.out(me, ds, a, slim(ds2, me, a, term.out(sg, h, tn, me, None{}, ds2)))
    case Bk.Term.Mat{+k, +h, +m}:
      +ds1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      +dh = Nv.Mat.hit(o, ds1)
      +dm = Nv.Mat.miss(o, ds1)
      +a = Nv.Term.out(sg, h, tn, me, None{}, dh)
      +b = Nv.Term.out(sg, m, tn, me, None{}, dm)
      mat.out(me, ds, o, k, a, b, few(ds1, Nv.Mat.fields(h)), slim(dh, me, a, term.out(sg, h, tn, me, None{}, dh)), slim(dm, me, b, term.out(sg, m, tn, me, None{}, dm)))
    case Bk.Term.Efq{}:
      fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{}, {==})
    case Bk.Term.Lab{+k}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}), ret.out(Cd.Atom.lab{k}))
    case Bk.Term.Rfl{}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), ret.out(Cd.Atom.rfl{}))
    case Bk.Term.Rwt{+x, _, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      leaf.res(ds, me, Nv.Rwt.out(a, b), rwt.out(a, b, term.out(sg, x, tn, None{}, None{}, Nil{}), term.out(sg, y, tn, None{}, None{}, Nil{})))
    case Bk.Term.Typ{_}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), ret.out(Cd.Atom.opq{}))
    case Bk.Term.All{_, _, _}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), ret.out(Cd.Atom.opq{}))
    case Bk.Term.Sig{_, _, _}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), ret.out(Cd.Atom.opq{}))
    case Bk.Term.Enu{_}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), ret.out(Cd.Atom.opq{}))
    case Bk.Term.Eql{_, _, _}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), ret.out(Cd.Atom.opq{}))
# Defs
# ----

def out.code(o: Nv.Out, h: Out.slim(o)) -> By.Slim(Nv.Out.code(o)):
  match o:
    case Nv.Out{_, _, _, _, _}:
      (i, _) = h
      i

def Def.slim(d: Cd.Def) -> Data:
  match d:
    case Cd.Def.fun{_, _, c}:
      By.Slim(c)
    case Cd.Def.run{_, c}:
      By.Slim(c)

def def.of(g: Nv.Sig, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Def.slim(Nv.Def.code.of(g, sg, k, v)):
  match g:
    case Nv.Sig.fun{_}:
      +ds = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}
      +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds)
      out.code(o, slim(ds, Some{k}, o, term.out(sg, v, Nil{}, Some{k}, None{}, ds)))
    case Nv.Sig.run{}:
      +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{})
      out.code(o, slim(Nil{}, Some{k}, o, term.out(sg, v, Nil{}, Some{k}, None{}, Nil{})))
