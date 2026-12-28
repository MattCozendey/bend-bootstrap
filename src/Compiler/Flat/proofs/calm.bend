# flat: what the naive code of a term calls and captures
# ======================================================
#
# Each call is of a function of the book, with an argument, and a code captures at most
# three values (Good.Calm).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./plain.bend as Pl
import ./good.bend as G

def Me() -> Data:
  Maybe<&2, List<&2, Word(8n)>>

def Sigs() -> Data:
  G.Sigs

# a call that waits for more arguments is one of a function
def Spine.calm(p: Nv.Spine, +sg: Sigs()) -> Data:
  match p:
    case Nv.Spine.none{}:
      G.Ok(True{})
    case Nv.Spine.of{k, _, _}:
      G.Fun(k, sg)

def Out.calm(o: Nv.Out, +sg: Sigs()) -> Data:
  match o:
    case Nv.Out{_, c, r, a, p}:
      K.P2(G.Calm(c, sg), K.P2(G.Calm(r, sg), K.P2(G.Calm(a, sg), Spine.calm(p, sg))))

# Lists and environments
# ----------------------

def ops.code(ops: List<&2, Nv.Op>, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Ops.code(ops, c), sg):
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, rest}:
      ops.code(rest, Cd.Code.open{a, c}, sg, h)
    case Con{Nv.Op.con{+a, +b}, rest}:
      ops.code(rest, Cd.Code.con{a, b, c}, sg, h)
    case Con{Nv.Op.unpair{+a}, rest}:
      ops.code(rest, Cd.Code.unpair{a, c}, sg, h)

def enter(ds: List<&2, Nv.Pend>, me: Me(), -a: Cd.Atom, -p: Cd.Atom, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Code.enter(ds, me, a, p, c), sg):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{_, _} _:
      h

def ops.enter(+me: Me(), o: Nv.Ops, +ds: List<&2, Nv.Pend>, -p: Cd.Atom, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Ops.enter(me, o, ds, p, c), sg):
  match o:
    case Nv.Ops{ops, +a, _}:
      ops.code(ops, Nv.Code.enter(ds, me, a, p, c), sg, enter(ds, me, a, p, c, sg, h))

def trim(+me: Me(), +a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, -p: Cd.Atom, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Code.trim(me, a, b, e, n, ds, p, c), sg):
  ops.enter(me, Nv.Ops.trim(a, b, e, n, Nil{}), ds, p, c, sg, h)

def wait.of(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, -f: Cd.Code, -c: Cd.Code, -sg: Sigs(), hf: G.Calm(f, sg), hc: G.Calm(c, sg)) -> G.Calm(Nv.Code.wait.of(o, a, b, f, c), sg):
  match o:
    case Nv.Ops{ops, +x, +n}:
      ops.code(ops, Cd.Code.push{f, [x], Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)}, sg, ({==}, (hf, trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c, sg, hc))))

def wait(+a: List<&2, Bool>, +b: List<&2, Bool>, -f: Cd.Code, -c: Cd.Code, -sg: Sigs(), hf: G.Calm(f, sg), hc: G.Calm(c, sg)) -> G.Calm(Nv.Code.wait(a, b, f, c), sg):
  wait.of(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c, sg, hf, hc)

def then(-f: Cd.Code, -c: Cd.Code, -sg: Sigs(), hf: G.Calm(f, sg), hc: G.Calm(c, sg)) -> G.Calm(Nv.Code.then(f, c), sg):
  ({==}, (hf, hc))

# Terms that take no argument
# ---------------------------

def leaf.of(o: Nv.Ops, -t: Bool, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Pend.leaf.of(o, t, c), sg):
  match o:
    case Nv.Ops{ops, +p, _}:
      ops.code(ops, Cd.Code.push{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [p], Cd.Code.cut{[Nv.Atom.e()], c}}, sg, ({==}, ({==}, h)))

def leaf(ds: List<&2, Nv.Pend>, me: Me(), -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Pend.leaf(ds, me, c), sg):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{+d, +rest} _:
      leaf.of(Nv.Pend.args.ops(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}), Nv.Pend.is_raw(Con{d, rest}), c, sg, h)

def value(-s: List<&2, Bool>, -c: Cd.Code, -sg: Sigs(), +h: G.Calm(c, sg)) -> Out.calm(Nv.Out.value(s, c), sg):
  (h, (h, ({==}, {==})))

def run(-s: List<&2, Bool>, -c: Cd.Code, -sg: Sigs(), +h: G.Calm(c, sg)) -> Out.calm(Nv.Out.run(s, c), sg):
  (h, (({==}, (h, {==})), ({==}, {==})))

def leaf.with(+ds: List<&2, Nv.Pend>, +me: Me(), o: Nv.Out, -sg: Sigs(), h: Out.calm(o, sg)) -> Out.calm(Nv.Out.leaf.with(ds, me, o), sg):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (i, _) = h
      value(s, Nv.Pend.leaf(ds, me, c), sg, leaf(ds, me, c, sg, i))

def out.leaf(ds: List<&2, Nv.Pend>, me: Me(), o: Nv.Out, -sg: Sigs(), h: Out.calm(o, sg)) -> Out.calm(Nv.Out.leaf(ds, me, o), sg):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{+k}:
      leaf.with(Nil{}, Some{k}, o, sg, h)
    case Con{+d, +rest} +me0:
      leaf.with(Con{d, rest}, me0, o, sg, h)

# Functions
# ---------

def fun.out(ds: List<&2, Nv.Pend>, me: Me(), -dead: Bool, -s: List<&2, Bool>, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> Out.calm(Nv.Fun.out(ds, me, dead, s, c), sg):
  match ds me:
    case Nil{} None{}:
      value(s, Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, sg, ({==}, (h, {==})))
    case Nil{} Some{+k}:
      value(s, Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{k, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}, sg, (h, {==}))
    case Con{_, _} _:
      value(s, c, sg, h)

def lam.data(q: Bk.Quan, -x: Cd.Atom, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Lam.data(q, x, c), sg):
  match q:
    case Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def lam.bind(+me: Me(), +q: Bk.Quan, +s: List<&2, Bool>, +x: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, -p: Cd.Atom, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Lam.bind(me, q, s, x, n, ds, p, c), sg):
  +o = Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{})
  lam.data(q, x, Nv.Ops.enter(me, o, ds, p, c), sg, ops.enter(me, o, ds, p, c, sg, h))

def expect(dead: Bool, -a: Cd.Atom, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Code.expect(dead, a, c), sg):
  match dead:
    case True{}:
      (h, {==})
    case False{}:
      ({==}, h)

def lam.code(+me: Me(), +q: Bk.Quan, ds: List<&2, Nv.Pend>, +s: List<&2, Bool>, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Lam.code(me, q, ds, s, c), sg):
  match ds:
    case Con{Nv.Pend.arg{_}, +rest}:
      expect(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n}, Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)}, sg, lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c, sg, h))
    case Con{Nv.Pend.two{+t}, +rest}:
      lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c, sg, h)
    case Con{Nv.Pend.field{_}, +rest}:
      lam.bind(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c, sg, h)
    case Con{Nv.Pend.fields{_, _}, _}:
      {==}
    case Nil{}:
      {==}

def lam.out(+me: Me(), +ds: List<&2, Nv.Pend>, +q: Bk.Quan, b: Nv.Out, -sg: Sigs(), h: Out.calm(b, sg)) -> Out.calm(Nv.Lam.out(me, ds, q, b), sg):
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      (i, _) = h
      fun.out(ds, me, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me, q, Nv.Pend.some(ds), s, c), sg, lam.code(me, q, Nv.Pend.some(ds), s, c, sg, i))

def prj.code(ds: List<&2, Nv.Pend>, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Prj.code(ds, c), sg):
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

def prj.out(+me: Me(), +ds: List<&2, Nv.Pend>, b: Nv.Out, -sg: Sigs(), h: Out.calm(b, sg)) -> Out.calm(Nv.Prj.out(me, ds, b), sg):
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      (i, _) = h
      fun.out(ds, me, False{}, s, Nv.Prj.code(Nv.Pend.some(ds), c), sg, prj.code(Nv.Pend.some(ds), c, sg, i))

# Matches
# -------

def case.code(+me: Me(), o: Nv.Ops, +s: List<&2, Bool>, +s2: List<&2, Bool>, +ds: List<&2, Nv.Pend>, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Mat.case.code(me, o, s, s2, ds, c), sg):
  match o:
    case Nv.Ops{ops, +p, +n}:
      ops.code(ops, Nv.Code.trim(me, s, s2, Nv.Atom.e(), n, ds, p, c), sg, trim(me, s, s2, Nv.Atom.e(), n, ds, p, c, sg, h))

def mat.code(+me: Me(), o: Nv.Mode, -k: List<&2, Word(8n)>, +ds: List<&2, Nv.Pend>, +sh: List<&2, Bool>, -ch: Cd.Code, +sm: List<&2, Bool>, -cm: Cd.Code, -sg: Sigs(), h: G.Calm(ch, sg), m: G.Calm(cm, sg)) ->
  G.Calm(Nv.Mat.code(me, o, k, ds, sh, ch, sm, cm), sg):
  match o:
    case Nv.Mode.one{}:
      ({==}, (trim(me, sh, sm, Nv.Atom.e(), 7n, Nv.Mat.hit(Nv.Mode.one{}, ds), Cd.Atom.loc{6n}, ch, sg, h), trim(me, sm, sh, Nv.Atom.e(), 7n, Nv.Mat.miss(Nv.Mode.one{}, ds), Nv.Atom.p(), cm, sg, m)))
    case Nv.Mode.two{}:
      (trim(me, sh, sm, Nv.Atom.e(), 9n, Nv.Mat.hit(Nv.Mode.two{}, ds), Cd.Atom.loc{8n}, ch, sg, h), trim(me, sm, sh, Nv.Atom.e(), 11n, Nv.Mat.miss(Nv.Mode.two{}, ds), Cd.Atom.loc{10n}, cm, sg, m))
    case Nv.Mode.case{+n}:
      (case.code(me, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, Nv.Mat.hit(Nv.Mode.case{n}, ds), ch, sg, h), trim(me, sm, sh, Nv.Atom.e(), 5n, Nv.Mat.miss(Nv.Mode.case{n}, ds), Nv.Atom.p(), cm, sg, m))
    case Nv.Mode.unit{}:
      enter(Nv.Mat.hit(Nv.Mode.unit{}, ds), me, Nv.Atom.e(), Nv.Atom.p(), ch, sg, h)
    case Nv.Mode.none{}:
      {==}

def mat.out(+me: Me(), +ds: List<&2, Nv.Pend>, +o: Nv.Mode, -k: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out, -sg: Sigs(), h: Out.calm(a, sg), m: Out.calm(b, sg)) -> Out.calm(Nv.Mat.out(me, ds, o, k, a, b), sg):
  match a b:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (i, _) = h
      (j, _) = m
      fun.out(ds, me, False{}, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm), sg, mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm, sg, i, j))

# Applications
# ------------

def arg.enter(+me: Me(), o: Nv.Ops, -dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, -x: Cd.Atom, +ds: List<&2, Nv.Pend>, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Call.arg.enter(me, o, dead, s, v, x, ds, c), sg):
  match o:
    case Nv.Ops{ops, +p, +n}:
      ops.code(ops, Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c)}}, sg, trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c, sg, h))

def arg.found(+me: Me(), o: Nv.Ops, -dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Call.arg.found(me, o, dead, s, v, t, ds, c), sg):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      arg.enter(me, Nv.Pend.args.ops(ds, Nv.Atom.p(), n, ops), dead, s, v, x, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, c, sg, h)

def arg.code(+me: Me(), v: Maybe<&2, Nat>, -dead: Bool, +s: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> G.Calm(Nv.Call.arg.code(me, v, dead, s, t, ds, c), sg):
  match v:
    case Some{+i}:
      arg.found(me, Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), dead, s, Nv.Mask.one(i), t, ds, c, sg, h)
    case None{}:
      arg.found(me, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, s, Nil{}, t, ds, c, sg, h)

def arg.out(ds: List<&2, Nv.Pend>, me: Me(), -s: List<&2, Bool>, -c: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg)) -> Out.calm(Nv.Call.arg.out(ds, me, s, c), sg):
  match ds me:
    case Nil{} None{}:
      run(s, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.nil{}, Cd.Atom.nil{}], c}, sg, h)
    case Nil{} Some{_}:
      value(s, c, sg, h)
    case Con{_, _} _:
      value(s, c, sg, h)

def some(a: Nat, -b: Nat) -> G.Ok(Nat.is_lt(0n, Nat.add(a, 2n+b))):
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

# a call has the arguments ds and as, of which there is one
def spine.call(ds: List<&2, Bool>, -l: Cd.Atom, +n: Nat, -k: List<&2, Word(8n)>, +as: List<&2, Cd.Atom>, -sg: Sigs(), x: G.Ok(Nat.is_lt(0n, Nat.add(List.length(&2, Bool, ds), List.length(&2, Cd.Atom, as)))), h: G.Fun(k, sg)) ->
  G.Calm(Nv.Spine.call(ds, l, n, k, as), sg):
  match ds:
    case Nil{}:
      (x, h)
    case Con{+d, +rest}:
      spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, k, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}, sg, some(List.length(&2, Bool, rest), List.length(&2, Cd.Atom, as)), h)

def spine.args(ds: List<&2, Bool>, +sf: List<&2, Bool>, -a: Cd.Code, +sx: List<&2, Bool>, -x: Cd.Code, -sg: Sigs(), h: G.Calm(a, sg), g: G.Calm(x, sg)) -> G.Calm(Nv.Spine.args(ds, sf, a, sx, x), sg):
  match ds:
    case Nil{}:
      ({==}, ({==}, g))
    case Con{_, _}:
      wait(sx, sf, Nv.Code.then(Nv.Spine.next(), x), a, sg, then(Nv.Spine.next(), x, sg, {==}, g), h)

def spine.run(ds: List<&2, Bool>, -k: List<&2, Word(8n)>, +d: Bool, -a: Cd.Code, -x: Cd.Code, -sg: Sigs(), +f: G.Fun(k, sg), h: G.Calm(a, sg), g: G.Calm(x, sg)) -> G.Calm(Nv.Spine.run(ds, k, d, a, x), sg):
  match ds:
    case Nil{}:
      ({==}, (({==}, f), g))
    case Con{+e, +rest}:
      ({==}, (spine.call(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}, sg, {==}, f), h))

def spine.out(+ds: List<&2, Bool>, -k: List<&2, Word(8n)>, -r: Nat, +d: Bool, -s: List<&2, Bool>, -a: Cd.Code, -x: Cd.Code, -sg: Sigs(), +f: G.Fun(k, sg), +h: G.Calm(a, sg), g: G.Calm(x, sg)) ->
  Out.calm(Nv.Spine.out(ds, k, r, d, s, a, x), sg):
  +y = spine.run(ds, k, d, a, x, sg, f, h, g)
  (y, (({==}, (y, {==})), (h, f)))

def app.run(+dead: Bool, +sf: List<&2, Bool>, -cf: Cd.Code, +sx: List<&2, Bool>, -x: Cd.Code, -sg: Sigs(), f: G.Calm(cf, sg), g: G.Calm(x, sg)) ->
  Out.calm(Nv.Out.run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf)), sg):
  run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf), sg,
    wait(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf, sg, then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x, sg, {==}, g), f))

def run.out(+dead: Bool, p: Nv.Spine, +sf: List<&2, Bool>, -cf: Cd.Code, -af: Cd.Code, +sx: List<&2, Bool>, -x: Cd.Code, -sg: Sigs(), i: Spine.calm(p, sg), f: G.Calm(cf, sg), a: G.Calm(af, sg), +g: G.Calm(x, sg)) ->
  Out.calm(Nv.Call.run.out(dead, p, sf, cf, af, sx, x), sg):
  match p:
    case Nv.Spine.of{+k, +ds, 1n+r}:
      spine.out(ds, k, r, dead, Nv.Mask.or(sf, sx), Nv.Spine.args(ds, sf, af, sx, x), x, sg, i, spine.args(ds, sf, af, sx, x, sg, a, g), g)
    case Nv.Spine.of{_, _, 0n}:
      app.run(dead, sf, cf, sx, x, sg, f, g)
    case Nv.Spine.none{}:
      app.run(dead, sf, cf, sx, x, sg, f, g)

def pick(raw: Bool, -c: Cd.Code, -r: Cd.Code, -sg: Sigs(), h: G.Calm(c, sg), g: G.Calm(r, sg)) -> G.Calm(Nv.Code.pick(raw, c, r), sg):
  match raw:
    case True{}:
      g
    case False{}:
      h

def app.out(+me: Me(), o: Nv.Call, +dead: Bool, +ds: List<&2, Nv.Pend>, f: Nv.Out, x: Nv.Out, -sg: Sigs(), h: Out.calm(f, sg), g: Out.calm(x, sg)) -> Out.calm(Nv.App.out(me, o, dead, ds, f, x), sg):
  match o f x:
    case Nv.Call.arg{+v, +t} Nv.Out{+s, +c, _, _, _} _:
      (i, _) = h
      arg.out(ds, me, Nv.Call.arg.needs(v, s), Nv.Call.arg.code(me, v, dead, s, t, ds, c), sg, arg.code(me, v, dead, s, t, ds, c, sg, i))
    case Nv.Call.run{} Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      (i, h2) = h
      (_, h3) = h2
      (a, j) = h3
      (l, g2) = g
      (m, _) = g2
      +y = Nv.Code.pick(dead, cx, rx)
      out.leaf(ds, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, y), sg, run.out(dead, p, sf, cf, af, sx, y, sg, j, i, a, pick(dead, cx, rx, sg, l, m)))

# Other terms
# -----------

def var.out(-i: Nat, t: Maybe<&2, Bool>, -sg: Sigs()) -> Out.calm(Nv.Var.out(i, t), sg):
  match t:
    case Some{False{}}:
      ({==}, ({==}, ({==}, {==})))
    case Some{True{}}:
      ({==}, ({==}, ({==}, {==})))
    case None{}:
      ({==}, ({==}, ({==}, {==})))

def ref.out(+any: Bool, +k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>, +sg: Nm.Trie<Nv.Sig>, +e: {Nm.Trie.get(Nv.Sig, k, sg) == g : Maybe<&2, Nv.Sig>}) -> Out.calm(Nv.Ref.out(k, g), G.Sigs{any, sg}):
  match g:
    case Some{Nv.Sig.fun{+n}}:
      ({==}, ({==}, ({==}, %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Some{Nv.Sig.fun{n}}, e) : G.Ok(Bool.or(any, Pl.Sig.is_fun(_))); G.or.r(any, True{}, {==}))))
    case Some{Nv.Sig.run{}}:
      run(Nil{}, Cd.Code.jump{k}, G.Sigs{any, sg}, %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Some{Nv.Sig.run{}}, e) : G.Ok(Bool.or(any, Pl.Sig.is_run(_))); G.or.r(any, True{}, {==}))
    case None{}:
      run(Nil{}, Cd.Code.stuck{}, G.Sigs{any, sg}, {==})

def ann.out(x: Nv.Out, -sg: Sigs(), h: Out.calm(x, sg)) -> Out.calm(Nv.Ann.out(x), sg):
  match x:
    case Nv.Out{+s, +c, _, _, _}:
      (i, _) = h
      run(s, c, sg, i)

# a frame that binds the value it waited for
def let.code(+q: Bk.Quan, +sf: List<&2, Bool>, -cf: Cd.Code, +sv: List<&2, Bool>, -cv: Cd.Code, -sg: Sigs(), f: G.Calm(cf, sg), v: G.Calm(cv, sg)) ->
  G.Calm(Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv), sg):
  wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv, sg, lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, sg, f), v)

def let.dead(has: Bool, +sf: List<&2, Bool>, -cf: Cd.Code, +sv: List<&2, Bool>, -rv: Cd.Code, -sg: Sigs(), f: G.Calm(cf, sg), v: G.Calm(rv, sg)) -> Out.calm(Nv.Let.dead(has, sf, cf, sv, rv), sg):
  match has:
    case True{}:
      run(Nv.Mask.or(Nv.Mask.tail(sf), sv), Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), rv), sg, let.code(Bk.Quan.Q0{}, sf, cf, sv, rv, sg, f, v))
    case False{}:
      run(Nv.Mask.tail(sf), cf, sg, f)

def let.live(+q: Bk.Quan, +sf: List<&2, Bool>, -cf: Cd.Code, +sv: List<&2, Bool>, -cv: Cd.Code, -sg: Sigs(), f: G.Calm(cf, sg), v: G.Calm(cv, sg)) -> Out.calm(Nv.Let.live(q, sf, cf, sv, cv), sg):
  run(Nv.Mask.or(Nv.Mask.tail(sf), sv), Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv), sg, let.code(q, sf, cf, sv, cv, sg, f, v))

def let.out(q: Bk.Quan, v: Nv.Out, f: Nv.Out, -sg: Sigs(), h: Out.calm(v, sg), g: Out.calm(f, sg)) -> Out.calm(Nv.Let.out(q, v, f), sg):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (_, h2) = h
      (i, _) = h2
      (j, _) = g
      let.dead(Nv.Mask.head(sf), sf, cf, sv, rv, sg, j, i)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (i, _) = h
      (j, _) = g
      let.live(Bk.Quan.Q1{}, sf, cf, sv, cv, sg, j, i)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (i, _) = h
      (j, _) = g
      let.live(Bk.Quan.Q2{}, sf, cf, sv, cv, sg, j, i)

def tup.of(v: Maybe<&2, Cd.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, -ca: Cd.Code, -ra: Cd.Code, +sb: List<&2, Bool>, -cb: Cd.Code, -rb: Cd.Code, -sg: Sigs(), h: G.Calm(ca, sg), +i: G.Calm(ra, sg), j: G.Calm(cb, sg), l: G.Calm(rb, sg)) ->
  Out.calm(Nv.Tup.out.of(v, q, sa, ca, ra, sb, cb, rb), sg):
  match v:
    case Some{+x}:
      value(Nil{}, Cd.Code.lit{x}, sg, {==})
    case None{}:
      (wait(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), cb), Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra), sg, then(Cd.Code.pair_b(q), cb, sg, {==}, j), pick(Cd.Quan.is_dead(q), ca, ra, sg, h, i)),
        (wait(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), rb), ra, sg, then(Cd.Code.pair_b(q), rb, sg, {==}, l), i), ({==}, {==})))

def tup.out(+q: Bk.Quan, a: Nv.Out, b: Nv.Out, -sg: Sigs(), h: Out.calm(a, sg), g: Out.calm(b, sg)) -> Out.calm(Nv.Tup.out(q, a, b), sg):
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      (i, h2) = h
      (j, _) = h2
      (l, g2) = g
      (m, _) = g2
      tup.of(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, sg, i, j, l, m)

def rwt.out(a: Nv.Out, b: Nv.Out, -sg: Sigs(), h: Out.calm(a, sg), g: Out.calm(b, sg)) -> Out.calm(Nv.Rwt.out(a, b), sg):
  match a b:
    case Nv.Out{+se, +ce, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (i, _) = h
      (j, _) = g
      run(Nv.Mask.or(se, sf), Nv.Code.wait(sf, se, Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], cf}}, ce), sg, wait(sf, se, Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], cf}}, ce, sg, j, i))

def min.out(a: Nv.Out, b: Nv.Out, -sg: Sigs(), h: Out.calm(a, sg), g: Out.calm(b, sg)) -> Out.calm(Nv.Min.out(a, b), sg):
  match a b:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      (i, _) = h
      (j, _) = g
      +w = {Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
      run(Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, Nv.Code.then(w, cb), ca), sg, wait(sb, sa, Nv.Code.then(w, cb), ca, sg, then(w, cb, sg, {==}, j), i))

# Terms
# -----

def term.out(+any: Bool, +sg: Nm.Trie<Nv.Sig>, t: Bk.Term, +tn: List<&2, Bool>, +me: Me(), +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>) -> Out.calm(Nv.Term.out(sg, t, tn, me, hd, ds), G.Sigs{any, sg}):
  match t:
    case Bk.Term.Var{+i}:
      +g = List.get(&2, Bool, tn, i)
      out.leaf(ds, me, Nv.Var.out(i, g), G.Sigs{any, sg}, var.out(i, g, G.Sigs{any, sg}))
    case Bk.Term.Ref{+k}:
      +g = Nm.Trie.get(Nv.Sig, k, sg)
      out.leaf(ds, me, Nv.Ref.out(k, g), G.Sigs{any, sg}, ref.out(any, k, g, sg, {==}))
    case Bk.Term.Ann{+x, _}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      out.leaf(ds, me, Nv.Ann.out(a), G.Sigs{any, sg}, ann.out(a, G.Sigs{any, sg}, term.out(any, sg, x, tn, None{}, None{}, Nil{})))
    case Bk.Term.Let{+q, +v, +f}:
      +a = Nv.Term.out(sg, v, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})
      out.leaf(ds, me, Nv.Let.out(q, a, b), G.Sigs{any, sg}, let.out(q, a, b, G.Sigs{any, sg}, term.out(any, sg, v, tn, None{}, None{}, Nil{}), term.out(any, sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})))
    case Bk.Term.Min{+x, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      out.leaf(ds, me, Nv.Min.out(a, b), G.Sigs{any, sg}, min.out(a, b, G.Sigs{any, sg}, term.out(any, sg, x, tn, None{}, None{}, Nil{}), term.out(any, sg, y, tn, None{}, None{}, Nil{})))
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(ds)
      +tn2 = {Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn} : List<&2, Bool>}
      lam.out(me, ds, q, Nv.Term.out(sg, b, tn2, me, None{}, Nv.Lam.rest(ds1)), G.Sigs{any, sg}, term.out(any, sg, b, tn2, me, None{}, Nv.Lam.rest(ds1)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      app.out(me, o, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), G.Sigs{any, sg},
        term.out(any, sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), term.out(any, sg, x, tn, None{}, None{}, Nil{}))
    case Bk.Term.Tup{+q, +x, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      out.leaf(ds, me, Nv.Tup.out(q, a, b), G.Sigs{any, sg}, tup.out(q, a, b, G.Sigs{any, sg}, term.out(any, sg, x, tn, None{}, None{}, Nil{}), term.out(any, sg, y, tn, None{}, None{}, Nil{})))
    case Bk.Term.Prj{+h}:
      +ds2 = Nv.Prj.rest(Nv.Pend.some(ds))
      prj.out(me, ds, Nv.Term.out(sg, h, tn, me, None{}, ds2), G.Sigs{any, sg}, term.out(any, sg, h, tn, me, None{}, ds2))
    case Bk.Term.Mat{+k, +h, +m}:
      +ds1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      mat.out(me, ds, o, k, Nv.Term.out(sg, h, tn, me, None{}, Nv.Mat.hit(o, ds1)), Nv.Term.out(sg, m, tn, me, None{}, Nv.Mat.miss(o, ds1)), G.Sigs{any, sg},
        term.out(any, sg, h, tn, me, None{}, Nv.Mat.hit(o, ds1)), term.out(any, sg, m, tn, me, None{}, Nv.Mat.miss(o, ds1)))
    case Bk.Term.Efq{}:
      fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{}, G.Sigs{any, sg}, {==})
    case Bk.Term.Lab{+k}:
      out.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}), G.Sigs{any, sg}, value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}, G.Sigs{any, sg}, {==}))
    case Bk.Term.Rfl{}:
      out.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), G.Sigs{any, sg}, value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}, G.Sigs{any, sg}, {==}))
    case Bk.Term.Rwt{+x, _, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      out.leaf(ds, me, Nv.Rwt.out(a, b), G.Sigs{any, sg}, rwt.out(a, b, G.Sigs{any, sg}, term.out(any, sg, x, tn, None{}, None{}, Nil{}), term.out(any, sg, y, tn, None{}, None{}, Nil{})))
    case Bk.Term.Typ{_}:
      out.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), G.Sigs{any, sg}, value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, G.Sigs{any, sg}, {==}))
    case Bk.Term.All{_, _, _}:
      out.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), G.Sigs{any, sg}, value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, G.Sigs{any, sg}, {==}))
    case Bk.Term.Sig{_, _, _}:
      out.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), G.Sigs{any, sg}, value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, G.Sigs{any, sg}, {==}))
    case Bk.Term.Enu{_}:
      out.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), G.Sigs{any, sg}, value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, G.Sigs{any, sg}, {==}))
    case Bk.Term.Eql{_, _, _}:
      out.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), G.Sigs{any, sg}, value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}, G.Sigs{any, sg}, {==}))

# Defs
# ----

def out.code(o: Nv.Out, -sg: Sigs(), h: Out.calm(o, sg)) -> G.Calm(Nv.Out.code(o), sg):
  match o:
    case Nv.Out{_, _, _, _, _}:
      (i, _) = h
      i

def Def.calm(d: Cd.Def, +sg: Sigs()) -> Data:
  match d:
    case Cd.Def.fun{_, _, c}:
      G.Calm(c, sg)
    case Cd.Def.run{_, c}:
      G.Calm(c, sg)

def def.of(+any: Bool, g: Nv.Sig, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Def.calm(Nv.Def.code.of(g, sg, k, v), G.Sigs{any, sg}):
  match g:
    case Nv.Sig.fun{_}:
      out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]), G.Sigs{any, sg}, term.out(any, sg, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]))
    case Nv.Sig.run{}:
      out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}), G.Sigs{any, sg}, term.out(any, sg, v, Nil{}, Some{k}, None{}, Nil{}))
