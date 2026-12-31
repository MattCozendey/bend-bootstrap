# flat: the first push of a code
# ==============================
#
# In the naive code, the frame of a call waits for the list of its arguments. The code after its push then pushes a second
# frame, and one more (Dbl). So where a code pushes its first frame, either the code after it gives a term, or it has two
# more pushes to do (First). And the optimizer reads right from a frame whether it waits for a
# list (Waits). FACT def.ok, start.ok: this
# holds of each code in the code of a def, and in the one that starts a program.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Build/impl.bend as Bd
import ../../Drive/impl.bend as Dr
import ./specs.bend as Ps
import ./run_codes.bend as C
import ./run_apps.bend as Ap
import ./whole_kinds.bend as Wk

def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, {_ => B : @-x: A -> Data}>

def No(-b: Bool) -> Data:
  {b == False{} : Bool}

def Yes(-b: Bool) -> Data:
  {b == True{} : Bool}

def If(b: Bool, A: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      Unit

# The tests
# ---------

# the code comes to a push, with no branch before it
def Lead(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.push{_, _, _}:
      True{}
    case Cd.Code.con{_, _, d}:
      Lead(d)
    case Cd.Code.open{_, d}:
      Lead(d)
    case Cd.Code.unpair{_, d}:
      Lead(d)
    case Cd.Code.cut{_, d}:
      Lead(d)
    case _:
      False{}

# and to a second one
def Dbl(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.push{_, _, d}:
      Lead(d)
    case Cd.Code.con{_, _, d}:
      Dbl(d)
    case Cd.Code.open{_, d}:
      Dbl(d)
    case Cd.Code.unpair{_, d}:
      Dbl(d)
    case Cd.Code.cut{_, d}:
      Dbl(d)
    case _:
      False{}

# after the first push of c, two more come when the frame waits for a list
def First(c: Cd.Code) -> Data:
  match c:
    case Cd.Code.push{_, _, +d}:
      If(Ps.Code.gives(d), Yes(Dbl(d)))
    case Cd.Code.con{_, _, d}:
      First(d)
    case Cd.Code.open{_, d}:
      First(d)
    case Cd.Code.unpair{_, d}:
      First(d)
    case Cd.Code.cut{_, d}:
      First(d)
    case Cd.Code.tup{_, _, _, d}:
      First(d)
    case Cd.Code.clo{_, _, _, d}:
      First(d)
    case Cd.Code.exp{_, _, d}:
      First(d)
    case Cd.Code.pap{_, _, _, d}:
      First(d)
    case Cd.Code.split{_, _, d}:
      First(d)
    case Cd.Code.data{_, d}:
      First(d)
    case Cd.Code.rfl{_, d}:
      First(d)
    case Cd.Code.mat{_, _, h, m}:
      P2(First(h), First(m))
    case Cd.Code.case{_, _, _, h, m}:
      P2(First(h), First(m))
    case Cd.Code.more{_, h, m}:
      P2(First(h), First(m))
    case _:
      Unit

# a frame of the code f, with the values as, waits for a list just when the code d after its push gives one
def Waits(+f: Cd.Code, +as: List<&2, Cd.Atom>, +d: Cd.Code) -> Data:
  {Dr.List.waits(f, List.length(&2, Cd.Atom, as)) == Ps.Code.gives(d) : Bool}

# all codes in c
def Ok(c: Cd.Code) -> Data:
  match c:
    case Cd.Code.push{+f, +as, +d}:
      P2(P2(Waits(f, as, d), First(f)), P2(Ok(f), Ok(d)))
    case Cd.Code.con{_, _, d}:
      Ok(d)
    case Cd.Code.open{_, d}:
      Ok(d)
    case Cd.Code.unpair{_, d}:
      Ok(d)
    case Cd.Code.cut{_, d}:
      Ok(d)
    case Cd.Code.tup{_, _, _, d}:
      Ok(d)
    case Cd.Code.clo{_, f, _, d}:
      P2(Ok(f), Ok(d))
    case Cd.Code.exp{f, _, d}:
      P2(Ok(f), Ok(d))
    case Cd.Code.pap{_, _, _, d}:
      Ok(d)
    case Cd.Code.split{_, _, d}:
      Ok(d)
    case Cd.Code.data{_, d}:
      Ok(d)
    case Cd.Code.rfl{_, d}:
      Ok(d)
    case Cd.Code.mat{_, _, h, m}:
      P2(Ok(h), Ok(m))
    case Cd.Code.case{_, _, _, h, m}:
      P2(Ok(h), Ok(m))
    case Cd.Code.more{_, h, m}:
      P2(Ok(h), Ok(m))
    case _:
      Unit

# both, of the code of a term
def Both(+c: Cd.Code) -> Data:
  P2(First(c), Ok(c))

def Good(+c: Cd.Code) -> Data:
  P2(No(Ps.Code.gives(c)), Both(c))

# the code of the arguments of a call that has some
def Args(p: Nv.Spine, +a: Cd.Code) -> Data:
  match p:
    case Nv.Spine.none{}:
      Unit
    case Nv.Spine.of{_, Nil{}, _}:
      Unit
    case Nv.Spine.of{_, Con{_, _}, _}:
      P2(P2(Yes(Lead(a)), Yes(Ps.Code.gives(a))), Ok(a))

def OutG(o: Nv.Out) -> Data:
  match o:
    case Nv.Out{_, +c, +r, +a, p}:
      P2(Good(c), P2(Good(r), Args(p, a)))

def if.no(b: Bool, -A: Data, e: No(b)) -> If(b, A):
  match b:
    case False{}:
      Unit{}
    case True{}:
      Kt.ff(A, Equal.sym(Bool, True{}, False{}, e))

def if.yes(b: Bool, -A: Data, h: A) -> If(b, A):
  match b:
    case False{}:
      Unit{}
    case True{}:
      h

# Lists of values
# ---------------

def ops.both(ops: List<&2, Nv.Op>, +c: Cd.Code, h: Both(c)) -> Both(Nv.Ops.code(ops, c)):
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, +rest}:
      ops.both(rest, Cd.Code.open{a, c}, h)
    case Con{Nv.Op.con{+a, +b}, +rest}:
      ops.both(rest, Cd.Code.con{a, b, c}, h)
    case Con{Nv.Op.unpair{+a}, +rest}:
      ops.both(rest, Cd.Code.unpair{a, c}, h)

def ops.ok(ops: List<&2, Nv.Op>, +c: Cd.Code, h: Ok(c)) -> Ok(Nv.Ops.code(ops, c)):
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, +rest}:
      ops.ok(rest, Cd.Code.open{a, c}, h)
    case Con{Nv.Op.con{+a, +b}, +rest}:
      ops.ok(rest, Cd.Code.con{a, b, c}, h)
    case Con{Nv.Op.unpair{+a}, +rest}:
      ops.ok(rest, Cd.Code.unpair{a, c}, h)

def ops.lead(ops: List<&2, Nv.Op>, +c: Cd.Code, h: Yes(Lead(c))) -> Yes(Lead(Nv.Ops.code(ops, c))):
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, +rest}:
      ops.lead(rest, Cd.Code.open{a, c}, h)
    case Con{Nv.Op.con{+a, +b}, +rest}:
      ops.lead(rest, Cd.Code.con{a, b, c}, h)
    case Con{Nv.Op.unpair{+a}, +rest}:
      ops.lead(rest, Cd.Code.unpair{a, c}, h)

def ops.dbl(ops: List<&2, Nv.Op>, +c: Cd.Code, h: Yes(Dbl(c))) -> Yes(Dbl(Nv.Ops.code(ops, c))):
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, +rest}:
      ops.dbl(rest, Cd.Code.open{a, c}, h)
    case Con{Nv.Op.con{+a, +b}, +rest}:
      ops.dbl(rest, Cd.Code.con{a, b, c}, h)
    case Con{Nv.Op.unpair{+a}, +rest}:
      ops.dbl(rest, Cd.Code.unpair{a, c}, h)

def M() -> Data:
  Maybe<&2, List<&2, Word(8n)>>

def Bs() -> Data:
  List<&2, Bool>

def Ds() -> Data:
  List<&2, Nv.Pend>

def enter.both(ds: Ds(), me: M(), +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, h: Both(c)) -> Both(Nv.Code.enter(ds, me, a, p, c)):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{_, _} _:
      h

def enter.lead(ds: Ds(), me: M(), +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, h: Yes(Lead(c))) -> Yes(Lead(Nv.Code.enter(ds, me, a, p, c))):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{_, _} _:
      h

def enter.ok(ds: Ds(), me: M(), +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, h: Ok(c)) -> Ok(Nv.Code.enter(ds, me, a, p, c)):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{_, _} _:
      h

def with.both(+me: M(), o: Nv.Ops, +ds: Ds(), +p: Cd.Atom, +c: Cd.Code, h: Both(c)) -> Both(Nv.Ops.enter(me, o, ds, p, c)):
  match o:
    case Nv.Ops{+ops, +a, _}:
      ops.both(ops, Nv.Code.enter(ds, me, a, p, c), enter.both(ds, me, a, p, c, h))

def with.lead(+me: M(), o: Nv.Ops, +ds: Ds(), +p: Cd.Atom, +c: Cd.Code, h: Yes(Lead(c))) -> Yes(Lead(Nv.Ops.enter(me, o, ds, p, c))):
  match o:
    case Nv.Ops{+ops, +a, _}:
      ops.lead(ops, Nv.Code.enter(ds, me, a, p, c), enter.lead(ds, me, a, p, c, h))

def with.ok(+me: M(), o: Nv.Ops, +ds: Ds(), +p: Cd.Atom, +c: Cd.Code, h: Ok(c)) -> Ok(Nv.Ops.enter(me, o, ds, p, c)):
  match o:
    case Nv.Ops{+ops, +a, _}:
      ops.ok(ops, Nv.Code.enter(ds, me, a, p, c), enter.ok(ds, me, a, p, c, h))

def no.of(-a: Bool, +b: Bool, e: {a == b : Bool}, h: No(b)) -> No(a):
  Equal.trans(Bool, a, b, False{}, e, h)

def ops.good(+ops: List<&2, Nv.Op>, +c: Cd.Code, n: C.NoRet(c), h: Good(c)) -> Good(Nv.Ops.code(ops, c)):
  (g, b) = h
  (no.of(Ps.Code.gives(Nv.Ops.code(ops, c)), Ps.Code.gives(c), C.gives.ops(ops, c, n), g), ops.both(ops, c, b))

def enter.good(+me: M(), +o: Nv.Ops, +ds: Ds(), +p: Cd.Atom, +c: Cd.Code, h: Good(c)) -> Good(Nv.Ops.enter(me, o, ds, p, c)):
  (g, b) = h
  (no.of(Ps.Code.gives(Nv.Ops.enter(me, o, ds, p, c)), Ps.Code.gives(c), C.gives.ops.enter(me, o, ds, p, c), g), with.both(me, o, ds, p, c, b))

def into.good(+ds: Ds(), +me: M(), +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, h: Good(c)) -> Good(Nv.Code.enter(ds, me, a, p, c)):
  (g, b) = h
  (no.of(Ps.Code.gives(Nv.Code.enter(ds, me, a, p, c)), Ps.Code.gives(c), C.gives.enter(ds, me, a, p, c), g), enter.both(ds, me, a, p, c, b))

def trim.good(+me: M(), +a: Bs(), +b: Bs(), +e: Cd.Atom, +n: Nat, +ds: Ds(), +p: Cd.Atom, +c: Cd.Code, h: Good(c)) -> Good(Nv.Code.trim(me, a, b, e, n, ds, p, c)):
  enter.good(me, Nv.Ops.trim(a, b, e, n, Nil{}), ds, p, c, h)

# Frames
# ------

# a push of a frame that waits for a term
def both.no(-a: Bool, -b: Bool, h: No(a), k: No(b)) -> {a == b : Bool}:
  Equal.trans(Bool, a, False{}, b, h, Equal.sym(Bool, b, False{}, k))

def both.yes(-a: Bool, -b: Bool, h: Yes(a), k: Yes(b)) -> {a == b : Bool}:
  Equal.trans(Bool, a, True{}, b, h, Equal.sym(Bool, b, True{}, k))

# the frame of the code f, with n values, waits for a term
def Term(+f: Cd.Code, +n: Nat) -> Data:
  No(Dr.List.waits(f, n))

def push.good(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, w: Term(f, List.length(&2, Cd.Atom, as)), h: Good(f), k: Good(c)) -> Good(Cd.Code.push{f, as, c}):
  (gf, (ff, okf)) = h
  (+gc, (_, okc)) = k
  (gf, (if.no(Ps.Code.gives(c), Yes(Dbl(c)), gc), ((both.no(Dr.List.waits(f, List.length(&2, Cd.Atom, as)), Ps.Code.gives(c), w, gc), ff), (okf, okc))))

def wait.good.of(o: Nv.Ops, +a: Bs(), +b: Bs(), +f: Cd.Code, +c: Cd.Code, w: Term(f, 1n), h: Good(f), k: Good(c)) -> Good(Nv.Code.wait.of(o, a, b, f, c)):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      +d = {Cd.Code.push{f, [x], Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)} : Cd.Code}
      ops.good(ops, d, Unit{}, push.good(f, [x], Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c), w, h, trim.good(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c, k)))

def wait.good(+a: Bs(), +b: Bs(), +f: Cd.Code, +c: Cd.Code, w: Term(f, 1n), h: Good(f), k: Good(c)) -> Good(Nv.Code.wait(a, b, f, c)):
  wait.good.of(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c, w, h, k)

def then.good(+f: Cd.Code, +c: Cd.Code, w: Term(f, 1n), h: Good(f), k: Good(c)) -> Good(Nv.Code.then(f, c)):
  push.good(f, [Cd.Atom.loc{1n}], Cd.Code.cut{[Nv.Atom.e()], c}, w, h, k)

# Outs
# ----

def value.good(+s: Bs(), +c: Cd.Code, +h: Good(c)) -> OutG(Nv.Out.value(s, c)):
  (h, (h, Unit{}))

def thunk.good(+c: Cd.Code, h: Good(c)) -> Good(Cd.Code.exp{c, [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}):
  (_, (_, ok)) = h
  ({==}, (Unit{}, (ok, Unit{})))

def run.good(+s: Bs(), +c: Cd.Code, +h: Good(c)) -> OutG(Nv.Out.run(s, c)):
  (h, (thunk.good(c, h), Unit{}))

def leaf.of(o: Nv.Ops, +t: Bool, +c: Cd.Code, h: Good(c)) -> Good(Nv.Pend.leaf.of(o, t, c)):
  match o:
    case Nv.Ops{+ops, +p, _}:
      +f = {Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}} : Cd.Code}
      +d = {Cd.Code.push{f, [p], Cd.Code.cut{[Nv.Atom.e()], c}} : Cd.Code}
      ops.good(ops, d, Unit{}, push.good(f, [p], Cd.Code.cut{[Nv.Atom.e()], c}, {==}, ({==}, (Unit{}, Unit{})), h))

def leaf.good(ds: Ds(), me: M(), +c: Cd.Code, h: Good(c)) -> Good(Nv.Pend.leaf(ds, me, c)):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{+d, +rest} _:
      leaf.of(Nv.Pend.args.ops(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}), Nv.Pend.is_raw(Con{d, rest}), c, h)

def leaf.with(+ds: Ds(), +me: M(), o: Nv.Out, h: OutG(o)) -> OutG(Nv.Out.leaf.with(ds, me, o)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (k, _) = h
      value.good(s, Nv.Pend.leaf(ds, me, c), leaf.good(ds, me, c, k))

def leaf(ds: Ds(), me: M(), +o: Nv.Out, h: OutG(o)) -> OutG(Nv.Out.leaf(ds, me, o)):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{+k}:
      leaf.with(Nil{}, Some{k}, o, h)
    case Con{+d, +rest} +m:
      leaf.with(Con{d, rest}, m, o, h)

# Terms that take an argument
# ---------------------------

def fun(ds: Ds(), me: M(), +dead: Bool, +s: Bs(), +c: Cd.Code, +h: Good(c)) -> OutG(Nv.Fun.out(ds, me, dead, s, c)):
  match ds me:
    case Nil{} None{}:
      (_, (_, ok)) = h
      value.good(s, Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, ({==}, (Unit{}, (ok, Unit{}))))
    case Nil{} Some{+k}:
      (_, (f, ok)) = h
      value.good(s, Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{k, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}, ({==}, ((f, Unit{}), (ok, Unit{}))))
    case Con{_, _} _:
      value.good(s, c, h)

def data.good(q: Bk.Quan, +x: Cd.Atom, +c: Cd.Code, h: Good(c)) -> Good(Nv.Lam.data(q, x, c)):
  match q:
    case Bk.Quan.Q2{}:
      (_, b) = h
      ({==}, b)
    case Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q1{}:
      h

def bind.good(+me: M(), +q: Bk.Quan, +s: Bs(), +x: Cd.Atom, +n: Nat, +ds: Ds(), +p: Cd.Atom, +c: Cd.Code, h: Good(c)) -> Good(Nv.Lam.bind(me, q, s, x, n, ds, p, c)):
  data.good(q, x, Nv.Ops.enter(me, Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), ds, p, c), enter.good(me, Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}), ds, p, c, h))

def expect.both(dead: Bool, +a: Cd.Atom, +c: Cd.Code, h: Both(c)) -> Good(Nv.Code.expect(dead, a, c)):
  match dead:
    case True{}:
      (f, ok) = h
      ({==}, ((f, Unit{}), (ok, Unit{})))
    case False{}:
      (f, ok) = h
      ({==}, ((Unit{}, f), (Unit{}, ok)))

def snd(-A: Data, -B: Data, h: P2(A, B)) -> B:
  (_, b) = h
  b

def lam.code(+me: M(), +q: Bk.Quan, ds: Ds(), +s: Bs(), +c: Cd.Code, h: Good(c)) -> Good(Nv.Lam.code(me, q, ds, s, c)):
  match ds:
    case Con{Nv.Pend.arg{+t}, +rest}:
      +b = Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)
      expect.both(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n}, b}, snd(No(Ps.Code.gives(b)), Both(b), bind.good(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c, h)))
    case Con{Nv.Pend.two{+t}, +rest}:
      +b = Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c)
      ({==}, snd(No(Ps.Code.gives(b)), Both(b), bind.good(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c, h)))
    case Con{Nv.Pend.field{+t}, +rest}:
      bind.good(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c, h)
    case Con{Nv.Pend.fields{_, _}, _}:
      ({==}, (Unit{}, Unit{}))
    case Nil{}:
      ({==}, (Unit{}, Unit{}))

def lam(+me: M(), +ds: Ds(), +q: Bk.Quan, b: Nv.Out, h: OutG(b)) -> OutG(Nv.Lam.out(me, ds, q, b)):
  match b:
    case Nv.Out{+s, +c, _, _, _}:
      (k, _) = h
      fun(ds, me, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(me, q, Nv.Pend.some(ds), s, c), lam.code(me, q, Nv.Pend.some(ds), s, c, k))

def prj.code(ds: Ds(), +c: Cd.Code, h: Good(c)) -> Good(Nv.Prj.code(ds, c)):
  match ds:
    case Con{Nv.Pend.arg{_}, _}:
      expect.both(False{}, Cd.Atom.loc{3n}, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.loc{4n}, Nv.Atom.all()], c}, snd(No(Ps.Code.gives(c)), Both(c), h))
    case Con{Nv.Pend.two{_}, _}:
      ({==}, snd(No(Ps.Code.gives(c)), Both(c), h))
    case Con{Nv.Pend.fields{1n+_, _}, _}:
      h
    case Con{Nv.Pend.fields{0n, _}, _}:
      ({==}, (Unit{}, Unit{}))
    case Con{Nv.Pend.field{_}, _}:
      ({==}, (Unit{}, Unit{}))
    case Nil{}:
      ({==}, (Unit{}, Unit{}))

def prj(+me: M(), +ds: Ds(), o: Nv.Out, h: OutG(o)) -> OutG(Nv.Prj.out(me, ds, o)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (k, _) = h
      fun(ds, me, False{}, s, Nv.Prj.code(Nv.Pend.some(ds), c), prj.code(Nv.Pend.some(ds), c, k))

# Matches
# -------

def two(-A: Data, -B: Data, -E: Data, -F: Data, h: P2(A, B), k: P2(E, F)) -> P2(P2(A, E), P2(B, F)):
  (a, b) = h
  (c, d) = k
  ((a, c), (b, d))

def case.code(+me: M(), o: Nv.Ops, +s: Bs(), +s2: Bs(), +ds: Ds(), +c: Cd.Code, h: Good(c)) -> Both(Nv.Mat.case.code(me, o, s, s2, ds, c)):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      +d = Nv.Code.trim(me, s, s2, Nv.Atom.e(), n, ds, p, c)
      ops.both(ops, d, snd(No(Ps.Code.gives(d)), Both(d), trim.good(me, s, s2, Nv.Atom.e(), n, ds, p, c, h)))

def trim.both(+me: M(), +a: Bs(), +b: Bs(), +n: Nat, +ds: Ds(), +p: Cd.Atom, +c: Cd.Code, h: Good(c)) -> Both(Nv.Code.trim(me, a, b, Nv.Atom.e(), n, ds, p, c)):
  +d = Nv.Code.trim(me, a, b, Nv.Atom.e(), n, ds, p, c)
  snd(No(Ps.Code.gives(d)), Both(d), trim.good(me, a, b, Nv.Atom.e(), n, ds, p, c, h))

def mat.code(+me: M(), o: Nv.Mode, +k: List<&2, Word(8n)>, +ds: Ds(), +sh: Bs(), +ch: Cd.Code, +sm: Bs(), +cm: Cd.Code, h: Good(ch), m: Good(cm)) -> Good(Nv.Mat.code(me, o, k, ds, sh, ch, sm, cm)):
  match o:
    case Nv.Mode.one{}:
      +o1 = {Nv.Mode.one{} : Nv.Mode}
      +x = Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 7n, Nv.Mat.hit(o1, ds), Cd.Atom.loc{6n}, ch)
      +y = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 7n, Nv.Mat.miss(o1, ds), Nv.Atom.p(), cm)
      expect.both(False{}, Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n}, Cd.Code.mat{Cd.Atom.loc{5n}, k, x, y}},
        two(First(x), Ok(x), First(y), Ok(y), trim.both(me, sh, sm, 7n, Nv.Mat.hit(o1, ds), Cd.Atom.loc{6n}, ch, h), trim.both(me, sm, sh, 7n, Nv.Mat.miss(o1, ds), Nv.Atom.p(), cm, m)))
    case Nv.Mode.two{}:
      +o1 = {Nv.Mode.two{} : Nv.Mode}
      +x = Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 9n, Nv.Mat.hit(o1, ds), Cd.Atom.loc{8n}, ch)
      +y = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 11n, Nv.Mat.miss(o1, ds), Cd.Atom.loc{10n}, cm)
      ({==}, two(First(x), Ok(x), First(y), Ok(y), trim.both(me, sh, sm, 9n, Nv.Mat.hit(o1, ds), Cd.Atom.loc{8n}, ch, h), trim.both(me, sm, sh, 11n, Nv.Mat.miss(o1, ds), Cd.Atom.loc{10n}, cm, m)))
    case Nv.Mode.case{+n}:
      +o1 = {Nv.Mode.case{n} : Nv.Mode}
      +r = Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{})
      +x = Nv.Mat.case.code(me, r, sh, sm, Nv.Mat.hit(o1, ds), ch)
      +y = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 5n, Nv.Mat.miss(o1, ds), Nv.Atom.p(), cm)
      ({==}, two(First(x), Ok(x), First(y), Ok(y), case.code(me, r, sh, sm, Nv.Mat.hit(o1, ds), ch, h), trim.both(me, sm, sh, 5n, Nv.Mat.miss(o1, ds), Nv.Atom.p(), cm, m)))
    case Nv.Mode.unit{}:
      into.good(Nv.Mat.hit(Nv.Mode.unit{}, ds), me, Nv.Atom.e(), Nv.Atom.p(), ch, h)
    case Nv.Mode.none{}:
      ({==}, (Unit{}, Unit{}))

def mat(+me: M(), +ds: Ds(), +o: Nv.Mode, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, gh: OutG(h), gm: OutG(m)) -> OutG(Nv.Mat.out(me, ds, o, k, h, m)):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (kh, _) = gh
      (km, _) = gm
      fun(ds, me, False{}, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm), mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm, kh, km))

# App
# ---

def flag.good(+x: Cd.Atom, +p: Cd.Atom, +y: Cd.Atom, +q: Cd.Atom, +c: Cd.Code, n: C.NoRet(c), h: Good(c)) -> Good(Cd.Code.con{x, p, Cd.Code.con{y, q, c}}):
  (g, b) = h
  (no.of(Ps.Code.gives(Cd.Code.con{y, q, c}), Ps.Code.gives(c), C.gives.con(y, q, c, n), g), b)

def arg.enter(+me: M(), o: Nv.Ops, +dead: Bool, +s: Bs(), +v: Bs(), +x: Cd.Atom, +ds: Ds(), +c: Cd.Code, h: Good(c)) -> Good(Nv.Call.arg.enter(me, o, dead, s, v, x, ds, c)):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      +t = Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c)
      ops.good(ops, Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, t}}, Unit{},
        flag.good(x, p, Nv.Atom.flag(dead), Cd.Atom.loc{n}, t, Ap.trim.noret(me, s, v, 2n+n, ds, Cd.Atom.loc{1n+n}, c), trim.good(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c, h)))

def arg.found(+me: M(), o: Nv.Ops, +dead: Bool, +s: Bs(), +v: Bs(), +t: Bool, +ds: Ds(), +c: Cd.Code, h: Good(c)) -> Good(Nv.Call.arg.found(me, o, dead, s, v, t, ds, c)):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      arg.enter(me, Nv.Pend.args.ops(ds, Nv.Atom.p(), n, ops), dead, s, v, x, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, c, h)

def arg.code(+me: M(), v: Maybe<&2, Nat>, +dead: Bool, +s: Bs(), +t: Bool, +ds: Ds(), +c: Cd.Code, h: Good(c)) -> Good(Nv.Call.arg.code(me, v, dead, s, t, ds, c)):
  match v:
    case Some{+i}:
      arg.found(me, Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), dead, s, Nv.Mask.one(i), t, ds, c, h)
    case None{}:
      arg.found(me, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, s, Nil{}, t, ds, c, h)

def arg.out(ds: Ds(), me: M(), +s: Bs(), +c: Cd.Code, h: Good(c)) -> OutG(Nv.Call.arg.out(ds, me, s, c)):
  match ds me:
    case Nil{} None{}:
      run.good(s, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.nil{}, Cd.Atom.nil{}], c}, h)
    case Nil{} Some{_}:
      value.good(s, c, h)
    case Con{_, _} _:
      value.good(s, c, h)

# a code with no push gives a term
def call.good(ds: Bs(), +l: Cd.Atom, +n: Nat, +k: List<&2, Word(8n)>, +as: List<&2, Cd.Atom>) -> Good(Nv.Spine.call(ds, l, n, k, as)):
  match ds:
    case Nil{}:
      ({==}, (Unit{}, Unit{}))
    case Con{+d, +rest}:
      call.good(rest, Cd.Atom.loc{1n+n}, 2n+n, k, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}})

# the code of the arguments of a call that has the arguments ds after the first one
def Args2(ds: Bs(), +a: Cd.Code) -> Data:
  match ds:
    case Nil{}:
      Yes(Ps.Code.gives(a))
    case Con{_, _}:
      P2(Yes(Dbl(a)), Yes(Ps.Code.gives(a)))

# what the code a of the arguments ds has: a push, when there are any
def Has(ds: Bs(), +a: Cd.Code) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{_, _}:
      P2(P2(Yes(Lead(a)), Yes(Ps.Code.gives(a))), Ok(a))

def args.of(-k: List<&2, Word(8n)>, ds: Bs(), -n: Nat, -a: Cd.Code, h: Args(Nv.Spine.of{k, ds, n}, a)) -> Has(ds, a):
  match ds:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      h

# the arguments after the first one
def args.wait(o: Nv.Ops, +sx: Bs(), +sf: Bs(), +x: Cd.Code, +a: Cd.Code, k: Good(x), h: P2(P2(Yes(Lead(a)), Yes(Ps.Code.gives(a))), Ok(a))) ->
  P2(P2(Yes(Lead(Nv.Code.wait.of(o, sx, sf, Nv.Code.then(Nv.Spine.next(), x), a))), P2(Yes(Dbl(Nv.Code.wait.of(o, sx, sf, Nv.Code.then(Nv.Spine.next(), x), a))), Yes(Ps.Code.gives(Nv.Code.wait.of(o, sx, sf, Nv.Code.then(Nv.Spine.next(), x), a))))), Ok(Nv.Code.wait.of(o, sx, sf, Nv.Code.then(Nv.Spine.next(), x), a))):
  match o:
    case Nv.Ops{+ops, +y, +n}:
      (+gx, (_, okx)) = k
      ((+l, +ga), oka) = h
      +f = Nv.Code.then(Nv.Spine.next(), x)
      +t = Nv.Code.trim(None{}, sf, sx, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), a)
      +d = {Cd.Code.push{f, [y], t} : Cd.Code}
      +r = Nv.Ops.trim(sf, sx, Nv.Atom.e(), n, Nil{})
      +ff = {if.no(Ps.Code.gives(x), Yes(Dbl(x)), gx) : First(f)}
      +okf = {((Equal.sym(Bool, Ps.Code.gives(x), False{}, gx), Unit{}), (Unit{}, okx)) : Ok(f)}
      ((ops.lead(ops, d, {==}), (ops.dbl(ops, d, with.lead(None{}, r, Nil{}, Nv.Atom.p(), a, l)), C.gives.ops(ops, d, Unit{}))),
        ops.ok(ops, d, ((both.yes(Dr.List.waits(f, 1n), Ps.Code.gives(t), {==}, Equal.trans(Bool, Ps.Code.gives(t), Ps.Code.gives(a), True{}, C.gives.ops.enter(None{}, r, Nil{}, Nv.Atom.p(), a), ga)), ff), (okf, with.ok(None{}, r, Nil{}, Nv.Atom.p(), a, oka)))))

# the arguments of a call: as many as ds has, and one more
def args.good(ds: Bs(), +sf: Bs(), +a: Cd.Code, +sx: Bs(), +x: Cd.Code, h: Has(ds, a), k: Good(x)) -> P2(P2(Yes(Lead(Nv.Spine.args(ds, sf, a, sx, x))), Args2(ds, Nv.Spine.args(ds, sf, a, sx, x))), Ok(Nv.Spine.args(ds, sf, a, sx, x))):
  match ds:
    case Nil{}:
      (+gx, (_, okx)) = k
      (({==}, {==}), ((Equal.sym(Bool, Ps.Code.gives(x), False{}, gx), Unit{}), (Unit{}, okx)))
    case Con{_, _}:
      args.wait(Nv.Ops.trim(sx, sf, Nv.Atom.e(), 1n, Nil{}), sx, sf, x, a, k, h)

# the frame of a call that waits for the list of its arguments
def many.good(+f: Cd.Code, +a: Cd.Code, w: Yes(Dr.List.waits(f, 0n)), g: Good(f), h: P2(Yes(Dbl(a)), Yes(Ps.Code.gives(a))), o: Ok(a)) -> Good(Cd.Code.push{f, Nil{}, a}):
  (gf, (ff, okf)) = g
  (l, k) = h
  (gf, (if.yes(Ps.Code.gives(a), Yes(Dbl(a)), l), ((both.yes(Dr.List.waits(f, 0n), Ps.Code.gives(a), w, k), ff), (okf, o))))

def spine.run(ds: Bs(), +k: List<&2, Word(8n)>, +d: Bool, +a: Cd.Code, +x: Cd.Code, h: Args2(ds, a), o: Ok(a), g: Good(x)) -> Good(Nv.Spine.run(ds, k, d, a, x)):
  match ds:
    case Nil{}:
      push.good(Cd.Code.call{k, [Nv.Atom.flag(d), Cd.Atom.loc{0n}]}, Nil{}, x, {==}, ({==}, (Unit{}, Unit{})), g)
    case Con{+e, +rest}:
      many.good(Nv.Spine.call(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}), a, {==}, call.good(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}), h, o)

def out.args(ds: Bs(), -k: List<&2, Word(8n)>, -r: Nat, -d: Bool, +a: Cd.Code, l: Yes(Lead(a)), g: Yes(Ps.Code.gives(a)), o: Ok(a)) -> Args(Nv.Spine.of{k, Con{d, ds}, r}, a):
  ((l, g), o)

def gives.of(ds: Bs(), +a: Cd.Code, h: Args2(ds, a)) -> Yes(Ps.Code.gives(a)):
  match ds:
    case Nil{}:
      h
    case Con{_, _}:
      (_, g) = h
      g

def spine.of(+ds: Bs(), +k: List<&2, Word(8n)>, +r: Nat, +d: Bool, +s: Bs(), +a: Cd.Code, +x: Cd.Code, h: P2(P2(Yes(Lead(a)), Args2(ds, a)), Ok(a)), g: Good(x)) -> OutG(Nv.Spine.out(ds, k, r, d, s, a, x)):
  ((l, +b), +o) = h
  +c = Nv.Spine.run(ds, k, d, a, x)
  +gc = {spine.run(ds, k, d, a, x, b, o, g) : Good(c)}
  (gc, (thunk.good(c, gc), out.args(ds, k, r, d, a, l, gives.of(ds, a, b), o)))

def app.run(+dead: Bool, +sf: Bs(), +cf: Cd.Code, +sx: Bs(), +x: Cd.Code, h: Good(cf), k: Good(x)) -> OutG(Nv.Out.run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf))):
  +f = {Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
  run.good(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(f, x), cf), wait.good(sx, sf, Nv.Code.then(f, x), cf, {==}, then.good(f, x, {==}, ({==}, (Unit{}, Unit{})), k), h))

def call.run(+dead: Bool, p: Nv.Spine, +sf: Bs(), +cf: Cd.Code, +af: Cd.Code, +sx: Bs(), +x: Cd.Code, h: Good(cf), ha: Args(p, af), +k: Good(x)) -> OutG(Nv.Call.run.out(dead, p, sf, cf, af, sx, x)):
  match p:
    case Nv.Spine.of{+k0, +ds, 1n+(+r)}:
      spine.of(ds, k0, r, dead, Nv.Mask.or(sf, sx), Nv.Spine.args(ds, sf, af, sx, x), x, args.good(ds, sf, af, sx, x, args.of(k0, ds, 1n+r, af, ha), k), k)
    case Nv.Spine.of{+k0, +ds, 0n}:
      app.run(dead, sf, cf, sx, x, h, k)
    case Nv.Spine.none{}:
      app.run(dead, sf, cf, sx, x, h, k)

def pick.good(raw: Bool, +c: Cd.Code, +r: Cd.Code, h: Good(c), k: Good(r)) -> Good(Nv.Code.pick(raw, c, r)):
  match raw:
    case True{}:
      k
    case False{}:
      h

def app(+me: M(), o: Nv.Call, +dead: Bool, +ds: Ds(), f: Nv.Out, x: Nv.Out, h: OutG(f), k: OutG(x)) -> OutG(Nv.App.out(me, o, dead, ds, f, x)):
  match o f x:
    case Nv.Call.arg{+v, +t} Nv.Out{+s, +c, _, _, _} _:
      (g, _) = h
      arg.out(ds, me, Nv.Call.arg.needs(v, s), Nv.Call.arg.code(me, v, dead, s, t, ds, c), arg.code(me, v, dead, s, t, ds, c, g))
    case Nv.Call.run{} Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      (gf, (_, ga)) = h
      (gx, (gr, _)) = k
      +y = Nv.Code.pick(dead, cx, rx)
      leaf(ds, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, y), call.run(dead, p, sf, cf, af, sx, y, gf, ga, pick.good(dead, cx, rx, gx, gr)))

# Other terms
# -----------

def var(+i: Nat, t: Maybe<&2, Bool>) -> OutG(Nv.Var.out(i, t)):
  match t:
    case Some{False{}}:
      (({==}, (Unit{}, Unit{})), (({==}, (Unit{}, Unit{})), Unit{}))
    case Some{True{}}:
      (({==}, (Unit{}, Unit{})), (({==}, (Unit{}, Unit{})), Unit{}))
    case None{}:
      (({==}, (Unit{}, Unit{})), (({==}, (Unit{}, Unit{})), Unit{}))

def ref(+k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>) -> OutG(Nv.Ref.out(k, g)):
  match g:
    case Some{Nv.Sig.fun{_}}:
      (({==}, (Unit{}, Unit{})), (({==}, (Unit{}, Unit{})), Unit{}))
    case Some{Nv.Sig.run{}}:
      (({==}, (Unit{}, Unit{})), (({==}, (Unit{}, (Unit{}, Unit{}))), Unit{}))
    case None{}:
      (({==}, (Unit{}, Unit{})), (({==}, (Unit{}, (Unit{}, Unit{}))), Unit{}))

def ann(x: Nv.Out, h: OutG(x)) -> OutG(Nv.Ann.out(x)):
  match x:
    case Nv.Out{+s, +c, _, _, _}:
      (g, _) = h
      run.good(s, c, g)

# the body of a Let has the value at the level 1, and puts it into a list
def let.waits(q: Bk.Quan, b: Bool, +cf: Cd.Code) -> Term(Nv.Lam.data(q, Cd.Atom.loc{1n}, Nv.Ops.enter(None{}, Nv.Ops.bind(b, Cd.Atom.loc{1n}, Nv.Atom.e(), 2n, Nil{}), Nil{}, Nv.Atom.p(), cf)), 1n):
  match q b:
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}

def let.body(+q: Bk.Quan, +sf: Bs(), +cf: Cd.Code, +sv: Bs(), +cv: Cd.Code, h: Good(cf), k: Good(cv)) ->
  Good(Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv)):
  wait.good(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv, let.waits(q, Nv.Mask.head(sf), cf), bind.good(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, h), k)

def let.dead(has: Bool, +sf: Bs(), +cf: Cd.Code, +sv: Bs(), +rv: Cd.Code, h: Good(cf), k: Good(rv)) -> OutG(Nv.Let.dead(has, sf, cf, sv, rv)):
  match has:
    case True{}:
      run.good(Nv.Mask.or(Nv.Mask.tail(sf), sv), Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), rv), let.body(Bk.Quan.Q0{}, sf, cf, sv, rv, h, k))
    case False{}:
      run.good(Nv.Mask.tail(sf), cf, h)

def let.live(+q: Bk.Quan, +sf: Bs(), +cf: Cd.Code, +sv: Bs(), +cv: Cd.Code, h: Good(cf), k: Good(cv)) -> OutG(Nv.Let.live(q, sf, cf, sv, cv)):
  run.good(Nv.Mask.or(Nv.Mask.tail(sf), sv), Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv), let.body(q, sf, cf, sv, cv, h, k))

def let(q: Bk.Quan, v: Nv.Out, f: Nv.Out, hv: OutG(v), hf: OutG(f)) -> OutG(Nv.Let.out(q, v, f)):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (_, (gv, _)) = hv
      (gf, _) = hf
      let.dead(Nv.Mask.head(sf), sf, cf, sv, rv, gf, gv)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (gv, _) = hv
      (gf, _) = hf
      let.live(Bk.Quan.Q1{}, sf, cf, sv, cv, gf, gv)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (gv, _) = hv
      (gf, _) = hf
      let.live(Bk.Quan.Q2{}, sf, cf, sv, cv, gf, gv)

# a frame with no push of its own
def pair_b.good(+q: Bk.Quan) -> Good(Cd.Code.pair_b(q)):
  ({==}, (Unit{}, Unit{}))

def tup.of(v: Maybe<&2, Cd.Val>, +q: Bk.Quan, +sa: Bs(), +ca: Cd.Code, +ra: Cd.Code, +sb: Bs(), +cb: Cd.Code, +rb: Cd.Code, h1: Good(ca), +h2: Good(ra), h3: Good(cb), h4: Good(rb)) -> OutG(Nv.Tup.out.of(v, q, sa, ca, ra, sb, cb, rb)):
  match v:
    case Some{+x}:
      value.good(Nil{}, Cd.Code.lit{x}, ({==}, (Unit{}, Unit{})))
    case None{}:
      +f = Cd.Code.pair_b(q)
      (wait.good(sb, sa, Nv.Code.then(f, cb), Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra), {==}, then.good(f, cb, {==}, pair_b.good(q), h3), pick.good(Cd.Quan.is_dead(q), ca, ra, h1, h2)),
        (wait.good(sb, sa, Nv.Code.then(f, rb), ra, {==}, then.good(f, rb, {==}, pair_b.good(q), h4), h2), Unit{}))

def tup(+q: Bk.Quan, a: Nv.Out, b: Nv.Out, h: OutG(a), k: OutG(b)) -> OutG(Nv.Tup.out(q, a, b)):
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      (h1, (h2, _)) = h
      (h3, (h4, _)) = k
      tup.of(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, h1, h2, h3, h4)

def rwt(e: Nv.Out, f: Nv.Out, h: OutG(e), k: OutG(f)) -> OutG(Nv.Rwt.out(e, f)):
  match e f:
    case Nv.Out{+se, +ce, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (ge, _) = h
      (gf, _) = k
      +d = {Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], cf}} : Cd.Code}
      run.good(Nv.Mask.or(se, sf), Nv.Code.wait(sf, se, d, ce), wait.good(sf, se, d, ce, {==}, ({==}, snd(No(Ps.Code.gives(cf)), Both(cf), gf)), ge))

def min(a: Nv.Out, b: Nv.Out, h: OutG(a), k: OutG(b)) -> OutG(Nv.Min.out(a, b)):
  match a b:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      (ga, _) = h
      (gb, _) = k
      +f = {Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
      run.good(Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, Nv.Code.then(f, cb), ca), wait.good(sb, sa, Nv.Code.then(f, cb), ca, {==}, then.good(f, cb, {==}, ({==}, (Unit{}, Unit{})), gb), ga))

# Terms
# -----

def const.good(+c: Cd.Code, +ds: Ds(), +me: M(), h: Good(c)) -> OutG(Nv.Out.leaf(ds, me, Nv.Out.value(Nil{}, c))):
  leaf(ds, me, Nv.Out.value(Nil{}, c), value.good(Nil{}, c, h))

def term(+sg: Nm.Trie<Nv.Sig>, t: Bk.Term, +tn: Bs(), +me: M(), +hd: Maybe<&2, Bool>, +ds: Ds()) -> OutG(Nv.Term.out(sg, t, tn, me, hd, ds)):
  match t:
    case Bk.Term.Var{+i}:
      leaf(ds, me, Nv.Var.out(i, List.get(&2, Bool, tn, i)), var(i, List.get(&2, Bool, tn, i)))
    case Bk.Term.Ref{+k}:
      leaf(ds, me, Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, sg)), ref(k, Nm.Trie.get(Nv.Sig, k, sg)))
    case Bk.Term.Ann{+x, _}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      leaf(ds, me, Nv.Ann.out(a), ann(a, term(sg, x, tn, None{}, None{}, Nil{})))
    case Bk.Term.Let{+q, +v, +f}:
      +a = Nv.Term.out(sg, v, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})
      leaf(ds, me, Nv.Let.out(q, a, b), let(q, a, b, term(sg, v, tn, None{}, None{}, Nil{}), term(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})))
    case Bk.Term.Min{+x, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      leaf(ds, me, Nv.Min.out(a, b), min(a, b, term(sg, x, tn, None{}, None{}, Nil{}), term(sg, y, tn, None{}, None{}, Nil{})))
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(ds)
      +tn1 = {Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn} : Bs()}
      lam(me, ds, q, Nv.Term.out(sg, b, tn1, me, None{}, Nv.Lam.rest(ds1)), term(sg, b, tn1, me, None{}, Nv.Lam.rest(ds1)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      app(me, o, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}),
        term(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), term(sg, x, tn, None{}, None{}, Nil{}))
    case Bk.Term.Tup{+q, +x, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      leaf(ds, me, Nv.Tup.out(q, a, b), tup(q, a, b, term(sg, x, tn, None{}, None{}, Nil{}), term(sg, y, tn, None{}, None{}, Nil{})))
    case Bk.Term.Prj{+h}:
      prj(me, ds, Nv.Term.out(sg, h, tn, me, None{}, Nv.Prj.rest(Nv.Pend.some(ds))), term(sg, h, tn, me, None{}, Nv.Prj.rest(Nv.Pend.some(ds))))
    case Bk.Term.Mat{+k, +h, +m}:
      +ds1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      mat(me, ds, o, k, Nv.Term.out(sg, h, tn, me, None{}, Nv.Mat.hit(o, ds1)), Nv.Term.out(sg, m, tn, me, None{}, Nv.Mat.miss(o, ds1)),
        term(sg, h, tn, me, None{}, Nv.Mat.hit(o, ds1)), term(sg, m, tn, me, None{}, Nv.Mat.miss(o, ds1)))
    case Bk.Term.Efq{}:
      fun(ds, me, False{}, Nil{}, Cd.Code.stuck{}, ({==}, (Unit{}, Unit{})))
    case Bk.Term.Lab{+k}:
      const.good(Cd.Code.ret{Cd.Atom.lab{k}}, ds, me, ({==}, (Unit{}, Unit{})))
    case Bk.Term.Rfl{}:
      const.good(Cd.Code.ret{Cd.Atom.rfl{}}, ds, me, ({==}, (Unit{}, Unit{})))
    case Bk.Term.Rwt{+e, _, +f}:
      +a = Nv.Term.out(sg, e, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})
      leaf(ds, me, Nv.Rwt.out(a, b), rwt(a, b, term(sg, e, tn, None{}, None{}, Nil{}), term(sg, f, tn, None{}, None{}, Nil{})))
    case Bk.Term.Typ{_}:
      const.good(Cd.Code.ret{Cd.Atom.opq{}}, ds, me, ({==}, (Unit{}, Unit{})))
    case Bk.Term.All{_, _, _}:
      const.good(Cd.Code.ret{Cd.Atom.opq{}}, ds, me, ({==}, (Unit{}, Unit{})))
    case Bk.Term.Sig{_, _, _}:
      const.good(Cd.Code.ret{Cd.Atom.opq{}}, ds, me, ({==}, (Unit{}, Unit{})))
    case Bk.Term.Enu{_}:
      const.good(Cd.Code.ret{Cd.Atom.opq{}}, ds, me, ({==}, (Unit{}, Unit{})))
    case Bk.Term.Eql{_, _, _}:
      const.good(Cd.Code.ret{Cd.Atom.opq{}}, ds, me, ({==}, (Unit{}, Unit{})))

# Wholes
# ------
#
# The whole of a code (Cd.Code.whole) has other pairs only.

def lead.whole(c: Cd.Code) -> {Lead(Cd.Code.whole(c)) == Lead(c) : Bool}:
  match c:
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.con{_, _, d}:
      lead.whole(d)
    case Cd.Code.open{_, d}:
      lead.whole(d)
    case Cd.Code.unpair{_, d}:
      lead.whole(d)
    case Cd.Code.cut{_, d}:
      lead.whole(d)
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

def dbl.whole(c: Cd.Code) -> {Dbl(Cd.Code.whole(c)) == Dbl(c) : Bool}:
  match c:
    case Cd.Code.push{_, _, d}:
      lead.whole(d)
    case Cd.Code.con{_, _, d}:
      dbl.whole(d)
    case Cd.Code.open{_, d}:
      dbl.whole(d)
    case Cd.Code.unpair{_, d}:
      dbl.whole(d)
    case Cd.Code.cut{_, d}:
      dbl.whole(d)
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

def any.same(a: Bool, -b: Bool, -c: Bool, e: {b == c : Bool}) -> {Dr.Bool.any(a, u => b) == Dr.Bool.any(a, u => c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def cut.same(i: Maybe<&2, Nat>, -f: Nat -> Bool, -g: Nat -> Bool, e: @+j: Nat -> {f(j) == g(j) : Bool}) -> {Dr.List.waits.cut(i, f) == Dr.List.waits.cut(i, g) : Bool}:
  match i:
    case Some{+j}:
      e(j)
    case None{}:
      {==}

def any.two(-a: Bool, +a2: Bool, -b: Bool, -c: Bool, e: {a == a2 : Bool}, h: {b == c : Bool}) -> {Dr.Bool.any(a, u => b) == Dr.Bool.any(a2, u => c) : Bool}:
  %Equal.sym(Bool, a, a2, e) : {Dr.Bool.any(_, u => b) == Dr.Bool.any(a2, u => c) : Bool}
  any.same(a2, b, c, h)

def waits.whole(c: Cd.Code, +l: Nat) -> {Dr.List.waits(Cd.Code.whole(c), l) == Dr.List.waits(c, l) : Bool}:
  match c:
    case Cd.Code.push{+f, +as, +d}:
      any.two(Dr.List.waits.cut(Dr.Atoms.find(as, l), i => Dr.List.waits(Cd.Code.whole(f), i)), Dr.List.waits.cut(Dr.Atoms.find(as, l), i => Dr.List.waits(f, i)), Dr.List.waits(Cd.Code.whole(d), l), Dr.List.waits(d, l),
        cut.same(Dr.Atoms.find(as, l), i => Dr.List.waits(Cd.Code.whole(f), i), i => Dr.List.waits(f, i), +j => waits.whole(f, j)), waits.whole(d, l))
    case Cd.Code.con{_, +b, +d}:
      any.same(Dr.Atom.is_loc(b, l), Dr.List.waits(Cd.Code.whole(d), l), Dr.List.waits(d, l), waits.whole(d, l))
    case Cd.Code.open{+a, +d}:
      any.same(Dr.Atom.is_loc(a, l), Dr.List.waits(Cd.Code.whole(d), l), Dr.List.waits(d, l), waits.whole(d, l))
    case Cd.Code.cut{+as, +d}:
      cut.same(Dr.Atoms.find(as, l), i => Dr.List.waits(Cd.Code.whole(d), i), i => Dr.List.waits(d, i), +j => waits.whole(d, j))
    case Cd.Code.pap{_, _, +a, +d}:
      any.same(Dr.Atom.is_loc(a, l), Dr.List.waits(Cd.Code.whole(d), l), Dr.List.waits(d, l), waits.whole(d, l))
    case Cd.Code.more{+a, +h, _}:
      any.same(Dr.Atom.is_loc(a, l), Dr.List.waits(Cd.Code.whole(h), l), Dr.List.waits(h, l), waits.whole(h, l))
    case Cd.Code.tup{_, _, _, d}:
      waits.whole(d, l)
    case Cd.Code.split{_, _, d}:
      waits.whole(d, l)
    case Cd.Code.data{_, d}:
      waits.whole(d, l)
    case Cd.Code.rfl{_, d}:
      waits.whole(d, l)
    case Cd.Code.clo{_, _, _, d}:
      waits.whole(d, l)
    case Cd.Code.exp{_, _, d}:
      waits.whole(d, l)
    case Cd.Code.unpair{_, d}:
      waits.whole(d, l)
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

def if.same(+a: Bool, -b: Bool, +x: Bool, -y: Bool, e: {b == a : Bool}, g: {y == x : Bool}, h: If(a, Yes(x))) -> If(b, Yes(y)):
  %Equal.sym(Bool, b, a, e) : If(_, Yes(y))
  %Equal.sym(Bool, y, x, g) : If(a, Yes(_))
  h

def first.whole(c: Cd.Code, h: First(c)) -> First(Cd.Code.whole(c)):
  match c:
    case Cd.Code.push{+f, +as, +d}:
      if.same(Ps.Code.gives(d), Ps.Code.gives(Cd.Code.whole(d)), Dbl(d), Dbl(Cd.Code.whole(d)), Wk.gives.whole(d), dbl.whole(d), h)
    case Cd.Code.con{_, _, d}:
      first.whole(d, h)
    case Cd.Code.open{_, d}:
      first.whole(d, h)
    case Cd.Code.unpair{_, d}:
      first.whole(d, h)
    case Cd.Code.cut{_, d}:
      first.whole(d, h)
    case Cd.Code.tup{_, _, _, d}:
      first.whole(d, h)
    case Cd.Code.pap{_, _, _, d}:
      first.whole(d, h)
    case Cd.Code.split{_, _, d}:
      first.whole(d, h)
    case Cd.Code.data{_, d}:
      first.whole(d, h)
    case Cd.Code.rfl{_, d}:
      first.whole(d, h)
    case Cd.Code.clo{_, _, _, d}:
      first.whole(d, h)
    case Cd.Code.exp{_, _, d}:
      first.whole(d, h)
    case Cd.Code.mat{_, _, h0, m}:
      (x, y) = h
      (first.whole(h0, x), first.whole(m, y))
    case Cd.Code.case{_, _, _, h0, m}:
      (x, y) = h
      (first.whole(h0, x), first.whole(m, y))
    case Cd.Code.more{_, h0, m}:
      (x, y) = h
      (first.whole(h0, x), first.whole(m, y))
    case Cd.Code.ret{_}:
      Unit{}
    case Cd.Code.lit{_}:
      Unit{}
    case Cd.Code.eval{_}:
      Unit{}
    case Cd.Code.app{_, _, _}:
      Unit{}
    case Cd.Code.apply{_, _, _}:
      Unit{}
    case Cd.Code.call{_, _}:
      Unit{}
    case Cd.Code.jump{_}:
      Unit{}
    case Cd.Code.min{_, _}:
      Unit{}
    case Cd.Code.stuck{}:
      Unit{}

def ok.whole(c: Cd.Code, h: Ok(c)) -> Ok(Cd.Code.whole(c)):
  match c:
    case Cd.Code.push{+f, +as, +d}:
      ((w, x), (y, z)) = h
      +n = List.length(&2, Cd.Atom, as)
      ((Equal.trans(Bool, Dr.List.waits(Cd.Code.whole(f), n), Dr.List.waits(f, n), Ps.Code.gives(Cd.Code.whole(d)), waits.whole(f, n), Equal.trans(Bool, Dr.List.waits(f, n), Ps.Code.gives(d), Ps.Code.gives(Cd.Code.whole(d)), w, Equal.sym(Bool, Ps.Code.gives(Cd.Code.whole(d)), Ps.Code.gives(d), Wk.gives.whole(d)))), first.whole(f, x)), (ok.whole(f, y), ok.whole(d, z)))
    case Cd.Code.con{_, _, d}:
      ok.whole(d, h)
    case Cd.Code.open{_, d}:
      ok.whole(d, h)
    case Cd.Code.unpair{_, d}:
      ok.whole(d, h)
    case Cd.Code.cut{_, d}:
      ok.whole(d, h)
    case Cd.Code.tup{_, _, _, d}:
      ok.whole(d, h)
    case Cd.Code.pap{_, _, _, d}:
      ok.whole(d, h)
    case Cd.Code.split{_, _, d}:
      ok.whole(d, h)
    case Cd.Code.data{_, d}:
      ok.whole(d, h)
    case Cd.Code.rfl{_, d}:
      ok.whole(d, h)
    case Cd.Code.clo{_, f, _, d}:
      (x, y) = h
      (ok.whole(f, x), ok.whole(d, y))
    case Cd.Code.exp{f, _, d}:
      (x, y) = h
      (ok.whole(f, x), ok.whole(d, y))
    case Cd.Code.mat{_, _, h0, m}:
      (x, y) = h
      (ok.whole(h0, x), ok.whole(m, y))
    case Cd.Code.case{_, _, _, h0, m}:
      (x, y) = h
      (ok.whole(h0, x), ok.whole(m, y))
    case Cd.Code.more{_, h0, m}:
      (x, y) = h
      (ok.whole(h0, x), ok.whole(m, y))
    case Cd.Code.ret{_}:
      Unit{}
    case Cd.Code.lit{_}:
      Unit{}
    case Cd.Code.eval{_}:
      Unit{}
    case Cd.Code.app{_, _, _}:
      Unit{}
    case Cd.Code.apply{_, _, _}:
      Unit{}
    case Cd.Code.call{_, _}:
      Unit{}
    case Cd.Code.jump{_}:
      Unit{}
    case Cd.Code.min{_, _}:
      Unit{}
    case Cd.Code.stuck{}:
      Unit{}

# Defs
# ----

def Def(d: Cd.Def) -> Data:
  match d:
    case Cd.Def.fun{_, _, c}:
      Ok(c)
    case Cd.Def.run{_, c}:
      Ok(c)

def out.ok(o: Nv.Out, h: OutG(o)) -> Ok(Nv.Out.code(o)):
  match o:
    case Nv.Out{_, _, _, _, _}:
      ((_, (_, ok)), _) = h
      ok

def def.of(g: Nv.Sig, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Def(Nv.Def.code.of(g, sg, k, v)):
  match g:
    case Nv.Sig.fun{_}:
      out.ok(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]), term(sg, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]))
    case Nv.Sig.run{}:
      out.ok(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}), term(sg, v, Nil{}, Some{k}, None{}, Nil{}))

def def.whole(d: Cd.Def, h: Def(d)) -> Def(Cd.Def.whole(d)):
  match d:
    case Cd.Def.fun{_, _, +c}:
      ok.whole(c, h)
    case Cd.Def.run{_, +c}:
      ok.whole(c, h)

# FACT: the code of a def, found or not
def def.ok(fd: Bool, +sg: Nm.Trie<Nv.Sig>, d: Bk.Def) -> Def(Bd.Def.code(fd, sg, d)):
  match fd d:
    case False{} Bk.Def{+k, _, +v, _}:
      def.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, k, v)
    case True{} Bk.Def{+k, _, +v, _}:
      def.whole(Nv.Def.code.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, k, v), def.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), sg, k, v))

def start.of(o: Nv.Out, h: OutG(o)) -> Ok(Cd.Code.push{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Cd.Atom.loc{0n}], Cd.Code.cut{[Cd.Atom.nil{}], Nv.Out.code(o)}}):
  match o:
    case Nv.Out{_, +c, _, _, _}:
      ((g, (_, ok)), _) = h
      ((Equal.sym(Bool, Ps.Code.gives(c), False{}, g), Unit{}), (Unit{}, ok))

# FACT: the code that starts a program with the def k
def start.ok(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>) -> Ok(Nv.Book.start(sg, k)):
  +o = Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, sg))
  start.of(o, ref(k, Nm.Trie.get(Nv.Sig, k, sg)))
