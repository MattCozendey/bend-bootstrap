import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ./lanes_boots.bend as Br
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_session.bend as Se

# The turn that comes next
# ========================
#
# For Done.law. The turn of s ended with r, and the host still has the responses xs. LEMMA after: when r asks, the next turn is that of its function on the first of them, and it is a turn of the program

# the next turn is that of f on the first of xs, and it starts at s
def Comes(+z: X.Fixed, +s: Fl.Step, +f: Maybe<&2, Fl.Val>, xs: X.Bs()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      Gc.And({s == X.Start(f, x) : Fl.Step}, L.Turn.at(z, X.Start(f, x), rest))

def After(+z: X.Fixed, +s: Fl.Step, y: Fs.Turn, +xs: X.Bs()) -> Data:
  match y:
    case Fs.Turn.ask{_, +f}:
      Comes(z, s, Some{f}, xs)
    case _:
      Unit

def start.at(+z: X.Fixed, +s: Fl.Step, +x: T.Bytes(), +rest: X.Bs(), +n: Nat, +r: Fl.Val, +a: T.Bytes(), +f: Fl.Val, +e: {Fl.State.run(n, X.Fixed.blocks(z), s) == Fl.Step.done{r} : Fl.Step}, +y: {Fs.Val.turn(r) == Fs.Turn.ask{a, f} : Fs.Turn}, h: L.Turn.at(z, s, Con{x, rest})) -> L.Turn.at(z, X.Start(Some{f}, x), rest):
  (+fi, (+t, (+p, (+asked, (+k, (+j, (+at, +es))))))) = h
  +bs = X.Fixed.blocks(z)
  +en = {(%es : {Fs.Step.turn(Fl.State.run(n, bs, _)) == Fs.Turn.ask{a, f} : Fs.Turn}; Equal.trans(Fs.Turn, Fs.Step.turn(Fl.State.run(n, bs, s)), Fs.Val.turn(r), Fs.Turn.ask{a, f}, Equal.cong(Fl.Step, Fs.Turn, v => Fs.Step.turn(v), Fl.State.run(n, bs, s), Fl.Step.done{r}, e), y)) : {F.Turn(n, bs, k, j) == Fs.Turn.ask{a, f} : Fs.Turn}}
  (fi, (1n+t, (Nat.add(p, n), (F.app(asked, [a]), (Some{f}, (x, (Se.after(t, p, n, bs, None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), x, rest, asked, k, j, a, f, en, at), {==})))))))

def after.of(y: Fs.Turn, xs: X.Bs(), +z: X.Fixed, +s: Fl.Step, +n: Nat, +r: Fl.Val, +e: {Fl.State.run(n, X.Fixed.blocks(z), s) == Fl.Step.done{r} : Fl.Step}, +ey: {Fs.Val.turn(r) == y : Fs.Turn}, h: L.Turn.at(z, s, xs)) -> After(z, Br.Start.next(y, xs, s), y, xs):
  match y xs:
    case Fs.Turn.halt{_} _:
      Unit{}
    case Fs.Turn.none{} _:
      Unit{}
    case Fs.Turn.wrong{} _:
      Unit{}
    case Fs.Turn.more{} _:
      Unit{}
    case Fs.Turn.ask{_, _} Nil{}:
      Unit{}
    case Fs.Turn.ask{+a, +f} Con{+x, +rest}:
      ({==}, start.at(z, s, x, rest, n, r, a, f, e, ey, h))

# LEMMA
def after(+z: X.Fixed, +s: Fl.Step, +r: Fl.Val, +xs: X.Bs(), +h: L.Turn.at(z, s, xs), g: Hp.Ex(Nat, n => {Fl.State.run(n, X.Fixed.blocks(z), s) == Fl.Step.done{r} : Fl.Step})) -> After(z, Br.Start.next(Fs.Val.turn(r), xs, s), Fs.Val.turn(r), xs):
  (+n, +e) = g
  after.of(Fs.Val.turn(r), xs, z, s, n, r, e, {==}, h)
