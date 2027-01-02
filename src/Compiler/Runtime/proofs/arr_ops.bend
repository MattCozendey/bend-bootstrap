# arrays: what the instructions give
# ==================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_mem.bend as M
import ./gc_ops.bend as O
import ./arr_spec.bend as A
import ./terms.bend as Te

# The memory of arrays
# --------------------

# the word x of the memory f is in its pages
def In(+f: Nt.Wd, +x: Nat) -> Data:
  Sp.Le(1n+x, A.Flat.end(f))

# f with the word w at x
def Wrote(+f: Nt.Wd, x: Nat, w: Nt.Wd) -> Nt.Wd:
  Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(f), x, w), Nt.Flat.pages(f)}

# States
# ------

# the state s with the memory of arrays f
def With(s: Nt.State, f: Nt.Wd) -> Nt.State:
  match s:
    case Nt.State{m, gs, pages, max, oks}:
      Nt.State{Nt.Wds.set(m, Nt.Flat.at(), f), gs, pages, max, oks}

def flat.with(s: Nt.State, +f: Nt.Wd) -> {Nt.State.flat(With(s, f)) == f : Nt.Wd}:
  match s:
    case Nt.State{+m, _, _, _, _}:
      M.get.same(m, Nt.Flat.at(), f)

def set.set(m: List<&2, Nt.Wd>, x: Nat, +v: Nt.Wd, +w: Nt.Wd) -> {Nt.Wds.set(Nt.Wds.set(m, x, v), x, w) == Nt.Wds.set(m, x, w) : List<&2, Nt.Wd>}:
  match m x:
    case _ 0n:
      {==}
    case Nil{} 1n+(+p):
      %set.set(m, p, v, w) : {Con{Nt.Wd.raw{m}, Nt.Wds.set(Nt.Wds.set(m, p, v), p, w)} == Con{Nt.Wd.raw{m}, _} : List<&2, Nt.Wd>}
      {==}
    case Con{+y, +rest} 1n+(+p):
      %set.set(rest, p, v, w) : {Con{y, Nt.Wds.set(Nt.Wds.set(rest, p, v), p, w)} == Con{y, _} : List<&2, Nt.Wd>}
      {==}

# a write
def store(+s: Nt.State, +f: Nt.Wd, -a: Maybe<&2, Nt.Wd>, +x: Nat, +w: Nt.Wd, hf: {Nt.State.flat(s) == f : Nt.Wd}, ha: {a == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}, in: In(f, x)) ->
  {Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), a, w), s) == Some{With(s, Wrote(f, x, w))} : Maybe<&2, Nt.State>}:
  -t1 = Wrote(f, x, w)
  %Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : {Nt.State.flat.of(Nt.Flat.set(_, a, w), s) == Some{With(s, t1)} : Maybe<&2, Nt.State>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Flat.set(f, a, w), Some{t1}, (%Equal.sym(Maybe<&2, Nt.Wd>, a, Some{Nt.Wd.adr{x}}, ha) : {Nt.Flat.set(f, _, w) == Some{t1} : Maybe<&2, Nt.Wd>}; %Equal.sym(Bool, Nt.Mem.has(x, Nt.Flat.pages(f)), True{}, K.le.lt(x, Nat.mul(Nt.Flat.pages(f), Nt.Page.words()), in)) : {Nt.Flat.set.if(_, f, x, w) == Some{t1} : Maybe<&2, Nt.Wd>}; {==})) : {Nt.State.flat.of(_, s) == Some{With(s, t1)} : Maybe<&2, Nt.State>}
  {\{Nt.State: _ => _ => _ => _ => _ => {==}; \{}} : @s2: Nt.State -> {Nt.State.flat.of(Some{t1}, s2) == Some{With(s2, t1)} : Maybe<&2, Nt.State>}}(s)

# a read
def fetch(-s: Nt.State, +f: Nt.Wd, -a: Maybe<&2, Nt.Wd>, +x: Nat, +w: Nt.Wd, hf: {Nt.State.flat(s) == f : Nt.Wd}, ha: {a == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}, in: In(f, x), has: A.Is(Nt.Flat.ws(f), x, w)) ->
  {Nt.Flat.get(Nt.State.flat(s), a) == Some{w} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : {Nt.Flat.get(_, a) == Some{w} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{Nt.Wd.adr{x}}, ha) : {Nt.Flat.get(f, _) == Some{w} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Bool, Nt.Mem.has(x, Nt.Flat.pages(f)), True{}, K.le.lt(x, Nat.mul(Nt.Flat.pages(f), Nt.Page.words()), in)) : {Nt.Flat.get.if(_, f, x) == Some{w} : Maybe<&2, Nt.Wd>}
  K.some.eq(Nt.Wd, A.At(Nt.Flat.ws(f), x), w, has)

# Numbers
# -------

# n words past the address a, which is x
def plus(+a: Nat, +n: Nat, +x: Nat, +e: {Nat.add(n, a) == x : Nat}, h: K.Yes(Nt.Nat.fits(x))) -> {Te.run.adr(a, n) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}:
  %e : {Te.run.adr(a, n) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
  O.plus(a, n, (%Equal.sym(Nat, Nat.add(n, a), x, e) : K.Yes(Nt.Nat.fits(_)); h))

def add(+a: Nat, +n: Nat, +x: Nat, +e: {Nat.add(n, a) == x : Nat}, h: K.Yes(Nt.Nat.fits(x))) -> {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{n}) == Some{Nt.Wd.num{x}} : Maybe<&2, Nt.Wd>}:
  %e : {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.add(a, n, (%Equal.sym(Nat, Nat.add(n, a), x, e) : K.Yes(Nt.Nat.fits(_)); h))

def mul(+a: Nat, +n: Nat, h: K.Yes(Nt.Nat.fits(Nat.mul(n, a)))) -> {Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{a}, Nt.Wd.num{n}) == Some{Nt.Wd.num{Nat.mul(n, a)}} : Maybe<&2, Nt.Wd>}:
  O.fit.yes(Nt.Wd.num{Nat.mul(n, a)}, Nt.Nat.fits(Nat.mul(n, a)), h)

# the number of an address
def num.adr(+a: Nat, h: K.Yes(Nt.Nat.fits(a))) -> {Te.run.span2(a) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}:
  +e = K.sub.zero(a)
  %e : {Te.run.span2(a) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.span(a, 0n, K.le.of_zero(a), (%Equal.sym(Nat, Nat.sub(a, 0n), a, e) : K.Yes(Nt.Nat.fits(_)); h))

# an operation on words that are known
def op.at(+o: Nt.Op, -a: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -r: Maybe<&2, Nt.Wd>, ha: {a == Some{x} : Maybe<&2, Nt.Wd>}, hb: {b == Some{y} : Maybe<&2, Nt.Wd>}, h: {Nt.Op.run(o, x, y) == r : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.op.run(o, a, b) == r : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, ha) : {Nt.Exp.op.run(o, _, b) == r : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{y}, hb) : {Nt.Exp.op.run(o, Some{x}, _) == r : Maybe<&2, Nt.Wd>}
  h

def test.at(+o: Nt.Test, -a: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -r: Maybe<&2, Bool>, ha: {a == Some{x} : Maybe<&2, Nt.Wd>}, hb: {b == Some{y} : Maybe<&2, Nt.Wd>}, h: {Nt.Test.run(o, x, y) == r : Maybe<&2, Bool>}) ->
  {Nt.Exp.test.run(o, a, b) == r : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, ha) : {Nt.Exp.test.run(o, _, b) == r : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{y}, hb) : {Nt.Exp.test.run(o, Some{x}, _) == r : Maybe<&2, Bool>}
  h

# Lists of words
# --------------

def cons(-a: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -b: Maybe<&2, List<&2, Nt.Wd>>, -xs: List<&2, Nt.Wd>, ha: {a == Some{x} : Maybe<&2, Nt.Wd>}, hb: {b == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Nt.Wds.cons(a, b) == Some{Con{x, xs}} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, ha) : {Nt.Wds.cons(_, b) == Some{Con{x, xs}} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, b, Some{xs}, hb) : {Nt.Wds.cons(Some{x}, _) == Some{Con{x, xs}} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}
