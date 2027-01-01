# Naive: the laws
# ===============
#
# They are the case of the first turn (turn.bend): the run of the program ds on the
# input i is the call of main.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ./eval.bend as E
import ./state3.bend as S3
import ./fwd.bend as Fw
import ./turn.bend as Tn

# the call of main starts after two steps, and that run ends with e too
def run0(+i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +n: Nat, +e: Cd.Step, h: {S3.nx(e) == False{} : Bool}, r: {Sp.Book.run(n, ds, i) == e : Cd.Step}) -> {Cd.State.run(n, Nv.Book.code(ds), Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))) == e : Cd.Step}:
  +b = Sp.Book.begin(ds, i)
  %K.run_add(2n, n, Nv.Book.code(ds), b) : {_ == e : Cd.Step}
  %Fw.comm(2n, n) : {Cd.State.run(_, Nv.Book.code(ds), b) == e : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(Nat.add(n, 2n), Nv.Book.code(ds), b), Cd.State.run(2n, Nv.Book.code(ds), Cd.State.run(n, Nv.Book.code(ds), b)), K.run_add(n, 2n, Nv.Book.code(ds), b)) : {_ == e : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(n, Nv.Book.code(ds), b), e, r) : {Cd.State.run(2n, Nv.Book.code(ds), _) == e : Cd.Step}
  Fw.end.run(e, 2n, Nv.Book.code(ds), h)

# Results
# -------

# the result of a run of Eval that ends at the value u
def res.of(+ds: List<&2, Bk.Def>, +u: Bk.Term, -r: Maybe<Bk.Term>, -o: List<&2, Word(8n)>, hv: E.Vl(ds, u), e: {r == Some{u} : Maybe<Bk.Term>}, b: {Pg.Program.unbytes(u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> {Pg.Program.result(ds, r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<Bk.Term>, r, Some{u}, e) : {Pg.Program.result(ds, _) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Bool, El.Eval.vals(ds, u, False{}), True{}, hv) : {Pg.Program.result.if(_, u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  b

# what a result says
type RE<-ds: List<&2, Bk.Def>, -r: Maybe<Bk.Term>, -o: List<&2, Word(8n)>> is Data:
  RE.mk{u: Bk.Term, e: {r == Some{u} : Maybe<Bk.Term>}, hv: E.Vl(ds, u), b: {Pg.Program.unbytes(u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}

def some.is(m: Maybe<&2, List<&2, Word(8n)>>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def res.no(-X: Type, -o: List<&2, Word(8n)>, e: {None{} == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => some.is(m), None{}, Some{o}, e))

def res.vals(b: Bool, -ds: List<&2, Bk.Def>, +u: Bk.Term, -o: List<&2, Word(8n)>, eb: {El.Eval.vals(ds, u, False{}) == b : Bool}, h: {Pg.Program.result.if(b, u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> RE<ds, Some{u}, o>:
  match b:
    case True{}:
      RE.mk{u, {==}, eb, h}
    case False{}:
      res.no(RE<ds, Some{u}, o>, o, h)

def res.in(r: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, -o: List<&2, Word(8n)>, h: {Pg.Program.result(ds, r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> RE<ds, r, o>:
  match r:
    case None{}:
      res.no(RE<ds, None{}, o>, o, h)
    case Some{+u}:
      res.vals(El.Eval.vals(ds, u, False{}), ds, u, o, {==}, h)

# The laws
# --------

def sound.of(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +v: Cd.Val, +o: List<&2, Word(8n)>, b: {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  h: Sigma<&2, &2, Bk.Term, u => K.P2(Tn.Gets(ds, Pg.Program.start(i), u), Tn.Of(ds, v, u))>) -> &m: Nat -> {Pg.Program.result(ds, El.Eval.steps(m, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  (+u, (+m, em), +hv) = h
  (m, res.of(ds, u, El.Eval.steps(m, ds, Pg.Program.start(i)), o, Tn.vl(ds, v, u, hv), em,
    (%Tn.out(ds, v, u, hv) : {_ == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; b : {Pg.Program.unbytes(u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>})))

def Sp.naive.sound(ds, i, n, v, o, h, b):
  sound.of(ds, i, v, o, b, Tn.sound(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i), Tn.first(ds, i), n, v, run0(i, ds, n, Cd.Step.done{v}, {==}, h)))

def complete.of(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +u: Bk.Term, +o: List<&2, Word(8n)>, b: {Pg.Program.unbytes(u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  h: Sigma<&2, &2, Cd.Val, v => K.P2(Tn.Ends(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), v), Tn.Of(ds, v, u))>) ->
  &n: Nat -> &v: Cd.Val -> {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step} & {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  (+v, (+n, en), +hv) = h
  (2n+n, v, Equal.trans(Cd.Step, Sp.Book.run(2n+n, ds, i), Cd.State.run(n, Nv.Book.code(ds), Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))), Cd.Step.done{v}, K.run_add(2n, n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), en),
    Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(v), Pg.Program.unbytes(u), Some{o}, Tn.out(ds, v, u, hv), b))

def complete.re(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, +o: List<&2, Word(8n)>, h: RE<ds, El.Eval.steps(m, ds, Pg.Program.start(i)), o>) ->
  &n: Nat -> &v: Cd.Val -> {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step} & {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match h:
    case RE.mk{+u, e, +hv, b}:
      complete.of(ds, i, u, o, b, Tn.complete(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i), Tn.first(ds, i), m, u, hv, e))

def Sp.naive.complete(ds, i, m, o, h):
  complete.re(ds, i, m, o, res.in(El.Eval.steps(m, ds, Pg.Program.start(i)), ds, o, h))

def Sp.naive.never_wrong(ds, i, n, h):
  Tn.never_wrong(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i), Tn.first(ds, i), n, run0(i, ds, n, Cd.Step.wrong{}, {==}, h))

# Memory
# ------

def words.of(+kd: List<&2, Cd.Def>, t: Cd.Step) -> Maybe<&2, Nat>:
  match t:
    case Cd.Step.next{s}:
      Sp.State.words(kd, s)
    case _:
      None{}

def nat.is(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

# no block ends in the state of the step a
def words.no(-X: Type, +kd: List<&2, Cd.Def>, +a: Cd.Step, +s: Cd.State, -w: Nat, ha: {words.of(kd, a) == None{} : Maybe<&2, Nat>}, hs: {a == Cd.Step.next{s} : Cd.Step}, hw: {Sp.State.words(kd, s) == Some{w} : Maybe<&2, Nat>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, Nat>, Bool, z => nat.is(z), None{}, Some{w}, Equal.trans(Maybe<&2, Nat>, None{}, words.of(kd, a), Some{w}, Equal.sym(Maybe<&2, Nat>, words.of(kd, a), None{}, ha),
    Equal.trans(Maybe<&2, Nat>, words.of(kd, a), Sp.State.words(kd, s), Some{w}, Equal.cong(Cd.Step, Maybe<&2, Nat>, z => words.of(kd, z), a, Cd.Step.next{s}, hs), hw))))

def memory.of(n: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, +u: Bk.Term, +hv: E.Vl(ds, u), +e: {El.Eval.steps(m, ds, Pg.Program.start(i)) == Some{u} : Maybe<Bk.Term>}, +s: Cd.State, +w: Nat,
  +hs: {Sp.Book.run(n, ds, i) == Cd.Step.next{s} : Cd.Step}, +hw: {Sp.State.words(Nv.Book.code(ds), s) == Some{w} : Maybe<&2, Nat>}) -> Li.Le(Nat.mul(2n, w), Nat.mul(5n, Pg.Program.largest.go(m, ds, Pg.Program.start(i)))):
  match n:
    case 0n:
      words.no(Li.Le(Nat.mul(2n, w), Nat.mul(5n, Pg.Program.largest.go(m, ds, Pg.Program.start(i)))), Nv.Book.code(ds), Sp.Book.begin(ds, i), s, w, {==}, hs, hw)
    case 1n:
      words.no(Li.Le(Nat.mul(2n, w), Nat.mul(5n, Pg.Program.largest.go(m, ds, Pg.Program.start(i)))), Nv.Book.code(ds), Cd.State.run(1n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), s, w, {==}, hs, hw)
    case 2n++k:
      +a = Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))
      Tn.memory(ds, a, Pg.Program.start(i), Tn.first(ds, i), m, u, hv, e, k, s, w,
        Equal.trans(Cd.Step, Cd.State.run(k, Nv.Book.code(ds), a), Sp.Book.run(2n+k, ds, i), Cd.Step.next{s}, Equal.sym(Cd.Step, Sp.Book.run(2n+k, ds, i), Cd.State.run(k, Nv.Book.code(ds), a), K.run_add(2n, k, Nv.Book.code(ds), Sp.Book.begin(ds, i))), hs), hw)

def memory.re(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, +o: List<&2, Word(8n)>, h: RE<ds, El.Eval.steps(m, ds, Pg.Program.start(i)), o>, +n: Nat, +s: Cd.State, +w: Nat,
  +hs: {Sp.Book.run(n, ds, i) == Cd.Step.next{s} : Cd.Step}, +hw: {Sp.State.words(Nv.Book.code(ds), s) == Some{w} : Maybe<&2, Nat>}) -> Li.Le(Nat.mul(2n, w), Nat.mul(5n, Pg.Program.largest.go(m, ds, Pg.Program.start(i)))):
  match h:
    case RE.mk{+u, +e, +hv, _}:
      memory.of(n, ds, i, m, u, hv, e, s, w, hs, hw)

def Sp.naive.memory(ds, i, m, o, h, n, s, w, hs, hw):
  memory.re(ds, i, m, o, res.in(El.Eval.steps(m, ds, Pg.Program.start(i)), ds, o, h), n, s, w, hs, hw)
