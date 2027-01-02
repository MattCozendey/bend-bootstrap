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
import ../../../Shared/proofs/lin.bend as L
import ./eval.bend as E
import ./state3.bend as S3
import ./fwd.bend as Fw
import ./turn.bend as Tn
import ../../../Shared/proofs/split.bend as By

# the call of main starts after two steps, and that run ends with e too
def run0(+i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +n: Nat, +e: Cd.Step, h: {S3.nx(e) == False{} : Bool}, r: {Sp.Book.run(n, ds, i) == e : Cd.Step}) -> {Cd.State.run(n, Nv.Book.code(ds), Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))) == e : Cd.Step}:
  +b = Sp.Book.begin(ds, i)
  %K.run_add(2n, n, Nv.Book.code(ds), b) : {_ == e : Cd.Step}
  %Fw.comm(2n, n) : {Cd.State.run(_, Nv.Book.code(ds), b) == e : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(Nat.add(n, 2n), Nv.Book.code(ds), b), Cd.State.run(2n, Nv.Book.code(ds), Cd.State.run(n, Nv.Book.code(ds), b)), K.run_add(n, 2n, Nv.Book.code(ds), b)) : {_ == e : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(n, Nv.Book.code(ds), b), e, r) : {Cd.State.run(2n, Nv.Book.code(ds), _) == e : Cd.Step}
  Fw.end.run(e, 2n, Nv.Book.code(ds), h)

# what a result says
type RE<-ds: List<&2, Bk.Def>, -r: Maybe<Bk.Term>, -o: List<&2, Word(8n)>> is Data:
  RE.mk{u: Bk.Term, e: {r == Some{u} : Maybe<Bk.Term>}, hv: E.Vl(ds, u), b: {Pg.Program.unbytes(u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}

def res.no(-X: Type, -o: List<&2, Word(8n)>, e: {None{} == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => By.maybe(List<&2, Word(8n)>, m, m2 => Bool, False{}, _ => True{}), None{}, Some{o}, e))

def res.in(r: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, -o: List<&2, Word(8n)>, h: {Pg.Program.result(ds, r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> RE<ds, r, o>:
  match r:
    case None{}:
      res.no(RE<ds, r, o>, o, h)
    case Some{+u}:
      By.bool.of(El.Eval.vals(ds, u, False{}), b => @h2: {Pg.Program.result.if(b, u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} -> RE<ds, Some{u}, o>, eb => h2 => RE.mk{u, {==}, eb, h2}, eb => h2 => res.no(RE<ds, Some{u}, o>, o, h2))(h)

# The laws
# --------

def sound.of(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +v: Cd.Val, +o: List<&2, Word(8n)>, b: {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  h: Sigma<&2, &2, Bk.Term, u => K.P2(Tn.Gets(ds, Pg.Program.start(i), u), Tn.Of(ds, v, u))>) -> &m: Nat -> {Pg.Program.result(ds, El.Eval.steps(m, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  (+u, (+m, em), +hv) = h
  (m, (%Equal.sym(Maybe<Bk.Term>, El.Eval.steps(m, ds, Pg.Program.start(i)), Some{u}, em) : {Pg.Program.result(ds, _) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; %Equal.sym(Bool, El.Eval.vals(ds, u, False{}), True{}, Tn.vl(ds, v, u, hv)) : {Pg.Program.result.if(_, u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; (%Tn.out(ds, v, u, hv) : {_ == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; b : {Pg.Program.unbytes(u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>})))

def Sp.naive.sound(ds, i, n, v, o, h, b):
  sound.of(ds, i, v, o, b, Tn.sound(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i), Tn.first(ds, i), n, v, run0(i, ds, n, Cd.Step.done{v}, {==}, h)))

def complete.re(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, +o: List<&2, Word(8n)>, h: RE<ds, El.Eval.steps(m, ds, Pg.Program.start(i)), o>) ->
  &n: Nat -> &v: Cd.Val -> {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step} & {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match h:
    case RE.mk{+u, e, +hv, b}:
      {\{Tuple: +v2 => \{Tuple: \{Tuple: +n2 => en => +hv2 => (2n+n2, v2, Equal.trans(Cd.Step, Sp.Book.run(2n+n2, ds, i), Cd.State.run(n2, Nv.Book.code(ds), Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))), Cd.Step.done{v2}, K.run_add(2n, n2, Nv.Book.code(ds), Sp.Book.begin(ds, i)), en), Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(v2), Pg.Program.unbytes(u), Some{o}, Tn.out(ds, v2, u, hv2), b)); \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Cd.Val, v3 => K.P2(Tn.Ends(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), v3), Tn.Of(ds, v3, u))> -> &n3: Nat -> &v3: Cd.Val -> {Sp.Book.run(n3, ds, i) == Cd.Step.done{v3} : Cd.Step} & {Sp.Val.bytes(v3) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}(Tn.complete(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i), Tn.first(ds, i), m, u, hv, e))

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

# no block ends in the state of the step a
def words.no(-X: Type, +kd: List<&2, Cd.Def>, +a: Cd.Step, +s: Cd.State, -w: Nat, ha: {words.of(kd, a) == None{} : Maybe<&2, Nat>}, hs: {a == Cd.Step.next{s} : Cd.Step}, hw: {Sp.State.words(kd, s) == Some{w} : Maybe<&2, Nat>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, Nat>, Bool, z => By.maybe(Nat, z, m => Bool, False{}, _ => True{}), None{}, Some{w}, Equal.trans(Maybe<&2, Nat>, None{}, words.of(kd, a), Some{w}, Equal.sym(Maybe<&2, Nat>, words.of(kd, a), None{}, ha),
    Equal.trans(Maybe<&2, Nat>, words.of(kd, a), Sp.State.words(kd, s), Some{w}, Equal.cong(Cd.Step, Maybe<&2, Nat>, z => words.of(kd, z), a, Cd.Step.next{s}, hs), hw))))

def memory.of(n: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, +u: Bk.Term, +hv: E.Vl(ds, u), +e: {El.Eval.steps(m, ds, Pg.Program.start(i)) == Some{u} : Maybe<Bk.Term>}, +s: Cd.State, +w: Nat,
  +hs: {Sp.Book.run(n, ds, i) == Cd.Step.next{s} : Cd.Step}, +hw: {Sp.State.words(Nv.Book.code(ds), s) == Some{w} : Maybe<&2, Nat>}) -> L.Le(Nat.mul(2n, w), Nat.mul(5n, Pg.Program.largest.go(m, ds, Pg.Program.start(i)))):
  match n:
    case 0n:
      words.no(L.Le(Nat.mul(2n, w), Nat.mul(5n, Pg.Program.largest.go(m, ds, Pg.Program.start(i)))), Nv.Book.code(ds), Sp.Book.begin(ds, i), s, w, {==}, hs, hw)
    case 1n:
      words.no(L.Le(Nat.mul(2n, w), Nat.mul(5n, Pg.Program.largest.go(m, ds, Pg.Program.start(i)))), Nv.Book.code(ds), Cd.State.run(1n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), s, w, {==}, hs, hw)
    case 2n++k:
      +a = Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))
      Tn.memory(ds, a, Pg.Program.start(i), Tn.first(ds, i), m, u, hv, e, k, s, w,
        Equal.trans(Cd.Step, Cd.State.run(k, Nv.Book.code(ds), a), Sp.Book.run(2n+k, ds, i), Cd.Step.next{s}, Equal.sym(Cd.Step, Sp.Book.run(2n+k, ds, i), Cd.State.run(k, Nv.Book.code(ds), a), K.run_add(2n, k, Nv.Book.code(ds), Sp.Book.begin(ds, i))), hs), hw)

def memory.re(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, +o: List<&2, Word(8n)>, h: RE<ds, El.Eval.steps(m, ds, Pg.Program.start(i)), o>, +n: Nat, +s: Cd.State, +w: Nat,
  +hs: {Sp.Book.run(n, ds, i) == Cd.Step.next{s} : Cd.Step}, +hw: {Sp.State.words(Nv.Book.code(ds), s) == Some{w} : Maybe<&2, Nat>}) -> L.Le(Nat.mul(2n, w), Nat.mul(5n, Pg.Program.largest.go(m, ds, Pg.Program.start(i)))):
  match h:
    case RE.mk{+u, +e, +hv, _}:
      memory.of(n, ds, i, m, u, hv, e, s, w, hs, hw)

def Sp.naive.memory(ds, i, m, o, h, n, s, w, hs, hw):
  memory.re(ds, i, m, o, res.in(El.Eval.steps(m, ds, Pg.Program.start(i)), ds, o, h), n, s, w, hs, hw)
