# Naive: the three laws
# =====================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./eval.bend as E
import ../../../Program/impl.bend as Pg
import ../spec.bend as Sp
import ./state.bend as S
import ./state3.bend as S3
import ./simsa.bend as Sz
import ./fwd.bend as Fw
import ./bwd.bend as Bw
import ./bytes.bend as By

def main() -> List<&2, Word(8n)>:
  Pg.Program.name.main()

# The start
# ---------

# the input, as a value
def inp(+i: List<&2, Word(8n)>) -> Gh.G:
  By.gd(Pg.Program.bytes(i))

def inp.ok(+i: List<&2, Word(8n)>, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>) -> By.GD<Pg.Program.bytes(i), sg, ds>:
  By.gd.ok(Pg.Program.bytes(i), sg, ds, By.bytes.d(i))

# main runs, and then the call with the input
def s0(+i: List<&2, Word(8n)>) -> S.Cf:
  S.Cf.ev{Bk.Term.Ref{main()}, Gh.G.nil{}, [S.Fr.start{inp(i)}]}

def ok0.go(+i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, h: By.GD<Pg.Program.bytes(i), Nv.Sigs.of(ds), ds>) -> S.Ok(s0(i), ds):
  match h:
    case By.GD.mk{_, _, hf, hw}:
      ({==}, ((hf, hw), {==}))

def ok0(+i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>) -> S.Ok(s0(i), ds):
  ok0.go(i, ds, inp.ok(i, Nv.Sigs.of(ds), ds))

def tm0.go(+i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, h: By.GD<Pg.Program.bytes(i), Nv.Sigs.of(ds), ds>) -> {S.tms(s0(i)) == Pg.Program.start(i) : Bk.Term}:
  match h:
    case By.GD.mk{ht, _, _, _}:
      Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{main()}, z}, Gh.tm(inp(i)), Pg.Program.bytes(i), ht)

def tm0(+i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>) -> {S.tms(s0(i)) == Pg.Program.start(i) : Bk.Term}:
  tm0.go(i, ds, inp.ok(i, Nv.Sigs.of(ds), ds))

def k0.go(+i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, h: By.GD<Pg.Program.bytes(i), Nv.Sigs.of(ds), ds>) -> {Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)) == S.kst(Nv.Sigs.of(ds), s0(i), Nil{}) : Cd.Step}:
  match h:
    case By.GD.mk{_, hv, _, _}:
      +o = Nv.Ref.out(main(), Nm.Trie.get(Nv.Sig, main(), Nv.Sigs.of(ds)))
      %hv : {N.St(Nv.Out.code(o), P.en1(Cd.Val.nil{}), [Cd.Frame{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(_)}]) == S.kst(Nv.Sigs.of(ds), s0(i), Nil{}) : Cd.Step}
      %Equal.sym(List<&2, Bool>, N.ms(o), Nil{}, Sz.ref.ms(Nm.Trie.get(Nv.Sig, main(), Nv.Sigs.of(ds)), main())) :
        {N.St(Nv.Out.code(o), P.en1(Cd.Val.nil{}), [Cd.Frame{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(Gh.val(Nv.Sigs.of(ds), inp(i)))}]) == N.St(Nv.Out.code(o), P.en1(P.pick(_, Cd.Val.nil{})), [Cd.Frame{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(Gh.val(Nv.Sigs.of(ds), inp(i)))}]) : Cd.Step}
      {==}

def k0(+i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>) -> {Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)) == S.kst(Nv.Sigs.of(ds), s0(i), Nil{}) : Cd.Step}:
  k0.go(i, ds, inp.ok(i, Nv.Sigs.of(ds), ds))

# the run from the start state ends with e too
def run0(+i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +n: Nat, +e: Cd.Step, h: {S3.nx(e) == False{} : Bool}, r: {Sp.Book.run(n, ds, i) == e : Cd.Step}) -> {Cd.State.run(n, Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s0(i), Nil{})) == e : Cd.Step}:
  +b = Sp.Book.begin(ds, i)
  %k0(i, ds) : {Cd.State.run(n, Nv.Book.code(ds), _) == e : Cd.Step}
  %K.run_add(2n, n, Nv.Book.code(ds), b) : {_ == e : Cd.Step}
  %Fw.comm(2n, n) : {Cd.State.run(_, Nv.Book.code(ds), b) == e : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(Nat.add(n, 2n), Nv.Book.code(ds), b), Cd.State.run(2n, Nv.Book.code(ds), Cd.State.run(n, Nv.Book.code(ds), b)), K.run_add(n, 2n, Nv.Book.code(ds), b)) : {_ == e : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(n, Nv.Book.code(ds), b), e, r) : {Cd.State.run(2n, Nv.Book.code(ds), _) == e : Cd.Step}
  Fw.end.run(e, 2n, Nv.Book.code(ds), h)

# The end
# -------

def dval(t: Cd.Step, d: Cd.Val) -> Cd.Val:
  match t:
    case Cd.Step.done{v}:
      v
    case _:
      d

def done.inj(+v: Cd.Val, +w: Cd.Val, e: {Cd.Step.done{v} == Cd.Step.done{w} : Cd.Step}) -> {v == w : Cd.Val}:
  Equal.cong(Cd.Step, Cd.Val, t => dval(t, v), Cd.Step.done{v}, Cd.Step.done{w}, e)

def is_done(t: Cd.Step) -> Bool:
  match t:
    case Cd.Step.done{_}:
      True{}
    case _:
      False{}

# the end of the machine is the value g
def end.val(+ds: List<&2, Bk.Def>, +g: Gh.G, +n: Nat, -e: Cd.Step, r: {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), Nil{})) == e : Cd.Step}) -> {Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)} == e : Cd.Step}:
  Equal.trans(Cd.Step, Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)}, Cd.State.run(n, Nv.Book.code(ds), Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)}), e, Equal.sym(Cd.Step, Cd.State.run(n, Nv.Book.code(ds), Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)}), Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)}, K.run_done(n, Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), g))), r)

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

def sound.go(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +v: Cd.Val, +o: List<&2, Word(8n)>, b: {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, h: Fw.So(True{}, ds, Nil{}, S.tms(s0(i)), Cd.Step.done{v})) ->
  &m: Nat -> {Pg.Program.result(ds, El.Eval.steps(m, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  (+g, +hf, +hw, (+m, em), (+k, ek)) = h
  +e = {done.inj(Gh.val(Nv.Sigs.of(ds), g), v, end.val(ds, g, k, Cd.Step.done{v}, ek)) : {Gh.val(Nv.Sigs.of(ds), g) == v : Cd.Val}}
  (m, res.of(ds, Gh.tm(g), El.Eval.steps(m, ds, Pg.Program.start(i)), o, G2.vl.full(g, ds, hw, hf),
    (%tm0(i, ds) : {El.Eval.run(m, ds, Some{_}) == Some{Gh.tm(g)} : Maybe<Bk.Term>}; em : {El.Eval.steps(m, ds, Pg.Program.start(i)) == Some{Gh.tm(g)} : Maybe<Bk.Term>}),
    Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(Gh.tm(g)), Sp.Val.bytes(Gh.val(Nv.Sigs.of(ds), g)), Some{o}, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(Gh.val(Nv.Sigs.of(ds), g)), Pg.Program.unbytes(Gh.tm(g)), By.val.bytes(g, Nv.Sigs.of(ds), ds, hw)),
      (%Equal.sym(Cd.Val, Gh.val(Nv.Sigs.of(ds), g), v, e) : {Sp.Val.bytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; b : {Sp.Val.bytes(Gh.val(Nv.Sigs.of(ds), g)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}))))

def Sp.naive.sound(ds, i, n, v, o, h, b):
  sound.go(ds, i, v, o, b, Fw.sound(n, ds, Nil{}, Cd.Step.done{v}, {==}, s0(i), ok0(i, ds), run0(i, ds, n, Cd.Step.done{v}, {==}, h)))

def complete.go(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +u: Bk.Term, +o: List<&2, Word(8n)>, b: {Pg.Program.unbytes(u) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, h: Bw.Co(ds, Nil{}, S.kst(Nv.Sigs.of(ds), s0(i), Nil{}), u)) ->
  &n: Nat -> &v: Cd.Val -> {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step} & {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  (+g, _, hw, et, (+j, ej)) = h
  (2n+j, Gh.val(Nv.Sigs.of(ds), g), Equal.trans(Cd.Step, Sp.Book.run(2n+j, ds, i), Cd.State.run(j, Nv.Book.code(ds), Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))), Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)}, K.run_add(2n, j, Nv.Book.code(ds), Sp.Book.begin(ds, i)),
      (%Equal.sym(Cd.Step, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), S.kst(Nv.Sigs.of(ds), s0(i), Nil{}), k0(i, ds)) : {Cd.State.run(j, Nv.Book.code(ds), _) == Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)} : Cd.Step}; ej : {Cd.State.run(j, Nv.Book.code(ds), Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))) == Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)} : Cd.Step})),
    Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(Gh.val(Nv.Sigs.of(ds), g)), Pg.Program.unbytes(Gh.tm(g)), Some{o}, By.val.bytes(g, Nv.Sigs.of(ds), ds, hw), (%Equal.sym(Bk.Term, Gh.tm(g), u, et) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; b : {Pg.Program.unbytes(Gh.tm(g)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>})))

def complete.re(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, +o: List<&2, Word(8n)>, h: RE<ds, El.Eval.steps(m, ds, Pg.Program.start(i)), o>) ->
  &n: Nat -> &v: Cd.Val -> {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step} & {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match h:
    case RE.mk{+u, e, +hv, b}:
      complete.go(ds, i, u, o, b, Bw.complete(m, S.mw(s0(i)), ds, Nil{}, s0(i), ok0(i, ds), {==}, u, hv,
        (m, 0n, {==}, (%Equal.sym(Bk.Term, S.tms(s0(i)), Pg.Program.start(i), tm0(i, ds)) : {El.Eval.run(m, ds, Some{_}) == Some{u} : Maybe<Bk.Term>}; e : {El.Eval.run(m, ds, Some{S.tms(s0(i))}) == Some{u} : Maybe<Bk.Term>})), (0n, {==})))

def Sp.naive.complete(ds, i, m, o, h):
  complete.re(ds, i, m, o, res.in(El.Eval.steps(m, ds, Pg.Program.start(i)), ds, o, h))

def wrong.go(-ds2: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, -t: Bk.Term, h: Fw.So(True{}, ds, Nil{}, t, Cd.Step.wrong{})) -> Empty:
  (+g, _, _, _, (+k, ek)) = h
  K.ft(Empty, Equal.cong(Cd.Step, Bool, z => is_done(z), Cd.Step.done{Gh.val(Nv.Sigs.of(ds), g)}, Cd.Step.wrong{}, end.val(ds, g, k, Cd.Step.wrong{}, ek)))

def Sp.naive.never_wrong(ds, i, n, h):
  wrong.go(ds, ds, S.tms(s0(i)), Fw.sound(n, ds, Nil{}, Cd.Step.wrong{}, {==}, s0(i), ok0(i, ds), run0(i, ds, n, Cd.Step.wrong{}, {==}, h)))
