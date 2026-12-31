import Base
import ../../../src/Book/impl.bend as Bk
import ../../../src/Eval/impl.bend as El
import ../../../src/Program/impl.bend as Pg
import ../../../src/Session/impl.bend as Sn
import ../../../src/Compiler/Naive/proofs/kit.bend as K
import ./old.bend as O

# what a program gives and needs in main is what the session with no replies does, for one turn of n steps

def Bytes() -> Data:
  List<&2, Word(8n)>

# the bytes of a trace that halts
def Down(t: Maybe<&2, Sn.Session.Trace>) -> Maybe<&2, Bytes()>:
  match t:
    case Some{Sn.Session.Trace.halt{_, b}}: Some{b}
    case Some{Sn.Session.Trace.yield{_}}: None{}
    case None{}: None{}

def Last(s: Maybe<&2, Sn.Session.Step>) -> Maybe<&2, Bytes()>:
  match s:
    case Some{Sn.Session.Step.halt{b}}: Some{b}
    case Some{Sn.Session.Step.do{_, _}}: None{}
    case None{}: None{}

def do.not(d: Maybe<&2, Sn.Session.DoPayload>) -> {None{} == Last(Sn.Session.unstep.from_do(d)) : Maybe<&2, Bytes()>}:
  match d:
    case Some{Sn.Session.DoPayload.mk{_, _}}: {==}
    case None{}: {==}

def or.do(m: Maybe<&2, Bytes()>, t: Bk.Term) -> {m == Last(Sn.Session.unstep.or_do(m, t)) : Maybe<&2, Bytes()>}:
  match m:
    case Some{_}: {==}
    case None{}: do.not(Sn.Session.unstep.as_do(t))

def step.if(ok: Bool, +v: Bk.Term) -> {O.Program.result.if(ok, v) == Last(Sn.Session.step_of.if(ok, v)) : Maybe<&2, Bytes()>}:
  match ok:
    case True{}: or.do(Pg.Program.unbytes(v), v)
    case False{}: {==}

def step(+ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) -> {O.Program.result(ds, r) == Last(Sn.Session.step_of(ds, r)) : Maybe<&2, Bytes()>}:
  match r:
    case None{}: {==}
    case Some{+v}: step.if(El.Eval.vals(ds, v, False{}), v)

def turn(ds: List<&2, Bk.Def>, s: Maybe<&2, Sn.Session.Step>, ns: List<&2, Nat>) -> {Last(s) == Down(Sn.Session.gives.turn(ds, Nil{}, s, ns)) : Maybe<&2, Bytes()>}:
  match s:
    case Some{Sn.Session.Step.halt{_}}: {==}
    case Some{Sn.Session.Step.do{_, _}}: {==}
    case None{}: {==}

def gives.of(r: Maybe<List<&2, Bk.Def>>, +i: Bytes(), +n: Nat, +ns: List<&2, Nat>) -> {O.Program.gives.of(r, i, n) == Down(Sn.Session.gives.of(r, Con{n, ns}, i, Nil{})) : Maybe<&2, Bytes()>}:
  match r:
    case None{}: {==}
    case Some{+ds}:
      +s = Sn.Session.step_of(ds, El.Eval.steps(n, ds, Pg.Program.start(i)))
      Equal.trans(Maybe<&2, Bytes()>, O.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))), Last(s), Down(Sn.Session.gives.turn(ds, Nil{}, s, ns)),
        step(ds, El.Eval.steps(n, ds, Pg.Program.start(i))), turn(ds, s, ns))

# LAW: the old gives is the new one, with no replies
def gives(+p: Bytes(), +i: Bytes(), +n: Nat, +ns: List<&2, Nat>) -> {O.Program.gives(p, i, n) == Down(Sn.Session.gives(p, i, Nil{}, Con{n, ns})) : Maybe<&2, Bytes()>}:
  gives.of(Bk.Book.read(p), i, n, ns)

# with no replies a trace that halts has no requests
def Bare(t: Maybe<&2, Sn.Session.Trace>) -> Maybe<&2, Sn.Session.Trace>:
  match t:
    case Some{Sn.Session.Trace.halt{_, b}}: Some{Sn.Session.Trace.halt{Nil{}, b}}
    case Some{Sn.Session.Trace.yield{_}}: None{}
    case None{}: None{}

def bare.turn(ds: List<&2, Bk.Def>, s: Maybe<&2, Sn.Session.Step>, ns: List<&2, Nat>, +b: Bytes(), e: {Last(s) == Some{b} : Maybe<&2, Bytes()>}) ->
  {Sn.Session.gives.turn(ds, Nil{}, s, ns) == Some{Sn.Session.Trace.halt{Nil{}, b}} : Maybe<&2, Sn.Session.Trace>}:
  match s:
    case Some{Sn.Session.Step.halt{+c}}:
      Equal.cong(Maybe<&2, Bytes()>, Maybe<&2, Sn.Session.Trace>, m => Some{Sn.Session.Trace.halt{Nil{}, Maybe.default(&2, Bytes(), m, Nil{})}}, Some{c}, Some{b}, e)
    case Some{Sn.Session.Step.do{+q, +k}}:
      K.ff({Sn.Session.gives.turn(ds, Nil{}, Some{Sn.Session.Step.do{q, k}}, ns) == Some{Sn.Session.Trace.halt{Nil{}, b}} : Maybe<&2, Sn.Session.Trace>}, Equal.cong(Maybe<&2, Bytes()>, Bool, m => Maybe.is_some(&2, Bytes(), m), None{}, Some{b}, e))
    case None{}:
      K.ff({Sn.Session.gives.turn(ds, Nil{}, None{}, ns) == Some{Sn.Session.Trace.halt{Nil{}, b}} : Maybe<&2, Sn.Session.Trace>}, Equal.cong(Maybe<&2, Bytes()>, Bool, m => Maybe.is_some(&2, Bytes(), m), None{}, Some{b}, e))

def up.of(r: Maybe<List<&2, Bk.Def>>, +i: Bytes(), +n: Nat, +b: Bytes(), e: {O.Program.gives.of(r, i, n) == Some{b} : Maybe<&2, Bytes()>}) ->
  {Sn.Session.gives.of(r, [n], i, Nil{}) == Some{Sn.Session.Trace.halt{Nil{}, b}} : Maybe<&2, Sn.Session.Trace>}:
  match r:
    case None{}:
      K.ff({Sn.Session.gives.of(None{}, [n], i, Nil{}) == Some{Sn.Session.Trace.halt{Nil{}, b}} : Maybe<&2, Sn.Session.Trace>}, Equal.cong(Maybe<&2, Bytes()>, Bool, m => Maybe.is_some(&2, Bytes(), m), None{}, Some{b}, e))
    case Some{+ds}:
      bare.turn(ds, Sn.Session.step_of(ds, El.Eval.steps(n, ds, Pg.Program.start(i))), Nil{}, b,
        Equal.trans(Maybe<&2, Bytes()>, Last(Sn.Session.step_of(ds, El.Eval.steps(n, ds, Pg.Program.start(i)))), O.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))), Some{b}, Equal.sym(Maybe<&2, Bytes()>, O.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))), Last(Sn.Session.step_of(ds, El.Eval.steps(n, ds, Pg.Program.start(i)))), step(ds, El.Eval.steps(n, ds, Pg.Program.start(i)))), e))

# what gives a result in main gives the trace of it now
def up(+p: Bytes(), +i: Bytes(), +n: Nat, +b: Bytes(), e: {O.Program.gives(p, i, n) == Some{b} : Maybe<&2, Bytes()>}) ->
  {Sn.Session.gives(p, i, Nil{}, [n]) == Some{Sn.Session.Trace.halt{Nil{}, b}} : Maybe<&2, Sn.Session.Trace>}:
  up.of(Bk.Book.read(p), i, n, b, e)

def none.of(r: Maybe<List<&2, Bk.Def>>, i: Bytes()) -> {None{} == Sn.Session.gives.of(r, Nil{}, i, Nil{}) : Maybe<&2, Sn.Session.Trace>}:
  match r:
    case None{}: {==}
    case Some{_}: {==}

# and back
def down(ns: List<&2, Nat>, +p: Bytes(), +i: Bytes(), +qs: List<&2, Bytes()>, +b: Bytes(),
  e: {Sn.Session.gives(p, i, Nil{}, ns) == Some{Sn.Session.Trace.halt{qs, b}} : Maybe<&2, Sn.Session.Trace>}) -> Sigma<Nat, n => {O.Program.gives(p, i, n) == Some{b} : Maybe<&2, Bytes()>}>:
  match ns:
    case Nil{}:
      K.ff(Sigma<Nat, n => {O.Program.gives(p, i, n) == Some{b} : Maybe<&2, Bytes()>}>,
        Equal.cong(Maybe<&2, Sn.Session.Trace>, Bool, m => Maybe.is_some(&2, Sn.Session.Trace, m), None{}, Some{Sn.Session.Trace.halt{qs, b}},
          Equal.trans(Maybe<&2, Sn.Session.Trace>, None{}, Sn.Session.gives(p, i, Nil{}, Nil{}), Some{Sn.Session.Trace.halt{qs, b}}, none.of(Bk.Book.read(p), i), e)))
    case Con{+n, +rest}:
      (n, Equal.trans(Maybe<&2, Bytes()>, O.Program.gives(p, i, n), Down(Sn.Session.gives(p, i, Nil{}, Con{n, rest})), Some{b}, gives(p, i, n, rest),
        Equal.cong(Maybe<&2, Sn.Session.Trace>, Maybe<&2, Bytes()>, t => Down(t), Sn.Session.gives(p, i, Nil{}, Con{n, rest}), Some{Sn.Session.Trace.halt{qs, b}}, e)))

def max.zero(a: Nat) -> {a == Nat.max(a, 0n) : Nat}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

def rest.zero(ds: List<&2, Bk.Def>, s: Maybe<&2, Sn.Session.Step>, ns: List<&2, Nat>) -> {0n == Sn.Session.largest.turn(ds, Nil{}, s, ns) : Nat}:
  match s:
    case Some{Sn.Session.Step.halt{_}}: {==}
    case Some{Sn.Session.Step.do{_, _}}: {==}
    case None{}: {==}

def largest.of(r: Maybe<List<&2, Bk.Def>>, +i: Bytes(), +n: Nat) -> {O.Program.largest.of(r, i, n) == Sn.Session.largest.of(r, [n], i, Nil{}) : Nat}:
  match r:
    case None{}: {==}
    case Some{+ds}:
      +a = Pg.Program.largest.go(n, ds, Pg.Program.start(i))
      %rest.zero(ds, Sn.Session.step_of(ds, El.Eval.steps(n, ds, Pg.Program.start(i))), Nil{}) : {a == Nat.max(a, _) : Nat}
      max.zero(a)

# LAW: the old need is the new one, with no replies
def need(+p: Bytes(), +i: Bytes(), +n: Nat) -> {O.Program.need(p, i, n) == Sn.Session.need(p, i, Nil{}, [n]) : Nat}:
  Equal.cong(Nat, Nat, l => Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size(p), l)), 16777216n), O.Program.largest(p, i, n), Sn.Session.largest(p, i, Nil{}, [n]), largest.of(Bk.Book.read(p), i, n))
