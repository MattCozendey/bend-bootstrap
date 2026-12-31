# The requests of a trace of the book
# ===================================
#
# LEMMA asked: when Eval gives the trace tr for the responses rs, each request of tr is the next one of the book, with the responses before it (Asked of
# right_facts.bend), and there is at most one more of them than responses.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ./right_facts.bend as Rf

def MT() -> Data:
  Maybe<&2, Sn.Session.Trace>

def Ns() -> Data:
  List<&2, Nat>

def Ds() -> Data:
  List<&2, Bk.Def>

def Reqs(tr: Sn.Session.Trace) -> Rf.Bs():
  Rf.Trace.reqs(tr)

def Turn(+ds: Ds(), rs: Rf.Bs(), st: Maybe<&2, Sn.Session.Step>, ns: Ns()) -> MT():
  Sn.Session.gives.turn(ds, rs, st, ns)

# a trace with one request more
def With(+q: T.Bytes(), tr: Sn.Session.Trace) -> Sn.Session.Trace:
  match tr:
    case Sn.Session.Trace.halt{qs, out}: Sn.Session.Trace.halt{Con{q, qs}, out}
    case Sn.Session.Trace.yield{qs}: Sn.Session.Trace.yield{Con{q, qs}}

def with.reqs(+q: T.Bytes(), tr: Sn.Session.Trace) -> {Reqs(With(q, tr)) == Con{q, Reqs(tr)} : Rf.Bs()}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def some.one(+a: Sn.Session.Trace, +b: Sn.Session.Trace, e: {Some{a} == Some{b} : MT()}) -> {a == b : Sn.Session.Trace}:
  Equal.cong(MT(), Sn.Session.Trace, m => Maybe.default(&2, Sn.Session.Trace, m, a), Some{a}, Some{b}, e)

def cons.of(+q: T.Bytes(), m: MT(), +tr: Sn.Session.Trace, e: {Sn.Session.trace.cons(q, m) == Some{tr} : MT()}) -> Sigma<&2, &2, Sn.Session.Trace, t => K.P2({m == Some{t} : MT()}, {With(q, t) == tr : Sn.Session.Trace})>:
  match m:
    case None{}: K.none.some(Sn.Session.Trace, Sigma<&2, &2, Sn.Session.Trace, t => K.P2({None{} == Some{t} : MT()}, {With(q, t) == tr : Sn.Session.Trace})>, tr, e)
    case Some{Sn.Session.Trace.halt{+qs, +out}}: (Sn.Session.Trace.halt{qs, out}, ({==}, some.one(With(q, Sn.Session.Trace.halt{qs, out}), tr, e)))
    case Some{Sn.Session.Trace.yield{+qs}}: (Sn.Session.Trace.yield{qs}, ({==}, some.one(With(q, Sn.Session.Trace.yield{qs}), tr, e)))

def cons.with(+q: T.Bytes(), m: MT(), +qs: Rf.Bs(), e: {m == Some{Sn.Session.Trace.yield{qs}} : MT()}) -> {Sn.Session.trace.cons(q, m) == Some{Sn.Session.Trace.yield{Con{q, qs}}} : MT()}:
  %Equal.sym(MT(), m, Some{Sn.Session.Trace.yield{qs}}, e) : {Sn.Session.trace.cons(q, _) == Some{Sn.Session.Trace.yield{Con{q, qs}}} : MT()}
  {==}

# what the session says from a step on
def First(+ds: Ds(), +rs: Rf.Bs(), +st: Maybe<&2, Sn.Session.Step>, +qs: Rf.Bs(), +k: Nat) -> Data:
  Sigma<&2, &2, Ns(), ns => {Turn(ds, Rf.Take(rs, k), st, ns) == Some{Sn.Session.Trace.yield{Rf.Take(qs, 1n+k)}} : MT()}>

def Short(+rs: Rf.Bs(), +qs: Rf.Bs()) -> Data:
  Rf.Yes(Nat.is_le(Rf.Len(qs), 1n+Rf.Len(rs)))

def halt.at(+out: T.Bytes(), +tr: Sn.Session.Trace, e: {Some{Sn.Session.Trace.halt{Nil{}, out}} == Some{tr} : MT()}) -> {Reqs(tr) == Nil{} : Rf.Bs()}:
  %some.one(Sn.Session.Trace.halt{Nil{}, out}, tr, e) : {Reqs(_) == Nil{} : Rf.Bs()}
  {==}

def none.asked(-G: Type, +qs: Rf.Bs(), +k: Nat, e: {qs == Nil{} : Rf.Bs()}, +l: Rf.Yes(Nat.is_lt(k, Rf.Len(qs)))) -> G:
  K.lt.zero(G, k, (%e : Rf.Yes(Nat.is_lt(k, Rf.Len(_))); l))

def turn.more(+ds: Ds(), +r: T.Bytes(), +rest: Rf.Bs(), +q: T.Bytes(), +kt: Bk.Term, +n: Nat, +qs: Rf.Bs(), +j: Nat, h: First(ds, rest, Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(kt, r))), qs, j)) ->
  First(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, kt}}, Con{q, qs}, 1n+j):
  (+ns, e) = h
  (Con{n, ns}, cons.with(q, Turn(ds, Rf.Take(rest, j), Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(kt, r))), ns), Rf.Take(qs, 1n+j), e))

def take.zero(xs: Rf.Bs()) -> {Nil{} == Rf.Take(xs, 0n) : Rf.Bs()}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def turn.next(+ds: Ds(), +r: T.Bytes(), +rest: Rf.Bs(), +q: T.Bytes(), +kt: Bk.Term, +n: Nat, +ns2: Ns(), +tr: Sn.Session.Trace, c: Sigma<&2, &2, Sn.Session.Trace, t => K.P2({Turn(ds, rest, Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(kt, r))), ns2) == Some{t} : MT()}, {With(q, t) == tr : Sn.Session.Trace})>, k: Nat, +l: Rf.Yes(Nat.is_lt(k, Rf.Len(Reqs(tr)))),
  ih: @+t: Sn.Session.Trace -> @+g: {Turn(ds, rest, Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(kt, r))), ns2) == Some{t} : MT()} -> @+i: Nat -> Rf.Yes(Nat.is_lt(i, Rf.Len(Reqs(t)))) -> First(ds, rest, Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(kt, r))), Reqs(t), i)) ->
  First(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, kt}}, Reqs(tr), k):
  match c k:
    case Tuple{+t, Tuple{+g, +e}} 0n:
      %e : First(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, kt}}, Reqs(_), 0n)
      %Equal.sym(Rf.Bs(), Reqs(With(q, t)), Con{q, Reqs(t)}, with.reqs(q, t)) : First(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, kt}}, _, 0n)
      (Nil{}, Equal.cong(Rf.Bs(), MT(), l => Some{Sn.Session.Trace.yield{Con{q, l}}}, Nil{}, Rf.Take(Reqs(t), 0n), take.zero(Reqs(t))))
    case Tuple{+t, Tuple{+g, +e}} 1n++j:
      %e : First(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, kt}}, Reqs(_), 1n+j)
      %Equal.sym(Rf.Bs(), Reqs(With(q, t)), Con{q, Reqs(t)}, with.reqs(q, t)) : First(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, kt}}, _, 1n+j)
      turn.more(ds, r, rest, q, kt, n, Reqs(t), j, ih(t)(g)(j)((%with.reqs(q, t) : Rf.Yes(Nat.is_lt(1n+j, Rf.Len(_))); %Equal.sym(Sn.Session.Trace, With(q, t), tr, e) : Rf.Yes(Nat.is_lt(1n+j, Rf.Len(Reqs(_)))); l)))

def turn.asked(+ds: Ds(), rs: Rf.Bs(), st: Maybe<&2, Sn.Session.Step>, ns: Ns(), +tr: Sn.Session.Trace, +e: {Turn(ds, rs, st, ns) == Some{tr} : MT()}, k: Nat, l: Rf.Yes(Nat.is_lt(k, Rf.Len(Reqs(tr))))) -> First(ds, rs, st, Reqs(tr), k):
  match rs st ns k:
    case +rs1 None{} _ +j: K.none.some(Sn.Session.Trace, First(ds, rs1, None{}, Reqs(tr), j), tr, e)
    case Nil{} Some{Sn.Session.Step.halt{+out}} _ +j: none.asked(First(ds, Nil{}, Some{Sn.Session.Step.halt{out}}, Reqs(tr), j), Reqs(tr), j, halt.at(out, tr, e), l)
    case Con{+r, +rest} Some{Sn.Session.Step.halt{+out}} _ +j: none.asked(First(ds, Con{r, rest}, Some{Sn.Session.Step.halt{out}}, Reqs(tr), j), Reqs(tr), j, halt.at(out, tr, e), l)
    case Nil{} Some{Sn.Session.Step.do{+q, +kt}} _ 0n: (Nil{}, (%some.one(Sn.Session.Trace.yield{[q]}, tr, e) : {Turn(ds, Nil{}, Some{Sn.Session.Step.do{q, kt}}, Nil{}) == Some{Sn.Session.Trace.yield{Rf.Take(Reqs(_), 1n)}} : MT()}; {==}))
    case Nil{} Some{Sn.Session.Step.do{+q, +kt}} _ 1n++j: K.lt.zero(First(ds, Nil{}, Some{Sn.Session.Step.do{q, kt}}, Reqs(tr), 1n+j), j, (%Equal.sym(Sn.Session.Trace, Sn.Session.Trace.yield{[q]}, tr, some.one(Sn.Session.Trace.yield{[q]}, tr, e)) : Rf.Yes(Nat.is_lt(1n+j, Rf.Len(Reqs(_)))); l))
    case Con{+r, +rest} Some{Sn.Session.Step.do{+q, +kt}} Nil{} +j: K.none.some(Sn.Session.Trace, First(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, kt}}, Reqs(tr), j), tr, e)
    case Con{+r, +rest} Some{Sn.Session.Step.do{+q, +kt}} Con{+n, +ns2} +j:
      +st2 = {Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(kt, r))) : Maybe<&2, Sn.Session.Step>}
      turn.next(ds, r, rest, q, kt, n, ns2, tr, cons.of(q, Turn(ds, rest, st2, ns2), tr, e), j, l, +t => +g => +i => m => turn.asked(ds, rest, st2, ns2, t, g, i, m))

def short.next(+rest: Rf.Bs(), +r: T.Bytes(), +q: T.Bytes(), +tr: Sn.Session.Trace, +m: MT(), c: Sigma<&2, &2, Sn.Session.Trace, t => K.P2({m == Some{t} : MT()}, {With(q, t) == tr : Sn.Session.Trace})>,
  ih: @+t: Sn.Session.Trace -> @+g: {m == Some{t} : MT()} -> Short(rest, Reqs(t))) -> Short(Con{r, rest}, Reqs(tr)):
  (+t, c1) = c
  (+g, +e) = c1
  %e : Short(Con{r, rest}, Reqs(_))
  %Equal.sym(Rf.Bs(), Reqs(With(q, t)), Con{q, Reqs(t)}, with.reqs(q, t)) : Short(Con{r, rest}, _)
  ih(t)(g)

def turn.short(+ds: Ds(), rs: Rf.Bs(), st: Maybe<&2, Sn.Session.Step>, ns: Ns(), +tr: Sn.Session.Trace, +e: {Turn(ds, rs, st, ns) == Some{tr} : MT()}) -> Short(rs, Reqs(tr)):
  match rs st ns:
    case +rs1 None{} _: K.none.some(Sn.Session.Trace, Short(rs1, Reqs(tr)), tr, e)
    case Nil{} Some{Sn.Session.Step.halt{+out}} _: %Equal.sym(Rf.Bs(), Reqs(tr), Nil{}, halt.at(out, tr, e)) : Short(Nil{}, _); {==}
    case Con{+r, +rest} Some{Sn.Session.Step.halt{+out}} _: %Equal.sym(Rf.Bs(), Reqs(tr), Nil{}, halt.at(out, tr, e)) : Short(Con{r, rest}, _); {==}
    case Nil{} Some{Sn.Session.Step.do{+q, +kt}} _: %some.one(Sn.Session.Trace.yield{[q]}, tr, e) : Short(Nil{}, Reqs(_)); {==}
    case Con{+r, +rest} Some{Sn.Session.Step.do{+q, +kt}} Nil{}: K.none.some(Sn.Session.Trace, Short(Con{r, rest}, Reqs(tr)), tr, e)
    case Con{+r, +rest} Some{Sn.Session.Step.do{+q, +kt}} Con{+n, +ns2}:
      +st2 = {Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(kt, r))) : Maybe<&2, Sn.Session.Step>}
      short.next(rest, r, q, tr, Turn(ds, rest, st2, ns2), cons.of(q, Turn(ds, rest, st2, ns2), tr, e), +t => +g => turn.short(ds, rest, st2, ns2, t, g))

def start.with(+ds: Ds(), +n0: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +qs: Rf.Bs(), +k: Nat, h: First(ds, rs, Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Pg.Program.start(i))), qs, k)) ->
  Sigma<&2, &2, Ns(), us => {Sn.Session.gives.of(Some{ds}, us, i, Rf.Take(rs, k)) == Some{Sn.Session.Trace.yield{Rf.Take(qs, 1n+k)}} : MT()}>:
  (+ns, e) = h
  (Con{n0, ns}, e)

def of.asked(m: Maybe<List<&2, Bk.Def>>, ns: Ns(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Sn.Session.Trace, +e: {Sn.Session.gives.of(m, ns, i, rs) == Some{tr} : MT()}, +k: Nat, +l: Rf.Yes(Nat.is_lt(k, Rf.Len(Reqs(tr))))) ->
  Sigma<&2, &2, Ns(), us => {Sn.Session.gives.of(m, us, i, Rf.Take(rs, k)) == Some{Sn.Session.Trace.yield{Rf.Take(Reqs(tr), 1n+k)}} : MT()}>:
  match m ns:
    case Some{+ds} Con{+n0, +ns2}: start.with(ds, n0, i, rs, Reqs(tr), k, turn.asked(ds, rs, Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Pg.Program.start(i))), ns2, tr, e, k, l))
    case Some{+ds} Nil{}: K.none.some(Sn.Session.Trace, Sigma<&2, &2, Ns(), us => {Sn.Session.gives.of(Some{ds}, us, i, Rf.Take(rs, k)) == Some{Sn.Session.Trace.yield{Rf.Take(Reqs(tr), 1n+k)}} : MT()}>, tr, e)
    case None{} Nil{}: K.none.some(Sn.Session.Trace, Sigma<&2, &2, Ns(), us => {Sn.Session.gives.of(None{}, us, i, Rf.Take(rs, k)) == Some{Sn.Session.Trace.yield{Rf.Take(Reqs(tr), 1n+k)}} : MT()}>, tr, e)
    case None{} Con{_, _}: K.none.some(Sn.Session.Trace, Sigma<&2, &2, Ns(), us => {Sn.Session.gives.of(None{}, us, i, Rf.Take(rs, k)) == Some{Sn.Session.Trace.yield{Rf.Take(Reqs(tr), 1n+k)}} : MT()}>, tr, e)

def of.short(m: Maybe<List<&2, Bk.Def>>, ns: Ns(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Sn.Session.Trace, +e: {Sn.Session.gives.of(m, ns, i, rs) == Some{tr} : MT()}) -> Short(rs, Reqs(tr)):
  match m ns:
    case Some{+ds} Con{+n0, +ns2}: turn.short(ds, rs, Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Pg.Program.start(i))), ns2, tr, e)
    case Some{+ds} Nil{}: K.none.some(Sn.Session.Trace, Short(rs, Reqs(tr)), tr, e)
    case None{} Nil{}: K.none.some(Sn.Session.Trace, Short(rs, Reqs(tr)), tr, e)
    case None{} Con{_, _}: K.none.some(Sn.Session.Trace, Short(rs, Reqs(tr)), tr, e)

def asked.at(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Sn.Session.Trace, g: Rf.Gives(p, i, rs, tr), +k: Nat, +l: Rf.Yes(Nat.is_lt(k, Rf.Len(Reqs(tr))))) -> Rf.Gives(p, i, Rf.Take(rs, k), Sn.Session.Trace.yield{Rf.Take(Reqs(tr), 1n+k)}):
  (+ns, +e) = g
  of.asked(Bk.Book.read(p), ns, i, rs, tr, e, k, l)

# LEMMA
def asked(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Sn.Session.Trace, +g: Rf.Gives(p, i, rs, tr)) -> Rf.Asked(p, i, rs, Reqs(tr)):
  +k => +l => asked.at(p, i, rs, tr, g, k, l)

def short(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Sn.Session.Trace, g: Rf.Gives(p, i, rs, tr)) -> Short(rs, Reqs(tr)):
  (+ns, +e) = g
  of.short(Bk.Book.read(p), ns, i, rs, tr, e)
