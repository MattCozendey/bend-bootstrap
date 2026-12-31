# The turns of a run, and what the session says of them
# =====================================================
#
# A role says a request or a result at some place of the run of its program (Turns.at). The law of a role asks for a trace of the
# session of the book there. The two meet in the run of all turns with one number of steps for each: a turn that ended ends so with more.

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf

def Bls() -> Data:
  List<&2, Fl.Block>

def Fun() -> Data:
  Maybe<&2, Fl.Val>

def Rows() -> Data:
  List<&2, T.Bytes()>

# after t turns, whose requests were asked, the function k gets j. n: the steps of each turn; k0, i0: the first turn;
# rs: the responses from there on, and us those that are left
def Turns.at(t: Nat, +n: Nat, +bs: List<&2, Fl.Block>, +k0: Maybe<&2, Fl.Val>, +i0: T.Bytes(), rs: List<&2, T.Bytes()>, +us: List<&2, T.Bytes()>, asked: List<&2, T.Bytes()>, +k: Maybe<&2, Fl.Val>, +j: T.Bytes()) -> Data:
  match t rs asked:
    case 0n +vs Nil{}:
      Gc.And({k0 == k : Maybe<&2, Fl.Val>}, Gc.And({i0 == j : T.Bytes()}, {vs == us : List<&2, T.Bytes()>}))
    case 1n+m Con{+r, rest} Con{+a, more}:
      Hp.Ex(Fl.Val, f => Gc.And({Fs.Flow.turn(n, bs, k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn}, Turns.at(m, n, bs, Some{f}, r, rest, us, more, k, j)))
    case _ _ _:
      Empty

# what Eval says of the session of p, for each trace that q gives, and back
def Sound(+q: Fs.Prog, +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: Rows() -> @+tr: Sn.Session.Trace -> @+m: Nat -> {Fs.Flow.run(m, q, i, rs) == Nu.Trace.end(tr) : Nt.End} ->
    Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

def Complete(+q: Fs.Prog, +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: Rows() -> @+tr: Sn.Session.Trace -> @+ns: List<&2, Nat> -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<Nat, m => {Fs.Flow.run(m, q, i, rs) == Nu.Trace.end(tr) : Nt.End}>

# One number of steps
# -------------------

# a turn that ended after n steps, or after m
def turn.first(+n: Nat, +m: Nat, +bs: Bls(), +k: Fun(), +i: T.Bytes(), +x: Fs.Turn, +e: {Fs.Flow.turn(n, bs, k, i) == x : Fs.Turn}, h: {Rf.Turn.is_more(x) == False{} : Bool}) -> {Fs.Flow.turn(Nat.add(n, m), bs, k, i) == x : Fs.Turn}:
  Equal.trans(Fs.Turn, Fs.Flow.turn(Nat.add(n, m), bs, k, i), Fs.Flow.turn(n, bs, k, i), x,
    Rf.turn.stays(n, m, bs, k, i, (%Equal.sym(Fs.Turn, Fs.Flow.turn(n, bs, k, i), x, e) : {Rf.Turn.is_more(_) == False{} : Bool}; h)), e)

def turn.last(+n: Nat, +m: Nat, +bs: Bls(), +k: Fun(), +i: T.Bytes(), +x: Fs.Turn, e: {Fs.Flow.turn(m, bs, k, i) == x : Fs.Turn}, h: {Rf.Turn.is_more(x) == False{} : Bool}) -> {Fs.Flow.turn(Nat.add(n, m), bs, k, i) == x : Fs.Turn}:
  %K.add.comm(m, n) : {Fs.Flow.turn(_, bs, k, i) == x : Fs.Turn}
  turn.first(m, n, bs, k, i, x, e, h)

# a turn has one end
def turn.one(+n: Nat, +m: Nat, +bs: Bls(), +k: Fun(), +i: T.Bytes(), +x: Fs.Turn, e: {Fs.Flow.turn(n, bs, k, i) == x : Fs.Turn}, hx: {Rf.Turn.is_more(x) == False{} : Bool}, hm: {Rf.Turn.is_more(Fs.Flow.turn(m, bs, k, i)) == False{} : Bool}) -> {Fs.Flow.turn(m, bs, k, i) == x : Fs.Turn}:
  K.sym_trans(Fs.Turn, Fs.Flow.turn(Nat.add(n, m), bs, k, i), Fs.Flow.turn(m, bs, k, i), x, turn.last(n, m, bs, k, i, Fs.Flow.turn(m, bs, k, i), {==}, hm), turn.first(n, m, bs, k, i, x, e, hx))

# From a place to the trace
# -------------------------

def turns.halt(rs: Rows(), +out: T.Bytes(), +n: Nat, +bs: Bls()) -> {Fs.Flow.turns(rs, Fs.Turn.halt{out}, n, bs) == Nt.End.halt{Nil{}, out} : Nt.End}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def take.none(rs: Rows()) -> {List.take(&2, T.Bytes(), rs, 0n) == Nil{} : Rows()}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def halt.start(+n: Nat, +m: Nat, +bs: Bls(), +k0: Fun(), +i0: T.Bytes(), +rs: Rows(), +k: Fun(), +j: T.Bytes(), +out: T.Bytes(), ek: {k0 == k : Fun()}, ej: {i0 == j : T.Bytes()}, e: {Fs.Flow.turn(m, bs, k, j) == Fs.Turn.halt{out} : Fs.Turn}) ->
  {Fs.Flow.turns(rs, Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.halt{Nil{}, out} : Nt.End}:
  %Equal.sym(Fun(), k0, k, ek) : {Fs.Flow.turns(rs, Fs.Flow.turn(Nat.add(n, m), bs, _, i0), Nat.add(n, m), bs) == Nt.End.halt{Nil{}, out} : Nt.End}
  %Equal.sym(T.Bytes(), i0, j, ej) : {Fs.Flow.turns(rs, Fs.Flow.turn(Nat.add(n, m), bs, k, _), Nat.add(n, m), bs) == Nt.End.halt{Nil{}, out} : Nt.End}
  %Equal.sym(Fs.Turn, Fs.Flow.turn(Nat.add(n, m), bs, k, j), Fs.Turn.halt{out}, turn.last(n, m, bs, k, j, Fs.Turn.halt{out}, e, {==})) : {Fs.Flow.turns(rs, _, Nat.add(n, m), bs) == Nt.End.halt{Nil{}, out} : Nt.End}
  turns.halt(rs, out, Nat.add(n, m), bs)

def ask.start(+n: Nat, +m: Nat, +bs: Bls(), +k0: Fun(), +i0: T.Bytes(), +rs: Rows(), +k: Fun(), +j: T.Bytes(), +a: T.Bytes(), +f: Fl.Val, ek: {k0 == k : Fun()}, ej: {i0 == j : T.Bytes()}, e: {Fs.Flow.turn(m, bs, k, j) == Fs.Turn.ask{a, f} : Fs.Turn}) ->
  {Fs.Flow.turns(List.take(&2, T.Bytes(), rs, 0n), Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.yield{[a]} : Nt.End}:
  %Equal.sym(Fun(), k0, k, ek) : {Fs.Flow.turns(List.take(&2, T.Bytes(), rs, 0n), Fs.Flow.turn(Nat.add(n, m), bs, _, i0), Nat.add(n, m), bs) == Nt.End.yield{[a]} : Nt.End}
  %Equal.sym(T.Bytes(), i0, j, ej) : {Fs.Flow.turns(List.take(&2, T.Bytes(), rs, 0n), Fs.Flow.turn(Nat.add(n, m), bs, k, _), Nat.add(n, m), bs) == Nt.End.yield{[a]} : Nt.End}
  %Equal.sym(Fs.Turn, Fs.Flow.turn(Nat.add(n, m), bs, k, j), Fs.Turn.ask{a, f}, turn.last(n, m, bs, k, j, Fs.Turn.ask{a, f}, e, {==})) : {Fs.Flow.turns(List.take(&2, T.Bytes(), rs, 0n), _, Nat.add(n, m), bs) == Nt.End.yield{[a]} : Nt.End}
  %Equal.sym(Rows(), List.take(&2, T.Bytes(), rs, 0n), Nil{}, take.none(rs)) : {Fs.Flow.turns(_, Fs.Turn.ask{a, f}, Nat.add(n, m), bs) == Nt.End.yield{[a]} : Nt.End}
  {==}

# one turn more before
def turns.after(+n: Nat, +m: Nat, +bs: Bls(), +k0: Fun(), +i0: T.Bytes(), +r: T.Bytes(), +rest: Rows(), +a: T.Bytes(), +f: Fl.Val, +x: Nt.End, e: {Fs.Flow.turn(n, bs, k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn},
  h: {Fs.Flow.turns(rest, Fs.Flow.turn(Nat.add(n, m), bs, Some{f}, r), Nat.add(n, m), bs) == x : Nt.End}) -> {Fs.Flow.turns(Con{r, rest}, Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.after(a, x) : Nt.End}:
  %Equal.sym(Fs.Turn, Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Fs.Turn.ask{a, f}, turn.first(n, m, bs, k0, i0, Fs.Turn.ask{a, f}, e, {==})) : {Fs.Flow.turns(Con{r, rest}, _, Nat.add(n, m), bs) == Nt.End.after(a, x) : Nt.End}
  Equal.cong(Nt.End, Nt.End, y => Nt.End.after(a, y), Fs.Flow.turns(rest, Fs.Flow.turn(Nat.add(n, m), bs, Some{f}, r), Nat.add(n, m), bs), x, h)

# a run whose turn at a place ends with a result
def halt.turns(t: Nat, +n: Nat, +m: Nat, +bs: Bls(), +k0: Fun(), +i0: T.Bytes(), rs: Rows(), +us: Rows(), asked: Rows(), +k: Fun(), +j: T.Bytes(), +out: T.Bytes(), h: Turns.at(t, n, bs, k0, i0, rs, us, asked, k, j), +e: {Fs.Flow.turn(m, bs, k, j) == Fs.Turn.halt{out} : Fs.Turn}) ->
  {Fs.Flow.turns(rs, Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.halt{asked, out} : Nt.End}:
  match t rs asked h:
    case 0n +vs Nil{} Tuple{ek, Tuple{ej, _}}:
      halt.start(n, m, bs, k0, i0, vs, k, j, out, ek, ej, e)
    case 1n+(+t1) Con{+r, +rest} Con{+a, +more} Tuple{+f, Tuple{g, h1}}:
      turns.after(n, m, bs, k0, i0, r, rest, a, f, Nt.End.halt{more, out}, g, halt.turns(t1, n, m, bs, Some{f}, r, rest, us, more, k, j, out, h1, e))
    case 0n +rs0 Con{+a1, +as1} h0:
      Empty.absurd({Fs.Flow.turns(rs0, Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.halt{Con{a1, as1}, out} : Nt.End}, h0)
    case 1n+_ Nil{} +as0 h0:
      Empty.absurd({Fs.Flow.turns(Nil{}, Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.halt{as0, out} : Nt.End}, h0)
    case 1n+_ Con{+r1, +rs1} Nil{} h0:
      Empty.absurd({Fs.Flow.turns(Con{r1, rs1}, Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.halt{Nil{}, out} : Nt.End}, h0)

# the same for a request: with the responses so far
def ask.turns(t: Nat, +n: Nat, +m: Nat, +bs: Bls(), +k0: Fun(), +i0: T.Bytes(), rs: Rows(), +us: Rows(), asked: Rows(), +k: Fun(), +j: T.Bytes(), +a: T.Bytes(), +f: Fl.Val, h: Turns.at(t, n, bs, k0, i0, rs, us, asked, k, j), +e: {Fs.Flow.turn(m, bs, k, j) == Fs.Turn.ask{a, f} : Fs.Turn}) ->
  {Fs.Flow.turns(List.take(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.yield{List.append(&2, T.Bytes(), asked, [a])} : Nt.End}:
  match t rs asked h:
    case 0n +vs Nil{} Tuple{ek, Tuple{ej, _}}:
      ask.start(n, m, bs, k0, i0, vs, k, j, a, f, ek, ej, e)
    case 1n+(+t1) Con{+r, +rest} Con{+b, +more} Tuple{+g, Tuple{e1, h1}}:
      turns.after(n, m, bs, k0, i0, r, List.take(&2, T.Bytes(), rest, List.length(&2, T.Bytes(), more)), b, g, Nt.End.yield{List.append(&2, T.Bytes(), more, [a])}, e1, ask.turns(t1, n, m, bs, Some{g}, r, rest, us, more, k, j, a, f, h1, e))
    case 0n +rs0 Con{+a1, +as1} h0:
      Empty.absurd({Fs.Flow.turns(List.take(&2, T.Bytes(), rs0, List.length(&2, T.Bytes(), Con{a1, as1})), Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.yield{List.append(&2, T.Bytes(), Con{a1, as1}, [a])} : Nt.End}, h0)
    case 1n+_ Nil{} +as0 h0:
      Empty.absurd({Fs.Flow.turns(List.take(&2, T.Bytes(), Nil{}, List.length(&2, T.Bytes(), as0)), Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.yield{List.append(&2, T.Bytes(), as0, [a])} : Nt.End}, h0)
    case 1n+_ Con{+r1, +rs1} Nil{} h0:
      Empty.absurd({Fs.Flow.turns(List.take(&2, T.Bytes(), Con{r1, rs1}, List.length(&2, T.Bytes(), Nil{})), Fs.Flow.turn(Nat.add(n, m), bs, k0, i0), Nat.add(n, m), bs) == Nt.End.yield{List.append(&2, T.Bytes(), Nil{}, [a])} : Nt.End}, h0)

# LAW: the program ends with out at a place whose requests were asked. Then the session does (End.is_right of ../../../Pair/role.bend)
def halt.gives(+q: Fs.Prog, +p: T.Bytes(), sound: Sound(q, p), +t: Nat, +n: Nat, +m: Nat, +i: T.Bytes(), +rs: Rows(), +us: Rows(), +asked: Rows(), +k: Fun(), +j: T.Bytes(), +out: T.Bytes(),
  h: Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j), e: {Fs.Flow.turn(m, Fs.Prog.blocks(q), k, j) == Fs.Turn.halt{out} : Fs.Turn}) -> Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{Sn.Session.Trace.halt{asked, out}} : Maybe<&2, Sn.Session.Trace>}>:
  sound(i, rs, Sn.Session.Trace.halt{asked, out}, Nat.add(n, m), halt.turns(t, n, m, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j, out, h, e))

# LAW: it asks for a there. Then the session does, when it has the responses so far (Told.ask)
def ask.gives(+q: Fs.Prog, +p: T.Bytes(), sound: Sound(q, p), +t: Nat, +n: Nat, +m: Nat, +i: T.Bytes(), +rs: Rows(), +us: Rows(), +asked: Rows(), +k: Fun(), +j: T.Bytes(), +a: T.Bytes(), +f: Fl.Val,
  h: Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j), e: {Fs.Flow.turn(m, Fs.Prog.blocks(q), k, j) == Fs.Turn.ask{a, f} : Fs.Turn}) ->
  Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, List.take(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), ns) == Some{Sn.Session.Trace.yield{List.append(&2, T.Bytes(), asked, [a])}} : Maybe<&2, Sn.Session.Trace>}>:
  sound(i, List.take(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), Sn.Session.Trace.yield{List.append(&2, T.Bytes(), asked, [a])}, Nat.add(n, m), ask.turns(t, n, m, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j, a, f, h, e))

# From the trace to each place
# ----------------------------

def End.trace(e: Nt.End) -> Sn.Session.Trace:
  match e:
    case Nt.End.halt{reqs, out}:
      Sn.Session.Trace.halt{reqs, out}
    case Nt.End.yield{reqs}:
      Sn.Session.Trace.yield{reqs}
    case _:
      Sn.Session.Trace.yield{Nil{}}

def End.is_trace(e: Nt.End) -> Bool:
  match e:
    case Nt.End.halt{_, _}:
      True{}
    case Nt.End.yield{_}:
      True{}
    case _:
      False{}

def trace.back(tr: Sn.Session.Trace) -> {End.trace(Nu.Trace.end(tr)) == tr : Sn.Session.Trace}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def trace.is(tr: Sn.Session.Trace) -> {End.is_trace(Nu.Trace.end(tr)) == True{} : Bool}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def trace.of(+e: Nt.End, +tr: Sn.Session.Trace, h: {e == Nu.Trace.end(tr) : Nt.End}) -> {tr == End.trace(e) : Sn.Session.Trace}:
  Equal.sym(Sn.Session.Trace, End.trace(e), tr, Equal.trans(Sn.Session.Trace, End.trace(e), End.trace(Nu.Trace.end(tr)), tr, Equal.cong(Nt.End, Sn.Session.Trace, x => End.trace(x), e, Nu.Trace.end(tr), h), trace.back(tr)))

def end.is(+e: Nt.End, +tr: Sn.Session.Trace, h: {e == Nu.Trace.end(tr) : Nt.End}) -> {End.is_trace(e) == True{} : Bool}:
  Equal.trans(Bool, End.is_trace(e), End.is_trace(Nu.Trace.end(tr)), True{}, Equal.cong(Nt.End, Bool, x => End.is_trace(x), e, Nu.Trace.end(tr), h), trace.is(tr))

def is.more(e: Nt.End, h: {End.is_trace(e) == True{} : Bool}) -> {Rf.End.is_more(e) == False{} : Bool}:
  match e h:
    case Nt.End.halt{_, _} _:
      {==}
    case Nt.End.yield{_} _:
      {==}
    case Nt.End.memory{} f0:
      K.ff({Rf.End.is_more(Nt.End.memory{}) == False{} : Bool}, f0)
    case Nt.End.none{} f0:
      K.ff({Rf.End.is_more(Nt.End.none{}) == False{} : Bool}, f0)
    case Nt.End.trap{} f0:
      K.ff({Rf.End.is_more(Nt.End.trap{}) == False{} : Bool}, f0)
    case Nt.End.wrong{} f0:
      K.ff({Rf.End.is_more(Nt.End.wrong{}) == False{} : Bool}, f0)
    case Nt.End.more{} f0:
      K.ff({Rf.End.is_more(Nt.End.more{}) == False{} : Bool}, f0)

# the turn x at a place ends as the trace tr says: us: the responses that are left there, asked: the requests before
def Ended(+tr: Sn.Session.Trace, us: Rows(), +asked: Rows(), x: Fs.Turn) -> Data:
  match us x:
    case _ Fs.Turn.halt{out}:
      {tr == Sn.Session.Trace.halt{asked, out} : Sn.Session.Trace}
    case Nil{} Fs.Turn.ask{a, _}:
      {tr == Sn.Session.Trace.yield{List.append(&2, T.Bytes(), asked, [a])} : Sn.Session.Trace}
    case Con{_, _} Fs.Turn.ask{_, _}:
      Unit
    case _ _:
      Empty

def Trace.push(a: T.Bytes(), tr: Sn.Session.Trace) -> Sn.Session.Trace:
  match tr:
    case Sn.Session.Trace.halt{reqs, out}:
      Sn.Session.Trace.halt{Con{a, reqs}, out}
    case Sn.Session.Trace.yield{reqs}:
      Sn.Session.Trace.yield{Con{a, reqs}}

# the rest of a run that says a trace says one, too
def Later(+a: T.Bytes(), +e: Nt.End, +tr: Sn.Session.Trace) -> Data:
  Hp.Ex(Sn.Session.Trace, t => Gc.And({e == Nu.Trace.end(t) : Nt.End}, {tr == Trace.push(a, t) : Sn.Session.Trace}))

def later(+a: T.Bytes(), e: Nt.End, +tr: Sn.Session.Trace, h: {Nt.End.after(a, e) == Nu.Trace.end(tr) : Nt.End}) -> Later(a, e, tr):
  match e h:
    case Nt.End.halt{+reqs, +out} g:
      (Sn.Session.Trace.halt{reqs, out}, ({==}, trace.of(Nt.End.halt{Con{a, reqs}, out}, tr, g)))
    case Nt.End.yield{+reqs} g:
      (Sn.Session.Trace.yield{reqs}, ({==}, trace.of(Nt.End.yield{Con{a, reqs}}, tr, g)))
    case Nt.End.memory{} g:
      K.ff(Later(a, Nt.End.memory{}, tr), end.is(Nt.End.memory{}, tr, g))
    case Nt.End.none{} g:
      K.ff(Later(a, Nt.End.none{}, tr), end.is(Nt.End.none{}, tr, g))
    case Nt.End.trap{} g:
      K.ff(Later(a, Nt.End.trap{}, tr), end.is(Nt.End.trap{}, tr, g))
    case Nt.End.wrong{} g:
      K.ff(Later(a, Nt.End.wrong{}, tr), end.is(Nt.End.wrong{}, tr, g))
    case Nt.End.more{} g:
      K.ff(Later(a, Nt.End.more{}, tr), end.is(Nt.End.more{}, tr, g))

def push.cong(+a: T.Bytes(), +tr: Sn.Session.Trace, +t: Sn.Session.Trace, +u: Sn.Session.Trace, e: {tr == Trace.push(a, t) : Sn.Session.Trace}, g: {t == u : Sn.Session.Trace}) -> {tr == Trace.push(a, u) : Sn.Session.Trace}:
  Equal.trans(Sn.Session.Trace, tr, Trace.push(a, t), Trace.push(a, u), e, Equal.cong(Sn.Session.Trace, Sn.Session.Trace, x => Trace.push(a, x), t, u, g))

def ended.push(+a: T.Bytes(), +tr: Sn.Session.Trace, +t: Sn.Session.Trace, us: Rows(), +asked: Rows(), x: Fs.Turn, e: {tr == Trace.push(a, t) : Sn.Session.Trace}, h: Ended(t, us, asked, x)) -> Ended(tr, us, Con{a, asked}, x):
  match us x h:
    case Nil{} Fs.Turn.halt{+out} g:
      push.cong(a, tr, t, Sn.Session.Trace.halt{asked, out}, e, g)
    case Con{_, _} Fs.Turn.halt{+out} g:
      push.cong(a, tr, t, Sn.Session.Trace.halt{asked, out}, e, g)
    case Nil{} Fs.Turn.ask{+b, _} g:
      push.cong(a, tr, t, Sn.Session.Trace.yield{List.append(&2, T.Bytes(), asked, [b])}, e, g)
    case Con{_, _} Fs.Turn.ask{_, _} _:
      Unit{}
    case Nil{} Fs.Turn.none{} f0:
      Empty.absurd(Ended(tr, Nil{}, Con{a, asked}, Fs.Turn.none{}), f0)
    case Nil{} Fs.Turn.wrong{} f0:
      Empty.absurd(Ended(tr, Nil{}, Con{a, asked}, Fs.Turn.wrong{}), f0)
    case Nil{} Fs.Turn.more{} f0:
      Empty.absurd(Ended(tr, Nil{}, Con{a, asked}, Fs.Turn.more{}), f0)
    case Con{+r1, +rs1} Fs.Turn.none{} f0:
      Empty.absurd(Ended(tr, Con{r1, rs1}, Con{a, asked}, Fs.Turn.none{}), f0)
    case Con{+r1, +rs1} Fs.Turn.wrong{} f0:
      Empty.absurd(Ended(tr, Con{r1, rs1}, Con{a, asked}, Fs.Turn.wrong{}), f0)
    case Con{+r1, +rs1} Fs.Turn.more{} f0:
      Empty.absurd(Ended(tr, Con{r1, rs1}, Con{a, asked}, Fs.Turn.more{}), f0)

def ended.first(rs: Rows(), x: Fs.Turn, +n: Nat, +bs: Bls(), +tr: Sn.Session.Trace, e: {Fs.Flow.turns(rs, x, n, bs) == Nu.Trace.end(tr) : Nt.End}) -> Ended(tr, rs, Nil{}, x):
  match rs x e:
    case Nil{} Fs.Turn.halt{+out} g:
      trace.of(Nt.End.halt{Nil{}, out}, tr, g)
    case Con{_, _} Fs.Turn.halt{+out} g:
      trace.of(Nt.End.halt{Nil{}, out}, tr, g)
    case Nil{} Fs.Turn.ask{+a, _} g:
      trace.of(Nt.End.yield{[a]}, tr, g)
    case Con{_, _} Fs.Turn.ask{_, _} _:
      Unit{}
    case Nil{} Fs.Turn.none{} g:
      K.ff(Ended(tr, Nil{}, Nil{}, Fs.Turn.none{}), end.is(Nt.End.none{}, tr, g))
    case Nil{} Fs.Turn.wrong{} g:
      K.ff(Ended(tr, Nil{}, Nil{}, Fs.Turn.wrong{}), end.is(Nt.End.wrong{}, tr, g))
    case Nil{} Fs.Turn.more{} g:
      K.ff(Ended(tr, Nil{}, Nil{}, Fs.Turn.more{}), end.is(Nt.End.more{}, tr, g))
    case Con{+r1, +rs1} Fs.Turn.none{} g:
      K.ff(Ended(tr, Con{r1, rs1}, Nil{}, Fs.Turn.none{}), end.is(Nt.End.none{}, tr, g))
    case Con{+r1, +rs1} Fs.Turn.wrong{} g:
      K.ff(Ended(tr, Con{r1, rs1}, Nil{}, Fs.Turn.wrong{}), end.is(Nt.End.wrong{}, tr, g))
    case Con{+r1, +rs1} Fs.Turn.more{} g:
      K.ff(Ended(tr, Con{r1, rs1}, Nil{}, Fs.Turn.more{}), end.is(Nt.End.more{}, tr, g))

def ended.start(+m: Nat, +bs: Bls(), +k0: Fun(), +i0: T.Bytes(), +rs: Rows(), +us: Rows(), +k: Fun(), +j: T.Bytes(), +tr: Sn.Session.Trace, e: {Fs.Flow.turns(rs, Fs.Flow.turn(m, bs, k0, i0), m, bs) == Nu.Trace.end(tr) : Nt.End},
  ek: {k0 == k : Fun()}, ej: {i0 == j : T.Bytes()}, eu: {rs == us : Rows()}) -> Ended(tr, us, Nil{}, Fs.Flow.turn(m, bs, k, j)):
  %ek : Ended(tr, us, Nil{}, Fs.Flow.turn(m, bs, _, j))
  %ej : Ended(tr, us, Nil{}, Fs.Flow.turn(m, bs, k0, _))
  %eu : Ended(tr, _, Nil{}, Fs.Flow.turn(m, bs, k0, i0))
  ended.first(rs, Fs.Flow.turn(m, bs, k0, i0), m, bs, tr, e)

# the first turn of a run that says a trace asks for a, when it does so with n steps: what is left says the rest
def next.of(+n: Nat, +m: Nat, +bs: Bls(), +k0: Fun(), +i0: T.Bytes(), +r: T.Bytes(), +rest: Rows(), +a: T.Bytes(), +f: Fl.Val, +tr: Sn.Session.Trace, g: {Fs.Flow.turn(n, bs, k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn},
  +e: {Fs.Flow.turns(Con{r, rest}, Fs.Flow.turn(m, bs, k0, i0), m, bs) == Nu.Trace.end(tr) : Nt.End}) -> Later(a, Fs.Flow.turns(rest, Fs.Flow.turn(m, bs, Some{f}, r), m, bs), tr):
  +x = Fs.Flow.turn(m, bs, k0, i0)
  +s = {turn.one(n, m, bs, k0, i0, Fs.Turn.ask{a, f}, g, {==}, Rf.turns.more(Con{r, rest}, x, m, bs, is.more(Fs.Flow.turns(Con{r, rest}, x, m, bs), end.is(Fs.Flow.turns(Con{r, rest}, x, m, bs), tr, e)))) : {Fs.Flow.turn(m, bs, k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn}}
  later(a, Fs.Flow.turns(rest, Fs.Flow.turn(m, bs, Some{f}, r), m, bs), tr, (%s : {Fs.Flow.turns(Con{r, rest}, _, m, bs) == Nu.Trace.end(tr) : Nt.End}; e))

def ended.next(+m: Nat, +bs: Bls(), +us: Rows(), +a: T.Bytes(), +more: Rows(), +k: Fun(), +j: T.Bytes(), +x: Nt.End, +tr: Sn.Session.Trace, l: Later(a, x, tr),
  ih: @+t: Sn.Session.Trace -> {x == Nu.Trace.end(t) : Nt.End} -> Ended(t, us, more, Fs.Flow.turn(m, bs, k, j))) -> Ended(tr, us, Con{a, more}, Fs.Flow.turn(m, bs, k, j)):
  (+t, (e, g)) = l
  ended.push(a, tr, t, us, more, Fs.Flow.turn(m, bs, k, j), g, ih(t, e))

# m steps are enough for each turn of the run. n: the steps of the turns before the place
def ended(t: Nat, +n: Nat, +m: Nat, +bs: Bls(), +k0: Fun(), +i0: T.Bytes(), rs: Rows(), +us: Rows(), asked: Rows(), +k: Fun(), +j: T.Bytes(), +tr: Sn.Session.Trace, h: Turns.at(t, n, bs, k0, i0, rs, us, asked, k, j),
  e: {Fs.Flow.turns(rs, Fs.Flow.turn(m, bs, k0, i0), m, bs) == Nu.Trace.end(tr) : Nt.End}) -> Ended(tr, us, asked, Fs.Flow.turn(m, bs, k, j)):
  match t rs asked h e:
    case 0n +vs Nil{} Tuple{ek, Tuple{ej, eu}} e0:
      ended.start(m, bs, k0, i0, vs, us, k, j, tr, e0, ek, ej, eu)
    case 1n+(+t1) Con{+r, +rest} Con{+a, +more} Tuple{+f, Tuple{g, +h1}} e0:
      ended.next(m, bs, us, a, more, k, j, Fs.Flow.turns(rest, Fs.Flow.turn(m, bs, Some{f}, r), m, bs), tr, next.of(n, m, bs, k0, i0, r, rest, a, f, tr, g, e0), +t2 => e2 => ended(t1, n, m, bs, Some{f}, r, rest, us, more, k, j, t2, h1, e2))
    case 0n +rs0 Con{+a1, +as1} h0 _:
      Empty.absurd(Ended(tr, us, Con{a1, as1}, Fs.Flow.turn(m, bs, k, j)), h0)
    case 1n+_ Nil{} +as0 h0 _:
      Empty.absurd(Ended(tr, us, as0, Fs.Flow.turn(m, bs, k, j)), h0)
    case 1n+_ Con{+r1, +rs1} Nil{} h0 _:
      Empty.absurd(Ended(tr, us, Nil{}, Fs.Flow.turn(m, bs, k, j)), h0)

# each place that the run of q with the input i and the responses rs comes to ends its turn after m steps, as the trace says
def Places(+q: Fs.Prog, +i: T.Bytes(), +rs: Rows(), +tr: Sn.Session.Trace, +m: Nat) -> Type:
  @+t: Nat -> @+n: Nat -> @+us: Rows() -> @+asked: Rows() -> @+k: Fun() -> @+j: T.Bytes() -> Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j) -> Ended(tr, us, asked, Fs.Flow.turn(m, Fs.Prog.blocks(q), k, j))

def places.of(+q: Fs.Prog, +i: T.Bytes(), +rs: Rows(), +tr: Sn.Session.Trace, h: Sigma<Nat, m => {Fs.Flow.run(m, q, i, rs) == Nu.Trace.end(tr) : Nt.End}>) -> Sigma<Nat, m => Places(q, i, rs, tr, m)>:
  (+m, +e) = h
  (m, +t => +n => +us => +asked => +k => +j => at => ended(t, n, m, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j, tr, at, e))

# LAW: the session says a trace. Then one number of steps is enough for all turns
def gives.places(+q: Fs.Prog, +p: T.Bytes(), complete: Complete(q, p), +i: T.Bytes(), +rs: Rows(), +ns: List<&2, Nat>, +tr: Sn.Session.Trace, h: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Sigma<Nat, m => Places(q, i, rs, tr, m)>:
  places.of(q, i, rs, tr, complete(i, rs, tr, ns, h))
