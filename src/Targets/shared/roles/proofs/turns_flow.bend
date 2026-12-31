# The turns of a role and the run of its program
# ==============================================
#
# Turns.at (state.bend) goes from the first turn to the one at hand. Flow.run goes over all turns, with one number of steps for each. FACTS halts, asks: from
# Turns.at and the end of the turn at hand to the end of the run. FACT back: from the end of the run, with N steps for each turn, to each turn.

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Naive/proofs/sessions.bend as Se
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ./state.bend as St

def Bls() -> Data:
  List<&2, Fl.Block>

def Bs() -> Data:
  List<&2, T.Bytes()>

def Fn() -> Data:
  Maybe<&2, Fl.Val>

def app(xs: Bs(), ys: Bs()) -> Bs():
  List.append(&2, T.Bytes(), xs, ys)

def Turn(+n: Nat, +bs: Bls(), +k: Fn(), +i: T.Bytes()) -> Fs.Turn:
  Fs.Flow.turn(n, bs, k, i)

# the run from the turn of k on i
def Run(+n: Nat, +bs: Bls(), +k: Fn(), +i: T.Bytes(), +rs: Bs()) -> Nt.End:
  Fs.Flow.turns(rs, Turn(n, bs, k, i), n, bs)

def At(+t: Nat, +n: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), +rs: Bs(), +us: Bs(), +asked: Bs(), +k: Fn(), +j: T.Bytes()) -> Data:
  St.Turns.at(t, n, bs, k0, i0, rs, us, asked, k, j)

def Next(+m: Nat, +n: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: Bs(), +us: Bs(), +a: T.Bytes(), +more: Bs(), +k: Fn(), +j: T.Bytes()) -> Data:
  Hp.Ex(Fl.Val, f => Gc.And({Turn(n, bs, k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn}, At(m, n, bs, Some{f}, r, rest, us, more, k, j)))

# the end e after the requests of asked
def Pre(asked: Bs(), e: Nt.End) -> Nt.End:
  match asked:
    case Nil{}:
      e
    case Con{a, rest}:
      Nt.End.after(a, Pre(rest, e))

# Going on
# --------

def join.zero(+n: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), +rs: Bs(), +us: Bs(), +k: Fn(), +j: T.Bytes(), h: Gc.And({k0 == k : Fn()}, Gc.And({i0 == j : T.Bytes()}, {rs == us : Bs()}))) -> {Run(n, bs, k0, i0, rs) == Run(n, bs, k, j, us) : Nt.End}:
  (a, (b, c)) = h
  %a : {Run(n, bs, k0, i0, rs) == Run(n, bs, _, j, us) : Nt.End}
  %b : {Run(n, bs, k0, i0, rs) == Run(n, bs, k0, _, us) : Nt.End}
  %c : {Run(n, bs, k0, i0, rs) == Run(n, bs, k0, i0, _) : Nt.End}
  {==}

def join.next(+m: Nat, +n: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: Bs(), +us: Bs(), +a: T.Bytes(), +more: Bs(), +k: Fn(), +j: T.Bytes(), h: Next(m, n, bs, k0, i0, r, rest, us, a, more, k, j),
  ih: @+f: Fl.Val -> At(m, n, bs, Some{f}, r, rest, us, more, k, j) -> {Run(n, bs, Some{f}, r, rest) == Pre(more, Run(n, bs, k, j, us)) : Nt.End}) -> {Run(n, bs, k0, i0, Con{r, rest}) == Pre(Con{a, more}, Run(n, bs, k, j, us)) : Nt.End}:
  (+f, (e, g)) = h
  %Equal.sym(Fs.Turn, Turn(n, bs, k0, i0), Fs.Turn.ask{a, f}, e) : {Fs.Flow.turns(Con{r, rest}, _, n, bs) == Pre(Con{a, more}, Run(n, bs, k, j, us)) : Nt.End}
  Equal.cong(Nt.End, Nt.End, x => Nt.End.after(a, x), Run(n, bs, Some{f}, r, rest), Pre(more, Run(n, bs, k, j, us)), ih(f)(g))

# FACT: the run from the first turn is that from the turn at hand, after the requests
def join(t: Nat, +n: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), rs: Bs(), +us: Bs(), asked: Bs(), +k: Fn(), +j: T.Bytes(), h: At(t, n, bs, k0, i0, rs, us, asked, k, j)) -> {Run(n, bs, k0, i0, rs) == Pre(asked, Run(n, bs, k, j, us)) : Nt.End}:
  match t rs asked:
    case 0n +rs Nil{}:
      join.zero(n, bs, k0, i0, rs, us, k, j, h)
    case 0n +rs Con{+a, +more}:
      Empty.absurd({Run(n, bs, k0, i0, rs) == Pre(Con{a, more}, Run(n, bs, k, j, us)) : Nt.End}, h)
    case 1n+(+m) Nil{} +asked:
      Empty.absurd({Run(n, bs, k0, i0, Nil{}) == Pre(asked, Run(n, bs, k, j, us)) : Nt.End}, h)
    case 1n+(+m) Con{+r, +rest} Nil{}:
      Empty.absurd({Run(n, bs, k0, i0, Con{r, rest}) == Run(n, bs, k, j, us) : Nt.End}, h)
    case 1n+(+m) Con{+r, +rest} Con{+a, +more}:
      join.next(m, n, bs, k0, i0, r, rest, us, a, more, k, j, h, +f => g => join(m, n, bs, Some{f}, r, rest, us, more, k, j, g))

# Other numbers of steps
# ----------------------

def more.not(+a: T.Bytes(), +f: Fl.Val) -> {Rf.Turn.is_more(Fs.Turn.ask{a, f}) == False{} : Bool}:
  {==}

def ask.stays(+n: Nat, +p: Nat, +bs: Bls(), +k: Fn(), +i: T.Bytes(), +u: Fs.Turn, +z: {Rf.Turn.is_more(u) == False{} : Bool}, +e: {Turn(n, bs, k, i) == u : Fs.Turn}) -> {Turn(Nat.add(n, p), bs, k, i) == u : Fs.Turn}:
  Equal.trans(Fs.Turn, Turn(Nat.add(n, p), bs, k, i), Turn(n, bs, k, i), u, Rf.turn.stays(n, p, bs, k, i, (%Equal.sym(Fs.Turn, Turn(n, bs, k, i), u, e) : {Rf.Turn.is_more(_) == False{} : Bool}; z)), e)

def raise.next(+m: Nat, +n: Nat, +p: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: Bs(), +us: Bs(), +a: T.Bytes(), +more: Bs(), +k: Fn(), +j: T.Bytes(), h: Next(m, n, bs, k0, i0, r, rest, us, a, more, k, j),
  ih: @+f: Fl.Val -> At(m, n, bs, Some{f}, r, rest, us, more, k, j) -> At(m, Nat.add(n, p), bs, Some{f}, r, rest, us, more, k, j)) -> Next(m, Nat.add(n, p), bs, k0, i0, r, rest, us, a, more, k, j):
  (+f, (e, g)) = h
  (f, (ask.stays(n, p, bs, k0, i0, Fs.Turn.ask{a, f}, {==}, e), ih(f)(g)))

# FACT: more steps for each turn change nothing
def raise(t: Nat, +n: Nat, +p: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), rs: Bs(), +us: Bs(), asked: Bs(), +k: Fn(), +j: T.Bytes(), h: At(t, n, bs, k0, i0, rs, us, asked, k, j)) -> At(t, Nat.add(n, p), bs, k0, i0, rs, us, asked, k, j):
  match t rs asked:
    case 0n +rs Nil{}:
      h
    case 0n +rs Con{+a, +more}:
      h
    case 1n+(+m) Nil{} +asked:
      h
    case 1n+(+m) Con{+r, +rest} Nil{}:
      h
    case 1n+(+m) Con{+r, +rest} Con{+a, +more}:
      raise.next(m, n, p, bs, k0, i0, r, rest, us, a, more, k, j, h, +f => g => raise(m, n, p, bs, Some{f}, r, rest, us, more, k, j, g))

# two turns that end are one
def one(+n: Nat, +p: Nat, +bs: Bls(), +k: Fn(), +i: T.Bytes(), +u: Fs.Turn, +z: {Rf.Turn.is_more(u) == False{} : Bool}, +e: {Turn(n, bs, k, i) == u : Fs.Turn}, +w: {Rf.Turn.is_more(Turn(p, bs, k, i)) == False{} : Bool}) -> {Turn(p, bs, k, i) == u : Fs.Turn}:
  Equal.trans(Fs.Turn, Turn(p, bs, k, i), Turn(Nat.add(p, n), bs, k, i), u, Equal.sym(Fs.Turn, Turn(Nat.add(p, n), bs, k, i), Turn(p, bs, k, i), Rf.turn.stays(p, n, bs, k, i, w)),
    (%K.add.comm(n, p) : {Turn(_, bs, k, i) == u : Fs.Turn}; ask.stays(n, p, bs, k, i, u, z, e)))

def Ends(+e: Nt.End) -> Data:
  {Rf.End.is_more(e) == False{} : Bool}

def align.with(+m: Nat, +p: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: Bs(), +us: Bs(), +a: T.Bytes(), +more: Bs(), +k: Fn(), +j: T.Bytes(), +f: Fl.Val, +e: {Turn(p, bs, k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn}, +w: Ends(Run(p, bs, k0, i0, Con{r, rest})),
  ih: Ends(Run(p, bs, Some{f}, r, rest)) -> At(m, p, bs, Some{f}, r, rest, us, more, k, j)) -> Next(m, p, bs, k0, i0, r, rest, us, a, more, k, j):
  (f, (e, ih(Rf.after.more(a, Run(p, bs, Some{f}, r, rest), (%e : Ends(Fs.Flow.turns(Con{r, rest}, _, p, bs)); w)))))

def align.next(+m: Nat, +n: Nat, +p: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: Bs(), +us: Bs(), +a: T.Bytes(), +more: Bs(), +k: Fn(), +j: T.Bytes(), +w: Ends(Run(p, bs, k0, i0, Con{r, rest})), h: Next(m, n, bs, k0, i0, r, rest, us, a, more, k, j),
  ih: @+f: Fl.Val -> At(m, n, bs, Some{f}, r, rest, us, more, k, j) -> Ends(Run(p, bs, Some{f}, r, rest)) -> At(m, p, bs, Some{f}, r, rest, us, more, k, j)) -> Next(m, p, bs, k0, i0, r, rest, us, a, more, k, j):
  (+f, (e, g)) = h
  align.with(m, p, bs, k0, i0, r, rest, us, a, more, k, j, f, one(n, p, bs, k0, i0, Fs.Turn.ask{a, f}, {==}, e, Rf.turns.more(Con{r, rest}, Turn(p, bs, k0, i0), p, bs, w)), w, ih(f)(g))

# FACT: when the whole run ends with p steps for each turn, p steps are enough for each turn that came
def align(t: Nat, +n: Nat, +p: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), rs: Bs(), +us: Bs(), asked: Bs(), +k: Fn(), +j: T.Bytes(), h: At(t, n, bs, k0, i0, rs, us, asked, k, j), +w: Ends(Run(p, bs, k0, i0, rs))) -> At(t, p, bs, k0, i0, rs, us, asked, k, j):
  match t rs asked:
    case 0n +rs Nil{}:
      h
    case 0n +rs Con{+a, +more}:
      h
    case 1n+(+m) Nil{} +asked:
      h
    case 1n+(+m) Con{+r, +rest} Nil{}:
      h
    case 1n+(+m) Con{+r, +rest} Con{+a, +more}:
      align.next(m, n, p, bs, k0, i0, r, rest, us, a, more, k, j, w, h, +f => g => x => align(m, n, p, bs, Some{f}, r, rest, us, more, k, j, g, x))

# Only the responses that were used
# ---------------------------------

def len(xs: Bs()) -> Nat:
  List.length(&2, T.Bytes(), xs)

def take(rs: Bs(), n: Nat) -> Bs():
  List.take(&2, T.Bytes(), rs, n)

def take.zero(rs: Bs()) -> {take(rs, 0n) == Nil{} : Bs()}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def used.zero(+k0: Fn(), +i0: T.Bytes(), +rs: Bs(), +us: Bs(), +k: Fn(), +j: T.Bytes(), h: Gc.And({k0 == k : Fn()}, Gc.And({i0 == j : T.Bytes()}, {rs == us : Bs()}))) -> Gc.And({k0 == k : Fn()}, Gc.And({i0 == j : T.Bytes()}, {take(rs, 0n) == Nil{} : Bs()})):
  (a, (b, _)) = h
  (a, (b, take.zero(rs)))

def used.next(+m: Nat, +n: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: Bs(), +us: Bs(), +a: T.Bytes(), +more: Bs(), +k: Fn(), +j: T.Bytes(), h: Next(m, n, bs, k0, i0, r, rest, us, a, more, k, j),
  ih: @+f: Fl.Val -> At(m, n, bs, Some{f}, r, rest, us, more, k, j) -> At(m, n, bs, Some{f}, r, take(rest, len(more)), Nil{}, more, k, j)) -> Next(m, n, bs, k0, i0, r, take(rest, len(more)), Nil{}, a, more, k, j):
  (+f, (e, g)) = h
  (f, (e, ih(f)(g)))

# FACT: the turn at hand is the last one, when no response is left
def used(t: Nat, +n: Nat, +bs: Bls(), +k0: Fn(), +i0: T.Bytes(), rs: Bs(), +us: Bs(), asked: Bs(), +k: Fn(), +j: T.Bytes(), h: At(t, n, bs, k0, i0, rs, us, asked, k, j)) -> At(t, n, bs, k0, i0, take(rs, len(asked)), Nil{}, asked, k, j):
  match t rs asked:
    case 0n +rs Nil{}:
      used.zero(k0, i0, rs, us, k, j, h)
    case 0n +rs Con{+a, +more}:
      Empty.absurd(At(0n, n, bs, k0, i0, take(rs, len(Con{a, more})), Nil{}, Con{a, more}, k, j), h)
    case 1n+(+m) Nil{} +asked:
      h
    case 1n+(+m) Con{+r, +rest} Nil{}:
      Empty.absurd(At(1n+m, n, bs, k0, i0, take(Con{r, rest}, 0n), Nil{}, Nil{}, k, j), h)
    case 1n+(+m) Con{+r, +rest} Con{+a, +more}:
      used.next(m, n, bs, k0, i0, r, rest, us, a, more, k, j, h, +f => g => used(m, n, bs, Some{f}, r, rest, us, more, k, j, g))

# The last turn
# -------------

def pre.halt(asked: Bs(), +out: T.Bytes()) -> {Pre(asked, Nt.End.halt{Nil{}, out}) == Nt.End.halt{asked, out} : Nt.End}:
  match asked:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(Nt.End, Nt.End, x => Nt.End.after(a, x), Pre(rest, Nt.End.halt{Nil{}, out}), Nt.End.halt{rest, out}, pre.halt(rest, out))

def pre.yield(asked: Bs(), +q: T.Bytes()) -> {Pre(asked, Nt.End.yield{[q]}) == Nt.End.yield{app(asked, [q])} : Nt.End}:
  match asked:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(Nt.End, Nt.End, x => Nt.End.after(a, x), Pre(rest, Nt.End.yield{[q]}), Nt.End.yield{app(rest, [q])}, pre.yield(rest, q))

def turns.halt(us: Bs(), +out: T.Bytes(), +n: Nat, +bs: Bls()) -> {Fs.Flow.turns(us, Fs.Turn.halt{out}, n, bs) == Nt.End.halt{Nil{}, out} : Nt.End}:
  match us:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# the run with n + m steps for each turn, when the turn at hand ends with u after m steps
def ends(+t: Nat, +n: Nat, +m: Nat, +bs: Bls(), +i: T.Bytes(), +rs: Bs(), +us: Bs(), +asked: Bs(), +k: Fn(), +j: T.Bytes(), +u: Fs.Turn, +z: {Rf.Turn.is_more(u) == False{} : Bool}, h: At(t, n, bs, None{}, i, rs, us, asked, k, j), +e: {Turn(m, bs, k, j) == u : Fs.Turn}) ->
  {Fs.Flow.run.of(Nat.add(n, m), bs, i, rs) == Pre(asked, Fs.Flow.turns(us, u, Nat.add(n, m), bs)) : Nt.End}:
  +g = {(%K.add.comm(m, n) : {Turn(_, bs, k, j) == u : Fs.Turn}; ask.stays(m, n, bs, k, j, u, z, e)) : {Turn(Nat.add(n, m), bs, k, j) == u : Fs.Turn}}
  %g : {Fs.Flow.run.of(Nat.add(n, m), bs, i, rs) == Pre(asked, Fs.Flow.turns(us, _, Nat.add(n, m), bs)) : Nt.End}
  join(t, Nat.add(n, m), bs, None{}, i, rs, us, asked, k, j, raise(t, n, m, bs, None{}, i, rs, us, asked, k, j, h))

# FACT: the turn at hand halts, and so does the run
def halts(+t: Nat, +n: Nat, +m: Nat, +bs: Bls(), +i: T.Bytes(), +rs: Bs(), +us: Bs(), +asked: Bs(), +k: Fn(), +j: T.Bytes(), +out: T.Bytes(), h: At(t, n, bs, None{}, i, rs, us, asked, k, j), +e: {Turn(m, bs, k, j) == Fs.Turn.halt{out} : Fs.Turn}) ->
  {Fs.Flow.run.of(Nat.add(n, m), bs, i, rs) == Nu.Trace.end(Sn.Session.Trace.halt{asked, out}) : Nt.End}:
  Equal.trans(Nt.End, Fs.Flow.run.of(Nat.add(n, m), bs, i, rs), Pre(asked, Fs.Flow.turns(us, Fs.Turn.halt{out}, Nat.add(n, m), bs)), Nt.End.halt{asked, out}, ends(t, n, m, bs, i, rs, us, asked, k, j, Fs.Turn.halt{out}, {==}, h, e),
    (%Equal.sym(Nt.End, Fs.Flow.turns(us, Fs.Turn.halt{out}, Nat.add(n, m), bs), Nt.End.halt{Nil{}, out}, turns.halt(us, out, Nat.add(n, m), bs)) : {Pre(asked, _) == Nt.End.halt{asked, out} : Nt.End}; pre.halt(asked, out)))

# FACT: the turn at hand asks for a, and the run with the responses that were used ends there
def asks(+t: Nat, +n: Nat, +m: Nat, +bs: Bls(), +i: T.Bytes(), +rs: Bs(), +us: Bs(), +asked: Bs(), +k: Fn(), +j: T.Bytes(), +a: T.Bytes(), +f: Fl.Val, h: At(t, n, bs, None{}, i, rs, us, asked, k, j), +e: {Turn(m, bs, k, j) == Fs.Turn.ask{a, f} : Fs.Turn}) ->
  {Fs.Flow.run.of(Nat.add(n, m), bs, i, take(rs, len(asked))) == Nu.Trace.end(Sn.Session.Trace.yield{app(asked, [a])}) : Nt.End}:
  Equal.trans(Nt.End, Fs.Flow.run.of(Nat.add(n, m), bs, i, take(rs, len(asked))), Pre(asked, Nt.End.yield{[a]}), Nt.End.yield{app(asked, [a])},
    ends(t, n, m, bs, i, take(rs, len(asked)), Nil{}, asked, k, j, Fs.Turn.ask{a, f}, {==}, used(t, n, bs, None{}, i, rs, us, asked, k, j, h), e), pre.yield(asked, a))

# Back
# ----

def Yields(us: Bs(), +asked: Bs(), +a: T.Bytes(), +tr: Sn.Session.Trace) -> Data:
  match us:
    case Nil{}:
      {tr == Sn.Session.Trace.yield{app(asked, [a])} : Sn.Session.Trace}
    case Con{_, _}:
      Unit

# the turn T is a part of the trace tr: it halts and tr too, or it asks
def Fits(+T: Fs.Turn, +us: Bs(), +asked: Bs(), +tr: Sn.Session.Trace) -> Data:
  Gc.Alt(Hp.Ex(T.Bytes(), out => Gc.And({T == Fs.Turn.halt{out} : Fs.Turn}, {tr == Sn.Session.Trace.halt{asked, out} : Sn.Session.Trace})),
    Hp.Ex(T.Bytes(), a => Hp.Ex(Fl.Val, f => Gc.And({T == Fs.Turn.ask{a, f} : Fs.Turn}, Yields(us, asked, a, tr)))))

def after.dead(e: Nt.End, +a: T.Bytes(), z: {Se.tr.of(e) == None{} : Maybe<&2, Sn.Session.Trace>}) -> {Se.tr.of(Nt.End.after(a, e)) == None{} : Maybe<&2, Sn.Session.Trace>}:
  match e:
    case Nt.End.halt{+q, +o}:
      Se.tr.no({Se.tr.of(Nt.End.after(a, Nt.End.halt{q, o})) == None{} : Maybe<&2, Sn.Session.Trace>}, Sn.Session.Trace.halt{q, o}, Equal.sym(Maybe<&2, Sn.Session.Trace>, Some{Sn.Session.Trace.halt{q, o}}, None{}, z))
    case Nt.End.yield{+q}:
      Se.tr.no({Se.tr.of(Nt.End.after(a, Nt.End.yield{q})) == None{} : Maybe<&2, Sn.Session.Trace>}, Sn.Session.Trace.yield{q}, Equal.sym(Maybe<&2, Sn.Session.Trace>, Some{Sn.Session.Trace.yield{q}}, None{}, z))
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      {==}

def pre.dead(asked: Bs(), +e: Nt.End, +z: {Se.tr.of(e) == None{} : Maybe<&2, Sn.Session.Trace>}) -> {Se.tr.of(Pre(asked, e)) == None{} : Maybe<&2, Sn.Session.Trace>}:
  match asked:
    case Nil{}:
      z
    case Con{+a, +rest}:
      after.dead(Pre(rest, e), a, pre.dead(rest, e, z))

def tr.is(+e: Nt.End, +t: Sn.Session.Trace, +tr: Sn.Session.Trace, a: {e == Nu.Trace.end(t) : Nt.End}, b: {e == Nu.Trace.end(tr) : Nt.End}) -> {tr == t : Sn.Session.Trace}:
  Equal.sym(Sn.Session.Trace, t, tr, Se.tr.some.inj(t, tr, (%Se.tr.end(t) : {_ == Some{tr} : Maybe<&2, Sn.Session.Trace>}; (%Se.tr.end(tr) : {Se.tr.of(Nu.Trace.end(t)) == _ : Maybe<&2, Sn.Session.Trace>};
    Equal.cong(Nt.End, Maybe<&2, Sn.Session.Trace>, x => Se.tr.of(x), Nu.Trace.end(t), Nu.Trace.end(tr), Equal.trans(Nt.End, Nu.Trace.end(t), e, Nu.Trace.end(tr), Equal.sym(Nt.End, e, Nu.Trace.end(t), a), b))))))

def dead(-X: Type, +e: Nt.End, +tr: Sn.Session.Trace, z: {Se.tr.of(e) == None{} : Maybe<&2, Sn.Session.Trace>}, h: {e == Nu.Trace.end(tr) : Nt.End}) -> X:
  Se.tr.no(X, tr, (%z : {_ == Some{tr} : Maybe<&2, Sn.Session.Trace>}; (%Equal.sym(Nt.End, e, Nu.Trace.end(tr), h) : {Se.tr.of(_) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; Se.tr.end(tr))))

def fits(us: Bs(), T: Fs.Turn, +asked: Bs(), +n: Nat, +bs: Bls(), +tr: Sn.Session.Trace, h: {Pre(asked, Fs.Flow.turns(us, T, n, bs)) == Nu.Trace.end(tr) : Nt.End}) -> Fits(T, us, asked, tr):
  match us T:
    case Nil{} Fs.Turn.halt{+out}:
      Inl{(out, ({==}, tr.is(Pre(asked, Nt.End.halt{Nil{}, out}), Sn.Session.Trace.halt{asked, out}, tr, pre.halt(asked, out), h)))}
    case Nil{} Fs.Turn.ask{+a, +f}:
      Inr{(a, (f, ({==}, tr.is(Pre(asked, Nt.End.yield{[a]}), Sn.Session.Trace.yield{app(asked, [a])}, tr, pre.yield(asked, a), h))))}
    case Nil{} Fs.Turn.none{}:
      dead(Fits(Fs.Turn.none{}, Nil{}, asked, tr), Pre(asked, Nt.End.none{}), tr, pre.dead(asked, Nt.End.none{}, {==}), h)
    case Nil{} Fs.Turn.wrong{}:
      dead(Fits(Fs.Turn.wrong{}, Nil{}, asked, tr), Pre(asked, Nt.End.wrong{}), tr, pre.dead(asked, Nt.End.wrong{}, {==}), h)
    case Nil{} Fs.Turn.more{}:
      dead(Fits(Fs.Turn.more{}, Nil{}, asked, tr), Pre(asked, Nt.End.more{}), tr, pre.dead(asked, Nt.End.more{}, {==}), h)
    case Con{+r, +rest} Fs.Turn.halt{+out}:
      Inl{(out, ({==}, tr.is(Pre(asked, Nt.End.halt{Nil{}, out}), Sn.Session.Trace.halt{asked, out}, tr, pre.halt(asked, out), h)))}
    case Con{+r, +rest} Fs.Turn.ask{+a, +f}:
      Inr{(a, (f, ({==}, Unit{})))}
    case Con{+r, +rest} Fs.Turn.none{}:
      dead(Fits(Fs.Turn.none{}, Con{r, rest}, asked, tr), Pre(asked, Nt.End.none{}), tr, pre.dead(asked, Nt.End.none{}, {==}), h)
    case Con{+r, +rest} Fs.Turn.wrong{}:
      dead(Fits(Fs.Turn.wrong{}, Con{r, rest}, asked, tr), Pre(asked, Nt.End.wrong{}), tr, pre.dead(asked, Nt.End.wrong{}, {==}), h)
    case Con{+r, +rest} Fs.Turn.more{}:
      dead(Fits(Fs.Turn.more{}, Con{r, rest}, asked, tr), Pre(asked, Nt.End.more{}), tr, pre.dead(asked, Nt.End.more{}, {==}), h)

def ends.not(tr: Sn.Session.Trace) -> Ends(Nu.Trace.end(tr)):
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

# FACT: a run that ends with p steps for each turn: these are enough for each turn that comes, and it ends as the trace says
def back(+p: Nat, +bs: Bls(), +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +e: {Fs.Flow.run.of(p, bs, i, rs) == Nu.Trace.end(tr) : Nt.End}, +t: Nat, +n: Nat, +us: Bs(), +asked: Bs(), +k: Fn(), +j: T.Bytes(), h: At(t, n, bs, None{}, i, rs, us, asked, k, j)) ->
  Gc.And(At(t, p, bs, None{}, i, rs, us, asked, k, j), Fits(Turn(p, bs, k, j), us, asked, tr)):
  +g = {align(t, n, p, bs, None{}, i, rs, us, asked, k, j, h, (%Equal.sym(Nt.End, Fs.Flow.run.of(p, bs, i, rs), Nu.Trace.end(tr), e) : Ends(_); ends.not(tr))) : At(t, p, bs, None{}, i, rs, us, asked, k, j)}
  (g, fits(us, Turn(p, bs, k, j), asked, p, bs, tr, Equal.trans(Nt.End, Pre(asked, Run(p, bs, k, j, us)), Run(p, bs, None{}, i, rs), Nu.Trace.end(tr), Equal.sym(Nt.End, Run(p, bs, None{}, i, rs), Pre(asked, Run(p, bs, k, j, us)), join(t, p, bs, None{}, i, rs, us, asked, k, j, g)), e)))
