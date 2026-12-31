# The four laws of a program from how its runs end
# ================================================
#
# X2 of handover/lemmas.txt, the last part. q is the program in Flow of the book p. Good says of an outcome that Flow ends like this, or that the driver came to a limit. With a driver that is open
# and has enough memory (free) the second one is not there. right: a program whose runs end so has the four laws of ../../spec.bend. It knows nothing of lanes and of the machine.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/proofs/core.bend as Co
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../Model/impl.bend as Sv
import ../../Link/spec.bend as Ls
import ../../tuning.bend as Tune
import ../../spec.bend as Sp

def Bs() -> Data:
  List<&2, T.Bytes()>

# How a run ends
# --------------

# Flow ends: with a result, with a request that has no answer, or without a result
def End.is_over(e: Nt.End) -> Bool:
  match e:
    case Nt.End.halt{_, _}:
      True{}
    case Nt.End.yield{_}:
      True{}
    case Nt.End.none{}:
      True{}
    case _:
      False{}

# what does not change in a run. free: the driver refuses nothing, and has the memory that the law asks for
type Run is Data:
  Run{q: Fs.Prog, i: T.Bytes(), rs: Bs(), free: Bool}

def Flows(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +o: Oc.Outcome) -> Data:
  Hp.Ex(Nat, m => Hp.Ex(Nt.End, e => Gc.And({Fs.Flow.run(m, q, i, rs) == e : Nt.End}, Gc.And({End.is_over(e) == True{} : Bool}, {Ls.End.outcome(e) == o : Oc.Outcome}))))

def Limits(+free: Bool, +o: Oc.Outcome) -> Data:
  Gc.And({free == False{} : Bool}, {Sp.Outcome.is_limit(o) == True{} : Bool})

def Good(z: Run, +o: Oc.Outcome) -> Data:
  match z:
    case Run{+q, +i, +rs, +free}:
      Gc.Alt(Flows(q, i, rs, o), Limits(free, o))

# The premises
# ------------

# any number of steps: it is not done, or it ended well
def Safe(+w: T.Bytes(), +q: Fs.Prog) -> Type:
  @+f: Nat -> @+i: T.Bytes() -> @+rs: Bs() -> @+d: Sv.Spirv.Driver -> Gc.Alt({Sv.Spirv.run(f, w, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, Good(Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d)))

# when Flow gives a trace, one number of steps is enough for all drivers of a size
def Ends(+w: T.Bytes(), +q: Fs.Prog) -> Type:
  @+i: T.Bytes() -> @+rs: Bs() -> @+tr: Sn.Session.Trace -> @+m: Sp.Size -> Sigma<Nat, n => {Fs.Flow.run(n, q, i, rs) == Nu.Trace.end(tr) : Nt.End}> ->
    Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == m : Sp.Size} -> Good(Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d))>

# and when they are open and have enough memory, none of them comes to a limit
def Fits(+w: T.Bytes(), +p: T.Bytes(), +q: Fs.Prog) -> Type:
  @+i: T.Bytes() -> @+rs: Bs() -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Sp.Size -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> {Sp.Size.is_enough(p, i, rs, ns, m) == True{} : Bool} ->
    Sigma<Nat, n => {Fs.Flow.run(n, q, i, rs) == Nu.Trace.end(tr) : Nt.End}> -> Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == m : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> Good(Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d))>

# Ends of Flow and traces
# -----------------------

def trace.out(tr: Sn.Session.Trace) -> {Ls.End.outcome(Nu.Trace.end(tr)) == T.Outcome.of(tr) : Oc.Outcome}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def trace.over(tr: Sn.Session.Trace) -> {End.is_over(Nu.Trace.end(tr)) == True{} : Bool}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def trace.limit(tr: Sn.Session.Trace) -> {Sp.Outcome.is_limit(T.Outcome.of(tr)) == False{} : Bool}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

# the end that an outcome comes from
def Back(o: Oc.Outcome) -> Nt.End:
  match o:
    case Oc.Outcome.halt{a, b}:
      Nt.End.halt{a, b}
    case Oc.Outcome.yield{a}:
      Nt.End.yield{a}
    case _:
      Nt.End.none{}

def back.of(e: Nt.End, h: {End.is_over(e) == True{} : Bool}) -> {Back(Ls.End.outcome(e)) == e : Nt.End}:
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.memory{}:
      K.ff({Nt.End.none{} == Nt.End.memory{} : Nt.End}, h)
    case Nt.End.trap{}:
      K.ff({Nt.End.none{} == Nt.End.trap{} : Nt.End}, h)
    case Nt.End.wrong{}:
      K.ff({Nt.End.none{} == Nt.End.wrong{} : Nt.End}, h)
    case Nt.End.more{}:
      K.ff({Nt.End.none{} == Nt.End.more{} : Nt.End}, h)

def back.trace(tr: Sn.Session.Trace) -> {Back(T.Outcome.of(tr)) == Nu.Trace.end(tr) : Nt.End}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

# an end that looks like a trace is this trace
def is.trace(+e: Nt.End, +tr: Sn.Session.Trace, +h: {End.is_over(e) == True{} : Bool}, +o: {Ls.End.outcome(e) == T.Outcome.of(tr) : Oc.Outcome}) -> {e == Nu.Trace.end(tr) : Nt.End}:
  %back.trace(tr) : {e == _ : Nt.End}
  %o : {e == Back(_) : Nt.End}
  Equal.sym(Nt.End, Back(Ls.End.outcome(e)), e, back.of(e, h))

def over.more(e: Nt.End, h: {End.is_over(e) == True{} : Bool}) -> {Rf.End.is_more(e) == False{} : Bool}:
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      K.ff({True{} == False{} : Bool}, h)

# more steps change nothing after the end
def stays(q: Fs.Prog, +n: Nat, +k: Nat, +i: T.Bytes(), +rs: Bs(), h: {Rf.End.is_more(Fs.Flow.run(n, q, i, rs)) == False{} : Bool}) -> {Fs.Flow.run(Nat.add(n, k), q, i, rs) == Fs.Flow.run(n, q, i, rs) : Nt.End}:
  Rf.flow.stays(n, k, Fs.Prog.blocks(q), None{}, i, rs, h)

# two ends are one
def one(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +n: Nat, +m: Nat, +a: Nt.End, +b: Nt.End, +ea: {Fs.Flow.run(n, q, i, rs) == a : Nt.End}, +eb: {Fs.Flow.run(m, q, i, rs) == b : Nt.End}, +ha: {End.is_over(a) == True{} : Bool}, +hb: {End.is_over(b) == True{} : Bool}) -> {a == b : Nt.End}:
  +x = {Equal.trans(Nt.End, Fs.Flow.run(Nat.add(n, m), q, i, rs), Fs.Flow.run(n, q, i, rs), a, stays(q, n, m, i, rs, (%Equal.sym(Nt.End, Fs.Flow.run(n, q, i, rs), a, ea) : {Rf.End.is_more(_) == False{} : Bool}; over.more(a, ha))), ea) : {Fs.Flow.run(Nat.add(n, m), q, i, rs) == a : Nt.End}}
  +y = {Equal.trans(Nt.End, Fs.Flow.run(Nat.add(m, n), q, i, rs), Fs.Flow.run(m, q, i, rs), b, stays(q, m, n, i, rs, (%Equal.sym(Nt.End, Fs.Flow.run(m, q, i, rs), b, eb) : {Rf.End.is_more(_) == False{} : Bool}; over.more(b, hb))), eb) : {Fs.Flow.run(Nat.add(m, n), q, i, rs) == b : Nt.End}}
  Equal.trans(Nt.End, a, Fs.Flow.run(Nat.add(n, m), q, i, rs), b, Equal.sym(Nt.End, Fs.Flow.run(Nat.add(n, m), q, i, rs), a, x), (%K.add.comm(m, n) : {Fs.Flow.run(_, q, i, rs) == b : Nt.End}; y))

# What an outcome says
# --------------------

def Trace.of(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace) -> Type:
  Sigma<Nat, n => {Fs.Flow.run(n, q, i, rs) == Nu.Trace.end(tr) : Nt.End}>

# an outcome that is a trace is one of Flow
def is.flow(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, h: Good(Run{q, i, rs, False{}}, T.Outcome.of(tr))) -> Trace.of(q, i, rs, tr):
  match h:
    case Inl{Tuple{+m, Tuple{+e, Tuple{+r, Tuple{+a, +o}}}}}:
      Tuple{m, Equal.trans(Nt.End, Fs.Flow.run(m, q, i, rs), e, Nu.Trace.end(tr), r, is.trace(e, tr, a, o))}
    case Inr{Tuple{_, +l}}:
      K.ff(Trace.of(q, i, rs, tr), Equal.trans(Bool, False{}, Sp.Outcome.is_limit(T.Outcome.of(tr)), True{}, Equal.sym(Bool, Sp.Outcome.is_limit(T.Outcome.of(tr)), False{}, trace.limit(tr)), l))

# when Flow gives the trace tr, any end of Flow is this
def same(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +o: Oc.Outcome, t: Trace.of(q, i, rs, tr), h: Flows(q, i, rs, o)) -> {o == T.Outcome.of(tr) : Oc.Outcome}:
  match t h:
    case Tuple{+n, +g} Tuple{+m, Tuple{+e, Tuple{+r, Tuple{+a, +u}}}}:
      Equal.trans(Oc.Outcome, o, Ls.End.outcome(e), T.Outcome.of(tr), Equal.sym(Oc.Outcome, Ls.End.outcome(e), o, u),
        Equal.trans(Oc.Outcome, Ls.End.outcome(e), Ls.End.outcome(Nu.Trace.end(tr)), T.Outcome.of(tr), Equal.cong(Nt.End, Oc.Outcome, x => Ls.End.outcome(x), e, Nu.Trace.end(tr), one(q, i, rs, m, n, e, Nu.Trace.end(tr), r, g, a, trace.over(tr))), trace.out(tr)))

def limited(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +o: Oc.Outcome, t: Trace.of(q, i, rs, tr), h: Good(Run{q, i, rs, False{}}, o)) -> Either<{o == T.Outcome.of(tr) : Oc.Outcome}, {Sp.Outcome.is_limit(o) == True{} : Bool}>:
  match h:
    case Inl{a}:
      Inl{same(q, i, rs, tr, o, t, a)}
    case Inr{Tuple{_, l}}:
      Inr{l}

def free(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +o: Oc.Outcome, t: Trace.of(q, i, rs, tr), h: Good(Run{q, i, rs, True{}}, o)) -> {o == T.Outcome.of(tr) : Oc.Outcome}:
  match h:
    case Inl{a}:
      same(q, i, rs, tr, o, t, a)
    case Inr{Tuple{e, _}}:
      K.ft({o == T.Outcome.of(tr) : Oc.Outcome}, e)

# The laws
# --------

# the program of the book ds at the level n with the homes hs, as the compiler makes it
def Prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Fs.Prog:
  Pr.Book.prog(~Tune.limits(), n, ds, hs)

# the session of the book gives the trace that Flow gives, and the other way round
def eval(+p: T.Bytes(), +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, h: Trace.of(Prog(n, ds, hs), i, rs, tr)) -> Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match h:
    case Tuple{+m, +e}:
      %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, rd) : Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(_, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>
      Co.flow.eval(~Tune.limits(), n, ds, hs, ok, i, rs, tr, m, e)

def flow(+p: T.Bytes(), +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Bs(), +ns: List<&2, Nat>, +tr: Sn.Session.Trace, h: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Trace.of(Prog(n, ds, hs), i, rs, tr):
  Co.eval.flow(~Tune.limits(), n, ds, hs, ok, i, rs, ns, tr, (%rd : {Sn.Session.gives.of(_, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h))

def is_trace(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.not_done{}:
      False{}
    case _:
      True{}

def is_covered(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.unsupported{}:
      False{}
    case _:
      True{}

def covered.end(x: Nt.End, h: {End.is_over(x) == True{} : Bool}, e: {Ls.End.outcome(x) == Oc.Outcome.unsupported{} : Oc.Outcome}) -> Empty:
  match x:
    case Nt.End.halt{+a, +b}:
      K.ft(Empty, Equal.cong(Oc.Outcome, Bool, y => is_covered(y), Oc.Outcome.halt{a, b}, Oc.Outcome.unsupported{}, e))
    case Nt.End.yield{+a}:
      K.ft(Empty, Equal.cong(Oc.Outcome, Bool, y => is_covered(y), Oc.Outcome.yield{a}, Oc.Outcome.unsupported{}, e))
    case Nt.End.none{}:
      K.ft(Empty, Equal.cong(Oc.Outcome, Bool, y => is_covered(y), Oc.Outcome.no_result{}, Oc.Outcome.unsupported{}, e))
    case Nt.End.memory{}:
      K.ff(Empty, h)
    case Nt.End.trap{}:
      K.ff(Empty, h)
    case Nt.End.wrong{}:
      K.ff(Empty, h)
    case Nt.End.more{}:
      K.ff(Empty, h)

def done.not(-G: Type, tr: Sn.Session.Trace, e: {T.Outcome.of(tr) == Oc.Outcome.not_done{} : Oc.Outcome}) -> G:
  match tr:
    case Sn.Session.Trace.halt{+a, +b}:
      K.ft(G, Equal.cong(Oc.Outcome, Bool, x => is_trace(x), Oc.Outcome.halt{a, b}, Oc.Outcome.not_done{}, e))
    case Sn.Session.Trace.yield{+a}:
      K.ft(G, Equal.cong(Oc.Outcome, Bool, x => is_trace(x), Oc.Outcome.yield{a}, Oc.Outcome.not_done{}, e))

def wrong.of(+w: T.Bytes(), +p: T.Bytes(), +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +f: Nat, +i: T.Bytes(), +rs: Bs(), +d: Sv.Spirv.Driver, +tr: Sn.Session.Trace, +e: {Sv.Spirv.run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome},
  h: Gc.Alt({Sv.Spirv.run(f, w, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, Good(Run{Prog(n, ds, hs), i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d)))) -> Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match h:
    case Inl{a}:
      done.not(Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>, tr, Equal.trans(Oc.Outcome, T.Outcome.of(tr), Sv.Spirv.run(f, w, i, rs, d), Oc.Outcome.not_done{}, Equal.sym(Oc.Outcome, Sv.Spirv.run(f, w, i, rs, d), T.Outcome.of(tr), e), a))
    case Inr{g}:
      eval(p, n, ds, hs, ok, rd, i, rs, tr, is.flow(Prog(n, ds, hs), i, rs, tr, (%e : Good(Run{Prog(n, ds, hs), i, rs, False{}}, _); g)))

# LAW: no wrong trace
def wrong(+w: T.Bytes(), +p: T.Bytes(), +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, safe: Safe(w, Prog(n, ds, hs))) -> T.NoWrongTrace(Sv.Spirv.Driver, f => i => rs => d => Sv.Spirv.run(f, w, i, rs, d), p):
  +f => +i => +rs => +d => +tr => +e => wrong.of(w, p, n, ds, hs, ok, rd, f, i, rs, d, tr, e, safe(f)(i)(rs)(d))

# an outcome that the model does not cover
def covered(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +o: Oc.Outcome, +e: {o == Oc.Outcome.unsupported{} : Oc.Outcome}, h: Gc.Alt({o == Oc.Outcome.not_done{} : Oc.Outcome}, Good(Run{q, i, rs, False{}}, o))) -> Empty:
  match h:
    case Inl{a}:
      K.ft(Empty, Equal.cong(Oc.Outcome, Bool, x => is_covered(x), Oc.Outcome.not_done{}, Oc.Outcome.unsupported{}, Equal.trans(Oc.Outcome, Oc.Outcome.not_done{}, o, Oc.Outcome.unsupported{}, Equal.sym(Oc.Outcome, o, Oc.Outcome.not_done{}, a), e)))
    case Inr{Inl{Tuple{_, Tuple{+x, Tuple{_, Tuple{+a, +u}}}}}}:
      covered.end(x, a, Equal.trans(Oc.Outcome, Ls.End.outcome(x), o, Oc.Outcome.unsupported{}, u, e))
    case Inr{Inr{Tuple{_, +l}}}:
      K.ff(Empty, (%e : {Sp.Outcome.is_limit(_) == True{} : Bool}; l))

# LAW: in the subset
def subset(+w: T.Bytes(), +q: Fs.Prog, safe: Safe(w, q)) -> T.InSubset(Sv.Spirv.Driver, f => i => rs => d => Sv.Spirv.run(f, w, i, rs, d)):
  +f => +i => +rs => +d => +e => covered(q, i, rs, Sv.Spirv.run(f, w, i, rs, d), e, safe(f)(i)(rs)(d))

def failure.of(+w: T.Bytes(), +q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +m: Sp.Size, +t: Nat, +e: {Fs.Flow.run(t, q, i, rs) == Nu.Trace.end(tr) : Nt.End},
  h: Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == m : Sp.Size} -> Good(Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d))>) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == m : Sp.Size} -> Either<{Sv.Spirv.run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Sp.Outcome.is_limit(Sv.Spirv.run(f, w, i, rs, d)) == True{} : Bool}>>:
  match h:
    case Tuple{+f, g}:
      Tuple{f, +d => s => limited(q, i, rs, tr, Sv.Spirv.run(f, w, i, rs, d), Tuple{t, e}, g(d)(s))}

def failure.at(+w: T.Bytes(), +q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +m: Sp.Size, ends: Ends(w, q), t: Trace.of(q, i, rs, tr)) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == m : Sp.Size} -> Either<{Sv.Spirv.run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Sp.Outcome.is_limit(Sv.Spirv.run(f, w, i, rs, d)) == True{} : Bool}>>:
  match t:
    case Tuple{+n, +e}:
      failure.of(w, q, i, rs, tr, m, n, e, ends(i)(rs)(tr)(m)(Tuple{n, e}))

# LAW: no other failure
def failure(+w: T.Bytes(), +p: T.Bytes(), +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, ends: Ends(w, Prog(n, ds, hs))) -> T.NoOtherFailure(Sv.Spirv.Driver, Sp.Size, d => Sp.Size.of(d), o => Sp.Outcome.is_limit(o), f => i => rs => d => Sv.Spirv.run(f, w, i, rs, d), p):
  +i => +rs => +ns => +tr => +m => g => failure.at(w, Prog(n, ds, hs), i, rs, tr, m, ends, flow(p, n, ds, hs, ok, rd, i, rs, ns, tr, g))

def memory.of(+w: T.Bytes(), +q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +m: Sp.Size, +t: Nat, +e: {Fs.Flow.run(t, q, i, rs) == Nu.Trace.end(tr) : Nt.End},
  h: Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == m : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> Good(Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d))>) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == m : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> {Sv.Spirv.run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>:
  match h:
    case Tuple{+f, g}:
      Tuple{f, +d => s => o => free(q, i, rs, tr, Sv.Spirv.run(f, w, i, rs, d), Tuple{t, e}, g(d)(s)(o))}

def memory.at(+w: T.Bytes(), +p: T.Bytes(), +q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +m: Sp.Size, fits: Fits(w, p, q), +g: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, +z: {Sp.Size.is_enough(p, i, rs, ns, m) == True{} : Bool}, t: Trace.of(q, i, rs, tr)) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == m : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> {Sv.Spirv.run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>:
  match t:
    case Tuple{+n, +e}:
      memory.of(w, q, i, rs, tr, m, n, e, fits(i)(rs)(ns)(tr)(m)(g)(z)(Tuple{n, e}))

# LAW: enough memory
def memory(+w: T.Bytes(), +p: T.Bytes(), +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, fits: Fits(w, p, Prog(n, ds, hs))) ->
  T.EnoughMemory(Sv.Spirv.Driver, Sp.Size, d => Sp.Size.of(d), d => Sv.Spirv.Driver.is_open(d), q => i => rs => ns => s => Sp.Size.is_enough(q, i, rs, ns, s), f => i => rs => d => Sv.Spirv.run(f, w, i, rs, d), p):
  +i => +rs => +ns => +tr => +m => +g => +z => memory.at(w, p, Prog(n, ds, hs), i, rs, ns, tr, m, fits, g, z, flow(p, n, ds, hs, ok, rd, i, rs, ns, tr, g))

# LAW: the four laws. A premise that is a function can be used once, so safe comes twice
def right(+w: T.Bytes(), +p: T.Bytes(), +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, safe: Safe(w, Prog(n, ds, hs)), again: Safe(w, Prog(n, ds, hs)), ends: Ends(w, Prog(n, ds, hs)), fits: Fits(w, p, Prog(n, ds, hs))) -> Sp.Right(w, p):
  Tuple{wrong(w, p, n, ds, hs, ok, rd, safe), Tuple{failure(w, p, n, ds, hs, ok, rd, ends), Tuple{memory(w, p, n, ds, hs, ok, rd, fits), subset(w, Prog(n, ds, hs), again)}}}
