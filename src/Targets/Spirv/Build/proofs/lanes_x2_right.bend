# X2: the four laws of a program with lanes
# =========================================
#
# LAW right: Sp.Right of ../../spec.bend for the bytes w that decode to what the compiler made of the book p. Premises: Made.fine and Decodes (what Build/group.bend makes, and its bytes), First.start.law, Limit.law, and the laws of
# the tracks (Laws of lanes_x2_join.bend). safe, ends and fits are the premises of lanes_four.bend.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Session/impl.bend as Se3
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/run_steps.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

import ../../spec.bend as Sp
import ../../tuning.bend as Tune
import ../../Model/proofs/pages.bend as Pg
import ./lanes_four.bend as R
import ./lanes_x2_ends.bend as En
import ./lanes_x2_session.bend as Sn
import ./lanes_x2_join.bend as J

import ../../../../Shared/shared.bend as Sd
import ./lanes_x2_start.bend as Sa
import ../../../../Compiler/Select/proofs/join_turns.bend as Jt
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/spec.bend as Ss3
import ../../Link/spec.bend as Ls

def Laws() -> Type:
  @+n: Nat -> J.Laws(n)

def Of(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim) -> X.Fixed:
  X.Fixed{R.Run{q, i, rs, free}, m, pages, k, lim}

# the bytes are the two modules and the code
def Decodes(+w: T.Bytes(), +m: X.Made) -> Data:
  {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(w), ws => Sv.Spirv.program(ws)) == Some{Sv.Spirv.Program{X.Made.parts(m), X.Made.code(m)}} : Maybe<&2, Sv.Spirv.Program>}

# what the host does with them
def run.is(+w: T.Bytes(), +q: Fs.Prog, +m: X.Made, +dec: Decodes(w, m), +f: Nat, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows()) ->
  {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, k, order}) == Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, free, pages, k, lim), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, free, pages, k, lim))) : Oc.Outcome}:
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(w), ws => Sv.Spirv.program(ws)), Some{Sv.Spirv.Program{X.Made.parts(m), X.Made.code(m)}}, dec) :
    {Sv.Spirv.start(_, True{}, f, X.Fixed.groups(Of(q, m, i, rs, free, pages, k, lim)), Sv.Spirv.most(pages), order, ts, gs, Con{i, rs}) == Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, free, pages, k, lim), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, free, pages, k, lim))) : Oc.Outcome}
  {==}

# a driver that does not take the modules
def run.no(+w: T.Bytes(), +q: Fs.Prog, +m: X.Made, +dec: Decodes(w, m), +f: Nat, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows()) -> {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, False{}, ts, k, order}) == Oc.Outcome.refused{} : Oc.Outcome}:
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(w), ws => Sv.Spirv.program(ws)), Some{Sv.Spirv.Program{X.Made.parts(m), X.Made.code(m)}}, dec) :
    {Sv.Spirv.start(_, False{}, f, U32.inc(U32{Sd.Word.pad(16n, 16n, k)}), Sv.Spirv.most(pages), order, ts, gs, Con{i, rs}) == Oc.Outcome.refused{} : Oc.Outcome}
  {==}

def refused(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +o: Oc.Outcome, +e: {o == Oc.Outcome.refused{} : Oc.Outcome}) -> R.Good(R.Run{q, i, rs, False{}}, o):
  %Equal.sym(Oc.Outcome, o, Oc.Outcome.refused{}, e) : R.Good(R.Run{q, i, rs, False{}}, _)
  Inr{Tuple{{==}, {==}}}

# the book is not too large for the numbers of the compiler: a compile gives other modules then
def Small(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Data:
  {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}

# From the joined program to that of the book
# -------------------------------------------

def over.more(e: Nt.End, h: {R.End.is_over(e) == True{} : Bool}) -> {Rf.End.is_more(e) == False{} : Bool}:
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      K.ff({Rf.End.is_more(Nt.End.more{}) == False{} : Bool}, h)

def flows.to(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +o: Oc.Outcome, +e: Nt.End, +x: Nt.End, +er: {x == e : Nt.End}, +ov: {R.End.is_over(e) == True{} : Bool}, +eo: {Ls.End.outcome(e) == o : Oc.Outcome}, h: Sigma<&2, &2, Nat, m => {Fs.Flow.run(m, q, i, rs) == x : Nt.End}>) -> R.Flows(q, i, rs, o):
  match h:
    case Tuple{+m, +g}:
      Tuple{m, Tuple{e, Tuple{Equal.trans(Nt.End, Fs.Flow.run(m, q, i, rs), x, e, g, er), Tuple{ov, eo}}}}

def flows.back(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +i: T.Bytes(), +rs: X.Bs(), +o: Oc.Outcome, h: R.Flows(X.Joined(n, ds, hs), i, rs, o)) -> R.Flows(R.Prog(n, ds, hs), i, rs, o):
  match h:
    case Tuple{+m, Tuple{+e, Tuple{+er, Tuple{+ov, +eo}}}}:
      flows.to(R.Prog(n, ds, hs), i, rs, o, e, Fs.Flow.run(m, X.Joined(n, ds, hs), i, rs), er, ov, eo,
        Jt.back(~Tune.limits(), R.Prog(n, ds, hs), small, i, rs, m, Pr.prog.safe(~Tune.limits(), n, ds, hs, ok, i, rs), (%Equal.sym(Nt.End, Fs.Flow.run(m, X.Joined(n, ds, hs), i, rs), e, er) : {Rf.End.is_more(_) == False{} : Bool}; over.more(e, ov))))

def good.back(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +o: Oc.Outcome, h: R.Good(R.Run{X.Joined(n, ds, hs), i, rs, free}, o)) -> R.Good(R.Run{R.Prog(n, ds, hs), i, rs, free}, o):
  match h:
    case Inl{f}:
      Inl{flows.back(n, ds, hs, ok, small, i, rs, o, f)}
    case Inr{l}:
      Inr{l}

def said.trace(tr: Se3.Session.Trace) -> {Ss3.End.is_said(Nu.Trace.end(tr)) == True{} : Bool}:
  match tr:
    case Se3.Session.Trace.halt{_, _}:
      {==}
    case Se3.Session.Trace.yield{_}:
      {==}

def Traces(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +tr: Se3.Session.Trace) -> Type:
  Sigma<Nat, a => {Fs.Flow.run(a, q, i, rs) == Nu.Trace.end(tr) : Nt.End}>

# the joined program has the trace too
def traces.to(+p: Fs.Prog, +q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +tr: Se3.Session.Trace, +m: Nat, +e: {Fs.Flow.run(m, p, i, rs) == Nu.Trace.end(tr) : Nt.End},
  h: Sigma<&2, &2, Nat, a => K.P2({Fs.Flow.run(a, q, i, rs) == Fs.Flow.run(m, p, i, rs) : Nt.End}, {Nat.is_le(Fs.Flow.words(a, q, i, rs), Fs.Flow.words(m, p, i, rs)) == True{} : Bool})>) -> Traces(q, i, rs, tr):
  match h:
    case Tuple{+a, Tuple{+g, _}}:
      Tuple{a, Equal.trans(Nt.End, Fs.Flow.run(a, q, i, rs), Fs.Flow.run(m, p, i, rs), Nu.Trace.end(tr), g, e)}

def traces.on(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +small: Small(n, ds, hs), +i: T.Bytes(), +rs: X.Bs(), +tr: Se3.Session.Trace, h: Traces(R.Prog(n, ds, hs), i, rs, tr)) -> Traces(X.Joined(n, ds, hs), i, rs, tr):
  match h:
    case Tuple{+m, +e}:
      traces.to(R.Prog(n, ds, hs), X.Joined(n, ds, hs), i, rs, tr, m, e, Jt.says(~Tune.limits(), R.Prog(n, ds, hs), small, i, rs, m, (%Equal.sym(Nt.End, Fs.Flow.run(m, R.Prog(n, ds, hs), i, rs), Nu.Trace.end(tr), e) : {Ss3.End.is_said(_) == True{} : Bool}; said.trace(tr))))

# what is true in the whole run
def fine(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +m: X.Made, +mf: X.Made.fine(m, X.Joined(n, ds, hs)), +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +am: Gc.And(X.Ample.if(free, ds, i, rs, pages), X.Limited(free, lim, X.Joined(n, ds, hs), i, rs, pages))) -> X.Fixed.fine(Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)):
  Tuple{mf, Tuple{Pg.most(pages), Tuple{n, Tuple{ds, Tuple{hs, Tuple{ok, Tuple{small, Tuple{{==}, am}}}}}}}}

# Any number of steps
# -------------------

def alt.of(+m: X.Made, +pages: Word(64n), +k: Word(16n), +r: R.Run, o: Oc.Outcome, h: Lo.Said(~X.Fixed, ~X.Good, X.Fixed{r, m, pages, k, Gc.Lim.none{}}, o)) -> Gc.Alt({o == Oc.Outcome.not_done{} : Oc.Outcome}, R.Good(r, o)):
  match o:
    case Oc.Outcome.halt{+a, +b}:
      Inr{h}
    case Oc.Outcome.yield{+a}:
      Inr{h}
    case Oc.Outcome.out_of_memory{}:
      Inr{h}
    case Oc.Outcome.out_of_stack{}:
      Inr{h}
    case Oc.Outcome.refused{}:
      Inr{h}
    case Oc.Outcome.no_result{}:
      Inr{h}
    case Oc.Outcome.unsupported{}:
      Inr{h}
    case Oc.Outcome.trap{}:
      Inr{h}
    case Oc.Outcome.not_done{}:
      Inl{{==}}

def safe.go(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +fi: X.Fixed.fine(Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{})), first: Sigma<Maybe<&2, Nat>, c => Sa.Count(None{}, c) & (@+n: Nat -> Sa.First.at(Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}), c, n))>, laws: Laws(), +f: Nat, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows()) ->
  J.Said(Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}), Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{})))):
  match first:
    case Tuple{+c, Tuple{+ec, g}}:
      +z = {Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}) : X.Fixed}
      J.safe(f, laws(1n+f), z, X.Fixed.host(z), X.Fixed.b(z), Sa.Pos.first(z, c, None{}), Sa.First.x(z, order, ts, gs), Sa.inv.of(z, c, None{}, order, ts, gs, fi, Unit{}, Unit{}, g(Sv.Spirv.turn(ts))))

def safe.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, X.Joined(n, ds, hs)), +dec: Decodes(w, m), first: Sa.First.start.law(), laws: Laws(), +f: Nat, +i: T.Bytes(), +rs: X.Bs(), d: Sv.Spirv.Driver) ->
  Gc.Alt({Sv.Spirv.run(f, w, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, R.Good(R.Run{X.Joined(n, ds, hs), i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d))):
  match d:
    case Sv.Spirv.Driver{+pages, +gs, False{}, +ts, +k, +order}:
      Inr{refused(X.Joined(n, ds, hs), i, rs, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, False{}, ts, k, order}), run.no(w, X.Joined(n, ds, hs), m, dec, f, i, rs, pages, k, order, ts, gs))}
    case Sv.Spirv.Driver{+pages, +gs, True{}, +ts, +k, +order}:
      +q = {X.Joined(n, ds, hs) : Fs.Prog}
      +z = {Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}) : X.Fixed}
      +o = {Sv.Spirv.go(f, Sa.First.x(z, order, ts, gs), X.Fixed.host(z)) : Oc.Outcome}
      %Equal.sym(Oc.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, k, order}), o, run.is(w, q, m, dec, f, i, rs, False{}, pages, k, Gc.Lim.none{}, order, ts, gs)) : Gc.Alt({_ == Oc.Outcome.not_done{} : Oc.Outcome}, R.Good(R.Run{q, i, rs, False{}}, _))
      +fi = {fine(n, ds, hs, ok, small, m, mf, i, rs, False{}, pages, k, Gc.Lim.none{}, Tuple{Unit{}, {==}}) : X.Fixed.fine(z)}
      alt.of(m, pages, k, R.Run{q, i, rs, False{}}, o, safe.go(q, m, i, rs, pages, k, fi, first(z)(None{})(fi)(Unit{}), laws, f, order, ts, gs))

def alt.back(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +i: T.Bytes(), +rs: X.Bs(), +o: Oc.Outcome, h: Gc.Alt({o == Oc.Outcome.not_done{} : Oc.Outcome}, R.Good(R.Run{X.Joined(n, ds, hs), i, rs, False{}}, o))) -> Gc.Alt({o == Oc.Outcome.not_done{} : Oc.Outcome}, R.Good(R.Run{R.Prog(n, ds, hs), i, rs, False{}}, o)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{g}:
      Inr{good.back(n, ds, hs, ok, small, i, rs, False{}, o, g)}

# LAW
def safe(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, X.Joined(n, ds, hs)), +dec: Decodes(w, m), first: Sa.First.start.law(), laws: Laws()) -> R.Safe(w, R.Prog(n, ds, hs)):
  +f => +i => +rs => +d => alt.back(n, ds, hs, ok, small, i, rs, Sv.Spirv.run(f, w, i, rs, d), safe.at(n, ds, hs, ok, small, w, m, mf, dec, first, laws, f, i, rs, d))

# One number of steps
# -------------------

def Bounded(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim) -> Type:
  Sigma<Nat, f => @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> X.Grants(free, gs) -> R.Good(R.Run{q, i, rs, free}, Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, free, pages, k, lim), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, free, pages, k, lim))))>

def bounded.of(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(Of(q, m, i, rs, free, pages, k, lim)), +c: Nat, g: @+n: Nat -> Sa.First.at(Of(q, m, i, rs, free, pages, k, lim), Some{c}, n), laws: Laws(), h: Hp.Ex(Nat, n => Sa.Counted(Some{n}, Some{c}, Of(q, m, i, rs, free, pages, k, lim)))) -> Bounded(q, m, i, rs, free, pages, k, lim):
  match h:
    case Tuple{+n, +cn}:
      +z = {Of(q, m, i, rs, free, pages, k, lim) : X.Fixed}
      Tuple{Nat.add(Lo.Enough(X.Fixed.b(z), n), 0n), +order => +ts => +gs => +gr => J.ends(n, laws(1n+n), z, X.Fixed.host(z), X.Fixed.b(z), 0n, Sa.Pos.first(z, Some{c}, Some{n}), Sa.First.x(z, order, ts, gs),
        Sa.inv.of(z, Some{c}, Some{n}, order, ts, gs, fi, gr, cn, g(Sv.Spirv.turn(ts))), Tuple{n, Tuple{{==}, K.le.refl(n)}})}

def bounded.by(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(Of(q, m, i, rs, free, pages, k, lim)), laws: Laws(), +p: Nat, +tr: Se3.Session.Trace, +e: Sa.Traced(Of(q, m, i, rs, free, pages, k, lim), p, tr), h: Sigma<Maybe<&2, Nat>, c => Sa.Count(Some{tr}, c) & (@+n: Nat -> Sa.First.at(Of(q, m, i, rs, free, pages, k, lim), c, n))>) -> Bounded(q, m, i, rs, free, pages, k, lim):
  match h:
    case Tuple{+c, Tuple{Tuple{+a, +ec}, g}}:
      +z = {Of(q, m, i, rs, free, pages, k, lim) : X.Fixed}
      bounded.of(q, m, i, rs, free, pages, k, lim, fi, a, (%ec : @+n: Nat -> Sa.First.at(Of(q, m, i, rs, free, pages, k, lim), _, n); g), laws, Sa.counted(z, a, Sa.rest.of(rs, z, p, tr, e, 0n, p, Nil{}, None{}, i, Tuple{{==}, Tuple{{==}, {==}}})))

def bounded(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(Of(q, m, i, rs, free, pages, k, lim)), first: Sa.First.start.law(), laws: Laws(), +p: Nat, +tr: Se3.Session.Trace, +e: Sa.Traced(Of(q, m, i, rs, free, pages, k, lim), p, tr)) -> Bounded(q, m, i, rs, free, pages, k, lim):
  bounded.by(q, m, i, rs, free, pages, k, lim, fi, laws, p, tr, e, first(Of(q, m, i, rs, free, pages, k, lim))(Some{tr})(fi)(Tuple{p, e}))

# the trace of Flow, with the blocks that the lanes run
def traced(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(Of(q, m, i, rs, free, pages, k, lim)), +p: Nat, +tr: Se3.Session.Trace, +e: {Fs.Flow.run(p, q, i, rs) == Nu.Trace.end(tr) : Nt.End}) -> Sa.Traced(Of(q, m, i, rs, free, pages, k, lim), p, tr):
  match fi:
    case Tuple{Tuple{+eb, _}, _}:
      %eb : {Fs.Flow.run.of(p, _, i, rs) == Nu.Trace.end(tr) : Nt.End}
      e

def Size.pages(m: Sp.Size) -> Word(64n):
  match m:
    case Sp.Size{a, _}:
      a

def Size.groups(m: Sp.Size) -> Word(16n):
  match m:
    case Sp.Size{_, b}:
      b

# a driver of the size
def ends.at(+q: Fs.Prog, +w: T.Bytes(), +m: X.Made, +dec: Decodes(w, m), +i: T.Bytes(), +rs: X.Bs(), +f: Nat, d: Sv.Spirv.Driver, +pages: Word(64n), +k: Word(16n), +e: {Sp.Size.of(d) == Sp.Size{pages, k} : Sp.Size},
  g: @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> X.Grants(False{}, gs) -> R.Good(R.Run{q, i, rs, False{}}, Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}))))) -> R.Good(R.Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d)):
  match d:
    case Sv.Spirv.Driver{+p1, +gs, False{}, +ts, +k1, +order}:
      refused(q, i, rs, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{p1, gs, False{}, ts, k1, order}), run.no(w, q, m, dec, f, i, rs, p1, k1, order, ts, gs))
    case Sv.Spirv.Driver{+p1, +gs, True{}, +ts, +k1, +order}:
      +ep = {Equal.cong(Sp.Size, Word(64n), x => Size.pages(x), Sp.Size{p1, k1}, Sp.Size{pages, k}, e) : {p1 == pages : Word(64n)}}
      +ek = {Equal.cong(Sp.Size, Word(16n), x => Size.groups(x), Sp.Size{p1, k1}, Sp.Size{pages, k}, e) : {k1 == k : Word(16n)}}
      %Equal.sym(Word(64n), p1, pages, ep) : R.Good(R.Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{_, gs, True{}, ts, k1, order}))
      %Equal.sym(Word(16n), k1, k, ek) : R.Good(R.Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, _, order}))
      +z = {Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}) : X.Fixed}
      %Equal.sym(Oc.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, k, order}), Sv.Spirv.go(f, Sa.First.x(z, order, ts, gs), X.Fixed.host(z)), run.is(w, q, m, dec, f, i, rs, False{}, pages, k, Gc.Lim.none{}, order, ts, gs)) : R.Good(R.Run{q, i, rs, False{}}, _)
      g(order)(ts)(gs)(Unit{})

def open.ok(ok: Bool, +gs: X.Grows(), +o: {Bool.and(ok, Sv.Spirv.grants(gs)) == True{} : Bool}) -> K.P2({ok == True{} : Bool}, {Sv.Spirv.grants(gs) == True{} : Bool}):
  match ok:
    case True{}:
      Tuple{{==}, o}
    case False{}:
      K.ff(K.P2({False{} == True{} : Bool}, {Sv.Spirv.grants(gs) == True{} : Bool}), o)

# an open driver of the size
def fits.at(+q: Fs.Prog, +w: T.Bytes(), +m: X.Made, +dec: Decodes(w, m), +i: T.Bytes(), +rs: X.Bs(), +f: Nat, d: Sv.Spirv.Driver, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +e: {Sp.Size.of(d) == Sp.Size{pages, k} : Sp.Size}, +op: {Sv.Spirv.Driver.is_open(d) == True{} : Bool},
  g: @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> X.Grants(True{}, gs) -> R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, True{}, pages, k, lim), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, True{}, pages, k, lim))))) -> R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d)):
  match d:
    case Sv.Spirv.Driver{+p1, +gs, False{}, +ts, +k1, +order}:
      K.ff(R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{p1, gs, False{}, ts, k1, order})), op)
    case Sv.Spirv.Driver{+p1, +gs, True{}, +ts, +k1, +order}:
      +ep = {Equal.cong(Sp.Size, Word(64n), x => Size.pages(x), Sp.Size{p1, k1}, Sp.Size{pages, k}, e) : {p1 == pages : Word(64n)}}
      +ek = {Equal.cong(Sp.Size, Word(16n), x => Size.groups(x), Sp.Size{p1, k1}, Sp.Size{pages, k}, e) : {k1 == k : Word(16n)}}
      %Equal.sym(Word(64n), p1, pages, ep) : R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{_, gs, True{}, ts, k1, order}))
      %Equal.sym(Word(16n), k1, k, ek) : R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, _, order}))
      +z = {Of(q, m, i, rs, True{}, pages, k, lim) : X.Fixed}
      %Equal.sym(Oc.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, k, order}), Sv.Spirv.go(f, Sa.First.x(z, order, ts, gs), X.Fixed.host(z)), run.is(w, q, m, dec, f, i, rs, True{}, pages, k, lim, order, ts, gs)) : R.Good(R.Run{q, i, rs, True{}}, _)
      g(order)(ts)(gs)(op)

def ends.with(+q: Fs.Prog, +w: T.Bytes(), +m: X.Made, +dec: Decodes(w, m), +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), h: Bounded(q, m, i, rs, False{}, pages, k, Gc.Lim.none{})) -> Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == Sp.Size{pages, k} : Sp.Size} -> R.Good(R.Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match h:
    case Tuple{+f, g}:
      Tuple{f, +d => +e => ends.at(q, w, m, dec, i, rs, f, d, pages, k, e, g)}

def fits.with(+q: Fs.Prog, +w: T.Bytes(), +m: X.Made, +dec: Decodes(w, m), +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, h: Bounded(q, m, i, rs, True{}, pages, k, lim)) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == Sp.Size{pages, k} : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match h:
    case Tuple{+f, g}:
      Tuple{f, +d => +e => +op => fits.at(q, w, m, dec, i, rs, f, d, pages, k, lim, e, op, g)}

def ends.size(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, X.Joined(n, ds, hs)), +dec: Decodes(w, m), first: Sa.First.start.law(), laws: Laws(), +i: T.Bytes(), +rs: X.Bs(), +tr: Se3.Session.Trace, z: Sp.Size, h: Sigma<Nat, a => {Fs.Flow.run(a, X.Joined(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}>) -> Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == z : Sp.Size} -> R.Good(R.Run{X.Joined(n, ds, hs), i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match z h:
    case Sp.Size{+pages, +k} Tuple{+p, +e}:
      +q = {X.Joined(n, ds, hs) : Fs.Prog}
      +fi = {fine(n, ds, hs, ok, small, m, mf, i, rs, False{}, pages, k, Gc.Lim.none{}, Tuple{Unit{}, {==}}) : X.Fixed.fine(Of(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}))}
      ends.with(q, w, m, dec, i, rs, pages, k, bounded(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}, fi, first, laws, p, tr, traced(q, m, i, rs, False{}, pages, k, Gc.Lim.none{}, fi, p, tr, e)))

def ends.back(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +w: T.Bytes(), +i: T.Bytes(), +rs: X.Bs(), +z: Sp.Size, h: Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == z : Sp.Size} -> R.Good(R.Run{X.Joined(n, ds, hs), i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d))>) -> Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == z : Sp.Size} -> R.Good(R.Run{R.Prog(n, ds, hs), i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match h:
    case Tuple{+f, g}:
      Tuple{f, +d => +e => good.back(n, ds, hs, ok, small, i, rs, False{}, Sv.Spirv.run(f, w, i, rs, d), g(d)(e))}

# LAW
def ends(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, X.Joined(n, ds, hs)), +dec: Decodes(w, m), first: Sa.First.start.law(), laws: Laws()) -> R.Ends(w, R.Prog(n, ds, hs)):
  +i => +rs => +tr => +z => h => ends.back(n, ds, hs, ok, small, w, i, rs, z, ends.size(n, ds, hs, ok, small, w, m, mf, dec, first, laws, i, rs, tr, z, traces.on(n, ds, hs, small, i, rs, tr, h)))

# LAW, codec: with the memory of the law there is a limit that the program stays in
def Limit.law() -> Type:
  @+n: Nat -> @+ds: List<&2, Bk.Def> -> @+hs: List<&2, Nt.Home> -> @+i: T.Bytes() -> @+rs: X.Bs() -> @+pages: Word(64n) -> Pr.Homes.are_ok(~Tune.limits(), n, ds, hs) -> X.Ample(ds, i, rs, pages) -> Hp.Ex(Gc.Lim, lim => X.Limited(True{}, lim, X.Joined(n, ds, hs), i, rs, pages))

def fits.lim(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, X.Joined(n, ds, hs)), +dec: Decodes(w, m), first: Sa.First.start.law(), laws: Laws(), +i: T.Bytes(), +rs: X.Bs(), +tr: Se3.Session.Trace, +pages: Word(64n), +k: Word(16n), +am: X.Ample(ds, i, rs, pages), +b: Nat, +e: {Fs.Flow.run(b, X.Joined(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}, h: Hp.Ex(Gc.Lim, lim => X.Limited(True{}, lim, X.Joined(n, ds, hs), i, rs, pages))) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == Sp.Size{pages, k} : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> R.Good(R.Run{X.Joined(n, ds, hs), i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match h:
    case Tuple{+lim, +lm}:
      +q = {X.Joined(n, ds, hs) : Fs.Prog}
      +fi = {fine(n, ds, hs, ok, small, m, mf, i, rs, True{}, pages, k, lim, Tuple{am, lm}) : X.Fixed.fine(Of(q, m, i, rs, True{}, pages, k, lim))}
      fits.with(q, w, m, dec, i, rs, pages, k, lim, bounded(q, m, i, rs, True{}, pages, k, lim, fi, first, laws, b, tr, traced(q, m, i, rs, True{}, pages, k, lim, fi, b, tr, e)))

def fits.size(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, X.Joined(n, ds, hs)), +dec: Decodes(w, m), +p: T.Bytes(), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, first: Sa.First.start.law(), limit: Limit.law(), laws: Laws(), +i: T.Bytes(), +rs: X.Bs(), +ns: List<&2, Nat>, +tr: Se3.Session.Trace, z: Sp.Size,
  +gv: {Se3.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Se3.Session.Trace>}, +en: {Sp.Size.is_enough(p, i, rs, ns, z) == True{} : Bool}, h: Sigma<Nat, a => {Fs.Flow.run(a, X.Joined(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}>) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == z : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> R.Good(R.Run{X.Joined(n, ds, hs), i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match z en h:
    case Sp.Size{+pages, +k} +en1 Tuple{+b, +e}:
      +am = {Tuple{p, Tuple{ns, Tuple{tr, Tuple{rd, Tuple{gv, en1}}}}} : X.Ample(ds, i, rs, pages)}
      fits.lim(n, ds, hs, ok, small, w, m, mf, dec, first, laws, i, rs, tr, pages, k, am, b, e, limit(n)(ds)(hs)(i)(rs)(pages)(ok)(am))

def fits.back(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +w: T.Bytes(), +i: T.Bytes(), +rs: X.Bs(), +z: Sp.Size, h: Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == z : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> R.Good(R.Run{X.Joined(n, ds, hs), i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d))>) -> Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == z : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> R.Good(R.Run{R.Prog(n, ds, hs), i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match h:
    case Tuple{+f, g}:
      Tuple{f, +d => +e => +op => good.back(n, ds, hs, ok, small, i, rs, True{}, Sv.Spirv.run(f, w, i, rs, d), g(d)(e)(op))}

# LAW
def fits(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, X.Joined(n, ds, hs)), +dec: Decodes(w, m), +p: T.Bytes(), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, first: Sa.First.start.law(), limit: Limit.law(), laws: Laws()) -> R.Fits(w, p, R.Prog(n, ds, hs)):
  +i => +rs => +ns => +tr => +z => +gv => +en => h => fits.back(n, ds, hs, ok, small, w, i, rs, z, fits.size(n, ds, hs, ok, small, w, m, mf, dec, p, rd, first, limit, laws, i, rs, ns, tr, z, gv, en, traces.on(n, ds, hs, small, i, rs, tr, h)))

# LAW: the four laws of README 2.5. The premises that are laws come four times, as each of the four uses them
def Tracks() -> Type:
  Sa.First.start.law() & Laws()

def right(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: Small(n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, X.Joined(n, ds, hs)), +dec: Decodes(w, m), +p: T.Bytes(), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, t1: Tracks(), t2: Tracks(), t3: Tracks(), t4: Tracks(), limit: Limit.law()) -> Sp.Right(w, p):
  match t1 t2 t3 t4:
    case Tuple{a1, l1} Tuple{a2, l2} Tuple{a3, l3} Tuple{a4, l4}:
      R.right(w, p, n, ds, hs, ok, rd, safe(n, ds, hs, ok, small, w, m, mf, dec, a1, l1), safe(n, ds, hs, ok, small, w, m, mf, dec, a2, l2), ends(n, ds, hs, ok, small, w, m, mf, dec, a3, l3), fits(n, ds, hs, ok, small, w, m, mf, dec, p, rd, a4, limit, l4))
