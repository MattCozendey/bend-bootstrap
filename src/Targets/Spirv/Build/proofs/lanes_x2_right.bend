# X2: the four laws of a program with lanes
# =========================================
#
# LAW right: Sp.Right of ../../spec.bend for the bytes w that decode to what the compiler made of the book p. Premises: Made.fine and Decodes (what Build/group.bend makes, and its bytes), First.start.law, Fit.law, and the laws of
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

def Laws() -> Type:
  @+n: Nat -> J.Laws(n)

def Of(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n)) -> X.Fixed:
  X.Fixed{R.Run{q, i, rs, free}, m, pages, k}

# the bytes are the two modules and the code
def Decodes(+w: T.Bytes(), +m: X.Made) -> Data:
  {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(w), ws => Sv.Spirv.program(ws)) == Some{Sv.Spirv.Program{X.Made.parts(m), X.Made.code(m)}} : Maybe<&2, Sv.Spirv.Program>}

# what the host does with them
def run.is(+w: T.Bytes(), +q: Fs.Prog, +m: X.Made, +dec: Decodes(w, m), +f: Nat, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows()) ->
  {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, k, order}) == Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, free, pages, k), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, free, pages, k))) : Oc.Outcome}:
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(w), ws => Sv.Spirv.program(ws)), Some{Sv.Spirv.Program{X.Made.parts(m), X.Made.code(m)}}, dec) :
    {Sv.Spirv.start(_, True{}, f, X.Fixed.groups(Of(q, m, i, rs, free, pages, k)), Sv.Spirv.most(pages), order, ts, gs, Con{i, rs}) == Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, free, pages, k), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, free, pages, k))) : Oc.Outcome}
  {==}

# a driver that does not take the modules
def run.no(+w: T.Bytes(), +q: Fs.Prog, +m: X.Made, +dec: Decodes(w, m), +f: Nat, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows()) -> {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, False{}, ts, k, order}) == Oc.Outcome.refused{} : Oc.Outcome}:
  %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(w), ws => Sv.Spirv.program(ws)), Some{Sv.Spirv.Program{X.Made.parts(m), X.Made.code(m)}}, dec) :
    {Sv.Spirv.start(_, False{}, f, U32.inc(U32{Sd.Word.pad(16n, 16n, k)}), Sv.Spirv.most(pages), order, ts, gs, Con{i, rs}) == Oc.Outcome.refused{} : Oc.Outcome}
  {==}

def refused(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +o: Oc.Outcome, +e: {o == Oc.Outcome.refused{} : Oc.Outcome}) -> R.Good(R.Run{q, i, rs, False{}}, o):
  %Equal.sym(Oc.Outcome, o, Oc.Outcome.refused{}, e) : R.Good(R.Run{q, i, rs, False{}}, _)
  Inr{Tuple{{==}, {==}}}

# what is true in the whole run
def fine(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +m: X.Made, +mf: X.Made.fine(m, R.Prog(n, ds, hs)), +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +am: X.Ample.if(free, ds, i, rs, pages)) -> X.Fixed.fine(Of(R.Prog(n, ds, hs), m, i, rs, free, pages, k)):
  Tuple{mf, Tuple{Pg.most(pages), Tuple{n, Tuple{ds, Tuple{hs, Tuple{ok, Tuple{{==}, am}}}}}}}

# Any number of steps
# -------------------

def alt.of(+m: X.Made, +pages: Word(64n), +k: Word(16n), +r: R.Run, o: Oc.Outcome, h: Lo.Said(~X.Fixed, ~X.Good, X.Fixed{r, m, pages, k}, o)) -> Gc.Alt({o == Oc.Outcome.not_done{} : Oc.Outcome}, R.Good(r, o)):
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

def safe.go(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +fi: X.Fixed.fine(Of(q, m, i, rs, False{}, pages, k)), first: Sa.First.start.law(), laws: Laws(), +f: Nat, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows()) ->
  J.Said(Of(q, m, i, rs, False{}, pages, k), Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, False{}, pages, k), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, False{}, pages, k)))):
  +z = {Of(q, m, i, rs, False{}, pages, k) : X.Fixed}
  J.safe(f, laws(1n+f), z, X.Fixed.host(z), X.Fixed.b(z), Sa.Pos.first(z, None{}, None{}), Sa.First.x(z, order, ts, gs), Sa.inv.of(z, None{}, None{}, order, ts, gs, fi, Unit{}, Unit{}, Unit{}, first(z)(None{})(Sv.Spirv.turn(ts))(fi)(Unit{})))

def safe.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, R.Prog(n, ds, hs)), +dec: Decodes(w, m), first: Sa.First.start.law(), laws: Laws(), +f: Nat, +i: T.Bytes(), +rs: X.Bs(), d: Sv.Spirv.Driver) ->
  Gc.Alt({Sv.Spirv.run(f, w, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, R.Good(R.Run{R.Prog(n, ds, hs), i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d))):
  match d:
    case Sv.Spirv.Driver{+pages, +gs, False{}, +ts, +k, +order}:
      Inr{refused(R.Prog(n, ds, hs), i, rs, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, False{}, ts, k, order}), run.no(w, R.Prog(n, ds, hs), m, dec, f, i, rs, pages, k, order, ts, gs))}
    case Sv.Spirv.Driver{+pages, +gs, True{}, +ts, +k, +order}:
      +q = {R.Prog(n, ds, hs) : Fs.Prog}
      +z = {Of(q, m, i, rs, False{}, pages, k) : X.Fixed}
      +o = {Sv.Spirv.go(f, Sa.First.x(z, order, ts, gs), X.Fixed.host(z)) : Oc.Outcome}
      %Equal.sym(Oc.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, k, order}), o, run.is(w, q, m, dec, f, i, rs, False{}, pages, k, order, ts, gs)) : Gc.Alt({_ == Oc.Outcome.not_done{} : Oc.Outcome}, R.Good(R.Run{q, i, rs, False{}}, _))
      alt.of(m, pages, k, R.Run{q, i, rs, False{}}, o, safe.go(q, m, i, rs, pages, k, fine(n, ds, hs, ok, m, mf, i, rs, False{}, pages, k, Unit{}), first, laws, f, order, ts, gs))

# LAW
def safe(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, R.Prog(n, ds, hs)), +dec: Decodes(w, m), first: Sa.First.start.law(), laws: Laws()) -> R.Safe(w, R.Prog(n, ds, hs)):
  +f => +i => +rs => +d => safe.at(n, ds, hs, ok, w, m, mf, dec, first, laws, f, i, rs, d)

# One number of steps
# -------------------

def Bounded(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n)) -> Type:
  Sigma<Nat, f => @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> X.Grants(free, gs) -> R.Good(R.Run{q, i, rs, free}, Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, free, pages, k), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, free, pages, k))))>

def bounded.of(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +fi: X.Fixed.fine(Of(q, m, i, rs, free, pages, k)), +ft: X.Free.fit(free, Con{i, rs}), +c: Nat, +al: Sa.Alone(Some{c}, Of(q, m, i, rs, free, pages, k)), first: Sa.First.start.law(), laws: Laws(), h: Hp.Ex(Nat, n => Sa.Counted(Some{n}, Some{c}, Of(q, m, i, rs, free, pages, k)))) -> Bounded(q, m, i, rs, free, pages, k):
  match h:
    case Tuple{+n, +cn}:
      +z = {Of(q, m, i, rs, free, pages, k) : X.Fixed}
      Tuple{Nat.add(Lo.Enough(X.Fixed.b(z), n), 0n), +order => +ts => +gs => +gr => J.ends(n, laws(1n+n), z, X.Fixed.host(z), X.Fixed.b(z), 0n, Sa.Pos.first(z, Some{c}, Some{n}), Sa.First.x(z, order, ts, gs),
        Sa.inv.of(z, Some{c}, Some{n}, order, ts, gs, fi, gr, ft, cn, first(z)(Some{c})(Sv.Spirv.turn(ts))(fi)(al)), Tuple{n, Tuple{{==}, K.le.refl(n)}})}

def bounded(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +fi: X.Fixed.fine(Of(q, m, i, rs, free, pages, k)), +ft: X.Free.fit(free, Con{i, rs}), first: Sa.First.start.law(), laws: Laws(), +p: Nat, +tr: Se3.Session.Trace, +e: Sa.Traced(Of(q, m, i, rs, free, pages, k), p, tr)) -> Bounded(q, m, i, rs, free, pages, k):
  +z = {Of(q, m, i, rs, free, pages, k) : X.Fixed}
  +c = {Sa.Alone.steps(X.Fixed.size(z), i, rs, p) : Nat}
  bounded.of(q, m, i, rs, free, pages, k, fi, ft, c, Tuple{p, Tuple{tr, Tuple{e, {==}}}}, first, laws, Sa.counted(z, c, Sa.rest.of(rs, z, p, tr, e, 0n, p, Nil{}, None{}, i, Tuple{{==}, Tuple{{==}, {==}}})))

# the trace of Flow, with the blocks that the lanes run
def traced(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +fi: X.Fixed.fine(Of(q, m, i, rs, free, pages, k)), +p: Nat, +tr: Se3.Session.Trace, +e: {Fs.Flow.run(p, q, i, rs) == Nu.Trace.end(tr) : Nt.End}) -> Sa.Traced(Of(q, m, i, rs, free, pages, k), p, tr):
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
  g: @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> X.Grants(False{}, gs) -> R.Good(R.Run{q, i, rs, False{}}, Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, False{}, pages, k), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, False{}, pages, k))))) -> R.Good(R.Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d)):
  match d:
    case Sv.Spirv.Driver{+p1, +gs, False{}, +ts, +k1, +order}:
      refused(q, i, rs, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{p1, gs, False{}, ts, k1, order}), run.no(w, q, m, dec, f, i, rs, p1, k1, order, ts, gs))
    case Sv.Spirv.Driver{+p1, +gs, True{}, +ts, +k1, +order}:
      +ep = {Equal.cong(Sp.Size, Word(64n), x => Size.pages(x), Sp.Size{p1, k1}, Sp.Size{pages, k}, e) : {p1 == pages : Word(64n)}}
      +ek = {Equal.cong(Sp.Size, Word(16n), x => Size.groups(x), Sp.Size{p1, k1}, Sp.Size{pages, k}, e) : {k1 == k : Word(16n)}}
      %Equal.sym(Word(64n), p1, pages, ep) : R.Good(R.Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{_, gs, True{}, ts, k1, order}))
      %Equal.sym(Word(16n), k1, k, ek) : R.Good(R.Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, _, order}))
      +z = {Of(q, m, i, rs, False{}, pages, k) : X.Fixed}
      %Equal.sym(Oc.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, k, order}), Sv.Spirv.go(f, Sa.First.x(z, order, ts, gs), X.Fixed.host(z)), run.is(w, q, m, dec, f, i, rs, False{}, pages, k, order, ts, gs)) : R.Good(R.Run{q, i, rs, False{}}, _)
      g(order)(ts)(gs)(Unit{})

def open.ok(ok: Bool, +gs: X.Grows(), +o: {Bool.and(ok, Sv.Spirv.grants(gs)) == True{} : Bool}) -> K.P2({ok == True{} : Bool}, {Sv.Spirv.grants(gs) == True{} : Bool}):
  match ok:
    case True{}:
      Tuple{{==}, o}
    case False{}:
      K.ff(K.P2({False{} == True{} : Bool}, {Sv.Spirv.grants(gs) == True{} : Bool}), o)

# an open driver of the size
def fits.at(+q: Fs.Prog, +w: T.Bytes(), +m: X.Made, +dec: Decodes(w, m), +i: T.Bytes(), +rs: X.Bs(), +f: Nat, d: Sv.Spirv.Driver, +pages: Word(64n), +k: Word(16n), +e: {Sp.Size.of(d) == Sp.Size{pages, k} : Sp.Size}, +op: {Sv.Spirv.Driver.is_open(d) == True{} : Bool},
  g: @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> X.Grants(True{}, gs) -> R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.go(f, Sa.First.x(Of(q, m, i, rs, True{}, pages, k), order, ts, gs), X.Fixed.host(Of(q, m, i, rs, True{}, pages, k))))) -> R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d)):
  match d:
    case Sv.Spirv.Driver{+p1, +gs, False{}, +ts, +k1, +order}:
      K.ff(R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{p1, gs, False{}, ts, k1, order})), op)
    case Sv.Spirv.Driver{+p1, +gs, True{}, +ts, +k1, +order}:
      +ep = {Equal.cong(Sp.Size, Word(64n), x => Size.pages(x), Sp.Size{p1, k1}, Sp.Size{pages, k}, e) : {p1 == pages : Word(64n)}}
      +ek = {Equal.cong(Sp.Size, Word(16n), x => Size.groups(x), Sp.Size{p1, k1}, Sp.Size{pages, k}, e) : {k1 == k : Word(16n)}}
      %Equal.sym(Word(64n), p1, pages, ep) : R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{_, gs, True{}, ts, k1, order}))
      %Equal.sym(Word(16n), k1, k, ek) : R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, _, order}))
      +z = {Of(q, m, i, rs, True{}, pages, k) : X.Fixed}
      %Equal.sym(Oc.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{pages, gs, True{}, ts, k, order}), Sv.Spirv.go(f, Sa.First.x(z, order, ts, gs), X.Fixed.host(z)), run.is(w, q, m, dec, f, i, rs, True{}, pages, k, order, ts, gs)) : R.Good(R.Run{q, i, rs, True{}}, _)
      g(order)(ts)(gs)(op)

def ends.with(+q: Fs.Prog, +w: T.Bytes(), +m: X.Made, +dec: Decodes(w, m), +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), h: Bounded(q, m, i, rs, False{}, pages, k)) -> Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == Sp.Size{pages, k} : Sp.Size} -> R.Good(R.Run{q, i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match h:
    case Tuple{+f, g}:
      Tuple{f, +d => +e => ends.at(q, w, m, dec, i, rs, f, d, pages, k, e, g)}

def fits.with(+q: Fs.Prog, +w: T.Bytes(), +m: X.Made, +dec: Decodes(w, m), +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), h: Bounded(q, m, i, rs, True{}, pages, k)) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == Sp.Size{pages, k} : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> R.Good(R.Run{q, i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match h:
    case Tuple{+f, g}:
      Tuple{f, +d => +e => +op => fits.at(q, w, m, dec, i, rs, f, d, pages, k, e, op, g)}

def ends.size(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, R.Prog(n, ds, hs)), +dec: Decodes(w, m), first: Sa.First.start.law(), laws: Laws(), +i: T.Bytes(), +rs: X.Bs(), +tr: Se3.Session.Trace, z: Sp.Size, h: Sigma<Nat, a => {Fs.Flow.run(a, R.Prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}>) -> Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == z : Sp.Size} -> R.Good(R.Run{R.Prog(n, ds, hs), i, rs, False{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match z h:
    case Sp.Size{+pages, +k} Tuple{+p, +e}:
      +q = {R.Prog(n, ds, hs) : Fs.Prog}
      +fi = {fine(n, ds, hs, ok, m, mf, i, rs, False{}, pages, k, Unit{}) : X.Fixed.fine(Of(q, m, i, rs, False{}, pages, k))}
      ends.with(q, w, m, dec, i, rs, pages, k, bounded(q, m, i, rs, False{}, pages, k, fi, Unit{}, first, laws, p, tr, traced(q, m, i, rs, False{}, pages, k, fi, p, tr, e)))

# LAW
def ends(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, R.Prog(n, ds, hs)), +dec: Decodes(w, m), first: Sa.First.start.law(), laws: Laws()) -> R.Ends(w, R.Prog(n, ds, hs)):
  +i => +rs => +tr => +z => h => ends.size(n, ds, hs, ok, w, m, mf, dec, first, laws, i, rs, tr, z, h)

def fits.size(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, R.Prog(n, ds, hs)), +dec: Decodes(w, m), +p: T.Bytes(), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, first: Sa.First.start.law(), fit: Sa.Fit.law(), laws: Laws(), +i: T.Bytes(), +rs: X.Bs(), +ns: List<&2, Nat>, +tr: Se3.Session.Trace, z: Sp.Size,
  +gv: {Se3.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Se3.Session.Trace>}, +en: {Sp.Size.is_enough(p, i, rs, ns, z) == True{} : Bool}, h: Sigma<Nat, a => {Fs.Flow.run(a, R.Prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}>) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == z : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> R.Good(R.Run{R.Prog(n, ds, hs), i, rs, True{}}, Sv.Spirv.run(f, w, i, rs, d))>:
  match z en h:
    case Sp.Size{+pages, +k} +en1 Tuple{+b, +e}:
      +q = {R.Prog(n, ds, hs) : Fs.Prog}
      +fi = {fine(n, ds, hs, ok, m, mf, i, rs, True{}, pages, k, Tuple{p, Tuple{ns, Tuple{tr, Tuple{rd, Tuple{gv, en1}}}}}) : X.Fixed.fine(Of(q, m, i, rs, True{}, pages, k))}
      fits.with(q, w, m, dec, i, rs, pages, k, bounded(q, m, i, rs, True{}, pages, k, fi, fit(Of(q, m, i, rs, True{}, pages, k))(fi), first, laws, b, tr, traced(q, m, i, rs, True{}, pages, k, fi, b, tr, e)))

# LAW
def fits(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, R.Prog(n, ds, hs)), +dec: Decodes(w, m), +p: T.Bytes(), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, first: Sa.First.start.law(), fit: Sa.Fit.law(), laws: Laws()) -> R.Fits(w, p, R.Prog(n, ds, hs)):
  +i => +rs => +ns => +tr => +z => +gv => +en => h => fits.size(n, ds, hs, ok, w, m, mf, dec, p, rd, first, fit, laws, i, rs, ns, tr, z, gv, en, h)

# LAW: the four laws of README 2.5. The premises that are laws come four times, as each of the four uses them
def Tracks() -> Type:
  Sa.First.start.law() & Laws()

def right(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +w: T.Bytes(), +m: X.Made, +mf: X.Made.fine(m, R.Prog(n, ds, hs)), +dec: Decodes(w, m), +p: T.Bytes(), +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, t1: Tracks(), t2: Tracks(), t3: Tracks(), t4: Tracks(), fit: Sa.Fit.law()) -> Sp.Right(w, p):
  match t1 t2 t3 t4:
    case Tuple{a1, l1} Tuple{a2, l2} Tuple{a3, l3} Tuple{a4, l4}:
      R.right(w, p, n, ds, hs, ok, rd, safe(n, ds, hs, ok, w, m, mf, dec, a1, l1), safe(n, ds, hs, ok, w, m, mf, dec, a2, l2), ends(n, ds, hs, ok, w, m, mf, dec, a3, l3), fits(n, ds, hs, ok, w, m, mf, dec, p, rd, a4, fit, l4))
