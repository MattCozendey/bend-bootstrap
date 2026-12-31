# roles: the stretches of a step of a main, one after the other
# =============================================================
#
# After its row a main runs its program until its step ends. Each stretch of steps.bend ends the step or comes to the next one. z: with this many steps
# of Flow each turn of the run ends, when this is known; then the chain has a bound (main_far.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../target.bend as T
import ../main.bend as Ma
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./value_flow.bend as Vf
import ./turns_flow.bend as Tf
import ./goes_map.bend as Gm
import ./main_row_spec.bend as Ms
import ./main_end_spec.bend as Me
import ./main_far.bend as Fa
import ./steps.bend as Sp

# THE LAWS OF THE STRETCHES, once, and n times (as in work_chain.bend)
def Laws(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  Sp.Main.block.law(~memory, ~limits, ~steps) & Sp.Cut.law(~memory, ~limits, ~steps) & Sp.Offer.law(~memory, ~limits, ~steps) & Sp.Join.law(~memory, ~limits, ~steps) & Sp.Done.law(~memory, ~limits)

def Many(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Laws(~memory, ~limits, ~steps) & Many(~memory, ~limits, ~steps, m)

# The end of a chain
# ------------------

# y: the steps of Flow that are enough for each turn, when they are known
def Known(y: Maybe<&2, Nat>, +run: Ro.Run) -> Data:
  match y:
    case None{}: Unit
    case Some{z}: Fa.Over(z, run)

def Within(y: Maybe<&2, Nat>, +run: Ro.Run, +a: Sp.Far) -> Data:
  match y:
    case None{}: Unit
    case Some{z}: Fa.Within(Fa.Run.turns(run), z, a)

def Short(y: Maybe<&2, Nat>, +max: Nat, +b: Nat, +run: Ro.Run, +a: Sp.Far, +n: Nat) -> Data:
  match y:
    case None{}: Unit
    case Some{z}: Gc.Lt(n, Fa.All(z, max, b, run, a))

# HOW A STEP OF A MAIN ENDS: the source program is wrong, or the step has too few steps, or it gives up, halts or says its message. a: how far the main
# was with n steps left
def Ends(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +max: Nat, +y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Far, +n: Nat, +e: Nt.Res) -> Type:
  Either<Gc.Alt(Sp.Run.wrong(run), Gc.And({e == Nt.Res.more{} : Nt.Res}, Short(y, max, b, run, a, n))), Either<Sp.Gives.up(e), Either<Sp.Main.halts(run, t, e), Sp.Main.tells(names, r, run, t, a, e)>>>

def short.first(y: Maybe<&2, Nat>, +max: Nat, +b: Nat, +run: Ro.Run, +a: Sp.Far, +n: Nat, +h: Gc.Lt(n, b)) -> Short(y, max, b, run, a, n):
  match y:
    case None{}: Unit{}
    case Some{+z}:
      K.lt.le.lt(n, b, Fa.All(z, max, b, run, a), h, K.le.trans(b, Fa.Most(Fa.Run.turns(run), z, b, a), Fa.All(z, max, b, run, a), K.le.add(b, Nat.mul(Fa.Left(Fa.Run.turns(run), z, a), b)), K.le.add(Fa.Most(Fa.Run.turns(run), z, b, a), Fa.Ends.cost(z, max, run))))

def short.back(y: Maybe<&2, Nat>, +max: Nat, +b: Nat, +run: Ro.Run, +a: Sp.Far, +c: Sp.Far, +n: Nat, +m: Nat, w: Within(y, run, c), +l: Sp.Far.less(a, c), f: Sp.Fuel(b, n, m), h: Short(y, max, b, run, c, m)) -> Short(y, max, b, run, a, n):
  match y w f h:
    case None{} _ _ _: Unit{}
    case Some{+z} +w1 Tuple{_, +fuel} +h1:
      Fa.all.back(Fa.Left(Fa.Run.turns(run), z, c), Fa.Left(Fa.Run.turns(run), z, a), b, Fa.Ends.cost(z, max, run), n, m, Fa.left.less(Fa.Run.turns(run), z, a, c, w1, l), fuel, h1)

# What the message says, from an earlier place
# --------------------------------------------

def last.back(l: Ro.Last, +r: Ro.Run, +main: Bool, +x: Sa.Cell, +t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, l, r, main, x, t, p)) -> Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, l, r, main, x, t, q):
  match l:
    case Ro.Last.go{}: k(t)(h)
    case Ro.Last.ask{Ro.Spot{+a, +n}}: Gm.ask.map(r, main, t, Sa.Cell.read(x, a, n), Sa.Cell.read(x, a, n), +bs => g => g, p, q, k, h)
    case Ro.Last.wait{+ts}: Gm.wait.map(ts, t, p, q, k, h)

def tell.back(w: Ro.Tell, +r: Ro.Run, +main: Bool, +ns: B.Names, +x: Sa.Cell, +t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Tell.is_right(~Sa.Cell, ~Sa.Cell.read, w, r, main, ns, x, t, p)) -> Ro.Tell.is_right(~Sa.Cell, ~Sa.Cell.read, w, r, main, ns, x, t, q):
  match w:
    case Ro.Tell{+es, +notes, +last}:
      (+s, h1) = h
      (h2, h3) = h1
      (s, (h2, Gm.next.map(t, s, u => Ro.Notes.are_right(notes, r, main, u, v => Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, last, r, main, x, v, p)), u => Ro.Notes.are_right(notes, r, main, u, v => Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, last, r, main, x, v, q)),
        +u => g => Gm.notes.map(notes, r, main, u, v => Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, last, r, main, x, v, p), v => Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, last, r, main, x, v, q), +v => j => last.back(last, r, main, x, v, p, q, k, j), g), h3)))

def left.back(+r: Sa.Role, +run: Ro.Run, +a: Sp.Far, +c: Sp.Far, +h: Ss.Here, +l: Sp.Far.less(a, c), +t: Ro.Talk, x: Sp.Main.left(r, run, c, h)(t)) -> Sp.Main.left(r, run, a, h)(t):
  (+p, x1) = x
  (+s, x2) = x1
  (+rs, x3) = x2
  (+f, x4) = x3
  (p, (s, (rs, (Fa.less.trans(a, c, Sp.Rests.far(p, s), l, f), x4))))

def tells.back(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +c: Sp.Far, +e: Nt.Res, +l: Sp.Far.less(a, c), x: Sp.Main.tells(names, r, run, t, c, e)) -> Sp.Main.tells(names, r, run, t, a, e):
  (+w, x1) = x
  (+h, x2) = x1
  (+s, f) = x2
  (w, (h, (s, +g => tell.back(w, run, True{}, names, Sa.Cell.at(Ss.Here.state(h), g), t, Sp.Main.left(r, run, c, h), Sp.Main.left(r, run, a, h), +v => j => left.back(r, run, a, c, h, l, v, j), f(g)))))

def back.at(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +max: Nat, +y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Far, +c: Sp.Far, +n: Nat, +m: Nat, +e: Nt.Res, +w: Within(y, run, c), +l: Sp.Far.less(a, c), +f: Sp.Fuel(b, n, m),
  h: Ends(names, r, run, t, max, y, b, c, m, e)) -> Ends(names, r, run, t, max, y, b, a, n, e):
  match h:
    case Inl{Inl{h1}}: Inl{Inl{h1}}
    case Inl{Inr{Tuple{em, s}}}: Inl{Inr{(em, short.back(y, max, b, run, a, c, n, m, w, l, f, s))}}
    case Inr{Inl{h1}}: Inr{Inl{h1}}
    case Inr{Inr{Inl{h1}}}: Inr{Inr{Inl{h1}}}
    case Inr{Inr{Inr{h1}}}: Inr{Inr{Inr{tells.back(names, r, run, t, a, c, e, l, h1)}}}

# FACT: the end of the chain after a stretch is the end of the chain before it
def back(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +max: Nat, +y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Far, +c: Sp.Far, +n: Nat, +m: Nat, +e: Nt.Res, +e2: Nt.Res, +eq: {e == e2 : Nt.Res}, +w: Within(y, run, c), +l: Sp.Far.less(a, c), +f: Sp.Fuel(b, n, m),
  h: Ends(names, r, run, t, max, y, b, c, m, e2)) -> Ends(names, r, run, t, max, y, b, a, n, e):
  %Equal.sym(Nt.Res, e, e2, eq) : Ends(names, r, run, t, max, y, b, a, n, _)
  back.at(names, r, run, t, max, y, b, a, c, n, m, e2, w, l, f, h)

def ends.of(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +max: Nat, +y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Far, +n: Nat, +e: Nt.Res, +c: Nat, w: Gc.Lt(n, c) -> Short(y, max, b, run, a, n), h: Sp.Main.ends(names, r, run, t, a, c, n, e)) -> Ends(names, r, run, t, max, y, b, a, n, e):
  match h:
    case Inl{Inl{h1}}: Inl{Inl{h1}}
    case Inl{Inr{Tuple{em, lt}}}: Inl{Inr{(em, w(lt))}}
    case Inr{h1}: Inr{h1}

# The places of a chain
# ---------------------

def next.same(s: Fl.Step, +b: Bool, h: {Rf.is_next(s) == b : Bool}) -> {Sp.Step.is_next(s) == b : Bool}:
  match s h:
    case Fl.Step.next{_} h1: h1
    case Fl.Step.done{_} h1: h1
    case Fl.Step.stuck{} h1: h1
    case Fl.Step.wrong{} h1: h1

def over.zero(+z: Nat, +bs: Tf.Bls(), +k0: Tf.Fn(), +i0: T.Bytes(), +rs: Tf.Bs(), +us: Tf.Bs(), +k: Tf.Fn(), +j: T.Bytes(), h: Gc.And({k0 == k : Tf.Fn()}, Gc.And({i0 == j : T.Bytes()}, {rs == us : Tf.Bs()})), +w: Tf.Ends(Tf.Run(z, bs, k0, i0, rs))) -> {Rf.is_next(Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(k, j)})) == False{} : Bool}:
  (+a, (+b, _)) = h
  %a : {Rf.is_next(Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(_, j)})) == False{} : Bool}
  %b : {Rf.is_next(Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(k0, _)})) == False{} : Bool}
  Rf.step.next(Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(k0, i0)}), Rf.turns.more(rs, Tf.Turn(z, bs, k0, i0), z, bs, w))

def over.next(+m: Nat, +z: Nat, +bs: Tf.Bls(), +k0: Tf.Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: Tf.Bs(), +us: Tf.Bs(), +a: T.Bytes(), +more: Tf.Bs(), +k: Tf.Fn(), +j: T.Bytes(), h: Tf.Next(m, z, bs, k0, i0, r, rest, us, a, more, k, j), +w: Tf.Ends(Tf.Run(z, bs, k0, i0, Con{r, rest})),
  ih: @+f: Fl.Val -> Tf.At(m, z, bs, Some{f}, r, rest, us, more, k, j) -> Tf.Ends(Tf.Run(z, bs, Some{f}, r, rest)) -> {Rf.is_next(Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(k, j)})) == False{} : Bool}) -> {Rf.is_next(Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(k, j)})) == False{} : Bool}:
  (+f, (+e, g)) = h
  ih(f)(g)(Rf.after.more(a, Tf.Run(z, bs, Some{f}, r, rest), (%e : Tf.Ends(Fs.Flow.turns(Con{r, rest}, _, z, bs)); w)))

# FACT: when the whole run ends, the turn at hand does
def over(t: Nat, +z: Nat, +bs: Tf.Bls(), +k0: Tf.Fn(), +i0: T.Bytes(), rs: Tf.Bs(), +us: Tf.Bs(), asked: Tf.Bs(), +k: Tf.Fn(), +j: T.Bytes(), h: Tf.At(t, z, bs, k0, i0, rs, us, asked, k, j), w: Tf.Ends(Tf.Run(z, bs, k0, i0, rs))) -> {Rf.is_next(Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(k, j)})) == False{} : Bool}:
  match t rs asked h w:
    case 0n +rs1 Nil{} h1 +w1: over.zero(z, bs, k0, i0, rs1, us, k, j, h1, w1)
    case 0n +rs1 Con{+a, +more} e _: Empty.absurd({Rf.is_next(Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(k, j)})) == False{} : Bool}, e)
    case 1n+(+m) Nil{} +as e _: Empty.absurd({Rf.is_next(Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(k, j)})) == False{} : Bool}, e)
    case 1n+(+m) Con{+r, +rest} Nil{} e _: Empty.absurd({Rf.is_next(Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(k, j)})) == False{} : Bool}, e)
    case 1n+(+m) Con{+r, +rest} Con{+a, +more} g +w1: over.next(m, z, bs, k0, i0, r, rest, us, a, more, k, j, g, w1, +f => x => v => over(m, z, bs, Some{f}, r, rest, us, more, k, j, x, v))

def Early(+w: Nat, +z: Nat, p: Sa.Place) -> Data:
  match p:
    case Sa.Place{t, m, _, _, _, _}: Gc.And(Gc.Le(t, w), Gc.Le(m, z))

# FACT: a place of the run is not past the last turn, nor past the end of its turn
def place.early(+z: Nat, run: Ro.Run, p: Sa.Place, +s: Fl.Step, kn: Fa.Over(z, run), h: Sa.Run.at(run, p, s)) -> Early(Fa.Run.turns(run), z, p):
  match run p kn h:
    case Ro.Run{+q, +y, +i, +rs} Sa.Place{+t, +m, +k, +j, +us, +asked} +kn1 Tuple{+n, Tuple{+at, Tuple{+e, +real}}}:
      +bs = {Fs.Prog.blocks(q) : List<&2, Fl.Block>}
      +o = {Fl.Step.next{Fs.Turn.start(k, j)} : Fl.Step}
      (Fa.turns.few(t, n, bs, None{}, i, rs, us, asked, k, j, at),
        Fa.early(m, z, bs, o, next.same(Fl.State.run(z, bs, o), False{}, over(t, z, bs, None{}, i, rs, us, asked, k, j, Tf.align(t, n, z, bs, None{}, i, rs, us, asked, k, j, at, kn1), kn1)), next.same(Fl.State.run(Nat.sub(m, 1n), bs, o), True{}, real)))

# FACT: the bound of Done.law for the value of the turn is in the sum
def place.done(+z: Nat, +max: Nat, run: Ro.Run, p: Sa.Place, +v: Fl.Val, kn: Fa.Over(z, run), h: Sa.Run.at(run, p, Fl.Step.done{v}), x: Early(Fa.Run.turns(run), z, p)) -> Gc.Le(Me.End.steps(max, v), Fa.Ends.cost(z, max, run)):
  match run p kn h x:
    case Ro.Run{+q, +y, +i, +rs} Sa.Place{+t, +m, +k, +j, +us, +asked} +kn1 Tuple{+n, Tuple{+at, Tuple{+e, _}}} Tuple{_, +le}:
      +bs = {Fs.Prog.blocks(q) : List<&2, Fl.Block>}
      +o = {Fl.Step.next{Fs.Turn.start(k, j)} : Fl.Step}
      +d = {Equal.trans(Fl.Step, Fl.State.run(z, bs, o), Fl.State.run(Nat.sub(z, m), bs, Fl.Step.done{v}), Fl.Step.done{v}, Vf.run.on(m, z, bs, o, Fl.Step.done{v}, le, e), Rf.run.end(Nat.sub(z, m), bs, Fl.Step.done{v}, {==})) : {Fl.State.run(z, bs, o) == Fl.Step.done{v} : Fl.Step}}
      %d : Gc.Le(Me.End.steps(max, Fa.Last.val(_)), Fa.Run.cost(z, max, bs, None{}, i, rs))
      Fa.cost.at(t, z, max, bs, None{}, i, rs, us, asked, k, j, Tf.align(t, n, z, bs, None{}, i, rs, us, asked, k, j, at, kn1))

def Paid(y: Maybe<&2, Nat>, +max: Nat, +run: Ro.Run, +v: Fl.Val) -> Data:
  match y:
    case None{}: Unit
    case Some{z}: Gc.Le(Me.End.steps(max, v), Fa.Ends.cost(z, max, run))

def paid.of(y: Maybe<&2, Nat>, +max: Nat, +run: Ro.Run, +p: Sa.Place, +v: Fl.Val, kn: Known(y, run), +h: Sa.Run.at(run, p, Fl.Step.done{v})) -> Paid(y, max, run, v):
  match y kn:
    case None{} _: Unit{}
    case Some{+z} +kn1: place.done(z, max, run, p, v, kn1, h, place.early(z, run, p, Fl.Step.done{v}, kn1, h))

def short.done(y: Maybe<&2, Nat>, +max: Nat, +b: Nat, +run: Ro.Run, +a: Sp.Far, +n: Nat, +v: Fl.Val, g: Paid(y, max, run, v), +h: Gc.Lt(n, Me.End.steps(max, v))) -> Short(y, max, b, run, a, n):
  match y g:
    case None{} _: Unit{}
    case Some{+z} +g1:
      K.lt.le.lt(n, Me.End.steps(max, v), Fa.All(z, max, b, run, a), h, K.le.trans(Me.End.steps(max, v), Fa.Ends.cost(z, max, run), Fa.All(z, max, b, run, a), g1, L.le.up(Fa.Most(Fa.Run.turns(run), z, b, a), Fa.Ends.cost(z, max, run))))

def stage.most(c: Sa.Now, rs: List<&2, Sa.Row>) -> Gc.Le(Sp.Now.stage(c, rs), 2n):
  match c rs:
    case Sa.Now.give{_} Nil{}: {==}
    case Sa.Now.give{_} Con{Sa.Row{_, None{}}, _}: {==}
    case Sa.Now.give{_} Con{Sa.Row{_, Some{_}}, _}: {==}
    case Sa.Now.call{_} _: {==}

def within.k(+w: Nat, +z: Nat, +t: Nat, +m: Nat, +k: Nat, x: Gc.And(Gc.Le(t, w), Gc.Le(m, z)), +l: Gc.Le(k, 2n)) -> Fa.Within(w, z, Sp.Far{t, m, k}):
  (a, b) = x
  (a, (b, l))

def within.runs(y: Maybe<&2, Nat>, +run: Ro.Run, p: Sa.Place, +c: Sa.Now, +rs: List<&2, Sa.Row>, kn: Known(y, run), h: Hp.Ex(Fl.Step, s => Sa.Run.at(run, p, s))) -> Within(y, run, Sp.Runs.far(p, c, rs)):
  match y p kn h:
    case None{} _ _ _: Unit{}
    case Some{+z} Sa.Place{+t, +m, +k, +j, +us, +asked} +kn1 Tuple{+s, +x}: within.k(Fa.Run.turns(run), z, t, m, Sp.Now.stage(c, rs), place.early(z, run, Sa.Place{t, m, k, j, us, asked}, s, kn1, x), stage.most(c, rs))

def within.offers(y: Maybe<&2, Nat>, +run: Ro.Run, p: Sa.Place, kn: Known(y, run), h: Hp.Ex(Fl.Step, s => Sa.Run.at(run, p, s))) -> Within(y, run, Sp.Offers.far(p)):
  match y p kn h:
    case None{} _ _ _: Unit{}
    case Some{+z} Sa.Place{+t, +m, +k, +j, +us, +asked} +kn1 Tuple{+s, +x}: within.k(Fa.Run.turns(run), z, t, m, 0n, place.early(z, run, Sa.Place{t, m, k, j, us, asked}, s, kn1, x), {==})

def within.cuts(y: Maybe<&2, Nat>, +run: Ro.Run, p: Sa.Place, kn: Known(y, run), h: Hp.Ex(Fl.Step, s => Sa.Run.at(run, p, s))) -> Within(y, run, Sp.Cuts.far(p)):
  match y p kn h:
    case None{} _ _ _: Unit{}
    case Some{+z} Sa.Place{+t, +m, +k, +j, +us, +asked} +kn1 Tuple{+s, +x}: within.k(Fa.Run.turns(run), z, t, m, 2n, place.early(z, run, Sa.Place{t, m, k, j, us, asked}, s, kn1, x), {==})

# where the source program is
def runs.at(r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +c: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, x: Sa.Main.runs(r, run, p, c, rs, t, o, ws, h)) -> Hp.Ex(Fl.Step, s => Sa.Run.at(run, p, s)):
  match r x:
    case Sa.Role{+x0, +gs, +b, +s, +cs, +q} Tuple{a, _}: (Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(c, Sa.Rows.real(rs))), a)

def runs.done(r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +c: Sa.Now, +v: Fl.Val, +e: {Sa.Now.on(c, Nil{}) == Ss.Call.done{v} : Ss.Call}, +t: Ro.Talk, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, x: Sa.Main.runs(r, run, p, c, Nil{}, t, o, ws, h)) -> Sa.Run.at(run, p, Fl.Step.done{v}):
  match r x:
    case Sa.Role{+x0, +gs, +b, +s, +cs, +q} Tuple{a, _}: (%e : Sa.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(q), _)); a)

def cuts.at(r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, x: Sa.Main.cuts(r, run, p, v, y, f, j, rs, t, o, ws, h)) -> Hp.Ex(Fl.Step, s => Sa.Run.at(run, p, s)):
  match r x:
    case Sa.Role{+x0, +gs, +b, +s, +cs, +q} Tuple{a, _}: (Ss.Call.step(Fs.Prog.blocks(q), Ss.Give.call(v, Con{f, Sa.Rows.real(rs)})), a)

def offer.at(+names: B.Names, r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +d: Ss.Call, f: Fl.Frame, +rs: List<&2, Sa.Row>, +path: Pa.Path, +j: Nat, +o: Pa.Offer, +ls: List<&2, Nt.Wd>, +h: Ss.Here, x: Sp.Offer.at(names, r, run, t, p, d, f, rs, path, j, o, ls, h)) -> Hp.Ex(Fl.Step, s => Sa.Run.at(run, p, s)):
  match r f x:
    case Sa.Role{+x0, +gs, +b, +s, +cs, +q} Fl.Frame{+fn, +vs} Tuple{+ws, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}:
      runs.at(Sa.Role{x0, gs, b, s, cs, q}, run, p, Sa.Now.call{d}, Con{Sa.Row{Fl.Frame{fn, vs}, None{}}, rs}, t, Ss.Go.jump{Ss.Call.fn(d)}, ws, h, a)

# One stretch
# -----------

# from where the program runs: a stretch, or an offer, or the end of the turn with the value v
def After(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +max: Nat, +p: Sa.Place, +a: Sp.Far, +b: Nat, +n: Nat, +e: Nt.Res) -> Type:
  Either<Sp.Main.next(names, r, run, t, a, b, n, e), Either<Sp.Main.offers(names, r, run, t, a, b, n, e), Sigma<Fl.Val, v => Sa.Run.at(run, p, Fl.Step.done{v}) & Sp.Main.ends(names, r, run, t, a, Me.End.steps(max, v), n, e)>>>

def after.block(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +max: Nat, +p: Sa.Place, +a: Sp.Far, +b: Nat, +n: Nat, +e: Nt.Res, x: Either<Sp.Main.next(names, r, run, t, a, b, n, e), Sp.Main.offers(names, r, run, t, a, b, n, e)>) -> After(names, r, run, t, max, p, a, b, n, e):
  match x:
    case Inl{h}: Inl{h}
    case Inr{h}: Inr{Inl{h}}

def far.offer(p: Sa.Place, +v: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>) -> {Sp.Offers.far(p) == Sp.Runs.far(p, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}) : Sp.Far}:
  match p:
    case Sa.Place{_, _, _, _, _, _}: {==}

def fuel.lt(+b: Nat, +n: Nat, +m: Nat, f: Sp.Fuel(b, n, m)) -> Gc.Lt(m, n):
  (lt, _) = f
  lt

def less.le(+m: Nat, +n: Nat, +h: Gc.Lt(m, n)) -> Gc.Le(m, n):
  K.le.trans(m, 1n+m, n, L.le.up(1n, m), K.lt.le(m, n, h))

def stretch(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, bk: Sp.Main.block.law(~memory, ~limits, ~steps), jn: Sp.Join.law(~memory, ~limits, ~steps), dn: Sp.Done.law(~memory, ~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +p: Sa.Place, c: Sa.Now, rs: List<&2, Sa.Row>, pl: Sp.Now.is_placed(c, rs), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here,
  x: Sa.Main.runs(r, run, p, c, rs, t, o, ws, h), mn: Th.Mines.right(run, Sa.Rows.mines(rs)), +m: Nat) -> After(names, r, run, t, max, p, Sp.Runs.far(p, c, rs), steps(r), m, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match c rs pl x mn:
    case Sa.Now.give{+v} Nil{} _ +x1 _: Inr{Inr{(v, (runs.done(r, run, p, Sa.Now.give{v}, v, {==}, t, o, ws, h, x1), dn(src, max, names, r, run, of, t, p, Sa.Now.give{v}, v, {==}, o, ws, h, x1, m)))}}
    case Sa.Now.give{+v} Con{Sa.Row{+f, None{}}, +rest} _ +x1 mn1: after.block(names, r, run, t, max, p, Sp.Runs.far(p, Sa.Now.give{v}, Con{Sa.Row{f, None{}}, rest}), steps(r), m, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)), bk(src, max, names, r, run, of, t, p, Sa.Now.give{v}, Con{Sa.Row{f, None{}}, rest}, Unit{}, o, ws, h, x1, mn1, m))
    case Sa.Now.give{+v} Con{Sa.Row{+f, Some{+j}}, +rest} _ +x1 mn1:
      Inl{(%far.offer(p, v, f, j, rest) : Sp.Main.next(names, r, run, t, _, steps(r), m, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r))); jn(src, max, names, r, run, of, t, p, v, f, j, rest, o, ws, h, x1, mn1, m))}
    case Sa.Now.call{Ss.Call.done{+v}} Nil{} _ +x1 _: Inr{Inr{(v, (runs.done(r, run, p, Sa.Now.call{Ss.Call.done{v}}, v, {==}, t, o, ws, h, x1), dn(src, max, names, r, run, of, t, p, Sa.Now.call{Ss.Call.done{v}}, v, {==}, o, ws, h, x1, m)))}}
    case Sa.Now.call{Ss.Call.done{+v}} Con{+w, +rest} no _ _: Empty.absurd(After(names, r, run, t, max, p, Sp.Runs.far(p, Sa.Now.call{Ss.Call.done{v}}, Con{w, rest}), steps(r), m, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r))), no)
    case Sa.Now.call{Ss.Call.block{+f1, +w1, +v1, +fs1}} +rs1 _ +x1 mn1: after.block(names, r, run, t, max, p, Sp.Runs.far(p, Sa.Now.call{Ss.Call.block{f1, w1, v1, fs1}}, rs1), steps(r), m, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)), bk(src, max, names, r, run, of, t, p, Sa.Now.call{Ss.Call.block{f1, w1, v1, fs1}}, rs1, Unit{}, o, ws, h, x1, mn1, m))
    case Sa.Now.call{Ss.Call.eval{+v1, +fs1}} +rs1 _ +x1 mn1: after.block(names, r, run, t, max, p, Sp.Runs.far(p, Sa.Now.call{Ss.Call.eval{v1, fs1}}, rs1), steps(r), m, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)), bk(src, max, names, r, run, of, t, p, Sa.Now.call{Ss.Call.eval{v1, fs1}}, rs1, Unit{}, o, ws, h, x1, mn1, m))
    case Sa.Now.call{Ss.Call.apply{+t1, +f1, +q1, +fs1}} +rs1 _ +x1 mn1: after.block(names, r, run, t, max, p, Sp.Runs.far(p, Sa.Now.call{Ss.Call.apply{t1, f1, q1, fs1}}, rs1), steps(r), m, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)), bk(src, max, names, r, run, of, t, p, Sa.Now.call{Ss.Call.apply{t1, f1, q1, fs1}}, rs1, Unit{}, o, ws, h, x1, mn1, m))
    case Sa.Now.call{Ss.Call.call{+t1, +q1, +f1, +v1, +fs1}} +rs1 _ +x1 mn1: after.block(names, r, run, t, max, p, Sp.Runs.far(p, Sa.Now.call{Ss.Call.call{t1, q1, f1, v1, fs1}}, rs1), steps(r), m, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)), bk(src, max, names, r, run, of, t, p, Sa.Now.call{Ss.Call.call{t1, q1, f1, v1, fs1}}, rs1, Unit{}, o, ws, h, x1, mn1, m))

def after.ends(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ofr: Sp.Offer.law(~memory, ~limits, ~steps), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +y: Maybe<&2, Nat>, +kn: Known(y, run), +p: Sa.Place, +a: Sp.Far, +m: Nat, +e: Nt.Res,
  k: @+a2: Sp.Far -> @+m2: Nat -> Gc.Le(m2, m) -> @+e2: Nt.Res -> Sp.Main.next(names, r, run, t, a2, steps(r), m2, e2) -> Ends(names, r, run, t, max, y, steps(r), a2, m2, e2),
  z: After(names, r, run, t, max, p, a, steps(r), m, e)) -> Ends(names, r, run, t, max, y, steps(r), a, m, e):
  match z:
    case Inl{x}: k(a)(m)(K.le.refl(m))(e)(x)
    case Inr{Inl{Tuple{+p2, Tuple{+d, Tuple{+f, Tuple{+rs, Tuple{+path, Tuple{+j, Tuple{+o, Tuple{+ls, Tuple{+h, Tuple{+m2, Tuple{+k2, Tuple{+eq, Tuple{+len, Tuple{+fu, Tuple{+fl, Tuple{+x, mn}}}}}}}}}}}}}}}}}}:
      back(names, r, run, t, max, y, steps(r), a, Sp.Offers.far(p2), m, m2, e, Sp.Offer.run(run, r, k2, m2, ls, h), eq, within.offers(y, run, p2, kn, offer.at(names, r, run, t, p2, d, f, rs, path, j, o, ls, h, x)), fl, fu,
        k(Sp.Offers.far(p2))(m2)(less.le(m2, m, fuel.lt(steps(r), m, m2, fu)))(Sp.Offer.run(run, r, k2, m2, ls, h))(ofr(src, max, names, r, run, of, t, p2, d, f, rs, path, j, o, ls, h, k2, len, x, mn, m2)))
    case Inr{Inr{Tuple{+v, Tuple{+at, x}}}}: ends.of(names, r, run, t, max, y, steps(r), a, m, e, Me.End.steps(max, v), +lt => short.done(y, max, steps(r), run, a, m, v, paid.of(y, max, run, p, v, kn, at), lt), x)

# The chain
# ---------

def left(+p: Nat, +n: Nat, +m: Nat, +le: Gc.Le(n, 1n+p), +lt: Gc.Lt(m, n)) -> Gc.Le(m, p):
  K.le.trans(1n+m, n, 1n+p, K.lt.le(m, n, lt), le)

# FACT: from what a stretch comes to, the step ends. s: at least the steps that are left
def chain(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, s: Nat, laws: Many(~memory, ~limits, ~steps, s), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +y: Maybe<&2, Nat>, +kn: Known(y, run), +a: Sp.Far, +n: Nat, +le: Gc.Le(n, s), +e: Nt.Res, x: Sp.Main.next(names, r, run, t, a, steps(r), n, e)) ->
  Ends(names, r, run, t, max, y, steps(r), a, n, e):
  match s laws le x:
    case +s1 _ _ Inl{h}: ends.of(names, r, run, t, max, y, steps(r), a, n, e, steps(r), +lt => short.first(y, max, steps(r), run, a, n, lt), h)
    case 0n _ +l1 Inr{Inl{Tuple{+p, Tuple{+c, Tuple{+rs, Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+fl, Tuple{+x1, Tuple{+pl, mn}}}}}}}}}}}}}}: K.lt.zero(Ends(names, r, run, t, max, y, steps(r), a, n, e), m, K.lt.le.lt(m, n, 0n, fuel.lt(steps(r), n, m, f), l1))
    case 0n _ +l1 Inr{Inr{Tuple{+p, Tuple{+v, Tuple{+u, Tuple{+fr, Tuple{+j, Tuple{+rs, Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+fl, Tuple{+x1, mn}}}}}}}}}}}}}}}}: K.lt.zero(Ends(names, r, run, t, max, y, steps(r), a, n, e), m, K.lt.le.lt(m, n, 0n, fuel.lt(steps(r), n, m, f), l1))
    case 1n+(+q) Tuple{Tuple{bk, Tuple{ct, Tuple{ofr, Tuple{jn, dn}}}}, more} +l1 Inr{Inl{Tuple{+p, Tuple{+c, Tuple{+rs, Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+fl, Tuple{+x1, Tuple{+pl, mn}}}}}}}}}}}}}}:
      back(names, r, run, t, max, y, steps(r), a, Sp.Runs.far(p, c, rs), n, m, e, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)), eq, within.runs(y, run, p, c, rs, kn, runs.at(r, run, p, c, rs, t, o, ws, h, x1)), fl, f,
        after.ends(~memory, ~limits, ~steps, ofr, src, max, names, r, run, of, t, y, kn, p, Sp.Runs.far(p, c, rs), m, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)),
          +a2 => +m2 => +l2 => +e2 => x2 => chain(~memory, ~limits, ~steps, q, more, src, max, names, r, run, of, t, y, kn, a2, m2, K.le.trans(m2, m, q, l2, left(q, n, m, l1, fuel.lt(steps(r), n, m, f))), e2, x2),
          stretch(~memory, ~limits, ~steps, bk, jn, dn, src, max, names, r, run, of, t, p, c, rs, pl, o, ws, h, x1, mn, m)))
    case 1n+(+q) Tuple{Tuple{bk, Tuple{ct, Tuple{ofr, Tuple{jn, dn}}}}, more} +l1 Inr{Inr{Tuple{+p, Tuple{+v, Tuple{+u, Tuple{+fr, Tuple{+j, Tuple{+rs, Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+fl, Tuple{+x1, mn}}}}}}}}}}}}}}}}:
      back(names, r, run, t, max, y, steps(r), a, Sp.Cuts.far(p), n, m, e, Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)), eq, within.cuts(y, run, p, kn, cuts.at(r, run, p, v, u, fr, j, rs, t, o, ws, h, x1)), fl, f,
        chain(~memory, ~limits, ~steps, q, more, src, max, names, r, run, of, t, y, kn, Sp.Cuts.far(p), m, left(q, n, m, l1, fuel.lt(steps(r), n, m, f)), Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)), ct(src, max, names, r, run, of, t, p, v, u, fr, j, rs, o, ws, h, x1, mn, m)))

# FACT: THE STEP OF A MAIN AFTER ITS ROW ends in a message or an end, or it has too few steps
def after.row(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, act: Sp.Act.law(~memory, ~limits, ~steps), +n: Nat, laws: Many(~memory, ~limits, ~steps, n), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +y: Maybe<&2, Nat>, +kn: Known(y, run), +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +i: Maybe<&2, T.Bytes()>, +h: Ss.Here, +k: Ss.Here,
  x: Ms.Main.acts(Sp.Main.made(~memory, Sp.Run.prog(run)), r, run, t, p, s, rs, i, h, k), mn: Th.Mines.right(run, Sa.Rows.mines(rs))) -> Ends(names, r, run, t, max, y, steps(r), Sp.Rests.far(p, s), n, Sp.Role.call(r, b => Ma.Code.act(b), n, Nil{}, k)):
  chain(~memory, ~limits, ~steps, n, laws, src, max, names, r, run, of, t, y, kn, Sp.Rests.far(p, s), n, K.le.refl(n), Sp.Role.call(r, b => Ma.Code.act(b), n, Nil{}, k), act(src, max, names, r, run, of, t, p, s, rs, i, h, k, x, mn, n))

# In the memory of the WASM target
# --------------------------------

# written out: the solver takes no template that nothing uses
def Wasm.after.row(act: Sp.Act.law(~Tune.layout(), ~Tune.limits(), ~Sp.One), +n: Nat, laws: Many(~Tune.layout(), ~Tune.limits(), ~Sp.One, n), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run), +t: Ro.Talk, +y: Maybe<&2, Nat>, +kn: Known(y, run), +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +i: Maybe<&2, T.Bytes()>, +h: Ss.Here, +k: Ss.Here,
  x: Ms.Main.acts(Sp.Main.made(~Tune.layout(), Sp.Run.prog(run)), r, run, t, p, s, rs, i, h, k), mn: Th.Mines.right(run, Sa.Rows.mines(rs))) -> Ends(names, r, run, t, max, y, Sp.One(r), Sp.Rests.far(p, s), n, Sp.Role.call(r, b => Ma.Code.act(b), n, Nil{}, k)):
  after.row(~Tune.layout(), ~Tune.limits(), ~Sp.One, act, n, laws, src, max, names, r, run, of, t, y, kn, p, s, rs, i, h, k, x, mn)
