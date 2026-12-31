# How a turn of a main ends
# =========================
#
# The last call gives v to the empty stack. Rt.done of the main ends the step as Flow ends the turn, and the session of the book says the same.
# Done.law of steps.bend is this fact (done_law.bend).

import Base
import ../../target.bend as T
import ../../outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sb
import ../../../../Compiler/Select/proofs/sim_take.bend as Tk
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../Compiler/Select/proofs/done_ends.bend as De
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../slots.bend as Sl2
import ../pays.bend as Py
import ../codec.bend as Cd
import ../main.bend as Ma
import ./closed.bend as Cl
import ./state.bend as Sa
import ./main_end_spec.bend as Es
import ./end_funs.bend as Fd
import ./end_loop.bend as El
import ./end_low.bend as Ew
import ./low_kept.bend as Lo
import ./low_here.bend as Lh
import ./end_done.bend as Ed
import ./end_ask.bend as Ea
import ./end_over.bend as Eo
import ./run_pages.bend as Rp
import ./end_keeps.bend as Ek

# The session
# -----------

# the turns with more steps
def turns.stays(t: Nat, +n: Nat, +j: Nat, +bs: List<&2, Fl.Block>, +k0: Maybe<&2, Fl.Val>, +i0: T.Bytes(), rs: List<&2, T.Bytes()>, +us: List<&2, T.Bytes()>, asked: List<&2, T.Bytes()>, +k: Maybe<&2, Fl.Val>, +i: T.Bytes(), h: Sa.Turns.at(t, n, bs, k0, i0, rs, us, asked, k, i)) ->
  Sa.Turns.at(t, Nat.add(n, j), bs, k0, i0, rs, us, asked, k, i):
  match t rs asked h:
    case 0n +rs Nil{} h:
      h
    case 0n +rs Con{+a, +more} h:
      Empty.absurd(Sa.Turns.at(0n, Nat.add(n, j), bs, k0, i0, rs, us, Con{a, more}, k, i), h)
    case 1n+(+m) Con{+r, +rest} Con{+a, +more} Tuple{+f, Tuple{+e, h}}:
      (f, (Equal.trans(Fs.Turn, Fs.Flow.turn(Nat.add(n, j), bs, k0, i0), Fs.Flow.turn(n, bs, k0, i0), Fs.Turn.ask{a, f}, Rf.turn.stays(n, j, bs, k0, i0, (%Equal.sym(Fs.Turn, Fs.Flow.turn(n, bs, k0, i0), Fs.Turn.ask{a, f}, e) : {Rf.Turn.is_more(_) == False{} : Bool}; {==})), e),
        turns.stays(m, n, j, bs, Some{f}, r, rest, us, more, k, i, h)))
    case 1n+(+m) Nil{} +asked h:
      Empty.absurd(Sa.Turns.at(1n+m, Nat.add(n, j), bs, k0, i0, Nil{}, us, asked, k, i), h)
    case 1n+(+m) Con{+r, +rest} Nil{} h:
      Empty.absurd(Sa.Turns.at(1n+m, Nat.add(n, j), bs, k0, i0, Con{r, rest}, us, Nil{}, k, i), h)

# the turn of the place ends with t, and the turns before it take no more steps
def Turn.at(+run: Ro.Run, +p: Sa.Place, +t: Fs.Turn) -> Data:
  match run p:
    case Ro.Run{+q, _, +i, +rs} Sa.Place{+tt, _, +k, +j, +us, +asked}:
      Hp.Ex(Nat, n => Gc.And(Sa.Turns.at(tt, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j), {Fs.Flow.turn(n, Fs.Prog.blocks(q), k, j) == t : Fs.Turn}))

def turn.done(+m: Nat, +n: Nat, +bs: List<&2, Fl.Block>, +k: Maybe<&2, Fl.Val>, +j: T.Bytes(), +v: Fl.Val, +e: {Fl.State.run(m, bs, Fl.Step.next{Fs.Turn.start(k, j)}) == Fl.Step.done{v} : Fl.Step}) -> {Fs.Flow.turn(Nat.add(n, m), bs, k, j) == Fs.Val.turn(v) : Fs.Turn}:
  +s = {Fl.Step.next{Fs.Turn.start(k, j)} : Fl.Step}
  %K.add.comm(m, n) : {Fs.Step.turn(Fl.State.run(_, bs, s)) == Fs.Val.turn(v) : Fs.Turn}
  %Equal.sym(Fl.Step, Fl.State.run(Nat.add(m, n), bs, s), Fl.State.run(m, bs, s), Rf.run.stays(m, n, bs, s, (%Equal.sym(Fl.Step, Fl.State.run(m, bs, s), Fl.Step.done{v}, e) : {Rf.is_next(_) == False{} : Bool}; {==}))) : {Fs.Step.turn(_) == Fs.Val.turn(v) : Fs.Turn}
  %Equal.sym(Fl.Step, Fl.State.run(m, bs, s), Fl.Step.done{v}, e) : {Fs.Step.turn(_) == Fs.Val.turn(v) : Fs.Turn}
  {==}

def turn.at(run: Ro.Run, p: Sa.Place, +v: Fl.Val, h: Sa.Run.at(run, p, Fl.Step.done{v})) -> Turn.at(run, p, Fs.Val.turn(v)):
  match run p h:
    case Ro.Run{+q, _, +i, +rs} Sa.Place{+tt, +m, +k, +j, +us, +asked} Tuple{+n, Tuple{+ts, Tuple{+e, _}}}:
      (Nat.add(n, m), (turns.stays(tt, n, m, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j, ts), turn.done(m, n, Fs.Prog.blocks(q), k, j, v, e)))

def Run.told(run: Ro.Run, t: Fs.Turn, p: Sa.Place) -> Type:
  match run p:
    case Ro.Run{_, +y, +i, +rs} Sa.Place{_, _, _, _, _, +asked}:
      Es.Turn.told(t, y, i, rs, asked)

def run.told(run: Ro.Run, p: Sa.Place, +t: Fs.Turn, told: Es.Told(run), h: Turn.at(run, p, t)) -> Run.told(run, t, p):
  match run p told h:
    case Ro.Run{+q, +y, +i, +rs} Sa.Place{+tt, _, +k, +j, +us, +asked} told Tuple{+n, Tuple{+ts, +e}}:
      %e : Es.Turn.told(_, y, i, rs, asked)
      told(tt)(n)(n)(k)(j)(us)(asked)(ts)

# The step
# --------

def need.none(q: Gc.Lim, +n: Nat, e: {Hp.Lim.is_none(q) == True{} : Bool}) -> Dg.Need(q, n):
  match q:
    case Gc.Lim.none{}:
      Unit{}
    case Gc.Lim.most{+l, +k}:
      K.ff(Dg.Need(Gc.Lim.most{l, k}, n), e)

def keep.tight(x: Ss.Fix, c: Ss.Here, +w: Nt.Wd, h: Ss.Here.tight(x, c)) -> Ss.Here.tight(x, De.Here.keep(c, w)):
  match x c h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next}, +g, +new, +old} Tuple{+live, room}:
      (De.keep.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, Gc.Regs{hp, lim, w1, w2, top, full, end, next}, g, new, old}, w, live), room)

# the bytes go past the low words
def past.low(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, tight: Ss.Here.tight(x, h), +far: Gc.Le(24n, Rt.Layout.start(De.Layout.of(x)))) -> Gc.Le(Nat.add(Nat.sub(Rt.Layout.start(De.Layout.of(x)), 24n), 24n), De.Free.at(x, h)):
  match x fine h tight:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+live, +room}:
      +s = Rt.Layout.start(y)
      +k = Nat.sub(s, 24n)
      +fit = Wr.live.fit(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live))
      %Equal.sym(Nat, Nat.add(k, 24n), s, Equal.trans(Nat, Nat.add(k, 24n), Nat.add(24n, k), s, K.add.comm(k, 24n), K.le.sub(24n, s, far))) : Gc.Le(_, Hp.Regs.free(y, r))
      K.le.trans(s, Gc.Regs.hp(r), Hp.Regs.free(y, r), Lh.hp.start(y, r, new, old, fit), K.le.trans(Gc.Regs.hp(r), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.free(y, r), L.le.up(Fl.Split.room(), Gc.Regs.hp(r)), De.past.free(y, layout, r, new, old, fit, room)))

# the call of Rt.done, which sets Reg.next first
def Off.code(+x: Ss.Fix) -> Nt.Ins:
  Ma.Mark.off(De.Done.code(De.Layout.of(x)))

def call.run(+gs: Cl.Funs(), +x: Ss.Fix, +found: Es.Is.fun(gs, Sl.Rt.done(), Es.Fun.off(Rt.Fun.done(De.Layout.of(x)))), +n: Nat, +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Nt.Fn.rt{Sl.Rt.done()}} : Maybe<&2, Nt.Fn>}, +w: Nt.Wd, +v0: Nt.Wd, +h: Ss.Here) ->
  {Ss.Go.run(n, o, [w, v0], Ss.Here.state(h), gs) == Fd.Runs(gs, x, n, De.Done.code(De.Layout.of(x)), [w, v0], De.Here.keep(h, Nt.Wd.nil{})) : Nt.Res}:
  +c = De.Done.code(De.Layout.of(x))
  +s = Ss.Here.state(h)
  %De.keep.state(h, Nt.Wd.nil{}) : {Ss.Go.run(n, o, [w, v0], s, gs) == Nt.Ins.run(n, c, [w, v0], _, gs) : Nt.Res}
  Equal.trans(Nt.Res, Ss.Go.run(n, o, [w, v0], s, gs), Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], s, gs), Nt.Ins.run(n, c, [w, v0], Nt.State.set(s, Nt.Reg.next(), Nt.Wd.nil{}), gs),
    Sb.go.run.of(o, n, Nt.Fn.rt{Sl.Rt.done()}, names, 2n, Off.code(x), [w, v0], s, gs, found, {==}),
    Equal.trans(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], s, gs), Nt.Ins.run(n, Off.code(x), [w, v0], s, gs), Nt.Ins.run(n, c, [w, v0], Nt.State.set(s, Nt.Reg.next(), Nt.Wd.nil{}), gs),
      Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, 2n, Off.code(x), [w, v0], s, gs, found, {==}), Rk.run.set(n, Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), c, [w, v0], s, gs, Nt.Wd.nil{}, Rk.exp.imm(h, Nt.Wd.nil{}, [w, v0]))))

def Lows(+x: Ss.Fix) -> Nat:
  Nat.sub(Rt.Layout.start(De.Layout.of(x)), 24n)

def goal.eq(+x: Ss.Fix, +hz: Ss.Here, +t: Fs.Turn, +v: Fl.Val, +n: Nat, +r0: Nt.Res, +r1: Nt.Res, e: {r0 == r1 : Nt.Res}, g: Eo.Goal(x, Lows(x), Lh.Here.mem(hz), hz, t, v, n, r1)) -> Eo.Goal(x, Lows(x), Lh.Here.mem(hz), hz, t, v, n, r0):
  %Equal.sym(Nt.Res, r0, r1, e) : Eo.Goal(x, Lows(x), Lh.Here.mem(hz), hz, t, v, n, _)
  g

def low.safe(x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +far: Gc.Le(24n, Rt.Layout.start(De.Layout.of(x)))) -> Lo.Safe(Lows(x), Lh.Here.mem(h), Ss.Here.state(h)):
  match x:
    case Ss.Fix{+y, +q, +max, +st, +ps}:
      +s = Rt.Layout.start(y)
      +k = Nat.sub(s, 24n)
      Lh.safe(Ss.Fix{y, q, max, st, ps}, h, live, k, L.le.eq(Nat.add(k, 24n), s, Equal.trans(Nat, Nat.add(k, 24n), Nat.add(24n, k), s, K.add.comm(k, 24n), K.le.sub(24n, s, far))))

# with the two words of the call
def call.goal(+gs: Cl.Funs(), +b: Nat, +x: Ss.Fix, +ag: Ed.Env(gs, x, b), +found: Es.Is.fun(gs, Sl.Rt.done(), Es.Fun.off(Rt.Fun.done(De.Layout.of(x)))), +fine: Ss.Fix.fine(x), +none: {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}, +far: Gc.Le(24n, Rt.Layout.start(De.Layout.of(x))), +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +tight: Ss.Here.tight(x, h),
  +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Nt.Fn.rt{Sl.Rt.done()}} : Maybe<&2, Nt.Fn>}, +n: Nat, +w: Nt.Wd, +v0: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> Eo.Goal(x, Lows(x), Lh.Here.mem(h), h, Fs.Val.turn(v), v, n, Ss.Go.run(n, o, [w, v0], Ss.Here.state(h), gs)):
  +nil = {Nt.Wd.nil{} : Nt.Wd}
  +k = De.Here.keep(h, nil)
  +tk = keep.tight(x, h, nil, tight)
  +live = L.fst(Ss.Here.live(x, h), Ss.Here.room(h, 0n), tight)
  +lk = De.keep.live(x, h, nil, live)
  +a = De.Free.at(x, k)
  +lo = Lows(x)
  +m0 = Lh.Here.mem(h)
  +r1 = Fd.Runs(gs, x, n, De.Done.code(De.Layout.of(x)), [w, v0], k)
  goal.eq(x, h, Fs.Val.turn(v), v, n, Ss.Go.run(n, o, [w, v0], Ss.Here.state(h), gs), r1, call.run(gs, x, found, n, o, names, w, v0, h),
    Eo.over(gs, lo, m0, h, b, x, ag, fine, none, v, n, r1,
      Ed.done.goal(gs, lo, m0, h, b, x, ag, fine, n, v, good, k, lk, Ed.safe.keep(h, lo, m0, nil, low.safe(x, h, live, far)), Ed.still.keep(h, h, nil, El.still.refl(h)), a, past.low(x, fine, k, tk, far), De.frame(x, fine, k, tk),
        need.none(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v)), none), w, v0, De.keep.holds(h, nil, Re.Tree.of(v), w, holds))))

# with any words
def any.goal(+gs: Cl.Funs(), +b: Nat, +x: Ss.Fix, +ag: Ed.Env(gs, x, b), +found: Es.Is.fun(gs, Sl.Rt.done(), Es.Fun.off(Rt.Fun.done(De.Layout.of(x)))), +fine: Ss.Fix.fine(x), +none: {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}, +far: Gc.Le(24n, Rt.Layout.start(De.Layout.of(x))), +v: Fl.Val, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, at: Sa.Call.at(x, Ss.Call.done{v}, o, ws, h), +n: Nat) ->
  Eo.Goal(x, Lows(x), Lh.Here.mem(h), h, Fs.Val.turn(v), v, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  match at:
    case Tuple{Tuple{+names, _}, Tuple{+tight, Tuple{+all, +good}}}:
      Tk.two(h, Re.Tree.of(v), Re.Frames.tree(Nil{}), ws, us => Eo.Goal(x, Lows(x), Lh.Here.mem(h), h, Fs.Val.turn(v), v, n, Ss.Go.run(n, o, us, Ss.Here.state(h), gs)), all,
        +w => +v0 => +hw => _ => call.goal(gs, b, x, ag, found, fine, none, far, v, good, h, tight, o, names, n, w, v0, hw))

# How a turn ends
# ---------------

def Place.turn(p: Sa.Place) -> Nat:
  match p:
    case Sa.Place{t, _, _, _, _, _}:
      t

# the state after the request: nothing was offered, and the program waits for the response
def Main.asked(+r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +f: Fl.Val, +h: Ss.Here) -> Ro.Talk -> Type:
  u => Sigma<Sa.Place, p1 => {Place.turn(p1) == Place.turn(p) : Nat} & Sa.Main.rests(r, run, u, p1, Sa.Rest.asked{f}, Nil{}, h)>

# the run e with n steps ends the step of a main at the talk t:
def End.goes(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +n: Nat, +e: Nt.Res) -> Type:
  # n is too small,
  Either<Ss.Ends.more(Es.End.steps(Es.Role.max(r), v), n, e),
    # there is no memory, or no result
    Either<Gc.Alt(Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.memory(), z} : Nt.Res}), Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.none(), z} : Nt.Res})),
      # it halts with the output of the session,
      Either<Sigma<Nt.State, z => Sigma<T.Bytes(), out => {e == Nt.Res.ret{Nt.Status.ok(), z} : Nt.Res} & {Nt.State.read(z) == Some{out} : Maybe<&2, T.Bytes()>} &
          (@+due: Bool -> Ro.End.is_right(Oc.Outcome.halt{Nil{}, out}, run, True{}, due, t))>>,
        # or it asks, and the bytes at the spot of its message are the next request of the session. a: the address of the first byte
        Sigma<Ss.Here, h => Sigma<Nat, a => Sigma<Nat, k => Sigma<Fl.Val, f => {e == Nt.Res.ret{Nt.Status.more(), Ss.Here.state(h)} : Nt.Res} &
          {Nt.State.read(Ss.Here.state(h)) == Some{Ro.Tell.bytes(Es.Tell.ask(a, k))} : Maybe<&2, T.Bytes()>} &
          (@+g: Nt.Program -> Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, Ro.Last.ask{Ro.Spot{a, k}}, run, True{}, Sa.Cell.at(Ss.Here.state(h), g), t, Main.asked(r, run, p, f, h)))>>>>>>>

# The new state
# -------------

def text.read(s: Nt.State, +g: Nt.Program, +a: Nat, +n: Nat, +bs: T.Bytes(), e: {Ea.Text(s, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Sa.Cell.read(Sa.Cell.at(s, g), a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      e

def len.size(bs: T.Bytes()) -> {Ro.size(bs) == By.len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Ro.size(rest), By.len(rest), len.size(rest))

# all of the bytes are there
def exact.text(-x: Maybe<&2, T.Bytes()>, +bs: T.Bytes(), e: {x == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Ro.Bytes.exact(x, By.len(bs)) == Some{bs} : Maybe<&2, T.Bytes()>}:
  %Equal.sym(Maybe<&2, T.Bytes()>, x, Some{bs}, e) : {Ro.Bytes.exact(_, By.len(bs)) == Some{bs} : Maybe<&2, T.Bytes()>}
  %len.size(bs) : {Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_eq(Ro.size(bs), _), Some{bs}, None{}) == Some{bs} : Maybe<&2, T.Bytes()>}
  %Equal.sym(Bool, Nat.is_eq(Ro.size(bs), Ro.size(bs)), True{}, K.eq.refl(Ro.size(bs))) : {Bool.pick(Maybe<&2, T.Bytes()>, _, Some{bs}, None{}) == Some{bs} : Maybe<&2, T.Bytes()>}
  {==}

def low.same(+k: Nat, +m0: Lo.Ws(), k2: Ss.Here, p: Lo.Safe(k, m0, Ss.Here.state(k2))) -> Lo.Same(k, m0, Lh.Here.mem(k2)):
  match k2 p:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{_, same}:
      same

def low.of(+k: Nat, +m0: Lo.Ws(), +k2: Ss.Here, +r0: Nt.Res, +w: Nt.Wd, +e: {r0 == Nt.Res.ret{w, Ss.Here.state(k2)} : Nt.Res}, p: Lo.P(k, m0, r0)) -> Lo.Same(k, m0, Lh.Here.mem(k2)):
  low.same(k, m0, k2, (%e : Lo.P(k, m0, _); p))

def next.of(h: Ss.Here, +z: Gc.Tree, e: Dl.Here.next(h, Some{z})) -> Sa.Next.holds(h, z):
  match h:
    case Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, _, _, _}:
      e

# the talk after the request req
def Talk.after(t: Ro.Talk, req: T.Bytes()) -> Ro.Talk:
  match t:
    case Ro.Talk{got, sent, lent, _, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, rest, List.append(&2, T.Bytes(), asked, [req])}

def Place.after(p: Sa.Place, req: T.Bytes()) -> Sa.Place:
  match p:
    case Sa.Place{t, m, k, j, us, asked}:
      Sa.Place{t, m, k, j, us, List.append(&2, T.Bytes(), asked, [req])}

def after.turn(p: Sa.Place, +req: T.Bytes()) -> {Place.turn(Place.after(p, req)) == Place.turn(p) : Nat}:
  match p:
    case Sa.Place{_, _, _, _, _, _}:
      {==}

def after.like(t: Ro.Talk, +req: T.Bytes()) -> Ek.Talk.like(t, Talk.after(t, req)):
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      ({==}, ({==}, {==}))

def after.talk(t: Ro.Talk, p: Sa.Place, +req: T.Bytes(), +f: Fl.Val, h: Sa.Main.talks(t, p)) -> Sa.Main.talk(Talk.after(t, req), Sa.Rest.asked{f}, Place.after(p, req), Nil{}):
  match t p h:
    case Ro.Talk{_, _, _, _, _, _, +rest, +asked} Sa.Place{_, _, _, _, +us, +before} Tuple{e, Tuple{+g, _}}:
      (e, (Equal.cong(List<&2, T.Bytes()>, List<&2, T.Bytes()>, as => List.append(&2, T.Bytes(), as, [req]), asked, before, g), {==}))

def after.at(run: Ro.Run, p: Sa.Place, +req: T.Bytes(), +f: Fl.Val, h: Turn.at(run, p, Fs.Turn.ask{req, f})) -> Sa.Rest.is_at(Sa.Rest.asked{f}, run, Place.after(p, req), Nil{}):
  match run p h:
    case Ro.Run{+q, +y, +i, +rs} Sa.Place{+tt, _, +k, +j, +us, +asked} Tuple{+n, Tuple{ts, e}}:
      ({==}, (n, (req, (asked, ({==}, (ts, e))))))

def Role.fix(r: Sa.Role) -> Ss.Fix:
  match r:
    case Sa.Role{x, _, _, _, _, _}:
      x

def keeps.spans(r: Sa.Role, +t: Ro.Talk, h: Ss.Here, keeps: Sa.Main.keeps(r, Nil{}, t, h)) -> Sa.Spans.at(h):
  match r h keeps:
    case Sa.Role{_, _, _, _, _, _} Ss.Here{+m, +g, +e, +new, +old} Tuple{_, Tuple{+ss, Tuple{_, Tuple{_, Tuple{_, spans}}}}}:
      spans

def pages.up(+a: Nat, h: Ss.Here, p: Rp.Up(a, Ss.Here.state(h))) -> Gc.Le(a, Ek.Here.pages(h)):
  match h p:
    case Ss.Here{_, _, Hp.Eng{_, _, _}, _, _} p:
      p

def pages.self(h: Ss.Here) -> Rp.Up(Ek.Here.pages(h), Ss.Here.state(h)):
  match h:
    case Ss.Here{_, _, Hp.Eng{+a, _, _}, _, _}:
      K.le.refl(a)

# LEMMA: Main.rests holds after the request
def after.rests(r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +req: T.Bytes(), +f: Fl.Val, +h: Ss.Here, +k: Ss.Here, +y: Rt.Layout, talk: Sa.Main.talks(t, p), turn: Turn.at(run, p, Fs.Turn.ask{req, f}), good: Ss.T(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{})), +below: Es.Slots.below(Ek.Role.slots(r), y), +low: Ek.Low(Rt.Layout.start(y), Lh.Here.mem(h), Lh.Here.mem(k)), +still: El.Still(h, k),
  +keeps: Sa.Main.keeps(r, Nil{}, t, h), +rest: Sa.Low.at(h, Ma.Rest.at(), 0n), +spans: Sa.Spans.at(k), live: Ss.Here.live(Role.fix(r), k), next: Dl.Here.next(k, Some{Re.Tree.of(f)})) -> Sa.Main.rests(r, run, Talk.after(t, req), Place.after(p, req), Sa.Rest.asked{f}, Nil{}, k):
  match r:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      +far = Ek.far.of(s, y, below)
      +end = Rt.Layout.start(y)
      +g2 = good
      (after.talk(t, p, req, f, talk), (after.at(run, p, req, f, turn), (((K.and.l(Fl.Val.is_term(f), Re.Val.is_good(f, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(f), Re.Val.is_good(f, Re.Place.value{}), g2)), Unit{}),
        (Ek.keeps.stay(Sa.Role{x, gs, b, s, cs, q}, y, t, Talk.after(t, req), after.like(t, req), Nil{}, h, k, below, low, still, spans, keeps),
          (Ek.low.at(30n, end, h, k, low, {==}, K.le.trans(31n, 39n, end, {==}, far), 0n, rest), (live, next.of(k, Re.Tree.of(f), next)))))))

# The proof
# ---------

# the message is right, and the state after it
def ask.in(ns: List<&2, Nat>, +y: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +q: Fs.Prog, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +w: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +req: T.Bytes(), +s: Nt.State, +g: Nt.Program, +a: Nat, -next: Ro.Talk -> Type,
  +e: {Ea.Text(s, a, By.len(req)) == Some{req} : Maybe<&2, T.Bytes()>}, gives: {Sn.Session.gives(y, i, List.take(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), ns) == Some{Sn.Session.Trace.yield{List.append(&2, T.Bytes(), asked, [req])}} : Maybe<&2, Sn.Session.Trace>}, n: next(Talk.after(Ro.Talk{got, sent, lent, w, open, work, rest, asked}, req))) ->
  Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, Ro.Last.ask{Ro.Spot{a, By.len(req)}}, Ro.Run{q, y, i, rs}, True{}, Sa.Cell.at(s, g), Ro.Talk{got, sent, lent, w, open, work, rest, asked}, next):
  ({==}, (req, (ns, (exact.text(Sa.Cell.read(Sa.Cell.at(s, g), a, By.len(req)), req, text.read(s, g, a, By.len(req), req, e)), (gives, n)))))

def ask.right(run: Ro.Run, t: Ro.Talk, p: Sa.Place, +req: T.Bytes(), +s: Nt.State, +g: Nt.Program, +a: Nat, -f: Fl.Val, -next: Ro.Talk -> Type, talk: Sa.Main.talks(t, p), +e: {Ea.Text(s, a, By.len(req)) == Some{req} : Maybe<&2, T.Bytes()>}, told: Run.told(run, Fs.Turn.ask{req, f}, p), n: next(Talk.after(t, req))) ->
  Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, Ro.Last.ask{Ro.Spot{a, By.len(req)}}, run, True{}, Sa.Cell.at(s, g), t, next):
  match run t p talk told:
    case Ro.Run{+q, +y, +i, +rs} Ro.Talk{+got, +sent, +lent, +w, +open, +work, +rest, +asked} Sa.Place{_, _, _, _, +us, +before} Tuple{_, Tuple{+eq, _}} Tuple{+ns, gives}:
      ask.in(ns, y, i, rs, q, got, sent, lent, w, open, work, rest, asked, req, s, g, a, next, e,
        (%Equal.sym(List<&2, T.Bytes()>, asked, before, eq) : {Sn.Session.gives(y, i, List.take(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), _)), ns) == Some{Sn.Session.Trace.yield{List.append(&2, T.Bytes(), _, [req])}} : Maybe<&2, Sn.Session.Trace>}; gives), n)

def halt.right(run: Ro.Run, t: Ro.Talk, p: Sa.Place, +out: T.Bytes(), +due: Bool, talk: Sa.Main.talks(t, p), told: Run.told(run, Fs.Turn.halt{out}, p)) -> Ro.End.is_right(Oc.Outcome.halt{Nil{}, out}, run, True{}, due, t):
  match run t p talk told:
    case Ro.Run{+q, +y, +i, +rs} Ro.Talk{_, _, _, _, _, _, _, +asked} Sa.Place{_, _, _, _, _, +before} Tuple{_, Tuple{+eq, _}} told:
      ({==}, ({==}, (%Equal.sym(List<&2, T.Bytes()>, asked, before, eq) : Es.Tells(y, i, rs, Sn.Session.Trace.halt{_, out}); told)))

def call.live(x: Ss.Fix, +c: Ss.Call, o: Ss.Go, +ws: List<&2, Nt.Wd>, h: Ss.Here, at: Sa.Call.at(x, c, o, ws, h)) -> Ss.Here.live(x, h):
  match at:
    case Tuple{_, Tuple{+tight, _}}:
      L.fst(Ss.Here.live(x, h), Ss.Here.room(h, 0n), tight)

def over.goes(tn: Fs.Turn, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +n: Nat, +r0: Nt.Res, +y: Rt.Layout, +lo: Nat, +h: Ss.Here, +talk: Sa.Main.talks(t, p), +turn: Turn.at(run, p, tn), told: Run.told(run, tn, p), +below: Es.Slots.below(Ek.Role.slots(r), y), +el: {lo == Nat.sub(Rt.Layout.start(y), 24n) : Nat}, +keeps: Sa.Main.keeps(r, Nil{}, t, h), +rest: Sa.Low.at(h, Ma.Rest.at(), 0n), +lh: Ss.Here.live(Role.fix(r), h), +pg: Rp.P(Ek.Here.pages(h), r0),
  o: Eo.Over(Role.fix(r), lo, Lh.Here.mem(h), h, tn, r0)) -> End.goes(r, run, t, p, v, n, r0):
  match tn told o:
    case Fs.Turn.halt{+out} told Tuple{+s, Tuple{+e, +rd}}:
      Inr{Inr{Inl{(s, (out, (e, (rd, +due => halt.right(run, t, p, out, due, talk, told)))))}}}
    case Fs.Turn.ask{+req, +f} told Tuple{Tuple{+k, Tuple{+a, Tuple{+e, Tuple{+rd, Tuple{+tx, Tuple{+live, Tuple{+next, +still}}}}}}}, Tuple{+lw, +good}}:
      +low = {(%el : Lo.Same(_, Lh.Here.mem(h), Lh.Here.mem(k)); low.of(lo, Lh.Here.mem(h), k, r0, Nt.Status.more(), e, lw)) : Ek.Low(Rt.Layout.start(y), Lh.Here.mem(h), Lh.Here.mem(k))}
      +up = {pages.up(Ek.Here.pages(h), k, (%e : Rp.P(Ek.Here.pages(h), _); pg)) : Gc.Le(Ek.Here.pages(h), Ek.Here.pages(k))}
      +spans = {Ek.spans.stay(Role.fix(r), h, k, still, lh, live, up, keeps.spans(r, t, h, keeps)) : Sa.Spans.at(k)}
      Inr{Inr{Inr{(k, (Db.eight(a), (By.len(req), (f, (e, (rd, +g =>
        ask.right(run, t, p, req, Ss.Here.state(k), g, Db.eight(a), f, Main.asked(r, run, p, f, k), talk, tx, told, (Place.after(p, req), (after.turn(p, req), after.rests(r, run, t, p, req, f, h, k, y, talk, turn, good, below, low, still, keeps, rest, spans, live, next)))))))))) }}}
    case Fs.Turn.none{} _ o:
      Inr{Inl{Inr{o}}}
    case Fs.Turn.wrong{} _ o:
      Empty.absurd(End.goes(r, run, t, p, v, n, r0), o)
    case Fs.Turn.more{} _ o:
      Empty.absurd(End.goes(r, run, t, p, v, n, r0), o)

def goal.goes(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +n: Nat, +r0: Nt.Res, +y: Rt.Layout, +lo: Nat, +h: Ss.Here, +talk: Sa.Main.talks(t, p), +turn: Turn.at(run, p, Fs.Val.turn(v)), told: Run.told(run, Fs.Val.turn(v), p), +below: Es.Slots.below(Ek.Role.slots(r), y), +el: {lo == Nat.sub(Rt.Layout.start(y), 24n) : Nat}, +keeps: Sa.Main.keeps(r, Nil{}, t, h), +rest: Sa.Low.at(h, Ma.Rest.at(), 0n), +lh: Ss.Here.live(Role.fix(r), h), +pg: Rp.P(Ek.Here.pages(h), r0),
  +em: {Ss.Fix.max(Role.fix(r)) == Es.Role.max(r) : Nat}, g: Eo.Goal(Role.fix(r), lo, Lh.Here.mem(h), h, Fs.Val.turn(v), v, n, r0)) -> End.goes(r, run, t, p, v, n, r0):
  match g:
    case Inl{e}:
      Inl{(%em : Ss.Ends.more(Es.End.steps(_, v), n, r0); e)}
    case Inr{Inl{Tuple{Tuple{+s, e}, _}}}:
      Inr{Inl{Inl{(s, e)}}}
    case Inr{Inr{o}}:
      over.goes(Fs.Val.turn(v), r, run, t, p, v, n, r0, y, lo, h, talk, turn, told, below, el, keeps, rest, lh, pg, o)

# FACT: from the last call of the program, where it gives v to the empty stack
def end.goes(r: Sa.Role, +run: Ro.Run, +pays: Py.Pays, fits: Es.Main.fits(r, run, pays), told: Es.Told(run), +t: Ro.Talk, +p: Sa.Place, +c: Sa.Now, +v: Fl.Val, +ec: {Sa.Now.on(c, Nil{}) == Ss.Call.done{v} : Ss.Call}, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, goes: Sa.Main.runs(r, run, p, c, Nil{}, t, o, ws, h), +n: Nat) -> End.goes(r, run, t, p, v, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Es.Role.funs(r))):
  match r run fits goes:
    case Sa.Role{Ss.Fix{+y, +q, +max, +st, +ps}, +gs, +b, +s, +cs, +qr} Ro.Run{+q2, +yp, +i, +rs} Tuple{Tuple{+fine, +none}, Tuple{Tuple{Tuple{Tuple{+ag, +lb}, Tuple{+fd, Tuple{+fo, Tuple{_, +fw}}}}, +below}, _}} Tuple{+at, Tuple{_, Tuple{+keeps, Tuple{Tuple{_, +rest}, Tuple{+call, +talk}}}}}:
      +x = {Ss.Fix{y, q, max, st, ps} : Ss.Fix}
      +r1 = {Sa.Role{x, gs, b, s, cs, qr} : Sa.Role}
      +run1 = {Ro.Run{q2, yp, i, rs} : Ro.Run}
      +turn = {turn.at(run1, p, v, (%ec : Sa.Run.at(run1, p, Ss.Call.step(Fs.Prog.blocks(qr), _)); at)) : Turn.at(run1, p, Fs.Val.turn(v))}
      +far = Ek.far.of(s, y, below)
      goal.goes(r1, run1, t, p, v, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), y, Lows(x), h, talk, turn, run.told(run1, p, Fs.Val.turn(v), told, turn), below, {==}, keeps, rest, call.live(x, Sa.Now.on(c, Nil{}), o, ws, h, call), Rp.call(Ek.Here.pages(h), n, o, ws, Ss.Here.state(h), gs, pages.self(h)), {==},
        any.goal(gs, b, x, (ag, (lb, (fo, fw))), fd, fine, none, K.le.trans(24n, 39n, Rt.Layout.start(y), {==}, far), v, o, ws, h, (%ec : Sa.Call.at(x, _, o, ws, h); call), n))
