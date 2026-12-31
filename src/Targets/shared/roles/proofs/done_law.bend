# The end of a turn of a main: Done.law and Told.law of steps.bend
# ================================================================

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../target.bend as T
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Tus
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ./role_fine.bend as Rf
import ./state.bend as Sa
import ./main_end_spec.bend as Es
import ./turns_gives.bend as Tg
import ./end_main.bend as Em
import ./steps.bend as St

# The session
# -----------

def told.turn(tn: Fs.Turn, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +m: Nat, +k: Maybe<&2, Fl.Val>, +j: T.Bytes(),
  halts: (@+out: T.Bytes() -> @+e: {Fs.Flow.turn(m, Fs.Prog.blocks(q), k, j) == Fs.Turn.halt{out} : Fs.Turn} -> Es.Turn.told(Fs.Turn.halt{out}, p, i, rs, asked)),
  asks: (@+a: T.Bytes() -> @+f: Fl.Val -> @+e: {Fs.Flow.turn(m, Fs.Prog.blocks(q), k, j) == Fs.Turn.ask{a, f} : Fs.Turn} -> Es.Turn.told(Fs.Turn.ask{a, f}, p, i, rs, asked)),
  +e: {Fs.Flow.turn(m, Fs.Prog.blocks(q), k, j) == tn : Fs.Turn}) -> Es.Turn.told(tn, p, i, rs, asked):
  match tn:
    case Fs.Turn.halt{+out}:
      halts(out)(e)
    case Fs.Turn.ask{+a, +f}:
      asks(a)(f)(e)
    case Fs.Turn.none{}:
      Unit{}
    case Fs.Turn.wrong{}:
      Unit{}
    case Fs.Turn.more{}:
      Unit{}

def told(~limits: Cfg.Limits, run: Ro.Run, good: St.Run.good(~limits, run)) -> Es.Told(run):
  match run good:
    case Ro.Run{+q, +p, +i, +rs} Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{+rd, Tuple{+ok, Tuple{+eq, _}}}}}}:
      +q1 = Pr.Book.prog(~limits, n, ds, hs)
      %Equal.sym(Fs.Prog, q, q1, eq) : Es.Told(Ro.Run{_, p, i, rs})
      +t => +n1 => +m => +k => +j => +us => +asked => +at =>
        told.turn(Fs.Flow.turn(m, Fs.Prog.blocks(q1), k, j), q1, p, i, rs, asked, m, k, j, +out => +e => Tg.halts(~limits, n, ds, hs, ok, p, rd, t, n1, m, i, rs, us, asked, k, j, out, at, e),
          +a => +f => +e => Tg.asks(~limits, n, ds, hs, ok, p, rd, t, n1, m, i, rs, us, asked, k, j, a, f, at, e), {==})

# The end
# -------

# the message with what is known after it in other words
def ask.map(run: Ro.Run, t: Ro.Talk, bs: Maybe<&2, T.Bytes()>, -a: Ro.Talk -> Type, -b: Ro.Talk -> Type, f: @+u: Ro.Talk -> a(u) -> b(u), h: Ro.Told.ask(run, True{}, t, bs, a)) -> Ro.Told.ask(run, True{}, t, bs, b):
  match run t h:
    case Ro.Run{_, +p, +i, +rs} Ro.Talk{+got, +sent, +lent, _, +open, +work, +rest, +asked} Tuple{e, Tuple{+q, Tuple{ns, Tuple{e1, Tuple{e2, n}}}}}:
      (e, (q, (ns, (e1, (e2, f(Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, rest, List.append(&2, T.Bytes(), asked, [q])}, n))))))

# no block and no note
def tell.of(+run: Ro.Run, t: Ro.Talk, +names: B.Names, +x: Sa.Cell, +a: Nat, +k: Nat, -next: Ro.Talk -> Type, h: Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, Ro.Last.ask{Ro.Spot{a, k}}, run, True{}, x, t, next)) ->
  Ro.Tell.is_right(~Sa.Cell, ~Sa.Cell.read, Es.Tell.ask(a, k), run, True{}, names, x, t, next):
  match t:
    case Ro.Talk{+got, +sent, +lent, +w, +open, +work, +rest, +asked}:
      (Ro.Sent{sent, lent}, ({==}, h))

def lt.next(t: Nat) -> Gc.Lt(t, 1n+t):
  match t:
    case 0n:
      {==}
    case 1n+p:
      lt.next(p)

def far.next(p: Sa.Place, p1: Sa.Place, +c: Sa.Now, +f: Fl.Val, e: {Em.Place.turn(p1) == Em.Place.turn(p) : Nat}) -> St.Far.less(St.Runs.far(p, c, Nil{}), St.Rests.far(p1, Sa.Rest.asked{f})):
  match p p1:
    case Sa.Place{+t, _, _, _, _, _} Sa.Place{+u, _, _, _, _, _}:
      Inl{(%Equal.sym(Nat, u, t, e) : Gc.Lt(t, 1n+_); lt.next(t))}

def left.of(+r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +c: Sa.Now, +f: Fl.Val, +h: Ss.Here, +u: Ro.Talk, a: Em.Main.asked(r, run, p, f, h)(u)) -> St.Main.left(r, run, St.Runs.far(p, c, Nil{}), h)(u):
  (+p1, w) = a
  (e, rests) = w
  (p1, (Sa.Rest.asked{f}, (Nil{}, (far.next(p, p1, c, f, e), (({==}, rests), Unit{})))))

def ends.of(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +c: Sa.Now, +v: Fl.Val, +max: Nat, +n: Nat, +e: Nt.Res, +em: {Es.Role.max(r) == max : Nat}, g: Em.End.goes(r, run, t, p, v, n, e)) ->
  St.Main.ends(names, r, run, t, St.Runs.far(p, c, Nil{}), Es.End.steps(max, v), n, e):
  match g:
    case Inl{more}:
      Inl{Inr{(%em : Ss.Ends.more(Es.End.steps(_, v), n, e); more)}}
    case Inr{Inl{Inl{o}}}:
      Inr{Inl{Inl{o}}}
    case Inr{Inl{Inr{o}}}:
      Inr{Inl{Inr{Inl{o}}}}
    case Inr{Inr{Inl{o}}}:
      Inr{Inr{Inl{o}}}
    case Inr{Inr{Inr{Tuple{+h, Tuple{+a, Tuple{+k, Tuple{+f, Tuple{er, Tuple{rd, ok}}}}}}}}}:
      Inr{Inr{Inr{(Es.Tell.ask(a, k), (h, ((er, (rd, {==})), +g =>
        tell.of(run, t, names, Sa.Cell.at(Ss.Here.state(h), g), a, k, St.Main.left(r, run, St.Runs.far(p, c, Nil{}), h),
          ask.map(run, t, Ro.Bytes.exact(Sa.Cell.read(Sa.Cell.at(Ss.Here.state(h), g), a, k), k), Em.Main.asked(r, run, p, f, h), St.Main.left(r, run, St.Runs.far(p, c, Nil{}), h), +u => x => left.of(r, run, p, c, f, h, u, x), ok(g))))))}}}

def fix.max(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, p: Fs.Prog) -> {Ss.Fix.max(Rf.Fix.of(y, q, max, p)) == max : Nat}:
  match p:
    case Fs.Prog{_, _}:
      {==}

def done(~memory: Rt.Layout, ~limits: Cfg.Limits, told: St.Told.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, is_of: St.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +p: Sa.Place, +c: Sa.Now, +v: Fl.Val, +ec: {Sa.Now.on(c, Nil{}) == Ss.Call.done{v} : Ss.Call},
  +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, runs: Sa.Main.runs(r, run, p, c, Nil{}, t, o, ws, h), +n: Nat) -> St.Main.ends(names, r, run, t, St.Runs.far(p, c, Nil{}), Es.End.steps(max, v), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Es.Role.funs(r))):
  match run is_of:
    case Ro.Run{+q, +b, +i, +rs} Tuple{Tuple{+good, _}, Tuple{+er, Tuple{_, Tuple{_, +fits}}}}:
      +run1 = {Ro.Run{q, b, i, rs} : Ro.Run}
      ft = {told(run1)(good) : Es.Told(run1)}
      +em = {Equal.trans(Nat, Es.Role.max(r), Es.Role.max(Rf.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)), max, Equal.cong(Sa.Role, Nat, z => Es.Role.max(z), r, Rf.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), er),
        fix.max(Sl2.Layout.role(memory), Gc.Lim.none{}, max, Rf.Prog.stubbed(Rf.Flow(~limits, q, Cu.End.value{})))) : {Es.Role.max(r) == max : Nat}}
      ends.of(names, r, run1, t, p, c, v, max, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Es.Role.funs(r)), em,
        Em.end.goes(r, run1, Tu.pays(), fits, ft, t, p, c, v, ec, o, ws, h, runs, n))

# FACT: Done.law from Told.law
def done.of(~memory: Rt.Layout, ~limits: Cfg.Limits, told: St.Told.law(~limits)) -> St.Done.law(~memory, ~limits):
  +src => +max => +names => +r => +run => is_of => +t => +p => +c => +v => +ec => +o => +ws => +h => runs => +n =>
    done(~memory, ~limits, told, src, max, names, r, run, is_of, t, p, c, v, ec, o, ws, h, runs, n)

# For the targets
# ---------------

# THE LAW Told.law
def told.wasm() -> St.Told.law(~Tune.limits()):
  +run => good => told(~Tune.limits(), run, good)

def told.spirv() -> St.Told.law(~Tus.limits()):
  +run => good => told(~Tus.limits(), run, good)

# THE LAW Done.law
def done.wasm() -> St.Done.law(~Tune.layout(), ~Tune.limits()):
  done.of(~Tune.layout(), ~Tune.limits(), told.wasm())

def done.spirv() -> St.Done.law(~Tus.layout(), ~Tus.limits()):
  done.of(~Tus.layout(), ~Tus.limits(), told.spirv())
