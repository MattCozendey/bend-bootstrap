# Link: a session of a module is a session of its program
# =======================================================
#
# turns: from one turn (turn.bend) to all turns of a session. Ended says how the outcome x of
# the module, with the fuel g, is the end e of the program, with the fuel k.

import Base
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/memstep.bend as Ms
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./place.bend as Pc
import ./state.bend as Sa
import ./world.bend as Wl
import ./does.bend as Do
import ./calls.bend as Cs
import ./host.bend as Ho
import ./turn.bend as Tu
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/shared.bend as Sha
import ./turn_size.bend as Tur
import ../../../../Shared/proofs/num.bend as Num
import ../../../../Shared/proofs/limits.bend as Lim
import ./turn_call.bend as Tur2
import ../../shared/proofs/step.bend as Ste
import ../../../../Shared/proofs/sums.bend as Sum
import ./turn_seen.bend as Tur3
import ../../shared/proofs/code.bend as Cod
import ../../shared/proofs/run.bend as Run

def Bs() -> Data:
  List<&2, Word(8n)>

def Out() -> Data:
  Wm.Wasm.SessionOutcome

# What a session is
# -----------------

def Early(+g: Nat, +b: Nat, -x: Out()) -> Data:
  K.P2({x == Wm.Wasm.SessionOutcome.not_done{} : Out()}, K.Yes(Nat.is_lt(g, b)))

def Refused(+cs: Do.Asks(), -x: Out()) -> Data:
  K.P2(K.No(Do.Holds(cs)), {x == Wm.Wasm.SessionOutcome.out_of_stack{} : Out()})

# the end e, or no end with the fuel g, which is less than b; or the engine refuses a call
def Known(+e: Nt.End, +g: Nat, +b: Nat, +cs: Do.Asks(), -x: Out()) -> Data:
  Either<&2, &2, Early(g, b, x), Either<&2, &2, Refused(cs, x), {x == Ls.End.session(e) : Out()}>>

def Ended(e: Nt.End, +k: Nat, +g: Nat, +b: Nat, +cs: Do.Asks(), -x: Out()) -> Data:
  match e:
    # no program of the compiler does this
    case Nt.End.wrong{}:
      Unit
    # the program needs more fuel: so does the module
    case Nt.End.more{}:
      Either<&2, &2, K.No(Nat.is_le(g, k)), Either<&2, &2, Refused(cs, x), {x == Wm.Wasm.SessionOutcome.not_done{} : Out()}>>
    case Nt.End.halt{+reqs, +out}:
      Known(e, g, b, cs, x)
    case Nt.End.yield{+reqs}:
      Known(e, g, b, cs, x)
    case Nt.End.memory{}:
      Known(e, g, b, cs, x)
    case Nt.End.none{}:
      Known(e, g, b, cs, x)
    case Nt.End.trap{}:
      Known(e, g, b, cs, x)

def refused.after(+req: Bs(), +cs: Do.Asks(), +ds: Do.Asks(), -x: Out(), p: Do.Keeps(cs, ds), h: Refused(ds, x)) -> Refused(cs, Wm.Wasm.session.cons(req, x)):
  (d, e) = h
  (Do.keeps.not(cs, ds, p, d), (%e : {Wm.Wasm.session.cons(req, x) == Wm.Wasm.session.cons(req, _) : Out()}; {==}))

# e is the end of the turns after a request, y the end with it
def known.after(+e: Nt.End, +y: Nt.End, +req: Bs(), +g: Nat, +l: Nat, +a: Nat, +b: Nat, +cs: Do.Asks(), +ds: Do.Asks(), -x: Out(), +p: Do.Keeps(cs, ds), +l2: K.Yes.of5(g, a, l), +ey: {Wm.Wasm.session.cons(req, Ls.End.session(e)) == Ls.End.session(y) : Out()},
  h: Known(e, l, b, ds, x)) -> Known(y, g, Nat.add(a, b), cs, Wm.Wasm.session.cons(req, x)):
  -t1 = Wm.Wasm.session.cons(req, x)
  Tu.later.of(Early(l, b, x), Refused(ds, x), {x == Ls.End.session(e) : Out()}, Early(g, Nat.add(a, b), t1), Refused(cs, t1), {t1 == Ls.End.session(y) : Out()},
    v => {\{Tuple: e2 => m => (Equal.cong(Out(), Out(), y2 => Wm.Wasm.session.cons(req, y2), x, Wm.Wasm.SessionOutcome.not_done{}, e2), K.le.lt(g, Nat.add(a, b), K.le.trans(1n+g, 1n+Nat.add(a, l), Nat.add(a, b), l2, (%K.add.succ(a, l) : K.Yes(Nat.is_le(_, Nat.add(a, b))); K.le.mono(a, 1n+l, b, K.lt.le(l, b, m)) : K.Yes(Nat.is_le(1n+Nat.add(a, l), Nat.add(a, b))))))); \{}} : @h2: Early(l, b, x) -> Early(g, Nat.add(a, b), t1)}(v), v => refused.after(req, cs, ds, x, p, v),
    v => (%ey : {t1 == _ : Out()}; %v : {t1 == Wm.Wasm.session.cons(req, _) : Out()}; {==}), h)

def after(e: Nt.End, +req: Bs(), +k: Nat, +g: Nat, +l: Nat, +a: Nat, +b: Nat, +cs: Do.Asks(), +ds: Do.Asks(), -x: Out(), +p: Do.Keeps(cs, ds), +l1: K.Yes(Nat.is_le(l, g)), +l2: K.Yes.of5(g, a, l),
  h: Ended(e, k, l, b, ds, x)) -> Ended(Nt.End.after(req, e), k, g, Nat.add(a, b), cs, Wm.Wasm.session.cons(req, x)):
  match e:
    case Nt.End.halt{+reqs, +out}:
      known.after(e, Nt.End.halt{Con{req, reqs}, out}, req, g, l, a, b, cs, ds, x, p, l2, {==}, h)
    case Nt.End.yield{+reqs}:
      known.after(e, Nt.End.yield{Con{req, reqs}}, req, g, l, a, b, cs, ds, x, p, l2, {==}, h)
    case Nt.End.memory{}:
      known.after(e, e, req, g, l, a, b, cs, ds, x, p, l2, {==}, h)
    case Nt.End.none{}:
      known.after(e, e, req, g, l, a, b, cs, ds, x, p, l2, {==}, h)
    case Nt.End.trap{}:
      known.after(e, e, req, g, l, a, b, cs, ds, x, p, l2, {==}, h)
    case Nt.End.wrong{}:
      Unit{}
    case Nt.End.more{}:
      -t1 = Wm.Wasm.session.cons(req, x)
      Tu.later.of(K.No(Nat.is_le(l, k)), Refused(ds, x), {x == Wm.Wasm.SessionOutcome.not_done{} : Out()}, K.No(Nat.is_le(g, k)), Refused(cs, t1), {t1 == Wm.Wasm.SessionOutcome.not_done{} : Out()},
        v => By.bool.of(Nat.is_le(g, k), b2 => K.No(b2), +eb => (%K.le.trans(l, g, k, l1, eb) : {_ == False{} : Bool}; v), eb => {==}), v => refused.after(req, cs, ds, x, p, v), v => (%v : {t1 == Wm.Wasm.session.cons(req, _) : Out()}; {==}), h)

# Turns
# -----

# more than the steps of a session with the answers rs, when a turn has fewer than b
def Total(rs: List<&2, Bs()>, +b: Nat) -> Nat:
  match rs:
    case Nil{}:
      b
    case Con{_, rest}:
      Nat.add(b, Total(rest, b))

# the session whose last turn is u
def last.not_done(rs: List<&2, Bs()>) -> {Wm.Wasm.run_session.turn(rs, Wm.Wasm.Turn.not_done{}) == Wm.Wasm.SessionOutcome.not_done{} : Out()}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def last.eq(+rs: List<&2, Bs()>, -u: Wm.Wasm.Turn, +t: Wm.Wasm.Turn, +x: Out(), e: {u == t : Wm.Wasm.Turn}, f: {Wm.Wasm.run_session.turn(rs, t) == x : Out()}) -> {Wm.Wasm.run_session.turn(rs, u) == x : Out()}:
  %f : {Wm.Wasm.run_session.turn(rs, u) == _ : Out()}
  Equal.cong(Wm.Wasm.Turn, Out(), y => Wm.Wasm.run_session.turn(rs, y), u, t, e)

def early.last(+rs: List<&2, Bs()>, +g: Nat, +b: Nat, -u: Wm.Wasm.Turn, h: Tu.Early(g, b, u)) -> Early(g, Total(rs, b), Wm.Wasm.run_session.turn(rs, u)):
  (e, l) = h
  (last.eq(rs, u, Wm.Wasm.Turn.not_done{}, Wm.Wasm.SessionOutcome.not_done{}, e, last.not_done(rs)), K.lt.le.lt(g, b, Total(rs, b), l, {\{Nil: K.le.refl(b); \{Con: _ => rest => K.le.add(b, Total(rest, b)); \{}}} : @rs2: List<&2, Bs()> -> K.Yes(Nat.is_le(b, Total(rs2, b)))}(rs)))

def refused.last(+rs: List<&2, Bs()>, +cs: Do.Asks(), -u: Wm.Wasm.Turn, h: Tu.Refused(cs, u)) -> Refused(cs, Wm.Wasm.run_session.turn(rs, u)):
  (d, e) = h
  (d, last.eq(rs, u, Wm.Wasm.Turn.out_of_stack{}, Wm.Wasm.SessionOutcome.out_of_stack{}, e, {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @rs2: List<&2, Bs()> -> {Wm.Wasm.run_session.turn(rs2, Wm.Wasm.Turn.out_of_stack{}) == Wm.Wasm.SessionOutcome.out_of_stack{} : Out()}}(rs)))

# the turn t of the module ends the session with e
def over(+e: Nt.End, +t: Wm.Wasm.Turn, +rs: List<&2, Bs()>, +g: Nat, +b: Nat, +cs: Do.Asks(), -u: Wm.Wasm.Turn, +et: {Wm.Wasm.run_session.turn(rs, t) == Ls.End.session(e) : Out()}, h: Either<&2, &2, Tu.Early(g, b, u), Either<&2, &2, Tu.Refused(cs, u), {u == t : Wm.Wasm.Turn}>>) -> Known(e, g, Total(rs, b), cs, Wm.Wasm.run_session.turn(rs, u)):
  -t1 = Wm.Wasm.run_session.turn(rs, u)
  Tu.later.of(Tu.Early(g, b, u), Tu.Refused(cs, u), {u == t : Wm.Wasm.Turn}, Early(g, Total(rs, b), t1), Refused(cs, t1), {t1 == Ls.End.session(e) : Out()},
    v => early.last(rs, g, b, u, v), v => refused.last(rs, cs, u, v), v => last.eq(rs, u, t, Ls.End.session(e), v, et), h)

def turn.of(+k: Nat, +g: Nat, +i: Bs(), +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +s: Nt.State, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs), +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +hg: Do.Glob(fx, n, gl, mem, s), +md: Nu.Made(n)) ->
  Tu.Turned(Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i)):
  +t5 = Nt.Parts.funs(ps)
  +t3: Wm.Wasm.Instance = Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}
  +fs = t5
  +j = Sha.Name.len(i)
  +t8 = Num.fits(32n, j)
  +inst = {t3 : Wm.Wasm.Instance}
  %Equal.sym(Maybe<&2, U32>, Wm.Wasm.length32(i), Tur.Number(t8, j), (%K.add.zero(Sha.Name.len(i)) : {Wm.Wasm.length32(i) == Tur.Number(Num.fits(32n, _), _) : Maybe<&2, U32>}; Tur.go(i, 0n, {==}))) : Tu.Turned(Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, g, Tu.Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.sized(_, g, inst, i))
  %Equal.sym(Bool, Nt.Nat.fits(j), t8, Lim.fits.eq(j)) : Tu.Turned(Nt.Turn.sized(_, u => Nt.Turn.call(k, Rt.Rt.alloc(), [Nt.Wd.num{j}], s, fs, x => t => Tu.After(k, fs, i, x, t))), k, g, Tu.Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.sized(Tur.Number(t8, j), g, inst, i))
  By.bool(t8, l => @+el: {Num.fits(32n, Sha.Name.len(i)) == l : Bool} -> Tu.Turned(Nt.Turn.sized(l, u2 => Nt.Turn.call(k, Rt.Rt.alloc(), [Nt.Wd.num{Sha.Name.len(i)}], s, fs, x2 => t2 => Tu.After(k, fs, i, x2, t2))), k, g, Tu.Cost(k, fs, n), fx, o, n, cs, Wm.Wasm.turn.sized(Tur.Number(l, Sha.Name.len(i)), g, t3, i)), +el => (+j2 = Sha.Name.len(i); +t1 = Tur2.Native(k, Rt.Rt.alloc(), [Nt.Wd.num{j2}], s, fs); Tu.alloced(t1, k, g, i, fx, a, r, h, o, n, fs, bs, w, cs, Wm.Wasm.invoke(g, t3, Wm.Wasm.name.alloc(), [Ste.I(Sum.U(j2))]), el, q => e => Cs.calls(k, fx, q, n, t5, bs, Wl.world.same(t5, fx, o, q, n, t5, bs, e, w), md), (+st = Do.Store(o, gl, mem, s); +x = Sum.U(j2); +cs1 = List.drop(&2, Nat, cs, 1n); -t6 = Tur2.Before(Rt.Rt.alloc(), [Tur3.El(x)], cs1, [Ste.I(x)], st); +t4 = Tur2.Pos(cs1, Cod.As.code(Ho.Alloc.xs(), Nil{}), Nil{}, [Ste.I(x)], st); %Equal.sym(Wm.Wasm.Invoked, Wm.Wasm.invoke(g, Wm.Wasm.Instance{fx, st, cs}, Wm.Wasm.name.alloc(), [Ste.I(x)]), Ho.Called(g, fx, Ho.Alloc.xs(), [Ste.I(x)], st, cs), Ho.alloc(g, fx, a, r, h, st, cs, x)) : Tur3.Seen(t1, k, g, Tur3.Alloc.cost(k, fs, n), fx, o, n, cs, _); Tur3.begun(Wm.Wasm.grants.call(cs, 1n), t1, k, g, Tur3.Alloc.cost(k, fs, n), fx, o, n, cs, Cod.As.code(Ho.Alloc.xs(), Nil{}), [Ste.I(x)], st, {==}, Tur2.export(k, Rt.Rt.alloc(), [Nt.Wd.num{j2}], [Tur3.El(x)], s, fs, bs, fx, o, n, gl, mem, cs1, [Ste.I(x)], t4, Tur3.Alloc.cost(k, fs, n), w, (Tur3.is.num(n, j2, el), Unit{}), hg, (+e2 = Ste.Env.top(Nil{}, cs1); +k1 = {Cod.As.code([Cod.As.op{Cod.Op.extend{False{}}}, Cod.As.call{U32.from_nat(Rt.Rt.alloc())}, Cod.As.op{Cod.Op.wrap{}}], Nil{}) : Tur2.Instrs()}; -t7 = Tur2.Pos(cs1, k1, [Ste.I(x)], [Ste.I(x)], st); +k2 = {Cod.As.code([Cod.As.call{U32.from_nat(Rt.Rt.alloc())}, Cod.As.op{Cod.Op.wrap{}}], Nil{}) : Tur2.Instrs()}; Run.then(fx, t4, t7, t6, 1n+(1n+Nat.add(Wl.Most(1n+k, fs, n), 2n)), 1n+Nat.add(Wl.Most(1n+k, fs, n), 2n), Ste.get(fx, e2, 0, Ste.I(x), k1, Nil{}, [Ste.I(x)], st, {==}), Run.one(fx, t7, t6, 1n+Nat.add(Wl.Most(1n+k, fs, n), 2n), Ste.extend(fx, e2, x, k2, Nil{}, [Ste.I(x)], st)))), Cs.calls(k, fx, o, n, t5, bs, w, md)))))), el => Inr{Inr{{==}}})({==})

def turns(rs: List<&2, Bs()>, t: Nt.Turn, +k: Nat, +g: Nat, +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs), +cs: Do.Asks(), -u: Wm.Wasm.Turn,
  +md: Nu.Made(n), x: Tu.Turned(t, k, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, u)) -> Ended(Nt.Program.turns(rs, t, k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}), k, g, Total(rs, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(rs, u)):
  match rs t:
    case Nil{} Nt.Turn.halt{+out}:
      over(Nt.End.halt{rs, out}, Wm.Wasm.Turn.halt{out}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case _ Nt.Turn.memory{}:
      over(Nt.End.memory{}, Wm.Wasm.Turn.out_of_memory{}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case _ Nt.Turn.none{}:
      over(Nt.End.none{}, Wm.Wasm.Turn.no_result{}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case _ Nt.Turn.trap{}:
      over(Nt.End.trap{}, Wm.Wasm.Turn.trap{}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case _ Nt.Turn.wrong{}:
      Unit{}
    case _ Nt.Turn.more{}:
      Tu.later.of(K.No(Nat.is_le(g, k)), Tu.Refused(cs, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}, K.No(Nat.is_le(g, k)), Refused(cs, Wm.Wasm.run_session.turn(rs, u)), {Wm.Wasm.run_session.turn(rs, u) == Wm.Wasm.SessionOutcome.not_done{} : Out()}, v => v, v => refused.last(rs, cs, u, v), v => last.eq(rs, u, Wm.Wasm.Turn.not_done{}, Wm.Wasm.SessionOutcome.not_done{}, v, last.not_done(rs)), x)
    case Con{+i, +rest} Nt.Turn.halt{+out}:
      over(Nt.End.halt{Nil{}, out}, Wm.Wasm.Turn.halt{out}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Nil{} Nt.Turn.ask{+req, +s}:
      +t4 = Nt.Parts.funs(ps)
      -t3 = Wm.Wasm.run_session.turn(rs, u)
      -t1 = Tu.Asks(req, s, g, Tu.Cost(k, t4, n), fx, o, n, cs, u)
      Tu.later.of(Tu.Early(g, Tu.Cost(k, t4, n), u), Tu.Refused(cs, u), t1, Early(g, Tu.Cost(k, t4, n), t3), Refused(cs, t3), {t3 == Wm.Wasm.SessionOutcome.yield{[req]} : Out()},
        v => early.last(rs, g, Tu.Cost(k, t4, n), u, v), v => refused.last(rs, cs, u, v), v => {\{Tuple: gl => \{Tuple: mem => \{Tuple: ds2 => \{Tuple: left => \{Tuple: q => \{Tuple: e => _ => (%e : {Wm.Wasm.run_session.turn(Nil{}, u) == Wm.Wasm.run_session.turn(Nil{}, _) : Out()}; {==}); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h6: t1 -> {Wm.Wasm.run_session.turn(Nil{}, u) == Wm.Wasm.SessionOutcome.yield{[req]} : Out()}}(v), x)
    case Con{+i, +rest} Nt.Turn.ask{+req, +s}:
      match x:
        case Inl{z}:
          {\{Nt.End.halt: _ => _ => h2 => Inl{h2}; \{Nt.End.yield: _ => h2 => Inl{h2}; \{Nt.End.memory: h2 => Inl{h2}; \{Nt.End.none: h2 => Inl{h2}; \{Nt.End.trap: h2 => Inl{h2}; \{Nt.End.wrong: h2 => Unit{}; \{Nt.End.more: \{Tuple: d => _ => Inr{Inr{d}}; \{}}; \{}}}}}}}} : @e2: Nt.End -> @h2: Early(g, Total(rs, Tu.Cost(k, Nt.Parts.funs(ps), n)), Wm.Wasm.run_session.turn(rs, u)) -> Ended(e2, k, g, Total(rs, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(rs, u))}(Nt.End.after(req, Nt.Program.turns(rest, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages})), early.last(rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), u, z))
        case Inr{Inl{z}}:
          {\{Nt.End.halt: _ => _ => Inr{Inl{refused.last(rs, cs, u, z)}}; \{Nt.End.yield: _ => Inr{Inl{refused.last(rs, cs, u, z)}}; \{Nt.End.memory: Inr{Inl{refused.last(rs, cs, u, z)}}; \{Nt.End.none: Inr{Inl{refused.last(rs, cs, u, z)}}; \{Nt.End.trap: Inr{Inl{refused.last(rs, cs, u, z)}}; \{Nt.End.wrong: Unit{}; \{Nt.End.more: Inr{Inl{refused.last(rs, cs, u, z)}}; \{}}}}}}}} : @e3: Nt.End -> Ended(e3, k, g, Total(rs, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(rs, u))}(Nt.End.after(req, Nt.Program.turns(rest, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages})))
        case Inr{Inr{z}}:
          (+gl2, z1) = z
          (+mem2, z2) = z1
          (+ds3, z3) = z2
          (+l3, z4) = z3
          (+o2, z5) = z4
          (e4, z6) = z5
          (hg, z7) = z6
          (hk, z8) = z7
          (+ho, z9) = z8
          (l1, l2) = z9
          +t5 = Nt.Parts.funs(ps)
          +b = Tu.Cost(k, t5, n)
          +q2 = {Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages} : Nt.Program}
          +t2 = {Nt.Program.turn(k, q2, i, s) : Nt.Turn}
          +inst = {Wm.Wasm.Instance{fx, Do.Store(o2, gl2, mem2, s), ds3} : Wm.Wasm.Instance}
          -t6 = Wm.Wasm.turn(l3, inst, i)
          +w2 = {Wl.world.same(t5, fx, o, o2, n, t5, bs, ho, w) : Wl.World(t5, fx, o2, n, t5, bs)}
          %Equal.sym(Wm.Wasm.Turn, u, Wm.Wasm.Turn.effect{req, inst, l3}, e4) : Ended(Nt.End.after(req, Nt.Program.turns(rest, t2, k, q2)), k, g, Total(Con{i, rest}, b), cs, Wm.Wasm.run_session.turn(Con{i, rest}, _))
          after(Nt.Program.turns(rest, t2, k, q2), req, k, g, l3, b, Total(rest, b), cs, ds3, Wm.Wasm.run_session.turn(rest, t6), hk, l1, l2, turns(rest, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, l3, ps, r0, pages, fx, a, r, h, o, n, bs, w, ds3, t6, md, Tu.same(t2, k, l3, b, fx, o, o2, n, ds3, t6, ho, turn.of(k, l3, i, ps, r0, pages, s, fx, a, r, h, o2, n, bs, w2, gl2, mem2, ds3, hg, md))))

# a session of an instance in the state s, with the first input i
def session(+k: Nat, +g: Nat, +i: Bs(), +rs: List<&2, Bs()>, +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +s: Nt.State, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs),
  +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +hg: Do.Glob(fx, n, gl, mem, s), +md: Nu.Made(n)) ->
  Ended(Nt.Program.turns(rs, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}), k, g, Total(rs, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(rs, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i))):
  turns(rs, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, g, ps, r0, pages, fx, a, r, h, o, n, bs, w, cs, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i), md,
    turn.of(k, g, i, ps, r0, pages, s, fx, a, r, h, o, n, bs, w, gl, mem, cs, hg, md))
