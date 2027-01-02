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

def Bs() -> Data:
  List<&2, Word(8n)>

def Out() -> Data:
  Wm.Wasm.SessionOutcome

# What a session is
# -----------------

def Early(+g: Nat, +b: Nat, -x: Out()) -> Data:
  K.P2({x == Wm.Wasm.SessionOutcome.not_done{} : Out()}, {Nat.is_lt(g, b) == True{} : Bool})

def Refused(+cs: Do.Asks(), -x: Out()) -> Data:
  K.P2({Do.Holds(cs) == False{} : Bool}, {x == Wm.Wasm.SessionOutcome.out_of_stack{} : Out()})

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
      Either<&2, &2, {Nat.is_le(g, k) == False{} : Bool}, Either<&2, &2, Refused(cs, x), {x == Wm.Wasm.SessionOutcome.not_done{} : Out()}>>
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
  (Do.keeps.not(cs, ds, p, d), Equal.cong(Out(), Out(), y => Wm.Wasm.session.cons(req, y), x, Wm.Wasm.SessionOutcome.out_of_stack{}, e))

# e is the end of the turns after a request, y the end with it
def known.after(+e: Nt.End, +y: Nt.End, +req: Bs(), +g: Nat, +l: Nat, +a: Nat, +b: Nat, +cs: Do.Asks(), +ds: Do.Asks(), -x: Out(), +p: Do.Keeps(cs, ds), +l2: {Nat.is_le(g, Nat.add(a, l)) == True{} : Bool}, +ey: {Wm.Wasm.session.cons(req, Ls.End.session(e)) == Ls.End.session(y) : Out()},
  h: Known(e, l, b, ds, x)) -> Known(y, g, Nat.add(a, b), cs, Wm.Wasm.session.cons(req, x)):
  Tu.later.of(Early(l, b, x), Refused(ds, x), {x == Ls.End.session(e) : Out()}, Early(g, Nat.add(a, b), Wm.Wasm.session.cons(req, x)), Refused(cs, Wm.Wasm.session.cons(req, x)), {Wm.Wasm.session.cons(req, x) == Ls.End.session(y) : Out()},
    v => {\{Tuple: e2 => m => (Equal.cong(Out(), Out(), y2 => Wm.Wasm.session.cons(req, y2), x, Wm.Wasm.SessionOutcome.not_done{}, e2), K.le.lt(g, Nat.add(a, b), K.le.trans(1n+g, 1n+Nat.add(a, l), Nat.add(a, b), l2, (%K.add.succ(a, l) : {Nat.is_le(_, Nat.add(a, b)) == True{} : Bool}; K.le.mono(a, 1n+l, b, K.lt.le(l, b, m)) : {Nat.is_le(1n+Nat.add(a, l), Nat.add(a, b)) == True{} : Bool})))); \{}} : @h2: Early(l, b, x) -> Early(g, Nat.add(a, b), Wm.Wasm.session.cons(req, x))}(v), v => refused.after(req, cs, ds, x, p, v),
    v => Equal.trans(Out(), Wm.Wasm.session.cons(req, x), Wm.Wasm.session.cons(req, Ls.End.session(e)), Ls.End.session(y), Equal.cong(Out(), Out(), u => Wm.Wasm.session.cons(req, u), x, Ls.End.session(e), v), ey), h)

def after(e: Nt.End, +req: Bs(), +k: Nat, +g: Nat, +l: Nat, +a: Nat, +b: Nat, +cs: Do.Asks(), +ds: Do.Asks(), -x: Out(), +p: Do.Keeps(cs, ds), +l1: {Nat.is_le(l, g) == True{} : Bool}, +l2: {Nat.is_le(g, Nat.add(a, l)) == True{} : Bool},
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
      Tu.later.of({Nat.is_le(l, k) == False{} : Bool}, Refused(ds, x), {x == Wm.Wasm.SessionOutcome.not_done{} : Out()}, {Nat.is_le(g, k) == False{} : Bool}, Refused(cs, Wm.Wasm.session.cons(req, x)), {Wm.Wasm.session.cons(req, x) == Wm.Wasm.SessionOutcome.not_done{} : Out()},
        v => By.bool.of(Nat.is_le(g, k), b2 => {b2 == False{} : Bool}, +eb => Equal.trans(Bool, True{}, Nat.is_le(l, k), False{}, Equal.sym(Bool, Nat.is_le(l, k), True{}, K.le.trans(l, g, k, l1, eb)), v), +eb => {==}), v => refused.after(req, cs, ds, x, p, v), v => Equal.cong(Out(), Out(), z => Wm.Wasm.session.cons(req, z), x, Wm.Wasm.SessionOutcome.not_done{}, v), h)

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
  Equal.trans(Out(), Wm.Wasm.run_session.turn(rs, u), Wm.Wasm.run_session.turn(rs, t), x, Equal.cong(Wm.Wasm.Turn, Out(), y => Wm.Wasm.run_session.turn(rs, y), u, t, e), f)

def early.last(+rs: List<&2, Bs()>, +g: Nat, +b: Nat, -u: Wm.Wasm.Turn, h: Tu.Early(g, b, u)) -> Early(g, Total(rs, b), Wm.Wasm.run_session.turn(rs, u)):
  (e, l) = h
  (last.eq(rs, u, Wm.Wasm.Turn.not_done{}, Wm.Wasm.SessionOutcome.not_done{}, e, last.not_done(rs)), K.lt.le.lt(g, b, Total(rs, b), l, {\{Nil: K.le.refl(b); \{Con: _ => +rest => K.le.add(b, Total(rest, b)); \{}}} : @rs2: List<&2, Bs()> -> {Nat.is_le(b, Total(rs2, b)) == True{} : Bool}}(rs)))

def refused.last(+rs: List<&2, Bs()>, +cs: Do.Asks(), -u: Wm.Wasm.Turn, h: Tu.Refused(cs, u)) -> Refused(cs, Wm.Wasm.run_session.turn(rs, u)):
  (d, e) = h
  (d, last.eq(rs, u, Wm.Wasm.Turn.out_of_stack{}, Wm.Wasm.SessionOutcome.out_of_stack{}, e, {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @rs2: List<&2, Bs()> -> {Wm.Wasm.run_session.turn(rs2, Wm.Wasm.Turn.out_of_stack{}) == Wm.Wasm.SessionOutcome.out_of_stack{} : Out()}}(rs)))

# the turn t of the module ends the session with e
def over(+e: Nt.End, +t: Wm.Wasm.Turn, +rs: List<&2, Bs()>, +g: Nat, +b: Nat, +cs: Do.Asks(), -u: Wm.Wasm.Turn, +et: {Wm.Wasm.run_session.turn(rs, t) == Ls.End.session(e) : Out()}, h: Either<&2, &2, Tu.Early(g, b, u), Either<&2, &2, Tu.Refused(cs, u), {u == t : Wm.Wasm.Turn}>>) -> Known(e, g, Total(rs, b), cs, Wm.Wasm.run_session.turn(rs, u)):
  Tu.later.of(Tu.Early(g, b, u), Tu.Refused(cs, u), {u == t : Wm.Wasm.Turn}, Early(g, Total(rs, b), Wm.Wasm.run_session.turn(rs, u)), Refused(cs, Wm.Wasm.run_session.turn(rs, u)), {Wm.Wasm.run_session.turn(rs, u) == Ls.End.session(e) : Out()},
    v => early.last(rs, g, b, u, v), v => refused.last(rs, cs, u, v), v => last.eq(rs, u, t, Ls.End.session(e), v, et), h)

def over.more(+rs: List<&2, Bs()>, +k: Nat, +g: Nat, +cs: Do.Asks(), -u: Wm.Wasm.Turn, h: Either<&2, &2, {Nat.is_le(g, k) == False{} : Bool}, Either<&2, &2, Tu.Refused(cs, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}>>) ->
  Either<&2, &2, {Nat.is_le(g, k) == False{} : Bool}, Either<&2, &2, Refused(cs, Wm.Wasm.run_session.turn(rs, u)), {Wm.Wasm.run_session.turn(rs, u) == Wm.Wasm.SessionOutcome.not_done{} : Out()}>>:
  Tu.later.of({Nat.is_le(g, k) == False{} : Bool}, Tu.Refused(cs, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}, {Nat.is_le(g, k) == False{} : Bool}, Refused(cs, Wm.Wasm.run_session.turn(rs, u)), {Wm.Wasm.run_session.turn(rs, u) == Wm.Wasm.SessionOutcome.not_done{} : Out()},
    v => v, v => refused.last(rs, cs, u, v), v => last.eq(rs, u, Wm.Wasm.Turn.not_done{}, Wm.Wasm.SessionOutcome.not_done{}, v, last.not_done(rs)), h)

def turn.of(+k: Nat, +g: Nat, +i: Bs(), +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +s: Nt.State, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs), +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +hg: Do.Glob(fx, n, gl, mem, s), +md: Nu.Made(n)) ->
  Tu.Turned(Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i)):
  Tu.turn(k, g, i, ps, r0, pages, s, fx, a, r, h, o, n, bs, w, gl, mem, cs, hg, Cs.calls(k, fx, o, n, Nt.Parts.funs(ps), bs, w, md),
    q => e => Cs.calls(k, fx, q, n, Nt.Parts.funs(ps), bs, Wl.world.same(Nt.Parts.funs(ps), fx, o, q, n, Nt.Parts.funs(ps), bs, e, w), md))

def turns(rs: List<&2, Bs()>, t: Nt.Turn, +k: Nat, +g: Nat, +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs), +cs: Do.Asks(), -u: Wm.Wasm.Turn,
  +md: Nu.Made(n), x: Tu.Turned(t, k, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, u)) -> Ended(Nt.Program.turns(rs, t, k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}), k, g, Total(rs, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(rs, u)):
  match rs t:
    case Nil{} Nt.Turn.halt{+out}:
      over(Nt.End.halt{rs, out}, Wm.Wasm.Turn.halt{out}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Nil{} Nt.Turn.memory{}:
      over(Nt.End.memory{}, Wm.Wasm.Turn.out_of_memory{}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Nil{} Nt.Turn.none{}:
      over(Nt.End.none{}, Wm.Wasm.Turn.no_result{}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Nil{} Nt.Turn.trap{}:
      over(Nt.End.trap{}, Wm.Wasm.Turn.trap{}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Nil{} Nt.Turn.wrong{}:
      Unit{}
    case Nil{} Nt.Turn.more{}:
      over.more(rs, k, g, cs, u, x)
    case Con{+i, +rest} Nt.Turn.halt{+out}:
      over(Nt.End.halt{Nil{}, out}, Wm.Wasm.Turn.halt{out}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Con{+i, +rest} Nt.Turn.memory{}:
      over(Nt.End.memory{}, Wm.Wasm.Turn.out_of_memory{}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Con{+i, +rest} Nt.Turn.none{}:
      over(Nt.End.none{}, Wm.Wasm.Turn.no_result{}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Con{+i, +rest} Nt.Turn.trap{}:
      over(Nt.End.trap{}, Wm.Wasm.Turn.trap{}, rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Con{_, _} Nt.Turn.wrong{}:
      Unit{}
    case Con{+i, +rest} Nt.Turn.more{}:
      over.more(rs, k, g, cs, u, x)
    case Nil{} Nt.Turn.ask{+req, +s}:
      Tu.later.of(Tu.Early(g, Tu.Cost(k, Nt.Parts.funs(ps), n), u), Tu.Refused(cs, u), Tu.Asks(req, s, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, u), Early(g, Tu.Cost(k, Nt.Parts.funs(ps), n), Wm.Wasm.run_session.turn(rs, u)), Refused(cs, Wm.Wasm.run_session.turn(rs, u)), {Wm.Wasm.run_session.turn(rs, u) == Wm.Wasm.SessionOutcome.yield{[req]} : Out()},
        v => early.last(rs, g, Tu.Cost(k, Nt.Parts.funs(ps), n), u, v), v => refused.last(rs, cs, u, v), v => {\{Tuple: +gl => \{Tuple: +mem => \{Tuple: +ds2 => \{Tuple: +left => \{Tuple: +q => \{Tuple: e => _ => Equal.cong(Wm.Wasm.Turn, Out(), y2 => Wm.Wasm.run_session.turn(Nil{}, y2), u, Wm.Wasm.Turn.effect{req, Wm.Wasm.Instance{fx, Do.Store(q, gl, mem, s), ds2}, left}, e); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h6: Tu.Asks(req, s, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, u) -> {Wm.Wasm.run_session.turn(Nil{}, u) == Wm.Wasm.SessionOutcome.yield{[req]} : Out()}}(v), x)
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
          +b = Tu.Cost(k, Nt.Parts.funs(ps), n)
          +q2 = {Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages} : Nt.Program}
          +t2 = {Nt.Program.turn(k, q2, i, s) : Nt.Turn}
          +inst = {Wm.Wasm.Instance{fx, Do.Store(o2, gl2, mem2, s), ds3} : Wm.Wasm.Instance}
          +w2 = {Wl.world.same(Nt.Parts.funs(ps), fx, o, o2, n, Nt.Parts.funs(ps), bs, ho, w) : Wl.World(Nt.Parts.funs(ps), fx, o2, n, Nt.Parts.funs(ps), bs)}
          %Equal.sym(Wm.Wasm.Turn, u, Wm.Wasm.Turn.effect{req, inst, l3}, e4) : Ended(Nt.End.after(req, Nt.Program.turns(rest, t2, k, q2)), k, g, Total(Con{i, rest}, b), cs, Wm.Wasm.run_session.turn(Con{i, rest}, _))
          after(Nt.Program.turns(rest, t2, k, q2), req, k, g, l3, b, Total(rest, b), cs, ds3, Wm.Wasm.run_session.turn(rest, Wm.Wasm.turn(l3, inst, i)), hk, l1, l2, turns(rest, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, l3, ps, r0, pages, fx, a, r, h, o, n, bs, w, ds3, Wm.Wasm.turn(l3, inst, i), md, Tu.same(t2, k, l3, b, fx, o, o2, n, ds3, Wm.Wasm.turn(l3, inst, i), ho, turn.of(k, l3, i, ps, r0, pages, s, fx, a, r, h, o2, n, bs, w2, gl2, mem2, ds3, hg, md))))

# a session of an instance in the state s, with the first input i
def session(+k: Nat, +g: Nat, +i: Bs(), +rs: List<&2, Bs()>, +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +s: Nt.State, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs),
  +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +hg: Do.Glob(fx, n, gl, mem, s), +md: Nu.Made(n)) ->
  Ended(Nt.Program.turns(rs, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}), k, g, Total(rs, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(rs, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i))):
  turns(rs, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, g, ps, r0, pages, fx, a, r, h, o, n, bs, w, cs, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i), md,
    turn.of(k, g, i, ps, r0, pages, s, fx, a, r, h, o, n, bs, w, gl, mem, cs, hg, md))
