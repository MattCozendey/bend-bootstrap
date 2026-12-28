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
      Known(Nt.End.halt{reqs, out}, g, b, cs, x)
    case Nt.End.yield{+reqs}:
      Known(Nt.End.yield{reqs}, g, b, cs, x)
    case Nt.End.memory{}:
      Known(Nt.End.memory{}, g, b, cs, x)
    case Nt.End.none{}:
      Known(Nt.End.none{}, g, b, cs, x)
    case Nt.End.trap{}:
      Known(Nt.End.trap{}, g, b, cs, x)

def early(e: Nt.End, -k: Nat, -g: Nat, -b: Nat, -cs: Do.Asks(), -x: Out(), h: Early(g, b, x)) -> Ended(e, k, g, b, cs, x):
  match e:
    case Nt.End.halt{_, _}:
      Inl{h}
    case Nt.End.yield{_}:
      Inl{h}
    case Nt.End.memory{}:
      Inl{h}
    case Nt.End.none{}:
      Inl{h}
    case Nt.End.trap{}:
      Inl{h}
    case Nt.End.wrong{}:
      Unit{}
    case Nt.End.more{}:
      (d, _) = h
      Inr{Inr{d}}

def refused(e: Nt.End, -k: Nat, -g: Nat, -b: Nat, -cs: Do.Asks(), -x: Out(), h: Refused(cs, x)) -> Ended(e, k, g, b, cs, x):
  match e:
    case Nt.End.halt{_, _}:
      Inr{Inl{h}}
    case Nt.End.yield{_}:
      Inr{Inl{h}}
    case Nt.End.memory{}:
      Inr{Inl{h}}
    case Nt.End.none{}:
      Inr{Inl{h}}
    case Nt.End.trap{}:
      Inr{Inl{h}}
    case Nt.End.wrong{}:
      Unit{}
    case Nt.End.more{}:
      Inr{Inl{h}}

# One more request
# ----------------

# the turns after a request have the fuel l of g, and the answers ds of cs
def early.after(+req: Bs(), +g: Nat, +l: Nat, +a: Nat, +b: Nat, -x: Out(), l2: {Nat.is_le(g, Nat.add(a, l)) == True{} : Bool}, h: Early(l, b, x)) -> Early(g, Nat.add(a, b), Wm.Wasm.session.cons(req, x)):
  (e, m) = h
  (Equal.cong(Out(), Out(), y => Wm.Wasm.session.cons(req, y), x, Wm.Wasm.SessionOutcome.not_done{}, e),
    K.le.lt(g, Nat.add(a, b), K.le.trans(1n+g, 1n+Nat.add(a, l), Nat.add(a, b), l2, (%K.add.succ(a, l) : {Nat.is_le(_, Nat.add(a, b)) == True{} : Bool}; K.le.mono(a, 1n+l, b, K.lt.le(l, b, m)) : {Nat.is_le(1n+Nat.add(a, l), Nat.add(a, b)) == True{} : Bool}))))

def refused.after(+req: Bs(), +cs: Do.Asks(), +ds: Do.Asks(), -x: Out(), p: Do.Keeps(cs, ds), h: Refused(ds, x)) -> Refused(cs, Wm.Wasm.session.cons(req, x)):
  (d, e) = h
  (Do.keeps.not(cs, ds, p, d), Equal.cong(Out(), Out(), y => Wm.Wasm.session.cons(req, y), x, Wm.Wasm.SessionOutcome.out_of_stack{}, e))

def more.after(b: Bool, +k: Nat, +g: Nat, +l: Nat, +eb: {Nat.is_le(g, k) == b : Bool}, l1: {Nat.is_le(l, g) == True{} : Bool}, h: {Nat.is_le(l, k) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Nat.is_le(l, k), False{}, Equal.sym(Bool, Nat.is_le(l, k), True{}, K.le.trans(l, g, k, l1, eb)), h)

# e is the end of the turns after a request, y the end with it
def known.after(+e: Nt.End, +y: Nt.End, +req: Bs(), +g: Nat, +l: Nat, +a: Nat, +b: Nat, +cs: Do.Asks(), +ds: Do.Asks(), -x: Out(), +p: Do.Keeps(cs, ds), +l2: {Nat.is_le(g, Nat.add(a, l)) == True{} : Bool}, +ey: {Wm.Wasm.session.cons(req, Ls.End.session(e)) == Ls.End.session(y) : Out()},
  h: Known(e, l, b, ds, x)) -> Known(y, g, Nat.add(a, b), cs, Wm.Wasm.session.cons(req, x)):
  Tu.later.of(Early(l, b, x), Refused(ds, x), {x == Ls.End.session(e) : Out()}, Early(g, Nat.add(a, b), Wm.Wasm.session.cons(req, x)), Refused(cs, Wm.Wasm.session.cons(req, x)), {Wm.Wasm.session.cons(req, x) == Ls.End.session(y) : Out()},
    v => early.after(req, g, l, a, b, x, l2, v), v => refused.after(req, cs, ds, x, p, v),
    v => Equal.trans(Out(), Wm.Wasm.session.cons(req, x), Wm.Wasm.session.cons(req, Ls.End.session(e)), Ls.End.session(y), Equal.cong(Out(), Out(), u => Wm.Wasm.session.cons(req, u), x, Ls.End.session(e), v), ey), h)

def after(e: Nt.End, +req: Bs(), +k: Nat, +g: Nat, +l: Nat, +a: Nat, +b: Nat, +cs: Do.Asks(), +ds: Do.Asks(), -x: Out(), +p: Do.Keeps(cs, ds), +l1: {Nat.is_le(l, g) == True{} : Bool}, +l2: {Nat.is_le(g, Nat.add(a, l)) == True{} : Bool},
  h: Ended(e, k, l, b, ds, x)) -> Ended(Nt.End.after(req, e), k, g, Nat.add(a, b), cs, Wm.Wasm.session.cons(req, x)):
  match e:
    case Nt.End.halt{+reqs, +out}:
      known.after(Nt.End.halt{reqs, out}, Nt.End.halt{Con{req, reqs}, out}, req, g, l, a, b, cs, ds, x, p, l2, {==}, h)
    case Nt.End.yield{+reqs}:
      known.after(Nt.End.yield{reqs}, Nt.End.yield{Con{req, reqs}}, req, g, l, a, b, cs, ds, x, p, l2, {==}, h)
    case Nt.End.memory{}:
      known.after(Nt.End.memory{}, Nt.End.memory{}, req, g, l, a, b, cs, ds, x, p, l2, {==}, h)
    case Nt.End.none{}:
      known.after(Nt.End.none{}, Nt.End.none{}, req, g, l, a, b, cs, ds, x, p, l2, {==}, h)
    case Nt.End.trap{}:
      known.after(Nt.End.trap{}, Nt.End.trap{}, req, g, l, a, b, cs, ds, x, p, l2, {==}, h)
    case Nt.End.wrong{}:
      Unit{}
    case Nt.End.more{}:
      Tu.later.of({Nat.is_le(l, k) == False{} : Bool}, Refused(ds, x), {x == Wm.Wasm.SessionOutcome.not_done{} : Out()}, {Nat.is_le(g, k) == False{} : Bool}, Refused(cs, Wm.Wasm.session.cons(req, x)), {Wm.Wasm.session.cons(req, x) == Wm.Wasm.SessionOutcome.not_done{} : Out()},
        v => more.after(Nat.is_le(g, k), k, g, l, {==}, l1, v), v => refused.after(req, cs, ds, x, p, v), v => Equal.cong(Out(), Out(), z => Wm.Wasm.session.cons(req, z), x, Wm.Wasm.SessionOutcome.not_done{}, v), h)

# Turns
# -----

# more than the steps of a session with the answers rs, when a turn has fewer than b
def Total(rs: List<&2, Bs()>, +b: Nat) -> Nat:
  match rs:
    case Nil{}:
      b
    case Con{_, rest}:
      Nat.add(b, Total(rest, b))

def total.le(rs: List<&2, Bs()>, +b: Nat) -> {Nat.is_le(b, Total(rs, b)) == True{} : Bool}:
  match rs:
    case Nil{}:
      K.le.refl(b)
    case Con{_, +rest}:
      K.le.add(b, Total(rest, b))

# the session whose last turn is u
def last.not_done(rs: List<&2, Bs()>) -> {Wm.Wasm.run_session.turn(rs, Wm.Wasm.Turn.not_done{}) == Wm.Wasm.SessionOutcome.not_done{} : Out()}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def last.refused(rs: List<&2, Bs()>) -> {Wm.Wasm.run_session.turn(rs, Wm.Wasm.Turn.out_of_stack{}) == Wm.Wasm.SessionOutcome.out_of_stack{} : Out()}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def last.eq(+rs: List<&2, Bs()>, -u: Wm.Wasm.Turn, +t: Wm.Wasm.Turn, +x: Out(), e: {u == t : Wm.Wasm.Turn}, f: {Wm.Wasm.run_session.turn(rs, t) == x : Out()}) -> {Wm.Wasm.run_session.turn(rs, u) == x : Out()}:
  Equal.trans(Out(), Wm.Wasm.run_session.turn(rs, u), Wm.Wasm.run_session.turn(rs, t), x, Equal.cong(Wm.Wasm.Turn, Out(), y => Wm.Wasm.run_session.turn(rs, y), u, t, e), f)

def early.last(+rs: List<&2, Bs()>, +g: Nat, +b: Nat, -u: Wm.Wasm.Turn, h: Tu.Early(g, b, u)) -> Early(g, Total(rs, b), Wm.Wasm.run_session.turn(rs, u)):
  (e, l) = h
  (last.eq(rs, u, Wm.Wasm.Turn.not_done{}, Wm.Wasm.SessionOutcome.not_done{}, e, last.not_done(rs)), K.lt.le.lt(g, b, Total(rs, b), l, total.le(rs, b)))

def refused.last(+rs: List<&2, Bs()>, +cs: Do.Asks(), -u: Wm.Wasm.Turn, h: Tu.Refused(cs, u)) -> Refused(cs, Wm.Wasm.run_session.turn(rs, u)):
  (d, e) = h
  (d, last.eq(rs, u, Wm.Wasm.Turn.out_of_stack{}, Wm.Wasm.SessionOutcome.out_of_stack{}, e, last.refused(rs)))

# the turn t of the module ends the session with e
def over(+e: Nt.End, +t: Wm.Wasm.Turn, +rs: List<&2, Bs()>, +g: Nat, +b: Nat, +cs: Do.Asks(), -u: Wm.Wasm.Turn, +et: {Wm.Wasm.run_session.turn(rs, t) == Ls.End.session(e) : Out()}, h: Either<&2, &2, Tu.Early(g, b, u), Either<&2, &2, Tu.Refused(cs, u), {u == t : Wm.Wasm.Turn}>>) -> Known(e, g, Total(rs, b), cs, Wm.Wasm.run_session.turn(rs, u)):
  Tu.later.of(Tu.Early(g, b, u), Tu.Refused(cs, u), {u == t : Wm.Wasm.Turn}, Early(g, Total(rs, b), Wm.Wasm.run_session.turn(rs, u)), Refused(cs, Wm.Wasm.run_session.turn(rs, u)), {Wm.Wasm.run_session.turn(rs, u) == Ls.End.session(e) : Out()},
    v => early.last(rs, g, b, u, v), v => refused.last(rs, cs, u, v), v => last.eq(rs, u, t, Ls.End.session(e), v, et), h)

def over.more(+rs: List<&2, Bs()>, +k: Nat, +g: Nat, +cs: Do.Asks(), -u: Wm.Wasm.Turn, h: Either<&2, &2, {Nat.is_le(g, k) == False{} : Bool}, Either<&2, &2, Tu.Refused(cs, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}>>) ->
  Either<&2, &2, {Nat.is_le(g, k) == False{} : Bool}, Either<&2, &2, Refused(cs, Wm.Wasm.run_session.turn(rs, u)), {Wm.Wasm.run_session.turn(rs, u) == Wm.Wasm.SessionOutcome.not_done{} : Out()}>>:
  Tu.later.of({Nat.is_le(g, k) == False{} : Bool}, Tu.Refused(cs, u), {u == Wm.Wasm.Turn.not_done{} : Wm.Wasm.Turn}, {Nat.is_le(g, k) == False{} : Bool}, Refused(cs, Wm.Wasm.run_session.turn(rs, u)), {Wm.Wasm.run_session.turn(rs, u) == Wm.Wasm.SessionOutcome.not_done{} : Out()},
    v => v, v => refused.last(rs, cs, u, v), v => last.eq(rs, u, Wm.Wasm.Turn.not_done{}, Wm.Wasm.SessionOutcome.not_done{}, v, last.not_done(rs)), h)

# a request with no answer
def asked(+req: Bs(), +s: Nt.State, +g: Nat, +b: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -cs: Do.Asks(), -u: Wm.Wasm.Turn, h: Tu.Asks(req, s, g, b, fx, o, n, cs, u)) -> {Wm.Wasm.run_session.turn(Nil{}, u) == Wm.Wasm.SessionOutcome.yield{[req]} : Out()}:
  (+gl, h1) = h
  (+mem, h2) = h1
  (+ds, h3) = h2
  (+left, h4) = h3
  (+q, h5) = h4
  (e, _) = h5
  Equal.cong(Wm.Wasm.Turn, Out(), y => Wm.Wasm.run_session.turn(Nil{}, y), u, Wm.Wasm.Turn.effect{req, Wm.Wasm.Instance{fx, Do.Store(q, gl, mem, s), ds}, left}, e)

def turn.of(+k: Nat, +g: Nat, +i: Bs(), +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +s: Nt.State, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs), +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +hg: Do.Glob(fx, n, gl, mem, s), +md: Nu.Made(n)) ->
  Tu.Turned(Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i)):
  Tu.turn(k, g, i, ps, r0, pages, s, fx, a, r, h, o, n, bs, w, gl, mem, cs, hg, Cs.calls(k, fx, o, n, Nt.Parts.funs(ps), bs, w, md),
    q => e => Cs.calls(k, fx, q, n, Nt.Parts.funs(ps), bs, Wl.world.same(Nt.Parts.funs(ps), fx, o, q, n, Nt.Parts.funs(ps), bs, e, w), md))

# a request with the answer i. ih: the turns after it
def next(+i: Bs(), +rest: List<&2, Bs()>, +req: Bs(), +s: Nt.State, +k: Nat, +g: Nat, +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs), +cs: Do.Asks(), -u: Wm.Wasm.Turn,
  +md: Nu.Made(n), z: Tu.Asks(req, s, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, u),
  ih: @+l: Nat -> @+ds: Do.Asks() -> @-v: Wm.Wasm.Turn -> Tu.Turned(Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, l, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, ds, v) ->
    Ended(Nt.Program.turns(rest, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}), k, l, Total(rest, Tu.Cost(k, Nt.Parts.funs(ps), n)), ds, Wm.Wasm.run_session.turn(rest, v))) ->
  Ended(Nt.End.after(req, Nt.Program.turns(rest, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages})), k, g, Total(Con{i, rest}, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(Con{i, rest}, u)):
  (+gl, z1) = z
  (+mem, z2) = z1
  (+ds, z3) = z2
  (+l, z4) = z3
  (+o2, z5) = z4
  (e, z6) = z5
  (hg, z7) = z6
  (hk, z8) = z7
  (+ho, z9) = z8
  (l1, l2) = z9
  +b = Tu.Cost(k, Nt.Parts.funs(ps), n)
  +q = {Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages} : Nt.Program}
  +t = {Nt.Program.turn(k, q, i, s) : Nt.Turn}
  +inst = {Wm.Wasm.Instance{fx, Do.Store(o2, gl, mem, s), ds} : Wm.Wasm.Instance}
  +w2 = {Wl.world.same(Nt.Parts.funs(ps), fx, o, o2, n, Nt.Parts.funs(ps), bs, ho, w) : Wl.World(Nt.Parts.funs(ps), fx, o2, n, Nt.Parts.funs(ps), bs)}
  %Equal.sym(Wm.Wasm.Turn, u, Wm.Wasm.Turn.effect{req, inst, l}, e) : Ended(Nt.End.after(req, Nt.Program.turns(rest, t, k, q)), k, g, Total(Con{i, rest}, b), cs, Wm.Wasm.run_session.turn(Con{i, rest}, _))
  after(Nt.Program.turns(rest, t, k, q), req, k, g, l, b, Total(rest, b), cs, ds, Wm.Wasm.run_session.turn(rest, Wm.Wasm.turn(l, inst, i)), hk, l1, l2,
    ih(l, ds, Wm.Wasm.turn(l, inst, i), Tu.same(t, k, l, b, fx, o, o2, n, ds, Wm.Wasm.turn(l, inst, i), ho, turn.of(k, l, i, ps, r0, pages, s, fx, a, r, h, o2, n, bs, w2, gl, mem, ds, hg, md))))

def turns(rs: List<&2, Bs()>, t: Nt.Turn, +k: Nat, +g: Nat, +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs), +cs: Do.Asks(), -u: Wm.Wasm.Turn,
  +md: Nu.Made(n), x: Tu.Turned(t, k, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, u)) -> Ended(Nt.Program.turns(rs, t, k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}), k, g, Total(rs, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(rs, u)):
  match rs t:
    case Nil{} Nt.Turn.halt{+out}:
      over(Nt.End.halt{Nil{}, out}, Wm.Wasm.Turn.halt{out}, Nil{}, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Nil{} Nt.Turn.memory{}:
      over(Nt.End.memory{}, Wm.Wasm.Turn.out_of_memory{}, Nil{}, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Nil{} Nt.Turn.none{}:
      over(Nt.End.none{}, Wm.Wasm.Turn.no_result{}, Nil{}, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Nil{} Nt.Turn.trap{}:
      over(Nt.End.trap{}, Wm.Wasm.Turn.trap{}, Nil{}, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Nil{} Nt.Turn.wrong{}:
      Unit{}
    case Nil{} Nt.Turn.more{}:
      over.more(Nil{}, k, g, cs, u, x)
    case Con{+i, +rest} Nt.Turn.halt{+out}:
      over(Nt.End.halt{Nil{}, out}, Wm.Wasm.Turn.halt{out}, Con{i, rest}, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Con{+i, +rest} Nt.Turn.memory{}:
      over(Nt.End.memory{}, Wm.Wasm.Turn.out_of_memory{}, Con{i, rest}, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Con{+i, +rest} Nt.Turn.none{}:
      over(Nt.End.none{}, Wm.Wasm.Turn.no_result{}, Con{i, rest}, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Con{+i, +rest} Nt.Turn.trap{}:
      over(Nt.End.trap{}, Wm.Wasm.Turn.trap{}, Con{i, rest}, g, Tu.Cost(k, Nt.Parts.funs(ps), n), cs, u, {==}, x)
    case Con{_, _} Nt.Turn.wrong{}:
      Unit{}
    case Con{+i, +rest} Nt.Turn.more{}:
      over.more(Con{i, rest}, k, g, cs, u, x)
    case Nil{} Nt.Turn.ask{+req, +s}:
      Tu.later.of(Tu.Early(g, Tu.Cost(k, Nt.Parts.funs(ps), n), u), Tu.Refused(cs, u), Tu.Asks(req, s, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, u), Early(g, Tu.Cost(k, Nt.Parts.funs(ps), n), Wm.Wasm.run_session.turn(Nil{}, u)), Refused(cs, Wm.Wasm.run_session.turn(Nil{}, u)), {Wm.Wasm.run_session.turn(Nil{}, u) == Wm.Wasm.SessionOutcome.yield{[req]} : Out()},
        v => early.last(Nil{}, g, Tu.Cost(k, Nt.Parts.funs(ps), n), u, v), v => refused.last(Nil{}, cs, u, v), v => asked(req, s, g, Tu.Cost(k, Nt.Parts.funs(ps), n), fx, o, n, cs, u, v), x)
    case Con{+i, +rest} Nt.Turn.ask{+req, +s}:
      match x:
        case Inl{z}:
          early(Nt.End.after(req, Nt.Program.turns(rest, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages})), k, g, Total(Con{i, rest}, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(Con{i, rest}, u), early.last(Con{i, rest}, g, Tu.Cost(k, Nt.Parts.funs(ps), n), u, z))
        case Inr{Inl{z}}:
          refused(Nt.End.after(req, Nt.Program.turns(rest, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages})), k, g, Total(Con{i, rest}, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(Con{i, rest}, u), refused.last(Con{i, rest}, cs, u, z))
        case Inr{Inr{z}}:
          next(i, rest, req, s, k, g, ps, r0, pages, fx, a, r, h, o, n, bs, w, cs, u, md, z, l => ds => v => y => turns(rest, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, l, ps, r0, pages, fx, a, r, h, o, n, bs, w, ds, v, md, y))

# a session of an instance in the state s, with the first input i
def session(+k: Nat, +g: Nat, +i: Bs(), +rs: List<&2, Bs()>, +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +s: Nt.State, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +o: Ms.Out, +n: Nu.Nums, +bs: List<&2, Nat>, +w: Wl.World(Nt.Parts.funs(ps), fx, o, n, Nt.Parts.funs(ps), bs),
  +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +hg: Do.Glob(fx, n, gl, mem, s), +md: Nu.Made(n)) ->
  Ended(Nt.Program.turns(rs, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}), k, g, Total(rs, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(rs, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i))):
  turns(rs, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}, i, s), k, g, ps, r0, pages, fx, a, r, h, o, n, bs, w, cs, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, Do.Store(o, gl, mem, s), cs}, i), md,
    turn.of(k, g, i, ps, r0, pages, s, fx, a, r, h, o, n, bs, w, gl, mem, cs, hg, md))
