import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./lane_regs.bend as Lr

# The answers that a run does not use
# ===================================
#
# A function of the collector asks for no pages. LEMMA run: so its run with the answers xs is the run with no answers, and xs is there at the end. us: the functions of the runtime that the code goes on with.

def State.oks(s: Nt.State, xs: List<&2, Bool>) -> Nt.State:
  match s:
    case Nt.State{m, gs, pages, max, _}:
      Nt.State{m, gs, pages, max, xs}

def Res.oks(r: Nt.Res, xs: List<&2, Bool>) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Nt.Res.ret{w, State.oks(s, xs)}
    case r0:
      r0

# c asks for no pages, and calls and goes on with functions of us only
def Plain(c: Nt.Ins, +us: List<&2, Nat>) -> Bool:
  match c:
    case Nt.Ins.let{_, d}:
      Plain(d, us)
    case Nt.Ins.if{_, _, _, h, m}:
      Plain(h, us) && Plain(m, us)
    case Nt.Ins.store{_, _, _, d}:
      Plain(d, us)
    case Nt.Ins.set{_, _, d}:
      Plain(d, us)
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}
    case Nt.Ins.call{f, _, d}:
      Lr.Nats.has(us, f) && Plain(d, us)
    case Nt.Ins.jump{f, _}:
      Lr.Fn.is_of(f, us)
    case _:
      False{}

def Plain.fun(f: Maybe<&2, Nt.Fun>, +us: List<&2, Nat>) -> Bool:
  match f:
    case Some{Nt.Fun{_, _, b}}:
      Plain(b, us)
    case None{}:
      True{}

def Entry(+u: Nat, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>) -> Data:
  {Plain.fun(Nt.Fun.find(fs, Nt.Fn.rt{u}), us) == True{} : Bool}

def Entries(vs: List<&2, Nat>, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{v, rest}:
      K.P2(Entry(v, us, fs), Entries(rest, us, fs))

def entry.if(b: Bool, +v: Nat, +u: Nat, +r: Bool, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, eq: {b == True{} : Bool} -> {v == u : Nat}, +e: Entry(v, us, fs), t: {r == True{} : Bool} -> Entry(u, us, fs), in: {Bool.or(b, r) == True{} : Bool}) -> Entry(u, us, fs):
  match b:
    case True{}:
      %eq({==}) : Entry(_, us, fs)
      e
    case False{}:
      t(in)

def entry(vs: List<&2, Nat>, +u: Nat, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, linked: Entries(vs, us, fs), in: {Lr.Nats.has(vs, u) == True{} : Bool}) -> Entry(u, us, fs):
  match vs linked:
    case Nil{} _:
      K.ff(Entry(u, us, fs), in)
    case Con{+v, +rest} Tuple{e, t}:
      entry.if(Nat.is_eq(v, u), v, u, Lr.Nats.has(rest, u), us, fs, h => K.eq.nat(v, u, h), e, h => entry(rest, u, us, fs, t, h), in)

# The parts of a run
# ------------------

def Like(+a: Nt.Res, +b: Nt.Res, +xs: List<&2, Bool>) -> Data:
  {a == Res.oks(b, xs) : Nt.Res}

def Go() -> Type:
  Nt.State -> Nt.Res

def exp(s: Nt.State, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +xs: List<&2, Bool>) -> {Nt.State.exp(State.oks(s, xs), e, ls) == Nt.State.exp(s, e, ls) : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def exps(s: Nt.State, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +xs: List<&2, Bool>) -> {Nt.State.exps(State.oks(s, xs), es, ls) == Nt.State.exps(s, es, ls) : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def test(s: Nt.State, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: List<&2, Nt.Wd>, +xs: List<&2, Bool>) -> {Nt.State.test(State.oks(s, xs), o, x, y, ls) == Nt.State.test(s, o, x, y, ls) : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, +xs: List<&2, Bool>, h: @+x: Nt.Wd -> Like(f(x), g(x), xs)) -> Like(Nt.Res.word(w, f), Nt.Res.word(w, g), xs):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, +xs: List<&2, Bool>, h: @+x: List<&2, Nt.Wd> -> Like(f(x), g(x), xs)) -> Like(Nt.Res.words(w, f), Nt.Res.words(w, g), xs):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +xs: List<&2, Bool>, h: @+x: Nat -> Like(f(x), g(x), xs)) -> Like(Nt.Res.adr(w, f), Nt.Res.adr(w, g), xs):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def side(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g: Unit -> Nt.Res, -g2: Unit -> Nt.Res, +xs: List<&2, Bool>, h: Like(f(Unit{}), g(Unit{}), xs), k: Like(f2(Unit{}), g2(Unit{}), xs)) -> Like(Nt.Res.if(b, f, f2), Nt.Res.if(b, g, g2), xs):
  match b:
    case Some{True{}}:
      h
    case Some{False{}}:
      k
    case None{}:
      {==}

def store.if(ok: Bool, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, -f: Go(), -g: Go(), +xs: List<&2, Bool>, h: @+s: Nt.State -> Like(f(State.oks(s, xs)), g(s), xs)) ->
  Like(Nt.Res.state(Nt.State.store.if(ok, a, w, m, gs, pages, max, xs), f), Nt.Res.state(Nt.State.store.if(ok, a, w, m, gs, pages, max, oks), g), xs):
  match ok:
    case True{}:
      h(Nt.State{Nt.Wds.set(m, a, w), gs, pages, max, oks})
    case False{}:
      {==}

def store(s: Nt.State, +a: Nat, +w: Nt.Wd, -f: Go(), -g: Go(), +xs: List<&2, Bool>, h: @+s: Nt.State -> Like(f(State.oks(s, xs)), g(s), xs)) -> Like(Nt.Res.state(Nt.State.store(State.oks(s, xs), a, w), f), Nt.Res.state(Nt.State.store(s, a, w), g), xs):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      store.if(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at())), a, w, m, gs, pages, max, oks, f, g, xs, h)

def set(s: Nt.State, +i: Nat, +w: Nt.Wd, -f: Go(), -g: Go(), +xs: List<&2, Bool>, h: @+s: Nt.State -> Like(f(State.oks(s, xs)), g(s), xs)) -> Like(f(Nt.State.set(State.oks(s, xs), i, w)), g(Nt.State.set(s, i, w)), xs):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      h(Nt.State{m, Nt.Wds.set(gs, i, w), pages, max, oks})

def then(+a: Nt.Res, b: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +xs: List<&2, Bool>, n: Like(a, b, xs), h: @+w: Nt.Wd -> @+s: Nt.State -> Like(f(w, State.oks(s, xs)), g(w, s), xs)) -> Like(Nt.Res.then(a, f), Nt.Res.then(b, g), xs):
  match b n:
    case Nt.Res.ret{+w, +s} n0:
      %Equal.sym(Nt.Res, a, Nt.Res.ret{w, State.oks(s, xs)}, n0) : Like(Nt.Res.then(_, f), g(w, s), xs)
      h(w)(s)
    case Nt.Res.trap{} n0:
      %Equal.sym(Nt.Res, a, Nt.Res.trap{}, n0) : Like(Nt.Res.then(_, f), Nt.Res.trap{}, xs)
      {==}
    case Nt.Res.wrong{} n0:
      %Equal.sym(Nt.Res, a, Nt.Res.wrong{}, n0) : Like(Nt.Res.then(_, f), Nt.Res.wrong{}, xs)
      {==}
    case Nt.Res.more{} n0:
      %Equal.sym(Nt.Res, a, Nt.Res.more{}, n0) : Like(Nt.Res.then(_, f), Nt.Res.more{}, xs)
      {==}

def code.if(b: Bool, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +us: List<&2, Nat>, +xs: List<&2, Bool>, +ok: {Plain(c, us) == True{} : Bool}, h: @+c: Nt.Ins -> @+ok: {Plain(c, us) == True{} : Bool} -> Like(f(c), g(c), xs)) -> Like(Nt.Res.code(Nt.Fun.code.if(b, c), f), Nt.Res.code(Nt.Fun.code.if(b, c), g), xs):
  match b:
    case True{}:
      h(c)(ok)
    case False{}:
      {==}

def code(x: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +us: List<&2, Nat>, +xs: List<&2, Bool>, ok: {Plain.fun(x, us) == True{} : Bool}, h: @+c: Nt.Ins -> @+ok: {Plain(c, us) == True{} : Bool} -> Like(f(c), g(c), xs)) -> Like(Nt.Res.code(Nt.Fun.code(x, n), f), Nt.Res.code(Nt.Fun.code(x, n), g), xs):
  match x ok:
    case Some{Nt.Fun{_, +k, +c}} ok0:
      code.if(Nat.is_eq(k, n), c, f, g, us, xs, ok0, h)
    case None{} _:
      {==}

def of.rt(f: Nt.Fn, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, linked: Entries(us, us, fs), in: {Lr.Fn.is_of(f, us) == True{} : Bool}) -> {Plain.fun(Nt.Fun.find(fs, f), us) == True{} : Bool}:
  match f in:
    case Nt.Fn.rt{+u} in0:
      entry(us, u, us, fs, linked, in0)
    case Nt.Fn.def{+a, +b, +c} in0:
      K.ff({Plain.fun(Nt.Fun.find(fs, Nt.Fn.def{a, b, c}), us) == True{} : Bool}, in0)

# The run
# -------

def Runs(+n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +xs: List<&2, Bool>) -> Data:
  Like(Nt.Ins.run(n, c, ls, State.oks(s, xs), fs), Nt.Ins.run(n, c, ls, s, fs), xs)

def let.of(+n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +xs: List<&2, Bool>, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> Runs(n, d, ls, s, fs, xs)) -> Like(Nt.Res.word(Nt.State.exp(State.oks(s, xs), e, ls), w => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), State.oks(s, xs), fs)), Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s, fs)), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.oks(s, xs), e, ls), Nt.State.exp(s, e, ls), exp(s, e, ls, xs)) : Like(Nt.Res.word(_, w => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), State.oks(s, xs), fs)), Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s, fs)), xs)
  word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), State.oks(s, xs), fs), w => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s, fs), xs, +w => h(Nt.Wds.snoc(ls, w))(s))

def if.of(+n: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +d: Nt.Ins, +d2: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +xs: List<&2, Bool>, h: Runs(n, d, ls, s, fs, xs), k: Runs(n, d2, ls, s, fs, xs)) -> Like(Nt.Res.if(Nt.State.test(State.oks(s, xs), o, x, y, ls), u => Nt.Ins.run(n, d, ls, State.oks(s, xs), fs), u => Nt.Ins.run(n, d2, ls, State.oks(s, xs), fs)), Nt.Res.if(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(n, d, ls, s, fs), u => Nt.Ins.run(n, d2, ls, s, fs)), xs):
  %Equal.sym(Maybe<&2, Bool>, Nt.State.test(State.oks(s, xs), o, x, y, ls), Nt.State.test(s, o, x, y, ls), test(s, o, x, y, ls, xs)) : Like(Nt.Res.if(_, u => Nt.Ins.run(n, d, ls, State.oks(s, xs), fs), u => Nt.Ins.run(n, d2, ls, State.oks(s, xs), fs)), Nt.Res.if(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(n, d, ls, s, fs), u => Nt.Ins.run(n, d2, ls, s, fs)), xs)
  side(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(n, d, ls, State.oks(s, xs), fs), u => Nt.Ins.run(n, d2, ls, State.oks(s, xs), fs), u => Nt.Ins.run(n, d, ls, s, fs), u => Nt.Ins.run(n, d2, ls, s, fs), xs, h, k)

def store.of(+n: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +xs: List<&2, Bool>, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> Runs(n, d, ls, s, fs, xs)) -> Like(Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(State.oks(s, xs), a, ls), i), b => Nt.Res.word(Nt.State.exp(State.oks(s, xs), e, ls), w => Nt.Res.state(Nt.State.store(State.oks(s, xs), b, w), s2 => Nt.Ins.run(n, d, ls, s2, fs)))), Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, d, ls, s2, fs)))), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.oks(s, xs), a, ls), Nt.State.exp(s, a, ls), exp(s, a, ls, xs)) : Like(Nt.Res.adr(Nt.Wd.plus(_, i), b => Nt.Res.word(Nt.State.exp(State.oks(s, xs), e, ls), w => Nt.Res.state(Nt.State.store(State.oks(s, xs), b, w), s2 => Nt.Ins.run(n, d, ls, s2, fs)))), Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, d, ls, s2, fs)))), xs)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.oks(s, xs), e, ls), Nt.State.exp(s, e, ls), exp(s, e, ls, xs)) : Like(Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(_, w => Nt.Res.state(Nt.State.store(State.oks(s, xs), b, w), s2 => Nt.Ins.run(n, d, ls, s2, fs)))), Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, d, ls, s2, fs)))), xs)
  adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(State.oks(s, xs), b, w), s2 => Nt.Ins.run(n, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, d, ls, s2, fs))), xs,
    +b => word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(State.oks(s, xs), b, w), s2 => Nt.Ins.run(n, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, d, ls, s2, fs)), xs,
      +w => store(s, b, w, s2 => Nt.Ins.run(n, d, ls, s2, fs), s2 => Nt.Ins.run(n, d, ls, s2, fs), xs, +t => h(ls)(t))))

def set.of(+n: Nat, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +xs: List<&2, Bool>, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> Runs(n, d, ls, s, fs, xs)) -> Like(Nt.Res.word(Nt.State.exp(State.oks(s, xs), e, ls), w => Nt.Ins.run(n, d, ls, Nt.State.set(State.oks(s, xs), i, w), fs)), Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n, d, ls, Nt.State.set(s, i, w), fs)), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.oks(s, xs), e, ls), Nt.State.exp(s, e, ls), exp(s, e, ls, xs)) : Like(Nt.Res.word(_, w => Nt.Ins.run(n, d, ls, Nt.State.set(State.oks(s, xs), i, w), fs)), Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n, d, ls, Nt.State.set(s, i, w), fs)), xs)
  word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n, d, ls, Nt.State.set(State.oks(s, xs), i, w), fs), w => Nt.Ins.run(n, d, ls, Nt.State.set(s, i, w), fs), xs, +w => set(s, i, w, s2 => Nt.Ins.run(n, d, ls, s2, fs), s2 => Nt.Ins.run(n, d, ls, s2, fs), xs, +t => h(ls)(t)))

def ret.of(+n: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +xs: List<&2, Bool>) -> Like(Nt.Res.word(Nt.State.exp(State.oks(s, xs), e, ls), w => Nt.Res.ret{w, State.oks(s, xs)}), Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.oks(s, xs), e, ls), Nt.State.exp(s, e, ls), exp(s, e, ls, xs)) : Like(Nt.Res.word(_, w => Nt.Res.ret{w, State.oks(s, xs)}), Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}), xs)
  word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, State.oks(s, xs)}, w => Nt.Res.ret{w, s}, xs, +w => {==})

def call.of(+p: Nat, +f: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +us: List<&2, Nat>, +xs: List<&2, Bool>, +in: Entry(f, us, fs), k: @+c: Nt.Ins -> @+ws: List<&2, Nt.Wd> -> @+ok: {Plain(c, us) == True{} : Bool} -> Runs(p, c, ws, s, fs, xs),
  h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> Runs(1n+p, d, ls, s, fs, xs)) -> Runs(1n+p, Nt.Ins.call{f, es, d}, ls, s, fs, xs):
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(State.oks(s, xs), es, ls), Nt.State.exps(s, es, ls), exps(s, es, ls, xs)) : Like(Nt.Res.words(_, ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, State.oks(s, xs), fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), Nt.Ins.run(1n+p, Nt.Ins.call{f, es, d}, ls, s, fs), xs)
  words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, State.oks(s, xs), fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), xs,
    +ws => code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Nt.Res.then(Nt.Ins.run(p, b, ws, State.oks(s, xs), fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), us, xs, in,
      +b => +ok => then(Nt.Ins.run(p, b, ws, State.oks(s, xs), fs), Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), xs, k(b)(ws)(ok), +w => +t => h(Nt.Wds.snoc(ls, w))(t))))

def jump.of(+p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +us: List<&2, Nat>, +xs: List<&2, Bool>, +in: {Plain.fun(Nt.Fun.find(fs, f), us) == True{} : Bool}, k: @+c: Nt.Ins -> @+ws: List<&2, Nt.Wd> -> @+ok: {Plain(c, us) == True{} : Bool} -> Runs(p, c, ws, s, fs, xs)) -> Runs(1n+p, Nt.Ins.jump{f, es}, ls, s, fs, xs):
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(State.oks(s, xs), es, ls), Nt.State.exps(s, es, ls), exps(s, es, ls, xs)) : Like(Nt.Res.words(_, ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, State.oks(s, xs), fs))), Nt.Ins.run(1n+p, Nt.Ins.jump{f, es}, ls, s, fs), xs)
  words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, State.oks(s, xs), fs)), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), xs,
    +ws => code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, State.oks(s, xs), fs), b => Nt.Ins.run(p, b, ws, s, fs), us, xs, in, +b => +ok => k(b)(ws)(ok)))

# LEMMA
def run(n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +us: List<&2, Nat>, +xs: List<&2, Bool>, +linked: Entries(us, us, fs), +ok: {Plain(c, us) == True{} : Bool}) -> Runs(n, c, ls, s, fs, xs):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      let.of(0n, e, d, ls, s, fs, xs, +ls2 => +s2 => run(0n, d, ls2, s2, fs, us, xs, linked, ok))
    case 0n Nt.Ins.if{+o, +x, +y, +h, +m}:
      if.of(0n, o, x, y, h, m, ls, s, fs, xs, run(0n, h, ls, s, fs, us, xs, linked, K.and.l(Plain(h, us), Plain(m, us), ok)), run(0n, m, ls, s, fs, us, xs, linked, K.and.r(Plain(h, us), Plain(m, us), ok)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      store.of(0n, a, i, e, d, ls, s, fs, xs, +ls2 => +s2 => run(0n, d, ls2, s2, fs, us, xs, linked, ok))
    case 0n Nt.Ins.set{+i, +e, +d}:
      set.of(0n, i, e, d, ls, s, fs, xs, +ls2 => +s2 => run(0n, d, ls2, s2, fs, us, xs, linked, ok))
    case 0n Nt.Ins.ret{+e}:
      ret.of(0n, e, ls, s, fs, xs)
    case 0n Nt.Ins.trap{}:
      {==}
    case 0n Nt.Ins.cell{+t, +es, +d}:
      K.ff(Runs(0n, Nt.Ins.cell{t, es, d}, ls, s, fs, xs), ok)
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      K.ff(Runs(0n, Nt.Ins.put{a, x, e, d}, ls, s, fs, xs), ok)
    case 0n Nt.Ins.grow{+e, +d}:
      K.ff(Runs(0n, Nt.Ins.grow{e, d}, ls, s, fs, xs), ok)
    case 0n Nt.Ins.flat_get{+e, +d}:
      K.ff(Runs(0n, Nt.Ins.flat_get{e, d}, ls, s, fs, xs), ok)
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      K.ff(Runs(0n, Nt.Ins.flat_set{a, e, d}, ls, s, fs, xs), ok)
    case 0n Nt.Ins.flat_grow{+e, +d}:
      K.ff(Runs(0n, Nt.Ins.flat_grow{e, d}, ls, s, fs, xs), ok)
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      K.ff(Runs(0n, Nt.Ins.fix{o, x, y, a, f, es, d}, ls, s, fs, xs), ok)
    case 0n Nt.Ins.goto{+i, +es}:
      K.ff(Runs(0n, Nt.Ins.goto{i, es}, ls, s, fs, xs), ok)
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      let.of(1n+p, e, d, ls, s, fs, xs, +ls2 => +s2 => run(1n+p, d, ls2, s2, fs, us, xs, linked, ok))
    case 1n+(+p) Nt.Ins.if{+o, +x, +y, +h, +m}:
      if.of(1n+p, o, x, y, h, m, ls, s, fs, xs, run(1n+p, h, ls, s, fs, us, xs, linked, K.and.l(Plain(h, us), Plain(m, us), ok)), run(1n+p, m, ls, s, fs, us, xs, linked, K.and.r(Plain(h, us), Plain(m, us), ok)))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      store.of(1n+p, a, i, e, d, ls, s, fs, xs, +ls2 => +s2 => run(1n+p, d, ls2, s2, fs, us, xs, linked, ok))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      set.of(1n+p, i, e, d, ls, s, fs, xs, +ls2 => +s2 => run(1n+p, d, ls2, s2, fs, us, xs, linked, ok))
    case 1n+(+p) Nt.Ins.ret{+e}:
      ret.of(1n+p, e, ls, s, fs, xs)
    case 1n+(+p) Nt.Ins.trap{}:
      {==}
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      K.ff(Runs(1n+p, Nt.Ins.cell{t, es, d}, ls, s, fs, xs), ok)
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      K.ff(Runs(1n+p, Nt.Ins.put{a, x, e, d}, ls, s, fs, xs), ok)
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      K.ff(Runs(1n+p, Nt.Ins.grow{e, d}, ls, s, fs, xs), ok)
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      K.ff(Runs(1n+p, Nt.Ins.flat_get{e, d}, ls, s, fs, xs), ok)
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      K.ff(Runs(1n+p, Nt.Ins.flat_set{a, e, d}, ls, s, fs, xs), ok)
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      K.ff(Runs(1n+p, Nt.Ins.flat_grow{e, d}, ls, s, fs, xs), ok)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      K.ff(Runs(1n+p, Nt.Ins.fix{o, x, y, a, f, es, d}, ls, s, fs, xs), ok)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      K.ff(Runs(1n+p, Nt.Ins.goto{i, es}, ls, s, fs, xs), ok)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      call.of(p, f, es, d, ls, s, fs, us, xs, entry(us, f, us, fs, linked, K.and.l(Lr.Nats.has(us, f), Plain(d, us), ok)), +c2 => +ws => +ok2 => run(p, c2, ws, s, fs, us, xs, linked, ok2), +ls2 => +s2 => run(1n+p, d, ls2, s2, fs, us, xs, linked, K.and.r(Lr.Nats.has(us, f), Plain(d, us), ok)))
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      jump.of(p, f, es, ls, s, fs, us, xs, of.rt(f, us, fs, linked, ok), +c2 => +ws => +ok2 => run(p, c2, ws, s, fs, us, xs, linked, ok2))

# The functions of a mark
# -----------------------

def Five() -> List<&2, Nat>:
  [9n, 10n, 103n, 11n, 12n]

def At(+fs: List<&2, Nt.Fun>, +u: Nat, +f: Nt.Fun) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{f} : Maybe<&2, Nt.Fun>}

def entry.of(+u: Nat, +fs: List<&2, Nt.Fun>, +f: Nt.Fun, e: At(fs, u, f), h: {Plain.fun(Some{f}, Five()) == True{} : Bool}) -> Entry(u, Five(), fs):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{f}, e) : {Plain.fun(_, Five()) == True{} : Bool}
  h

# LEMMA
def five(+fs: List<&2, Nt.Fun>, a: At(fs, 9n, Rt.Fun.copy()), b: At(fs, 10n, Rt.Fun.move()), c: At(fs, 103n, Rt.Fun.follow()), d: At(fs, 11n, Rt.Fun.scan()), e: At(fs, 12n, Nt.Fun{Nt.Fn.rt{12n}, 2n, Rl.Slide.code()})) -> Entries(Five(), Five(), fs):
  (entry.of(9n, fs, Rt.Fun.copy(), a, {==}), (entry.of(10n, fs, Rt.Fun.move(), b, {==}), (entry.of(103n, fs, Rt.Fun.follow(), c, {==}), (entry.of(11n, fs, Rt.Fun.scan(), d, {==}), (entry.of(12n, fs, Nt.Fun{Nt.Fn.rt{12n}, 2n, Rl.Slide.code()}, e, {==}), Unit{})))))
