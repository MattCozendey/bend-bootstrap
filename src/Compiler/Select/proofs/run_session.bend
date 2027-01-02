# selection: a session, one turn after the other
# ===============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./source.bend as So
import ./spec.bend as Sp
import ./sim_spec.bend as Ss
import ./run_goes.bend as Rg
import ./run_open.bend as Op
import ./run_input.bend as Ri
import ./run_turn.bend as Tu
import ./run_turns.bend as Ts
import ./run_answers.bend as An
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/arith.bend as A
import ./run_flow.bend as Run
import ../../../Shared/proofs/lin.bend as Lin
import ./sim_round.bend as Sim
import ./run_calls.bend as Run2
import ./run_says.bend as Run3
import ./sim_makes.bend as Sim2

# the turns after a request, for any program
def words.turn(rest: List<&2, List<&2, Word(8n)>>, +j: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, k2: Fl.Val, r: List<&2, Word(8n)>) -> Nat:
  Fs.Flow.turns.words(rest, Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), Some{k2}, r), 1n+j, Ss.bs.Fix2(y, q, max, st, ps))

def turns.turn(rest: List<&2, List<&2, Word(8n)>>, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, r: List<&2, Word(8n)>, h2: Ss.Here) -> Nt.End:
  Nt.Program.turns(rest, Nt.Program.turn(n, So.program.of(y, st, ps), r, Ss.Here.state(h2)), n, So.program.of(y, st, ps))

def turns.ask(+rest: List<&2, List<&2, Word(8n)>>, +r: List<&2, Word(8n)>, +q0: List<&2, Word(8n)>, +s: Nt.State, +n: Nat, +p: Nt.Program) -> {Nt.Program.turns(Con{r, rest}, Nt.Turn.ask{q0, s}, n, p) == Nt.End.after(q0, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, s), n, p)) : Nt.End}:
  {==}

def nil.turn(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +u: Nt.Turn, h: Tu.Turn.says(Ss.Fix.none(y, max, st, ps), f, i, u)) -> An.Says(Ss.bs.Fix(y, max, st, ps), Nil{}, f, i, Nt.Program.turns(Nil{}, u, n, So.program.of(y, st, ps))):
  match h:
    case Inl{Tuple{+m, w}}:
      Inl{(m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.bs.Fix(y, max, st, ps), f, i), Fs.Turn.wrong{}, w) : {Fs.Flow.turns(Nil{}, _, m, Ss.bs.Fix(y, max, st, ps)) == Nt.End.wrong{} : Nt.End}; {==}))}
    case Inr{Inl{g}}:
      Inr{Inl{(%Equal.sym(Nt.Turn, u, Nt.Turn.more{}, g) : {Nt.Program.turns(Nil{}, _, n, So.program.of(y, st, ps)) == Nt.End.more{} : Nt.End}; {==})}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{(%Equal.sym(Nt.Turn, u, Nt.Turn.memory{}, g) : {Nt.Program.turns(Nil{}, _, n, So.program.of(y, st, ps)) == Nt.End.memory{} : Nt.End}; {==})}}}
    case Inr{Inr{Inr{Tuple{+m, g}}}}:
      -t5 = So.program.of(y, st, ps)
      +t1 = Ss.bs.Fix(y, max, st, ps)
      +t4 = Fs.Flow.turn(m, t1, f, i)
      -t3 = An.Says(t1, Nil{}, f, i, Nt.Program.turns(Nil{}, u, n, t5))
      {\{Fs.Turn.halt: +out => a2 => g2 => (%Equal.sym(Nt.Turn, u, Nt.Turn.halt{out}, g2) : An.Says(t1, Nil{}, f, i, Nt.Program.turns(Nil{}, _, n, t5)); Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, t4, Fs.Turn.halt{out}, a2) : {Fs.Flow.turns(Nil{}, _, m, t1) == Nt.End.halt{Nil{}, out} : Nt.End}; {==}), {==}))}}}); \{Fs.Turn.ask: +q0 => k => a2 => \{Tuple: h2 => \{Tuple: g2 => _ => (%Equal.sym(Nt.Turn, u, Nt.Turn.ask{q0, Ss.Here.state(h2)}, g2) : An.Says(t1, Nil{}, f, i, Nt.Program.turns(Nil{}, _, n, t5)); Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, t4, Fs.Turn.ask{q0, k}, a2) : {Fs.Flow.turns(Nil{}, _, m, t1) == Nt.End.yield{[q0]} : Nt.End}; {==}), {==}))}}}); \{}}; \{}}; \{Fs.Turn.none: +a2 => \{Inl: g2 => (%Equal.sym(Nt.Turn, u, Nt.Turn.none{}, g2) : An.Says(t1, Nil{}, f, i, Nt.Program.turns(Nil{}, _, n, t5)); Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, t4, Fs.Turn.none{}, a2) : {Fs.Flow.turns(Nil{}, _, m, t1) == Nt.End.none{} : Nt.End}; {==}), {==}))}}}); \{Inr: g2 => (%Equal.sym(Nt.Turn, u, Nt.Turn.trap{}, g2) : An.Says(t1, Nil{}, f, i, Nt.Program.turns(Nil{}, _, n, t5)); Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, t4, Fs.Turn.none{}, a2) : {Fs.Flow.turns(Nil{}, _, m, t1) == Nt.End.none{} : Nt.End}; {==}), {==}))}}}); \{}}}; \{Fs.Turn.wrong: a2 => no => Empty.absurd(t3, no); \{Fs.Turn.more: a2 => no => Empty.absurd(t3, no); \{}}}}}} : @t2: Fs.Turn -> @+a2: {t4 == t2 : Fs.Turn} -> @h3: Tu.Turn.is(Ss.Fix.none(y, max, st, ps), t2, u) -> t3}(t4, {==}, g)

def con.turn(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +u: Nt.Turn, h: Tu.Turn.says(Ss.Fix.none(y, max, st, ps), f, i, u), ih: @+k: Fl.Val -> @+h2: Ss.Here -> Ri.Ready(Ss.Fix.none(y, max, st, ps), h2, Some{k}) -> An.Says(Ss.bs.Fix(y, max, st, ps), rest, Some{k}, r, turns.turn(rest, n, y, st, ps, r, h2))) -> An.Says(Ss.bs.Fix(y, max, st, ps), Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, u, n, So.program.of(y, st, ps))):
  match h:
    case Inl{Tuple{+m, w}}:
      Inl{(m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.bs.Fix(y, max, st, ps), f, i), Fs.Turn.wrong{}, w) : {Fs.Flow.turns(Con{r, rest}, _, m, Ss.bs.Fix(y, max, st, ps)) == Nt.End.wrong{} : Nt.End}; {==}))}
    case Inr{Inl{g}}:
      Inr{Inl{(%Equal.sym(Nt.Turn, u, Nt.Turn.more{}, g) : {Nt.Program.turns(Con{r, rest}, _, n, So.program.of(y, st, ps)) == Nt.End.more{} : Nt.End}; {==})}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{(%Equal.sym(Nt.Turn, u, Nt.Turn.memory{}, g) : {Nt.Program.turns(Con{r, rest}, _, n, So.program.of(y, st, ps)) == Nt.End.memory{} : Nt.End}; {==})}}}
    case Inr{Inr{Inr{Tuple{+m, g}}}}:
      +t4 = So.program.of(y, st, ps)
      +t1 = Ss.bs.Fix(y, max, st, ps)
      +t5 = Fs.Flow.turn(m, t1, f, i)
      -t3 = An.Says(t1, Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, u, n, t4))
      {\{Fs.Turn.halt: +out => a2 => g2 => (%Equal.sym(Nt.Turn, u, Nt.Turn.halt{out}, g2) : An.Says(t1, Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, _, n, t4)); Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, t5, Fs.Turn.halt{out}, a2) : {Fs.Flow.turns(Con{r, rest}, _, m, t1) == Nt.End.halt{Nil{}, out} : Nt.End}; {==}), {==}))}}}); \{Fs.Turn.ask: +q0 => +k2 => a2 => \{Tuple: +h22 => \{Tuple: g2 => ready => (%Equal.sym(Nt.Turn, u, Nt.Turn.ask{q0, Ss.Here.state(h22)}, g2) : An.Says(t1, Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, _, n, t4)); %Equal.sym(Nt.End, Nt.Program.turns(Con{r, rest}, Nt.Turn.ask{q0, Ss.Here.state(h22)}, n, t4), Nt.End.after(q0, turns.turn(rest, n, y, st, ps, r, h22)), turns.ask(rest, r, q0, Ss.Here.state(h22), n, t4)) : An.Says(t1, Con{r, rest}, f, i, _); An.says.after(t1, r, rest, f, i, q0, k2, m, a2, turns.turn(rest, n, y, st, ps, r, h22), ih(k2, h22, ready))); \{}}; \{}}; \{Fs.Turn.none: +a2 => \{Inl: g2 => (%Equal.sym(Nt.Turn, u, Nt.Turn.none{}, g2) : An.Says(t1, Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, _, n, t4)); Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, t5, Fs.Turn.none{}, a2) : {Fs.Flow.turns(Con{r, rest}, _, m, t1) == Nt.End.none{} : Nt.End}; {==}), {==}))}}}); \{Inr: g2 => (%Equal.sym(Nt.Turn, u, Nt.Turn.trap{}, g2) : An.Says(t1, Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, _, n, t4)); Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, t5, Fs.Turn.none{}, a2) : {Fs.Flow.turns(Con{r, rest}, _, m, t1) == Nt.End.none{} : Nt.End}; {==}), {==}))}}}); \{}}}; \{Fs.Turn.wrong: a2 => no => Empty.absurd(t3, no); \{Fs.Turn.more: a2 => no => Empty.absurd(t3, no); \{}}}}}} : @t2: Fs.Turn -> @+a2: {t5 == t2 : Fs.Turn} -> @h3: Tu.Turn.is(Ss.Fix.none(y, max, st, ps), t2, u) -> t3}(t5, {==}, g)

# LAW: what a session of the low language says, Flow says too with some number of steps
def says(rs: List<&2, List<&2, Word(8n)>>, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix.none(y, max, st, ps)), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +h: Ss.Here, ready: Ri.Ready(Ss.Fix.none(y, max, st, ps), h, f)) -> An.Says(Ss.bs.Fix(y, max, st, ps), rs, f, i, turns.turn(rs, n, y, st, ps, i, h)):
  match rs:
    case Nil{}:
      nil.turn(y, max, st, ps, n, f, i, Nt.Program.turn(n, So.program.of(y, st, ps), i, Ss.Here.state(h)), Ts.says(y, max, st, ps, fine, n, f, i, h, ready))
    case Con{+r, +rest}:
      con.turn(y, max, st, ps, n, f, i, r, rest, Nt.Program.turn(n, So.program.of(y, st, ps), i, Ss.Here.state(h)), Ts.says(y, max, st, ps, fine, n, f, i, h, ready), k => h2 => ready2 => says(rest, y, max, st, ps, fine, n, Some{k}, r, h2, ready2))

def nil2.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +w: Nat, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +u: Nt.Turn, h: Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(1n+j, Ss.bs.Fix2(y, q, max, st, ps), Fl.Step.next{Fs.Turn.start(f, i)}), u), +wr: Gc.Le(Fs.Flow.turns.words(Nil{}, Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), 1n+j, Ss.bs.Fix2(y, q, max, st, ps)), w), +said: K.Yes(Sp.End.is_said(Fs.Flow.turns(Nil{}, Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), 1n+j, Ss.bs.Fix2(y, q, max, st, ps))))) -> An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), 1n+j, Ss.bs.Fix2(y, q, max, st, ps)), Nt.Program.turns(Nil{}, u, n, So.program.of(y, st, ps)), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), Ss.Fix{y, q, max, st, ps}, 1n+j))):
  match h:
    case Inl{Tuple{g, lt}}:
      +t3 = Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i)
      +t1: Ss.Fix = Ss.Fix{y, q, max, st, ps}
      Inl{((%Equal.sym(Nt.Turn, u, Nt.Turn.more{}, g) : {Nt.Program.turns(Nil{}, _, n, So.program.of(y, st, ps)) == Nt.End.more{} : Nt.End}; {==}), K.lt.le.lt(n, An.Turn.bound(t1, f, i, 1n+j), Nat.add(An.Turn.bound(t1, f, i, 1n+j), An.Turns.bound(Nil{}, t3, t1, 1n+j)), lt, K.le.add(An.Turn.bound(t1, f, i, 1n+j), An.Turns.bound(Nil{}, t3, t1, 1n+j))))}
    case Inr{Inl{Tuple{g, none}}}:
      Inr{Inl{((%Equal.sym(Nt.Turn, u, Nt.Turn.memory{}, g) : {Nt.Program.turns(Nil{}, _, n, So.program.of(y, st, ps)) == Nt.End.memory{} : Nt.End}; {==}), none)}}
    case Inr{Inr{g}}:
      -t6 = So.program.of(y, st, ps)
      -t8 = Nt.Program.turns(Nil{}, u, n, t6)
      +t5 = Ss.bs.Fix2(y, q, max, st, ps)
      -t9 = Fs.Flow.turns(Nil{}, Fs.Turn.none{}, 1n+j, t5)
      -t4: Ss.Fix = Ss.Fix{y, q, max, st, ps}
      -t7 = Nat.add(An.Turn.bound(t4, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.none{}, t4, 1n+j))
      {\{Fs.Turn.halt: +out => g2 => wr2 => said2 => (%Equal.sym(Nt.Turn, u, Nt.Turn.halt{out}, g2) : An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Turn.halt{out}, 1n+j, t5), Nt.Program.turns(Nil{}, _, n, t6), n, Nat.add(An.Turn.bound(t4, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.halt{out}, t4, 1n+j))); Inr{Inr{{==}}}); \{Fs.Turn.ask: +q0 => +w2141 => \{Tuple: h2 => \{Tuple: g2 => _ => wr2 => said2 => (%Equal.sym(Nt.Turn, u, Nt.Turn.ask{q0, Ss.Here.state(h2)}, g2) : An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Turn.ask{q0, w2141}, 1n+j, t5), Nt.Program.turns(Nil{}, _, n, t6), n, Nat.add(An.Turn.bound(t4, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.ask{q0, w2141}, t4, 1n+j))); Inr{Inr{{==}}}); \{}}; \{}}; \{Fs.Turn.none: \{Inl: g2 => wr2 => said2 => (%Equal.sym(Nt.Turn, u, Nt.Turn.none{}, g2) : An.Goes(q, t9, Nt.Program.turns(Nil{}, _, n, t6), n, t7); Inr{Inr{{==}}}); \{Inr: g2 => wr2 => said2 => (%Equal.sym(Nt.Turn, u, Nt.Turn.trap{}, g2) : An.Goes(q, t9, Nt.Program.turns(Nil{}, _, n, t6), n, t7); Inr{Inr{{==}}}); \{}}}; \{Fs.Turn.wrong: no => wr2 => said2 => Empty.absurd(An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Turn.wrong{}, 1n+j, t5), t8, n, Nat.add(An.Turn.bound(t4, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.wrong{}, t4, 1n+j))), no); \{Fs.Turn.more: no => wr2 => said2 => Empty.absurd(An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Turn.more{}, 1n+j, t5), t8, n, Nat.add(An.Turn.bound(t4, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.more{}, t4, 1n+j))), no); \{}}}}}} : @t2: Fs.Turn -> @h3: Tu.Turn.is(t4, t2, u) -> @+wr2: Gc.Le(Fs.Flow.turns.words(Nil{}, t2, 1n+j, t5), w) -> @+said2: K.Yes(Sp.End.is_said(Fs.Flow.turns(Nil{}, t2, 1n+j, t5))) -> An.Goes(q, Fs.Flow.turns(Nil{}, t2, 1n+j, t5), t8, n, Nat.add(An.Turn.bound(t4, f, i, 1n+j), An.Turns.bound(Nil{}, t2, t4, 1n+j)))}(Fs.Flow.turn(1n+j, t5, f, i), g, wr, said)

def flow.ask(+rest: List<&2, List<&2, Word(8n)>>, +r: List<&2, Word(8n)>, +q0: List<&2, Word(8n)>, +k: Fl.Val, +m: Nat, +bs: List<&2, Fl.Block>) -> {Fs.Flow.turns(Con{r, rest}, Fs.Turn.ask{q0, k}, m, bs) == Nt.End.after(q0, Fs.Flow.turns(rest, Fs.Flow.turn(m, bs, Some{k}, r), m, bs)) : Nt.End}:
  {==}

# a turn of a run that says something says something
def turn.said(rs: List<&2, List<&2, Word(8n)>>, t: Fs.Turn, +n: Nat, +bs: List<&2, Fl.Block>, h: K.Yes(Sp.End.is_said(Fs.Flow.turns(rs, t, n, bs)))) -> K.Yes(Tu.Turn.is_said(t)):
  match rs t:
    case _ Fs.Turn.halt{_}:
      {==}
    case _ Fs.Turn.ask{_, _}:
      {==}
    case _ Fs.Turn.none{}:
      {==}
    case Nil{} Fs.Turn.wrong{}:
      h
    case Con{_, _} Fs.Turn.wrong{}:
      h
    case _ Fs.Turn.more{}:
      h
def turn.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +rs: List<&2, List<&2, Word(8n)>>, +h: Ss.Here, +ready: Ri.Ready(Ss.Fix{y, q, max, st, ps}, h, f), known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), w), +said: K.Yes(Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), 1n+j, Ss.bs.Fix2(y, q, max, st, ps))))) ->
  Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(1n+j, Ss.bs.Fix2(y, q, max, st, ps), Fl.Step.next{Fs.Turn.start(f, i)}), Nt.Program.turn(n, So.program.of(y, st, ps), i, Ss.Here.state(h))):
  +t7 = Fs.Turn.start(f, i)
  +t4 = Nt.Program.turn(n, So.program.of(y, st, ps), i, Ss.Here.state(h))
  +t2: Ss.Fix = Ss.Fix{y, q, max, st, ps}
  +t1 = Ss.bs.Fix2(y, q, max, st, ps)
  +t3 = Fl.State.step(t1, t7)
  +t6 = Fl.State.run(j, t1, t3)
  {\{Inl: \{Tuple: g => lt => Inl{(g, K.lt.le.lt(n, Ri.Open.steps(Ss.Fix.max(t2), i), Tu.Bound(t2, i, 1n+j, t6), lt, K.le.trans(Ri.Open.steps(Ss.Fix.max(t2), i), 1n+Ri.Open.steps(Ss.Fix.max(t2), i), Tu.Bound(t2, i, 1n+j, t6), K.le.succ(Ri.Open.steps(Ss.Fix.max(t2), i), Ri.Open.steps(Ss.Fix.max(t2), i), K.le.refl(Ri.Open.steps(Ss.Fix.max(t2), i))), Tu.bound.open(t2, i, 1n+j, t6))))}; \{}}; \{Inr: \{Inl: w1946 => Inr{Inl{w1946}}; \{Inr: \{Tuple: +p => \{Tuple: +r => \{Tuple: e => \{Tuple: +le => op => (%Equal.sym(Nt.Turn, t4, Ri.Status(r), e) : Tu.Turn.at(t2, i, 1n+j, n, t6, _); {\{Inl: \{Tuple: e3 => g3 => (%Equal.sym(Fl.Step, t3, Fl.Step.stuck{}, e3) : Tu.Turn.at(t2, i, 1n+j, n, Fl.State.run(j, t1, _), Ri.Status(r)); %Equal.sym(Fl.Step, Fl.State.run(j, t1, Fl.Step.stuck{}), Fl.Step.stuck{}, Run.run.end(j, t1, Fl.Step.stuck{}, {==})) : Tu.Turn.at(t2, i, 1n+j, n, _, Ri.Status(r)); Inr{Inr{Tu.stuck(t2, r, Inl{g3})}}); \{}}; \{Inr: \{Tuple: +c => (+t5 = Fl.State.run(j, t1, Ss.Call.step(t1, c)); \{Tuple: +e3 => \{Tuple: wd => mk => (%Equal.sym(Fl.Step, t3, Ss.Call.step(t1, c), e3) : Tu.Turn.at(t2, i, 1n+j, n, Fl.State.run(j, t1, _), Ri.Status(r)); {\{Inl: \{Tuple: p0 => g2 => Inl{(Equal.cong(Nt.Res, Nt.Turn, z => Ri.Status(z), r, Nt.Res.more{}, g2), K.le.lt(n, Tu.Bound(t2, i, 1n+j, t5), K.le.trans(1n+n, 1n+Ri.Open.steps(Ss.Fix.max(t2), i), Tu.Bound(t2, i, 1n+j, t5), (%K.add.zero(Ri.Open.steps(Ss.Fix.max(t2), i)) : Gc.Le(n, _); (%p0 : Gc.Le(n, Nat.add(Ri.Open.steps(max, i), _)); le)), Tu.bound.open(t2, i, 1n+j, t5))))}; \{}}; \{Inr: \{Tuple: +k => \{Tuple: pk => is2 => Tu.call.at(t2, i, j, n, k, Rg.Need(c, j), t5, r, (%pk : Gc.Le(n, Nat.add(Ri.Open.steps(max, i), _)); le), Lin.le([Sim.Call.rank(c), j], [Lin.F{Lin.V{0n}, Lin.C{2n}}], Lin.P{Lin.V{0n}, Lin.P{Lin.V{1n}, Lin.P{Lin.V{1n}, Lin.V{1n}}}}, Lin.P{Lin.C{2n}, Lin.P{Lin.V{1n}, Lin.P{Lin.V{1n}, Lin.V{1n}}}}, (Rg.rank.two(c), {==})), {\{Tuple: +o => \{Tuple: +ws2 => \{Tuple: +h2 => \{Tuple: e2 => \{Tuple: \{Tuple: names => suits => \{Tuple: live => \{Tuple: all => good2 => (%Equal.sym(Nt.Res, r, Ss.Go.run(k, o, ws2, Ss.Here.state(h2), Ss.fs.Fix(y, q, max, st, ps)), e2) : Rg.Goes(t2, t5, k, Rg.Need(c, j), _); Run2.goes(Rg.Need(c, j), t2, fine, w, lim, c, j, good2, h2, live, ws2, all, o, names, suits, k, (%e3 : K.Yes(Run3.Over.is(Fl.State.run(j, t1, _))); Tu.over.of(t6, turn.said(rs, Fs.Flow.turn(1n+j, t1, f, i), 1n+j, t1, said))), (%e3 : Gc.Le(Fs.Run.words(j, t1, _), w); K.le.trans(Fs.Run.words(j, t1, t3), Fs.Turn.words(1n+j, t1, f, i), w, A.max.r(Fs.State.words(t7), Fs.Run.words(j, t1, t3)), ww)), Rg.few.next(w, c, Fs.State.words(t7), wd, K.le.trans(Fs.State.words(t7), Fs.Turn.words(1n+j, t1, f, i), w, A.max.l(Fs.State.words(t7), Fs.Run.words(j, t1, t3)), ww)), K.le.refl(Rg.Need(c, j)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @mk2: Ss.Is.call(t2, c, k, r) -> Rg.Goes(t2, t5, k, Rg.Need(c, j), r)}(is2)); \{}}; \{}}; \{}}} : @mk3: Sim2.Makes(t2, p, c, r) -> Tu.Turn.at(t2, i, 1n+j, n, t5, Ri.Status(r))}(mk)); \{}}; \{}}); \{}}; \{}}} : @op2: Op.Opens(t2, f, i, p, r) -> Tu.Turn.at(t2, i, 1n+j, n, t6, Ri.Status(r))}(op)); \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @h3: Ri.TurnOpens(t2, f, i, n, t4) -> Tu.Turn.at(t2, i, 1n+j, n, t6, t4)}(Ri.opens(y, q, max, st, ps, fine, n, f, i, h, ready, An.known.input(q, w, f, i, rs, known, An.next.words(f, t1, i, j, w, {\{Tuple: _ => \{Tuple: _ => good => good; \{}}; \{}} : @a2: Ri.Ready(t2, h, f) -> K.Yes(Op.Next.is_good(f))}(ready), ww))))

# LAW: when Flow says something within 1 + j steps for each turn, the session of the low
# language says the same, once it has steps enough; or it ends for want of memory, when nothing
# is known of it
def goes(rs: List<&2, List<&2, Word(8n)>>, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +h: Ss.Here, +ready: Ri.Ready(Ss.Fix{y, q, max, st, ps}, h, f), +known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), 1n+j, Ss.bs.Fix2(y, q, max, st, ps)), w), +said: K.Yes(Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), 1n+j, Ss.bs.Fix2(y, q, max, st, ps))))) -> An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), 1n+j, Ss.bs.Fix2(y, q, max, st, ps)), turns.turn(rs, n, y, st, ps, i, h), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.bs.Fix2(y, q, max, st, ps), f, i), Ss.Fix{y, q, max, st, ps}, 1n+j))):
  match rs:
    case Nil{}:
      nil2.goes(y, q, max, st, ps, w, n, f, i, j, Nt.Program.turn(n, So.program.of(y, st, ps), i, Ss.Here.state(h)), turn.at(y, q, max, st, ps, fine, w, lim, n, f, i, j, rs, h, ready, known, ww, said), wr, said)
    case Con{+r, +rest}:
      +t5 = So.program.of(y, st, ps)
      -t4 = Nt.Program.turn(n, t5, i, Ss.Here.state(h))
      -t8 = Nt.Program.turns(Con{r, rest}, t4, n, t5)
      +t3: Ss.Fix = Ss.Fix{y, q, max, st, ps}
      -t12 = Nat.add(An.Turn.bound(t3, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.none{}, t3, 1n+j))
      +t1 = Ss.bs.Fix2(y, q, max, st, ps)
      -t15 = Fs.Flow.turns(Con{r, rest}, Fs.Turn.none{}, 1n+j, t1)
      +t11 = Fs.Flow.turn(1n+j, t1, f, i)
      {\{Inl: \{Tuple: g => lt => Inl{((%Equal.sym(Nt.Turn, t4, Nt.Turn.more{}, g) : {Nt.Program.turns(Con{r, rest}, _, n, t5) == Nt.End.more{} : Nt.End}; {==}), K.lt.le.lt(n, An.Turn.bound(t3, f, i, 1n+j), Nat.add(An.Turn.bound(t3, f, i, 1n+j), An.Turns.bound(Con{r, rest}, t11, t3, 1n+j)), lt, K.le.add(An.Turn.bound(t3, f, i, 1n+j), An.Turns.bound(Con{r, rest}, t11, t3, 1n+j))))}; \{}}; \{Inr: \{Inl: \{Tuple: g => none => Inr{Inl{((%Equal.sym(Nt.Turn, t4, Nt.Turn.memory{}, g) : {Nt.Program.turns(Con{r, rest}, _, n, t5) == Nt.End.memory{} : Nt.End}; {==}), none)}}; \{}}; \{Inr: g => {\{Fs.Turn.halt: +out => g2 => wr22 => said22 => (%Equal.sym(Nt.Turn, t4, Nt.Turn.halt{out}, g2) : An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Turn.halt{out}, 1n+j, t1), Nt.Program.turns(Con{r, rest}, _, n, t5), n, Nat.add(An.Turn.bound(t3, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.halt{out}, t3, 1n+j))); Inr{Inr{{==}}}); \{Fs.Turn.ask: +q0 => +k2 => (-t14: Fs.Turn = Fs.Turn.ask{q0, k2}; (+t13 = Fs.Flow.turn(1n+j, t1, Some{k2}, r); (-t9 = Fs.Flow.turns(Con{r, rest}, t14, 1n+j, t1); (+t7 = Fs.Flow.turns(rest, t13, 1n+j, t1); (-t6 = Nat.add(An.Turn.bound(t3, f, i, 1n+j), An.Turns.bound(Con{r, rest}, t14, t3, 1n+j)); \{Tuple: +h22 => (-t10 = Nt.End.after(q0, turns.turn(rest, n, y, st, ps, r, h22)); \{Tuple: g2 => ready3 => +wr22 => said22 => (%Equal.sym(Nt.Turn, t4, Nt.Turn.ask{q0, Ss.Here.state(h22)}, g2) : An.Goes(q, t9, Nt.Program.turns(Con{r, rest}, _, n, t5), n, t6); %Equal.sym(Nt.End, Nt.Program.turns(Con{r, rest}, Nt.Turn.ask{q0, Ss.Here.state(h22)}, n, t5), t10, turns.ask(rest, r, q0, Ss.Here.state(h22), n, t5)) : An.Goes(q, t9, _, n, t6); %Equal.sym(Nt.End, t9, Nt.End.after(q0, t7), flow.ask(rest, r, q0, k2, 1n+j, t1)) : An.Goes(q, _, t10, n, t6); %Equal.sym(Nat, An.Turns.bound(Con{r, rest}, t14, t3, 1n+j), Nat.add(An.Turn.bound(t3, Some{k2}, r, 1n+j), An.Turns.bound(rest, t13, t3, 1n+j)), {==}) : An.Goes(q, Nt.End.after(q0, t7), t10, n, Nat.add(An.Turn.bound(t3, f, i, 1n+j), _)); An.goes.after(q, q0, t7, turns.turn(rest, n, y, st, ps, r, h22), n, An.Turn.bound(t3, f, i, 1n+j), Nat.add(An.Turn.bound(t3, Some{k2}, r, 1n+j), An.Turns.bound(rest, t13, t3, 1n+j)), goes(rest, y, q, max, st, ps, fine, w, lim, n, Some{k2}, r, j, h22, ready3, An.known.rest(q, w, i, rs, known), K.le.trans(Fs.Turn.words(1n+j, t1, Some{k2}, r), Nat.max(Fs.Turn.words(1n+j, t1, Some{k2}, r), words.turn(rest, j, y, q, max, st, ps, k2, r)), w, A.max.l(Fs.Turn.words(1n+j, t1, Some{k2}, r), words.turn(rest, j, y, q, max, st, ps, k2, r)), (%{{==} : {Fs.Flow.turns.words(Con{r, rest}, t14, 1n+j, t1) == Nat.max(Fs.Turn.words(1n+j, t1, Some{k2}, r), words.turn(rest, j, y, q, max, st, ps, k2, r)) : Nat}} : Gc.Le(_, w); wr22)), K.le.trans(words.turn(rest, j, y, q, max, st, ps, k2, r), Nat.max(Fs.Turn.words(1n+j, t1, Some{k2}, r), words.turn(rest, j, y, q, max, st, ps, k2, r)), w, A.max.r(Fs.Turn.words(1n+j, t1, Some{k2}, r), words.turn(rest, j, y, q, max, st, ps, k2, r)), (%{{==} : {Fs.Flow.turns.words(Con{r, rest}, t14, 1n+j, t1) == Nat.max(Fs.Turn.words(1n+j, t1, Some{k2}, r), words.turn(rest, j, y, q, max, st, ps, k2, r)) : Nat}} : Gc.Le(_, w); wr22)), (%An.after.is(q0, t7) : K.Yes(_); (%flow.ask(rest, r, q0, k2, 1n+j, t1) : K.Yes(Sp.End.is_said(_)); said22))))); \{}}); \{}}))))); \{Fs.Turn.none: \{Inl: g2 => wr22 => said22 => (%Equal.sym(Nt.Turn, t4, Nt.Turn.none{}, g2) : An.Goes(q, t15, Nt.Program.turns(Con{r, rest}, _, n, t5), n, t12); Inr{Inr{{==}}}); \{Inr: g2 => wr22 => said22 => (%Equal.sym(Nt.Turn, t4, Nt.Turn.trap{}, g2) : An.Goes(q, t15, Nt.Program.turns(Con{r, rest}, _, n, t5), n, t12); Inr{Inr{{==}}}); \{}}}; \{Fs.Turn.wrong: no => wr22 => said22 => Empty.absurd(An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Turn.wrong{}, 1n+j, t1), t8, n, Nat.add(An.Turn.bound(t3, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.wrong{}, t3, 1n+j))), no); \{Fs.Turn.more: no => wr22 => said22 => Empty.absurd(An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Turn.more{}, 1n+j, t1), t8, n, Nat.add(An.Turn.bound(t3, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.more{}, t3, 1n+j))), no); \{}}}}}} : @t2: Fs.Turn -> @h3: Tu.Turn.is(t3, t2, t4) -> @+wr22: Gc.Le(Fs.Flow.turns.words(Con{r, rest}, t2, 1n+j, t1), w) -> @+said22: K.Yes(Sp.End.is_said(Fs.Flow.turns(Con{r, rest}, t2, 1n+j, t1))) -> An.Goes(q, Fs.Flow.turns(Con{r, rest}, t2, 1n+j, t1), t8, n, Nat.add(An.Turn.bound(t3, f, i, 1n+j), An.Turns.bound(Con{r, rest}, t2, t3, 1n+j)))}(t11, g, wr, said); \{}}}; \{}}} : @h4: Tu.Turn.at(t3, i, 1n+j, n, Fl.State.run(1n+j, t1, Fl.Step.next{Fs.Turn.start(f, i)}), t4) -> An.Goes(q, Fs.Flow.turns(Con{r, rest}, t11, 1n+j, t1), t8, n, Nat.add(An.Turn.bound(t3, f, i, 1n+j), An.Turns.bound(Con{r, rest}, t11, t3, 1n+j)))}(turn.at(y, q, max, st, ps, fine, w, lim, n, f, i, j, rs, h, ready, known, ww, said))
