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
import ./run_flow.bend as Rf
import ./run_goes.bend as Rg
import ./run_open.bend as Op
import ./run_input.bend as Ri
import ./run_turn.bend as Tu
import ./run_turns.bend as Ts
import ./run_answers.bend as An
import ../../Runtime/program.bend as Rup

# the turns after a request, for any program
def turns.ask(+rest: List<&2, List<&2, Word(8n)>>, +r: List<&2, Word(8n)>, +q0: List<&2, Word(8n)>, +s: Nt.State, +n: Nat, +p: Nt.Program) -> {Nt.Program.turns(Con{r, rest}, Nt.Turn.ask{q0, s}, n, p) == Nt.End.after(q0, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, s), n, p)) : Nt.End}:
  {==}

# By the steps of the low language
# --------------------------------

def nil.is(~memory: Rt.Layout, t: Fs.Turn, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +m: Nat, +a: {Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i) == t : Fs.Turn}, +u: Nt.Turn, h: Tu.Turn.is(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, t, u)) -> An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Nil{}, f, i, Nt.Program.turns(Nil{}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))):
  match t h:
    case Fs.Turn.halt{+out} g:
      %Equal.sym(Nt.Turn, u, Nt.Turn.halt{out}, g) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Nil{}, f, i, Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))
      Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), Fs.Turn.halt{out}, a) : {Fs.Flow.turns(Nil{}, _, m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) == Nt.End.halt{Nil{}, out} : Nt.End}; {==}), {==}))}}}
    case Fs.Turn.ask{+q0, +k} Tuple{+h2, Tuple{g, ready}}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.ask{q0, Ss.Here.state(h2)}, g) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Nil{}, f, i, Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))
      Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), Fs.Turn.ask{q0, k}, a) : {Fs.Flow.turns(Nil{}, _, m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) == Nt.End.yield{[q0]} : Nt.End}; {==}), {==}))}}}
    case Fs.Turn.none{} Inl{g}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.none{}, g) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Nil{}, f, i, Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))
      Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), Fs.Turn.none{}, a) : {Fs.Flow.turns(Nil{}, _, m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) == Nt.End.none{} : Nt.End}; {==}), {==}))}}}
    case Fs.Turn.none{} Inr{g}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.trap{}, g) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Nil{}, f, i, Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))
      Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), Fs.Turn.none{}, a) : {Fs.Flow.turns(Nil{}, _, m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) == Nt.End.none{} : Nt.End}; {==}), {==}))}}}
    case Fs.Turn.wrong{} no:
      Empty.absurd(An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Nil{}, f, i, Nt.Program.turns(Nil{}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))), no)
    case Fs.Turn.more{} no:
      Empty.absurd(An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Nil{}, f, i, Nt.Program.turns(Nil{}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))), no)

def nil.turn(~memory: Rt.Layout, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +u: Nt.Turn, h: Tu.Turn.says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, u)) -> An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Nil{}, f, i, Nt.Program.turns(Nil{}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))):
  match h:
    case Inl{Tuple{+m, w}}:
      Inl{(m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), Fs.Turn.wrong{}, w) : {Fs.Flow.turns(Nil{}, _, m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) == Nt.End.wrong{} : Nt.End}; {==}))}
    case Inr{Inl{g}}:
      Inr{Inl{(%Equal.sym(Nt.Turn, u, Nt.Turn.more{}, g) : {Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))) == Nt.End.more{} : Nt.End}; {==})}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{(%Equal.sym(Nt.Turn, u, Nt.Turn.memory{}, g) : {Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))) == Nt.End.memory{} : Nt.End}; {==})}}}
    case Inr{Inr{Inr{Tuple{+m, g}}}}:
      nil.is(~memory, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), y, max, st, ps, n, f, i, m, {==}, u, g)

def con.is(~memory: Rt.Layout, t: Fs.Turn, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +m: Nat, +a: {Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i) == t : Fs.Turn}, +u: Nt.Turn, h: Tu.Turn.is(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, t, u), ih: @+k: Fl.Val -> @+h2: Ss.Here -> Ri.Ready(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, h2, Some{k}) -> An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), rest, Some{k}, r, Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))) -> An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))):
  match t h:
    case Fs.Turn.halt{+out} g:
      %Equal.sym(Nt.Turn, u, Nt.Turn.halt{out}, g) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))
      Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), Fs.Turn.halt{out}, a) : {Fs.Flow.turns(Con{r, rest}, _, m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) == Nt.End.halt{Nil{}, out} : Nt.End}; {==}), {==}))}}}
    case Fs.Turn.ask{+q0, +k} Tuple{+h2, Tuple{g, ready}}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.ask{q0, Ss.Here.state(h2)}, g) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))
      %Equal.sym(Nt.End, Nt.Program.turns(Con{r, rest}, Nt.Turn.ask{q0, Ss.Here.state(h2)}, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), Nt.End.after(q0, Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))), turns.ask(rest, r, q0, Ss.Here.state(h2), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Con{r, rest}, f, i, _)
      An.says.after(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), r, rest, f, i, q0, k, m, a, Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), ih(k, h2, ready))
    case Fs.Turn.none{} Inl{g}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.none{}, g) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))
      Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), Fs.Turn.none{}, a) : {Fs.Flow.turns(Con{r, rest}, _, m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) == Nt.End.none{} : Nt.End}; {==}), {==}))}}}
    case Fs.Turn.none{} Inr{g}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.trap{}, g) : An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))
      Inr{Inr{Inr{(m, ((%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), Fs.Turn.none{}, a) : {Fs.Flow.turns(Con{r, rest}, _, m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) == Nt.End.none{} : Nt.End}; {==}), {==}))}}}
    case Fs.Turn.wrong{} no:
      Empty.absurd(An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))), no)
    case Fs.Turn.more{} no:
      Empty.absurd(An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))), no)

def con.turn(~memory: Rt.Layout, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +u: Nt.Turn, h: Tu.Turn.says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, f, i, u), ih: @+k: Fl.Val -> @+h2: Ss.Here -> Ri.Ready(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, h2, Some{k}) -> An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), rest, Some{k}, r, Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))))) -> An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), Con{r, rest}, f, i, Nt.Program.turns(Con{r, rest}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))):
  match h:
    case Inl{Tuple{+m, w}}:
      Inl{(m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), Fs.Turn.wrong{}, w) : {Fs.Flow.turns(Con{r, rest}, _, m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) == Nt.End.wrong{} : Nt.End}; {==}))}
    case Inr{Inl{g}}:
      Inr{Inl{(%Equal.sym(Nt.Turn, u, Nt.Turn.more{}, g) : {Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))) == Nt.End.more{} : Nt.End}; {==})}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{(%Equal.sym(Nt.Turn, u, Nt.Turn.memory{}, g) : {Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))) == Nt.End.memory{} : Nt.End}; {==})}}}
    case Inr{Inr{Inr{Tuple{+m, g}}}}:
      con.is(~memory, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), f, i), y, max, st, ps, n, f, i, r, rest, m, {==}, u, g, ih)

# LAW: what a session of the low language says, Flow says too with some number of steps
def says(~memory: Rt.Layout, rs: List<&2, List<&2, Word(8n)>>, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +h: Ss.Here, ready: Ri.Ready(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, h, f)) -> An.Says(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), rs, f, i, Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))):
  match rs:
    case Nil{}:
      nil.turn(~memory, y, max, st, ps, n, f, i, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h)), Ts.says(~memory, y, max, st, ps, fine, n, f, i, h, ready))
    case Con{+r, +rest}:
      con.turn(~memory, y, max, st, ps, n, f, i, r, rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h)), Ts.says(~memory, y, max, st, ps, fine, n, f, i, h, ready), +k => +h2 => ready2 => says(~memory, rest, y, max, st, ps, fine, n, Some{k}, r, h2, ready2))

# By the steps of Flow
# --------------------

def nil2.at(~memory: Rt.Layout, t: Fs.Turn, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +u: Nt.Turn, h: Tu.Turn.is(Ss.Fix{y, q, max, st, ps}, t, u)) -> An.Goes(q, Fs.Flow.turns(Nil{}, t, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Nil{}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, t, Ss.Fix{y, q, max, st, ps}, 1n+j))):
  match t h:
    case Fs.Turn.halt{+out} g:
      %Equal.sym(Nt.Turn, u, Nt.Turn.halt{out}, g) : An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Turn.halt{out}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.halt{out}, Ss.Fix{y, q, max, st, ps}, 1n+j)))
      Inr{Inr{{==}}}
    case Fs.Turn.ask{+q0, +k} Tuple{+h2, Tuple{g, ready}}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.ask{q0, Ss.Here.state(h2)}, g) : An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Turn.ask{q0, k}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.ask{q0, k}, Ss.Fix{y, q, max, st, ps}, 1n+j)))
      Inr{Inr{{==}}}
    case Fs.Turn.none{} Inl{g}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.none{}, g) : An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Turn.none{}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.none{}, Ss.Fix{y, q, max, st, ps}, 1n+j)))
      Inr{Inr{{==}}}
    case Fs.Turn.none{} Inr{g}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.trap{}, g) : An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Turn.none{}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.none{}, Ss.Fix{y, q, max, st, ps}, 1n+j)))
      Inr{Inr{{==}}}
    case Fs.Turn.wrong{} no:
      Empty.absurd(An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Turn.wrong{}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Nil{}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.wrong{}, Ss.Fix{y, q, max, st, ps}, 1n+j))), no)
    case Fs.Turn.more{} no:
      Empty.absurd(An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Turn.more{}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Nil{}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Turn.more{}, Ss.Fix{y, q, max, st, ps}, 1n+j))), no)

def nil2.goes(~memory: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +u: Nt.Turn, h: Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.Step.next{Fs.Turn.start(f, i)}), u)) -> An.Goes(q, Fs.Flow.turns(Nil{}, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Nil{}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), Ss.Fix{y, q, max, st, ps}, 1n+j))):
  match h:
    case Inl{Tuple{g, lt}}:
      Inl{((%Equal.sym(Nt.Turn, u, Nt.Turn.more{}, g) : {Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))) == Nt.End.more{} : Nt.End}; {==}), K.lt.le.lt(n, An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), Ss.Fix{y, q, max, st, ps}, 1n+j)), lt, K.le.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Nil{}, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), Ss.Fix{y, q, max, st, ps}, 1n+j))))}
    case Inr{Inl{Tuple{g, none}}}:
      Inr{Inl{((%Equal.sym(Nt.Turn, u, Nt.Turn.memory{}, g) : {Nt.Program.turns(Nil{}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))) == Nt.End.memory{} : Nt.End}; {==}), none)}}
    case Inr{Inr{g}}:
      nil2.at(~memory, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), y, q, max, st, ps, n, f, i, j, u, g)

def flow.ask(+rest: List<&2, List<&2, Word(8n)>>, +r: List<&2, Word(8n)>, +q0: List<&2, Word(8n)>, +k: Fl.Val, +m: Nat, +bs: List<&2, Fl.Block>) -> {Fs.Flow.turns(Con{r, rest}, Fs.Turn.ask{q0, k}, m, bs) == Nt.End.after(q0, Fs.Flow.turns(rest, Fs.Flow.turn(m, bs, Some{k}, r), m, bs)) : Nt.End}:
  {==}

def words.ask(+rest: List<&2, List<&2, Word(8n)>>, +r: List<&2, Word(8n)>, +q0: List<&2, Word(8n)>, +k: Fl.Val, +m: Nat, +bs: List<&2, Fl.Block>) -> {Fs.Flow.turns.words(Con{r, rest}, Fs.Turn.ask{q0, k}, m, bs) == Nat.max(Fs.Turn.words(m, bs, Some{k}, r), Fs.Flow.turns.words(rest, Fs.Flow.turn(m, bs, Some{k}, r), m, bs)) : Nat}:
  {==}

def bound.ask(+rest: List<&2, List<&2, Word(8n)>>, +r: List<&2, Word(8n)>, +q0: List<&2, Word(8n)>, +k: Fl.Val, +x: Ss.Fix, +m: Nat) -> {An.Turns.bound(Con{r, rest}, Fs.Turn.ask{q0, k}, x, m) == Nat.add(An.Turn.bound(x, Some{k}, r, m), An.Turns.bound(rest, Fs.Flow.turn(m, Ss.Fix.bs(x), Some{k}, r), x, m)) : Nat}:
  {==}

def after.goes(~memory: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +w: Nat, +n: Nat, +i: List<&2, Word(8n)>, +f: Maybe<&2, Fl.Val>, +j: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +q0: List<&2, Word(8n)>, +k: Fl.Val, +h2: Ss.Here, ready: Ri.Ready(Ss.Fix{y, q, max, st, ps}, h2, Some{k}), +wr: Gc.Le(Nat.max(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Fs.Flow.turns.words(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))), w), said: {Sp.End.is_said(Nt.End.after(q0, Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})))) == True{} : Bool}, ih: @+k: Fl.Val -> @+h2: Ss.Here -> Ri.Ready(Ss.Fix{y, q, max, st, ps}, h2, Some{k}) -> Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), w) -> Gc.Le(Fs.Flow.turns.words(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), w) -> {Sp.End.is_said(Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) == True{} : Bool} -> An.Goes(q, Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, Some{k}, r, 1n+j), An.Turns.bound(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Ss.Fix{y, q, max, st, ps}, 1n+j)))) -> An.Goes(q, Nt.End.after(q0, Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))), Nt.End.after(q0, Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, Some{k}, r, 1n+j), An.Turns.bound(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Ss.Fix{y, q, max, st, ps}, 1n+j)))):
  An.goes.after(q, q0, Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, Some{k}, r, 1n+j), An.Turns.bound(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Ss.Fix{y, q, max, st, ps}, 1n+j)),
    ih(k, h2, ready, K.le.trans(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Nat.max(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Fs.Flow.turns.words(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))), w, Rf.max.l(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Fs.Flow.turns.words(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))), wr), K.le.trans(Fs.Flow.turns.words(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nat.max(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Fs.Flow.turns.words(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))), w, Rf.max.r(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Fs.Flow.turns.words(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))), wr),
      (%An.after.is(q0, Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) : {_ == True{} : Bool}; said)))

def con2.at(~memory: Rt.Layout, t: Fs.Turn, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +w: Nat, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +u: Nt.Turn, h: Tu.Turn.is(Ss.Fix{y, q, max, st, ps}, t, u), +wr: Gc.Le(Fs.Flow.turns.words(Con{r, rest}, t, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), w), +said: {Sp.End.is_said(Fs.Flow.turns(Con{r, rest}, t, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) == True{} : Bool}, ih: @+k: Fl.Val -> @+h2: Ss.Here -> Ri.Ready(Ss.Fix{y, q, max, st, ps}, h2, Some{k}) -> Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), w) -> Gc.Le(Fs.Flow.turns.words(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), w) -> {Sp.End.is_said(Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) == True{} : Bool} -> An.Goes(q, Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, Some{k}, r, 1n+j), An.Turns.bound(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Ss.Fix{y, q, max, st, ps}, 1n+j)))) -> An.Goes(q, Fs.Flow.turns(Con{r, rest}, t, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Con{r, rest}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, t, Ss.Fix{y, q, max, st, ps}, 1n+j))):
  match t h:
    case Fs.Turn.halt{+out} g:
      %Equal.sym(Nt.Turn, u, Nt.Turn.halt{out}, g) : An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Turn.halt{out}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.halt{out}, Ss.Fix{y, q, max, st, ps}, 1n+j)))
      Inr{Inr{{==}}}
    case Fs.Turn.ask{+q0, +k} Tuple{+h2, Tuple{g, ready}}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.ask{q0, Ss.Here.state(h2)}, g) : An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Turn.ask{q0, k}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.ask{q0, k}, Ss.Fix{y, q, max, st, ps}, 1n+j)))
      %Equal.sym(Nt.End, Nt.Program.turns(Con{r, rest}, Nt.Turn.ask{q0, Ss.Here.state(h2)}, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), Nt.End.after(q0, Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))), turns.ask(rest, r, q0, Ss.Here.state(h2), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))) : An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Turn.ask{q0, k}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), _, n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.ask{q0, k}, Ss.Fix{y, q, max, st, ps}, 1n+j)))
      %Equal.sym(Nt.End, Fs.Flow.turns(Con{r, rest}, Fs.Turn.ask{q0, k}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.End.after(q0, Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))), flow.ask(rest, r, q0, k, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) : An.Goes(q, _, Nt.End.after(q0, Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.ask{q0, k}, Ss.Fix{y, q, max, st, ps}, 1n+j)))
      %Equal.sym(Nat, An.Turns.bound(Con{r, rest}, Fs.Turn.ask{q0, k}, Ss.Fix{y, q, max, st, ps}, 1n+j), Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, Some{k}, r, 1n+j), An.Turns.bound(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Ss.Fix{y, q, max, st, ps}, 1n+j)), bound.ask(rest, r, q0, k, Ss.Fix{y, q, max, st, ps}, 1n+j)) : An.Goes(q, Nt.End.after(q0, Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))), Nt.End.after(q0, Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), _))
      after.goes(~memory, y, q, max, st, ps, w, n, i, f, j, r, rest, q0, k, h2, ready, (%words.ask(rest, r, q0, k, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})) : Gc.Le(_, w); wr), (%flow.ask(rest, r, q0, k, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})) : {Sp.End.is_said(_) == True{} : Bool}; said), ih)
    case Fs.Turn.none{} Inl{g}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.none{}, g) : An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Turn.none{}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.none{}, Ss.Fix{y, q, max, st, ps}, 1n+j)))
      Inr{Inr{{==}}}
    case Fs.Turn.none{} Inr{g}:
      %Equal.sym(Nt.Turn, u, Nt.Turn.trap{}, g) : An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Turn.none{}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.none{}, Ss.Fix{y, q, max, st, ps}, 1n+j)))
      Inr{Inr{{==}}}
    case Fs.Turn.wrong{} no:
      Empty.absurd(An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Turn.wrong{}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Con{r, rest}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.wrong{}, Ss.Fix{y, q, max, st, ps}, 1n+j))), no)
    case Fs.Turn.more{} no:
      Empty.absurd(An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Turn.more{}, 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Con{r, rest}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Turn.more{}, Ss.Fix{y, q, max, st, ps}, 1n+j))), no)

def con2.goes(~memory: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +w: Nat, +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +u: Nt.Turn, h: Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.Step.next{Fs.Turn.start(f, i)}), u), +wr: Gc.Le(Fs.Flow.turns.words(Con{r, rest}, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), w), +said: {Sp.End.is_said(Fs.Flow.turns(Con{r, rest}, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) == True{} : Bool}, ih: @+k: Fl.Val -> @+h2: Ss.Here -> Ri.Ready(Ss.Fix{y, q, max, st, ps}, h2, Some{k}) -> Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), w) -> Gc.Le(Fs.Flow.turns.words(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), w) -> {Sp.End.is_said(Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) == True{} : Bool} -> An.Goes(q, Fs.Flow.turns(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), r, Ss.Here.state(h2)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, Some{k}, r, 1n+j), An.Turns.bound(rest, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Some{k}, r), Ss.Fix{y, q, max, st, ps}, 1n+j)))) -> An.Goes(q, Fs.Flow.turns(Con{r, rest}, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(Con{r, rest}, u, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), Ss.Fix{y, q, max, st, ps}, 1n+j))):
  match h:
    case Inl{Tuple{g, lt}}:
      Inl{((%Equal.sym(Nt.Turn, u, Nt.Turn.more{}, g) : {Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))) == Nt.End.more{} : Nt.End}; {==}), K.lt.le.lt(n, An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), Ss.Fix{y, q, max, st, ps}, 1n+j)), lt, K.le.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(Con{r, rest}, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), Ss.Fix{y, q, max, st, ps}, 1n+j))))}
    case Inr{Inl{Tuple{g, none}}}:
      Inr{Inl{((%Equal.sym(Nt.Turn, u, Nt.Turn.memory{}, g) : {Nt.Program.turns(Con{r, rest}, _, n, Rup.Source.program(~memory, So.Source.of(y, st, ps))) == Nt.End.memory{} : Nt.End}; {==}), none)}}
    case Inr{Inr{g}}:
      con2.at(~memory, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), y, q, max, st, ps, w, n, f, i, j, r, rest, u, g, wr, said, ih)

# a turn of a run that says something says something
def turn.said(rs: List<&2, List<&2, Word(8n)>>, t: Fs.Turn, +n: Nat, +bs: List<&2, Fl.Block>, h: {Sp.End.is_said(Fs.Flow.turns(rs, t, n, bs)) == True{} : Bool}) -> {Tu.Turn.is_said(t) == True{} : Bool}:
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
    case Nil{} Fs.Turn.more{}:
      h
    case Con{_, _} Fs.Turn.more{}:
      h

def ready.good(-x: Ss.Fix, -h: Ss.Here, -f: Maybe<&2, Fl.Val>, a: Ri.Ready(x, h, f)) -> Ss.T(Op.Next.is_good(f)):
  match a:
    case Tuple{_, Tuple{_, good}}:
      good

def turn.at(~memory: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +rs: List<&2, List<&2, Word(8n)>>, +h: Ss.Here, +ready: Ri.Ready(Ss.Fix{y, q, max, st, ps}, h, f), known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), w), +said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) == True{} : Bool}) ->
  Tu.Turn.at(Ss.Fix{y, q, max, st, ps}, i, 1n+j, n, Fl.State.run(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Fl.Step.next{Fs.Turn.start(f, i)}), Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h))):
  Ts.goes(~memory, y, q, max, st, ps, fine, w, lim, n, f, i, j, h, ready, An.known.input(q, w, f, i, rs, known, An.next.words(f, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), i, j, w, ready.good(Ss.Fix{y, q, max, st, ps}, h, f, ready), ww)), turn.said(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), said), ww)

# LAW: when Flow says something within 1 + j steps for each turn, the session of the low
# language says the same, once it has steps enough; or it ends for want of memory, when nothing
# is known of it
def goes(~memory: Rt.Layout, rs: List<&2, List<&2, Word(8n)>>, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +w: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, w), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +h: Ss.Here, +ready: Ri.Ready(Ss.Fix{y, q, max, st, ps}, h, f), +known: An.Known(q, w, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), w), +said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}))) == True{} : Bool}) -> An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), 1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps})), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps))), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), Ss.Fix{y, q, max, st, ps}, 1n+j))):
  match rs:
    case Nil{}:
      nil2.goes(~memory, y, q, max, st, ps, n, f, i, j, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h)), turn.at(~memory, y, q, max, st, ps, fine, w, lim, n, f, i, j, Nil{}, h, ready, known, ww, said))
    case Con{+r, +rest}:
      con2.goes(~memory, y, q, max, st, ps, w, n, f, i, j, r, rest, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Ss.Here.state(h)), turn.at(~memory, y, q, max, st, ps, fine, w, lim, n, f, i, j, Con{r, rest}, h, ready, known, ww, said), wr, said,
        +k => +h2 => ready2 => +ww2 => +wr2 => +said2 => goes(~memory, rest, y, q, max, st, ps, fine, w, lim, n, Some{k}, r, j, h2, ready2, An.known.rest(q, w, i, Con{r, rest}, known), ww2, wr2, said2))
