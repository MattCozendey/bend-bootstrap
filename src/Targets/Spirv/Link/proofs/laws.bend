import Base
import ../../tuning.bend as Tune
import ../../../../Shared/order.bend as O
import ../../../shared/outcome.bend as Oc
import ../../Model/impl.bend as Sv
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/law.bend as Lw
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./rel.bend as Re
import ./session.bend as Ss
import ./ins.bend as In
import ../../../../Shared/proofs/nums.bend as Nu

# Link: proofs of the four laws of src/Targets/Spirv/Link/spec.bend
# ===================================================================

def exec.pair(+c: Rp.Source, +nf: Nat) -> Ss.ExecPair(c, nf, In.FnBound(nf, Ss.Program.funs(c))):
  (In.exec.fn(c, nf), In.exec.fn(c, nf))

def exec.pool(rs: Md.Bytes(), +c: Rp.Source, +nf: Nat) -> Ss.ExecPool(rs, c, nf, In.FnBound(nf, Ss.Program.funs(c))):
  match rs:
    case Nil{}:
      exec.pair(c, nf)
    case Con{_, rest}:
      (exec.pair(c, nf), exec.pool(rest, c, nf))

def repack.only(+c: Rp.Source, +w: List<&2, Word(8n)>, +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(Nu.n64()), +grows: List<&2, Maybe<&2, Nat>>, +ok: Bool, +rounds: List<&2, Sv.Spirv.Round>, +k: Word(Nu.n16()), +order: List<&2, Nat>,
  h: Ss.EndsOnlyGoal(c, w, f, i, rs, m, grows, ok, rounds, k, order)) ->
  Sigma<Nat, f0 => Sigma<List<&2, Bool>, oks =>
    {Nt.Program.run(f0, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks) == Nt.End.wrong{} : Nt.End} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Ls.End.outcome(Nt.Program.run(f0, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks)) : Oc.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.not_done{} : Oc.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.out_of_memory{} : Oc.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.refused{} : Oc.Outcome}>>:
  match h:
    case Tuple{+f0, Tuple{+oks, body}}:
      (f0, (oks, body))

def repack.when.inner(+f: Nat, +nf: Nat, +c: Rp.Source, +w: List<&2, Word(8n)>, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(Nu.n64()), +grows: List<&2, Maybe<&2, Nat>>, +ok: Bool, +rounds: List<&2, Sv.Spirv.Round>, +k: Word(Nu.n16()), +order: List<&2, Nat>,
  h: Ss.EndsWhenInner(f, nf, c, w, i, rs, m, grows, ok, rounds, k, order)) ->
  Sigma<List<&2, Bool>, oks =>
    @known: {Ls.End.is_known(Nt.Program.run(nf, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks)) == True{} : Bool} ->
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks)) : Oc.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.out_of_memory{} : Oc.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.refused{} : Oc.Outcome}>:
  match h:
    case Tuple{+oks, body}:
      (oks, body)

def repack.when(+nf: Nat, +c: Rp.Source, +w: List<&2, Word(8n)>, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(Nu.n64()), +k: Word(Nu.n16()),
  h: Sigma<&2, &1, Nat, f =>
    @+grows: List<&2, Maybe<&2, Nat>> -> @+ok: Bool -> @+rounds: List<&2, Sv.Spirv.Round> -> @+order: List<&2, Nat> ->
    Ss.EndsWhenInner(f, nf, c, w, i, rs, m, grows, ok, rounds, k, order)>) ->
  Sigma<Nat, f =>
    @+grows: List<&2, Maybe<&2, Nat>> -> @+ok: Bool -> @+rounds: List<&2, Sv.Spirv.Round> -> @+order: List<&2, Nat> ->
    Sigma<List<&2, Bool>, oks =>
      @known: {Ls.End.is_known(Nt.Program.run(nf, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks)) == True{} : Bool} ->
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks)) : Oc.Outcome} |
        {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.out_of_memory{} : Oc.Outcome} |
        {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.refused{} : Oc.Outcome}>>:
  match h:
    case Tuple{+f, rest}:
      (f, +grows => +ok => +rounds => +order =>
        repack.when.inner(f, nf, c, w, i, rs, m, grows, ok, rounds, k, order, rest(grows)(ok)(rounds)(order)))

def repack.enough(+nf: Nat, +c: Rp.Source, +w: List<&2, Word(8n)>, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(Nu.n64()), +k: Word(Nu.n16()),
  h: Sigma<&2, &1, Nat, f =>
    @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> -> @+order: List<&2, Nat> ->
    @grants: {Sv.Spirv.grants(grows) == True{} : Bool} ->
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, rounds, k, order}) == Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), Nil{})) : Oc.Outcome}>) ->
  Sigma<Nat, f =>
    @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> -> @+order: List<&2, Nat> ->
    @grants: {Sv.Spirv.grants(grows) == True{} : Bool} ->
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, rounds, k, order}) == Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), Nil{})) : Oc.Outcome}>:
  match h:
    case Tuple{+f, rest}:
      (f, rest)

# FACTS: the four laws for any program that the session proof takes
def only(+c: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>, comp: Ss.CompiledProg(c, ds, w), +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(Nu.n64()), +grows: List<&2, Maybe<&2, Nat>>, +ok: Bool, +rounds: List<&2, Sv.Spirv.Round>, +k: Word(Nu.n16()), +order: List<&2, Nat>) ->
  Sigma<Nat, f0 => Sigma<List<&2, Bool>, oks =>
    {Nt.Program.run(f0, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks) == Nt.End.wrong{} : Nt.End} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Ls.End.outcome(Nt.Program.run(f0, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks)) : Oc.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.not_done{} : Oc.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.out_of_memory{} : Oc.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.refused{} : Oc.Outcome}>>:
  +nf = Lw.Long(f, rounds)
  repack.only(c, w, f, i, rs, m, grows, ok, rounds, k, order,
    Ss.run.ends_only_as_program(In.FnBound(nf, Ss.Program.funs(c)), c, ds, w, comp, f, i, rs, m, grows, ok, rounds, k, order, exec.pool(rs, c, nf)))

def when(+c: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>, comp: Ss.CompiledProg(c, ds, w), +n: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(Nu.n64()), +k: Word(Nu.n16())) ->
  Sigma<Nat, f =>
    @+grows: List<&2, Maybe<&2, Nat>> -> @+ok: Bool -> @+rounds: List<&2, Sv.Spirv.Round> -> @+order: List<&2, Nat> ->
    Sigma<List<&2, Bool>, oks =>
      @known: {Ls.End.is_known(Nt.Program.run(n, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks)) == True{} : Bool} ->
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Ls.End.outcome(Nt.Program.run(n, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks)) : Oc.Outcome} |
        {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.out_of_memory{} : Oc.Outcome} |
        {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.refused{} : Oc.Outcome}>>:
  repack.when(n, c, w, i, rs, m, k,
    Ss.run.ends_when_program_does(O.Page.never(), {==}, In.FnBound(n, Ss.Program.funs(c)), c, ds, w, comp, n, i, rs, m, k, exec.pool(rs, c, n)))

def enough(+c: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>, comp: Ss.CompiledProg(c, ds, w), +n: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(Nu.n64()), +k: Word(Nu.n16()),
  frames_fit: {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)))), Ls.Pages(m)) == True{} : Bool},
  known: {Ls.End.is_known(Nt.Program.run(n, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), Nil{})) == True{} : Bool}) ->
  Sigma<Nat, f =>
    @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> -> @+order: List<&2, Nat> ->
    @grants: {Sv.Spirv.grants(grows) == True{} : Bool} ->
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, rounds, k, order}) == Ls.End.outcome(Nt.Program.run(n, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), Nil{})) : Oc.Outcome}>:
  repack.enough(n, c, w, i, rs, m, k,
    Ss.run.ends_with_enough_memory(O.Page.never(), {==}, In.FnBound(n, Ss.Program.funs(c)), c, ds, w, comp, n, i, rs, m, k, frames_fit, known, exec.pool(rs, c, n)))

def subset(+c: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>, comp: Ss.CompiledProg(c, ds, w), +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +d: Sv.Spirv.Driver,
  safe: @+f0: Nat -> @+oks: List<&2, Bool> ->
    {Nt.Program.run(f0, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(Sv.Spirv.Driver.pages(d)), oks) != Nt.End.wrong{} : Nt.End}) ->
  {Sv.Spirv.run(f, w, i, rs, d) != Oc.Outcome.unsupported{} : Oc.Outcome}:
  +nf = Lw.Long(f, Ss.driver.rounds(d))
  Ss.run.in_subset(In.FnBound(nf, Ss.Program.funs(c)), c, ds, w, comp, f, i, rs, d, safe, exec.pool(rs, c, nf))

def Ls.a_run_ends_only_as_its_program_does(c, ds, most, w, valid, made, f, i, rs, m, grows, ok, rounds, k, order):
  only(c, ds, w, Ss.compiled.prog.of(c, ds, most, w, valid, made), f, i, rs, m, grows, ok, rounds, k, order)

def Ls.a_run_ends_when_its_program_does(c, ds, most, w, valid, made, n, i, rs, m, k):
  when(c, ds, w, Ss.compiled.prog.of(c, ds, most, w, valid, made), n, i, rs, m, k)

def Ls.a_run_ends_with_enough_memory(c, ds, most, w, valid, made, n, i, rs, m, k, frames_fit, known):
  enough(c, ds, w, Ss.compiled.prog.of(c, ds, most, w, valid, made), n, i, rs, m, k, frames_fit, known)

def Ls.a_run_is_in_the_subset(c, ds, most, w, valid, made, f, i, rs, d, safe):
  subset(c, ds, w, Ss.compiled.prog.of(c, ds, most, w, valid, made), f, i, rs, d, safe)
