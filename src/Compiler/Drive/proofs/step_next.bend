# Drive: from the start of a block to the next step after its end
# ================================================================
#
# A block runs to its last instruction (run.bend: Runs). Here is one step more: the words
# of this last state count too, and the step is right by the laws on ends.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ./rel.bend as R
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
# the laws of other packages that the proofs use are filled in these files
import ./prog_within.bend as Pw
import ./step_words.bend as Sw
import ./step_end.bend as Se

# One step more
# -------------

# j steps from r on lead to the state e
def Leads(-j: Nat, -bs: List<&2, Fl.Block>, -r: Fl.Step, -e: Fl.State) -> Data:
  {Fl.State.run(j, bs, r) == Fl.Step.next{e} : Fl.Step}

# a step that is an end leads to no state
def no.lead(-G: Type, +j: Nat, +bs: List<&2, Fl.Block>, +r: Fl.Step, h: {Rk.is_next(r) == False{} : Bool}, -e: Fl.State, d: Leads(j, bs, r, e)) -> G:
  Rk.no.next(G, j, bs, r, h, e, d)

def run.last(j: Nat, r: Fl.Step, +bs: List<&2, Fl.Block>, +e: Fl.State, d: Leads(j, bs, r, e)) -> {Fl.State.run(1n+j, bs, r) == Fl.State.step(bs, e) : Fl.Step}:
  match j r:
    case 0n +r0:
      %Equal.sym(Fl.Step, r0, Fl.Step.next{e}, d) : {Fl.State.run(1n, bs, _) == Fl.State.step(bs, e) : Fl.Step}
      {==}
    case 1n+(+i) Fl.Step.next{+s}:
      run.last(i, Fl.State.step(bs, s), bs, e, d)
    case 1n+(+i) Fl.Step.done{+v}:
      no.lead({Fl.Step.done{v} == Fl.State.step(bs, e) : Fl.Step}, 1n+i, bs, Fl.Step.done{v}, {==}, e, d)
    case 1n+(+i) Fl.Step.stuck{}:
      no.lead({Fl.Step.stuck{} == Fl.State.step(bs, e) : Fl.Step}, 1n+i, bs, Fl.Step.stuck{}, {==}, e, d)
    case 1n+(+i) Fl.Step.wrong{}:
      no.lead({Fl.Step.wrong{} == Fl.State.step(bs, e) : Fl.Step}, 1n+i, bs, Fl.Step.wrong{}, {==}, e, d)

# w: the words of the states before e; we: those of e
def words.last(j: Nat, r: Fl.Step, +x: R.Cx, +bs: List<&2, Fl.Block>, +e: Fl.State, d: Leads(j, bs, r, e), +w: R.Ever(x, Fs.Run.words(j, bs, r)), +we: R.Ever(x, Fs.State.words(e))) -> R.Ever(x, Fs.Run.words(1n+j, bs, r)):
  match j r:
    case 0n +r0:
      %Equal.sym(Fl.Step, r0, Fl.Step.next{e}, d) : R.Ever(x, Fs.Run.words(1n, bs, _))
      Rk.ever.max(x, Fs.State.words(e), 0n, we, Rk.ever.zero(x))
    case 1n+(+i) Fl.Step.next{+s}:
      +a = Fs.State.words(s)
      +b = Fs.Run.words(i, bs, Fl.State.step(bs, s))
      Rk.ever.max(x, a, Fs.Run.words(1n+i, bs, Fl.State.step(bs, s)), Rk.ever.le(x, a, Nat.max(a, b), Rk.max.l(a, b), w),
        words.last(i, Fl.State.step(bs, s), x, bs, e, d, Rk.ever.le(x, b, Nat.max(a, b), Rk.max.r(a, b), w), we))
    case 1n+_ Fl.Step.done{_}:
      Rk.ever.zero(x)
    case 1n+_ Fl.Step.stuck{}:
      Rk.ever.zero(x)
    case 1n+_ Fl.Step.wrong{}:
      Rk.ever.zero(x)

# the states of a run of a closed program name only what it has
def within.last(j: Nat, r: Fl.Step, +p: Fs.Prog, +bk: Nm.Trie<Bk.Def>, +closed: R.True(Bp.Prog.is_closed(p, bk)), h: S.Step.within(r, bk, p), +e: Fl.State, d: Leads(j, Fs.Prog.blocks(p), r, e)) -> S.Within(e, bk, p):
  match j r:
    case 0n Fl.Step.next{+s}:
      %Rk.next.inj(s, e, d) : S.Within(_, bk, p)
      h
    case 1n+(+i) Fl.Step.next{+s}:
      within.last(i, Fl.State.step(Fs.Prog.blocks(p), s), p, bk, closed, S.step.within(p, bk, closed, s, h), e, d)
    case +j0 Fl.Step.done{+v}:
      no.lead(S.Within(e, bk, p), j0, Fs.Prog.blocks(p), Fl.Step.done{v}, {==}, e, d)
    case +j0 Fl.Step.stuck{}:
      no.lead(S.Within(e, bk, p), j0, Fs.Prog.blocks(p), Fl.Step.stuck{}, {==}, e, d)
    case +j0 Fl.Step.wrong{}:
      no.lead(S.Within(e, bk, p), j0, Fs.Prog.blocks(p), Fl.Step.wrong{}, {==}, e, d)

# The law
# -------

def runs.next(+p: Fs.Prog, +x: R.Cx, +closed: R.True(Bp.Prog.is_closed(p, S.Env.names(R.Cx.env(x)))), has: S.Has(p, R.Cx.env(x)), +real: N.Real(x), +n: Nat, +q: Nat, +s: Fl.State, h: S.Within(s, S.Env.names(R.Cx.env(x)), p), r: N.Runs(p, x, n, q, s)) -> S.Reaches(p, x, n, q, s):
  (+j, (+e, (d0, ((w, _), g0)))) = r
  +bs = Fs.Prog.blocks(p)
  +d = {d0 : Leads(j, Fs.Prog.blocks(p), Fl.Step.next{s}, e)}
  +g = {g0 : N.End.right(e, x, n, q)}
  (j, (Fl.State.step(bs, e), (run.last(j, Fl.Step.next{s}, bs, e, d), (words.last(j, Fl.Step.next{s}, x, bs, e, d, w, S.end.words(x, e, n, q, g)),
    S.end.step(p, x, has, real, e, within.last(j, Fl.Step.next{s}, p, S.Env.names(R.Cx.env(x)), closed, h, e, d), n, q, g)))))

def S.block.next(p, x, closed, has, real, f, t, c, b, n, env, fs, kf, start, h):
  +r = {real : N.Real(x)}
  runs.next(p, x, closed, has, r, n, N.Rank.of(f, t), Fl.State{c, env, fs}, h, b(x, n, env, fs, kf, {==}, start, r))
