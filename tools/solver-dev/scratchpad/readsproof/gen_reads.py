# Writes src/Solver/Terms/proofs/reads.bend whole: the head (head.py), then log_grows and run_same
# with one case for each constructor: the rows of ../convproof2/gen_scoped.py.
import re
from head import HEAD_TEXT
PATH = "/home/user/bend-bootstrap/src/Solver/Terms/proofs/reads.bend"
SRC = open("/tmp/claude-0/s/032191005486/scratchpad/convproof2/gen_scoped.py").read()
PRE = SRC[:SRC.index('emit(f"""import Base')]
TAIL = SRC[SRC.index('def row(mode, k, body)'):SRC.index('emit(f"""\n# the weak head of a well scoped value')]
TAIL = "\n".join(l for l in TAIL.split("\n"))
TB = "M.Table<T.Tm>"
LG = "List<&2, Nat>"
RUNT = lambda tb, n="n", mode="mode", k="k", log="log": f"M.Machine.run({n}, {tb}, {mode}, {k}, {log})"

def rows(kind):
    ns = {}
    exec(PRE, ns)
    out = []
    ns["out"] = out
    def emit(s): out.append(s.rstrip("\n") + "\n")
    P = "p" if kind == "grows" else "+p"
    def row(mode, k, body): emit(f"    case 1n+{P} {mode} {k}:\n      {body}")
    def MI(p, body): return body
    def RUN(mode, k, pf, log="log"):
        if log == "log":
            return f"log_grows(p, tb, {mode}, {k}, log)" if kind == "grows" else f"run_same(p, tb, ub, {mode}, {k}, log, h)"
        d = re.fullmatch(r"M\.Log\.put\(log, M\.Log\.body\((\w+)\)\)", log).group(1)
        get = f"M.Table.get(T.Tm, tb, {d})"
        assert get in mode
        if kind == "grows":
            return f"runs_put(log, {d}, M.Ran.log({RUNT('tb', 'p', mode, k, log)}), log_grows(p, tb, {mode}, {k}, {log}))"
        hole = mode.replace(get, "_")
        return (f"%read_agrees(p, tb, ub, {mode}, {k}, log, {d}, h) : {{{RUNT('tb', 'p', mode, k, log)} == {RUNT('ub', 'p', hole, k, log)} : M.Ran}}\n"
                f"      run_same(p, tb, ub, {mode}, {k}, {log}, h)")
    ns.update(emit=emit, row=row, MI=MI, RUN=RUN)
    # the rows that end a run
    end = "runs_refl(log)" if kind == "grows" else "{==}"
    ns["UU"] = end
    tail = TAIL.replace('MI("(sv, _)", "sv")', "UU")
    # the helper defs of the tail that RUN and MI replace are kept: they give strings that RUN drops
    tail = re.sub(r"(?m)^def row\(.*$", "", tail)
    tail = re.sub(r"(?m)^def RUN\(.*$", "", tail)
    tail = re.sub(r"(?m)^def MI\(.*$", "", tail)
    exec(tail, ns)
    return "".join(out)

text = HEAD_TEXT + f"""
# The run
# -------

# the log of a run is its start log with reads of bodies put in front
def log_grows(n: Nat, +tb: {TB}, mode: M.Mode, k: List<&2, M.Frame>, +log: {LG}) -> Log.Runs(log, M.Ran.log({RUNT('tb')})):
  match n mode k:
    case 0n _ _:
      runs_refl(log)
{rows("grows")}
# tables of bodies that agree on the log of a run that began with a read of the body of d have
# one body at d
def read_agrees(n: Nat, +tb: {TB}, -ub: {TB}, mode: M.Mode, k: List<&2, M.Frame>, +log: {LG}, +d: Nat, h: Log.Agrees(True{{}}, tb, ub, M.Ran.log({RUNT('tb', log='M.Log.put(log, M.Log.body(d))')}))) -> {{M.Table.get(T.Tm, tb, d) == M.Table.get(T.Tm, ub, d) : Maybe<&2, T.Tm>}}:
  body_agrees(tb, ub, log, d, runs_agrees(True{{}}, tb, ub, M.Log.put(log, M.Log.body(d)), M.Ran.log({RUNT('tb', log='M.Log.put(log, M.Log.body(d))')}), log_grows(n, tb, mode, k, M.Log.put(log, M.Log.body(d))), h))

# a run reads only what it logs: under a table ub that agrees with tb on the log that the run
# with tb gave, the run gives the same value and the same log
def run_same(n: Nat, +tb: {TB}, +ub: {TB}, mode: M.Mode, k: List<&2, M.Frame>, +log: {LG}, +h: Log.Agrees(True{{}}, tb, ub, M.Ran.log({RUNT('tb')}))) -> {{{RUNT('tb')} == {RUNT('ub')} : M.Ran}}:
  match n mode k:
    case 0n _ _:
      {{==}}
{rows("same")}
# the weak head of a value has the start log with reads of bodies put in front
def force_grows(n: Nat, +tb: {TB}, v: M.Val, +log: {LG}) -> Log.Runs(log, M.Ran.log(M.Val.force(n, tb, v, log))):
  log_grows(n, tb, M.Mode.ret{{v}}, Nil{{}}, log)

# the weak head of a value is the same, with the same log, under each table that agrees on that log
def force_same(n: Nat, +tb: {TB}, +ub: {TB}, v: M.Val, +log: {LG}, +h: Log.Agrees(True{{}}, tb, ub, M.Ran.log(M.Val.force(n, tb, v, log)))) -> {{M.Val.force(n, tb, v, log) == M.Val.force(n, ub, v, log) : M.Ran}}:
  run_same(n, tb, ub, M.Mode.ret{{v}}, Nil{{}}, log, h)

# Open: the type checker
# ----------------------
#
# Not proven, and not found false. Stated for a file reads_check.bend, with K as ../check.bend:
#
#   Logs.Agree(tt, ut, tb, ub, log) = Log.Agrees(False{{}}, tt, ut, log) and Log.Agrees(True{{}}, tb, ub, log)
#   Res.Agrees(tt, ut, tb, ub, r) = Logs.Agree(tt, ut, tb, ub, log) for K.Res.ty{{_, log}} and for
#     K.Res.ok{{log}}, and Empty for K.Res.no{{}} and K.Res.stop{{}}
#   check_same(n, tt, ut, tb, ub, job, log, h: Res.Agrees(tt, ut, tb, ub, K.Check.go(n, tt, tb, job, log)))
#     -> {{K.Check.go(n, tt, tb, job, log) == K.Check.go(n, ut, ub, job, log) : K.Res}}
#   check_grows: the log of K.Res.ty and of K.Res.ok is Log.Grows from the start log
#
# A refusal (K.Res.no, K.Res.stop) has no log, so no law of this form can speak of it. What
# blocks: only the work. It is an induction on the fuel with about 250 cases, one for each
# constructor; each case is a tree of K.Res.then, K.Res.with, K.Res.if, K.Res.data and
# K.Check.pick, with a lemma of growth and a lemma of congruence for each, and lemmas for
# K.Val.head, K.Check.term, K.Check.fits and K.Check.same, which rest on run_same, force_same,
# and fits_same and same_same of reads_conv.bend. Each read of a table in ../check.bend was
# read against its log by hand, and each is logged: K.Head.far with K.Log.short, K.Head.of,
# and the type of a def at K.Job.infer of a reference.
"""
if __name__ == "__main__": open(PATH, "w").write(re.sub(r"\n{3,}", "\n\n", text).rstrip("\n") + "\n")
