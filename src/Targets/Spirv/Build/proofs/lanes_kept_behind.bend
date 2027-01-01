# The run from a call to the next one leaves the watched words
# ===========================================================
#
# The lane has made a fork, so words of the 960 watched ones may be records for others, and no turn of its own may touch them. Only a collection reads and writes the watched words, and it runs before the body of the function. So a call that
# does not go to the collector keeps the rule without these words, up to its next call or its end. FACTs kept and next.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ./lane_named.bend as Nm
import ./lanes_block.bend as Bl
import ./seen_law/lane_law.bend as Wl
import ./lanes_kept_rule.bend as Kr
import ./lanes_kept_next.bend as Kn
import ./lanes_kept_next_law.bend as Kl
import ./seen_law/behind.bend as Bh
import ./seen_law/asks.bend as As9
import ./seen_law/behind_law.bend as Bw
import ./lane_law.bend as Ll

def Wide(+n9: Nat, +x: Ss.Fix, +p: Bl.Where) -> Gv9.Wide:
  Bh.Behind(Wl.Of(n9, x, p))

# THE RULE of the lane p that allows no watched word. It is that of ./lanes_kept_rule.bend without the 960 words as from the first one of p
def Rule(+n9: Nat, +x: Ss.Fix, +p: Bl.Where) -> Ck.Rule:
  Gv9.rule(Wide(n9, x, p))

# the call c does not go to the collector: there is room for the words that its function asks for
def Roomy(+x: Ss.Fix, +h: Ss.Here, +c: Ss.Call) -> Data:
  {As9.Asks(As9.Call.room(Ss.Fix.bs(x), c), As9.Here.regs(h)) == False{} : Bool}

# FACT: kept of ./lanes_kept_rule.bend with this rule
def kept(+n9: Nat, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +b: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +goes: Ss.T(Rd.Call.goes(c)), +good: Ss.T(Ss.Call.is_good(c)), +tight: Bl.Lane.tight(x, p, h, zs),
  +all: Bl.Lane.all(p, h, Ss.Call.trees(c), ws), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +eb: {b == Nat.add(3n, Gc.Steps(Ss.Fix.max(x))) : Nat}, +no: Roomy(x, h, c)) -> Kr.Goal(Rule(n9, x, p), x, p, h, zs, c, ws, o, n, b, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))):
  Kr.of(Wide(n9, x, p), x, p, h, zs, c, ws, o, n, b, names, Kr.go.same(o, Wide(n9, x, p), n, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Bw.open.law(n9, x, p, h, zs, c, ws, o, n, b, fine, lanes, wf, goes, good, tight, all, names, suits, eb, no))

# FACT: Kept.next.law of ./lanes_kept_next.bend with this rule, for a call that does not go to the collector
def next(+n9: Nat, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +b: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +goes: Ss.T(Rd.Call.goes(c)), +good: Ss.T(Ss.Call.is_good(c)), +tight: Bl.Lane.tight(x, p, h, zs),
  +all: Bl.Lane.all(p, h, Ss.Call.trees(c), ws), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +eb: {b == Nat.add(3n, Gc.Steps(Ss.Fix.max(x))) : Nat}, +le: Gc.Le(b, n), +no: Roomy(x, h, c)) -> Kn.Goal(Rule(n9, x, p), x, p, h, zs, c, ws, o, n, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))):
  Kl.combine(Rule(n9, x, p), x, p, h, zs, c, ws, o, n, fine, lanes, b, le, Ll.open.law(x, p, h, zs, c, ws, o, n, b, fine, lanes, wf, goes, good, tight, all, names, suits, eb),
    Kl.view(Rule(n9, x, p), x, p, h, zs, c, ws, o, n, b, le, kept(n9, x, p, h, zs, c, ws, o, n, b, fine, lanes, wf, goes, good, tight, all, names, suits, eb, no)))
