# Link: a program from nothing
# ============================
#
# Parts.linked is one step from the empty program. What it is, one field after the other,
# without ever going through its tree of pages: the depth of the tree is a variable here.

import Base
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_labels.bend as La

# The step
# --------

def step.if(b: Bool, +l: Lk.Linked, +m: Lk.Linked, +es: List<&2, Lk.Edit>, +deep: Nat, h: {b == True{} : Bool}) -> {Lk.Step.if(b, l, m, es, deep) == Lk.Step.on(l, m, es, deep) : Lk.Step}:
  %Equal.sym(Bool, b, True{}, h) : {Lk.Step.if(_, l, m, es, deep) == Lk.Step.on(l, m, es, deep) : Lk.Step}
  {==}

def or.first(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

# a step from a program without functions
def step.on(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, h: {Nat.is_eq(Lk.Linked.count(l), 0n) == True{} : Bool}) -> {Lk.Linked.step(l, rt, es) == Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()) : Lk.Step}:
  step.if(Bool.or(Nat.is_eq(Lk.Linked.count(l), 0n), Lk.Layout.is_eq(Lk.Linked.layout(l), Lk.Linked.layout(Lk.Linked.edited(l, rt, es)))), l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth(),
    or.first(Nat.is_eq(Lk.Linked.count(l), 0n), Lk.Layout.is_eq(Lk.Linked.layout(l), Lk.Linked.layout(Lk.Linked.edited(l, rt, es))), h))

# the program of the parts ps, but for its pages and its numbers
def Bare(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> Lk.Linked:
  Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))

def First(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +deep: Nat) -> Lk.Linked:
  Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Bare(rt, ps), Nb.Parts.edits(ps), deep))

# FACT
def first.is(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Nb.Parts.linked(rt, ps) == First(rt, ps, Lk.Pages.depth()) : Lk.Linked}:
  Equal.cong(Lk.Step, Lk.Linked, s => Lk.Step.linked(s), Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Lk.Step.on(Lk.Linked.empty(), Bare(rt, ps), Nb.Parts.edits(ps), Lk.Pages.depth()),
    step.on(Lk.Linked.empty(), rt, Nb.Parts.edits(ps), {==}))

# Labels
# ------

def on.labels(+o: Lk.Linked, l: Lk.Linked, +es: List<&2, Lk.Edit>, +deep: Nat) -> {Lk.Linked.labels(Lk.Step.linked(Lk.Step.on(o, l, es, deep))) == Lk.Linked.labels(l) : Lk.Labels}:
  match l:
    case Lk.Linked{+rt, +ms, +ls, +n, +t}:
      {==}

# the operations of the parts ps, then r
def Parts.ops(ps: List<&2, Nb.Part>, r: La.Ops()) -> La.Ops():
  match ps:
    case Nil{}:
      r
    case Con{Nb.Part{_, o}, rest}:
      Parts.ops(rest, La.More(Lk.Obj.labels(o), r))

# those of the program
def Program.ops(rt: Ob.Obj, ps: List<&2, Nb.Part>) -> La.Ops():
  La.More(Lk.Obj.labels(rt), Parts.ops(ps, Nil{}))

def parts.ops(ps: List<&2, Nb.Part>, +r: La.Ops()) -> {Lk.Edits.labels(Nb.Parts.edits(ps), La.Run(r)) == La.Run(Parts.ops(ps, r)) : Lk.Labels}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{_, +o}, +rest}:
      %La.run.more(Lk.Obj.labels(o), r) : {Lk.Edits.labels(Nb.Parts.edits(rest), _) == La.Run(Parts.ops(rest, La.More(Lk.Obj.labels(o), r))) : Lk.Labels}
      parts.ops(rest, La.More(Lk.Obj.labels(o), r))

def bare.labels(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Lk.Linked.labels(Bare(rt, ps)) == La.Run(Program.ops(rt, ps)) : Lk.Labels}:
  %Equal.sym(Lk.Labels, La.Run(Program.ops(rt, ps)), Lk.Labels.more(Lk.Obj.labels(rt), La.Run(Parts.ops(ps, Nil{}))), La.run.more(Lk.Obj.labels(rt), Parts.ops(ps, Nil{}))) : {Lk.Linked.labels(Bare(rt, ps)) == _ : Lk.Labels}
  %parts.ops(ps, Nil{}) : {Lk.Linked.labels(Bare(rt, ps)) == Lk.Labels.more(Lk.Obj.labels(rt), _) : Lk.Labels}
  {==}

# FACT: the labels of a program are those after its operations
def first.labels(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Lk.Linked.labels(Nb.Parts.linked(rt, ps)) == La.Run(Program.ops(rt, ps)) : Lk.Labels}:
  %Equal.sym(Lk.Linked, Nb.Parts.linked(rt, ps), First(rt, ps, Lk.Pages.depth()), first.is(rt, ps)) : {Lk.Linked.labels(_) == La.Run(Program.ops(rt, ps)) : Lk.Labels}
  Equal.trans(Lk.Labels, Lk.Linked.labels(First(rt, ps, Lk.Pages.depth())), Lk.Linked.labels(Bare(rt, ps)), La.Run(Program.ops(rt, ps)), on.labels(Lk.Linked.empty(), Bare(rt, ps), Nb.Parts.edits(ps), Lk.Pages.depth()), bare.labels(rt, ps))
