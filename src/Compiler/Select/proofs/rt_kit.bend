# selection: a call of a function of the runtime
# ==============================================
#
# What the proofs of the runtime's helpers (rt_*.bend) share.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr

# Calls
# -----

def code.if(-ok: Bool, -c: Nt.Ins, h: Ss.T(ok)) -> {Nt.Fun.code.if(ok, c) == Some{c} : Maybe<&2, Nt.Ins>}:
  %Equal.sym(Bool, ok, True{}, h) : {Nt.Fun.code.if(_, c) == Some{c} : Maybe<&2, Nt.Ins>}
  {==}

# a function f of as many words as it gets runs its code
def fn.run(+n: Nat, +f: Nt.Fn, +k: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, len: Ss.T(Nat.is_eq(k, List.length(&2, Nt.Wd, ws)))) ->
  {Gc.Fn.run(n, f, ws, s, fs) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, k, c}}, found) : {Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), d => Nt.Ins.run(n, d, ws, s, fs)) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code.if(Nat.is_eq(k, List.length(&2, Nt.Wd, ws)), c), Some{c}, code.if(Nat.is_eq(k, List.length(&2, Nt.Wd, ws)), c, len)) : {Nt.Res.code(_, d => Nt.Ins.run(n, d, ws, s, fs)) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}
  {==}

# Expressions
# -----------

def exp.loc(h: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, -w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def exp.imm(h: Ss.Here, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

# a test of the word w that e gives
def test.one(h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, -b: Bool, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.test(Ss.Here.state(h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{w}, g) : {Nt.Exp.test.run(o, _, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}
      t

# a choice between a and c, by a test that gives b
def exp.pick(h: Ss.Here, b: Bool, +o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, t: {Nt.State.test(Ss.Here.state(h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.if{o, e, Sl.Exp.any(), a, c}, ls) == Nt.State.exp(Ss.Here.state(h), Bool.pick(Nt.Exp, b, a, c), ls) : Maybe<&2, Nt.Wd>}:
  match h b:
    case Ss.Here{+m, +r, +g0, _, _} True{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r, g0), o, e, Sl.Exp.any(), ls), Some{True{}}, t) :
        {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r, g0), a, ls), Nt.State.exp(Hp.State.of(m, r, g0), c, ls)) == Nt.State.exp(Hp.State.of(m, r, g0), a, ls) : Maybe<&2, Nt.Wd>}
      {==}
    case Ss.Here{+m, +r, +g0, _, _} False{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r, g0), o, e, Sl.Exp.any(), ls), Some{False{}}, t) :
        {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r, g0), a, ls), Nt.State.exp(Hp.State.of(m, r, g0), c, ls)) == Nt.State.exp(Hp.State.of(m, r, g0), c, ls) : Maybe<&2, Nt.Wd>}
      {==}

# Lists
# -----

# the cell of a list of at least two values
def List.cell(x: Gc.Tree, y: Gc.Tree) -> Gc.Tree:
  Re.Cell.tree(Nt.Cell.con{}, False{}, Re.Pair.trees(x, y))

# a list b that is not the end follows the value with the tree x
def list.case(b: Fl.Val, -x: Gc.Tree, -y: Gc.Tree) -> Gc.Alt({b == Fl.Val.nil{} : Fl.Val}, {Re.List.tree(b, x, y) == List.cell(x, y) : Gc.Tree}):
  match b:
    case Fl.Val.nil{}:
      Inl{{==}}
    case Fl.Val.lab{_}:
      Inr{{==}}
    case Fl.Val.rfl{}:
      Inr{{==}}
    case Fl.Val.opq{}:
      Inr{{==}}
    case Fl.Val.tup{_, _, _}:
      Inr{{==}}
    case Fl.Val.ctor{_, _}:
      Inr{{==}}
    case Fl.Val.nat{_}:
      Inr{{==}}
    case Fl.Val.u32{_}:
      Inr{{==}}
    case Fl.Val.word{_, _}:
      Inr{{==}}
    case Fl.Val.odd{_}:
      Inr{{==}}
    case Fl.Val.fun{_, _}:
      Inr{{==}}
    case Fl.Val.exp{_, _}:
      Inr{{==}}
    case Fl.Val.con{_, _}:
      Inr{{==}}
