# rt_kit.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ./own_sim_heap.bend as ShQ0
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as Me0
import ./plain_sim_run.bend as Sr0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K

def exp.loc(+own9: Ow.Own, h: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, -w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def exp.imm(+own9: Ow.Own, h: Ss.Here, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def test.one(+own9: Ow.Own, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, -b: Bool, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Gv9.State.test(own9, SsQ.Here.state(own9, h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), e, ls), Some{w}, g) : {Nt.Exp.test.run(o, _, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}
      t

def test.two(+own9: Ow.Own, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, -b: Maybe<&2, Bool>, g1: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g2: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), f, ls) == Some{y} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, y) == b : Maybe<&2, Bool>}) -> {Gv9.State.test(own9, SsQ.Here.state(own9, h), o, e, f, ls) == b : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), e, ls), Some{w}, g1) : {Nt.Exp.test.run(o, _, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), f, ls)) == b : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), f, ls), Some{y}, g2) : {Nt.Exp.test.run(o, Some{w}, _) == b : Maybe<&2, Bool>}
      t

def exp.op(+own9: Ow.Own, h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, -v: Maybe<&2, Nt.Wd>, g1: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g2: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), f, ls) == Some{y} : Maybe<&2, Nt.Wd>},
  t: {Nt.Op.run(o, w, y) == v : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.op{o, e, f}, ls) == v : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), e, ls), Some{w}, g1) : {Nt.Exp.op.run(o, _, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), f, ls)) == v : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), f, ls), Some{y}, g2) : {Nt.Exp.op.run(o, Some{w}, _) == v : Maybe<&2, Nt.Wd>}
      t

def exp.pick(+own9: Ow.Own, h: Ss.Here, b: Bool, +o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, t: {Gv9.State.test(own9, SsQ.Here.state(own9, h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}) ->
  {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.if{o, e, Sl.Exp.any(), a, c}, ls) == Gv9.State.exp(own9, SsQ.Here.state(own9, h), Bool.pick(Nt.Exp, b, a, c), ls) : Maybe<&2, Nt.Wd>}:
  match h b:
    case Ss.Here{+m, +r, +g0, _, _} True{}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, Ow.state(own9, m, r, g0), o, e, Sl.Exp.any(), ls), Some{True{}}, t) :
        {Nt.Exp.if.run(_, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), a, ls), Gv9.State.exp(own9, Ow.state(own9, m, r, g0), c, ls)) == Gv9.State.exp(own9, Ow.state(own9, m, r, g0), a, ls) : Maybe<&2, Nt.Wd>}
      {==}
    case Ss.Here{+m, +r, +g0, _, _} False{}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, Ow.state(own9, m, r, g0), o, e, Sl.Exp.any(), ls), Some{False{}}, t) :
        {Nt.Exp.if.run(_, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), a, ls), Gv9.State.exp(own9, Ow.state(own9, m, r, g0), c, ls)) == Gv9.State.exp(own9, Ow.state(own9, m, r, g0), c, ls) : Maybe<&2, Nt.Wd>}
      {==}

def Cell.go(+own9: Ow.Own, +x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree) -> Type:
  @+w: Nt.Wd -> @+k: Ss.Here -> SsQ.Here.live(own9, x, k) -> SsQ.Here.after(own9, Nv.Wds.length(ws), h, k) -> SsQ.Here.holds(own9, k, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    SsQ.Gives(own9, x, b, k, z, Gv9.Ins.run(own9, n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)))

def cell.goes(+own9: Ow.Own, +x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQ0.Made.here(own9, x, h, t, ws, zs), go: Cell.go(own9, x, b, n, t, c, ls, h, ws, zs, z)) ->
  SsQ.Gives(own9, x, Nat.add(Nv.Wds.length(ws), b), h, z, Gv9.Ins.run(own9, n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  (+w, (+k, (e, (live, (+after, holds))))) = made
  Me0.gives.eq(own9, x, Nat.add(Nv.Wds.length(ws), b), h, z, Gv9.Ins.run(own9, n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Gv9.Ins.run(own9, n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)),
    Sr0.run.cell(own9, n, t, es, c, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), ws, w, SsQ.Here.state(own9, k), exps, e), Me0.gives.after(own9, x, Nv.Wds.length(ws), b, h, k, z, Gv9.Ins.run(own9, n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)), after, go(w, k, live, after, holds)))

def cell.last(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, all: SsQ.Here.all(own9, h, zs, ws), +fr9: Ow.Fresh(own9, t, zs), shape: Hp.Cell.shape(t, ws), room: Ss.Here.room(h, Nv.Wds.length(ws)),
  +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == z : Gc.Tree}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  SsQ.Gives(own9, x, Nv.Wds.length(ws), h, z, Gv9.Ins.run(own9, n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  %K.add.zero(Nv.Wds.length(ws)) : SsQ.Gives(own9, x, _, h, z, Gv9.Ins.run(own9, n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)))
  cell.goes(own9, x, 0n, n, t, es, Nt.Ins.ret{Nt.Exp.loc{i}}, ls, h, ws, zs, z, exps, ShQ0.cell(own9, x, fine, h, live, t, ws, zs, all, fr9, shape, room),
    +w => +k => +live2 => +after => +holds => Me0.gives.eq(own9, x, 0n, k, z, Gv9.Ins.run(own9, n, Nt.Ins.ret{Nt.Exp.loc{i}}, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)), Nt.Res.ret{w, SsQ.Here.state(own9, k)},
      Sr0.run.ret(own9, n, Nt.Exp.loc{i}, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x), w, exp.loc(own9, k, i, Nt.Wds.snoc(ls, w), w, get(w))), Me0.gives.old(own9, x, 0n, k, z, w, live2, (%tree : SsQ.Here.holds(own9, k, _, w); holds : SsQ.Here.holds(own9, k, z, w)))))

def exps.nil(+own9: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>) -> {Gv9.State.exps(own9, SsQ.Here.state(own9, h), Nil{}, ls) == Some{Nil{}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def exps.con(+own9: Ow.Own, h: Ss.Here, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, a: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, b: {Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Gv9.State.exps(own9, SsQ.Here.state(own9, h), Con{e, es}, ls) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{+m, +r, +g, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g), e, ls), Some{w}, a) : {Nt.Wds.cons(_, Gv9.State.exps(own9, Ow.state(own9, m, r, g), es, ls)) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Gv9.State.exps(own9, Ow.state(own9, m, r, g), es, ls), Some{ws}, b) : {Nt.Wds.cons(Some{w}, _) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

def exps.two(+own9: Ow.Own, h: Ss.Here, +a: Nt.Exp, +b: Nt.Exp, +ls: List<&2, Nt.Wd>, +v: Nt.Wd, +w: Nt.Wd, ea: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), a, ls) == Some{v} : Maybe<&2, Nt.Wd>}, eb: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), b, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.State.exps(own9, SsQ.Here.state(own9, h), [a, b], ls) == Some{[v, w]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{+m, +r, +g, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g), a, ls), Some{v}, ea) : {Nt.Wds.cons(_, Nt.Wds.cons(Gv9.State.exp(own9, Ow.state(own9, m, r, g), b, ls), Some{Nil{}})) == Some{[v, w]} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g), b, ls), Some{w}, eb) : {Nt.Wds.cons(Some{v}, Nt.Wds.cons(_, Some{Nil{}})) == Some{[v, w]} : Maybe<&2, List<&2, Nt.Wd>>}
      {==}
