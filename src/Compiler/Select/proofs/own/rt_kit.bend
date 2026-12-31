# rt_kit.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../impl.bend as Sl
import ../rt_kit.bend as Me9
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../sim_heap.bend as Sh
import ./sim_heap.bend as ShQ
import ../../../Native/proofs/view.bend as Nv
import ../sim_run.bend as Sr
import ../rel.bend as Re

def exp.loc(+own9: Ow.Own, h: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, -w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def exp.imm(+own9: Ow.Own, h: Ss.Here, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def test.one(+own9: Ow.Own, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, -b: Bool, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.test(SsQ.Here.state(own9, h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), e, ls), Some{w}, g) : {Nt.Exp.test.run(o, _, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}
      t

def test.two(+own9: Ow.Own, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, -b: Maybe<&2, Bool>, g1: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(SsQ.Here.state(own9, h), f, ls) == Some{y} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, y) == b : Maybe<&2, Bool>}) -> {Nt.State.test(SsQ.Here.state(own9, h), o, e, f, ls) == b : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), e, ls), Some{w}, g1) : {Nt.Exp.test.run(o, _, Nt.State.exp(Ow.state(own9, m, r, g0), f, ls)) == b : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), f, ls), Some{y}, g2) : {Nt.Exp.test.run(o, Some{w}, _) == b : Maybe<&2, Bool>}
      t

def exp.op(+own9: Ow.Own, h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, -v: Maybe<&2, Nt.Wd>, g1: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(SsQ.Here.state(own9, h), f, ls) == Some{y} : Maybe<&2, Nt.Wd>},
  t: {Nt.Op.run(o, w, y) == v : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.op{o, e, f}, ls) == v : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), e, ls), Some{w}, g1) : {Nt.Exp.op.run(o, _, Nt.State.exp(Ow.state(own9, m, r, g0), f, ls)) == v : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), f, ls), Some{y}, g2) : {Nt.Exp.op.run(o, Some{w}, _) == v : Maybe<&2, Nt.Wd>}
      t

def exp.pick(+own9: Ow.Own, h: Ss.Here, b: Bool, +o: Nt.Test, +e: Nt.Exp, +a: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, t: {Nt.State.test(SsQ.Here.state(own9, h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.if{o, e, Sl.Exp.any(), a, c}, ls) == Nt.State.exp(SsQ.Here.state(own9, h), Bool.pick(Nt.Exp, b, a, c), ls) : Maybe<&2, Nt.Wd>}:
  match h b:
    case Ss.Here{+m, +r, +g0, _, _} True{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Ow.state(own9, m, r, g0), o, e, Sl.Exp.any(), ls), Some{True{}}, t) :
        {Nt.Exp.if.run(_, Nt.State.exp(Ow.state(own9, m, r, g0), a, ls), Nt.State.exp(Ow.state(own9, m, r, g0), c, ls)) == Nt.State.exp(Ow.state(own9, m, r, g0), a, ls) : Maybe<&2, Nt.Wd>}
      {==}
    case Ss.Here{+m, +r, +g0, _, _} False{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Ow.state(own9, m, r, g0), o, e, Sl.Exp.any(), ls), Some{False{}}, t) :
        {Nt.Exp.if.run(_, Nt.State.exp(Ow.state(own9, m, r, g0), a, ls), Nt.State.exp(Ow.state(own9, m, r, g0), c, ls)) == Nt.State.exp(Ow.state(own9, m, r, g0), c, ls) : Maybe<&2, Nt.Wd>}
      {==}

def after.join(+own9: Ow.Own, +a: Nat, +b: Nat, h: Ss.Here, k: Ss.Here, j: Ss.Here, one: SsQ.Here.after(own9, a, h, k), two: SsQ.Here.after(own9, b, k, j)) -> SsQ.Here.after(own9, Nat.add(a, b), h, j):
  match h k j one two:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2} Ss.Here{+o, +t, +u, +new3, +old3} Tuple{ka, Tuple{ga, Tuple{+c, Tuple{+ra, la}}}} Tuple{kb, Tuple{gb, Tuple{+d, Tuple{rb, lb}}}}:
      (Ow.keeps.trans(own9, m, new, old, n, new2, old2, o, new3, old3, ka, kb), (Ah.asked.trans(g, i, u, ga, gb), (d,
        (Equal.trans(Gc.Regs, t, Hp.Regs.at(s, d), Hp.Regs.at(r, d), rb, (%Equal.sym(Gc.Regs, s, Hp.Regs.at(r, c), ra) : {Hp.Regs.at(_, d) == Hp.Regs.at(r, d) : Gc.Regs}; Me9.at.twice(r, c, d) : {Hp.Regs.at(s, d) == Hp.Regs.at(r, d) : Gc.Regs})),
          Me9.sum.le(a, b, Gc.Regs.hp(r), c, d, la, (%Me9.at.hp(r, c) : Gc.Le(d, Nat.add(b, _)); %ra : Gc.Le(d, Nat.add(b, Gc.Regs.hp(_))); lb : Gc.Le(d, Nat.add(b, c))))))))

def after.up(+own9: Ow.Own, +a: Nat, h: Ss.Here, k: Ss.Here, one: SsQ.Here.after(own9, 0n, h, k)) -> SsQ.Here.after(own9, a, h, k):
  match h k one:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, _, _, _, _} Tuple{keeps, Tuple{e, Tuple{+b, Tuple{s, l}}}}:
      (keeps, (e, (b, (s, K.le.trans(b, Gc.Regs.hp(r), Nat.add(a, Gc.Regs.hp(r)), l, Sh.le.up(a, Gc.Regs.hp(r)))))))

def gives.eq(+own9: Ow.Own, -x: Ss.Fix, -a: Nat, -h: Ss.Here, -z: Gc.Tree, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: SsQ.Gives(own9, x, a, h, z, q)) -> SsQ.Gives(own9, x, a, h, z, r):
  %Equal.sym(Nt.Res, r, q, e) : SsQ.Gives(own9, x, a, h, z, _)
  g

def gives.old(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, live: SsQ.Here.live(own9, x, h), holds: SsQ.Here.holds(own9, h, z, w)) -> SsQ.Gives(own9, x, a, h, z, Nt.Res.ret{w, SsQ.Here.state(own9, h)}):
  (w, (h, ({==}, (live, (after.up(own9, a, h, h, ShQ.after.refl(own9, h)), holds)))))

def gives.after(+own9: Ow.Own, -x: Ss.Fix, +a: Nat, +b: Nat, +h: Ss.Here, +k: Ss.Here, -z: Gc.Tree, -r: Nt.Res, one: SsQ.Here.after(own9, a, h, k), g: SsQ.Gives(own9, x, b, k, z, r)) -> SsQ.Gives(own9, x, Nat.add(a, b), h, z, r):
  (+w, (+j, (e, (live, (two, holds))))) = g
  (w, (j, (e, (live, (after.join(own9, a, b, h, k, j, one, two), holds)))))

def Cell.go(+own9: Ow.Own, +x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree) -> Type:
  @+w: Nt.Wd -> @+k: Ss.Here -> SsQ.Here.live(own9, x, k) -> SsQ.Here.after(own9, Nv.Wds.length(ws), h, k) -> SsQ.Here.holds(own9, k, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    SsQ.Gives(own9, x, b, k, z, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)))

def cell.goes(+own9: Ow.Own, +x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQ.Made.here(own9, x, h, t, ws, zs), go: Cell.go(own9, x, b, n, t, c, ls, h, ws, zs, z)) ->
  SsQ.Gives(own9, x, Nat.add(Nv.Wds.length(ws), b), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  (+w, (+k, (e, (live, (+after, holds))))) = made
  gives.eq(own9, x, Nat.add(Nv.Wds.length(ws), b), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)),
    Sr.run.cell(n, t, es, c, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), ws, w, SsQ.Here.state(own9, k), exps, e), gives.after(own9, x, Nv.Wds.length(ws), b, h, k, z, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)), after, go(w, k, live, after, holds)))

def cell.last(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, all: SsQ.Here.all(own9, h, zs, ws), +fr9: Ow.Fresh(own9, t, zs), shape: Hp.Cell.shape(t, ws), room: Ss.Here.room(h, Nv.Wds.length(ws)),
  +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == z : Gc.Tree}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  SsQ.Gives(own9, x, Nv.Wds.length(ws), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  %K.add.zero(Nv.Wds.length(ws)) : SsQ.Gives(own9, x, _, h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)))
  cell.goes(own9, x, 0n, n, t, es, Nt.Ins.ret{Nt.Exp.loc{i}}, ls, h, ws, zs, z, exps, ShQ.cell(own9, x, fine, h, live, t, ws, zs, all, fr9, shape, room),
    +w => +k => +live2 => +after => +holds => gives.eq(own9, x, 0n, k, z, Nt.Ins.run(n, Nt.Ins.ret{Nt.Exp.loc{i}}, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)), Nt.Res.ret{w, SsQ.Here.state(own9, k)},
      Sr.run.ret(n, Nt.Exp.loc{i}, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x), w, exp.loc(own9, k, i, Nt.Wds.snoc(ls, w), w, get(w))), gives.old(own9, x, 0n, k, z, w, live2, (%tree : SsQ.Here.holds(own9, k, _, w); holds : SsQ.Here.holds(own9, k, z, w)))))

def exps.nil(+own9: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>) -> {Nt.State.exps(SsQ.Here.state(own9, h), Nil{}, ls) == Some{Nil{}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def exps.con(+own9: Ow.Own, h: Ss.Here, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, a: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, b: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Nt.State.exps(SsQ.Here.state(own9, h), Con{e, es}, ls) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{+m, +r, +g, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g), e, ls), Some{w}, a) : {Nt.Wds.cons(_, Nt.State.exps(Ow.state(own9, m, r, g), es, ls)) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(Ow.state(own9, m, r, g), es, ls), Some{ws}, b) : {Nt.Wds.cons(Some{w}, _) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

def exps.two(+own9: Ow.Own, h: Ss.Here, +a: Nt.Exp, +b: Nt.Exp, +ls: List<&2, Nt.Wd>, +v: Nt.Wd, +w: Nt.Wd, ea: {Nt.State.exp(SsQ.Here.state(own9, h), a, ls) == Some{v} : Maybe<&2, Nt.Wd>}, eb: {Nt.State.exp(SsQ.Here.state(own9, h), b, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(SsQ.Here.state(own9, h), [a, b], ls) == Some{[v, w]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{+m, +r, +g, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g), a, ls), Some{v}, ea) : {Nt.Wds.cons(_, Nt.Wds.cons(Nt.State.exp(Ow.state(own9, m, r, g), b, ls), Some{Nil{}})) == Some{[v, w]} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g), b, ls), Some{w}, eb) : {Nt.Wds.cons(Some{v}, Nt.Wds.cons(_, Some{Nil{}})) == Some{[v, w]} : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

def all.two(+own9: Ow.Own, h: Ss.Here, -y: Gc.Tree, -z: Gc.Tree, -v: Nt.Wd, -w: Nt.Wd, a: SsQ.Here.holds(own9, h, y, v), b: SsQ.Here.holds(own9, h, z, w)) -> SsQ.Here.all(own9, h, Re.Pair.trees(y, z), [v, w]):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (a, (b, Unit{}))

def ptr.alt(+own9: Ow.Own, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +j: Nat, +uj: Bool, o: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, Nt.Wd.ptr{t, d, j, uj}), Ow.Cell(own9, t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, uj}))) -> Ow.Cell(own9, t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, uj}):
  match o:
    case Inl{Tuple{_, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{e, _}}}}}}}:
      K.ft(Ow.Cell(own9, t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, uj}), Equal.cong(Nt.Wd, Bool, w => Me9.Is.ptr(w), Nt.Wd.ptr{t, d, j, uj}, Nt.Wd.arr{a, s, k, u}, e))
    case Inr{c}:
      c

def ptr.cell(+own9: Ow.Own, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +j: Nat, +uj: Bool, h: Ow.Holds(own9, Gc.Tree.cell{t, d, zs}, m, new, old, Nt.Wd.ptr{t, d, j, uj})) -> Ow.Cell(own9, t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, uj}):
  ptr.alt(own9, t, d, zs, m, new, old, j, uj, Ow.open(own9, t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, uj}, h))
