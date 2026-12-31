# lanes: a small program that runs on three lanes
# ===============================================
#
# The premises of a trace hold together: here is one, on real code, in one memory that three lanes share. The program makes
# (1, (1, 1)). A helper gets the second component, and gives a part of it to a second helper. Both values are taken. The
# first lane has the words from 4 on, the helpers those from 20 and from 40 on.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../impl.bend as Sl
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./lanes_spec.bend as L

# What words hold
# ---------------

def Read.cell(n: Maybe<&2, Nt.Wd>, t: Nt.Cell, d: Bool, m: List<&2, Nt.Wd>, a: Nat, go: List<&2, Nt.Wd> -> Gc.Tree) -> Gc.Tree:
  match n:
    case Some{Nt.Wd.num{k}}:
      Gc.Tree.cell{t, d, go(Hp.Mem.words(k, m, a))}
    case _:
      Gc.Tree.nil{}

def Read.word(w: Nt.Wd, +m: List<&2, Nt.Wd>, go: List<&2, Nt.Wd> -> Gc.Tree) -> Gc.Tree:
  match w:
    case Nt.Wd.ptr{+t, d, +a, _}:
      Read.cell(Nt.Op.size.of(t, Nt.Mem.get(m, a)), t, d, m, a, go)
    case v:
      Gc.Tree.leaf{v}

# the trees that the words ws hold in the memory m, read from it down to the depth k
def Read(k: Nat, +m: List<&2, Nt.Wd>, ws: List<&2, Nt.Wd>) -> Gc.Tree:
  match k ws:
    case 1n+(+p) Con{w, rest}:
      Gc.Tree.con{Read.word(w, m, vs => Read(p, m, vs)), Read(p, m, rest)}
    case _ _:
      Gc.Tree.nil{}

def Has(s: Nt.State, zs: Gc.Tree, ws: List<&2, Nt.Wd>) -> Data:
  match s:
    case Nt.State{m, _, _, _, _}:
      {Read(24n, m, ws) == zs : Gc.Tree}

# The program
# -----------

def F(u: Nat) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, Nil{}, u}

def One() -> Fl.Val:
  Fl.Val.nat{1n}

def Hole() -> Fl.Val:
  Fl.Val.opq{}

def None0() -> Fl.Val:
  Fl.Val.nil{}

# the pair of a call of 2 and a call of 4; a call of 2 gives 1; the frame 3 waits for the first one. 4: the same pair of
# two calls of 2, with the frame 5. The frame 6 waits for a second one
def Blocks() -> List<&2, Fl.Block>:
  [Fl.Block{F(1n), Fl.Way.run{}, 0n, Fl.Code.push{F(3n), Nil{}, Fl.Code.jump{F(2n), Nil{}}}},
    Fl.Block{F(2n), Fl.Way.run{}, 0n, Fl.Code.ret{Fl.Atom.imm{One()}}},
    Fl.Block{F(3n), Fl.Way.frame{}, 1n, Fl.Code.push{F(6n), [Fl.Atom.loc{0n}], Fl.Code.jump{F(4n), Nil{}}}},
    Fl.Block{F(4n), Fl.Way.run{}, 0n, Fl.Code.push{F(5n), Nil{}, Fl.Code.jump{F(2n), Nil{}}}},
    Fl.Block{F(5n), Fl.Way.frame{}, 1n, Fl.Code.push{F(6n), [Fl.Atom.loc{0n}], Fl.Code.jump{F(2n), Nil{}}}},
    Fl.Block{F(6n), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.tup{Bk.Quan.Q1{}, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, Fl.Code.ret{Fl.Atom.loc{2n}}}}]

def Lo(i: Nat) -> Nt.Exp:
  Nt.Exp.loc{i}

def Hdr(n: Nat, u: Nat) -> Nt.Wd:
  Nt.Wd.hdr{n, F(u)}

# v, k: the frame of 6 with v on the frame below k, then a call of u
def Second(u: Nat) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.frame{}, [Nt.Exp.imm{Hdr(3n, 6n)}, Nt.Exp.load{Lo(1n), 1n}, Lo(0n)], Nt.Ins.jump{F(u), [Lo(2n)]}}

def First(u: Nat) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.frame{}, [Nt.Exp.imm{Hdr(2n, u)}, Lo(0n)], Nt.Ins.jump{F(2n), [Lo(1n)]}}

def Funs() -> List<&2, Nt.Fun>:
  [Nt.Fun{F(1n), 1n, First(3n)},
    Nt.Fun{F(2n), 1n, Nt.Ins.goto{Nt.Exp.load{Lo(0n), 0n}, [Nt.Exp.imm{Nt.Wd.nat{1n}}, Lo(0n)]}},
    Nt.Fun{F(3n), 2n, Second(4n)},
    Nt.Fun{F(4n), 1n, First(5n)},
    Nt.Fun{F(5n), 2n, Second(2n)},
    Nt.Fun{F(6n), 2n, Nt.Ins.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, [Nt.Exp.load{Lo(1n), 2n}, Lo(0n)],
      Nt.Ins.goto{Nt.Exp.load{Nt.Exp.load{Lo(1n), 1n}, 0n}, [Lo(2n), Nt.Exp.load{Lo(1n), 1n}]}}},
    Nt.Fun{Nt.Fn.rt{Sl.Rt.done()}, 2n, Nt.Ins.ret{Lo(0n)}}]

# The memory
# ----------

def Wds() -> Data:
  List<&2, Nt.Wd>

def Fr(a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, True{}}

def Pr(a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, True{}, a, True{}}

def N1() -> Nt.Wd:
  Nt.Wd.nat{1n}

# a lane whose next cell goes to h
def St(m: Wds(), h: Nat) -> Nt.State:
  Nt.State{m, [Nt.Wd.adr{h}], 1n, 1n, Nil{}}

def Bottom() -> Nt.Wd:
  Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}

def M0() -> Wds():
  [Nt.Wd.raw{Nil{}}, Nt.Wd.raw{Nil{}}, Bottom(), Nt.Wd.none{}]

# the first lane has pushed the frame 3
def M1() -> Wds():
  Nt.Mem.put([Hdr(2n, 3n), Fr(2n)], M0(), 4n)

# and the frame 6 with its real value
def Mine(m: Wds()) -> Wds():
  Nt.Mem.put([Hdr(3n, 6n), Fr(2n), N1()], m, 6n)

# the first helper has pushed the frame 6 with a hole; the frame 5; then the frame 6 with its real value
def H1() -> Wds():
  Nt.Mem.put([Hdr(3n, 6n), Fr(2n), Nt.Wd.opq{}], M1(), 20n)

def H2() -> Wds():
  Nt.Mem.put([Hdr(2n, 5n), Fr(20n)], H1(), 23n)

def H3() -> Wds():
  Nt.Mem.put([Hdr(3n, 6n), Fr(20n), N1()], H2(), 25n)

# the second helper has pushed the frame 6 with a hole
def Theirs(m: Wds()) -> Wds():
  Nt.Mem.put([Hdr(3n, 6n), Fr(20n), Nt.Wd.opq{}], m, 40n)

# the first helper has made its pair; and all that was written before the first lane goes on
def H4() -> Wds():
  Nt.Mem.put([N1(), N1()], Theirs(H3()), 28n)

def M2() -> Wds():
  Mine(H4())

def M3() -> Wds():
  Nt.Mem.put([N1(), Pr(28n)], M2(), 9n)

# The lanes
# ---------

def Jump(u: Nat, k: Nt.Wd, s: Nt.State) -> L.At:
  L.At{Ss.Go.jump{F(u)}, [k], s}

def Back(w: Nt.Wd, v: Nt.Wd, k: Nt.Wd, s: Nt.State) -> L.At:
  L.At{Ss.Go.goto{w}, [v, k], s}

def Run(u: Nat, fs: L.Frames()) -> Ss.Call:
  Ss.Call.block{F(u), Fl.Way.run{}, None0(), fs}

# the frame 6 that has v
def G(v: Fl.Val) -> Fl.Frame:
  Fl.Frame{F(6n), Fl.Val.con{v, None0()}}

def Ret(v: Fl.Val) -> Ss.Call:
  Ss.Call.done{v}

def Two() -> Fl.Val:
  Fl.Val.tup{Bk.Quan.Q1{}, One(), One()}

def B(u: Nat, +v: Fl.Val) -> Nc.Beside:
  Nc.Beside{Fl.Code.jump{F(u), Nil{}}, Fl.Val.con{v, None0()}, [0n], G(v), [0n, 1n], Nil{}}

# the call of 2 under the frame 5, which the second helper does; and the call of 4 under the frame 3
def Inner() -> L.Fork:
  L.Fork{1n, [0n], F(5n), None0(), [G(Hole())], None0(), One(), Nil{}, B(2n, Hole()), B(2n, One()), Run(2n, Nil{}), Run(2n, Nil{}), One()}

def Outer() -> L.Fork:
  L.Fork{1n, [0n], F(3n), None0(), Nil{}, None0(), One(), Nil{}, B(4n, Hole()), B(4n, One()), Run(4n, Nil{}), Run(4n, Nil{}), Two()}

def Go(t: L.Trace, i: Nat, d: Ss.Call, a: L.At) -> L.Trace:
  L.Trace.goes{t, 0n, 0n, i, d, a}

def Second.start() -> L.At:
  Back(Hdr(2n, 5n), Nt.Wd.opq{}, Fr(23n), St(H2(), 40n))

def Second.enters() -> L.Trace:
  Go(L.Trace.here{}, 1n, Run(2n, [G(Hole())]), Jump(2n, Fr(40n), St(Theirs(H2()), 43n)))

def Second.works() -> L.Trace:
  Go(L.Trace.here{}, 0n, Ret(One()), Back(Hdr(3n, 6n), N1(), Fr(40n), St(Theirs(H2()), 43n)))

def Helper.start() -> L.At:
  Back(Hdr(2n, 3n), Nt.Wd.opq{}, Fr(4n), St(M1(), 20n))

def Helper.enters() -> L.Trace:
  Go(L.Trace.here{}, 1n, Run(4n, [G(Hole())]), Jump(4n, Fr(20n), St(H1(), 23n)))

def Helper.offers() -> L.Trace:
  Go(Go(L.Trace.here{}, 1n, Run(2n, [Fl.Frame{F(5n), None0()}]), Jump(2n, Fr(23n), St(H2(), 25n))), 0n, Ret(One()), Back(Hdr(2n, 5n), N1(), Fr(23n), St(H2(), 25n)))

def Helper.goes() -> L.Trace:
  Go(L.Trace.here{}, 1n, Run(2n, [G(One())]), Jump(2n, Fr(25n), St(H3(), 28n)))

def Helper.takes() -> L.Trace:
  L.Trace.takes{Helper.offers(), Helper.goes(), Second.start(), Second.enters(), Second.works(), Inner(), Back(Hdr(3n, 6n), N1(), Fr(25n), St(Theirs(H3()), 28n))}

def Helper.works() -> L.Trace:
  Go(Helper.takes(), 1n, Ret(Two()), Back(Hdr(3n, 6n), Pr(28n), Fr(20n), St(H4(), 30n)))

def Lane.start() -> L.At:
  Jump(1n, Fr(2n), St(M0(), 4n))

def Lane.offers() -> L.Trace:
  Go(Go(L.Trace.here{}, 1n, Run(2n, [Fl.Frame{F(3n), None0()}]), Jump(2n, Fr(4n), St(M1(), 6n))), 0n, Ret(One()), Back(Hdr(2n, 3n), N1(), Fr(4n), St(M1(), 6n)))

def Lane.goes() -> L.Trace:
  Go(L.Trace.here{}, 1n, Run(4n, [G(One())]), Jump(4n, Fr(6n), St(Mine(M1()), 9n)))

def Lane.takes() -> L.Trace:
  L.Trace.takes{Lane.offers(), Lane.goes(), Helper.start(), Helper.enters(), Helper.works(), Outer(), Back(Hdr(3n, 6n), Pr(28n), Fr(6n), St(M2(), 9n))}

def Lane.ends() -> L.Trace:
  Go(Lane.takes(), 1n, Ret(Fl.Val.tup{Bk.Quan.Q1{}, One(), Two()}), Back(Bottom(), Pr(9n), Fr(2n), St(M3(), 11n)))

# It is a trace
# -------------

def Is(+t: L.Trace, +a: L.At, +c: Ss.Call, +base: L.Frames()) -> Type:
  L.Trace.is(Has, Blocks(), Funs(), t, a, c, base)

# the function 2 gives 1 to its frames
def gives.step(gs: L.Frames()) -> {L.Step.is_next(Fl.State.run(0n, Blocks(), Ss.Call.step(Blocks(), L.Call.over(Run(2n, Nil{}), gs)))) == True{} : Bool} &
  {Fl.State.run(1n, Blocks(), Ss.Call.step(Blocks(), L.Call.over(Run(2n, Nil{}), gs))) == Ss.Call.step(Blocks(), L.Call.over(Ret(One()), gs)) : Fl.Step}:
  match gs:
    case Nil{}:
      ({==}, {==})
    case Con{Fl.Frame{_, _}, _}:
      ({==}, {==})

def gives(+fs: L.Frames()) -> L.Goes(Blocks(), 0n, Run(2n, Nil{}), Ret(One()), fs):
  +gs => _ => gives.step(gs)

# the frame 6 that has 1 gets y, and gives the pair
def Paired(+y: Fl.Val) -> Fl.Val:
  Fl.Val.tup{Bk.Quan.Q1{}, One(), y}

def Got(+y: Fl.Val) -> Ss.Call:
  Ss.Call.block{F(6n), Fl.Way.frame{}, Fl.Val.con{y, Fl.Val.con{One(), None0()}}, Nil{}}

def Pairs(+y: Fl.Val, +gs: L.Frames()) -> Type:
  {L.Step.is_next(Fl.State.run(1n, Blocks(), Ss.Call.step(Blocks(), L.Call.over(Got(y), gs)))) == True{} : Bool} &
    {Fl.State.run(2n, Blocks(), Ss.Call.step(Blocks(), L.Call.over(Got(y), gs))) == Ss.Call.step(Blocks(), L.Call.over(Ret(Paired(y)), gs)) : Fl.Step}

def pairs.one(gs: L.Frames()) -> Pairs(One(), gs):
  match gs:
    case Nil{}:
      ({==}, {==})
    case Con{Fl.Frame{_, _}, _}:
      ({==}, {==})

def pairs.two(gs: L.Frames()) -> Pairs(Two(), gs):
  match gs:
    case Nil{}:
      ({==}, {==})
    case Con{Fl.Frame{_, _}, _}:
      ({==}, {==})

def alike(+v: Fl.Val, i: Nat, h: {Nc.Holes.has([0n], i) == False{} : Bool}) -> {Fl.Val.at(Fl.Val.con{Hole(), None0()}, i) == Fl.Val.at(Fl.Val.con{v, None0()}, i) : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      K.ft({Fl.Val.at(Fl.Val.con{Hole(), None0()}, 0n) == Fl.Val.at(Fl.Val.con{v, None0()}, 0n) : Maybe<&2, Fl.Val>}, h)
    case 1n+_:
      {==}

def makes.two(+v: Fl.Val) -> L.Makes(Blocks(), B(2n, v), Run(2n, Nil{})):
  (0n, (+f => +fs => (Fl.Code.jump{F(2n), Nil{}}, (Fl.Val.con{v, None0()}, (Nil{}, {==}))), +f => +fs => {==}))

def makes.four(+v: Fl.Val) -> L.Makes(Blocks(), B(4n, v), Run(4n, Nil{})):
  (0n, (+f => +fs => (Fl.Code.jump{F(4n), Nil{}}, (Fl.Val.con{v, None0()}, (Nil{}, {==}))), +f => +fs => {==}))

def inner.is() -> L.Fork.is(Blocks(), Inner()):
  (({==}, +i => h => alike(One(), i, h)), ({==}, ({==}, (makes.two(Hole()), makes.two(One())))))

def outer.is() -> L.Fork.is(Blocks(), Outer()):
  (({==}, +i => h => alike(One(), i, h)), ({==}, ({==}, (makes.four(Hole()), makes.four(One())))))

def second.enters() -> Is(Second.enters(), Second.start(), L.Fork.enter(Inner()), [G(Hole())]):
  (({==}, ({==}, ({==}, {==}))), ({==}, (+p => {==}, (+gs => _ => ({==}, {==}), ({==}, ({==}, ({==}, {==})))))))

def second.works() -> Is(Second.works(), L.Trace.at(Second.enters(), Second.start()), Run(2n, Nil{}), L.Fork.base(Inner())):
  (({==}, ({==}, ({==}, {==}))), ({==}, (+p => {==}, (gives([G(Hole()), G(Hole())]), ({==}, ({==}, ({==}, {==})))))))

def helper.enters() -> Is(Helper.enters(), Helper.start(), L.Fork.enter(Outer()), Nil{}):
  (({==}, ({==}, ({==}, {==}))), ({==}, (+p => {==}, (+gs => _ => ({==}, {==}), ({==}, ({==}, ({==}, {==})))))))

def Helper.base() -> L.Frames():
  [G(Hole())]

def helper.offers() -> Is(Helper.offers(), L.Trace.at(Helper.enters(), Helper.start()), Run(4n, Nil{}), Helper.base()):
  ((({==}, ({==}, ({==}, {==}))), ({==}, (+p => {==}, (+gs => _ => ({==}, {==}), ({==}, ({==}, ({==}, {==}))))))),
    ({==}, (+p => {==}, (gives([Fl.Frame{F(5n), None0()}, G(Hole())]), ({==}, ({==}, ({==}, {==})))))))

def helper.goes() -> Is(Helper.goes(), L.Trace.at(Helper.offers(), L.Trace.at(Helper.enters(), Helper.start())), L.Fork.back(Inner()), Helper.base()):
  (({==}, ({==}, ({==}, {==}))), ({==}, (+p => {==}, (+gs => _ => ({==}, {==}), ({==}, ({==}, ({==}, {==})))))))

def one.crosses() -> L.Crosses(Back(Hdr(3n, 6n), N1(), Fr(25n), St(Theirs(H3()), 28n)), One()):
  (Nil{}, ({==}, {==}))

def helper.takes() -> Is(Helper.takes(), L.Trace.at(Helper.enters(), Helper.start()), Run(4n, Nil{}), Helper.base()):
  (helper.offers(), ({==}, (helper.goes(), ({==}, (second.enters(), ({==}, (second.works(), ({==}, (inner.is(), (({==}, ({==}, ({==}, {==}))), one.crosses()))))))))))

def helper.works() -> Is(Helper.works(), L.Trace.at(Helper.enters(), Helper.start()), Run(4n, Nil{}), Helper.base()):
  (helper.takes(), ({==}, (+p => {==}, (+gs => _ => pairs.one(gs), ({==}, ({==}, ({==}, {==})))))))

def lane.offers() -> Is(Lane.offers(), Lane.start(), Run(1n, Nil{}), Nil{}):
  ((({==}, ({==}, ({==}, {==}))), ({==}, (+p => {==}, (+gs => _ => ({==}, {==}), ({==}, ({==}, ({==}, {==}))))))),
    ({==}, (+p => {==}, (gives([Fl.Frame{F(3n), None0()}]), ({==}, ({==}, ({==}, {==})))))))

def lane.goes() -> Is(Lane.goes(), L.Trace.at(Lane.offers(), Lane.start()), L.Fork.back(Outer()), Nil{}):
  (({==}, ({==}, ({==}, {==}))), ({==}, (+p => {==}, (+gs => _ => ({==}, {==}), ({==}, ({==}, ({==}, {==})))))))

# the pair of the helper is in two cells of its own piece
def two.crosses() -> L.Crosses(Back(Hdr(3n, 6n), Pr(28n), Fr(6n), St(M2(), 9n)), Two()):
  ([Gc.Spot{28n, 2n}], ({==}, ({==}, ({==}, ({==}, Inr{Inl{(Inl{({==}, {==})}, (({==}, {==}), (({==}, {==}), Unit{})))}})))))

def lane.takes() -> Is(Lane.takes(), Lane.start(), Run(1n, Nil{}), Nil{}):
  (lane.offers(), ({==}, (lane.goes(), ({==}, (helper.enters(), ({==}, (helper.works(), ({==}, (outer.is(), (({==}, ({==}, ({==}, {==}))), two.crosses()))))))))))

# LAW: the premises of a trace hold together, where a lane takes the value of a helper that took one itself
def lane.ends() -> Is(Lane.ends(), Lane.start(), Run(1n, Nil{}), Nil{}):
  (lane.takes(), ({==}, (+p => {==}, (+gs => _ => pairs.two(gs), ({==}, ({==}, ({==}, {==})))))))

# and its last word holds (1, (1, 1))
def lane.done() -> {L.Trace.call(Lane.ends(), Run(1n, Nil{})) == Ss.Call.done{Fl.Val.tup{Bk.Quan.Q1{}, One(), Two()}} : Ss.Call}:
  {==}
