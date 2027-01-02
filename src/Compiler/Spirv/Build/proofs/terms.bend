# names for the terms that the proofs of this area write again and again

import Base
import ../../../Select/impl.bend as Im
import ../../../Native/impl.bend as Im2
import ../../../Build/program.bend as Pr
import ../../Code/impl.bend as Im3
import ../../Link/impl.bend as Im4
import ../../../Flow/impl.bend as Im5
import ../../../../Book/impl.bend as Im6
import ../../../Flow/spec.bend as Sp
import ../../../Build/impl.bend as Im7
import ../../../Naive/impl.bend as Im8
import ../../../Code/impl.bend as Im9
import ../../../../Program/impl.bend as Im10
import ../../Machine/impl.bend as Im11
import ../../Link/spec.bend as Sp2
import ../../../Names/impl.bend as Im12
import ../../../Flat/impl.bend as Im13
import ../../../Runtime/impl.bend as Im14

def pick.of2(+most_c: U32) -> U32:
  Bool.pick(U32, U32.is_lt(most_c, 16777216), most_c, 16777215)

def mul.of2(ds: List<&2, Im6.Def>) -> Nat:
  Nat.mul(256n, Im10.Form.size.defs(ds))

def append.of4(ws: List<&2, Im3.Word32>, rs: List<&2, Im3.Word32>) -> List<&2,  Im3.Word32>:
  List.append(&2, Im3.Word32, ws, rs)

def are_of.rt(rest: List<&2, Im2.Fun>, u: Nat) -> Bool:
  Im2.Fun.are_of(rest, Im2.Home.rt{}, 1n+u)

def bodies.each(bs: List<&2, Im5.Block>) -> List<&2, Im3.Body>:
  Sp2.Funs.bodies(Im.Blocks.each(bs), Nil{})

def let.flag(l: Nat, c: Im2.Ins) -> Im2.Ins:
  Im2.Ins.let{Im.Exp.flag(Im2.Exp.loc{l}), c}

def Put.cell(y: Im2.Exp, u: Nat, p1: Im3.Out) -> Im3.Out:
  Im3.Put(Im11.Op.cell{}, Im3.Exp.ref(y, True{}, u), Im3.Ref.any{}, 1n, p1)

def bodies.of(y: Im14.Layout) -> List<&2, Im3.Body>:
  Sp2.Funs.bodies(Im14.Runtime.funs.of(y), Nil{})

def need.put(+es: List<&2, Im2.Exp>, +i: Nat, r: Im3.Out) -> Im3.Out:
  Im3.Exps.need(es, i, Im3.Fields.put(es, 0n, i, r))

def Put.return(e: Im2.Exp, t: Nat, r: Im3.Out) -> Im3.Out:
  Im3.Put(Im11.Op.return{}, Im3.Exp.ref(e, True{}, t), Im3.Ref.any{}, 0n, r)

def sub.of2(a2: U32, my: Im3.Mode) -> U32:
  U32.sub(U32.add(a2, Im3.Mode.size(my)), 4)

def top.bodies(rs: List<&2, Im2.Fun>) -> Nat:
  Im4.Bodies.top(Sp2.Funs.bodies(rs, Nil{}), 0n)

def append.of3(then: List<&2, Im5.Block>, bs: List<&2, Im5.Block>) -> List<&2,  Im5.Block>:
  List.append(&2, Im5.Block, then, Im13.Blocks.rev(bs, Nil{}))

def fun.pap(j: List<&2, Word(8n)>, q: Bool, env: Im13.Env(), a: Im9.Atom) -> Im5.Op:
  Im5.Op.fun{Im13.Fn.pap(j, q), [Im13.Atom.flat(env, a)]}

def Last.goto(g: Im2.Exp, t: Nat, n0: Im3.Word32, r: Im3.Out) -> Im3.Out:
  Im3.Last(Im11.Op.goto{}, Im3.Exp.ref(g, False{}, t), Im3.Ref.any{}, 0n, n0, r)

def Last.jump_one(x: Im2.Exp, t: Nat, i: Nat, f: Im3.Word32, r: Im3.Out) -> Im3.Out:
  Im3.Last(Im11.Op.jump_one{}, Im3.Exp.ref(x, False{}, t), Im3.Ref.any{}, i, f, r)

def Last.goto_one(g: Im2.Exp, t: Nat, y: Im2.Exp, u: Nat, i: Nat, n0: Im3.Word32, r: Im3.Out) -> Im3.Out:
  Im3.Last(Im11.Op.goto_one{}, Im3.Exp.ref(g, False{}, t), Im3.Exp.ref(y, False{}, u), i, n0, r)

def is_eq.of2(s0: Im2.Special, m: Nat) -> Bool:
  Nat.is_eq(Im3.Special.count(s0), m)

def from_nat.of2(bs: List<&2, Im3.Body>) -> U32:
  U32.from_nat(Im4.Bodies.top(bs, 8n))

def Test.kind(x: Im3.Ref, cell: Im3.Out, cp: Im3.Out) -> Im3.Out:
  Im3.Test(Im11.Op.kind{}, x, Im3.Packed(), Im3.Out.count(cell), cp)

def go.of2(xs: List<&2, Im3.Word32>, ys: List<&2, Im3.Word32>) -> List<&2,  Im3.Word32>:
  List.reverse.go(&2, Im3.Word32, xs, ys)

def is_eq.def(+s: Im2.Side, +k: List<&2, Word(8n)>) -> Bool:
  Im2.Home.is_eq(Im2.Home.def{s, k}, Im2.Home.def{s, k})

def tup.flat(q: Im6.Quan, +env: Im13.Env(), a: Im9.Atom, b2: Im9.Atom) -> Im5.Op:
  Im5.Op.tup{q, Im13.Atom.flat(env, a), Im13.Atom.flat(env, b2)}

def if.data(e: Im2.Exp, c: Im2.Ins) -> Im2.Ins:
  Im2.Ins.if{Im2.Test.data{}, e, Im.Exp.any(), c, Im.Ins.stuck()}

def Last.jump_two(x: Im2.Exp, t: Nat, y: Im2.Exp, u: Nat, i: Nat, f: Im3.Word32, r: Im3.Out) -> Im3.Out:
  Im3.Last(Im11.Op.jump_two{}, Im3.Exp.ref(x, False{}, t), Im3.Exp.ref(y, False{}, u), i, f, r)

def Put.cell_two(x: Im2.Exp, t4: Nat, y: Im2.Exp, ok2: Bool, u4: Nat, gnew4: Im3.Out) -> Im3.Out:
  Im3.Put(Im11.Op.cell_two{}, Im3.Exp.ref(x, True{}, t4), Im3.Exp.ref(y, ok2, u4), 0n, gnew4)

def Instr.go(k_tgt: U32, r: Im3.Out) -> Im3.Instr:
  Im3.Instr{Im11.Op.go{}, Im3.Ref.any{}, Im3.Ref.any{}, 0, Im3.Far(k_tgt, r)}

def if.rfl(e: Im2.Exp, c: Im2.Ins) -> Im2.Ins:
  Im2.Ins.if{Im2.Test.rfl{}, e, Im.Exp.any(), c, Im.Ins.stuck()}

def words.words(mx: Im3.Mode, my: Im3.Mode) -> List<&2, Im3.Word32>:
  Im3.Mode.words(mx, Im3.Mode.words(my, Nil{}))

def Instr.k(o: Im11.Op, x: Im3.Ref, y: Im3.Ref, d: Nat) -> Im3.Instr:
  Im3.Instr{o, x, y, 0, Im3.Word32.k{U32.from_nat(d)}}

def need.of2(x: Im2.Exp, t: Nat, r1: Im3.Out) -> Im3.Out:
  Im3.Exp.need(x, False{}, t, r1)

def k.of2(es: List<&2, Im2.Exp>) -> Im3.Word32:
  Im3.Word32.k{U32.from_nat(List.length(&2, Im2.Exp, es))}

def append.of2(xs: List<&2, Im2.Home>, ys: List<&2, Im2.Home>) -> List<&2,  Im2.Home>:
  List.append(&2, Im2.Home, xs, ys)

def if.lab(l: List<&2, Word(8n)>, +e: Im2.Exp, i: Im2.Ins, j: Im2.Ins) -> Im2.Ins:
  Im2.Ins.if{Im2.Test.lab{l}, e, Im.Exp.any(), i, Im2.Ins.if{Im2.Test.is_lab{}, e, Im.Exp.any(), j, Im.Ins.stuck()}}

def add.of3(x: Nat, y: Nat) -> Nat:
  Nat.add(13n, Nat.add(8n, Nat.add(x, y)))

def hit.kind(rx: Im3.Ref) -> Im3.Step:
  Im3.Step.hit{Im11.Op.kind{}, rx, Im3.Packed()}

def Last.call(f: Im3.Ref, d: Nat, r: Im3.Out) -> Im3.Out:
  Im3.Last(Im11.Op.call{}, Im3.Ref.any{}, f, 0n, Im3.Word32.k{U32.from_nat(d)}, r)

def Put.store(x: Im2.Exp, t3: Nat, gnew: Im3.Out) -> Im3.Out:
  Im3.Put(Im11.Op.store{}, Im3.Ref.reg{8}, Im3.Exp.ref(x, False{}, t3), 0n, gnew)

def add.of2(es: List<&2, Im2.Exp>, i: Nat) -> Nat:
  Nat.add(List.length(&2, Im2.Exp, es), i)

def set.of2(j: List<&2, Word(8n)>, d: (Im6.Def), t: Im12.Trie<(Im6.Def)>) -> Im12.Trie<(Im6.Def)>:
  Im12.Trie.set(Im6.Def, j, Some{d}, t)

def k.Low8(es: List<&2, Im2.Exp>) -> Im3.Word32:
  Im3.Word32.k{Im3.Low8(List.length(&2, Im2.Exp, es))}

def Last.call_one(x: Im2.Exp, t: Nat, f: Im3.Ref, i: Nat, d: Nat, r: Im3.Out) -> Im3.Out:
  Im3.Last(Im11.Op.call_one{}, Im3.Exp.ref(x, False{}, t), f, i, Im3.Word32.k{U32.from_nat(d)}, r)

def bodies.bodies(rs: List<&2, Im2.Fun>, ss: List<&2, Im2.Fun>) -> List<&2, Im3.Body>:
  Sp2.Funs.bodies(rs, Sp2.Funs.bodies(ss, Nil{}))

def need.no(rx: Im3.Ref) -> Im3.Step:
  Im3.Step.need{Im11.Op.no{Im11.Op.kind{}}, rx, Im3.Packed()}

def funs.blocks(ds: List<&2, Im6.Def>) -> List<&2, Im2.Fun>:
  Im.Home.funs(Pr.Start.blocks(Im7.Known.of(0n, ds)))

def if.first(q0: Bool, l: Nat, c: Im2.Ins) -> Im2.Ins:
  Im2.Ins.if{Im.Test.first(q0), Im2.Exp.loc{l}, Im.Exp.any(), c, Im.Ins.stuck()}

def is_some.of4(x: Im2.Exp) -> Bool:
  Maybe.is_some(&2, Im3.Ref, Im3.Exp.place(x, False{}))

def push.app(g: Maybe<&2, Im8.Sig>) -> Im9.Code:
  Im9.Code.push{Im9.Code.app{False{}, Im9.Atom.loc{1n}, Im9.Atom.loc{0n}}, [Im9.Atom.loc{0n}], Im9.Code.cut{[Im9.Atom.nil{}], Im8.Out.code(Im8.Ref.out(Im10.Program.name.main(), g))}}

def parts.of(hs: List<&2, Im2.Home>, +ds: List<&2, Im6.Def>) -> List<&2, Sp.Part>:
  Pr.Homes.parts(hs, Im7.Defs.of(ds), Im7.Known.of(0n, ds))

def steps.ref(o: Im2.Test, x: Im2.Exp, t: Nat, y: Im2.Exp, ok: Bool, u: Nat) -> List<&2, Im3.Step>:
  Im3.Test.steps(o, Im3.Exp.ref(x, True{}, t), Im3.Exp.ref(y, ok, u))

def is_some.of3(e: Im2.Exp) -> Bool:
  Maybe.is_some(&2, Im3.Ref, Im3.Exp.place(e, True{}))

def Block.def(+k: List<&2, Word(8n)>) -> Im5.Block:
  Im5.Block{Im2.Fn.def{Im2.Side.tree{}, k, 3n}, Im5.Way.frame{}, 1n, Im5.Code.jump{Im2.Fn.tree(k), [Im5.Atom.loc{0n}]}}

def is_some.of2(e: Im2.Exp, ok: Bool) -> Bool:
  Maybe.is_some(&2, Im3.Ref, Im3.Exp.place(e, ok))

def pick.put(+e: Im2.Exp, ok: Bool, +r: Im3.Out, +t: Nat) -> Im3.Out:
  Bool.pick(Im3.Out, is_some.of2(e, ok), r, Im3.Exp.put(e, t, t, r))

def put.steps(o: Im2.Test, x: Im2.Exp, t: Nat, y: Im2.Exp, ok: Bool, u: Nat, +h0: Im3.Out, m0: Im3.Out) -> Im3.Out:
  Im3.Steps.put(Im3.Test.steps(o, Im3.Exp.ref(x, True{}, t), Im3.Exp.ref(y, ok, u)), Im3.Out.count(h0), Im3.Out.count(m0), h0)

def body.out() -> Im3.Body:
  Im3.Out.body(Im4.Turn.out(), Im4.Fn.turn(), 0n)

def has.def(r: List<&2, Im2.Home>, s: Im2.Side, k: List<&2, Word(8n)>) -> Bool:
  Pr.Homes.has(r, Im2.Home.def{s, k})

def snoc.loc(env: Im.Env, n: Nat) -> Im.Env:
  Im.Env.snoc(env, Im2.Exp.loc{n})

