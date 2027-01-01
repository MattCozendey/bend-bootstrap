# Which functions of a role read the value of an offer
# ====================================================
#
# The word of the slot i has the address of all values, plus i. The slot of a cell is an odd one, and its expression says so
# (slots.bend, Slot.cell). The functions of the program get no address of a slot at all: they are made without the layout.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../Wasm/tuning.bend as Tw
import ../../../Spirv/tuning.bend as Ts
import ../names.bend as Nm
import ../codec.bend as Cd
import ../block.bend as Bl
import ../slots.bend as Ss
import ../collect.bend as Co
import ../cut.bend as Cu
import ../commands.bend as Cm
import ../main.bend as Ma
import ../../../Pair/tuning.bend as Pt

# Words
# -----

def Exp.is_at(e: Nt.Exp, v: Nat) -> Bool:
  match e:
    case Nt.Exp.imm{Nt.Wd.adr{a}}:
      Nat.is_eq(a, v)
    case _:
      False{}

# the slot of a cell
def Exp.is_cell(e: Nt.Exp) -> Bool:
  match e:
    case Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.mul{}, _, Nt.Exp.imm{Nt.Wd.num{2n}}}, Nt.Exp.imm{Nt.Wd.num{1n}}}:
      True{}
    case _:
      False{}

# the address of the value of a cell
def Exp.is_known(e: Nt.Exp, v: Nat) -> Bool:
  match e:
    case Nt.Exp.op{Nt.Op.plus{}, a, i}:
      Exp.is_at(a, v) && Exp.is_cell(i)
    case _:
      False{}

# whether e has the address v of the values, but for the value of a cell
def Exp.takes(e: Nt.Exp, +v: Nat) -> Bool:
  match e:
    case Nt.Exp.imm{w}:
      Exp.is_at(Nt.Exp.imm{w}, v)
    case Nt.Exp.load{+a, _}:
      Bool.not(Exp.is_known(a, v)) && Exp.takes(a, v)
    case Nt.Exp.field{_, a, _}:
      Exp.takes(a, v)
    case Nt.Exp.byte{a, x}:
      Exp.takes(a, v) || Exp.takes(x, v)
    case Nt.Exp.op{_, x, y}:
      Exp.takes(x, v) || Exp.takes(y, v)
    case Nt.Exp.if{_, x, y, a, b}:
      (Exp.takes(x, v) || Exp.takes(y, v)) || (Exp.takes(a, v) || Exp.takes(b, v))
    case _:
      False{}

def Exps.take(es: List<&2, Nt.Exp>, +v: Nat) -> Bool:
  match es:
    case Nil{}:
      False{}
    case Con{e, rest}:
      Exp.takes(e, v) || Exps.take(rest, v)

# where a store puts its word: the index alone
def Place.takes(a: Nt.Exp, +v: Nat) -> Bool:
  match a:
    case Nt.Exp.op{Nt.Op.plus{}, +b, i}:
      (Bool.not(Exp.is_at(b, v)) && Exp.takes(b, v)) || Exp.takes(i, v)
    case e:
      Exp.takes(e, v)

# a collection gives all values to Rt.copy, which only moves them
def Copy.takes(es: List<&2, Nt.Exp>, +v: Nat) -> Bool:
  match es:
    case Con{+a, Con{+b, rest}}:
      (Bool.not(Exp.is_at(a, v)) && Exp.takes(a, v)) || (Bool.not(Exp.is_at(b, v)) && Exp.takes(b, v)) || Exps.take(rest, v)
    case es0:
      Exps.take(es0, v)

# the arguments come first: the number of the function can be unknown
def Call.takes(copy: Bool, +es: List<&2, Nt.Exp>, +v: Nat) -> Bool:
  Exps.take(es, v) && (Bool.not(copy) || Copy.takes(es, v))

def Ins.takes(c: Nt.Ins, +v: Nat) -> Bool:
  match c:
    case Nt.Ins.let{e, d}:
      Exp.takes(e, v) || Ins.takes(d, v)
    case Nt.Ins.if{_, x, y, h, m}:
      (Exp.takes(x, v) || Exp.takes(y, v)) || (Ins.takes(h, v) || Ins.takes(m, v))
    case Nt.Ins.cell{_, es, d}:
      Exps.take(es, v) || Ins.takes(d, v)
    case Nt.Ins.call{u, es, d}:
      Call.takes(Nat.is_eq(u, Rt.Rt.copy()), es, v) || Ins.takes(d, v)
    case Nt.Ins.fix{_, x, y, a, _, es, d}:
      (Exp.takes(x, v) || Exp.takes(y, v) || Exp.takes(a, v)) || (Exps.take(es, v) || Ins.takes(d, v))
    case Nt.Ins.store{a, _, e, d}:
      Place.takes(a, v) || Exp.takes(e, v) || Ins.takes(d, v)
    case Nt.Ins.set{_, e, d}:
      Exp.takes(e, v) || Ins.takes(d, v)
    case Nt.Ins.put{a, x, e, d}:
      (Exp.takes(a, v) || Exp.takes(x, v)) || (Exp.takes(e, v) || Ins.takes(d, v))
    case Nt.Ins.grow{e, d}:
      Exp.takes(e, v) || Ins.takes(d, v)
    case Nt.Ins.flat_get{e, d}:
      Exp.takes(e, v) || Ins.takes(d, v)
    case Nt.Ins.flat_set{a, e, d}:
      (Exp.takes(a, v) || Exp.takes(e, v)) || Ins.takes(d, v)
    case Nt.Ins.flat_grow{e, d}:
      Exp.takes(e, v) || Ins.takes(d, v)
    case Nt.Ins.jump{_, es}:
      Exps.take(es, v)
    case Nt.Ins.goto{i, es}:
      Exp.takes(i, v) || Exps.take(es, v)
    case Nt.Ins.ret{e}:
      Exp.takes(e, v)
    case Nt.Ins.trap{}:
      False{}

def Fun.taker(f: Nt.Fun, +v: Nat, more: List<&2, Nt.Fn>) -> List<&2, Nt.Fn>:
  match f:
    case Nt.Fun{g, _, c}:
      List.append(&2, Nt.Fn, Bool.pick(List<&2, Nt.Fn>, Ins.takes(c, v), [g], Nil{}), more)

# the functions of fs that take the value of an offer
def Funs.takers(fs: List<&2, Nt.Fun>, +v: Nat) -> List<&2, Nt.Fn>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Fun.taker(f, v, Funs.takers(rest, v))

def No(+fs: List<&2, Nt.Fun>, +v: Nat) -> Data:
  {Funs.takers(fs, v) == Nil{} : List<&2, Nt.Fn>}

def fun.if(z: Bool, +g: Nt.Fn, +more: List<&2, Nt.Fn>, h: {List.append(&2, Nt.Fn, Bool.pick(List<&2, Nt.Fn>, z, [g], Nil{}), more) == Nil{} : List<&2, Nt.Fn>}) ->
  K.P2({z == False{} : Bool}, {more == Nil{} : List<&2, Nt.Fn>}):
  match z:
    case True{}:
      K.ff(K.P2({True{} == False{} : Bool}, {more == Nil{} : List<&2, Nt.Fn>}), Equal.cong(List<&2, Nt.Fn>, Bool, l => List.is_empty(&2, Nt.Fn, l), Con{g, more}, Nil{}, h))
    case False{}:
      ({==}, h)

def append.on(+z: Bool, +g: Nt.Fn, +more: List<&2, Nt.Fn>, +r: List<&2, Nt.Fn>, h: K.P2({z == False{} : Bool}, {more == Nil{} : List<&2, Nt.Fn>}), go: {more == Nil{} : List<&2, Nt.Fn>} -> {r == Nil{} : List<&2, Nt.Fn>}) ->
  {List.append(&2, Nt.Fn, Bool.pick(List<&2, Nt.Fn>, z, [g], Nil{}), r) == Nil{} : List<&2, Nt.Fn>}:
  (e, w) = h
  %Equal.sym(Bool, z, False{}, e) : {List.append(&2, Nt.Fn, Bool.pick(List<&2, Nt.Fn>, _, [g], Nil{}), r) == Nil{} : List<&2, Nt.Fn>}
  go(w)

def append(fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +v: Nat, h: No(fs, v), +w: No(gs, v)) -> No(List.append(&2, Nt.Fun, fs, gs), v):
  match fs:
    case Nil{}:
      w
    case Con{Nt.Fun{+g, +n, +c}, +rest}:
      append.on(Ins.takes(c, v), g, Funs.takers(rest, v), Funs.takers(List.append(&2, Nt.Fun, rest, gs), v), fun.if(Ins.takes(c, v), g, Funs.takers(rest, v), h), x => append(rest, gs, v, x, w))

def or.no(a: Bool, -b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{}:
      g

# one function more
def con(+u: Nt.Fn, +n: Nat, +c: Nt.Ins, +fs: List<&2, Nt.Fun>, +v: Nat, h: {Ins.takes(c, v) == False{} : Bool}, w: No(fs, v)) -> No(Con{Nt.Fun{u, n, c}, fs}, v):
  append.on(Ins.takes(c, v), u, Funs.takers(fs, v), Funs.takers(fs, v), (h, w), x => x)

def label.if(z: Bool, +c: Nt.Ins, +fs: List<&2, Nt.Fun>, +u: Nat, +v: Nat, h: {Ins.takes(c, v) == False{} : Bool}, w: No(fs, v)) -> No(Bool.pick(List<&2, Nt.Fun>, z, Nil{}, Con{Rt.Def(u, 1n, c), fs}), v):
  match z:
    case True{}:
      {==}
    case False{}:
      con(Nt.Fn.rt{u}, 1n, c, fs, v, h, w)

# Blocks
# ------
#
# The writer and the reader have a test for each name of the program.

def number(x: U32, -v: Nat) -> {Exp.takes(Cd.Exp.u32(x), v) == False{} : Bool}:
  match x:
    case U32{_}:
      {==}

def label.tests(n: Nat, ks: List<&2, Nm.Name()>, +ns: Nm.Names, +u: Nat, +v: Nat) -> {Ins.takes(Bl.Label.tests(n, ks, ns, u), v) == False{} : Bool}:
  match n ks:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+(+p) Con{+k, +rest}:
      or.no(Exp.takes(Cd.Exp.u32(Nm.Names.label(ns, k)), v), Ins.takes(Bl.Label.tests(p, rest, ns, u), v), number(Nm.Names.label(ns, k), v), label.tests(p, rest, ns, u, v))

def label.funs(left: List<&2, Nm.Name()>, +ks: List<&2, Nm.Name()>, +ns: Nm.Names, +u: Nat, +v: Nat) -> No(Bl.Label.funs(left, ks, ns, u), v):
  match left:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      label.if(List.is_empty(&2, Nm.Name(), ks), Bl.Label.tests(Bl.Label.most(), ks, ns, 1n+u), Bl.Label.funs(rest, Bl.Names.drop(Bl.Label.most(), ks), ns, 1n+u), u, v,
        label.tests(Bl.Label.most(), ks, ns, 1n+u, v), label.funs(rest, Bl.Names.drop(Bl.Label.most(), ks), ns, 1n+u, v))

def label.all(ks: List<&2, Nm.Name()>, +ns: Nm.Names, +u: Nat, +v: Nat) -> No(Bl.Label.all(ks, ns, u), v):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      label.funs(Con{k, rest}, Con{k, rest}, ns, u, v)

def name.if(+bit: U32, +h: Nt.Ins, +m: Nt.Ins, +v: Nat, a: {Ins.takes(h, v) == False{} : Bool}, b: {Ins.takes(m, v) == False{} : Bool}) ->
  {Ins.takes(Rt.If.rel(Nt.Rel.eq{}, Cd.Exp.and(Rt.L(0n), Cd.Exp.u32(bit)), Cd.Exp.u32(0), h, m), v) == False{} : Bool}:
  match bit:
    case U32{_}:
      or.no(Ins.takes(h, v), Ins.takes(m, v), a, b)

def name.tests(m: Nat, +bit: U32, ks: List<&2, Bl.Numbered>, +v: Nat) -> {Ins.takes(Bl.Name.tests(m, bit, ks), v) == False{} : Bool}:
  match m ks:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{Bl.Numbered{U32{_}, _}, Nil{}}:
      {==}
    case 1n+_ Con{Bl.Numbered{U32{_}, _}, Nil{}}:
      {==}
    case 0n Con{Bl.Numbered{_, _}, Con{_, _}}:
      {==}
    case 1n+(+p) Con{Bl.Numbered{+n, +k}, Con{+j, +rest}}:
      +more = {Con{Bl.Numbered{n, k}, Con{j, rest}} : List<&2, Bl.Numbered>}
      name.if(bit, Bl.Name.tests(p, U32.shl(bit), Bl.Numbered.with(more, bit, False{})), Bl.Name.tests(p, U32.shl(bit), Bl.Numbered.with(more, bit, True{})), v,
        name.tests(p, U32.shl(bit), Bl.Numbered.with(more, bit, False{}), v), name.tests(p, U32.shl(bit), Bl.Numbered.with(more, bit, True{}), v))

# The roles
# ---------

def wasm.writer(+b: Nat, ns: Nm.Names) -> No(Bl.Block.funs(b, ns, Bl.No()), Ss.Slots.values(Ss.Slots.of(Tw.layout()))):
  match ns:
    case Nm.Names{+ls, +gs, +ks, +fs}:
      +n = {Nm.Names{ls, gs, ks, fs} : Nm.Names}
      +v = Ss.Slots.values(Ss.Slots.of(Tw.layout()))
      +more = label.all(ks, n, Bl.Code.label(b), v)
      +rest = {Con{Bl.Fun.read(b, Bl.No()), Con{Bl.Fun.ctor(b), Con{Bl.Fun.bits(b), Bl.Label.all(ks, n, Bl.Code.label(b))}}} : List<&2, Nt.Fun>}
      append([Bl.Fun.next(b), Bl.Fun.push(b), Bl.Fun.last(b)], Con{Rt.Def(Bl.Code.name(b), 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, n))), rest}, v, {==},
        con(Nt.Fn.rt{Bl.Code.name(b)}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, n)), rest, v, name.tests(24n, 1, Bl.Names.numbered(ks, n), v),
          append([Bl.Fun.read(b, Bl.No()), Bl.Fun.ctor(b), Bl.Fun.bits(b)], Bl.Label.all(ks, n, Bl.Code.label(b)), v, {==}, more)))

# FACT: the functions that a main has besides the program and the hook take no value of an offer. blocks: those of Block.funs
def wasm.main(+b: Nat, +blocks: List<&2, Nt.Fun>, +h: No(blocks, Ss.Slots.values(Ss.Slots.of(Tw.layout())))) ->
  No(Ma.Role.funs(b, Ss.Layout.role(Tw.layout()), Pt.pays(), Ss.Slots.of(Tw.layout()), Co.Collect.funs(Ma.Code.collect(b), Tw.layout()), blocks), Ss.Slots.values(Ss.Slots.of(Tw.layout()))):
  +v = Ss.Slots.values(Ss.Slots.of(Tw.layout()))
  +y = Ss.Layout.role(Tw.layout())
  +s = Ss.Slots.of(Tw.layout())
  +offers = Ma.Funs.offers(Ma.Args.most(), b, List.length(&2, Nt.Fun, blocks), y, Pt.pays())
  append(List.append(&2, Nt.Fun, [Ma.Fun.commands(b, Pt.pays()), Ma.Fun.act(b), Ma.Fun.input(b), Ma.Fun.levels(b), Ma.Fun.join(b, y, s), Ma.Fun.resume(b), Ma.Fun.settle(b, Pt.pays(), s)],
    List.append(&2, Nt.Fun, Ss.Slots.funs(Ma.Code.slots(b), s), List.append(&2, Nt.Fun, Co.Collect.funs(Ma.Code.collect(b), Tw.layout()),
      List.append(&2, Nt.Fun, Cm.Commands.funs(Cm.Ways{Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), s}), Cd.Codec.funs(Ma.Code.codec(b)))))),
    List.append(&2, Nt.Fun, blocks, offers), v, {==}, append(blocks, offers, v, h, {==}))

def wasm.main.runtime(+b: Nat) -> No(Ma.Runtime.role(Co.Runtime.funs(~(n => 0n), ~(c => Ma.Mark.off(c)), ~(u => n => a => Ma.Collect.on(u, n, a)), Ma.Code.collect(b), Tw.layout()), b, Ss.Layout.role(Tw.layout()), Pt.pays()), Ss.Slots.values(Ss.Slots.of(Tw.layout()))):
  {==}

# FACT: and the hook does
def wasm.main.hook(+b: Nat) -> {Funs.takers([Ma.Fun.answer(b, Ss.Slots.of(Tw.layout()))], Ss.Slots.values(Ss.Slots.of(Tw.layout()))) == [Cu.Hook.fn()] : List<&2, Nt.Fn>}:
  {==}

def spirv.writer(+b: Nat, ns: Nm.Names) -> No(Bl.Block.funs(b, ns, Bl.No()), Ss.Slots.values(Ss.Slots.of(Ts.layout()))):
  match ns:
    case Nm.Names{+ls, +gs, +ks, +fs}:
      +n = {Nm.Names{ls, gs, ks, fs} : Nm.Names}
      +v = Ss.Slots.values(Ss.Slots.of(Ts.layout()))
      +more = label.all(ks, n, Bl.Code.label(b), v)
      +rest = {Con{Bl.Fun.read(b, Bl.No()), Con{Bl.Fun.ctor(b), Con{Bl.Fun.bits(b), Bl.Label.all(ks, n, Bl.Code.label(b))}}} : List<&2, Nt.Fun>}
      append([Bl.Fun.next(b), Bl.Fun.push(b), Bl.Fun.last(b)], Con{Rt.Def(Bl.Code.name(b), 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, n))), rest}, v, {==},
        con(Nt.Fn.rt{Bl.Code.name(b)}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, n)), rest, v, name.tests(24n, 1, Bl.Names.numbered(ks, n), v),
          append([Bl.Fun.read(b, Bl.No()), Bl.Fun.ctor(b), Bl.Fun.bits(b)], Bl.Label.all(ks, n, Bl.Code.label(b)), v, {==}, more)))

# FACT: the functions that a main has besides the program and the hook take no value of an offer. blocks: those of Block.funs
def spirv.main(+b: Nat, +blocks: List<&2, Nt.Fun>, +h: No(blocks, Ss.Slots.values(Ss.Slots.of(Ts.layout())))) ->
  No(Ma.Role.funs(b, Ss.Layout.role(Ts.layout()), Pt.pays(), Ss.Slots.of(Ts.layout()), Co.Collect.funs(Ma.Code.collect(b), Ts.layout()), blocks), Ss.Slots.values(Ss.Slots.of(Ts.layout()))):
  +v = Ss.Slots.values(Ss.Slots.of(Ts.layout()))
  +y = Ss.Layout.role(Ts.layout())
  +s = Ss.Slots.of(Ts.layout())
  +offers = Ma.Funs.offers(Ma.Args.most(), b, List.length(&2, Nt.Fun, blocks), y, Pt.pays())
  append(List.append(&2, Nt.Fun, [Ma.Fun.commands(b, Pt.pays()), Ma.Fun.act(b), Ma.Fun.input(b), Ma.Fun.levels(b), Ma.Fun.join(b, y, s), Ma.Fun.resume(b), Ma.Fun.settle(b, Pt.pays(), s)],
    List.append(&2, Nt.Fun, Ss.Slots.funs(Ma.Code.slots(b), s), List.append(&2, Nt.Fun, Co.Collect.funs(Ma.Code.collect(b), Ts.layout()),
      List.append(&2, Nt.Fun, Cm.Commands.funs(Cm.Ways{Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), s}), Cd.Codec.funs(Ma.Code.codec(b)))))),
    List.append(&2, Nt.Fun, blocks, offers), v, {==}, append(blocks, offers, v, h, {==}))

def spirv.main.runtime(+b: Nat) -> No(Ma.Runtime.role(Co.Runtime.funs(~(n => 0n), ~(c => Ma.Mark.off(c)), ~(u => n => a => Ma.Collect.on(u, n, a)), Ma.Code.collect(b), Ts.layout()), b, Ss.Layout.role(Ts.layout()), Pt.pays()), Ss.Slots.values(Ss.Slots.of(Ts.layout()))):
  {==}

# FACT: and the hook does
def spirv.main.hook(+b: Nat) -> {Funs.takers([Ma.Fun.answer(b, Ss.Slots.of(Ts.layout()))], Ss.Slots.values(Ss.Slots.of(Ts.layout()))) == [Cu.Hook.fn()] : List<&2, Nt.Fn>}:
  {==}

