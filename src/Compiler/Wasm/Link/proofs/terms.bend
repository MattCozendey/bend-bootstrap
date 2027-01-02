# names for the terms that the proofs of this area write again and again

import Base
import ../../../Native/impl.bend as Im
import ../../Emit/impl.bend as Im2
import ../../../../Wasm/shared/shared/syntax.bend as Sy
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Program/impl.bend as Im3
import ../../Object/impl.bend as Im4
import ../numbers.bend as Nu
import ../impl.bend as Im5
import ../../Module/impl.bend as Im6
import ../../shared/bytes.bend as By
import ../../../Runtime/impl.bend as Im7

def of.funcs(t: Im5.Pages, y: Im5.Layout) -> Im5.Page:
  Im5.Page.of(Im5.Pages.funcs(t), Im5.Layout.places(y))

def leaf.funcs(n: Nat, t: Im5.Pages, a: Nat, y: Im5.Layout, deep: Nat) -> Im5.Pages:
  Im5.Pages.leaf(n, Im5.Pages.funcs(t), U32.from_nat(a), y, deep)

def is_lt.of2(q: Nat, e: Nat) -> Bool:
  Nat.is_lt(q, Im5.Pages.half(e))

def pair.lo(+t: Im5.Pages) -> Im5.Pages:
  Im5.Pages.pair(Im5.Pages.lo(t), Im5.Pages.hi(t))

def get.of2(o2: Im4.Obj, u: Nat) -> Maybe<&2,  Im4.Body>:
  List.get(&2, Im4.Body, Im5.Obj.bodies(o2), u)

def content.start() -> List<&2, Word(8n)>:
  Im6.Globals.content(Im6.Regs.start(Im7.Layout.main()))

def of3.of2(c: Im.Ins, n: Nat, fs: List<&2, Im.Fun>, ds: List<&2, Nat>, d: Nat) -> Bool:
  Im.Ins.is_valid(c, n, fs, ds, d)

def ptr.of2(t: Im.Cell, d: Bool, i: Nat, a: Nat) -> Im.Wd:
  Im.Wd.ptr{t, d, Nat.add(i, a), True{}}

def Puts.nat() -> List<&2, Word(8n)>:
  By.Puts([2, 0], By.Uleb.nat(Im7.Start.pages(), By.Puts([0, 1], Nil{})))

def tee.reg_set(j: U32, ys: List<&2, Im2.Instr>) -> List<&2, Im2.Instr>:
  Im2.Put.tee(j, Con{Im2.Instr.reg_set{0}, ys})

def fits.linked(rt: Im4.Obj, ps: List<&2, Nu.Part>) -> Bool:
  Im5.Linked.fits(Nu.Parts.linked(rt, ps))

def to_nat.of2(ns: List<&2, Nu.Slot>) -> Nat:
  U32.to_nat(Nu.Slots.top(ns, 0))

def put.At(a: Im.Exp, t: U32, +hp: Im2.Hp) -> List<&2, Im2.Instr>:
  Im2.Exp.put(a, Im2.At{t, hp}, Im2.Hp.fill(hp, Nil{}))

def slots.runtime(l: Im5.Linked) -> List<&2, Im5.Slot>:
  Im5.Runtime.slots(Im5.Linked.runtime(l))

def is_le.of2(p: Nat) -> Bool:
  Cmp.is_le(Nat.cmp(p, U32.to_nat(65536)))

def nat.count(+ns: List<&2, Nu.Slot>, l: Im5.Linked) -> List<&2, Word(8n)>:
  By.Uleb.nat(Nu.Slots.count(ns), Nu.Slots.named(ns, l))

def ptr.is_data(+y: Im.Cell, us: List<&2, Im.Wd>, i: Nat, a: Nat) -> Im.Wd:
  Im.Wd.ptr{y, Im.Cell.is_data(y, us), Nat.add(i, a), True{}}

def is_eq.of2(s: Im.Special, i: Nat) -> Bool:
  Nat.is_eq(Im2.Special.count(s), i)

def run.State(p: Nat, c: Im.Ins, us: List<&2, Im.Wd>, m: List<&2, Im.Wd>, gs: List<&2, Im.Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>, fs: List<&2, Im.Fun>) -> Im.Res:
  Im.Ins.run(p, c, us, Im.State{m, gs, pages, max, oks}, fs)

def code.find(fs: List<&2, Im.Fun>, f: Im.Fn, us: List<&2, Im.Wd>) -> Maybe<&2, Im.Ins>:
  Im.Fun.code(Im.Fun.find(fs, f), List.length(&2, Im.Wd, us))

def bytes.top(+ns: List<&2, Nu.Slot>, +rt: Im4.Obj, qs: List<&2, Nu.Part>, +l: Im5.Linked) -> List<&2, Word(8n)>:
  Im6.Module.bytes(U32.to_nat(Nu.Slots.top(ns, 0)), List.length(&2, Nu.Slot, ns), Nu.Slots.types(ns), Nat.sub(Im5.Obj.count(rt), 4n), 1n+Nat.sub(Im5.Obj.count(rt), 4n), Nu.Slots.size(ns), Nu.Slots.code(ns, rt, qs, l, Im6.Names.section(By.Uleb.nat(Nu.Slots.count(ns), Nu.Slots.named(ns, l)))))

def are_new.Part(ps: List<&2, Nu.Part>, rt: Im4.Obj) -> Bool:
  Nu.Parts.are_new(ps, [Nu.Part{Im.Home.rt{}, rt}])

def linked.on(rt: Im4.Obj, +ps: List<&2, Nu.Part>) -> Im5.Linked:
  Im5.Step.linked(Im5.Step.on(Im5.Linked.empty(), Im5.Linked.edited(Im5.Linked.empty(), rt, Nu.Parts.edits(ps)), Nu.Parts.edits(ps), Im5.Pages.depth()))

def is_le.frames(f: Im.Fn, ds: List<&2, Nat>, fr: List<&2, Ex.Wasm.Frame>) -> Bool:
  Nat.is_le(Nat.add(Im.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, fr)), Im3.Program.frames())

def set.of2(ls: List<&2, Sy.Wasm.Value>, i: Nat, v: Sy.Wasm.Value) -> List<&2,  Sy.Wasm.Value>:
  List.set(&2, Sy.Wasm.Value, ls, i, v)

def any_takes.of2(fs: List<&2, Im.Fun>, es: List<&2, Im.Exp>) -> Bool:
  Im.Fun.any_takes(fs, List.length(&2, Im.Exp, es))

def of2.of2(u: Nat, es: List<&2, Im.Exp>, fs: List<&2, Im.Fun>, ds: List<&2, Nat>, dd: Nat) -> Bool:
  Im.Call.is_valid(u, List.length(&2, Im.Exp, es), fs, ds, dd)

def sub.of2(st: List<&2, Sy.Wasm.Value>) -> Nat:
  Nat.sub(List.length(&2, Sy.Wasm.Value, st), 0n)

def goto.words(es: List<&2, Im.Exp>) -> Im2.Instr:
  Im2.Instr.goto{Im2.Type.words(List.length(&2, Im.Exp, es))}

def wrap.goto(es: List<&2, Im.Exp>) -> List<&2, Im2.Instr>:
  Im2.Put.wrap(Con{Im2.Instr.goto{Im2.Type.words(List.length(&2, Im.Exp, es))}, Nil{}})

def is_some.of2(x: Im.Wd) -> Bool:
  Maybe.is_some(&2, Bool, Im.Wd.bit(x))

def and.of2(h1: U32, h2: U32, l1: U32, l2: U32) -> Bool:
  Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2))

