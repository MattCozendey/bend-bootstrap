# names for the terms that the proofs of this area write again and again

import Base
import ../../../Native/impl.bend as Im
import ../../Code/impl.bend as Im2
import ../../../Runtime/impl.bend as Im3
import ../../Shader/impl.bend as Im4
import ../../Machine/impl.bend as Im5
import ../../../../Spirv/impl.bend as Im6
import ../impl.bend as Im7
import ../../../../Shared/shared.bend as Sh
import ../../../Runtime/program.bend as Pr
import ../../../../Program/impl.bend as Im8
import ../../../../Spirv/shared/memory.bend as Me
import ../../../../Book/impl.bend as Im9
import ../../shared/word.bend as Wo
import ../spec.bend as Sp
import ../../../Names/impl.bend as Im10

def Let.Sp() -> Im4.Code:
  Im5.Let(Im5.Sp(), Im4.Exp.at{0, Im5.K(9)}, Im5.Let(Im5.Acc(), Im5.Kept(10, Im5.K(4294967295)), Im5.End()))

def State.adr2(ws: List<&2, Im.Wd>, h: Nat, gs_rest: List<&2, Im.Wd>, pg: Nat, most: U32) -> Im.State:
  Im.State{ws, Con{Im.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}

def is.of(k: List<&2, Word(8n)>, rx: Im2.Ref) -> List<&2, Im2.Step>:
  Im2.Special.is(Im.Special.of(k), rx)

def run.program(f0: Nat, c: Pr.Source, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, m: Word(64n), oks: List<&2, Bool>) -> Im.End:
  Im.Program.run(f0, Pr.Source.program(c), i, rs, Sp.Pages(m), oks)

def and.of3(n: Nat, rest: List<&2, Im.Wd>) -> Bool:
  Bool.and(Nat.is_eq(n, 2n), Im.Wd.all_flagged(rest))

def is_eq.of3(x: List<&2, Word(8n)>) -> Bool:
  Nat.is_eq(List.length(&2, Word(8n), x), 0n)

def cmp.of2(a: Word(24n)) -> Cmp:
  Word.cmp(24n, a, Word.zero(24n))

def pick.run(res2: Bool, a: Im.Exp, +vs: List<&2, Im.Wd>, +ws: List<&2, Im.Wd>, +gs: List<&2, Im.Wd>, +pg: Nat, b: Im.Exp) -> Maybe<&2, Im.Wd>:
  Bool.pick(Maybe<&2, Im.Wd>, res2, Im.Exp.run(a, vs, ws, gs, pg), Im.Exp.run(b, vs, ws, gs, pg))

def put.of(k: List<&2, Word(8n)>, i: Nat, x: Im.Exp, t: Nat, d: Nat, r: Im2.Out) -> Im2.Out:
  Im2.Field.put(Im.Special.of(k), i, Im2.Exp.ref(x, False{}, t), d, r)

def or.go() -> U32:
  U32.or(Im5.Op.number(Im5.Op.go{}), 1280)

def fits.of4(x: List<&2, Word(8n)>) -> Bool:
  Im6.Spirv.input.fits(List.length(&2, Word(8n), x))

def State.adr(m: List<&2, Im.Wd>, h: Nat, gs: List<&2, Im.Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>) -> Im.State:
  Im.State{m, Con{Im.Wd.adr{h}, gs}, pages, max, oks}

def append.of3(xs: List<&2, Im.Wd>, ys: List<&2, Im.Wd>) -> List<&2,  Im.Wd>:
  List.append(&2, Im.Wd, xs, ys)

def is_eq.of2(n: Nat, m: Nat) -> Bool:
  U32.is_eq(U32.from_nat(n), U32.from_nat(m))

def Instr.no() -> Im2.Instr:
  Im2.Instr{Im5.Op.no{Im5.Op.eq{}}, Im2.Local(2n), Im2.Const(0, 0), 0, Im2.Word32.k{20}}

def high.high(w0: Word(Nat.add(16n, 16n))) -> Word(( 8n)):
  Sh.Word.high(8n, 8n, Sh.Word.high(16n, 16n, w0))

def or.of5(m: Nat) -> U32:
  U32.or(15, U32.shln(U32.from_nat(m), 6n))

def Put.put(+t: Nat, e: Im.Exp, r: Im2.Out) -> Im2.Out:
  Im2.Put(Im5.Op.put{}, Im2.Ref.local{t}, Im2.Exp.ref(e, True{}, 1n+t), 0n, r)

def add.of8(at_turn: U32) -> U32:
  U32.add(U32.add(at_turn, 1), 76)

def mul.of3(sp: Nat, top: Nat) -> Nat:
  Nat.mul(1n+sp, Nat.double(top))

def mode.any(at: U32) -> Im2.Mode:
  Im2.Ref.mode(Im2.Ref.any{}, U32.add(at, 0))

def Instr.return() -> Im2.Instr:
  Im2.Instr{Im5.Op.return{}, Im2.Wd.ref(Im.Status.none()), Im2.Ref.any{}, 0, Im2.Word32.k{0}}

def or.of4(a: Word(25n)) -> Word(25n):
  Word.or(25n, a, Word.zero(25n))

def Instr.kind(xr: Im2.Ref, cell: Im2.Out, q: Im2.Out) -> Im2.Instr:
  Im2.Instr{Im5.Op.kind{}, xr, Im2.Packed(), 0, Im2.Far(Im2.Out.count(cell), q)}

def need.kind(rx: Im2.Ref, k: List<&2, Word(8n)>) -> Im2.Step:
  Im2.Step.need{Im5.Op.kind{}, rx, Im2.Label(k)}

def calc.ref(o: Im.Op, x: Im.Exp, t: Nat, y: Im.Exp, ok: Bool, u: Nat) -> Im2.Calc:
  Im2.Op.calc(o, Im2.Exp.ref(x, True{}, t), Im2.Exp.ref(y, ok, u))

def next.of3(a: Im.Exp, vs: List<&2, Im.Wd>) -> Nat:
  Im2.Exp.next(a, False{}, List.length(&2, Im.Wd, vs))

def set.of2(k: List<&2, Word(8n)>, n: U32, t: Im10.Trie<U32>) -> Im10.Trie<U32>:
  Im10.Trie.set(U32, k, Some{n}, t)

def low.high(w0: Word(Nat.add(16n, 16n))) -> Word(8n):
  Sh.Word.low(8n, 8n, Sh.Word.high(16n, 16n, w0))

def double.of3(ss: List<&2, Im2.Step>) -> Nat:
  Nat.double(List.length(&2, Im2.Step, ss))

def reg.of2(i: Nat) -> Im2.Ref:
  Im2.Ref.reg{U32.add(8, U32.from_nat(i))}

def place.run(a: Im.Exp, +ls: List<&2, Im.Wd>, +m: List<&2, Im.Wd>, +gs: List<&2, Im.Wd>, +pg: Nat, x: Im.Exp) -> Maybe<&2, Im.Place>:
  Im.Wd.place(Im.Exp.run(a, ls, m, gs, pg), Im.Exp.run(x, ls, m, gs, pg))

def bytes.words(code: List<&2, U32>) -> List<&2, Word(8n)>:
  Sp.Code.bytes(Im5.Machine.words(), code)

def add.of7(a: Nat, q: Nat) -> U32:
  U32.add(U32.from_nat(a), U32.from_nat(q))

def Instr.jump() -> Im2.Instr:
  Im2.Instr{Im5.Op.jump{}, Im2.Ref.any{}, Im2.Ref.any{}, 0, Im2.Word32.fn{Im7.Fn.turn()}}

def and.of2(m: Nat, +n2: Nat) -> Bool:
  Bool.and(Bool.and(Nat.is_eq(m, n2), Nat.is_lt(0n, n2)), Nat.is_lt(n2, 16n))

def put.put(x: Im.Exp, +t: Nat, i: Nat, d: Nat, r: Im2.Out) -> Im2.Out:
  Im2.Exp.put(x, t, t, Im2.Load.put(Im2.Ref.local{t}, i, d, r))

def high.low(w0: Word(Nat.add(16n, 16n))) -> Word(( 8n)):
  Sh.Word.high(8n, 8n, Sh.Word.low(16n, 16n, w0))

def Give.move(e: Im.Exp, t: Nat, d: Nat, r: Im2.Out) -> Im2.Out:
  Im2.Give(Im5.Op.move{}, Im2.Exp.ref(e, True{}, t), Im2.Ref.any{}, d, r)

def is_eq.zero(k: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(Im.Name.zero(), k)

def fits.of3(y: Im.Cell, +us: List<&2, Im.Wd>) -> Bool:
  Im.Cell.fits(y, List.length(&2, Im.Wd, us), us)

def run.snoc(k0: Nat, d: Im.Ins, ws: List<&2, Im.Wd>, w: Im.Wd, s2: Im.State, fs: List<&2, Im.Fun>) -> Im.Res:
  Im.Ins.run(k0, d, Im.Wds.snoc(ws, w), s2, fs)

def High.word(p: Nat) -> U32:
  Wo.High(Wo.Kind.word(1n+p), 16)

def is_eq.u32(k: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(Im.Name.u32(), k)

def add.of6(pc3: U32) -> U32:
  U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4)

def mode.mode(y: Im2.Ref, +at: U32, x: Im2.Ref) -> Im2.Mode:
  Im2.Ref.mode(y, U32.add(at, Im2.Mode.size(Im2.Ref.mode(x, at))))

def Instr.host() -> Im2.Instr:
  Im2.Instr{Im5.Op.host{}, Im2.Ref.any{}, Im2.Ref.any{}, 0, Im2.Word32.k{6}}

def low.low(w0: Word(Nat.add(16n, 16n))) -> Word(8n):
  Sh.Word.low(8n, 8n, Sh.Word.low(16n, 16n, w0))

def fits.of2(b: List<&2, Word(8n)>) -> Bool:
  Im.Nat.fits(List.length(&2, Word(8n), b))

def add.of5(w0: List<&2, Im.Wd>) -> Nat:
  Nat.add(List.length(&2, Im.Wd, w0), 0n)

def is_le.of2(n: Nat, p: Nat, l: U32) -> Bool:
  Nat.is_le(Nat.add(n, p), U32.to_nat(l))

def snoc.ptr(vs: List<&2, Im.Wd>, wx: Im.Wd, wy: Im.Wd, h: Nat) -> List<&2, Im.Wd>:
  Im.Wds.snoc(vs, Im.Wd.ptr{Im.Cell.pair{Im9.Quan.Q0{}}, Im.Cell.is_data(Im.Cell.pair{Im9.Quan.Q0{}}, [wx, wy]), h, True{}})

def is_eq.succ(k: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(Im.Name.succ(), k)

def put.ref(x: Im.Exp, t: Nat, i: Nat, d: Nat, r: Im2.Out) -> Im2.Out:
  Im2.Load.put(Im2.Exp.ref(x, False{}, t), i, d, r)

def is_eq.wnil(k: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(Im8.Program.name.wnil(), k)

def ptr.is_data(+y: Im.Cell, us: List<&2, Im.Wd>, b: Nat) -> Im.Wd:
  Im.Wd.ptr{y, Im.Cell.is_data(y, us), b, True{}}

def from_nat.of5(xs: List<&2, U32>) -> U32:
  U32.from_nat(List.length(&2, U32, xs))

def Test.eq(t2: Nat, q0: Im2.Out, p12: Im2.Out) -> Im2.Out:
  Im2.Test(Im5.Op.eq{}, Im2.Ref.local{t2}, Im2.None64(), Im2.Out.count(q0), p12)

def add.of4(a: Nat, b: Nat) -> Nat:
  Nat.add(Nat.double(a), Nat.double(b))

def with_control.of2(m5: Me.Buffers) -> Me.Buffers:
  Im6.Spirv.with_control(m5, 0, 0)

def double.of2(n: Nat) -> Nat:
  Nat.double(Nat.double(Nat.double(n)))

def snoc.num(ls: List<&2, Im.Wd>, pg: Nat) -> List<&2, Im.Wd>:
  Im.Wds.snoc(ls, Im.Wd.num{pg})

def ref.of3(a: Im.Exp, vs: List<&2, Im.Wd>) -> Im2.Ref:
  Im2.Exp.ref(a, False{}, List.length(&2, Im.Wd, vs))

def is_eq.wcon(k: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(Im8.Program.name.wcon(), k)

def of.new(bs: List<&2, Im2.Body>) -> Im7.Labels:
  Im7.Labels.of(bs, Im7.Labels.new())

def append.of2(zs: List<&2, Im2.Body>, r: List<&2, Im2.Body>) -> List<&2,  Im2.Body>:
  List.append(&2, Im2.Body, zs, r)

def set.at(m: List<&2, Im.Wd>, ws: List<&2, Im.Wd>, q: Nat) -> List<&2, Im.Wd>:
  Im.Wds.set(m, Im.Flat.at(), Im.Wd.flat{ws, q})

def length.of5() -> Nat:
  List.length(&2, U32, Im5.Machine.words())

def sub.of2(a: Nat, c: Nat) -> U32:
  U32.sub(U32.from_nat(a), U32.from_nat(c))

def snoc.snoc(ls: List<&2, Im.Wd>, a1: Im.Wd, a2: Im.Wd) -> List<&2, Im.Wd>:
  Im.Wds.snoc(Im.Wds.snoc(ls, a1), a2)

def Instr.go(r: Im2.Out, no: Im2.Out) -> Im2.Instr:
  Im2.Instr{Im5.Op.go{}, Im2.Ref.any{}, Im2.Ref.any{}, 0, Im2.Far(Im2.Out.count(r), no)}

def local.of2(vs: List<&2, Im.Wd>) -> Im2.Ref:
  Im2.Ref.local{List.length(&2, Im.Wd, vs)}

def or.of3(wo: Word(8n)) -> Word(8n):
  Word.or(8n, wo, Word.zero(8n))

def is_valid.program(c: Pr.Source, ds: List<&2, Nat>) -> Bool:
  Im.Program.is_valid(Pr.Source.program(c), ds)

def ok2.of2(x: Im.Exp, vs: List<&2, Im.Wd>) -> Bool:
  Im2.Exp.ok2(x, True{}, List.length(&2, Im.Wd, vs))

def ref.of2(x: Im.Exp, vs: List<&2, Im.Wd>) -> Im2.Ref:
  Im2.Exp.ref(x, True{}, List.length(&2, Im.Wd, vs))

def add.of3(rest: List<&2, Im.Wd>, x: Nat) -> Nat:
  Nat.add(List.length(&2, Im.Wd, rest), 1n+x)

def State.of4(ws: List<&2, Im.Wd>, gs_r: List<&2, Im.Wd>, pg: Nat, most: U32, oks: List<&2, Bool>, tail: List<&2, Bool>) -> Im.State:
  Im.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks, tail)}

def from_nat.of4(s: Nat, k: Nat) -> U32:
  U32.from_nat(Im.Flat.code(s, k))

def is_lt.of3(s: Nat, k: Nat) -> Bool:
  U32.is_lt(from_nat.of4(s, k), 16777216)

def or.of6(s: Nat, k: Nat) -> U32:
  U32.or(16777216, from_nat.of4(s, k))

def Test.kind(+x: Im2.Ref, +i: Nat, +d: Nat, +r: Im2.Out, s0: Im.Special) -> Im2.Out:
  Im2.Test(Im5.Op.kind{}, x, Im2.Packed(), Im2.Out.count(Im2.Load.put(x, i, d, r)), Im2.Calc.put(Im2.Special.field(s0, i, x), d, Im2.Go(Im2.Out.count(r), Im2.Load.put(x, i, d, r))))

def cat.cat(b: Word(8n), c: Word(8n), d: Word(8n)) -> Word(Nat.add(8n, ( 16n))):
  Sh.Word.cat(8n, 16n, b, Sh.Word.cat(8n, 8n, c, d))

def cat.cat2(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> Word(Nat.add(8n, ( 24n))):
  Sh.Word.cat(8n, 24n, a, cat.cat(b, c, d))

def pages.of2(top: Nat) -> U32:
  Im7.Frames.pages(U32.from_nat(top))

def body.of(regs: List<&2, Im.Wd>, top: Nat) -> Im2.Body:
  Im2.Out.body(Im7.Boot.out.of(regs, pages.of2(top)), Im7.Fn.boot(), 0n)

def out_of_memory.of2() -> Im6.Spirv.Outcome:
  Im6.Spirv.Outcome.out_of_memory{}

def next.of2(x: Im.Exp, vs: List<&2, Im.Wd>) -> Nat:
  Im2.Exp.next(x, True{}, List.length(&2, Im.Wd, vs))

def mode.of2(x: Im2.Ref, kc: U32, pc: U32) -> Im2.Mode:
  Im2.Ref.mode(x, U32.sub(kc, pc))

def or.of2(p: Nat) -> U32:
  U32.or(32, U32.from_nat(1n+p))

def need.Const(rx: Im2.Ref, p: Nat) -> Im2.Step:
  Im2.Step.need{Im5.Op.high{}, rx, Im2.Const(47, or.of2(p))}

def need.high(rx: Im2.Ref, k: List<&2, Word(8n)>, p: Nat) -> Im2.Step:
  Im2.Step.need{Im5.Op.high{}, rx, Im2.Ref.const{Im2.Word32.k{4294967215}, Im2.Word32.high{k, or.of2(p)}}}

def code.Out(body: Im.Ins, +arity: Nat) -> Im2.Out:
  Im2.Ins.code(body, arity, Im2.Out{0, arity, Nil{}})

def shln.of2(xs: List<&2, Im2.Instr>) -> U32:
  U32.shln(U32.from_nat(List.length(&2, Im2.Instr, xs)), 2n)

def shrn.of2(a: Nat) -> U32:
  U32.shrn(U32.from_nat(a), 29n)

def ref.next(y: Im.Exp, +x: Im.Exp, +vs: List<&2, Im.Wd>) -> Im2.Ref:
  Im2.Exp.ref(y, Im2.Exp.ok2(x, True{}, List.length(&2, Im.Wd, vs)), Im2.Exp.next(x, True{}, List.length(&2, Im.Wd, vs)))

def is_lt.of2(k: Nat, n: Nat) -> Bool:
  U32.is_lt(U32.from_nat(k), U32.from_nat(n))

def ref.ok2(y: Im.Exp, +x: Im.Exp, +t: Nat) -> Im2.Ref:
  Im2.Exp.ref(y, Im2.Exp.ok2(x, True{}, t), Im2.Exp.next(x, True{}, t))

def need.need(+x: Im.Exp, +i: Nat, +y: Im.Exp, r: Im2.Out) -> Im2.Out:
  Im2.Exp.need(x, True{}, i, Im2.Exp.need(y, Im2.Exp.ok2(x, True{}, i), Im2.Exp.next(x, True{}, i), Im2.Put(Im5.Op.cell_two{}, Im2.Exp.ref(x, True{}, i), ref.ok2(y, x, i), 0n, r)))

def Put.return(q0: Im2.Out) -> Im2.Out:
  Im2.Put(Im5.Op.return{}, Im2.Wd.ref(Im.Status.none()), Im2.Ref.any{}, 0n, q0)

def put.fn() -> Im2.Out:
  Im2.Jump.put(Nil{}, Im2.Word32.fn{Im7.Fn.turn()}, 0n, 0n, Im7.Stop(5, Im7.End()))

def rest.of2(gs: List<&2, Maybe<&2, Nat>>) -> List<&2, Maybe<&2, Nat>>:
  Im6.Spirv.rest(Maybe<&2, Nat>, gs)

def high.of2(t: Im.Cell) -> Im2.Word32:
  Im2.Ptr.high(t, False{}, True{})

def const.Low8(len_es: Nat, t: Im.Cell) -> Im2.Ref:
  Im2.Ref.const{Im2.Word32.k{Im2.Low8(len_es)}, high.of2(t)}

def const.k(ct: Im.Cell) -> Im2.Ref:
  Im2.Ref.const{Im2.Word32.k{Im2.Low8(2n)}, high.of2(ct)}

def Let.Fp() -> Im4.Code:
  Im5.Let(Im5.Fp(), Im5.Kept(7, Im5.K(64)), Im5.Let(Im5.Alt(), Im5.Kept(8, Im5.Add(Im5.K(64), Im5.Shr(Im5.V(Im5.Two()), 1))), Let.Sp()))

def Let.U() -> Im4.Code:
  Im5.Let(Im5.U(), Im4.Exp.at{0, Im5.K(7)}, Im5.Let(Im5.Pc(), Im4.Exp.at{0, Im5.K(6)}, Let.Fp()))

def num.of2(i: List<&2, Word(8n)>) -> Im.Wd:
  Im.Wd.num{List.length(&2, Word(8n), i)}

def is_eq.of(k: List<&2, Word(8n)>, m: Nat) -> Bool:
  Nat.is_eq(Im2.Special.count(Im.Special.of(k)), m)

def put.Go(a: Im.Exp, +d: Nat, +t: Nat, +r: Im2.Out, b: Im.Exp) -> Im2.Out:
  Im2.Exp.put(a, d, t, Im2.Go(Im2.Out.count(r), Im2.Exp.put(b, d, t, r)))

def from_nat.of3() -> U32:
  U32.from_nat(Im3.Start.pages())

def mode.size(y: Im2.Ref, +kc: U32, +pc: U32, x: Im2.Ref) -> Im2.Mode:
  Im2.Ref.mode(y, U32.add(U32.sub(kc, pc), Im2.Mode.size(Im2.Ref.mode(x, U32.sub(kc, pc)))))

def run.run(o: Im.Test, x: Im.Exp, +ws: List<&2, Im.Wd>, +m: List<&2, Im.Wd>, +gs: List<&2, Im.Wd>, +pages: Nat, y: Im.Exp) -> Maybe<&2, Bool>:
  Im.Exp.test.run(o, Im.Exp.run(x, ws, m, gs, pages), Im.Exp.run(y, ws, m, gs, pages))

def const.fn(u: Nat) -> Im2.Ref:
  Im2.Ref.const{Im2.Word32.fn{Im.Fn.rt{u}}, Im2.Word32.k{0}}

def ws.get(m: List<&2, Im.Wd>) -> List<&2, Im.Wd>:
  Im.Flat.ws(Im.Mem.get(m, Im.Flat.at()))

def length.of6(ws: List<&2, Im.Wd>) -> Nat:
  List.length(&2, Im.Wd, ws.get(ws))

def State.of3(ws_m: List<&2, Im.Wd>, gs_r: List<&2, Im.Wd>, pg: Nat, most: U32, es: List<&2, Bool>) -> Im.State:
  Im.State{ws_m, gs_r, pg, U32.to_nat(most), es}

def of3.of2(ws_m: List<&2, Im.Wd>, gs_r: List<&2, Im.Wd>, pg: Nat, most: U32, es: List<&2, Bool>) -> Im.State:
  State.of3(ws_m, gs_r, pg, most, es)

def run.of2(nf: Nat, body: Im.Ins, vs_args: List<&2, Im.Wd>, ws: List<&2, Im.Wd>, gs_r: List<&2, Im.Wd>, pg: Nat, most: U32, oks: List<&2, Bool>, fs: List<&2, Im.Fun>) -> Im.Res:
  Im.Ins.run(nf, body, vs_args, of3.of2(ws, gs_r, pg, most, oks), fs)

def add.of2(us: List<&2, Im.Wd>, b: Nat) -> Nat:
  Nat.add(List.length(&2, Im.Wd, us), b)

def is_le.words(us: List<&2, Im.Wd>, b: Nat, pages: Nat) -> Bool:
  Nat.is_le(add.of2(us, b), Nat.mul(pages, Im.Page.words()))

def length.of4(ws: List<&2, Im2.Word32>) -> Nat:
  List.length(&2, Im2.Word32, ws)

def mul.of2(q: Nat) -> U32:
  U32.mul(U32.from_nat(q), 16384)

def from_nat.of2(ws: List<&2, Im.Wd>) -> U32:
  U32.from_nat(List.length(&2, Im.Wd, ws))

def pages.get(m: List<&2, Im.Wd>) -> Nat:
  Im.Flat.pages(Im.Mem.get(m, Im.Flat.at()))

def set.get(+m: List<&2, Im.Wd>, c2: Nat) -> List<&2, Im.Wd>:
  Im.Wds.set(m, Im.Flat.at(), Im.Wd.flat{ws.get(m), Nat.add(c2, pages.get(m))})

def set.flat(+m: List<&2, Im.Wd>, a: Nat, w: Im.Wd) -> List<&2, Im.Wd>:
  Im.Wds.set(m, Im.Flat.at(), Im.Wd.flat{Im.Flat.sets(ws.get(m), a, w), pages.get(m)})

def length.of3(xs: List<&2, Im.Wd>, z: Im.Wd) -> Nat:
  List.length(&2, Im.Wd, Im.Wds.snoc(xs, z))

def of2.of2(ws_m: List<&2, Im.Wd>, gs_r: List<&2, Im.Wd>, pg: Nat, most: U32) -> Im.State:
  Im.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}

def length.of2(acc_vs: List<&2, Im.Wd>) -> Nat:
  List.length(&2, Im.Wd, acc_vs)

def from_nat.of6(acc_vs: List<&2, Im.Wd>) -> U32:
  U32.from_nat(length.of2(acc_vs))

