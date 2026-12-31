import Base
import ../../src/Compiler/Native/impl.bend as Nt
import ../../src/Compiler/Runtime/impl.bend as Rt
import ../../src/Compiler/Select/impl.bend as Sl
import ../../src/Compiler/Flow/impl.bend as Fl
import ../../src/Compiler/Flow/spec.bend as Fs
import ../../src/Program/impl.bend as Pg
import ../../src/Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../src/Targets/Pair/role.bend as Ro
import ../../src/Targets/Pair/body.bend as B
import ../../src/Targets/Pair/partner.bend as Pa
import ../../src/Targets/shared/roles/names.bend as Nm
import ../../src/Targets/shared/roles/pays.bend as Py
import ../../src/Targets/shared/roles/slots.bend as Ss
import ../../src/Targets/shared/roles/block.bend as Bl
import ../../src/Targets/shared/roles/codec.bend as Cd
import ../../src/Targets/shared/roles/cut.bend as Cu
import ../../src/Targets/shared/roles/message.bend as Ms
import ../../src/Targets/shared/roles/main.bend as Ma
import ../../src/Targets/shared/roles/worker.bend as Wo
import ../../src/Targets/shared/roles/proofs/names_spec.bend as Ns

import ../../src/Targets/Pair/read.bend as Rd
import ../../src/Shared/shared.bend as Sd

def Lay() -> Rt.Layout:
  Rt.Layout{64, 48, 8, 16, 1, 1, 8, 0n}

def Sl0() -> Ss.Slots:
  Ss.Slots{40n, 16n}

def Pays0() -> Py.Pays:
  Py.Pays{0n, 64n, 256n, 32n, 2n, 1n}

def Names0() -> Nm.Names:
  Nm.Prog.names(Fs.Prog{Nil{}, Nil{}})

def Fr() -> Nt.Fn:
  Nt.Fn.rt{300n}

def Cut0() -> Nt.Fn:
  Nt.Fn.rt{301n}

def Blocks0(b: Nat) -> List<&2, Nt.Fun>:
  Bl.Block.funs(b, Names0(), Bl.No())

def Main0() -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, Ma.Role.funs(400n, Lay(), Pays0(), Sl0(), Nil{}, Blocks0(Ma.Code.block(400n))), Con{Ma.Fun.output(400n, Lay()), Rt.Runtime.funs.of(Lay())})

def State0(ws: List<&2, Nt.Wd>, a: Nat, hp: Nat, lows: List<&2, Nt.Wd>, next: Nt.Wd) -> Nt.State:
  Nt.State{Nt.Mem.put(ws, Nt.Mem.put(lows, Nil{}, 24n), a), Gc.Regs.words(Gc.Regs{hp, Rt.Layout.lim(Lay()), Nt.Wd.adr{112n}, Nt.Wd.adr{200n}, 112n, 300n, 8192n, next}), 1n, 1n, Nil{}}

# the words 24 to 41, with the ticket t at 26 and the slots 40, 41
def Lows(t: Nat, +slot: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  List.append(&2, Nt.Wd, [Nt.Wd.num{0n}, Nt.Wd.num{64n}, Nt.Wd.num{t}, Nt.Wd.nil{}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{List.length(&2, Nt.Wd, slot)},
    Nt.Wd.u32{Word.zero(32n)}, Nt.Wd.num{0n}, Nt.Wd.num{2n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{9n}, Nt.Wd.num{0n}], slot)

# what the host reads after a step that ends with a message
def Heard(r: Nt.Res) -> Maybe<&2, List<&2, Word(8n)>>:
  match r:
    case Nt.Res.ret{Nt.Wd.num{3n}, s}: Nt.State.read(s)
    case _: None{}

def At(r: Nt.Res, +a: Nat, n: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  match r:
    case Nt.Res.ret{_, Nt.State{+m, _, +pages, _, _}}: Nt.Mem.bytes(n, 0n, a, m, pages)
    case _: None{}

# 6, wait: v, j with the offer 2 open, whose slot is 4
def Wait0() -> Nt.Res:
  Gc.Fn.run(200n, Nt.Fn.rt{Ma.Code.join(400n)}, [Nt.Wd.nat{7n}, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, 2n, False{}}],
    State0([Nt.Wd.nil{}], 64n, 64n, Lows(3n, [Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{1n}]), Nt.Wd.nil{}), Main0())


# 6, ask: the end of a request of x bytes at 80
def Ask0(x: Nat) -> Nt.Res:
  Gc.Fn.run(200n, Nt.Fn.rt{Rt.Rt.output()}, [Nt.Wd.ctor{Pg.Program.name.nil()}, Nt.Wd.adr{80n}, Nt.Wd.num{x}, Nt.Status.more()], State0([Nt.Wd.nil{}], 64n, 64n, Lows(1n, Nil{}), Nt.Wd.nil{}), Main0())



# 7: the call A of two words is about to run on the frame Fr of the values 7, 5 and nil, and the mask says that the level 2 stays
def Bottom() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, 2n, False{}}

def Offer0(mask: U32, most: Nat) -> Nt.Res:
  Gc.Fn.run(400n, Nt.Fn.rt{Ma.Code.offer(400n, 2n, List.length(&2, Nt.Fun, Blocks0(Ma.Code.block(400n))))},
    [Nt.Wd.nat{5n}, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, 64n, True{}}, Nt.Wd.hdr{4n, Nt.Fn.rt{302n}}, Sl.Wd.of(Fl.Val.u32{22}), Sl.Wd.of(Fl.Val.u32{mask}), Nt.Wd.fun{Cut0()}],
    State0([Nt.Wd.hdr{5n, Fr()}, Bottom(), Nt.Wd.nat{7n}, Sl.Wd.of(Fl.Val.u32{22}), Nt.Wd.nil{}], 64n, 69n, Nt.Wds.set(Lows(1n, Nil{}), 14n, Nt.Wd.num{most}), Nt.Wd.nil{}), Main0())

def Frames0() -> B.Names:
  Ns.Names.of(Names0(), [B.Func{22, Fr()}])


def Read0(bs: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, B.Item>:
  match bs:
    case Some{xs}: B.Body.is(Frames0(), Nil{}, xs)
    case None{}: None{}



# Numbers for the reader of the trial
# -----------------------------------

def Us() -> Data:
  List<&2, U32>

def Plus(a: Us(), b: Us()) -> Us():
  List.append(&2, U32, a, b)

def U32.bytes(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(x), Con{Sd.Byte.from_u32(U32.shrn(x, 8n)), Con{Sd.Byte.from_u32(U32.shrn(x, 16n)), Con{Sd.Byte.from_u32(U32.shrn(x, 24n)), r}}}}

def Us.bytes(xs: Us()) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}: Nil{}
    case Con{x, rest}: U32.bytes(x, Us.bytes(rest))

def Val.show(v: Fl.Val) -> Us():
  match v:
    case Fl.Val.nat{n}: [7001, U32.from_nat(n)]
    case Fl.Val.u32{x}: [7002, x]
    case Fl.Val.opq{}: [7003]
    case Fl.Val.nil{}: [7004]
    case Fl.Val.con{a, b}: Con{7005, Plus(Val.show(a), Val.show(b))}
    case _: [7099]

def Nats.show(ns: List<&2, Nat>) -> Us():
  match ns:
    case Nil{}: [7010]
    case Con{n, rest}: Con{U32.from_nat(n), Nats.show(rest)}

def Item.show(x: Maybe<&2, B.Item>) -> Us():
  match x:
    case Some{B.Item.val{v}}: Con{6001, Val.show(v)}
    case Some{B.Item.call{Pa.Offer{_, vs, hs}}}: Con{6002, Plus(Val.show(vs), Nats.show(hs))}
    case Some{B.Item.hole{}}: [6003]
    case None{}: [6099]

def Body.show(bs: Maybe<&2, List<&2, Word(8n)>>) -> Us():
  match bs:
    case Some{xs}: Item.show(B.Body.is(Frames0(), Nil{}, xs))
    case None{}: [6098]

def Entries.show(es: List<&2, Ro.Entry>, +r: Nt.Res) -> Us():
  match es:
    case Nil{}: Nil{}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, k, _}, rest}: Plus([5001, U32.from_nat(a), U32.from_nat(n), k], Plus(Body.show(At(r, Nat.div(a, 8n), n)), Entries.show(rest, r)))
    case Con{Ro.Entry.retire{k}, rest}: Plus([5002, k], Entries.show(rest, r))

def Notes.show(ns: List<&2, Ro.Note>) -> Us():
  match ns:
    case Nil{}: Nil{}
    case Con{Ro.Note.fork{_, t, at}, rest}: Plus([4001, t, at], Notes.show(rest))
    case Con{Ro.Note.ready{t, at}, rest}: Plus([4002, t, at], Notes.show(rest))
    case Con{Ro.Note.none{t}, rest}: Plus([4003, t], Notes.show(rest))
    case Con{Ro.Note.drop{t}, rest}: Plus([4004, t], Notes.show(rest))

def Last.show(l: Ro.Last) -> Us():
  match l:
    case Ro.Last.go{}: [3001]
    case Ro.Last.ask{Ro.Spot{a, n}}: [3002, U32.from_nat(a), U32.from_nat(n)]
    case Ro.Last.wait{ts}: Con{3003, ts}

def Tell.show(w: Maybe<&2, Ro.Tell>, +r: Nt.Res) -> Us():
  match w:
    case Some{Ro.Tell{es, ns, l}}: Plus(Last.show(l), Plus(Notes.show(ns), Entries.show(es, r)))
    case None{}: [3099]

def Res.show(r: Nt.Res) -> Us():
  match r:
    case Nt.Res.ret{Nt.Wd.num{n}, _}: [2001, U32.from_nat(n)]
    case Nt.Res.ret{_, _}: [2002]
    case Nt.Res.trap{}: [2003]
    case Nt.Res.wrong{}: [2004]
    case Nt.Res.more{}: [2005]

def Heard.show(bs: Maybe<&2, List<&2, Word(8n)>>, +r: Nt.Res) -> Us():
  match bs:
    case Some{xs}: Tell.show(Rd.Tell.read(xs), r)
    case None{}: Res.show(r)

def Show(+r: Nt.Res) -> Us():
  Con{1000, Heard.show(Heard(r), r)}

# 8: a helper
# -----------

def Work0() -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, [Wo.Fun.next(400n, Sl0()), Wo.Fun.finish(400n, Lay()), Wo.Fun.pack(400n)], List.append(&2, Nt.Fun, Ms.Message.funs(Wo.Code.tell(400n), Wo.Code.codec(400n)),
    List.append(&2, Nt.Fun, Cd.Codec.funs(Wo.Code.codec(400n)), List.append(&2, Nt.Fun, Blocks0(Wo.Code.block(400n)), Rt.Runtime.funs.of(Lay())))))

def Frame.at(a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, True{}}

def Done0(prev: Nt.Wd, t: U32, v: Nt.Wd, made: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.hdr{5n, Cu.Hook.fn()}, prev, Sl.Wd.of(Fl.Val.u32{t}), v, Nt.Wd.num{made}]

def Start0(m: List<&2, Nt.Wd>, next: Nt.Wd, max: Nat) -> Nt.Res:
  Gc.Fn.run(9000n, Nt.Fn.rt{Wo.Code.finish(400n)}, [Nt.Wd.nil{}], Nt.State{m, Gc.Regs.words(Gc.Regs{81n, Rt.Layout.lim(Lay()), Nt.Wd.adr{112n}, Nt.Wd.adr{200n}, 112n, 300n, 8192n, next}), 1n, max, Nil{}}, Work0())

# three calls are done: 3 gave 7, 1 gave a function, 0 gave the list 4, 5; and the last one may have so many words
def Pack0(n: Nat, made: Nat, max: Nat) -> Nt.Res:
  +cells = List.append(&2, Nt.Wd, Done0(Nt.Wd.nil{}, 3, Nt.Wd.nat{7n}, 9n), List.append(&2, Nt.Wd, Done0(Frame.at(64n), 1, Nt.Wd.fun{Fr()}, 9n),
    List.append(&2, Nt.Wd, Done0(Frame.at(69n), 0, Nt.Wd.ptr{Nt.Cell.con{}, False{}, 79n, True{}}, made), [Nt.Wd.nat{4n}, Nt.Wd.nat{5n}])))
  Start0(Nt.Mem.put(cells, Nt.Mem.put(Nt.Wds.set(Lows(1n, Nil{}), 10n, Nt.Wd.num{n}), Nil{}, 24n), 64n), Bool.pick(Nt.Wd, Nat.is_eq(n, 0n), Nt.Wd.nil{}, Frame.at(74n)), max)

def Trial(n: Nat) -> Us():
  match n:
    case 0n: Show(Ask0(13n))
    case 1n: Show(Ask0(0n))
    case 2n: Show(Wait0())
    case 3n: Show(Offer0(10, 9n))
    case 4n: Show(Offer0(14, 9n))
    case 5n: Show(Offer0(14, 2n))
    case 6n: Show(Pack0(3n, 9n, 9n))
    case 7n: Show(Pack0(3n, 0n, 9n))
    case 8n: Show(Pack0(0n, 9n, 9n))
    case 9n: Show(Pack0(3n, 9n, 1n))
    case _: Nil{}

def Trials(n: Nat, +i: Nat) -> Us():
  match n:
    case 0n: Nil{}
    case 1n+m: Plus(Trial(i), Trials(m, 1n+i))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match i:
    case Nil{}: Us.bytes(Trials(10n, 0n))
    case Con{b, _}: Us.bytes(Trial(U32.to_nat(Sd.Byte.to_u32(b))))
