import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ./codec.bend as Cd
import ./block.bend as Bl
import ./slots.bend as Ss

# Commands with values
# ====================
#
# What both roles read in a row of commands (Pair/role.bend): a value as the cells that it has, and
# the cells that are free again. The value of a cell stays in its slot until then, and other cells
# can point to it too: so its word says that it has more than one owner.

# the numbers of the functions here, of the codec, of a block and of the slots, and the slots
type Ways is Data:
  Ways{commands: Nat, codec: Nat, block: Nat, slots: Nat, table: Ss.Slots}

def Code.handle(b: Nat) -> Nat:
  b

def Code.kids(b: Nat) -> Nat:
  Nat.add(1n, b)

def Code.evict(b: Nat) -> Nat:
  Nat.add(2n, b)

# how many functions there are
def Code.count() -> Nat:
  3n

def Ret.none() -> Nt.Ins:
  Rt.Ret(Nt.Wd.none{})

# the place after what was read
def Exp.next() -> Nt.Exp:
  Nt.Exp.load{Rt.A(Cd.Place.at()), 0n}

def Next.set(x: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.store{Rt.A(Cd.Place.at()), 0n, x, c}

# p, x, r, n: read the n slices from the place x on, and give the value of the cell r; or none when
# it is not here. The slot of a slice that has no value here is free after it, and the place after
# all of them is known in any case. A slice has room for its children and its cells: a word of
# memory for each byte of it. A slice that can not be read is read once more after room for its arrays
# was made: each word of it gives two words of them at most
def Fun.handle(w: Ways) -> Nt.Fun:
  match w:
    case Ways{+b, +c, bl, +sl, +s}:
      +p = Rt.L(0n)
      +root = Ss.Slot.cell(Rt.L(2n))
      +hp = Rt.Reg(Nt.Reg.hp())
      +next = Rt.Go(Code.handle(b), [p, Rt.L(10n), Rt.L(2n), Rt.Sub(Rt.L(3n), Rt.N(1n))])
      +words = {Rt.Op1(Nt.Op.words{}, Rt.Op1(Nt.Op.num{}, Rt.L(8n))) : Nt.Exp}
      +row = {[p, Rt.L(9n), Rt.L(10n), Rt.Plus(hp, words)] : List<&2, Nt.Exp>}
      +lost = Ss.Slot.free(sl, Ss.Slot.cell(Rt.L(4n)), next)
      Rt.Def(Code.handle(b), 4n, Rt.Eq(Rt.L(3n), Rt.N(0n), Next.set(Rt.L(1n), Ss.Slot.is(s, root, Ss.State.value{}, Nt.Ins.ret{Ss.Slot.value(s, root)}, Ret.none())),
        Cd.Field.get(c, p, Rt.L(1n), Cd.Field.get(c, p, Exp.next(), Nt.Ins.let{hp, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(hp, Rt.Op1(Nt.Op.num{}, Rt.L(5n))),
          Nt.Ins.call{Code.kids(b), [p, Exp.next(), Rt.L(6n), Rt.Op1(Nt.Op.num{}, Rt.L(5n)), Rt.W(Nt.Wd.num{0n})],
            Cd.Field.get(c, p, Exp.next(), Nt.Ins.let{Exp.next(), Nt.Ins.let{Nt.Exp.op{Nt.Op.add{}, Rt.L(9n), Rt.Op1(Nt.Op.num{}, Rt.L(8n))}, Rt.If1(Nt.Test.none{}, Rt.L(7n), lost,
              Nt.Ins.store{Rt.A(Bl.Kids.at()), 0n, Rt.L(6n), Nt.Ins.call{Bl.Code.read(bl), row,
                Rt.If1(Nt.Test.none{}, Rt.L(11n), Nt.Ins.call{Rt.Rt.array.high(), [Rt.Mul(Rt.N(2n), words)], Rt.If1(Nt.Test.none{}, Rt.L(12n), lost, Nt.Ins.call{Bl.Code.read(bl), row,
                  Rt.If1(Nt.Test.none{}, Rt.L(13n), lost, Ss.Slot.put(sl, Ss.Slot.cell(Rt.L(4n)), Ss.State.value{}, Rt.Op1(Nt.Op.share{}, Rt.L(13n)), next))})}, Ss.Slot.put(sl, Ss.Slot.cell(Rt.L(4n)), Ss.State.value{}, Rt.Op1(Nt.Op.share{}, Rt.L(11n)), next))}})}})}}}))))

def Kids.next(b: Nat, ok: Nt.Exp) -> Nt.Ins:
  Rt.Go(Code.kids(b), [Rt.L(0n), Exp.next(), Rt.Plus(Rt.L(2n), Rt.N(1n)), Rt.Sub(Rt.L(3n), Rt.N(1n)), ok])

# p, x, k, m, ok: the values of the m cells from the place x on go to the words from k on. Gives
# ok, or none when one of them is not here
def Fun.kids(w: Ways) -> Nt.Fun:
  match w:
    case Ways{+b, c, _, _, +s}:
      +cell = Ss.Slot.cell(Rt.L(5n))
      Rt.Def(Code.kids(b), 5n, Rt.Eq(Rt.L(3n), Rt.N(0n), Next.set(Rt.L(1n), Nt.Ins.ret{Rt.L(4n)}),
        Cd.Field.get(c, Rt.L(0n), Rt.L(1n), Ss.Slot.is(s, cell, Ss.State.value{}, Nt.Ins.store{Rt.L(2n), 0n, Ss.Slot.value(s, cell), Kids.next(b, Rt.L(4n))},
          Kids.next(b, Rt.W(Nt.Wd.none{}))))))

# p, x, n: the n cells from the place x on are free. Gives the place after them
def Fun.evict(w: Ways) -> Nt.Fun:
  match w:
    case Ways{+b, c, _, sl, _}:
      Rt.Def(Code.evict(b), 3n, Rt.Eq(Rt.L(2n), Rt.N(0n), Nt.Ins.ret{Rt.L(1n)},
        Cd.Field.get(c, Rt.L(0n), Rt.L(1n), Ss.Slot.free(sl, Ss.Slot.cell(Rt.L(3n)), Rt.Go(Code.evict(b), [Rt.L(0n), Exp.next(), Rt.Sub(Rt.L(2n), Rt.N(1n))])))))

def Commands.funs(+w: Ways) -> List<&2, Nt.Fun>:
  [Fun.handle(w), Fun.kids(w), Fun.evict(w)]
