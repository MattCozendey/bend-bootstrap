import Base
import ../src/Shared/shared.bend as Sd
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Compiler/Runtime/impl.bend as Rt
import ../src/Targets/Pair/packet.bend as Pk
import ../src/Targets/Pair/Model/impl.bend as F
import ../src/Targets/shared/roles/codec.bend as Cd
import ./fields.bend as Fi

def u(x: U32) -> Nt.Exp:
  Cd.Exp.u32(x)

# a fork: ticket 300, at 5; a retire of the key 4; a block at 70000 of 24 bytes with the key 5
# and the child 200. The receiver of today's Packet.read stands in front as the field 0
def Fork() -> Nt.Ins:
  Cd.Block.put([u(2), u(300), u(5)], Fi.B(), Rt.A(32n), Rt.N(0n), 0n, x => n =>
    Cd.Fields.put([u(0)], Fi.B(), Rt.A(32n), x, n, x1 => n1 => Cd.Entry.put(u(0), u(0), [u(4)], Fi.B(), Rt.A(32n), x1, n1, x2 => n2 =>
      Cd.Fields.put([u(0)], Fi.B(), Rt.A(32n), x2, n2, x3 => n3 => Cd.Entry.put(u(70000), u(24), [u(5), u(1), u(200)], Fi.B(), Rt.A(32n), x3, n3, x4 => _ => Nt.Ins.ret{x4})))))

def Read(bs: Maybe<&2, Fi.Bs()>) -> Maybe<&2, Pk.Packet>:
  match bs:
    case Some{b}:
      Pk.Packet.read(b)
    case None{}:
      None{}

def fork() -> {Read(Fi.Wrote.of(Nt.Ins.run(40n, Fork(), Nil{}, Fi.S0(), Cd.Codec.funs(Fi.B())))) ==
    Some{Pk.Packet{F.Field.put(2n, F.Field.put(300n, F.Field.put(5n, Nil{}))), [Pk.Entry{0n, 0n, 0n, F.Field.put(4n, Nil{})},
      Pk.Entry{0n, 70000n, 24n, F.Field.put(5n, F.Field.put(1n, F.Field.put(200n, Nil{})))}]}} : Maybe<&2, Pk.Packet>}:
  {==}
