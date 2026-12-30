# The relocated and fresh programs use the same selected bodies.
# =============================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Build/impl.bend as Bd
import ../../shared/label.bend as Lb
import ../tuning.bend as Tune
import ../Build/impl.bend as C
import ../Code/impl.bend as Cd
import ./impl.bend as Lk

def Bytes() -> Data:
  List<&2, Word(8n)>

def Bodies() -> Data:
  List<&2, Cd.Body>

type Order<-xs: Bodies(), -ys: Bodies()> is Data:
  Order.same{e: {xs == ys : Bodies()}}
  Order.keep{b: Cd.Body, x: Bodies(), y: Bodies(), left: {xs == Con{b, x} : Bodies()}, right: {ys == Con{b, y} : Bodies()}, rest: Order<x, y>}
  Order.swap{a: Cd.Body, b: Cd.Body, z: Bodies(), left: {xs == Con{a, Con{b, z}} : Bodies()}, right: {ys == Con{b, Con{a, z}} : Bodies()}}
  Order.then{mid: Bodies(), first: Order<xs, mid>, last: Order<mid, ys>}

def Body.pad(b: Cd.Body, count: Nat) -> Cd.Body:
  match b:
    case Cd.Body{f, top, _, ws}:
      Cd.Body.of(f, top, List.append(&2, Cd.Word32, ws, List.replicate(Cd.Word32, count, Cd.Word32.k{0})))

def Bodies.pad(bs: Bodies(), gaps: List<&2, Nat>) -> Bodies():
  match bs gaps:
    case Con{b, rest} Con{n, ns}:
      Con{Body.pad(b, n), Bodies.pad(rest, ns)}
    case bs0 _:
      bs0

def Boot(top: U32) -> Cd.Body:
  Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(top)), Lk.Fn.boot(), 0n)

def Moved(+top: U32, +tail: Bodies(), actual: Bytes()) -> Type:
  Sigma<Bodies(), ordered =>
    Order<tail, ordered> &
      Sigma<List<&2, Nat>, gaps =>
        Sigma<Bodies(), placed =>
          {placed == Bodies.pad(Con{Boot(top), ordered}, gaps) : Bodies()} &
            Sigma<List<&2, U32>, code =>
              {Lk.Bodies.code.if(True{}, placed, Lk.Bodies.places(placed), Lk.Labels.of(Con{Boot(top), tail}, Lb.Labels.none()), top) ==
                Some{code} : Maybe<&2, List<&2, U32>>} &
                {Lk.Code.fit.in(code, Lk.Box.limit(Lk.Box{})) == Some{code} : Maybe<&2, List<&2, U32>>} &
                {actual == C.Code.bytes.box(Lk.Box{}, code) : Bytes()}>>>>

def From(+bs: Bodies(), most: U32, actual: Bytes(), fresh: Bytes()) -> Type:
  {C.Bodies.bytes.of(Lk.Box{}, bs, most) == Some{fresh} : Maybe<&2, Bytes()>} &
    Moved(U32.from_nat(Lk.Bodies.top(bs, 8n)), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}, actual)

def Chosen(+fast: Bodies(), plain: Bodies(), +actual: Bytes(), +fresh: Bytes()) -> Type:
  From(fast, C.Locals.few(), actual, fresh) |
    ({C.Bodies.bytes.of(Lk.Box{}, fast, C.Locals.few()) == None{} : Maybe<&2, Bytes()>} &
      From(plain, C.Locals.most.of(Lk.Box{}), actual, fresh))

def Same(+o: Bd.Own, +n: Nat, +ds: List<&2, Bk.Def>, +actual: List<&2, Word(8n)>, +fresh: List<&2, Word(8n)>) -> Type:
  {fresh == C.Book.build(Lk.Box{}, o, n, ds) : Bytes()} &
    ({actual == fresh : Bytes()} |
      Chosen(C.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)),
        C.Book.bodies.of(Bd.Own.funs(~Tune.layout(), o), Bd.Defs.of(ds), Bd.Known.plain(Bd.Known.of(~Tune.limits(), n, ds))),
        actual, fresh))
