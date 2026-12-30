# Read edits through the real patch host and the public wire.
# ==========================================================

import Base
import ../../Shared/bittree.bend as Bt
import ../../Book/impl.bend as Bk
import ../../Compiler/Build/impl.bend as Bd
import ../../Compiler/Native/impl.bend as Nt
import ../../Incremental/Engine/core.bend as Co
import ../../Incremental/Engine/steps.bend as Is
import ../../Incremental/Engine/spirv.bend as Es
import ../../Session/Server/core.bend as Sc
import ../../Session/Server/contract.bend as G
import ../../Session/Server/spirv.bend as Ss
import ../../Session/pieces.bend as H
import ../shared/target.bend as T
import ../shared/walk.bend as Wk
import ./Build/impl.bend as C
import ./Code/impl.bend as Cd
import ./Link/impl.bend as Lk
import ./Link/edit.bend as Ed
import ./Link/host.bend as J
import ./tuning.bend as Tune

def Compiled(c: Es.Compiled(), h: J.Host) -> G.Session<Es.Engine(), J.Host>:
  match c:
    case Co.Compiled{ps, next, _}:
      G.Session{next, J.Host.applies(ps, h)}

def Compile(en: Es.Engine(), h: J.Host) -> G.Session<Es.Engine(), J.Host>:
  Compiled(Es.Engine.compile(en), h)

def After(o: Bd.Own, n: Nat, xs: List<&2, Is.Step>) -> T.Bytes():
  G.History(~Es.Engine(), ~J.Host, ~Es.Engine.load, ~Es.Engine.edit, ~Compile, ~J.Host.bytes,
    xs, G.Session{Es.Engine.open(Ed.Runtime.own(Lk.Box{}, o), n), J.Host{Nil{}, Nil{}, Bt.BitTree.none{}, 0n}})

def Fresh(o: Bd.Own, n: Nat, ds: G.Book()) -> T.Bytes():
  C.Book.build(Lk.Box{}, o, n, ds)

def Live(t: Nat, o: Bd.Own, n: Nat, q: T.Bytes()) -> Sc.Live:
  Ss.Live.run(t, Ss.Server.open(Lk.Box{}, o, n), q)

def Client.join(+ps: List<&2, H.Piece>) -> T.Bytes():
  H.Host.row(1n, ps, 77, 0, H.Host.row(1n, ps, 72, 0,
    H.Host.row(U32.to_nat(H.Host.count(ps, 78)), ps, 70, 0, Nil{})))

def Client.module(rs: List<&2, T.Bytes()>) -> T.Bytes():
  Client.join(H.Client.pieces(rs, Nil{}))

def Fast(o: Bd.Own, n: Nat, +ds: G.Book()) -> Bool:
  Maybe.is_some(&2, T.Bytes(), C.BoxFuns.fast(C.BoxOwn.funs(C.BoxOwn{Lk.Box{}, o}),
    Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))

def Walk.has(w: Wk.Walk<Bd.Book, List<&2, Cd.Body>>, h: Nt.Home) -> Bool:
  match w:
    case Wk.Walk{_, hs, _, _, _}:
      Wk.Homes.has(Wk.Seen<List<&2, Cd.Body>>, h, hs)

def Has(o: Bd.Own, h: Nt.Home, +kn: Bd.Known, +ds: G.Book()) -> Bool:
  Walk.has(Wk.Program.walk(~Bd.Book, ~List<&2, Cd.Body>, ~C.Bodies.homes,
    ~(st => k => Wk.Book.get(~Tune.limits(), ~List<&2, Cd.Body>, ~C.Obj.of, st, k)),
    Bd.Defs.of(ds), C.Bodies.homes(C.Funs.bodies(Bd.Own.funs(~Tune.layout(), o), C.Funs.bodies(Bd.Start.funs(kn), Nil{}))),
    Bd.Book{Bd.Defs.of(ds), kn}), h)
