# The bodies of a linked program for many lanes are those of its source
# =====================================================================
#
# lanes_linked.bend says where each function is in the memory of the machine, and lanes_front.bend which function it is.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lab
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/layout.bend as Ly
import ../group.bend as Bg
import ./lanes_bodies.bend as Lb
import ./lanes_homes.bend as Lh
import ./lanes_front.bend as Lf
import ./lanes_linked.bend as Ln

def Bs() -> Data:
  List<&2, Cd.Body>

def joined(-rest: Bs(), -ps: Pl.Places, -ls: Lab.Labels, -ms: Re.Marks(), -m: Mm.Buffers, -at: U32, -f: Nt.Fn, -top: Nat, -len: U32, -ws: List<&2, Cd.Word32>,
  p: Re.Place.at(Re.Nums{ps, ls, ms}, f, at), c: De.Code(De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{}), m, at), t: Ly.There(rest, Re.Nums{ps, ls, ms}, m, U32.add(at, len))) -> Ly.There(Con{Cd.Body{f, top, len, ws}, rest}, Re.Nums{ps, ls, ms}, m, at):
  (pr, cr) = t
  ((p, pr), (c, cr))

# the marks do not say where a word is
def marked(bs: Bs(), +ps: Pl.Places, +ls: Lab.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32, h: Ly.There(bs, Re.Nums{ps, ls, Nil{}}, m, at)) -> Ly.There(bs, Re.Nums{ps, ls, ms}, m, at):
  match bs h:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{Cd.Body{+f, +top, +len, +ws}, +rest} Tuple{Tuple{p, pr}, Tuple{c, cr}}:
      joined(rest, ps, ls, ms, m, at, f, top, len, ws, p, c, marked(rest, ps, ls, ms, m, U32.add(at, len), (pr, cr)))

# the functions that the linker of the lanes gets for the book ds with the runtime rt
def Got(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> Bs():
  Bg.Bodies.bulk(Bg.Book.bodies(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))

def Nums(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +forks: Bool, +x: Nt.Fn, +hs: List<&2, Nt.Home>) -> Re.Nums:
  Lf.Nums(rt, n, ds, hs, Ln.Places(Got(rt, n, ds), forks), Ln.Labels(Got(rt, n, ds), forks), x)

# each function of the source of a program hs of the book is in m, at the place that the link says
def Inside(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +forks: Bool, +x: Nt.Fn, +m: Mm.Buffers) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs => K.P2(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs),
    Ly.BodiesIn(Ly.Source.here(Nums(rt, n, ds, forks, x, hs), Lf.Source(rt, n, ds, hs)), Nums(rt, n, ds, forks, x, hs), m))>

# the functions behind the turn
def past(+bs: Bs(), +forks: Bool, +m: Mm.Buffers, h: Ln.Rest(bs, forks, m)) -> Ly.There(bs, Ln.Nums(bs, forks, Nil{}), m, U32.add(Ln.TurnAt(bs, forks), Ln.Body.size(Ln.Turn()))):
  (c, p) = h
  (_, cr) = c
  (_, pr) = p
  (pr, cr)

def inside.of(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +forks: Bool, +x: Nt.Fn, +m: Mm.Buffers, +r: Lh.T(Lh.Funs.are_of(rt, Nt.Home.rt{})), h: Ln.Rest(Got(rt, n, ds), forks, m),
  w: Lf.Linked(rt, n, ds, Ln.Places(Got(rt, n, ds), forks), Ln.Labels(Got(rt, n, ds), forks), x)) -> Inside(rt, n, ds, forks, x, m):
  (+hs, (+ok, f)) = w
  +bs = Got(rt, n, ds)
  +pl = Ln.Places(bs, forks)
  +ls = Ln.Labels(bs, forks)
  +ms = {Con{Re.Mark.at{x}, Lb.Homes.marks(Lf.Plain(rt, n, ds, hs))} : Re.Marks()}
  +at = U32.add(Ln.TurnAt(bs, forks), Ln.Body.size(Ln.Turn()))
  (hs, (ok, (%Lf.source(rt, n, ds, hs, pl, ls, x, Lb.Homes.marks(Lf.Plain(rt, n, ds, hs)), r, ok) : Ly.BodiesIn(_, Re.Nums{pl, ls, ms}, m);
    Ly.fronts.code(Lb.Homes.plain(Lf.Plain(rt, n, ds, hs)), bs, pl, ls, ms, m, at, f, marked(bs, pl, ls, ms, m, at, past(bs, forks, m, h))))))

# LAW: where the linker puts the program (Rest of ./lanes_linked.bend), all functions of its source are inside
def inside(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +forks: Bool, +x: Nt.Fn, +m: Mm.Buffers, +r: Lh.T(Lh.Funs.are_of(rt, Nt.Home.rt{})), h: Ln.Rest(Got(rt, n, ds), forks, m)) -> Inside(rt, n, ds, forks, x, m):
  inside.of(rt, n, ds, forks, x, m, r, h, Lf.linked(rt, n, ds, Ln.Places(Got(rt, n, ds), forks), Ln.Labels(Got(rt, n, ds), forks), x, r))
