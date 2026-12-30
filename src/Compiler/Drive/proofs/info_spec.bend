# Drive: what the optimizer knows of a def, seen from K
# =====================================================
#
# Face says of each def of a book what the optimizer may use of it (den.bend: Info.of).

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Face/impl.bend as Fc
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D

def Info.body(i: Fc.Info) -> Maybe<&2, Fc.Body>:
  match i:
    case Fc.Info{_, _, b, _, _}:
      b

# a def that can go in place of its calls is the one that K has
law info.code:
  for ~limits: Cfg.Limits
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +i: Fc.Info
  for h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}
  for +z: Nat
  for +d: Cd.Def
  for b: {Info.body(i) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}
  {Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}
