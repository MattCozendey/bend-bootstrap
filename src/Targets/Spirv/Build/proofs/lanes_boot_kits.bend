# The laws of the start, as often as its steps use them
# =====================================================
#
# LAW kits: Kits.law of ./lanes_boot_law.bend. Riches comes from ./lanes_boot_rich.bend with ./lanes_boot_enough.bend.

import Base
import ./lanes_boot_law.bend as Bl
import ./lanes_boot_laws.bend as Bw
import ./lanes_boot_line.bend as Li
import ./lanes_boot_answer.bend as An
import ./lanes_boot_move.bend as Mv
import ./lanes_boot_steps.bend as Bs
import ./lanes_boot_rich.bend as Rh
import ./lanes_boot_enough.bend as En

def riches() -> Li.Riches():
  Rh.rich(En.enough())

def stays() -> Bl.Stays():
  (Bw.behind(), Mv.move(riches()))

def kits.of(ds: Bs.Dos()) -> Bl.Kits(ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      ((stays(), stays()), ((Li.line(riches()), An.answer(riches())), kits.of(rest)))

def kits() -> Bl.Kits.law():
  +ds => kits.of(ds)
