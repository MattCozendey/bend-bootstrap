import Base
import ../../../../../Shared/outcome.bend as Oc
import ../../../../../Spirv/impl.bend as Sv

# More steps of the host change nothing after the end
# ===================================================

def ended(f: Nat, +o: Oc.Outcome, +h: Sv.Spirv.Host) -> {Sv.Spirv.go(f, Sv.Spirv.Next.end{o}, h) == o : Oc.Outcome}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# LAW: a run is not done after f steps, or g more give the same
def more(f: Nat, +g: Nat, x: Sv.Spirv.Next, +h: Sv.Spirv.Host) ->
  {Sv.Spirv.go(f, x, h) == Oc.Outcome.not_done{} : Oc.Outcome} | {Sv.Spirv.go(Nat.add(f, g), x, h) == Sv.Spirv.go(f, x, h) : Oc.Outcome}:
  match f x:
    case 0n Sv.Spirv.Next.end{+o}:
      Inr{ended(g, o, h)}
    case 0n Sv.Spirv.Next.go{s}:
      Inl{{==}}
    case 1n+p Sv.Spirv.Next.end{o}:
      Inr{{==}}
    case 1n+p Sv.Spirv.Next.go{+s}:
      more(p, g, Sv.Spirv.step(s, h), h)
