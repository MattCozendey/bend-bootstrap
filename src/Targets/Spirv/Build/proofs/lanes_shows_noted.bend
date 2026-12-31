# lanes: the frames that stay noted when a lane shows
# ===================================================
#
# N.Noted.fine after a turn that shows: the frames that get no entry are above the last new entry, as they were above its frame when that was noted.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_shows_task.bend as Ta

# behind the new entries
def new(xs: Rl.News(), +a: Nat, +zs: Ta.Noteds(), +c: Ss.Call, +k: Nat, h: N.Noted.fine(Ta.All(xs, zs), c, k)) -> N.Noted.fine(zs, c, N.Entries.deep(Rl.Entries(xs, a), k)):
  match xs h:
    case Nil{} g:
      g
    case Con{Rl.New.offer{S.Offer{+f, +o}, +fs, +p, +d, +fl, +fh, +fw}, +rest} Tuple{_, g}:
      new(rest, Nat.add(6n, a), zs, c, S.Entry.depth(S.Entry{a, S.Offer{f, o}, S.Phase.open{}, fs}), g)
    case Con{Rl.New.closed{+f, +fs, +p, +d, +fl, +fh, +fw}, +rest} Tuple{_, g}:
      new(rest, a, zs, c, S.Entry.depth(S.Entry.closed{f, fs}), g)

# LAW
def noted(es: Ta.Entries(), +xs: Rl.News(), +a: Nat, +zs: Ta.Noteds(), +c: Ss.Call, +k: Nat, h: N.Noted.fine(Ta.All(xs, zs), c, N.Entries.deep(es, k))) -> N.Noted.fine(zs, c, N.Entries.deep(Ta.Es(es, xs, a), k)):
  match es:
    case Nil{}:
      new(xs, a, zs, c, k, h)
    case Con{+e, +rest}:
      noted(rest, xs, a, zs, c, S.Entry.depth(e), h)
