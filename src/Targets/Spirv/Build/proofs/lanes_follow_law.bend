import Base
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_turn.bend as Fu
import ./lanes_follow_front.bend as Ff
import ./lanes_follow_bulk.bend as Fb
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_ask.bend as Fk
import ./lanes_follow_rest.bend as Fr
import ./lanes_follow_tail_law.bend as Ft
import ./lanes_follow_start.bend as Fs

# The model follows the lane
# ==========================
#
# Follow.law of ./lanes_follow.bend, from the laws of its acts

def laws(as: Tr.Acts()) -> Fw.Laws(as):
  match as:
    case Nil{}:
      Ft.tail()
    case Con{_, rest}:
      ((Fu.turn(), (Ff.front(), (Fb.bulk(), (Fe.end(), (Fk.ask(), Fr.rest()))))), laws(rest))

# LEMMA
def follow() -> F.Follow.law():
  Fw.follow(Fs.start(), +as => laws(as))
