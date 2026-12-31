import Base

# When an offer pays
# ==================
#
# Main offers a call only when it made many words since the last offer. The helper gives no value that
# has too many words for the work of its call. Such an offer, and one that main gives up, did not help:
# then the distance to the next one doubles. After one that helped it is work again. "none" and "local"
# are answers that the pair always may give, so the numbers here change no result.
type Pays is Data:
  Pays{
    # how many words main makes before the first offer, after an offer that helped, and at most. The
    # first pushes of a program have the largest calls
    first: Nat, work: Nat, most: Nat,
    # the most words of an offer: at least so many, and the distance halved so often. An offer that
    # helped sets it to the most that there is
    least: Nat, small: Nat,
    # the words that a call must make for each word of its value, as a power of 2
    gain: Nat}

def Pays.first(p: Pays) -> Nat:
  match p:
    case Pays{first, _, _, _, _, _}:
      first

def Pays.work(p: Pays) -> Nat:
  match p:
    case Pays{_, work, _, _, _, _}:
      work

def Pays.most(p: Pays) -> Nat:
  match p:
    case Pays{_, _, most, _, _, _}:
      most

def Pays.least(p: Pays) -> Nat:
  match p:
    case Pays{_, _, _, least, _, _}:
      least

def Pays.small(p: Pays) -> Nat:
  match p:
    case Pays{_, _, _, _, small, _}:
      small

def Pays.gain(p: Pays) -> Nat:
  match p:
    case Pays{_, _, _, _, _, gain}:
      gain
