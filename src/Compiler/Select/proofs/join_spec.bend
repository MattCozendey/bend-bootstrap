# selection: what joining keeps
# =============================
#
# p with its homes joined is a program too, and a turn of it goes as the turn of p, in no more
# words. The laws of spec.bend follow from these and from those of raw_spec.bend.

import Base
import ../../shared.bend as Cfg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl

# Programs
# --------

def Parts.mid(~limits: Cfg.Limits, ps: List<&2, Fs.Part>) -> List<&2, Fs.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{h, +bs}, rest}:
      Con{Fs.Part{h, Sl.Home.joined(~limits, bs)}, Parts.mid(~limits, rest)}

# p with its homes joined
def Prog.mid(~limits: Cfg.Limits, p: Fs.Prog) -> Fs.Prog:
  match p:
    case Fs.Prog{+st, ps}:
      Fs.Prog{Sl.Home.joined(~limits, st), Parts.mid(~limits, ps)}

def Parts.recode(ps: List<&2, Fs.Part>) -> List<&2, Fs.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{h, +bs}, rest}:
      Con{Fs.Part{h, Sl.Home.recode(bs)}, Parts.recode(rest)}

# p with better codes
def Prog.recode(p: Fs.Prog) -> Fs.Prog:
  match p:
    case Fs.Prog{+st, ps}:
      Fs.Prog{Sl.Home.recode(st), Parts.recode(ps)}

# what Select compiles (Sl.Home.blocks)
def Parts.join(~limits: Cfg.Limits, ps: List<&2, Fs.Part>) -> List<&2, Fs.Part>:
  Parts.recode(Parts.mid(~limits, ps))

def Prog.join(~limits: Cfg.Limits, p: Fs.Prog) -> Fs.Prog:
  Prog.recode(Prog.mid(~limits, p))

# the blocks of p, those of p joined, and those that Select compiles
def Raw(p: Fs.Prog) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(p)

def Mid(~limits: Cfg.Limits, p: Fs.Prog) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Prog.mid(~limits, p))

def New(~limits: Cfg.Limits, p: Fs.Prog) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Prog.join(~limits, p))

# Blocks
# ------

# all are the blocks of the home h among those of the parts
def Among(ps: List<&2, Fs.Part>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Fs.Part{+g, +bs}, rest}:
      Either<&2, &2, Sigma<&2, &2, {g == h : Nt.Home}, _ => {bs == all : List<&2, Fl.Block>}>, Among(rest, h, all)>

def In(p: Fs.Prog, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Data:
  match p:
    case Fs.Prog{_, ps}:
      Among(ps, h, all)

# b2 is the block b, or b joined with the others of its home
def Becomes(~limits: Cfg.Limits, +p: Fs.Prog, +b: Fl.Block, +b2: Fl.Block) -> Data:
  Either<&2, &2, {b == b2 : Fl.Block}, Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, List<&2, Fl.Block>, +all => Sigma<&2, &2, In(p, h, all), _ => {Sl.Block.join(~limits, b, h, all) == b2 : Fl.Block}>>>>

def Pairs(~limits: Cfg.Limits, +p: Fs.Prog, a: Maybe<&2, Fl.Block>, b: Maybe<&2, Fl.Block>) -> Data:
  match a b:
    case None{} None{}:
      Unit
    case Some{+x} Some{+y}:
      Becomes(~limits, p, x, y)
    case _ _:
      Empty

# Ends
# ----

# two runs that ended, ended so in the same way
def Ends(s: Fl.Step, t: Fl.Step) -> Data:
  match s t:
    case Fl.Step.next{_} Fl.Step.next{_}:
      Unit
    case Fl.Step.done{v} Fl.Step.done{w}:
      {v == w : Fl.Val}
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      Unit
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      Unit
    case _ _:
      Empty

# a turn, in at most n steps
def Goes(+n: Nat, +bs: List<&2, Fl.Block>, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Fl.Step:
  Fl.State.run(n, bs, Fl.Step.next{Fs.Turn.start(k, i)})

# Laws
# ----

# LAW: the block f of p joined is that of p, or this one joined
law a_joined_block_is_the_block:
  for ~limits: Cfg.Limits
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +f: Nt.Fn
  Pairs(~limits, p, Fl.Block.find(Raw(p), f), Fl.Block.find(Mid(~limits, p), f))

# LAW: the blocks that joining takes from a home are those of p
law a_block_of_a_home_is_there:
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +h: Nt.Home
  for +all: List<&2, Fl.Block>
  for home: In(p, h, all)
  for +f: Nt.Fn
  for +b: Fl.Block
  for at: {Sl.Block.at(all, f, h) == Some{b} : Maybe<&2, Fl.Block>}
  {Fl.Block.find(Raw(p), f) == Some{b} : Maybe<&2, Fl.Block>}

# LAW: a turn of p goes wrong, or after n or more steps a turn of p joined is as far, and
# has held no more words
law a_joined_turn_goes_the_same:
  for ~limits: Cfg.Limits
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +k: Maybe<&2, Fl.Val>
  for +i: List<&2, Word(8n)>
  for +n: Nat
  Either<&2, &2, Sigma<&2, &2, Nat, m => {Goes(m, Raw(p), k, i) == Fl.Step.wrong{} : Fl.Step}>,
    Sigma<&2, &2, Nat, +a => Sigma<&2, &2, Nat, +b => Sigma<&2, &2, Ends(Goes(Nat.add(n, a), Raw(p), k, i), Goes(Nat.add(n, b), Mid(~limits, p), k, i)), _ =>
      {Nat.is_le(Fs.Turn.words(Nat.add(n, b), Mid(~limits, p), k, i), Fs.Turn.words(Nat.add(n, a), Raw(p), k, i)) == True{} : Bool}>>>>
