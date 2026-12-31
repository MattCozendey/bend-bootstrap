import re
P='./src/Targets/Pair/proofs/link/'
s=open(P+'flags.bend').read()
def cut(a,b):
  global s
  x=s.index("def "+a); y=s.index("def "+b) if b else len(s)
  s=s[:x]+s[y:]
i=s.index("def put("); s=s[i:]
cut("keep.user(","keep.news(")
cut("parts(","drop("); cut("note(","user("); cut("user(",None)
s=re.sub(r"\n# [^\n]*\n# -+\n+$","\n",s.rstrip()+"\n")
s=re.sub(r"(?<![\w.])has\(","word(",s).replace(" : Sf}"," : Maybe<&2, Ro.Say<L.Body>>}")
h='''# What the outside read, and the word of the user, while it speaks
# ================================================================
#
# The bodies of the last request (asked of the link), and the word that role one has. Only a word of the user changes one of them. Written by asks.py out of flags.bend.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I

def word(s: L.Side) -> Maybe<&2, Ro.Say<L.Body>>:
  L.Side.user(s)

type Has is Data:
  Has{asked: L.Us(), user: Maybe<&2, Ro.Say<L.Body>>}

def its(+l: L.Link) -> Has:
  Has{I.asked(l), word(L.Link.side(l, L.Who.one{}))}

def On(-l: L.Link, -m: L.Link) -> Data:
  {its(m) == its(l) : Has}

def self(-l: L.Link) -> On(l, l):
  {==}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: On(l, m), b: On(m, n)) -> On(l, n):
  Equal.trans(Has, its(n), its(m), its(l), b, a)

def set(l: L.Link, w: L.Who, -s: L.Side, e: {word(s) == word(L.Link.side(l, w)) : Maybe<&2, Ro.Say<L.Body>>}) -> On(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{_, _, _, _, _, _, one, _, _, _, _, asked, _, _} L.Who.one{}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, Has, z => Has{asked, z}, word(s), word(one), e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

'''
t='''
# What the outside says
# ---------------------

# the word of the user in s, or m
def heard(s: Ro.Say<L.Body>, m: Maybe<&2, Ro.Say<L.Body>>) -> Maybe<&2, Ro.Say<L.Body>>:
  match s:
    case Ro.Say.begin{i}:
      Some{Ro.Say.begin{i}}
    case Ro.Say.response{r}:
      Some{Ro.Say.response{r}}
    case _:
      m

def Said(-l: L.Link, -m: L.Link, s: Ro.Say<L.Body>) -> Data:
  {its(m) == Has{I.asked(l), heard(s, word(L.Link.side(l, L.Who.one{})))} : Has}

def user(l: L.Link, -s: Ro.Say<L.Body>) -> {its(L.Link.user(l, s)) == Has{I.asked(l), Some{s}} : Has}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}

def say(s: Ro.Say<L.Body>, +l: L.Link) -> Said(l, L.Link.say(s, l), s):
  match s:
    case Ro.Say.begin{+i}:
      user(l, Ro.Say.begin{i})
    case Ro.Say.response{+r}:
      user(l, Ro.Say.response{r})
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}}:
      then(l, L.Link.blocks(ss, L.Who.out{}, l), L.Link.submit(L.Link.blocks(ss, L.Who.out{}, l), t, root), blocks(ss, L.Who.out{}, l), submit(L.Link.blocks(ss, L.Who.out{}, l), t, root))
    case Ro.Say.cancel{+t}:
      drop(l, L.Link.by_ticket(l, L.Who.out{}, t))
    case Ro.Say.local{+c}:
      ended(l, c, L.Answer.local{})
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      +m = {L.Link.blocks(ss, L.Who.out{}, l) : L.Link}
      then(l, m, L.Link.ended(m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}), blocks(ss, L.Who.out{}, l), ended(m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}))
    case Ro.Say.evict{+cells}:
      unkeys(cells, L.Who.out{}, l)
    case Ro.Say.welcome{_}:
      {==}
'''
s=s.replace("proof","proof")
open(P+'asks.bend','w').write(h+s.rstrip()+"\n"+t)
