import Base
import ../impl.bend as C

import ../laws.bend as La


import ./top_ask.bend as As

import ./top_shut.bend as Sh
import ./top_bytes.bend as By

import ./read_on.bend as Ro
import ./read_start.bend as Rs

# The reader
# ==========

# the book is read so far: the bytes bs are the start of one
def Reading(-bs: List<&2, Word(8n)>, -c: C.Core) -> Data:
  Ro.Reading<bs, c>

# the core gave up, or no book begins with the bytes, or they are read so far
type Read<-bs: List<&2, Word(8n)>, -c: C.Core> is Data:
  Read.shut{h: Sh.Shut<c>}
  Read.lost{o: By.Open<c>, l: By.Never<bs>}
  Read.on{h: Reading(bs, c)}

def read_as(-bs: List<&2, Word(8n)>, -c: C.Core, h: Ro.Read<bs, c>) -> Read<bs, c>:
  match h:
    case Ro.Read.shut{h}:
      Read.shut{h}
    case Ro.Read.lost{o, l}:
      Read.lost{o, l}
    case Ro.Read.on{h}:
      Read.on{h}

def shape(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading(bs, c)) -> As.Shape<c>:
  Ro.shape(bs, c, h)

# a new book. The sizes are 2^24 at most, and the finder of the book is not the small one
def start(+rows: Nat, +book: Nat, +names: Nat, +letters: Nat,
  +hr: {Nat.is_le(rows, 24n) == True{} : Bool}, hb: {Nat.is_le(book, 24n) == True{} : Bool}, hs: {Nat.is_eq(book, 12n) == False{} : Bool},
  +hn: {Nat.is_le(names, 24n) == True{} : Bool}, hl: {Nat.is_le(letters, 24n) == True{} : Bool}
) -> Read<Nil{}, C.Core.new(rows, book, names, letters)>:
  read_as(Nil{}, C.Core.new(rows, book, names, letters), Rs.start(rows, book, names, letters, hr, hb, hs, hn, hl))

def text(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading(bs, c), +xs: List<&2, Word(8n)>) -> Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>:
  read_as(List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs)), Ro.text(bs, c, h, xs))

def freeze(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading(bs, c)) -> As.Asking<bs, C.Core.freeze(c)>:
  Ro.freeze(bs, c, h)
