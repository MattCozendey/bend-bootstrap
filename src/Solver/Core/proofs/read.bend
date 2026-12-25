import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov

import ./top_ask.bend as As
import ./top_dead.bend as De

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
