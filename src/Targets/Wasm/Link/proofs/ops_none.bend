# Link: what Native computes from the second word
# ===============================================
#
# Three operations look at any first word. What they give depends on the second one.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K

def is_ptr(y: Nt.Wd) -> Bool:
  match y:
    case Nt.Wd.ptr{_, _, _, _}:
      True{}
    case _:
      False{}

def is_word(y: Nt.Wd) -> Bool:
  match y:
    case Nt.Wd.word{_, _}:
      True{}
    case _:
      False{}

# With the word that the operation needs
# --------------------------------------

def cons(x: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.cons{}, x, Nt.Wd.word{c, x0}) == Nt.Op.cons.of(Nt.Wd.bit(x), c, x0) : Maybe<&2, Nt.Wd>}:
  {==}

def snoc(x: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.snoc{}, x, Nt.Wd.word{c, x0}) == Nt.Op.snoc.of(Nt.Wd.bit(x), c, x0) : Maybe<&2, Nt.Wd>}:
  {==}

def size(x: Nt.Wd, +t: Nt.Cell, +d: Bool, +a: Nat) -> {Nt.Op.calc(Nt.Op.size{}, x, Nt.Wd.ptr{t, d, a, False{}}) == Nt.Op.size.of(t, x) : Maybe<&2, Nt.Wd>}:
  {==}

def size.ctor(x: Nt.Wd, +k: List<&2, Word(8n)>, +c: Nat) -> {Nt.Op.size.of(Nt.Cell.ctor{k, c}, x) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def size.pair(x: Nt.Wd, +q: Bk.Quan) -> {Nt.Op.size.of(Nt.Cell.pair{q}, x) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def size.con(x: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.con{}, x) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

# With another word
# -----------------

def cons.no(x: Nt.Wd, y: Nt.Wd, h: {is_word(y) == False{} : Bool}) -> {Nt.Op.calc(Nt.Op.cons{}, x, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{+a, +b}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, x, Nt.Wd.word{a, b}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def snoc.no(x: Nt.Wd, y: Nt.Wd, h: {is_word(y) == False{} : Bool}) -> {Nt.Op.calc(Nt.Op.snoc{}, x, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{+a, +b}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, x, Nt.Wd.word{a, b}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def size.no(x: Nt.Wd, y: Nt.Wd, h: {is_ptr(y) == False{} : Bool}) -> {Nt.Op.calc(Nt.Op.size{}, x, y) == None{} : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.ptr{+a, +b, +c, +d}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, x, Nt.Wd.ptr{a, b, c, d}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
