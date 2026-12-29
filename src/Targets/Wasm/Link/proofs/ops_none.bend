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

def snoc(x: Nt.Wd, +c: Nat, +x0: Word(c)) -> {Nt.Op.calc(Nt.Op.snoc{}, x, Nt.Wd.word{c, x0}) == Nt.Op.snoc.of(Nt.Wd.bit(x), c, x0) : Maybe<&2, Nt.Wd>}:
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

def size(x: Nt.Wd, +t: Nt.Cell, +d: Bool, +a: Nat) -> {Nt.Op.calc(Nt.Op.size{}, x, Nt.Wd.ptr{t, d, a, False{}}) == Nt.Op.size.of(t, x) : Maybe<&2, Nt.Wd>}:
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
  match x y:
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.ptr{+t, +d, +a, +uw1187} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.ptr{t, d, a, uw1187}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.ctor{+k} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.ctor{k}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.ctor{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.odd{+k} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.odd{k}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.odd{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.lab{+k} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.lab{k}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.lab{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.rfl{}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.rfl{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.opq{}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.opq{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.nil{}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.nil{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.nat{+c} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.nat{c}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.nat{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{+c, +x0} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.word{c, x0}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.word{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.u32{+x0} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.u32{x0}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.u32{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.fun{+f} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.fun{f}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.fun{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.exp{+f} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.exp{f}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.exp{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.none{}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.none{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.hdr{+c, +f} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.hdr{c, f}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.hdr{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.fwd{+a} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.fwd{a}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.arr{+a0, +s0, +k0, +uw1188} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.arr{a0, s0, k0, uw1188}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{+f0, +g0} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.flat{f0, g0}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.fwd{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.adr{+a} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.adr{a}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.adr{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.num{+c} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.num{c}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.num{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.slot{+a, +c} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.slot{a, c}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.slot{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.raw{+bs} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.raw{bs}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.raw{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{+ws, +pg} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.flat{ws, pg}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1189} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.arr{ax, sx, kx, uw1189}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{+f0, +g0} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.flat{f0, g0}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1190} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.arr{ax, sx, kx, uw1190}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{+f0, +g0} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.cons{}, Nt.Wd.flat{f0, g0}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}

    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}

def snoc.no(x: Nt.Wd, y: Nt.Wd, h: {is_word(y) == False{} : Bool}) -> {Nt.Op.calc(Nt.Op.snoc{}, x, y) == None{} : Maybe<&2, Nt.Wd>}:
  match x y:
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.ptr{+t, +d, +a, +uw1191} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.ptr{t, d, a, uw1191}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.ctor{+k} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.ctor{k}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.ctor{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.odd{+k} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.odd{k}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.odd{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.lab{+k} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.lab{k}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.lab{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.rfl{}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.rfl{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.opq{}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.opq{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.nil{}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.nil{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.nat{+c} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.nat{c}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.nat{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{+c, +x0} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.word{c, x0}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.word{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.u32{+x0} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.u32{x0}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.u32{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.fun{+f} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.fun{f}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.fun{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.exp{+f} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.exp{f}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.exp{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.none{}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.none{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.hdr{+c, +f} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.hdr{c, f}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.hdr{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.fwd{+a} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.fwd{a}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.arr{+a0, +s0, +k0, +uw1192} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.arr{a0, s0, k0, uw1192}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{+f0, +g0} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.flat{f0, g0}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.fwd{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.adr{+a} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.adr{a}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.adr{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.num{+c} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.num{c}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.num{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.slot{+a, +c} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.slot{a, c}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.slot{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.raw{+bs} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.raw{bs}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.raw{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{+ws, +pg} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.flat{ws, pg}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1193} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.arr{ax, sx, kx, uw1193}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{+f0, +g0} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.flat{f0, g0}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1194} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.arr{ax, sx, kx, uw1194}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{+f0, +g0} Nt.Wd.word{+c1, +x01}:
      K.ft({Nt.Op.calc(Nt.Op.snoc{}, Nt.Wd.flat{f0, g0}, Nt.Wd.word{c1, x01}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}

    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}

def size.no(x: Nt.Wd, y: Nt.Wd, h: {is_ptr(y) == False{} : Bool}) -> {Nt.Op.calc(Nt.Op.size{}, x, y) == None{} : Maybe<&2, Nt.Wd>}:
  match x y:
    case Nt.Wd.ptr{+t, +d, +a, +uw1196} Nt.Wd.ptr{+t1, +d1, +a1, +uw1195}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.ptr{t, d, a, uw1196}, Nt.Wd.ptr{t1, d1, a1, uw1195}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.ctor{+k} Nt.Wd.ptr{+t1, +d1, +a1, +uw1197}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.ctor{k}, Nt.Wd.ptr{t1, d1, a1, uw1197}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.ctor{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.odd{+k} Nt.Wd.ptr{+t1, +d1, +a1, +uw1198}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.odd{k}, Nt.Wd.ptr{t1, d1, a1, uw1198}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.odd{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.lab{+k} Nt.Wd.ptr{+t1, +d1, +a1, +uw1199}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.lab{k}, Nt.Wd.ptr{t1, d1, a1, uw1199}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.lab{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.ptr{+t1, +d1, +a1, +uw1200}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.rfl{}, Nt.Wd.ptr{t1, d1, a1, uw1200}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.rfl{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.ptr{+t1, +d1, +a1, +uw1201}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.opq{}, Nt.Wd.ptr{t1, d1, a1, uw1201}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.opq{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.ptr{+t1, +d1, +a1, +uw1202}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.nil{}, Nt.Wd.ptr{t1, d1, a1, uw1202}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.nil{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.nat{+c} Nt.Wd.ptr{+t1, +d1, +a1, +uw1203}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.nat{c}, Nt.Wd.ptr{t1, d1, a1, uw1203}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.nat{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.word{+c, +x0} Nt.Wd.ptr{+t1, +d1, +a1, +uw1204}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.word{c, x0}, Nt.Wd.ptr{t1, d1, a1, uw1204}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.word{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.u32{+x0} Nt.Wd.ptr{+t1, +d1, +a1, +uw1205}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.u32{x0}, Nt.Wd.ptr{t1, d1, a1, uw1205}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.u32{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.fun{+f} Nt.Wd.ptr{+t1, +d1, +a1, +uw1206}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.fun{f}, Nt.Wd.ptr{t1, d1, a1, uw1206}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.fun{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.exp{+f} Nt.Wd.ptr{+t1, +d1, +a1, +uw1207}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.exp{f}, Nt.Wd.ptr{t1, d1, a1, uw1207}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.exp{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.ptr{+t1, +d1, +a1, +uw1208}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.none{}, Nt.Wd.ptr{t1, d1, a1, uw1208}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.none{} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.none{}:
      {==}
    case Nt.Wd.none{} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.none{} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.hdr{+c, +f} Nt.Wd.ptr{+t1, +d1, +a1, +uw1209}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.hdr{c, f}, Nt.Wd.ptr{t1, d1, a1, uw1209}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.hdr{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.fwd{+a} Nt.Wd.ptr{+t1, +d1, +a1, +uw1210}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.fwd{a}, Nt.Wd.ptr{t1, d1, a1, uw1210}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.arr{+a0, +s0, +k0, +uw1212} Nt.Wd.ptr{+t1, +d1, +a1, +uw1211}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.arr{a0, s0, k0, uw1212}, Nt.Wd.ptr{t1, d1, a1, uw1211}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{+f0, +g0} Nt.Wd.ptr{+t1, +d1, +a1, +uw1213}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.flat{f0, g0}, Nt.Wd.ptr{t1, d1, a1, uw1213}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.fwd{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.adr{+a} Nt.Wd.ptr{+t1, +d1, +a1, +uw1214}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.adr{a}, Nt.Wd.ptr{t1, d1, a1, uw1214}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.adr{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.num{+c} Nt.Wd.ptr{+t1, +d1, +a1, +uw1215}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.num{c}, Nt.Wd.ptr{t1, d1, a1, uw1215}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.num{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.slot{+a, +c} Nt.Wd.ptr{+t1, +d1, +a1, +uw1216}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.slot{a, c}, Nt.Wd.ptr{t1, d1, a1, uw1216}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.slot{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.raw{+bs} Nt.Wd.ptr{+t1, +d1, +a1, +uw1217}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.raw{bs}, Nt.Wd.ptr{t1, d1, a1, uw1217}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.raw{_} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.none{}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{+ws, +pg} Nt.Wd.ptr{+t1, +d1, +a1, +uw1218}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.flat{ws, pg}, Nt.Wd.ptr{t1, d1, a1, uw1218}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fwd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1220} Nt.Wd.ptr{+t1, +d1, +a1, +uw1219}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.arr{ax, sx, kx, uw1220}, Nt.Wd.ptr{t1, d1, a1, uw1219}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{+f0, +g0} Nt.Wd.ptr{+t1, +d1, +a1, +uw1221}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.flat{f0, g0}, Nt.Wd.ptr{t1, d1, a1, uw1221}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.hdr{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.raw{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.num{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.none{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.nil{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.opq{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.flat{_, _} Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1223} Nt.Wd.ptr{+t1, +d1, +a1, +uw1222}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.arr{ax, sx, kx, uw1223}, Nt.Wd.ptr{t1, d1, a1, uw1222}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.flat{+f0, +g0} Nt.Wd.ptr{+t1, +d1, +a1, +uw1224}:
      K.ft({Nt.Op.calc(Nt.Op.size{}, Nt.Wd.flat{f0, g0}, Nt.Wd.ptr{t1, d1, a1, uw1224}) == None{} : Maybe<&2, Nt.Wd>}, h)
    case Nt.Wd.hdr{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.hdr{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.none{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.exp{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.fun{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.u32{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.word{_, _} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nat{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.nil{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.opq{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.rfl{} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.lab{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.odd{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_} Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _}:
      {==}
