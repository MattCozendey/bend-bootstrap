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

def wd.view(y: Nt.Wd, +x: Nt.Wd, +k: List<&2, Word(8n)>, +c: Nat, +q: Bk.Quan, -P: Nt.Wd -> Type,
  ptr: @+t: Nt.Cell -> @+d: Bool -> @+a: Nat -> @+u: Bool -> P(Nt.Wd.ptr{t, d, a, u}),
  word: @+n: Nat -> @+w: Word(n) -> P(Nt.Wd.word{n, w}),
  other: @+v: Nt.Wd ->
    {Nt.Op.size.of(Nt.Cell.ctor{k, c}, v) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>} ->
    {Nt.Op.size.of(Nt.Cell.pair{q}, v) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>} ->
    {Nt.Op.size.of(Nt.Cell.con{}, v) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>} ->
    {Nt.Op.calc(Nt.Op.cons{}, x, v) == None{} : Maybe<&2, Nt.Wd>} ->
    {Nt.Op.calc(Nt.Op.snoc{}, x, v) == None{} : Maybe<&2, Nt.Wd>} ->
    {Nt.Op.calc(Nt.Op.size{}, x, v) == None{} : Maybe<&2, Nt.Wd>} ->
    P(v)) -> P(y):
  match y:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      ptr(t, d, a, u)
    case Nt.Wd.word{+n, +w}:
      word(n, w)
    case Nt.Wd.ctor{+v}:
      other(Nt.Wd.ctor{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.odd{+v}:
      other(Nt.Wd.odd{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.lab{+v}:
      other(Nt.Wd.lab{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.rfl{}:
      other(Nt.Wd.rfl{}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.opq{}:
      other(Nt.Wd.opq{}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.nil{}:
      other(Nt.Wd.nil{}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.nat{+v}:
      other(Nt.Wd.nat{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.u32{+v}:
      other(Nt.Wd.u32{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.fun{+v}:
      other(Nt.Wd.fun{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.exp{+v}:
      other(Nt.Wd.exp{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.none{}:
      other(Nt.Wd.none{}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.hdr{+a, +b}:
      other(Nt.Wd.hdr{a, b}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.fwd{+v}:
      other(Nt.Wd.fwd{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.adr{+v}:
      other(Nt.Wd.adr{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.num{+v}:
      other(Nt.Wd.num{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.slot{+a, +b}:
      other(Nt.Wd.slot{a, b}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.raw{+v}:
      other(Nt.Wd.raw{v}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.flat{+a, +b}:
      other(Nt.Wd.flat{a, b}, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.arr{+a, +b, +m, +u}:
      other(Nt.Wd.arr{a, b, m, u}, {==}, {==}, {==}, {==}, {==}, {==})

def size.ctor(x: Nt.Wd, +k: List<&2, Word(8n)>, +c: Nat) -> {Nt.Op.size.of(Nt.Cell.ctor{k, c}, x) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}:
  wd.view(x, Nt.Wd.nil{}, k, c, Bk.Quan.Q0{}, v => {Nt.Op.size.of(Nt.Cell.ctor{k, c}, v) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>},
    _ => _ => _ => _ => {==}, _ => _ => {==}, _ => e => _ => _ => _ => _ => _ => e)

def size.pair(x: Nt.Wd, +q: Bk.Quan) -> {Nt.Op.size.of(Nt.Cell.pair{q}, x) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}:
  wd.view(x, Nt.Wd.nil{}, Nil{}, 0n, q, v => {Nt.Op.size.of(Nt.Cell.pair{q}, v) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>},
    _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => e => _ => _ => _ => _ => e)

def size.con(x: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.con{}, x) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}:
  wd.view(x, Nt.Wd.nil{}, Nil{}, 0n, Bk.Quan.Q0{}, v => {Nt.Op.size.of(Nt.Cell.con{}, v) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>},
    _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => e => _ => _ => _ => e)

# With another word
# -----------------

def cons.no(x: Nt.Wd, y: Nt.Wd, h: {is_word(y) == False{} : Bool}) -> {Nt.Op.calc(Nt.Op.cons{}, x, y) == None{} : Maybe<&2, Nt.Wd>}:
  +x = x
  wd.view(y, x, Nil{}, 0n, Bk.Quan.Q0{}, v => {is_word(v) == False{} : Bool} -> {Nt.Op.calc(Nt.Op.cons{}, x, v) == None{} : Maybe<&2, Nt.Wd>},
    _ => _ => _ => _ => _ => {==}, +a => +b => h0 => K.ft({Nt.Op.calc(Nt.Op.cons{}, x, Nt.Wd.word{a, b}) == None{} : Maybe<&2, Nt.Wd>}, h0),
    _ => _ => _ => _ => e => _ => _ => _ => e)(h)

def snoc.no(x: Nt.Wd, y: Nt.Wd, h: {is_word(y) == False{} : Bool}) -> {Nt.Op.calc(Nt.Op.snoc{}, x, y) == None{} : Maybe<&2, Nt.Wd>}:
  +x = x
  wd.view(y, x, Nil{}, 0n, Bk.Quan.Q0{}, v => {is_word(v) == False{} : Bool} -> {Nt.Op.calc(Nt.Op.snoc{}, x, v) == None{} : Maybe<&2, Nt.Wd>},
    _ => _ => _ => _ => _ => {==}, +a => +b => h0 => K.ft({Nt.Op.calc(Nt.Op.snoc{}, x, Nt.Wd.word{a, b}) == None{} : Maybe<&2, Nt.Wd>}, h0),
    _ => _ => _ => _ => _ => e => _ => _ => e)(h)

def size.no(x: Nt.Wd, y: Nt.Wd, h: {is_ptr(y) == False{} : Bool}) -> {Nt.Op.calc(Nt.Op.size{}, x, y) == None{} : Maybe<&2, Nt.Wd>}:
  +x = x
  wd.view(y, x, Nil{}, 0n, Bk.Quan.Q0{}, v => {is_ptr(v) == False{} : Bool} -> {Nt.Op.calc(Nt.Op.size{}, x, v) == None{} : Maybe<&2, Nt.Wd>},
    +a => +b => +c => +d => h0 => K.ft({Nt.Op.calc(Nt.Op.size{}, x, Nt.Wd.ptr{a, b, c, d}) == None{} : Maybe<&2, Nt.Wd>}, h0),
    _ => _ => _ => {==},
    _ => _ => _ => _ => _ => _ => e => _ => e)(h)
