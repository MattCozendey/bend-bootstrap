# Drive: the input of a turn
# ==========================
#
# The host gives a list of bytes. Flow stores each byte as a number, and K has the
# constructors that the same list is as a term (../../../Program/impl.bend).

import Base
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_made.bend as M
import ./run_book.bend as B

def bit.same(b: Bool) -> {D.K.bool(b) == Sp.Val.of(Pg.Program.bit(b)) : Cd.Val}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a number of n bits
def word.same(n: Nat, w: Word(n)) -> {D.K.word(n, w) == Sp.Val.of(Pg.Program.word(n, w)) : Cd.Val}:
  match n w:
    case 0n _:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      %bit.same(b) : {D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(p, t))}) == D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{_, D.K.one(Sp.Val.of(Pg.Program.word(p, t)))}) : Cd.Val}
      %word.same(p, t) : {D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(p, t))}) == D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{D.K.bool(b), D.K.one(_)}) : Cd.Val}
      {==}

def word.term(n: Nat, w: Word(n)) -> R.True(Ks.Val.is_term(D.K.word(n, w))):
  match n w:
    case 0n _:
      {==}
    case 1n+_ WCon{_, _}:
      {==}

# the list of bytes i in K
def bytes(i: List<&2, Word(8n)>) -> Cd.Val:
  Sp.Val.of(Pg.Program.bytes(i))

def bytes.term(i: List<&2, Word(8n)>) -> R.True(Ks.Val.is_term(bytes(i))):
  match i:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def input(+E: D.Env, i: List<&2, Word(8n)>) -> R.Is(D.Val.den(E, Fs.Bytes.val(i)), bytes(i)):
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +ys = {Cd.Val.con{D.K.word(8n, b), Cd.Val.con{bytes(rest), Cd.Val.nil{}}} : Cd.Val}
      %word.same(8n, b) : R.Is(D.Val.den(E, Fs.Bytes.val(Con{b, rest})), D.K.ctor(Pg.Program.name.con(), Cd.Val.con{_, Cd.Val.con{bytes(rest), Cd.Val.nil{}}}))
      %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, Fs.Bytes.val(rest)), Some{bytes(rest)}, input(E, rest)) :
        R.Is(D.Ctor.den(Pg.Program.name.con(), Cd.Atom.vals.con(Some{D.K.word(8n, b)}, Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}))), D.K.ctor(Pg.Program.name.con(), ys))
      M.when.mk(Ks.Val.are_terms(ys), u => Some{D.K.ctor(Pg.Program.name.con(), ys)}, D.K.ctor(Pg.Program.name.con(), ys),
        K.and.i(Ks.Val.is_term(D.K.word(8n, b)), Bool.and(Ks.Val.is_term(bytes(rest)), True{}), word.term(8n, b), K.and.i(Ks.Val.is_term(bytes(rest)), True{}, bytes.term(rest), {==})), {==})

def B.input.same(E, i):
  input(E, i)
