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
import ../../Flow/spec.bend as Fs
import ./den.bend as D
import ./rel.bend as R
import ./tab_made.bend as M
import ./run_book.bend as B
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

# a number of n bits
def word.same(n: Nat, w: Word(n)) -> {D.K.word(n, w) == Sp.Val.of(Pg.Program.word(n, w)) : Cd.Val}:
  match n w:
    case 0n _:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      -t1 = D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(p, t))})
      %By.bool(b, b2 => {D.K.bool(b2) == Sp.Val.of(Pg.Program.bit(b2)) : Cd.Val}, {==}, {==}) : {t1 == D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{_, D.K.one(Sp.Val.of(Pg.Program.word(p, t)))}) : Cd.Val}
      %word.same(p, t) : {t1 == D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{D.K.bool(b), D.K.one(_)}) : Cd.Val}
      {==}

# the list of bytes i in K
def bytes(i: List<&2, Word(8n)>) -> Cd.Val:
  Te.of.bytes(i)

def bytes.term(i: List<&2, Word(8n)>) -> K1.Yes(Ks.Val.is_term(bytes(i))):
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
      -t1 = Pg.Program.name.con()
      +ys = {Cd.Val.con{D.K.word(8n, b), Cd.Val.con{bytes(rest), Cd.Val.nil{}}} : Cd.Val}
      %word.same(8n, b) : R.Is(D.Val.den(E, Fs.Bytes.val(i)), D.K.ctor(t1, Cd.Val.con{_, Cd.Val.con{bytes(rest), Cd.Val.nil{}}}))
      %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, Fs.Bytes.val(rest)), Some{bytes(rest)}, input(E, rest)) :
        R.Is(D.Ctor.den(t1, Cd.Atom.vals.con(Some{D.K.word(8n, b)}, Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}))), D.K.ctor(t1, ys))
      M.when.mk(Ks.Val.are_terms(ys), u => Some{D.K.ctor(t1, ys)}, D.K.ctor(t1, ys),
        K1.and.i(Ks.Val.is_term(D.K.word(8n, b)), Bool.and(Ks.Val.is_term(bytes(rest)), True{}), {\{Zero: _ => {==}; \{Succ: _ => \{WCon: _ => _ => {==}; \{}}; \{}}} : @n2: Nat -> @w2: Word(n2) -> K1.Yes(Ks.Val.is_term(D.K.word(n2, w2)))}(8n, b), K1.and.i(Ks.Val.is_term(bytes(rest)), True{}, bytes.term(rest), {==})), {==})

def B.input.same(E, i):
  input(E, i)
