# Drive: what the program of a book says
# ======================================
#
# The four laws of ../../Build/program.bend on the runs of a program: from the turns of
# run_session.bend, the first of which waits for nothing.

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Naive/turns.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ./rel.bend as R
import ./tab_nat.bend as T
import ./run_book.bend as B
import ./run_session.bend as Ss

def book.of(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(~limits, n, ds, hs)) -> Ss.Of(~limits, ds, Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs)):
  (n, (hs, ({==}, ({==}, ok))))

def sound.end(+rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, -e: Nt.End, h: Ss.Till(rs, ds, None{}, i, e)) -> &k: Nat -> {Nu.Book.session(k, ds, i, rs) == e : Nt.End}:
  (+n, f) = h
  (n, f(n, T.le.refl(n)))

def complete.end(+rs: List<&2, List<&2, Word(8n)>>, +p: Fs.Prog, +i: List<&2, Word(8n)>, -e: Nt.End, h: Ss.TillK(rs, p, None{}, i, e)) -> &m: Nat -> {Fs.Flow.run(m, p, i, rs) == e : Nt.End}:
  (+n, f) = h
  (n, f(n, T.le.refl(n)))

def words.end(-w: Nat, +rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, h: Ss.Holds(w, rs, ds, None{}, i)) -> &k: Nat -> {Nat.is_le(w, 8n+Nu.Book.words(k, ds, i, rs)) == True{} : Bool}:
  (+n, f) = h
  (n, f(n, T.le.refl(n)))

def Bp.prog.sound(limits, n, ds, hs, ok, i, rs, m, said):
  sound.end(rs, ds, i, Fs.Flow.run(m, Bp.Book.prog(~limits, n, ds, hs), i, rs),
    Ss.sound.all(~limits, rs, m, ds, Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), book.of(~limits, n, ds, hs, ok), Nil{}, None{}, None{}, {==}, Unit{}, i, said))

def Bp.prog.complete(limits, n, ds, hs, ok, i, rs, k, said):
  complete.end(rs, Bp.Book.prog(~limits, n, ds, hs), i, Nu.Book.session(k, ds, i, rs),
    Ss.complete.all(~limits, rs, k, ds, Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), book.of(~limits, n, ds, hs, ok), Nil{}, None{}, None{}, {==}, Unit{}, i, said))

def Bp.prog.safe(limits, n, ds, hs, ok, i, rs):
  m => e => Ss.safe.all(~limits, rs, m, ds, Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), book.of(~limits, n, ds, hs, ok), Nil{}, None{}, None{}, {==}, Unit{}, i,
    (%Equal.sym(Nt.End, Fs.Flow.run(m, Bp.Book.prog(~limits, n, ds, hs), i, rs), Nt.End.wrong{}, e) : R.True(Ss.is_wrong(_)); {==}))

def Bp.prog.words(limits, n, ds, hs, ok, i, rs, m):
  words.end(Fs.Flow.words(m, Bp.Book.prog(~limits, n, ds, hs), i, rs), rs, ds, i,
    Ss.words.all(~limits, rs, m, ds, Bp.Book.prog(~limits, n, ds, hs), B.Book.env(~limits, n, ds, hs), book.of(~limits, n, ds, hs, ok), Nil{}, None{}, None{}, {==}, Unit{}, i))
