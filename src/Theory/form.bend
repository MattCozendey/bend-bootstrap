import Base
import ../Book/impl.bend as Bk
import ../Book/Same/impl.bend as Sm
import ../Eval/impl.bend as Ev
import ../Program/impl.bend as Pg
import ../Session/impl.bend as Ss
import ./impl.bend as Th

# The test of main
# ----------------
#
# main takes bytes, and gives a turn. Each type is run to its form, by Eval, for at most 64 steps, in
# the book bk of the few defs that the type of main reaches: a look into ds reads it from its start.

# the names of the defs that t names, in front of ks
def Term.refs(t: Bk.Term, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Var{_}:
      ks
    case Bk.Term.Ref{z0}:
      Con{z0, ks}
    case Bk.Term.Ann{z0, z1}:
      Term.refs(z0, Term.refs(z1, ks))
    case Bk.Term.Let{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Typ{z0}:
      Term.refs(z0, ks)
    case Bk.Term.Min{z0, z1}:
      Term.refs(z0, Term.refs(z1, ks))
    case Bk.Term.All{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Lam{_, z1}:
      Term.refs(z1, ks)
    case Bk.Term.App{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Sig{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Tup{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Prj{z0}:
      Term.refs(z0, ks)
    case Bk.Term.Enu{_}:
      ks
    case Bk.Term.Lab{_}:
      ks
    case Bk.Term.Mat{_, z1, z2}:
      Term.refs(z1, Term.refs(z2, ks))
    case Bk.Term.Efq{}:
      ks
    case Bk.Term.Eql{z0, z1, z2}:
      Term.refs(z0, Term.refs(z1, Term.refs(z2, ks)))
    case Bk.Term.Rfl{}:
      ks
    case Bk.Term.Rwt{z0, z1, z2}:
      Term.refs(z0, Term.refs(z1, Term.refs(z2, ks)))

def Book.found(m: Maybe<Bk.Def>) -> List<&2, Bk.Def>:
  match m:
    case Some{d}:
      Con{d, Nil{}}
    case None{}:
      Nil{}

# the def k of ds, alone, when m, the one of the same name that is known, is none
def Book.look(m: Maybe<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match m:
    case Some{_}:
      Nil{}
    case None{}:
      Book.found(Ev.Book.get(ds, k))

def Book.refs(new: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match new:
    case Con{Bk.Def{_, _, v, _}, rest}:
      Term.refs(v, Book.refs(rest, ks))
    case Nil{}:
      ks

# bk, and the defs of ds that the names ks and their bodies reach: one look into ds for each
def Book.reach(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +bk: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match n ks:
    case 0n _:
      bk
    case 1n+_ Nil{}:
      bk
    case 1n+m Con{+k, rest}:
      +new = Book.look(Ev.Book.get(bk, k), ds, k)
      Book.reach(m, Book.refs(new, rest), ds, List.append(&2, Bk.Def, new, bk))

def Type.next(r: Maybe<Bk.Term>, T: Bk.Term, more: Bk.Term -> Bk.Term) -> Bk.Term:
  match r:
    case Some{U}:
      more(U)
    case None{}:
      T

def Type.run(n: Nat, +bk: List<&2, Bk.Def>, +T: Bk.Term) -> Bk.Term:
  match n:
    case 0n:
      T
    case 1n+m:
      Type.next(Ev.Eval.step(bk, T), T, U => Type.run(m, bk, U))

def Type.form(+bk: List<&2, Bk.Def>, +T: Bk.Term) -> Bk.Term:
  Type.run(64n, bk, T)

def Type.has(E: Bk.Term, +k: List<&2, Word(8n)>) -> Bool:
  match E:
    case Bk.Term.Enu{ks}:
      Th.Names.has(ks, k)
    case _:
      False{}

def Type.arm.if(ok: Bool, X: Bk.Term) -> Maybe<Bk.Term>:
  match ok:
    case True{}:
      Some{X}
    case False{}:
      None{}

# the type of the fields of the constructor k, in the data type of the form T
def Type.arm(+bk: List<&2, Bk.Def>, T: Bk.Term, +k: List<&2, Word(8n)>) -> Maybe<Bk.Term>:
  match T:
    case Bk.Term.Sig{Bk.Quan.Q1{}, +A, +B}:
      Type.arm.if(Type.has(Type.form(bk, A), k), Type.form(bk, Ev.Term.inst(B, Bk.Term.Lab{k})))
    case _:
      None{}

# no fields
def Type.none(X: Maybe<Bk.Term>) -> Bool:
  match X:
    case Some{E}:
      Type.has(E, Pg.Program.name.unit())
    case None{}:
      False{}

type Two is Data:
  Two{F: Bk.Term, G: Bk.Term}

def Type.two.if(ok: Bool, F: Bk.Term, G: Bk.Term) -> Maybe<&2, Two>:
  match ok:
    case True{}:
      Some{Two{F, G}}
    case False{}:
      None{}

def Type.two.snd(+bk: List<&2, Bk.Def>, +F: Bk.Term, C: Bk.Term) -> Maybe<&2, Two>:
  match C:
    case Bk.Term.Sig{Bk.Quan.Q1{}, +G, +E}:
      Type.two.if(Th.Term.is_closed(F, 0n) && Th.Term.is_closed(G, 0n) && Type.has(Type.form(bk, E), Pg.Program.name.unit()), F, G)
    case _:
      None{}

# two fields, of closed types
def Type.two(+bk: List<&2, Bk.Def>, X: Maybe<Bk.Term>) -> Maybe<&2, Two>:
  match X:
    case Some{Bk.Term.Sig{Bk.Quan.Q1{}, +F, +C}}:
      Type.two.snd(bk, F, Type.form(bk, C))
    case _:
      None{}

def Bit.is_type(+bk: List<&2, Bk.Def>, +T: Bk.Term) -> Bool:
  Type.none(Type.arm(bk, T, Pg.Program.name.true())) && Type.none(Type.arm(bk, T, Pg.Program.name.false()))

def Word.bit(+bk: List<&2, Bk.Def>, x: Maybe<&2, Two>) -> Bool:
  match x:
    case Some{Two{+F, _}}:
      Bit.is_type(bk, Type.form(bk, F))
    case None{}:
      False{}

def Word.rest(+bk: List<&2, Bk.Def>, x: Maybe<&2, Two>) -> Bk.Term:
  match x:
    case Some{Two{_, +G}}:
      Type.form(bk, G)
    case None{}:
      Bk.Term.Rfl{}

# T is the form of the type of the words of n bits
def Word.is_type(n: Nat, +bk: List<&2, Bk.Def>, +T: Bk.Term) -> Bool:
  match n:
    case 0n:
      Type.none(Type.arm(bk, T, Pg.Program.name.wnil()))
    case 1n+m:
      +x = Type.two(bk, Type.arm(bk, T, Pg.Program.name.wcon()))
      Word.bit(bk, x) && Word.is_type(m, bk, Word.rest(bk, x))

def Bytes.con(+bk: List<&2, Bk.Def>, x: Maybe<&2, Two>, +D: Bk.Term) -> Bool:
  match x:
    case Some{Two{+F, +G}}:
      Word.is_type(8n, bk, Type.form(bk, F)) && Sm.Term.same(Type.form(bk, G), D)
    case None{}:
      False{}

# D is the form of the type of bytes
def Bytes.is_type(+bk: List<&2, Bk.Def>, +D: Bk.Term) -> Bool:
  Type.none(Type.arm(bk, D, Pg.Program.name.nil())) && Bytes.con(bk, Type.two(bk, Type.arm(bk, D, Pg.Program.name.con())), D)

# a turn hands on a K: it takes a D and gives a T
def Turn.next(+bk: List<&2, Bk.Def>, +D: Bk.Term, +T: Bk.Term, K: Bk.Term) -> Bool:
  match K:
    case Bk.Term.All{p, +X, +U}:
      Ev.Quan.live(p) && Th.Term.is_closed(X, 0n) && Th.Term.is_closed(U, 0n) && Sm.Term.same(Type.form(bk, X), D) && Sm.Term.same(Type.form(bk, U), T)
    case _:
      False{}

def Turn.do(+bk: List<&2, Bk.Def>, +D: Bk.Term, +T: Bk.Term, x: Maybe<&2, Two>) -> Bool:
  match x:
    case Some{Two{_, +G}}:
      Turn.next(bk, D, T, Type.form(bk, G))
    case None{}:
      False{}

def Turn.if(asks: Bool, +bk: List<&2, Bk.Def>, +D: Bk.Term, +T: Bk.Term) -> Bool:
  match asks:
    case True{}:
      Turn.do(bk, D, T, Type.two(bk, Type.arm(bk, T, Ss.Session.name.do())))
    case False{}:
      True{}

def Turn.of(E: Bk.Term, +bk: List<&2, Bk.Def>, +D: Bk.Term, +T: Bk.Term) -> Bool:
  match E:
    case Bk.Term.Enu{ks}:
      Turn.if(Th.Names.has(ks, Ss.Session.name.do()), bk, D, T)
    case _:
      False{}

# T is the form of the type of a turn, and D the form of the type of bytes
def Turn.is_type(+bk: List<&2, Bk.Def>, +D: Bk.Term, +T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.Sig{Bk.Quan.Q1{}, +A, +B}:
      Turn.of(Type.form(bk, A), bk, D, Bk.Term.Sig{Bk.Quan.Q1{}, A, B})
    case _:
      False{}

def Main.fits.type(+bk: List<&2, Bk.Def>, M: Bk.Term) -> Bool:
  match M:
    case Bk.Term.All{q, +D, +T}:
      Ev.Quan.live(q) && Th.Term.is_closed(T, 0n) && Bytes.is_type(bk, Type.form(bk, D)) && Turn.is_type(bk, Type.form(bk, D), Type.form(bk, T))
    case _:
      False{}

def Main.fits.def(+ds: List<&2, Bk.Def>, d: Maybe<Bk.Def>) -> Bool:
  match d:
    case Some{Bk.Def{_, +M, _, _}}:
      +bk = Book.reach(256n, Term.refs(M, Nil{}), ds, Nil{})
      Main.fits.type(bk, Type.form(bk, M))
    case None{}:
      False{}

# main of the book ds has the type of a program or of a session
def Main.fits(+ds: List<&2, Bk.Def>) -> Bool:
  Main.fits.def(ds, Ev.Book.get(ds, Pg.Program.name.main()))
