# Facts: books with fast defs
# ===========================
#
# Rules of laws (src/Theory/fast.bend) swap the bodies of defs in the source's book and in the
# book that the solver checked alike. When the names N of the walk have each rule's fast def, the
# two swapped books still agree on N, so a program runs in one as in the other.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Theory/fast.bend as Fs
import ../../Names/proof.bend as Np
import ./used_names.bend as N
import ./used_run.bend as R
import ../../Build/proofs/kit.bend as K

# each rule of rs has its fast def among the names N
def Fasts.are_in(rs: List<&2, Fs.Rule>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{r, rest}:
      Bool.and(N.has(N, Fs.Rule.fast(r)), Fasts.are_in(rest, N))

def Def.swap.may(+rs: List<&2, Fs.Rule>, m: Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case Some{d}:
      Some{Fs.Def.swap(rs, d)}
    case None{}:
      None{}

# Names
# -----

def and.both(-a: Bool, -b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  %Equal.sym(Bool, b, True{}, hb) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

def lams.known(qs: List<&2, Bk.Quan>, -b: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(b, N) == True{} : Bool}) -> {N.known(Fs.Eta.lams(qs, b), N) == True{} : Bool}:
  match qs:
    case Nil{}:
      h
    case Con{_, rest}:
      lams.known(rest, b, N, h)

def body.known(+f: List<&2, Word(8n)>, rs: List<&2, Bk.Quan>, +i: Nat, +N: List<&2, List<&2, Word(8n)>>, h: {N.has(N, f) == True{} : Bool}) -> {N.known(Fs.Eta.body(f, rs, i), N) == True{} : Bool}:
  match rs:
    case Nil{}:
      h
    case Con{_, rest}:
      and.both(N.known(Fs.Eta.body(f, rest, 1n+i), N), True{}, body.known(f, rest, 1n+i, N, h), {==})

def eta.known(+f: List<&2, Word(8n)>, +qs: List<&2, Bk.Quan>, +ps: List<&2, Bk.Quan>, +N: List<&2, List<&2, Word(8n)>>, h: {N.has(N, f) == True{} : Bool}) -> {N.known(Fs.Eta.of(f, qs, ps), N) == True{} : Bool}:
  lams.known(qs, Fs.Eta.body(f, List.reverse(&2, Bk.Quan, ps), 0n), N, body.known(f, List.reverse(&2, Bk.Quan, ps), 0n, N, h))

def if.known(b: Bool, -e: Bk.Term, -w: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, he: {N.known(e, N) == True{} : Bool}, hw: {N.known(w, N) == True{} : Bool}) -> {N.known(Fs.Body.swap.if(b, e, w), N) == True{} : Bool}:
  match b:
    case True{}:
      he
    case False{}:
      hw

def swap.known(rs: List<&2, Fs.Rule>, +n: List<&2, Word(8n)>, -v: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, hv: {N.known(v, N) == True{} : Bool}, +hf: {Fasts.are_in(rs, N) == True{} : Bool}) -> {N.known(Fs.Body.swap(rs, n, v), N) == True{} : Bool}:
  match rs:
    case Nil{}:
      hv
    case Con{Fs.Rule{+k, +s, +f, +qs, +ps}, +rest}:
      if.known(Sd.Name.is_eq(s, n), Fs.Eta.of(f, qs, ps), Fs.Body.swap(rest, n, v), N,
        eta.known(f, qs, ps, N, Np.and.l(N.has(N, f), Fasts.are_in(rest, N), hf)),
        swap.known(rest, n, v, N, hv, Np.and.r(N.has(N, f), Fasts.are_in(rest, N), hf)))

def defs.swap(m: Maybe<Bk.Def>, +rs: List<&2, Fs.Rule>, +N: List<&2, List<&2, Word(8n)>>, +h: {R.defs(m, N) == True{} : Bool}, hf: {Fasts.are_in(rs, N) == True{} : Bool}) -> {R.defs(Def.swap.may(rs, m), N) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{+n, +T, +v, _}}:
      and.both(N.known(T, N), N.known(Fs.Body.swap(rs, n, v), N), Np.and.l(N.known(T, N), N.known(v, N), h),
        swap.known(rs, n, v, N, Np.and.r(N.known(T, N), N.known(v, N), h), hf))

# Books
# -----

def get.if(b: Bool, +rs: List<&2, Fs.Rule>, -d: Bk.Def, -r: Maybe<Bk.Def>, -r2: Maybe<Bk.Def>, e: {r2 == Def.swap.may(rs, r) : Maybe<Bk.Def>}) ->
  {El.Book.get.if(b, Fs.Def.swap(rs, d), r2) == Def.swap.may(rs, El.Book.get.if(b, d, r)) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

# FACT: the def of a name in the swapped book is the swapped def of the name
def get.swap(ds: List<&2, Bk.Def>, +rs: List<&2, Fs.Rule>, +k: List<&2, Word(8n)>) -> {El.Book.get(Fs.Book.swap(ds, rs), k) == Def.swap.may(rs, El.Book.get(ds, k)) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      get.if(Sd.Name.is_eq(n, k), rs, Bk.Def{n, T, v, o}, El.Book.get(rest, k), El.Book.get(Fs.Book.swap(rest, rs), k), get.swap(rest, rs, k))

def agree.swap(M: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +rs: List<&2, Fs.Rule>,
  a: R.Agree(M, N, ds, es), +hf: {Fasts.are_in(rs, N) == True{} : Bool}) -> R.Agree(M, N, Fs.Book.swap(ds, rs), Fs.Book.swap(es, rs)):
  match M:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (+one, more) = a
      +same = R.same(k, N, ds, es, one)
      +named = {K.p2.snd({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {R.defs(El.Book.get(ds, k), N) == True{} : Bool}, one) : {R.defs(El.Book.get(ds, k), N) == True{} : Bool}}
      Tuple{{Tuple{
        (%Equal.sym(Maybe<Bk.Def>, El.Book.get(Fs.Book.swap(ds, rs), k), Def.swap.may(rs, El.Book.get(ds, k)), get.swap(ds, rs, k)) : {_ == El.Book.get(Fs.Book.swap(es, rs), k) : Maybe<Bk.Def>};
          %Equal.sym(Maybe<Bk.Def>, El.Book.get(Fs.Book.swap(es, rs), k), Def.swap.may(rs, El.Book.get(es, k)), get.swap(es, rs, k)) : {Def.swap.may(rs, El.Book.get(ds, k)) == _ : Maybe<Bk.Def>};
          Equal.cong(Maybe<Bk.Def>, Maybe<Bk.Def>, m => Def.swap.may(rs, m), El.Book.get(ds, k), El.Book.get(es, k), same)),
        (%Equal.sym(Maybe<Bk.Def>, El.Book.get(Fs.Book.swap(ds, rs), k), Def.swap.may(rs, El.Book.get(ds, k)), get.swap(ds, rs, k)) : {R.defs(_, N) == True{} : Bool};
          defs.swap(El.Book.get(ds, k), rs, N, named, hf))} : R.At(k, N, Fs.Book.swap(ds, rs), Fs.Book.swap(es, rs))},
        agree.swap(rest, N, ds, es, rs, more, hf)}

# FACT: when the solver found the book with the laws (La.Lawful: es agrees with ds on the names
# N, which have main), and each rule's fast def is one of N, a program runs in the swapped source's
# book as in the swapped checked book
def runs.swap(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +N: List<&2, List<&2, Word(8n)>>, +agree: R.Agree(N, N, ds, es), +main: {N.has(N, Pg.Program.name.main()) == True{} : Bool},
  +rs: List<&2, Fs.Rule>, +hf: {Fasts.are_in(rs, N) == True{} : Bool}, +m: Nat, +i: List<&2, Word(8n)>) ->
  {El.Eval.steps(m, Fs.Book.swap(ds, rs), Pg.Program.start(i)) == El.Eval.steps(m, Fs.Book.swap(es, rs), Pg.Program.start(i)) : Maybe<Bk.Term>}:
  R.programs(m, i, N, Fs.Book.swap(ds, rs), Fs.Book.swap(es, rs), agree.swap(N, N, ds, es, rs, agree, hf), main)
