# Fast: the compiled book agrees with the checked one
# ===================================================
#
# The compiler compiles its own book ds with the calls swapped; the gate checked the solver's book
# es with the same calls swapped, in Book.order. Where ds and es agree (Facts' R.Agree on the names N
# of the walk from main and the laws), so do the two swapped books: a program runs in one as in
# the other.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/swaps.bend as Sw
import ../../Facts/proofs/used_names.bend as N
import ../../Facts/proofs/used_run.bend as R
import ../../Build/proofs/kit.bend as K
import ../impl.bend as F
import ../proof.bend as FP
import ./names.bend as Na

def defs.swapped(m: Maybe<Bk.Def>, +rs: List<&2, Sw.Rule>, +N: List<&2, List<&2, Word(8n)>>, +h: {R.defs(m, N) == True{} : Bool}, +hb: {Na.Bs.known(rs, N) == True{} : Bool}) ->
  {R.defs(FP.Def.swapped(rs, m), N) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, +T, +v, _}}:
      N.both(N.known(T, N), N.known(F.Body.swap(rs, v), N), Kt.and.l(N.known(T, N), N.known(v, N), h),
        Na.body.known(rs, v, N, hb, Kt.and.r(N.known(T, N), N.known(v, N), h)))

# FACT: where ds and es agree, so do the compiled swapped ds and the checked swapped es
def agree.fast(M: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +r: Sw.Rule, +more: List<&2, Sw.Rule>, +js: List<&2, List<&2, Word(8n)>>,
  a: R.Agree(M, N, ds, es), +hb: {Na.Bs.known(Con{r, more}, N) == True{} : Bool}) -> R.Agree(M, N, F.Book.swap(Con{r, more}, ds), F.Book.order(js, F.Book.swap(Con{r, more}, es))):
  match M:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (+one, more2) = a
      +rs = {Con{r, more} : List<&2, Sw.Rule>}
      +same = R.same(k, N, ds, es, one)
      +named = {K.p2.snd({Ev.Book.get(ds, k) == Ev.Book.get(es, k) : Maybe<Bk.Def>}, {R.defs(Ev.Book.get(ds, k), N) == True{} : Bool}, one) : {R.defs(Ev.Book.get(ds, k), N) == True{} : Bool}}
      Tuple{{Tuple{
        Equal.trans(Maybe<Bk.Def>, Ev.Book.get(F.Defs.swap(rs, ds), k), FP.Def.swapped(rs, Ev.Book.get(ds, k)), Ev.Book.get(F.Book.order(js, F.Defs.swap(rs, es)), k), FP.get.swap(rs, ds, k),
          Equal.trans(Maybe<Bk.Def>, FP.Def.swapped(rs, Ev.Book.get(ds, k)), FP.Def.swapped(rs, Ev.Book.get(es, k)), Ev.Book.get(F.Book.order(js, F.Defs.swap(rs, es)), k),
            Equal.cong(Maybe<Bk.Def>, Maybe<Bk.Def>, x => FP.Def.swapped(rs, x), Ev.Book.get(ds, k), Ev.Book.get(es, k), same),
            Equal.sym(Maybe<Bk.Def>, Ev.Book.get(F.Book.order(js, F.Defs.swap(rs, es)), k), FP.Def.swapped(rs, Ev.Book.get(es, k)), FP.at.swapped(r, more, js, es, k)))),
        (%Equal.sym(Maybe<Bk.Def>, Ev.Book.get(F.Defs.swap(rs, ds), k), FP.Def.swapped(rs, Ev.Book.get(ds, k)), FP.get.swap(rs, ds, k)) : {R.defs(_, N) == True{} : Bool};
          defs.swapped(Ev.Book.get(ds, k), rs, N, named, hb))} : R.At(k, N, F.Defs.swap(rs, ds), F.Book.order(js, F.Defs.swap(rs, es)))},
        agree.fast(rest, N, ds, es, r, more, js, more2, hb)}

# FACT: where ds and es agree on N, which has the laws js, the defs of the laws name only names of N
def laws.named(js: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: R.Agree(N, N, ds, es), +h: {N.sub(js, N) == True{} : Bool}) ->
  {Na.Laws.known(es, js, N) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +at = R.at(N, j, N, ds, es, a, Kt.and.l(N.has(N, j), N.sub(rest, N), h))
      N.both(R.defs(Ev.Book.get(es, j), N), Na.Laws.known(es, rest, N),
        (%R.same(j, N, ds, es, at) : {R.defs(_, N) == True{} : Bool}; R.within(j, N, ds, es, at)),
        laws.named(rest, N, ds, es, a, Kt.and.r(N.has(N, j), N.sub(rest, N), h)))

# FACT: so a program runs in the compiled book as in the book that the gate checked, for the rules
# that the gate reads in es
def runs.fast(+N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +r: Sw.Rule, +more: List<&2, Sw.Rule>,
  +a: R.Agree(N, N, ds, es), +main: {N.has(N, Pg.Program.name.main()) == True{} : Bool}, +hj: {N.sub(js, N) == True{} : Bool},
  +er: {F.Rules.of(es, js) == Con{r, more} : List<&2, Sw.Rule>}, +m: Nat, +i: List<&2, Word(8n)>) ->
  {Ev.Eval.steps(m, F.Book.swap(Con{r, more}, ds), Pg.Program.start(i)) == Ev.Eval.steps(m, F.Book.order(js, F.Book.swap(Con{r, more}, es)), Pg.Program.start(i)) : Maybe<Bk.Term>}:
  R.programs(m, i, N, F.Book.swap(Con{r, more}, ds), F.Book.order(js, F.Book.swap(Con{r, more}, es)),
    agree.fast(N, N, ds, es, r, more, js, a, (%er : {Na.Bs.known(_, N) == True{} : Bool}; Na.rules.known(es, js, N, laws.named(js, N, ds, es, a, hj)))), main)
