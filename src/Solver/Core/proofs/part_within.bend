import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/part_fill.bend as Pf
import ../../spec.bend as D
import ../solver_laws.bend as Lw
import ./sealed.bend as Se
import ./seal_fill.bend as Sq
import ../../../Shared/proofs/kit.bend as K
import ../../../Theory/proofs/weak_view.bend as Wv
import ../../../Theory/proofs/part_book.bend as Pb
import ./refs.bend as Rf
import ../../../Theory/proofs/par_keep.bend as PK
import ./terms.bend as Te

# What a part runs, it runs in the book with the other defs filled
# ===============================================================
#
# A term that names only defs of the names ks, in a book whose defs of ks name only defs of ks, steps in the same way
# when the other defs are filled (part_fill.bend): a step unfolds only defs that the term names, and what it steps to
# names only defs of ks again.

# the defs of the names ks name only defs of ks
def Closed(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  K.Yes(Te.within.keep(ds, ks))

# t names only defs of ks
def In(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  K.Yes(Lw.Term.within(t, ks))

# A step
# ------

def Is(ks: List<&2, List<&2, Word(8n)>>) -> PK.Kept:
  PK.Kept.names{Rf.Test.list{ks}}

# it steps so in the filled book
def filled_step(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, -t: Bk.Term, -u: Bk.Term, s: MP.Step<ds, t, u>, +h: In(t, ks)) -> MP.Step<Pf.filled(ds, ks), t, u>:
  match s:
    case MP.Step.leaf{w, et, eu}:
      MP.Step.leaf{w, et, eu}
    case MP.Step.form{f, et, eu}:
      MP.Step.form{f, et, eu}
    case MP.Step.delta{+k, +n, +T, +o, eg, ec, +et}:
      MP.Step.delta{k, n, T, o, (%eg : {Ev.Book.get(Pf.filled(ds, ks), k) == _ : Maybe<Bk.Def>}; %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Ev.Book.get(D.Defs.keep(ds, ks), k), Pb.get_keep(ds, ks, k, (%et : In(_, ks); h))) : {Ev.Book.get(Pf.filled(ds, ks), k) == _ : Maybe<Bk.Def>}; Pf.get_filled(ds, ks, k)), ec, et}
    case MP.Step.to{+r, +a, pa, +et}:
      MP.Step.to{r, a, filled_step(ds, ks, a, u, pa, PK.lhs0(r, Is(ks), a, 0n, (%et : In(_, ks); h))), et}
    case MP.Step.one{+r, +a, +a2, pa, +et, eu}:
      MP.Step.one{r, a, a2, filled_step(ds, ks, a, a2, pa, PK.lhs1(r, Is(ks), a, 0n, (%et : In(_, ks); h))), et, eu}
    case MP.Step.two{+r, +a, +a2, +b, +b2, pa, pb, +et, eu}:
      +p = PK.lhs2(r, Is(ks), a, b, 0n, (%et : In(_, ks); h))
      MP.Step.two{r, a, a2, b, b2, filled_step(ds, ks, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), p)), filled_step(ds, ks, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), p)), et, eu}
    case MP.Step.three{+r, +a, +a2, +b, +b2, +c, +c2, pa, pb, pc, +et, eu}:
      +p = PK.lhs3(r, Is(ks), a, b, c, 0n, (%et : In(_, ks); h))
      +q = K.and.r(Lw.Term.within(a, ks), Te.and.within(b, ks, c), p)
      MP.Step.three{r, a, a2, b, b2, c, c2, filled_step(ds, ks, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Te.and.within(b, ks, c), p)), filled_step(ds, ks, b, b2, pb, K.and.l(Lw.Term.within(b, ks), Lw.Term.within(c, ks), q)), filled_step(ds, ks, c, c2, pc, K.and.r(Lw.Term.within(b, ks), Lw.Term.within(c, ks), q)), et, eu}

# what a step gives names only defs of ks
type Name<-ds: List<&2, Bk.Def>> is Data:
  Name{ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks)}

def Names(ds: List<&2, Bk.Def>) -> Data:
  Name<ds>

def Names.k(-ds: List<&2, Bk.Def>, x: Names(ds)) -> PK.Kept:
  match x:
    case Name{ks, _}:
      Is(ks)

def Names.body(+ds: List<&2, Bk.Def>, +x: Names(ds), -u: Bk.Term, +s: MP.Body<ds, u>, +d: Nat, +h: PK.Ok(Names.k(ds, x), MP.Body.ref(ds, u, s), d)) -> PK.Ok(Names.k(ds, x), u, d):
  match x s:
    case Name{+ks, +hw} MP.Body{+k, _, +T, _, +eg, _}:
      +hg : K.Yes(Wv.In(Ev.Book.get(ds, k), ks)) = (%Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Ev.Book.get(D.Defs.keep(ds, ks), k), Pb.get_keep(ds, ks, k, h)) : K.Yes(Wv.In(_, ks)); Wv.in_get(D.Defs.keep(ds, ks), ks, k, hw))
      K.and.r(Lw.Term.within(T, ks), Lw.Term.within(u, ks), (%eg : K.Yes(Wv.In(_, ks)); hg))

# Runs and conversions
# --------------------

def within_run(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<ds, t, u>, +ht: In(t, ks)) -> In(u, ks):
  match p:
    case MF.Run.refl{e}:
      (%e : K.Yes(Lw.Term.within(_, ks)); ht)
    case MF.Run.step{+m, s, rest}:
      within_run(ds, ks, hw, m, u, rest, PK.keep(~Names, ~Names.k, ~Names.body, ds, t, m, s, Name{ks, hw}, 0n, ht))

def filled_run(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<ds, t, u>, +ht: In(t, ks)) -> MF.Run<Pf.filled(ds, ks), t, u>:
  match p:
    case MF.Run.refl{_}:
      p
    case MF.Run.step{+m, +s, rest}:
      MF.Run.step{m, filled_step(ds, ks, t, m, s, ht), filled_run(ds, ks, hw, m, u, rest, PK.keep(~Names, ~Names.k, ~Names.body, ds, t, m, s, Name{ks, hw}, 0n, ht))}

def filled_conv(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +hw: Closed(ds, ks), -a: Bk.Term, -b: Bk.Term, c: TD.ConvD<ds, a, b>, ha: In(a, ks), hb: In(b, ks)) -> TD.ConvD<Pf.filled(ds, ks), a, b>:
  match c:
    case TD.ConvD{+m, pa, pb}:
      TD.ConvD{m, filled_run(ds, ks, hw, a, m, pa, ha), filled_run(ds, ks, hw, b, m, pb, hb)}

# The same in the sealed book (sealed.bend): an opaque def of ks is its own name there
# ----------------------------------------------------------------------------------

def Dw(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  Te.within.keep(ds, ks)

def seal_if(b: Bool, o: Bool, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, -rest: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +eb: {Th.Names.has(ks, k) == b : Bool},
  +h: K.Yes(Lw.Defs.within(Te.if.Def(b, k, T, v, o, rest, ks), ks)),
  ih: K.Yes(Dw(rest, ks)) -> K.Yes(Dw(Se.Sealed(rest), ks))) ->
  K.Yes(Lw.Defs.within(D.Defs.keep.if(b, Se.Sealed.def(o, k, T, v), D.Defs.keep(Se.Sealed(rest), ks)), ks)):
  match b o:
    case True{} True{}:
      +a = Te.and.within(T, ks, v)
      K.and.i(Bool.and(Lw.Term.within(T, ks), Th.Names.has(ks, k)), Dw(Se.Sealed(rest), ks), K.and.i(Lw.Term.within(T, ks), Th.Names.has(ks, k), K.and.l(Lw.Term.within(T, ks), Lw.Term.within(v, ks), K.and.l(a, Dw(rest, ks), h)), eb),
        ih(K.and.r(a, Dw(rest, ks), h)))
    case True{} False{}:
      +a = Te.and.within(T, ks, v)
      K.and.i(a, Dw(Se.Sealed(rest), ks), K.and.l(a, Dw(rest, ks), h), ih(K.and.r(a, Dw(rest, ks), h)))
    case False{} _:
      ih(h)

def sealed_in(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +h: K.Yes(Dw(ds, ks))) -> K.Yes(Dw(Se.Sealed(ds), ks)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, True{}}, +rest}:
      seal_if(Th.Names.has(ks, k), True{}, k, T, v, rest, ks, {==}, h, g => sealed_in(rest, ks, g))
    case Con{Bk.Def{+k, +T, +v, False{}}, +rest}:
      seal_if(Th.Names.has(ks, k), False{}, k, T, v, rest, ks, {==}, h, g => sealed_in(rest, ks, g))
