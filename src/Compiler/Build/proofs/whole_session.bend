# Build: the halts of a found session main, and a main of no function (O3b, piece 4)
# ===================================================================================
#
# A session main (F.Ends.defs with False) halts at a state that is no Do (README 1.3). The compiler uses Code.whole for it
# only where the state's arms Nil and Con are those of a list of bytes (F.Halt.ok), so the pairs that unbytes reads there
# are of Q1 (SameSig, as in ./whole_q1.bend). A main of no function type: %main has the codomain Efq, at which no pair is
# typed. Both read only the pairs and labels that unbytes reads, by the typing of a pair (no value is needed).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/swaps.bend as Sw
import ../../../Theory/claims.bend as Cl
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../Facts/impl.bend as F
import ../../Naive/proofs/bytes.bend as By
import ./whole_bytes.bend as B
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/run_type_conv.bend as RC
import ../../../Theory/proofs/run_type_fits.bend as RF
import ../../../Theory/proofs/run_type_gen.bend as RG
import ../../../Theory/proofs/run_rewrite.bend as RW
import ../../../Theory/proofs/swap_main.bend as SM
import ../../../Shared/proofs/kit.bend as K
import ./whole_halt.bend as H
import ./whole_turns.bend as Swhole_
import ../../Select/proofs/terms.bend as Te
import ./terms.bend as Te2

# A pair
# ------

type Head<-u: Bk.Term> is Data:
  Head{q: Bk.Quan, a: Bk.Term, b: Bk.Term, e: {u == Bk.Term.Tup{q, a, b} : Bk.Term}}

def no_some(-X: Type, -o: List<&2, Word(8n)>, h: {None{} == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> X:
  K.ff(X, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))

# what unbytes reads, of the whole of nf u, is a pair: so u is one
def pair(u: Bk.Term, -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Head<u>:
  match u:
    case Bk.Term.Tup{+q, +a, +b}:
      Head{q, a, b, {==}}
    case Bk.Term.Lab{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Rfl{}:
      no_some(Head<u>, o, h)
    case Bk.Term.Var{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Ref{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Ann{_, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Let{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Typ{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Min{_, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.All{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Lam{_, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.App{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Sig{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Prj{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Enu{_}:
      no_some(Head<u>, o, h)
    case Bk.Term.Mat{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Efq{}:
      no_some(Head<u>, o, h)
    case Bk.Term.Eql{_, _, _}:
      no_some(Head<u>, o, h)
    case Bk.Term.Rwt{_, _, _}:
      no_some(Head<u>, o, h)

# a run of steps from Efq ends at Efq
def pars_efq(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, e: {t == Bk.Term.Efq{} : Bk.Term}) -> {u == Bk.Term.Efq{} : Bk.Term}:
  match ps:
    case Th.Pars.refl{eq}:
      %eq : {_ == Bk.Term.Efq{} : Bk.Term}
      e
    case Th.Pars.step{m, p, rest}:
      pars_efq(ds, m, u, rest, Swhole_.inv_efq(ds, m, (%e : Th.Par<ds, _, m>; p)))

def efq_tup(+es: List<&2, Bk.Def>, -i: List<&2, Word(8n)>, +q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, x: RW.TupAt<es, q, a, b, Ev.Term.inst(Bk.Term.Efq{}, Pg.Program.bytes(i))>) -> Empty:
  match x:
    case RW.TupAt{+A, +B, _, _, c}:
      match c:
        case TD.ConvD{+m, pa, pb}:
          +em = pars_efq(es, Bk.Term.Efq{}, m, MF.Run.pars(es, Bk.Term.Efq{}, m, pa), {==})
          K.zero.succ(Empty, 2n, (%em : {RC.kind(_) == 3n : Nat}; RC.run_kind(es, Bk.Term.Sig{q, A, B}, m, 2n, pb, Bk.Term.Sig{q, A, B}, {==}, {==})))

# Session halt
# ------------

def lab_in_enu.gen(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, x: RG.Typed<ds, Nil{}, Bk.Term.Lab{k}, Bk.Term.Enu{ks}>) -> K.Yes(Th.Names.has(ks, k)):
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenLab{+js, hj, eU}:
          RF.has_within(js, ks, k, RF.fits_enu(ds, js, ks, (%eU : TD.FitsD<ds, _, Bk.Term.Enu{ks}>; fit)), hj)

def halt.two(xm: Maybe<&2, Sw.Two>, +es: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(es)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +u: Bk.Term, +S: Bk.Term, pu: TD.TypedD<es, Nil{}, u, S>,
  ex: {Sw.Type.two(bk, Sw.Type.arm(bk, S, Pg.Program.name.con())) == xm : Maybe<&2, Sw.Two>}, +htwo: K.Yes(F.Halt.two(bk, xm)),
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>,
  e: {B.Term.whole(By.nf(u)) == Te2.Tup.Lab(k, w, rest, ulab) : Bk.Term},
  +ek: K.Yes(Te.is_eq.con(k)), hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>}) -> H.Fix(u):
  match xm:
    case None{}:
      K.ff(H.Fix(u), htwo)
    case Some{Sw.Two{+F, +G}}:
      +t1 = Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F))
      H.con_fix(es, live, bk, sub, u, S, pu, F, G,
        K.and.l(t1, Sw.Bytes.is_type(bk, Sw.Type.form(bk, G)), htwo),
        K.and.r(t1, Sw.Bytes.is_type(bk, Sw.Type.form(bk, G)), htwo),
        k, w, rest, ulab, x8, o1, e, ek, hw, hr, SM.pair2(es, live, bk, sub, S, Pg.Program.name.con(), F, G, ex),
        u0 => D0 => pu0 => hD0 => h0 => H.bytes_fix(o1, es, live, bk, sub, u0, D0, pu0, hD0, h0))

def halt.enu(E: Bk.Term, +es: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(es)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +u: Bk.Term, +A: Bk.Term, +B: Bk.Term, +pu: TD.TypedD<es, Nil{}, u, Te2.Sig.Q1(A, B)>, +cA: TD.ConvD<es, A, E>, +he: K.Yes(F.Halt.enu(bk, E, Te2.Sig.Q1(A, B))), -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> H.Fix(u):
  match E:
    case Bk.Term.Var{_}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Ref{_}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Ann{_, _}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Let{_, _, _}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Typ{_}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Min{_, _}:
      K.ff(H.Fix(u), he)
    case Bk.Term.All{_, _, _}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Lam{_, _}:
      K.ff(H.Fix(u), he)
    case Bk.Term.App{_, _, _}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Sig{_, _, _}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Tup{_, _, _}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Prj{_}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Enu{+ks}:
      +t3 = Te2.Sig.Q1(A, B)
      +t1 = Pg.Program.name.con()
      {\{H.UB.nil: k => ulab => e => H.nil_fix(es, u, t3, pu, H.Top{A, B, {==}}, k, ulab, e); \{H.UB.con: +k => +w => +rest => +ulab => x8 => o1 => +e => +ek => _ => hw => hr => (-t4: Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, w, Te2.Tup.Q12(rest, ulab)}; (+S = {t3 : Bk.Term}; +t2 = Sw.Type.two(bk, Sw.Type.arm(bk, S, t1)); +hcon = K.and.r(Bool.or(Bool.not(Th.Names.has(ks, Pg.Program.name.nil())), Sw.Type.none(Sw.Type.arm(bk, S, Pg.Program.name.nil()))), Bool.or(Bool.not(Th.Names.has(ks, t1)), F.Halt.two(bk, t2)), he); +has = {\{H.TupOf: +q1 => +a1 => +r1 => ex1 => _ => ea1 => _ => {\{H.At1: _ => pa1 => _ => lab_in_enu.gen(es, t1, ks, RG.gen(es, Nil{}, Bk.Term.Lab{t1}, Bk.Term.Enu{ks}, RW.at_conv(es, Bk.Term.Lab{t1}, A, Bk.Term.Enu{ks}, (%Equal.sym(Bk.Term, Bk.Term.Lab{t1}, a1, H.lab_is(a1, k, t1, ea1, ek)) : TD.TypedD<es, Nil{}, _, A>; pa1), cA), Bk.Term.Enu{ks}, {==})); \{}} : @x2: H.At1<es, q1, a1, r1, A, B> -> K.Yes(Th.Names.has(ks, t1))}(H.at1(es, q1, a1, r1, t3, A, B, (%ex1 : TD.TypedD<es, Nil{}, _, t3>; pu), TD.ConvD.refl(es, t3))); \{}} : @z2: H.TupOf<u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, t4> -> K.Yes(Th.Names.has(ks, t1))}(H.tup_of(u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, t4, e)); halt.two(t2, es, live, bk, sub, u, S, pu, {==}, (%has : K.Yes(Bool.or(Bool.not(_), F.Halt.two(bk, t2))); hcon), k, w, rest, ulab, x8, o1, e, ek, hw, hr))); \{}}} : @y2: H.UB<B.Term.whole(By.nf(u)), o> -> H.Fix(u)}(H.ub(B.Term.whole(By.nf(u)), o, h))
    case Bk.Term.Lab{_}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Mat{_, _, _}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Efq{}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Eql{_, _, _}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Rfl{}:
      K.ff(H.Fix(u), he)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(H.Fix(u), he)

def halt.sig(S: Bk.Term, +es: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(es)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +u: Bk.Term, +pu: TD.TypedD<es, Nil{}, u, S>, +hk: K.Yes(F.Halt.is_type(bk, S)), -o: List<&2, Word(8n)>, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> H.Fix(u):
  match S:
    case Bk.Term.Var{_}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Ref{_}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Ann{_, _}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Let{_, _, _}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Typ{_}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Min{_, _}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.All{_, _, _}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Lam{_, _}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.App{_, _, _}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Sig{+q, +A, +B}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(H.Fix(u), hk)
        case Bk.Quan.Q1{}:
          halt.enu(Sw.Type.form(bk, A), es, live, bk, sub, u, A, B, pu, SM.form(es, live, bk, sub, A), hk, o, h)
        case Bk.Quan.Q2{}:
          K.ff(H.Fix(u), hk)
    case Bk.Term.Tup{_, _, _}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Prj{_}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Enu{_}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Lab{_}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Mat{_, _, _}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Efq{}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Eql{_, _, _}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Rfl{}:
      K.ff(H.Fix(u), hk)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(H.Fix(u), hk)

# a halt of a session main whose state's arms Nil and Con are those of a list of bytes (F.Halt.ok, read in es, which
# the compiler checks before Code.whole) gives the bytes of its whole. SM.sub_reach gives Sub(bk, es) for this bk
def session.halt(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: K.Yes(Cl.Book.is_live(es)), +C: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: K.Yes(Th.Term.is_closed(C, 0n)),
  +hk: K.Yes(F.Halt.is_type(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), Sw.Type.form(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), C))), +i: List<&2, Word(8n)>, +u: Bk.Term,
  +pu: TD.TypedD<es, Nil{}, u, Ev.Term.inst(C, Pg.Program.bytes(i))>, +o: List<&2, Word(8n)>,
  h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  +h = h
  +bk = Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{})
  +sub = SM.sub_reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}, Unit{})
  %halt.sig(Sw.Type.form(bk, C), es, live, bk, sub, u, H.at_closed(es, live, bk, sub, u, C, Pg.Program.bytes(i), hc, pu), hk, o, h) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  h
