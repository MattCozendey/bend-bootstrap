# Build: the bytes of a found book's run (O3b)
# ============================================
#
# When our solver finds ds, the value v at the end of its naive run gives the bytes o where its whole does
# (bytes.found of ./whole.bend). The run ends where Eval ends Pg.Program.start(i), at u (./whole_naive.bend), and so it
# does in the book es that the solver checked (Fp.Checked). There %main applies main to the bytes at a live quantity q;
# Sw.Main.at(q, i) runs as Pg.Program.start(i) but for the quantity of that application (Theory/proofs/quans.bend), to a
# value u2 of %main's codomain, with the data of u. A list main gives u2 the type F.Type.bytes, whose pairs that unbytes
# reads are of Q1 (./whole_q1.bend); a session or an Efq main ends at no bytes (./whole_session.bend).

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/swaps.bend as Sw
import ../../../Theory/claims.bend as Cl
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/quans.bend as QN
import ../../../Theory/proofs/swap_program.bend as SP
import ../../../Theory/proofs/swap_main.bend as SM
import ../../../Theory/proofs/run_live_alive.bend as Al
import ../../../Theory/proofs/run_value.bend as V
import ../../../Theory/proofs/run_rewrite.bend as RW
import ../../Code/impl.bend as Cd
import ../../Code/proofs/whole.bend as W
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/bytes.bend as By
import ../../Facts/impl.bend as F
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Bd
import ./whole_bytes.bend as B
import ./whole_naive.bend as Wn
import ./whole_start.bend as Ws
import ./whole_q1.bend as Wq
import ./whole_session.bend as Wx
import ./whole_facts.bend as Wa

# Ends
# ----

def nf.nrm(t: Bk.Term) -> {By.nf(QN.nrm(t)) == By.nf(t) : Bk.Term}:
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(Bk.Term, By.nf(QN.nrm(a)), By.nf(a), nf.nrm(a)) : {Bk.Term.Tup{q, _, By.nf(QN.nrm(b))} == Bk.Term.Tup{q, By.nf(a), By.nf(b)} : Bk.Term}
      %Equal.sym(Bk.Term, By.nf(QN.nrm(b)), By.nf(b), nf.nrm(b)) : {Bk.Term.Tup{q, By.nf(a), _} == Bk.Term.Tup{q, By.nf(a), By.nf(b)} : Bk.Term}
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def nf.same(+u2: Bk.Term, +u: Bk.Term, en: {QN.nrm(u2) == QN.nrm(u) : Bk.Term}) -> {By.nf(u2) == By.nf(u) : Bk.Term}:
  Equal.trans(Bk.Term, By.nf(u2), By.nf(QN.nrm(u2)), By.nf(u), Equal.sym(Bk.Term, By.nf(QN.nrm(u2)), By.nf(u2), nf.nrm(u2)),
    Equal.trans(Bk.Term, By.nf(QN.nrm(u2)), By.nf(QN.nrm(u)), By.nf(u), Equal.cong(Bk.Term, Bk.Term, By.nf, QN.nrm(u2), QN.nrm(u), en), nf.nrm(u)))

# the end of a run of a term that runs as one that ends at u, but for the quantities of applications
type AtEnd<-r: Maybe<Bk.Term>, -u: Bk.Term> is Data:
  AtEnd{u2: Bk.Term, e: {r == Some{u2} : Maybe<Bk.Term>}, en: {QN.nrm(u2) == QN.nrm(u) : Bk.Term}}

def Mb.is(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def Mb.or(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def at.end(r: Maybe<Bk.Term>, -u: Bk.Term, h: {QN.nM(Some{u}) == QN.nM(r) : Maybe<Bk.Term>}) -> AtEnd<r, u>:
  match r:
    case None{}:
      K.ft(AtEnd<None{}, u>, Equal.cong(Maybe<Bk.Term>, Bool, Mb.is, Some{QN.nrm(u)}, None{}, h))
    case Some{+u2}:
      AtEnd{u2, {==}, Equal.sym(Bk.Term, QN.nrm(u), QN.nrm(u2), Equal.cong(Maybe<Bk.Term>, Bk.Term, x => Mb.or(x, u2), Some{QN.nrm(u)}, Some{QN.nrm(u2)}, h))}

# where Eval ends Pg.Program.start(i) at u in es, it ends Sw.Main.at(q, i) for a live q
def main.end(+es: List<&2, Bk.Def>, +q: Bk.Quan, +i: List<&2, Word(8n)>, +m1: Nat, -u: Bk.Term, lq: {Ev.Quan.live(q) == True{} : Bool}, e: {Ev.Eval.steps(m1, es, Pg.Program.start(i)) == Some{u} : Maybe<Bk.Term>}) ->
  AtEnd<Ev.Eval.steps(m1, es, Sw.Main.at(q, i)), u>:
  at.end(Ev.Eval.steps(m1, es, Sw.Main.at(q, i)), u,
    Equal.trans(Maybe<Bk.Term>, QN.nM(Some{u}), QN.nM(Ev.Eval.steps(m1, es, Pg.Program.start(i))), QN.nM(Ev.Eval.steps(m1, es, Sw.Main.at(q, i))),
      Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, QN.nM, Some{u}, Ev.Eval.steps(m1, es, Pg.Program.start(i)), Equal.sym(Maybe<Bk.Term>, Ev.Eval.steps(m1, es, Pg.Program.start(i)), Some{u}, e)),
      QN.steps_same(m1, es, Pg.Program.start(i), Sw.Main.at(q, i), Equal.sym(Bk.Term, QN.nrm(Sw.Main.at(q, i)), QN.nrm(Pg.Program.start(i)), SP.start_nrm(q, i, lq)))))

# The kinds of main
# -----------------

# what holds of the end u2 of main's run, in es, at its type X
def End(+es: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +u: Bk.Term, +o: List<&2, Word(8n)>, +X: Bk.Term) -> Type:
  @+u2: Bk.Term -> TD.TypedD<es, Nil{}, u2, Ev.Term.inst(X, Pg.Program.bytes(i))> -> {Pg.Program.unbytes(B.Term.whole(By.nf(u2))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} ->
  {Pg.Program.unbytes(By.nf(u2)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}

def main.typed(+es: List<&2, Bk.Def>, -q: Bk.Quan, +i: List<&2, Word(8n)>, +u: Bk.Term, +u2: Bk.Term, +o: List<&2, Word(8n)>, +X: Bk.Term, +ef: {By.nf(u2) == By.nf(u) : Bk.Term},
  hb: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, k: End(es, i, u, o, X), r: RW.Ran<es, Sw.Main.at(q, i), u2, Ev.Term.inst(X, Pg.Program.bytes(i))>) ->
  {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case RW.Ran{_, +pu}:
      %ef : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
      k(u2, pu, (%Equal.sym(Bk.Term, By.nf(u2), By.nf(u), ef) : {Pg.Program.unbytes(B.Term.whole(_)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; hb))

def main.ran(+es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +st: B.Starts<es>, +has: {Al.Book.has(es, Pg.Program.name.main()) == True{} : Bool},
  +q: Bk.Quan, +X: Bk.Term, +hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, X)} : Maybe<Bk.Def>}, +i: List<&2, Word(8n)>, +m1: Nat, +u: Bk.Term, +o: List<&2, Word(8n)>,
  hb: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, k: End(es, i, u, o, X), ae: AtEnd<Ev.Eval.steps(m1, es, Sw.Main.at(q, i)), u>) ->
  {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match ae:
    case AtEnd{+u2, +e2, +en}:
      main.typed(es, q, i, u, u2, o, X, nf.same(u2, u, en), hb, k,
        RW.ran(m1, es, typed, live, Sw.Main.at(q, i), u2, Ev.Term.inst(X, Pg.Program.bytes(i)), Ws.start.typed(es, typed, live, st, q, X, hm, i),
          SP.start_live(q, i, es, Ws.main.live(es, typed, q, X, hm), SM.start_live(es, i, has)), e2))

def found.main(+es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +st: B.Starts<es>, +has: {Al.Book.has(es, Pg.Program.name.main()) == True{} : Bool},
  +i: List<&2, Word(8n)>, +m1: Nat, +u: Bk.Term, +e: {Ev.Eval.steps(m1, es, Pg.Program.start(i)) == Some{u} : Maybe<Bk.Term>}, +o: List<&2, Word(8n)>,
  +hb: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, mn: Wa.Main<es>) -> {Pg.Program.unbytes(By.nf(u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match mn:
    case Wa.Main.list{+q, +hm, _}:
      main.ran(es, typed, live, st, has, q, F.Type.bytes(), hm, i, m1, u, o, hb, +u2 => pu => h2 => Wq.bytes.q1(es, typed, live, st, u2, pu, o, h2),
        main.end(es, q, i, m1, u, Ws.main.live(es, typed, q, F.Type.bytes(), hm), e))
    case Wa.Main.session{+q, +C, +hm, +ht, +hc, +hk, _}:
      main.ran(es, typed, live, st, has, q, C, hm, i, m1, u, o, hb,
        +u2 => pu => h2 => Wx.session.halt(es, typed, live, C, ht, hc, hk, i, u2, pu, o, h2),
        main.end(es, q, i, m1, u, Ws.main.live(es, typed, q, C, hm), e))
    case Wa.Main.efq{+hm}:
      main.ran(es, typed, live, st, has, Bk.Quan.Q1{}, Bk.Term.Efq{}, hm, i, m1, u, o, hb,
        +u2 => pu => h2 => Empty.absurd({Pg.Program.unbytes(By.nf(u2)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, Wx.efq.none(es, typed, live, i, u2, pu, o, h2)),
        main.end(es, Bk.Quan.Q1{}, i, m1, u, {==}, e))

# The fact
# --------

def found.at(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +v: Cd.Val, +o: List<&2, Word(8n)>, +m1: Nat, +u: Bk.Term, +e: {Ev.Eval.run(m1, ds, Some{Pg.Program.start(i)}) == Some{u} : Maybe<Bk.Term>},
  +t: {Sp.Term.of(v) == By.nf(u) : Bk.Term}, b: {Sp.Val.bytes(W.Val.all(v)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, fo: Wa.Found<ds>) -> {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match fo:
    case Wa.Found{+es, +typed, +live, +st, mn, +has, runs, _, _, _}:
      %Equal.sym(Bk.Term, Sp.Term.of(v), By.nf(u), t) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
      found.main(es, typed, live, st, has, i, m1, u,
        Equal.trans(Maybe<Bk.Term>, Ev.Eval.steps(m1, es, Pg.Program.start(i)), Ev.Eval.steps(m1, ds, Pg.Program.start(i)), Some{u}, Equal.sym(Maybe<Bk.Term>, Ev.Eval.steps(m1, ds, Pg.Program.start(i)), Ev.Eval.steps(m1, es, Pg.Program.start(i)), runs(m1, i)), e),
        o, (%Equal.trans(Bk.Term, Sp.Term.of(W.Val.all(v)), B.Term.whole(Sp.Term.of(v)), B.Term.whole(By.nf(u)), B.of.all(v), Equal.cong(Bk.Term, Bk.Term, B.Term.whole, Sp.Term.of(v), By.nf(u), t)) :
          {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; b), mn)

def found.ends(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +v: Cd.Val, +o: List<&2, Word(8n)>, b: {Sp.Val.bytes(W.Val.all(v)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, fo: Wa.Found<ds>, ne: Wn.NEnd<ds, i, v>) ->
  {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match ne:
    case Wn.NEnd{+m1, +u, +e, _, +t}:
      found.at(ds, i, v, o, m1, u, e, t, b, fo)

# FACT (O3b): when our solver finds ds and its halts hold pairs of Q1 (F.Book.is_whole), the value v at the end of its run gives the bytes o just when its whole does
def found.bytes(~limits: Cfg.Limits, +m: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val, +o: List<&2, Word(8n)>,
  fd: {Bd.Known.found(Bd.Known.of(~limits, m, ds)) == True{} : Bool},
  hw: {F.Book.is_whole(ds) == True{} : Bool},
  h: {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step},
  b: {Sp.Val.bytes(W.Val.all(v)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  found.ends(ds, i, v, o, b, Wa.found.of(~limits, m, ds, fd, hw), Wn.naive.ends(ds, i, n, v, h))
