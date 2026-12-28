# Build: the turns of a found session (O3b, pieces 5a, 5b, 5c)
# ============================================================
#
# By induction on the waiting turns js (Nu.Waits), each turn of a found session ends where Eval ends its term in ds
# (Pg.Program.start(i) on turn 0, Sn.Session.resume(tf, i) after a request), stays within the walk's names N so es runs
# it alike (Facts' R.runs), and has a live nrm-equivalent term t2 in es typed at the codomain X of %main (Ws.start.typed
# on turn 0, then ./whole_askq1.bend's ask.q1 on the previous turn's Do; list and Efq mains never reach a Do).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Theory/impl.bend as Th
import ../../../Theory/swaps.bend as Sw
import ../../../Theory/claims.bend as Cl
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/quans.bend as QN
import ../../../Theory/proofs/run_live.bend as RL
import ../../../Theory/proofs/run_live_alive.bend as Al
import ../../../Theory/proofs/run_type_conv.bend as RC
import ../../../Theory/proofs/run_type_gen.bend as RG
import ../../../Theory/proofs/run_rewrite.bend as RW
import ../../../Theory/proofs/swap_program.bend as SP
import ../../../Theory/proofs/swap_main.bend as SM
import ../../../Theory/proofs/swap_session.bend as SE
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Naive/proofs/final.bend as Fn
import ../../Naive/proofs/turn.bend as Tn
import ../../Naive/proofs/request.bend as Rq
import ../../Naive/proofs/sessions.bend as Ns
import ../../Naive/proofs/bytes.bend as By
import ../../Names/proof.bend as Np
import ../../Facts/impl.bend as F
import ../../Facts/proofs/used_run.bend as R
import ../../Facts/proofs/used_names.bend as Nn
import ../../../Shared/proofs/kit.bend as K
import ./whole_bytes.bend as B
import ./whole_naive.bend as Wn
import ./whole_facts.bend as Wa
import ./whole_start.bend as Ws
import ./whole_found.bend as Wf
import ./whole_askq1.bend as Wq5

# No Do in Efq or list mains
# --------------------------

def Is.efq(t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Efq{}:
      Unit
    case _:
      Empty

def inv_efq(-ds: List<&2, Bk.Def>, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Efq{}, u>) -> {u == Bk.Term.Efq{} : Bk.Term}:
  match p:
    case Th.Par.var{_, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.ref{_, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.ann{_, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.lett{_, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.typ{_, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.min{_, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.all{_, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.lam{_, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.app{_, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.sig{_, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.tup{_, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.prj{_, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.enu{_, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.lab{_, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.mat{_, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.efq{_, +eu}:
      eu
    case Th.Par.eql{_, _, _, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.rfl{+et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.rwt{_, _, _, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.delta{_, _, _, _, _, _, +et}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.unann{_, _, _, +et}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.unlet{_, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.beta{_, _, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.split{_, _, _, _, _, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.hit{_, _, _, _, _, +et}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.miss{_, _, _, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.cast{_, _, _, +et}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))
    case Th.Par.meet{_, _, _, _, _, _, +et, _}:
      Empty.absurd({u == Bk.Term.Efq{} : Bk.Term}, (%et : Is.efq(_); Unit{} : Empty))

def run_efq(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, et: {t == Bk.Term.Efq{} : Bk.Term}) -> {u == Bk.Term.Efq{} : Bk.Term}:
  match r:
    case MF.Run.refl{e}:
      Equal.trans(Bk.Term, u, t, Bk.Term.Efq{}, Equal.sym(Bk.Term, t, u, e), et)
    case MF.Run.step{+m, s, rest}:
      run_efq(ds, m, u, rest, inv_efq(ds, m, (%et : Th.Par<ds, _, m>; MP.Step.par(ds, t, m, s))))

def efq_sig.run(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -m: Bk.Term, em: {m == Bk.Term.Efq{} : Bk.Term}, x: RC.RunSig<ds, q, A, B, m>) -> Empty:
  match x:
    case RC.RunSig{+mA, +mB, _, _, e}:
      %Equal.trans(Bk.Term, Bk.Term.Efq{}, m, Bk.Term.Sig{q, mA, mB}, Equal.sym(Bk.Term, m, Bk.Term.Efq{}, em), e) : Is.efq(_)
      Unit{}

def efq_tup(+ds: List<&2, Bk.Def>, +q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, x: RW.TupAt<ds, q, a, b, Bk.Term.Efq{}>) -> Empty:
  match x:
    case RW.TupAt{+A, +B, _, _, TD.ConvD{+m, pa, pb}}:
      efq_sig.run(ds, q, A, B, m, run_efq(ds, Bk.Term.Efq{}, m, pa, {==}), RC.run_sig(ds, Bk.Term.Sig{q, A, B}, m, pb, q, A, B, {==}))

def no_do_efq(+es: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q, a, b}, Ev.Term.inst(Bk.Term.Efq{}, Pg.Program.bytes(i))>) -> Empty:
  efq_tup(es, q, a, b, RW.tup_at(es, Bk.Term.Efq{}, q, a, b, RG.gen(es, Nil{}, Bk.Term.Tup{q, a, b}, Bk.Term.Efq{}, pu, Bk.Term.Efq{}, {==})))

def no_do_list.enu(E: Bk.Term, +es: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +A: Bk.Term,
  pl: TD.TypedD<es, Nil{}, Bk.Term.Lab{j}, A>, cA: TD.ConvD<es, A, E>,
  hj: {Sd.Name.is_eq(j, F.Name.do()) == True{} : Bool}, hn: {F.NoDo.enu(E) == True{} : Bool}) -> Empty:
  match E:
    case Bk.Term.Enu{+ks}:
      +hd = {(%Np.name.eq(j, F.Name.do(), hj) : {Th.Names.has(ks, _) == True{} : Bool}; Wq5.has_lab(es, j, A, ks, pl, cA)) : {Th.Names.has(ks, F.Name.do()) == True{} : Bool}}
      K.ff(Empty, (%hd : {Bool.not(_) == True{} : Bool}; hn))
    case Bk.Term.Var{_}:
      K.ff(Empty, hn)
    case Bk.Term.Ref{_}:
      K.ff(Empty, hn)
    case Bk.Term.Ann{_, _}:
      K.ff(Empty, hn)
    case Bk.Term.Let{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Typ{_}:
      K.ff(Empty, hn)
    case Bk.Term.Min{_, _}:
      K.ff(Empty, hn)
    case Bk.Term.All{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Lam{_, _}:
      K.ff(Empty, hn)
    case Bk.Term.App{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Sig{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Tup{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Prj{_}:
      K.ff(Empty, hn)
    case Bk.Term.Lab{_}:
      K.ff(Empty, hn)
    case Bk.Term.Mat{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Efq{}:
      K.ff(Empty, hn)
    case Bk.Term.Eql{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Rfl{}:
      K.ff(Empty, hn)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(Empty, hn)

def no_do_list.at1(+es: List<&2, Bk.Def>, +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es),
  +q1: Bk.Quan, +j: List<&2, Word(8n)>, +r1: Bk.Term, +A: Bk.Term, +B: Bk.Term,
  hj: {Sd.Name.is_eq(j, F.Name.do()) == True{} : Bool}, hn: {F.NoDo.enu(Sw.Type.form(bk, A)) == True{} : Bool},
  x: Wq5.At1<es, q1, Bk.Term.Lab{j}, r1, A, B>) -> Empty:
  match x:
    case Wq5.At1{_, pl, _}:
      no_do_list.enu(Sw.Type.form(bk, A), es, j, A, pl, SM.form(es, live, bk, sub, A), hj, hn)

def no_do_list.sig(S: Bk.Term, +es: List<&2, Bk.Def>, +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es),
  +q1: Bk.Quan, +j: List<&2, Word(8n)>, +r1: Bk.Term,
  pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, r1}, F.Type.bytes()>, c0: TD.ConvD<es, F.Type.bytes(), S>,
  hj: {Sd.Name.is_eq(j, F.Name.do()) == True{} : Bool}, hn: {F.NoDo.is_type(bk, S) == True{} : Bool}) -> Empty:
  match S:
    case Bk.Term.Sig{q, +A, +B}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(Empty, hn)
        case Bk.Quan.Q1{}:
          no_do_list.at1(es, live, bk, sub, q1, j, r1, A, B, hj, hn, Wq5.at1(es, q1, Bk.Term.Lab{j}, r1, F.Type.bytes(), A, B, pu, c0))
        case Bk.Quan.Q2{}:
          K.ff(Empty, hn)
    case Bk.Term.Var{_}:
      K.ff(Empty, hn)
    case Bk.Term.Ref{_}:
      K.ff(Empty, hn)
    case Bk.Term.Ann{_, _}:
      K.ff(Empty, hn)
    case Bk.Term.Let{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Typ{_}:
      K.ff(Empty, hn)
    case Bk.Term.Min{_, _}:
      K.ff(Empty, hn)
    case Bk.Term.All{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Lam{_, _}:
      K.ff(Empty, hn)
    case Bk.Term.App{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Tup{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Prj{_}:
      K.ff(Empty, hn)
    case Bk.Term.Enu{_}:
      K.ff(Empty, hn)
    case Bk.Term.Lab{_}:
      K.ff(Empty, hn)
    case Bk.Term.Mat{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Efq{}:
      K.ff(Empty, hn)
    case Bk.Term.Eql{_, _, _}:
      K.ff(Empty, hn)
    case Bk.Term.Rfl{}:
      K.ff(Empty, hn)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(Empty, hn)

def no_do_list(+es: List<&2, Bk.Def>, +live: {Cl.Book.is_live(es) == True{} : Bool}, hn: {F.List.no_do(es) == True{} : Bool},
  +i: List<&2, Word(8n)>, +q1: Bk.Quan, +j: List<&2, Word(8n)>, +r1: Bk.Term,
  hj: {Sd.Name.is_eq(j, F.Name.do()) == True{} : Bool},
  pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, r1}, Ev.Term.inst(F.Type.bytes(), Pg.Program.bytes(i))>) -> Empty:
  +bk = Sw.Book.reach(256n, Sw.Term.refs(F.Type.bytes(), Nil{}), es, Nil{})
  +sub = SM.sub_reach(256n, Sw.Term.refs(F.Type.bytes(), Nil{}), es, Nil{}, Unit{})
  no_do_list.sig(Sw.Type.form(bk, F.Type.bytes()), es, live, bk, sub, q1, j, r1, pu, SM.form(es, live, bk, sub, F.Type.bytes()), hj, hn)

# Known names and liveness along Eval runs
# ----------------------------------------

def runs_known.at(r: Maybe<Bk.Term>, +m: Nat, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +N: List<&2, List<&2, Word(8n)>>, +a: R.Agree(N, N, ds, es),
  -u: Bk.Term, hr: {R.one(r, N) == True{} : Bool}, h: {Ev.Eval.run(m, ds, r) == Some{u} : Maybe<Bk.Term>},
  rec: @+v: Bk.Term -> {Nn.known(v, N) == True{} : Bool} -> {Ev.Eval.run(m, ds, Some{v}) == Some{u} : Maybe<Bk.Term>} -> {Nn.known(u, N) == True{} : Bool}) ->
  {Nn.known(u, N) == True{} : Bool}:
  match r:
    case None{}:
      RW.run_none(m, ds, u, {Nn.known(u, N) == True{} : Bool}, h)
    case Some{+v}:
      rec(v, hr, h)

def runs_known(m: Nat, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +N: List<&2, List<&2, Word(8n)>>, +a: R.Agree(N, N, ds, es),
  +t: Bk.Term, -u: Bk.Term, +ht: {Nn.known(t, N) == True{} : Bool}, h: {Ev.Eval.run(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}) ->
  {Nn.known(u, N) == True{} : Bool}:
  match m:
    case 0n:
      +e = {Equal.cong(Maybe<Bk.Term>, Bk.Term, x => Wf.Mb.or(x, t), Some{t}, Some{u}, h) : {t == u : Bk.Term}}
      %e : {Nn.known(_, N) == True{} : Bool}
      ht
    case 1n++p:
      runs_known.at(Ev.Eval.step(ds, t), p, ds, es, N, a, u, R.step.in(t, N, ds, es, a, ht), h,
        v => hv => h1 => runs_known(p, ds, es, N, a, v, u, hv, h1))

def runs_live.at(r: Maybe<Bk.Term>, +m: Nat, +es: List<&2, Bk.Def>, +live: {Cl.Book.is_live(es) == True{} : Bool},
  -t: Bk.Term, -u: Bk.Term, kl: @+v: Bk.Term -> {r == Some{v} : Maybe<Bk.Term>} -> {Cl.Term.is_live(es, v) == True{} : Bool},
  h: {Ev.Eval.run(m, es, r) == Some{u} : Maybe<Bk.Term>},
  rec: @+v: Bk.Term -> {Cl.Term.is_live(es, v) == True{} : Bool} -> {Ev.Eval.run(m, es, Some{v}) == Some{u} : Maybe<Bk.Term>} -> {Cl.Term.is_live(es, u) == True{} : Bool}) ->
  {Cl.Term.is_live(es, u) == True{} : Bool}:
  match r:
    case None{}:
      RW.run_none(m, es, u, {Cl.Term.is_live(es, u) == True{} : Bool}, h)
    case Some{+v}:
      rec(v, kl(v, {==}), h)

def runs_live(m: Nat, +es: List<&2, Bk.Def>, +live: {Cl.Book.is_live(es) == True{} : Bool},
  +t: Bk.Term, -u: Bk.Term, +hl: {Cl.Term.is_live(es, t) == True{} : Bool}, h: {Ev.Eval.run(m, es, Some{t}) == Some{u} : Maybe<Bk.Term>}) ->
  {Cl.Term.is_live(es, u) == True{} : Bool}:
  match m:
    case 0n:
      +e = {Equal.cong(Maybe<Bk.Term>, Bk.Term, x => Wf.Mb.or(x, t), Some{t}, Some{u}, h) : {t == u : Bk.Term}}
      %e : {Cl.Term.is_live(es, _) == True{} : Bool}
      hl
    case 1n++p:
      runs_live.at(Ev.Eval.step(es, t), p, es, live, t, u, v => e => RL.keeps_live()(es, live, t, v, hl, e), h,
        v => hv => h1 => runs_live(p, es, live, v, u, hv, h1))

def known_k(+N: List<&2, List<&2, Word(8n)>>, -u: Bk.Term, +rq: Bk.Term, +k: Bk.Term,
  eu: {u == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term},
  hu: {Nn.known(u, N) == True{} : Bool}) -> {Nn.known(k, N) == True{} : Bool}:
  +h1 = {(%eu : {Nn.known(_, N) == True{} : Bool}; hu) : {Bool.and(True{}, Bool.and(Nn.known(rq, N), Bool.and(Nn.known(k, N), True{}))) == True{} : Bool}}
  +h2 = K.and.r(Nn.known(rq, N), Bool.and(Nn.known(k, N), True{}), K.and.r(True{}, Bool.and(Nn.known(rq, N), Bool.and(Nn.known(k, N), True{})), h1))
  K.and.l(Nn.known(k, N), True{}, h2)

# Inverting QN.nrm on Do
# ----------------------

type NrmTup<-u: Bk.Term, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term> is Data:
  NrmTup{u1: Bk.Term, u2: Bk.Term, eu: {u == Bk.Term.Tup{q, u1, u2} : Bk.Term}, e1: {QN.nrm(u1) == a : Bk.Term}, e2: {QN.nrm(u2) == b : Bk.Term}}

def tup_q(t: Bk.Term) -> Bk.Quan:
  match t:
    case Bk.Term.Tup{q, _, _}:
      q
    case _:
      Bk.Quan.Q0{}

def tup_a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}:
      a
    case _:
      Bk.Term.Efq{}

def tup_b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}:
      b
    case _:
      Bk.Term.Efq{}

def lab_k(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Lab{k}:
      k
    case _:
      Nil{}

def nrm_tup(u: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +h: {QN.nrm(u) == Bk.Term.Tup{q, a, b} : Bk.Term}) -> NrmTup<u, q, a, b>:
  match u:
    case Bk.Term.Tup{+r, +u1, +u2}:
      +eq = {Equal.cong(Bk.Term, Bk.Quan, tup_q, Bk.Term.Tup{r, QN.nrm(u1), QN.nrm(u2)}, Bk.Term.Tup{q, a, b}, h) : {r == q : Bk.Quan}}
      +e1 = {Equal.cong(Bk.Term, Bk.Term, tup_a, Bk.Term.Tup{r, QN.nrm(u1), QN.nrm(u2)}, Bk.Term.Tup{q, a, b}, h) : {QN.nrm(u1) == a : Bk.Term}}
      +e2 = {Equal.cong(Bk.Term, Bk.Term, tup_b, Bk.Term.Tup{r, QN.nrm(u1), QN.nrm(u2)}, Bk.Term.Tup{q, a, b}, h) : {QN.nrm(u2) == b : Bk.Term}}
      NrmTup{u1, u2, (%eq : {Bk.Term.Tup{r, u1, u2} == Bk.Term.Tup{_, u1, u2} : Bk.Term}; {==}), e1, e2}
    case Bk.Term.Var{_}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Ref{_}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Ann{_, _}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Let{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Typ{_}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Min{_, _}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.All{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Lam{_, _}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.App{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Sig{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Prj{_}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Enu{_}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Lab{_}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Mat{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Efq{}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Eql{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Rfl{}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Rwt{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, QN.nrm(u), Bk.Term.Tup{q, a, b}, h))

def nrm_lab(u: Bk.Term, +k: List<&2, Word(8n)>, h: {QN.nrm(u) == Bk.Term.Lab{k} : Bk.Term}) -> {u == Bk.Term.Lab{k} : Bk.Term}:
  match u:
    case Bk.Term.Lab{+j}:
      %Equal.cong(Bk.Term, List<&2, Word(8n)>, lab_k, Bk.Term.Lab{j}, Bk.Term.Lab{k}, h) : {Bk.Term.Lab{j} == Bk.Term.Lab{_} : Bk.Term}
      {==}
    case Bk.Term.Var{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Ref{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Ann{_, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Let{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Typ{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Min{_, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.All{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Lam{_, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.App{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Sig{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Tup{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Prj{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Enu{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Mat{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Efq{}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Eql{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Rfl{}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Rwt{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, QN.nrm(u), Bk.Term.Lab{k}, h))

type NrmDo<-u2: Bk.Term, -rq: Bk.Term, -tf: Bk.Term> is Data:
  NrmDo{rq2: Bk.Term, tf2: Bk.Term, eu2: {u2 == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, tf2, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, erq: {QN.nrm(rq2) == QN.nrm(rq) : Bk.Term}, etf: {QN.nrm(tf2) == QN.nrm(tf) : Bk.Term}}

def nrm_do.s3(-u2: Bk.Term, -rq: Bk.Term, -tf: Bk.Term, +d2: Bk.Term, -r1: Bk.Term, +rq2: Bk.Term, -r2: Bk.Term,
  e1: {u2 == Bk.Term.Tup{Bk.Quan.Q1{}, d2, r1} : Bk.Term}, ed: {d2 == Bk.Term.Lab{Sn.Session.name.do()} : Bk.Term},
  e2: {r1 == Bk.Term.Tup{Bk.Quan.Q1{}, rq2, r2} : Bk.Term}, erq: {QN.nrm(rq2) == QN.nrm(rq) : Bk.Term},
  x3: NrmTup<r2, Bk.Quan.Q1{}, QN.nrm(tf), Bk.Term.Lab{Pg.Program.name.unit()}>) -> NrmDo<u2, rq, tf>:
  match x3:
    case NrmTup{+tf2, +un2, e3, etf, eun}:
      NrmDo{rq2, tf2, SE.join(u2, r1, r2, d2, rq2, tf2, un2, e1, ed, e2, e3, nrm_lab(un2, Pg.Program.name.unit(), eun)), erq, etf}

def nrm_do.s2(-u2: Bk.Term, -rq: Bk.Term, +tf: Bk.Term, +d2: Bk.Term, -r1: Bk.Term,
  e1: {u2 == Bk.Term.Tup{Bk.Quan.Q1{}, d2, r1} : Bk.Term}, ed: {d2 == Bk.Term.Lab{Sn.Session.name.do()} : Bk.Term},
  x2: NrmTup<r1, Bk.Quan.Q1{}, QN.nrm(rq), Bk.Term.Tup{Bk.Quan.Q1{}, QN.nrm(tf), Bk.Term.Lab{Pg.Program.name.unit()}}>) -> NrmDo<u2, rq, tf>:
  match x2:
    case NrmTup{+rq2, +r2, e2, erq, h2}:
      nrm_do.s3(u2, rq, tf, d2, r1, rq2, r2, e1, ed, e2, erq, nrm_tup(r2, Bk.Quan.Q1{}, QN.nrm(tf), Bk.Term.Lab{Pg.Program.name.unit()}, h2))

def nrm_do.s1(-u2: Bk.Term, +rq: Bk.Term, +tf: Bk.Term,
  x1: NrmTup<u2, Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, QN.nrm(rq), Bk.Term.Tup{Bk.Quan.Q1{}, QN.nrm(tf), Bk.Term.Lab{Pg.Program.name.unit()}}}>) -> NrmDo<u2, rq, tf>:
  match x1:
    case NrmTup{+d2, +r1, e1, hd, h1}:
      nrm_do.s2(u2, rq, tf, d2, r1, e1, nrm_lab(d2, Sn.Session.name.do(), hd), nrm_tup(r1, Bk.Quan.Q1{}, QN.nrm(rq), Bk.Term.Tup{Bk.Quan.Q1{}, QN.nrm(tf), Bk.Term.Lab{Pg.Program.name.unit()}}, h1))

def nrm_do(+u2: Bk.Term, +rq: Bk.Term, +tf: Bk.Term,
  h: {QN.nrm(u2) == QN.nrm(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, tf, Bk.Term.Lab{Pg.Program.name.unit()}}}}) : Bk.Term}) -> NrmDo<u2, rq, tf>:
  nrm_do.s1(u2, rq, tf, nrm_tup(u2, Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, QN.nrm(rq), Bk.Term.Tup{Bk.Quan.Q1{}, QN.nrm(tf), Bk.Term.Lab{Pg.Program.name.unit()}}}, h))

# Main codomain and turns
# -----------------------

def Main.cod(-es: List<&2, Bk.Def>, mn: Wa.Main<es>) -> Bk.Term:
  match mn:
    case Wa.Main.list{_, _, _}:
      F.Type.bytes()
    case Wa.Main.session{_, C, _, _, _, _, _}:
      C
    case Wa.Main.efq{_}:
      Bk.Term.Efq{}

def Main.q(-es: List<&2, Bk.Def>, mn: Wa.Main<es>) -> Bk.Quan:
  match mn:
    case Wa.Main.list{q, _, _}:
      q
    case Wa.Main.session{q, _, _, _, _, _, _}:
      q
    case Wa.Main.efq{_}:
      Bk.Quan.Q1{}

def Main.hm(-es: List<&2, Bk.Def>, mn: Wa.Main<es>) -> {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(Main.q(es, mn), Main.cod(es, mn))} : Maybe<Bk.Def>}:
  match mn:
    case Wa.Main.list{_, hm, _}:
      hm
    case Wa.Main.session{_, _, hm, _, _, _, _}:
      hm
    case Wa.Main.efq{hm}:
      hm

# invariant on the waiting continuation k after a prefix of turns
type WaitOk<-ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -N: List<&2, List<&2, Word(8n)>>, -X: Bk.Term, -k: Maybe<&2, Cd.Val>> is Data:
  WaitOk.first{ek: {k == None{} : Maybe<&2, Cd.Val>}}
  WaitOk.next{
    f: Cd.Val, tf: Bk.Term, tf2: Bk.Term,
    ek: {k == Some{f} : Maybe<&2, Cd.Val>},
    ho: Tn.Of(ds, f, tf),
    kn: {Nn.known(tf, N) == True{} : Bool},
    en: {QN.nrm(tf2) == QN.nrm(tf) : Bk.Term},
    lv: {Cl.Term.is_live(es, tf2) == True{} : Bool},
    pt: TD.TypedD<es, Nil{}, tf2, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), X}>
  }

# result of running one turn from a valid waiting continuation
type TurnRan<-ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -N: List<&2, List<&2, Word(8n)>>, -X: Bk.Term, -i: List<&2, Word(8n)>, -v: Cd.Val> is Data:
  TurnRan{
    u: Bk.Term, u2: Bk.Term,
    hv: Tn.Of(ds, v, u),
    kn: {Nn.known(u, N) == True{} : Bool},
    en: {QN.nrm(u2) == QN.nrm(u) : Bk.Term},
    lv: {Cl.Term.is_live(es, u2) == True{} : Bool},
    pu: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(X, Pg.Program.bytes(i))>
  }

def ran_pu(-es: List<&2, Bk.Def>, -t: Bk.Term, -u2: Bk.Term, -T: Bk.Term, r: RW.Ran<es, t, u2, T>) -> TD.TypedD<es, Nil{}, u2, T>:
  match r:
    case RW.Ran{_, pu}:
      pu

def run_first.end(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +has: {Al.Book.has(es, Pg.Program.name.main()) == True{} : Bool}, +N: List<&2, List<&2, Word(8n)>>, +q: Bk.Quan, +X: Bk.Term,
  +hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, X)} : Maybe<Bk.Def>}, +i: List<&2, Word(8n)>, +v: Cd.Val,
  +m1: Nat, +u: Bk.Term, hv: Tn.Of(ds, v, u), kn: {Nn.known(u, N) == True{} : Bool}, lq: {Ev.Quan.live(q) == True{} : Bool},
  ae: Wf.AtEnd<Ev.Eval.steps(m1, es, Sw.Main.at(q, i)), u>) -> TurnRan<ds, es, N, X, i, v>:
  match ae:
    case Wf.AtEnd{+u2, +e2, +en}:
      +tl = SP.start_live(q, i, es, lq, SM.start_live(es, i, has))
      +tt = Ws.start.typed(es, typed, live, st, q, X, hm, i)
      TurnRan{u, u2, hv, kn, en, runs_live(m1, es, live, Sw.Main.at(q, i), u2, tl, e2),
        ran_pu(es, Sw.Main.at(q, i), u2, Ev.Term.inst(X, Pg.Program.bytes(i)), RW.ran(m1, es, typed, live, Sw.Main.at(q, i), u2, Ev.Term.inst(X, Pg.Program.bytes(i)), tt, tl, e2))}

def run_first.snd(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +has: {Al.Book.has(es, Pg.Program.name.main()) == True{} : Bool}, +N: List<&2, List<&2, Word(8n)>>,
  +a: R.Agree(N, N, ds, es), +hmN: {Nn.has(N, Pg.Program.name.main()) == True{} : Bool}, +q: Bk.Quan, +X: Bk.Term,
  +hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, X)} : Maybe<Bk.Def>},
  +i: List<&2, Word(8n)>, +v: Cd.Val,
  sd: Sigma<&2, &2, Bk.Term, u => Sigma<&2, &2, Tn.Gets(ds, Pg.Program.start(i), u), _ => Tn.Of(ds, v, u)>>) -> TurnRan<ds, es, N, X, i, v>:
  (+u, (+m1, +em), hv) = sd
  +ks = K.and.i(Nn.has(N, Pg.Program.name.main()), Nn.known(Pg.Program.bytes(i), N), hmN, R.bytes(i, N))
  +kn = runs_known(m1, ds, es, N, a, Pg.Program.start(i), u, ks, em)
  +es_run = Equal.trans(Maybe<Bk.Term>, Ev.Eval.steps(m1, es, Pg.Program.start(i)), Ev.Eval.steps(m1, ds, Pg.Program.start(i)), Some{u},
    Equal.sym(Maybe<Bk.Term>, Ev.Eval.steps(m1, ds, Pg.Program.start(i)), Ev.Eval.steps(m1, es, Pg.Program.start(i)), R.programs(m1, i, N, ds, es, a, hmN)), em)
  +lq = Ws.main.live(es, typed, q, X, hm)
  run_first.end(ds, es, typed, live, st, has, N, q, X, hm, i, v, m1, u, hv, kn, lq, Wf.main.end(es, q, i, m1, u, lq, es_run))

def run_first(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +has: {Al.Book.has(es, Pg.Program.name.main()) == True{} : Bool}, +N: List<&2, List<&2, Word(8n)>>,
  +a: R.Agree(N, N, ds, es), +hmN: {Nn.has(N, Pg.Program.name.main()) == True{} : Bool}, +q: Bk.Quan, +X: Bk.Term,
  +hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, X)} : Maybe<Bk.Def>},
  +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val, h0: {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step}) -> TurnRan<ds, es, N, X, i, v>:
  run_first.snd(ds, es, typed, live, st, has, N, a, hmN, q, X, hm, i, v,
    Tn.sound(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i), Tn.first(ds, i), n, v, Fn.run0(i, ds, n, Cd.Step.done{v}, {==}, h0)))

def run_next.end(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +N: List<&2, List<&2, Word(8n)>>, +X: Bk.Term, +tf2: Bk.Term, +i: List<&2, Word(8n)>, +v: Cd.Val,
  +m1: Nat, +u: Bk.Term, hv: Tn.Of(ds, v, u), kn: {Nn.known(u, N) == True{} : Bool},
  lv: {Cl.Term.is_live(es, tf2) == True{} : Bool}, pt: TD.TypedD<es, Nil{}, tf2, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), X}>,
  ae: Wf.AtEnd<Ev.Eval.steps(m1, es, Sn.Session.resume(tf2, i)), u>) -> TurnRan<ds, es, N, X, i, v>:
  match ae:
    case Wf.AtEnd{+u2, +e2, +en}:
      +tl = SE.on_good(es, Bk.Quan.Q1{}, tf2, i, RL.live.good(es, tf2, lv))
      +tt = {TD.TypedD.app{Bk.Quan.Q1{}, tf2, Pg.Program.bytes(i), F.Type.bytes(), X, pt, Ws.bytes.typed(es, typed, live, st, i), {==}, {==}} : TD.TypedD<es, Nil{}, Sn.Session.resume(tf2, i), Ev.Term.inst(X, Pg.Program.bytes(i))>}
      TurnRan{u, u2, hv, kn, en, runs_live(m1, es, live, Sn.Session.resume(tf2, i), u2, tl, e2),
        ran_pu(es, Sn.Session.resume(tf2, i), u2, Ev.Term.inst(X, Pg.Program.bytes(i)), RW.ran(m1, es, typed, live, Sn.Session.resume(tf2, i), u2, Ev.Term.inst(X, Pg.Program.bytes(i)), tt, tl, e2))}

def run_next.snd(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +N: List<&2, List<&2, Word(8n)>>, +a: R.Agree(N, N, ds, es), +X: Bk.Term,
  +tf: Bk.Term, +tf2: Bk.Term, kn_tf: {Nn.known(tf, N) == True{} : Bool},
  en_tf: {QN.nrm(tf2) == QN.nrm(tf) : Bk.Term}, lv_tf2: {Cl.Term.is_live(es, tf2) == True{} : Bool},
  pt_tf2: TD.TypedD<es, Nil{}, tf2, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), X}>,
  +i: List<&2, Word(8n)>, +v: Cd.Val,
  sd: Sigma<&2, &2, Bk.Term, u => Sigma<&2, &2, Tn.Gets(ds, Sn.Session.resume(tf, i), u), _ => Tn.Of(ds, v, u)>>) -> TurnRan<ds, es, N, X, i, v>:
  (+u, (+m1, +em), hv) = sd
  +ks = K.and.i(Nn.known(tf, N), Nn.known(Pg.Program.bytes(i), N), kn_tf, R.bytes(i, N))
  +kn = runs_known(m1, ds, es, N, a, Sn.Session.resume(tf, i), u, ks, em)
  +es_run = Equal.trans(Maybe<Bk.Term>, Ev.Eval.steps(m1, es, Sn.Session.resume(tf, i)), Ev.Eval.steps(m1, ds, Sn.Session.resume(tf, i)), Some{u},
    Equal.sym(Maybe<Bk.Term>, Ev.Eval.steps(m1, ds, Sn.Session.resume(tf, i)), Ev.Eval.steps(m1, es, Sn.Session.resume(tf, i)), R.runs(m1, Some{Sn.Session.resume(tf, i)}, N, ds, es, a, ks)), em)
  +en_res = Equal.cong(Bk.Term, Bk.Term, s => Bk.Term.App{Bk.Quan.Q1{}, s, QN.nrm(Pg.Program.bytes(i))}, QN.nrm(tf), QN.nrm(tf2), Equal.sym(Bk.Term, QN.nrm(tf2), QN.nrm(tf), en_tf))
  +ae = Wf.at.end(Ev.Eval.steps(m1, es, Sn.Session.resume(tf2, i)), u,
    Equal.trans(Maybe<Bk.Term>, QN.nM(Some{u}), QN.nM(Ev.Eval.steps(m1, es, Sn.Session.resume(tf, i))), QN.nM(Ev.Eval.steps(m1, es, Sn.Session.resume(tf2, i))),
      Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, QN.nM, Some{u}, Ev.Eval.steps(m1, es, Sn.Session.resume(tf, i)), Equal.sym(Maybe<Bk.Term>, Ev.Eval.steps(m1, es, Sn.Session.resume(tf, i)), Some{u}, es_run)),
      QN.steps_same(m1, es, Sn.Session.resume(tf, i), Sn.Session.resume(tf2, i), en_res)))
  run_next.end(ds, es, typed, live, st, N, X, tf2, i, v, m1, u, hv, kn, lv_tf2, pt_tf2, ae)

def run_next(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +N: List<&2, List<&2, Word(8n)>>, +a: R.Agree(N, N, ds, es), +X: Bk.Term,
  +f: Cd.Val, +tf: Bk.Term, +tf2: Bk.Term, ho: Tn.Of(ds, f, tf), kn_tf: {Nn.known(tf, N) == True{} : Bool},
  en_tf: {QN.nrm(tf2) == QN.nrm(tf) : Bk.Term}, lv_tf2: {Cl.Term.is_live(es, tf2) == True{} : Bool},
  pt_tf2: TD.TypedD<es, Nil{}, tf2, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), X}>,
  +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val, h0: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(Some{f}, ds, i)) == Cd.Step.done{v} : Cd.Step}) -> TurnRan<ds, es, N, X, i, v>:
  run_next.snd(ds, es, typed, live, st, N, a, X, tf, tf2, kn_tf, en_tf, lv_tf2, pt_tf2, i, v,
    Tn.sound(ds, Nu.Turn.start(Some{f}, ds, i), Sn.Session.resume(tf, i), Ns.next.same(ds, f, tf, i, ho), n, v, h0))

def run_turn(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +has: {Al.Book.has(es, Pg.Program.name.main()) == True{} : Bool}, +N: List<&2, List<&2, Word(8n)>>,
  +a: R.Agree(N, N, ds, es), +hmN: {Nn.has(N, Pg.Program.name.main()) == True{} : Bool}, +q: Bk.Quan, +X: Bk.Term,
  +hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, X)} : Maybe<Bk.Def>},
  -k: Maybe<&2, Cd.Val>, wk: WaitOk<ds, es, N, X, k>, +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val,
  h: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == Cd.Step.done{v} : Cd.Step}) -> TurnRan<ds, es, N, X, i, v>:
  match wk:
    case WaitOk.first{ek}:
      run_first(ds, es, typed, live, st, has, N, a, hmN, q, X, hm, i, n, v,
        (%ek : {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(_, ds, i)) == Cd.Step.done{v} : Cd.Step}; h))
    case WaitOk.next{+f, +tf, +tf2, ek, ho, kn, en, lv, pt}:
      run_next(ds, es, typed, live, st, N, a, X, f, tf, tf2, ho, kn, en, lv, pt, i, n, v,
        (%ek : {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(_, ds, i)) == Cd.Step.done{v} : Cd.Step}; h))

# Induction on Nu.Waits
# ---------------------

def is_ask(t: Nu.Turn) -> Bool:
  match t:
    case Nu.Turn.ask{_, _}:
      True{}
    case _:
      False{}

type TurnDone<-ds: List<&2, Bk.Def>, -k: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, -n: Nat, -req: List<&2, Word(8n)>, -f: Cd.Val> is Data:
  TurnDone{v: Cd.Val, h: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == Cd.Step.done{v} : Cd.Step}, e: {Nu.Val.turn(v) == Nu.Turn.ask{req, f} : Nu.Turn}}

def turn_done.of(r: Cd.Step, -ds: List<&2, Bk.Def>, -k: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, -n: Nat, +req: List<&2, Word(8n)>, +f: Cd.Val,
  er: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == r : Cd.Step}, ea: {Nu.Step.turn(r) == Nu.Turn.ask{req, f} : Nu.Turn}) -> TurnDone<ds, k, i, n, req, f>:
  match r:
    case Cd.Step.done{+v}:
      TurnDone{v, er, ea}
    case Cd.Step.next{_}:
      K.ff(TurnDone<ds, k, i, n, req, f>, Equal.cong(Nu.Turn, Bool, is_ask, Nu.Turn.more{}, Nu.Turn.ask{req, f}, ea))
    case Cd.Step.stuck{}:
      K.ff(TurnDone<ds, k, i, n, req, f>, Equal.cong(Nu.Turn, Bool, is_ask, Nu.Turn.none{}, Nu.Turn.ask{req, f}, ea))
    case Cd.Step.wrong{}:
      K.ff(TurnDone<ds, k, i, n, req, f>, Equal.cong(Nu.Turn, Bool, is_ask, Nu.Turn.wrong{}, Nu.Turn.ask{req, f}, ea))

def ask_tc(-es: List<&2, Bk.Def>, -C: Bk.Term, -q1: Bk.Quan, -q2: Bk.Quan, -q3: Bk.Quan, -ru: Bk.Term, -cu: Bk.Term,
  x: Wq5.AskQ1<es, C, q1, q2, q3, ru, cu>) -> TD.TypedD<es, Nil{}, cu, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>:
  match x:
    case Wq5.AskQ1{_, _, _, _, pt}:
      pt

def waits.step.mn(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +N: List<&2, List<&2, Word(8n)>>, mn: Wa.Main<es>, +i0: List<&2, Word(8n)>, -k: Maybe<&2, Cd.Val>, +f: Cd.Val, +tf: Bk.Term, +rq2: Bk.Term, +tf2: Bk.Term,
  ek: {k == Some{f} : Maybe<&2, Cd.Val>}, ho: Tn.Of(ds, f, tf), kn_tf: {Nn.known(tf, N) == True{} : Bool}, en_tf: {QN.nrm(tf2) == QN.nrm(tf) : Bk.Term},
  lv_tf2: {Cl.Term.is_live(es, tf2) == True{} : Bool},
  pu2: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, tf2, Bk.Term.Lab{Pg.Program.name.unit()}}}}, Ev.Term.inst(Main.cod(es, mn), Pg.Program.bytes(i0))>) ->
  WaitOk<ds, es, N, Main.cod(es, mn), k>:
  match mn:
    case Wa.Main.list{_, _, hn}:
      Empty.absurd(WaitOk<ds, es, N, F.Type.bytes(), k>, no_do_list(es, live, hn, i0, Bk.Quan.Q1{}, F.Name.do(), Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, tf2, Bk.Term.Lab{Pg.Program.name.unit()}}}, {==}, pu2))
    case Wa.Main.efq{_}:
      Empty.absurd(WaitOk<ds, es, N, Bk.Term.Efq{}, k>, no_do_efq(es, i0, Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, tf2, Bk.Term.Lab{Pg.Program.name.unit()}}}, pu2))
    case Wa.Main.session{_, +C, _, +ht, +hc, _, +ha}:
      +pu_c = {(%Equal.sym(Bk.Term, C, Ev.Term.inst(C, Pg.Program.bytes(i0)), MS.closed_any(C, Con{Pg.Program.bytes(i0), Nil{}}, 0n, hc)) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, tf2, Bk.Term.Lab{Pg.Program.name.unit()}}}}, _>; pu2) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, tf2, Bk.Term.Lab{Pg.Program.name.unit()}}}}, C>}
      WaitOk.next{f, tf, tf2, ek, ho, kn_tf, en_tf, lv_tf2,
        ask_tc(es, C, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, rq2, tf2,
          Wq5.ask.q1(es, typed, live, C, ht, hc, ha, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, F.Name.do(), rq2, tf2, Pg.Program.name.unit(), pu_c, {==}))}

def waits.step.nrm(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +N: List<&2, List<&2, Word(8n)>>, mn: Wa.Main<es>, +i0: List<&2, Word(8n)>, -k: Maybe<&2, Cd.Val>, +f: Cd.Val, +rq: Bk.Term, +tf: Bk.Term, +u2: Bk.Term,
  ek: {k == Some{f} : Maybe<&2, Cd.Val>}, ho: Tn.Of(ds, f, tf), kn_tf: {Nn.known(tf, N) == True{} : Bool},
  lv_u2: {Cl.Term.is_live(es, u2) == True{} : Bool}, pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Main.cod(es, mn), Pg.Program.bytes(i0))>,
  nd: NrmDo<u2, rq, tf>) -> WaitOk<ds, es, N, Main.cod(es, mn), k>:
  match nd:
    case NrmDo{+rq2, +tf2, +eu2_do, _, en_tf}:
      +lv_tf2 = RL.good.live(es, tf2, SE.good_k(es, u2, rq2, tf2, eu2_do, RL.live.good(es, u2, lv_u2)))
      +pu2_do = {(%eu2_do : TD.TypedD<es, Nil{}, _, Ev.Term.inst(Main.cod(es, mn), Pg.Program.bytes(i0))>; pu2) : TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, tf2, Bk.Term.Lab{Pg.Program.name.unit()}}}}, Ev.Term.inst(Main.cod(es, mn), Pg.Program.bytes(i0))>}
      waits.step.mn(ds, es, typed, live, N, mn, i0, k, f, tf, rq2, tf2, ek, ho, kn_tf, en_tf, lv_tf2, pu2_do)

def waits.step.do(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +N: List<&2, List<&2, Word(8n)>>, mn: Wa.Main<es>, +i0: List<&2, Word(8n)>, -k: Maybe<&2, Cd.Val>, +f: Cd.Val, +tf: Bk.Term, +u: Bk.Term, +u2: Bk.Term,
  ek: {k == Some{f} : Maybe<&2, Cd.Val>}, ho: Tn.Of(ds, f, tf), kn_u: {Nn.known(u, N) == True{} : Bool}, en_u: {QN.nrm(u2) == QN.nrm(u) : Bk.Term},
  lv_u2: {Cl.Term.is_live(es, u2) == True{} : Bool}, pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Main.cod(es, mn), Pg.Program.bytes(i0))>,
  +req1: List<&2, Word(8n)>, x: SE.IsDo<u, req1, tf>) -> WaitOk<ds, es, N, Main.cod(es, mn), k>:
  match x:
    case SE.IsDo{+rq, +eu_do, _}:
      waits.step.nrm(ds, es, typed, live, N, mn, i0, k, f, rq, tf, u2, ek, ho, known_k(N, u, rq, tf, eu_do, kn_u), lv_u2, pu2,
        nrm_do(u2, rq, tf, (%eu_do : {QN.nrm(u2) == QN.nrm(_) : Bk.Term}; en_u)))

def waits.step.rel(s: Maybe<&2, Sn.Session.Step>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +N: List<&2, List<&2, Word(8n)>>, mn: Wa.Main<es>, +i0: List<&2, Word(8n)>, -k: Maybe<&2, Cd.Val>, +req0: List<&2, Word(8n)>, +f: Cd.Val, +u: Bk.Term, +u2: Bk.Term,
  ek: {k == Some{f} : Maybe<&2, Cd.Val>}, kn_u: {Nn.known(u, N) == True{} : Bool}, en_u: {QN.nrm(u2) == QN.nrm(u) : Bk.Term},
  lv_u2: {Cl.Term.is_live(es, u2) == True{} : Bool}, pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Main.cod(es, mn), Pg.Program.bytes(i0))>,
  es_u: {Sn.Session.unstep(u) == s : Maybe<&2, Sn.Session.Step>}, rel: Rq.TurnRel(ds, Nu.Turn.ask{req0, f}, s)) -> WaitOk<ds, es, N, Main.cod(es, mn), k>:
  match s:
    case None{}:
      Empty.absurd(WaitOk<ds, es, N, Main.cod(es, mn), k>, rel)
    case Some{Sn.Session.Step.halt{_}}:
      Empty.absurd(WaitOk<ds, es, N, Main.cod(es, mn), k>, rel)
    case Some{Sn.Session.Step.do{+req1, +tf}}:
      (_, ho) = rel
      waits.step.do(ds, es, typed, live, N, mn, i0, k, f, tf, u, u2, ek, ho, kn_u, en_u, lv_u2, pu2, req1, SE.do.of(Pg.Program.unbytes(u), u, req1, tf, es_u))

def waits.step.ran(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +N: List<&2, List<&2, Word(8n)>>, mn: Wa.Main<es>, +i0: List<&2, Word(8n)>, +req0: List<&2, Word(8n)>, +f: Cd.Val, -k: Maybe<&2, Cd.Val>,
  +v0: Cd.Val, ek: {k == Some{f} : Maybe<&2, Cd.Val>}, e_ask: {Nu.Val.turn(v0) == Nu.Turn.ask{req0, f} : Nu.Turn},
  tr: TurnRan<ds, es, N, Main.cod(es, mn), i0, v0>) -> WaitOk<ds, es, N, Main.cod(es, mn), k>:
  match tr:
    case TurnRan{+u, +u2, hv, kn_u, en_u, lv_u2, pu2}:
      +rel = {(%e_ask : Rq.TurnRel(ds, _, Sn.Session.unstep(u)); Rq.ends(ds, v0, u, hv)) : Rq.TurnRel(ds, Nu.Turn.ask{req0, f}, Sn.Session.unstep(u))}
      waits.step.rel(Sn.Session.unstep(u), ds, es, typed, live, N, mn, i0, k, req0, f, u, u2, ek, kn_u, en_u, lv_u2, pu2, {==}, rel)

def waits.step(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +has: {Al.Book.has(es, Pg.Program.name.main()) == True{} : Bool}, +N: List<&2, List<&2, Word(8n)>>,
  +a: R.Agree(N, N, ds, es), +hmN: {Nn.has(N, Pg.Program.name.main()) == True{} : Bool}, +mn: Wa.Main<es>,
  +i0: List<&2, Word(8n)>, -k0: Maybe<&2, Cd.Val>, +n0: Nat, +req0: List<&2, Word(8n)>, +f: Cd.Val, -k: Maybe<&2, Cd.Val>,
  wk0: WaitOk<ds, es, N, Main.cod(es, mn), k0>, ek: {k == Some{f} : Maybe<&2, Cd.Val>}, td: TurnDone<ds, k0, i0, n0, req0, f>) -> WaitOk<ds, es, N, Main.cod(es, mn), k>:
  match td:
    case TurnDone{+v0, h0, e_ask}:
      waits.step.ran(ds, es, typed, live, N, mn, i0, req0, f, k, v0, ek, e_ask,
        run_turn(ds, es, typed, live, st, has, N, a, hmN, Main.q(es, mn), Main.cod(es, mn), Main.hm(es, mn), k0, wk0, i0, n0, v0, h0))

def waits.ok(js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +has: {Al.Book.has(es, Pg.Program.name.main()) == True{} : Bool}, +N: List<&2, List<&2, Word(8n)>>,
  +a: R.Agree(N, N, ds, es), +hmN: {Nn.has(N, Pg.Program.name.main()) == True{} : Bool}, +mn: Wa.Main<es>,
  -k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds)) -> WaitOk<ds, es, N, Main.cod(es, mn), k>:
  match js:
    case Nil{}:
      WaitOk.first{w}
    case Con{+i0, rest}:
      (+k0, +n0, +req0, +f, w0, e_turn, ek) = w
      waits.step(ds, es, typed, live, st, has, N, a, hmN, mn, i0, k0, n0, req0, f, k, waits.ok(rest, ds, es, typed, live, st, has, N, a, hmN, mn, k0, w0), ek,
        turn_done.of(Cd.State.run(n0, Nv.Book.code(ds), Nu.Turn.start(k0, ds, i0)), ds, k0, i0, n0, req0, f, {==}, e_turn))

# Main entry point for whole_ask.bend: any turn after Waits(js, k, ds) that ends at v has a typed u2 with Term.of(v) == nf(u2)
type TurnTyped<-es: List<&2, Bk.Def>, -X: Bk.Term, -i: List<&2, Word(8n)>, -v: Cd.Val> is Data:
  TurnTyped{u2: Bk.Term, pu: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(X, Pg.Program.bytes(i))>, nt: {Sp.Term.of(v) == By.nf(u2) : Bk.Term}}

def turn.of(+ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -N: List<&2, List<&2, Word(8n)>>, -X: Bk.Term, -i: List<&2, Word(8n)>, +v: Cd.Val,
  tr: TurnRan<ds, es, N, X, i, v>) -> TurnTyped<es, X, i, v>:
  match tr:
    case TurnRan{+u, +u2, hv, _, en, _, pu}:
      TurnTyped{u2, pu, Equal.trans(Bk.Term, Sp.Term.of(v), By.nf(u), By.nf(u2),
        Wn.ends.term(ds, v, u, hv), Equal.sym(Bk.Term, By.nf(u2), By.nf(u), Wf.nf.same(u2, u, en)))}

def turn.ran(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +has: {Al.Book.has(es, Pg.Program.name.main()) == True{} : Bool}, +N: List<&2, List<&2, Word(8n)>>,
  +a: R.Agree(N, N, ds, es), +hmN: {Nn.has(N, Pg.Program.name.main()) == True{} : Bool}, +mn: Wa.Main<es>,
  +js: List<&2, List<&2, Word(8n)>>, -k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val,
  h: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == Cd.Step.done{v} : Cd.Step}) -> TurnTyped<es, Main.cod(es, mn), i, v>:
  turn.of(ds, es, N, Main.cod(es, mn), i, v,
    run_turn(ds, es, typed, live, st, has, N, a, hmN, Main.q(es, mn), Main.cod(es, mn), Main.hm(es, mn), k,
      waits.ok(js, ds, es, typed, live, st, has, N, a, hmN, mn, k, w), i, n, v, h))
