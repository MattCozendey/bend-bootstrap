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
import ./whole_halt.bend as Wh
import ../../Prims/proofs/terms.bend as Te
import ../../Drive/proofs/terms.bend as Te2

# No Do in Efq or list mains
# --------------------------

def Lab.do() -> Bk.Term:
  Bk.Term.Lab{Sn.Session.name.do()}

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
      %e : {_ == Bk.Term.Efq{} : Bk.Term}
      et
    case MF.Run.step{+m, s, rest}:
      run_efq(ds, m, u, rest, inv_efq(ds, m, (%et : Th.Par<ds, _, m>; MP.Step.par(ds, t, m, s))))

def efq_tup(+ds: List<&2, Bk.Def>, +q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, x: RW.TupAt<ds, q, a, b, Bk.Term.Efq{}>) -> Empty:
  match x:
    case RW.TupAt{+A, +B, _, _, TD.ConvD{+m, pa, pb}}:
      {\{RC.RunSig: mA => mB => _ => _ => e => (%e : Is.efq(_); %Equal.sym(Bk.Term, m, Bk.Term.Efq{}, run_efq(ds, Bk.Term.Efq{}, m, pa, {==})) : Is.efq(_); Unit{}); \{}} : @x2: RC.RunSig<ds, q, A, B, m> -> Empty}(RC.run_sig(ds, Bk.Term.Sig{q, A, B}, m, pb, q, A, B, {==}))

def no_do_efq(+es: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q, a, b}, Ev.Term.inst(Bk.Term.Efq{}, Pg.Program.bytes(i))>) -> Empty:
  efq_tup(es, q, a, b, RW.tup_at(es, Bk.Term.Efq{}, q, a, b, RG.gen(es, Nil{}, Bk.Term.Tup{q, a, b}, Bk.Term.Efq{}, pu, Bk.Term.Efq{}, {==})))

def no_do_list.sig(S: Bk.Term, +es: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(es)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es),
  +q1: Bk.Quan, +j: List<&2, Word(8n)>, +r1: Bk.Term,
  pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, r1}, F.Type.bytes()>, c0: TD.ConvD<es, F.Type.bytes(), S>,
  hj: K.Yes(Sd.Name.is_eq(j, F.Name.do())), hn: K.Yes(F.NoDo.is_type(bk, S))) -> Empty:
  match S:
    case Bk.Term.Sig{q, +A, +B}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(Empty, hn)
        case Bk.Quan.Q1{}:
          {\{Wh.At1: _ => pl => _ => {\{Bk.Term.Enu: +ks => cA2 => hn2 => (+hd = {(%Np.name.eq(j, F.Name.do(), hj) : K.Yes(Th.Names.has(ks, _)); Wq5.has_lab(es, j, A, ks, pl, cA2)) : K.Yes(Th.Names.has(ks, F.Name.do()))}; K.ff(Empty, (%hd : K.Yes(Bool.not(_)); hn2))); \{Bk.Term.Var: _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Ref: _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Ann: _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Let: _ => _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Typ: _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Min: _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.All: _ => _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Lam: _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.App: _ => _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Sig: _ => _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Tup: _ => _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Prj: _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Lab: _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Mat: _ => _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Efq: cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Eql: _ => _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Rfl: cA2 => hn2 => K.ff(Empty, hn2); \{Bk.Term.Rwt: _ => _ => _ => cA2 => hn2 => K.ff(Empty, hn2); \{}}}}}}}}}}}}}}}}}}}} : @E2: Bk.Term -> @cA2: TD.ConvD<es, A, E2> -> @hn2: K.Yes(F.NoDo.enu(E2)) -> Empty}(Sw.Type.form(bk, A), SM.form(es, live, bk, sub, A), hn); \{}} : @x2: Wh.At1<es, q1, Bk.Term.Lab{j}, r1, A, B> -> Empty}(Wh.at1(es, q1, Bk.Term.Lab{j}, r1, F.Type.bytes(), A, B, pu, c0))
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

def no_do_list(+es: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(es)), hn: K.Yes(F.List.no_do(es)),
  +i: List<&2, Word(8n)>, +q1: Bk.Quan, +j: List<&2, Word(8n)>, +r1: Bk.Term,
  hj: K.Yes(Sd.Name.is_eq(j, F.Name.do())),
  pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, r1}, Ev.Term.inst(F.Type.bytes(), Pg.Program.bytes(i))>) -> Empty:
  +bk = Sw.Book.reach(256n, Sw.Term.refs(F.Type.bytes(), Nil{}), es, Nil{})
  +sub = SM.sub_reach(256n, Sw.Term.refs(F.Type.bytes(), Nil{}), es, Nil{}, Unit{})
  no_do_list.sig(Sw.Type.form(bk, F.Type.bytes()), es, live, bk, sub, q1, j, r1, pu, SM.form(es, live, bk, sub, F.Type.bytes()), hj, hn)

def runs_known(m: Nat, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +N: List<&2, List<&2, Word(8n)>>, +a: R.Agree(N, N, ds, es),
  +t: Bk.Term, -u: Bk.Term, +ht: K.Yes(Nn.known(t, N)), h: {Ev.Eval.run(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}) ->
  K.Yes(Nn.known(u, N)):
  match m:
    case 0n:
      +e = {Equal.cong(Maybe<Bk.Term>, Bk.Term, x => Wf.Mb.or(x, t), Some{t}, Some{u}, h) : {t == u : Bk.Term}}
      %e : K.Yes(Nn.known(_, N))
      ht
    case 1n++p:
      {\{None: hr2 => h2 => RW.run_none(p, ds, u, K.Yes(Nn.known(u, N)), h2); \{Some: v2 => hr2 => h2 => runs_known(p, ds, es, N, a, v2, u, hr2, h2); \{}}} : @r2: Maybe<Bk.Term> -> @hr2: K.Yes(R.one(r2, N)) -> @h2: {Ev.Eval.run(p, ds, r2) == Some{u} : Maybe<Bk.Term>} -> K.Yes(Nn.known(u, N))}(Ev.Eval.step(ds, t), R.step.in(t, N, ds, es, a, ht), h)

def runs_live(m: Nat, +es: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(es)),
  +t: Bk.Term, -u: Bk.Term, +hl: K.Yes(Cl.Term.is_live(es, t)), h: {Ev.Eval.run(m, es, Some{t}) == Some{u} : Maybe<Bk.Term>}) ->
  K.Yes(Cl.Term.is_live(es, u)):
  match m:
    case 0n:
      +e = {Equal.cong(Maybe<Bk.Term>, Bk.Term, x => Wf.Mb.or(x, t), Some{t}, Some{u}, h) : {t == u : Bk.Term}}
      %e : K.Yes(Cl.Term.is_live(es, _))
      hl
    case 1n++p:
      {\{None: kl2 => h2 => RW.run_none(p, es, u, K.Yes(Cl.Term.is_live(es, u)), h2); \{Some: +v2 => kl2 => h2 => runs_live(p, es, live, v2, u, kl2(v2, {==}), h2); \{}}} : @r2: Maybe<Bk.Term> -> @kl2: (@+v3: Bk.Term -> {r2 == Some{v3} : Maybe<Bk.Term>} -> K.Yes(Cl.Term.is_live(es, v3))) -> @h2: {Ev.Eval.run(p, es, r2) == Some{u} : Maybe<Bk.Term>} -> K.Yes(Cl.Term.is_live(es, u))}(Ev.Eval.step(es, t), v => e => RL.keeps_live()(es, live, t, v, hl, e), h)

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
      -t1: Bk.Term = Bk.Term.Tup{r, QN.nrm(u1), QN.nrm(u2)}
      +eq = {Equal.cong(Bk.Term, Bk.Quan, tup_q, t1, Bk.Term.Tup{q, a, b}, h) : {r == q : Bk.Quan}}
      +e1 = {Equal.cong(Bk.Term, Bk.Term, tup_a, t1, Bk.Term.Tup{q, a, b}, h) : {QN.nrm(u1) == a : Bk.Term}}
      +e2 = {Equal.cong(Bk.Term, Bk.Term, tup_b, t1, Bk.Term.Tup{q, a, b}, h) : {QN.nrm(u2) == b : Bk.Term}}
      NrmTup{u1, u2, (%eq : {u == Bk.Term.Tup{_, u1, u2} : Bk.Term}; {==}), e1, e2}
    case Bk.Term.Var{_}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Ref{_}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Ann{_, _}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Let{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Typ{_}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Min{_, _}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.All{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Lam{_, _}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.App{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Sig{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Prj{_}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Enu{_}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Lab{_}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Mat{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Efq{}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Eql{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Rfl{}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))
    case Bk.Term.Rwt{_, _, _}:
      K.ff(NrmTup<u, q, a, b>, (%h : {Wh.is_tup(QN.nrm(u)) == Wh.is_tup(_) : Bool}; {==}))

def nrm_lab(u: Bk.Term, +k: List<&2, Word(8n)>, h: {QN.nrm(u) == Bk.Term.Lab{k} : Bk.Term}) -> {u == Bk.Term.Lab{k} : Bk.Term}:
  match u:
    case Bk.Term.Lab{+j}:
      %h : {u == Bk.Term.Lab{lab_k(_)} : Bk.Term}
      {==}
    case Bk.Term.Var{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Ref{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Ann{_, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Let{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Typ{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Min{_, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.All{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Lam{_, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.App{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Sig{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Tup{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Prj{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Enu{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Mat{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Efq{}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Eql{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Rfl{}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))
    case Bk.Term.Rwt{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, (%h : {Wh.is_lab(QN.nrm(u)) == Wh.is_lab(_) : Bool}; {==}))

type NrmDo<-u2: Bk.Term, -rq: Bk.Term, -tf: Bk.Term> is Data:
  NrmDo{rq2: Bk.Term, tf2: Bk.Term, eu2: {u2 == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Sn.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, tf2, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, erq: {QN.nrm(rq2) == QN.nrm(rq) : Bk.Term}, etf: {QN.nrm(tf2) == QN.nrm(tf) : Bk.Term}}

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
    kn: K.Yes(Nn.known(tf, N)),
    en: {QN.nrm(tf2) == QN.nrm(tf) : Bk.Term},
    lv: K.Yes(Cl.Term.is_live(es, tf2)),
    pt: TD.TypedD<es, Nil{}, tf2, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), X}>
  }

# result of running one turn from a valid waiting continuation
type TurnRan<-ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -N: List<&2, List<&2, Word(8n)>>, -X: Bk.Term, -i: List<&2, Word(8n)>, -v: Cd.Val> is Data:
  TurnRan{
    u: Bk.Term, u2: Bk.Term,
    hv: Tn.Of(ds, v, u),
    kn: K.Yes(Nn.known(u, N)),
    en: {QN.nrm(u2) == QN.nrm(u) : Bk.Term},
    lv: K.Yes(Cl.Term.is_live(es, u2)),
    pu: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(X, Pg.Program.bytes(i))>
  }

def ran_pu(-es: List<&2, Bk.Def>, -t: Bk.Term, -u2: Bk.Term, -T: Bk.Term, r: RW.Ran<es, t, u2, T>) -> TD.TypedD<es, Nil{}, u2, T>:
  match r:
    case RW.Ran{_, pu}:
      pu

def run_turn(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: K.Yes(Cl.Book.is_live(es)),
  +st: B.Starts<es>, +has: K.Yes(Al.Book.has(es, Pg.Program.name.main())), +N: List<&2, List<&2, Word(8n)>>,
  +a: R.Agree(N, N, ds, es), +hmN: K.Yes(Sd.Names.has(N, Pg.Program.name.main())), +q: Bk.Quan, +X: Bk.Term,
  +hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, X)} : Maybe<Bk.Def>},
  -k: Maybe<&2, Cd.Val>, wk: WaitOk<ds, es, N, X, k>, +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val,
  h: {Te2.run.code(n, ds, k, i) == Cd.Step.done{v} : Cd.Step}) -> TurnRan<ds, es, N, X, i, v>:
  match wk:
    case WaitOk.first{ek}:
      +t3 = Pg.Program.bytes(i)
      +t2 = Sw.Main.at(q, i)
      +t1 = Pg.Program.start(i)
      {\{Tuple: +u => \{Tuple: \{Tuple: +m1 => +em => hv => (-t4 = Ev.Eval.steps(m1, es, t1); (+ks = K.and.i(Sd.Names.has(N, Pg.Program.name.main()), Nn.known(t3, N), hmN, R.bytes(i, N)); +kn2 = runs_known(m1, ds, es, N, a, t1, u, ks, em); +es_run = Equal.trans(Maybe<Bk.Term>, t4, Ev.Eval.steps(m1, ds, t1), Some{u}, Equal.sym(Maybe<Bk.Term>, Ev.Eval.steps(m1, ds, t1), t4, R.programs(m1, i, N, ds, es, a, hmN)), em); +lq = Ws.main.live.at(es, q, X, Ws.main.at(es, typed, q, X, hm)); {\{Wf.AtEnd: +u2 => +e2 => en2 => (+tl = SP.start_live(q, i, es, lq, RL.good.live(es, t1, RL.good.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, t3, es, has, SE.bytes_closed(i), SE.bytes_alive(i, es)))); +tt = Ws.start.at(es, q, X, i, Ws.main.at(es, typed, q, X, hm), Ws.bytes.typed(es, typed, live, st, i)); TurnRan{u, u2, hv, kn2, en2, runs_live(m1, es, live, t2, u2, tl, e2), ran_pu(es, t2, u2, Ev.Term.inst(X, t3), RW.ran(m1, es, typed, live, t2, u2, Ev.Term.inst(X, t3), tt, tl, e2))}); \{}} : @ae2: Wf.AtEnd<Ev.Eval.steps(m1, es, t2), u> -> TurnRan<ds, es, N, X, i, v>}(Wf.at.end(Ev.Eval.steps(m1, es, t2), u, (%QN.steps_same(m1, es, t1, t2, Equal.sym(Bk.Term, QN.nrm(t2), QN.nrm(t1), QN.apps(q, Bk.Term.Ref{Pg.Program.name.main()}, t3, lq))) : {QN.nM(Some{u}) == _ : Maybe<Bk.Term>}; %Equal.sym(Maybe<Bk.Term>, t4, Some{u}, es_run) : {QN.nM(Some{u}) == QN.nM(_) : Maybe<Bk.Term>}; {==}))))); \{}}; \{}}; \{}} : @sd2: Sigma<&2, &2, Bk.Term, u3 => Sigma<&2, &2, Tn.Gets(ds, t1, u3), _ => Tn.Of(ds, v, u3)>> -> TurnRan<ds, es, N, X, i, v>}(Tn.sound(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), t1, Tn.first(ds, i), n, v, Fn.run0(i, ds, n, Cd.Step.done{v}, {==}, (%ek : {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(_, ds, i)) == Cd.Step.done{v} : Cd.Step}; h))))
    case WaitOk.next{+f, +tf, +tf2, ek, ho, kn, en, lv, pt}:
      +t7 = Pg.Program.bytes(i)
      +t6 = Sn.Session.resume(tf2, i)
      +t5 = Sn.Session.resume(tf, i)
      {\{Tuple: +u4 => \{Tuple: \{Tuple: +m12 => +em2 => hv2 => (-t8 = Ev.Eval.steps(m12, es, t5); (+ks2 = K.and.i(Nn.known(tf, N), Nn.known(t7, N), kn, R.bytes(i, N)); +kn3 = runs_known(m12, ds, es, N, a, t5, u4, ks2, em2); +es_run2 = Equal.trans(Maybe<Bk.Term>, t8, Ev.Eval.steps(m12, ds, t5), Some{u4}, Equal.sym(Maybe<Bk.Term>, Ev.Eval.steps(m12, ds, t5), t8, R.runs(m12, Some{t5}, N, ds, es, a, ks2)), em2); +en_res = Equal.cong(Bk.Term, Bk.Term, s => Bk.Term.App{Bk.Quan.Q1{}, s, QN.nrm(t7)}, QN.nrm(tf), QN.nrm(tf2), Equal.sym(Bk.Term, QN.nrm(tf2), QN.nrm(tf), en)); +ae = Wf.at.end(Ev.Eval.steps(m12, es, t6), u4, (%QN.steps_same(m12, es, t5, t6, en_res) : {QN.nM(Some{u4}) == _ : Maybe<Bk.Term>}; %Equal.sym(Maybe<Bk.Term>, t8, Some{u4}, es_run2) : {QN.nM(Some{u4}) == QN.nM(_) : Maybe<Bk.Term>}; {==})); {\{Wf.AtEnd: +u22 => +e22 => en3 => (+tl2 = RL.good.live(es, Bk.Term.App{Bk.Quan.Q1{}, tf2, t7}, RL.good.app(Bk.Quan.Q1{}, tf2, t7, es, RL.live.good(es, tf2, lv), SE.bytes_closed(i), {\{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: SE.bytes_alive(i, es); \{Bk.Quan.Q2: SE.bytes_alive(i, es); \{}}}} : @q2: Bk.Quan -> K.Yes(Al.Quan.when(q2, Al.Term.alive(t7, es, Nil{})))}(Bk.Quan.Q1{}))); +tt2 = {TD.TypedD.app{Bk.Quan.Q1{}, tf2, t7, F.Type.bytes(), X, pt, Ws.bytes.typed(es, typed, live, st, i), {==}, {==}} : TD.TypedD<es, Nil{}, t6, Ev.Term.inst(X, t7)>}; TurnRan{u4, u22, hv2, kn3, en3, runs_live(m12, es, live, t6, u22, tl2, e22), ran_pu(es, t6, u22, Ev.Term.inst(X, t7), RW.ran(m12, es, typed, live, t6, u22, Ev.Term.inst(X, t7), tt2, tl2, e22))}); \{}} : @ae22: Wf.AtEnd<Ev.Eval.steps(m12, es, t6), u4> -> TurnRan<ds, es, N, X, i, v>}(ae))); \{}}; \{}}; \{}} : @sd22: Sigma<&2, &2, Bk.Term, u32 => Sigma<&2, &2, Tn.Gets(ds, t5, u32), _ => Tn.Of(ds, v, u32)>> -> TurnRan<ds, es, N, X, i, v>}(Tn.sound(ds, Nu.Turn.start(Some{f}, ds, i), t5, Ns.next.same(ds, f, tf, i, ho), n, v, (%ek : {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(_, ds, i)) == Cd.Step.done{v} : Cd.Step}; h)))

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

def waits.step.mn(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: K.Yes(Cl.Book.is_live(es)),
  +N: List<&2, List<&2, Word(8n)>>, mn: Wa.Main<es>, +i0: List<&2, Word(8n)>, -k: Maybe<&2, Cd.Val>, +f: Cd.Val, +tf: Bk.Term, +rq2: Bk.Term, +tf2: Bk.Term,
  ek: {k == Some{f} : Maybe<&2, Cd.Val>}, ho: Tn.Of(ds, f, tf), kn_tf: K.Yes(Nn.known(tf, N)), en_tf: {QN.nrm(tf2) == QN.nrm(tf) : Bk.Term},
  lv_tf2: K.Yes(Cl.Term.is_live(es, tf2)),
  pu2: TD.TypedD<es, Nil{}, Bk.Term.Tup{Bk.Quan.Q1{}, Lab.do(), Te.Tup.Tup(rq2, tf2)}, Ev.Term.inst(Main.cod(es, mn), Pg.Program.bytes(i0))>) ->
  WaitOk<ds, es, N, Main.cod(es, mn), k>:
  match mn:
    case Wa.Main.list{_, _, hn}:
      Empty.absurd(WaitOk<ds, es, N, F.Type.bytes(), k>, no_do_list(es, live, hn, i0, Bk.Quan.Q1{}, F.Name.do(), Te.Tup.Tup(rq2, tf2), {==}, pu2))
    case Wa.Main.efq{_}:
      Empty.absurd(WaitOk<ds, es, N, Bk.Term.Efq{}, k>, no_do_efq(es, i0, Bk.Quan.Q1{}, Lab.do(), Te.Tup.Tup(rq2, tf2), pu2))
    case Wa.Main.session{_, +C, _, +ht, +hc, _, +ha}:
      -t1: Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, Lab.do(), Te.Tup.Tup(rq2, tf2)}
      +pu_c = {(%Equal.sym(Bk.Term, C, Ev.Term.inst(C, Pg.Program.bytes(i0)), MS.closed_any(C, Con{Pg.Program.bytes(i0), Nil{}}, 0n, hc)) : TD.TypedD<es, Nil{}, t1, _>; pu2) : TD.TypedD<es, Nil{}, t1, C>}
      WaitOk.next{f, tf, tf2, ek, ho, kn_tf, en_tf, lv_tf2,
        {\{Wq5.AskQ1: _ => _ => _ => _ => pt => pt; \{}} : @x2: Wq5.AskQ1<es, C, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, rq2, tf2> -> TD.TypedD<es, Nil{}, tf2, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>}(Wq5.ask.q1(es, typed, live, C, ht, hc, ha, Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, F.Name.do(), rq2, tf2, Pg.Program.name.unit(), pu_c, {==}))}

def waits.ok(js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: K.Yes(Cl.Book.is_live(es)),
  +st: B.Starts<es>, +has: K.Yes(Al.Book.has(es, Pg.Program.name.main())), +N: List<&2, List<&2, Word(8n)>>,
  +a: R.Agree(N, N, ds, es), +hmN: K.Yes(Sd.Names.has(N, Pg.Program.name.main())), +mn: Wa.Main<es>,
  -k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds)) -> WaitOk<ds, es, N, Main.cod(es, mn), k>:
  match js:
    case Nil{}:
      WaitOk.first{w}
    case Con{+i0, rest}:
      (+k0, +n0, +req0, +f, w0, e_turn, ek) = w
      +t2 = Main.cod(es, mn)
      {\{TurnDone: +v0 => h0 => e_ask => {\{TurnRan: +u => +u2 => hv => kn_u => en_u => lv_u2 => pu2 => (+t4 = Sn.Session.unstep(u); (+rel = {(%e_ask : Rq.TurnRel(ds, _, t4); Rq.ends(ds, v0, u, hv)) : Rq.TurnRel(ds, Nu.Turn.ask{req0, f}, t4)}; {\{None: es_u2 => rel2 => Empty.absurd(WaitOk<ds, es, N, t2, k>, rel2); \{Some: \{Sn.Session.Step.halt: _ => es_u2 => rel2 => Empty.absurd(WaitOk<ds, es, N, t2, k>, rel2); \{Sn.Session.Step.do: +req1 => +tf => es_u2 => (-t3 = Bool.and(Nn.known(tf, N), True{}); (+t1: Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, QN.nrm(tf), Te.Lab.unit()}; \{Tuple: _ => ho => {\{SE.IsDo: +rq => +eu_do => _ => {\{NrmDo: +rq22 => +tf22 => +eu2_do => _ => en_tf => (-t5: Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, Lab.do(), Te.Tup.Tup(rq22, tf22)}; (+lv_tf2 = RL.good.live(es, tf22, (+g1 = {(%eu2_do : K.Yes(RL.Term.good(_, es)); RL.live.good(es, u2, lv_u2)) : K.Yes(RL.Term.good(t5, es))}; SE.good_a(tf22, Te.Lab.unit(), es, SE.good_b(Bk.Quan.Q1{}, rq22, Bk.Term.Tup{Bk.Quan.Q1{}, tf22, Te.Lab.unit()}, es, SE.good_b(Bk.Quan.Q1{}, Lab.do(), Te.Tup.Tup(rq22, tf22), es, g1))))); +pu2_do = {(%eu2_do : TD.TypedD<es, Nil{}, _, Ev.Term.inst(t2, Pg.Program.bytes(i0))>; pu2) : TD.TypedD<es, Nil{}, t5, Ev.Term.inst(t2, Pg.Program.bytes(i0))>}; waits.step.mn(ds, es, typed, live, N, mn, i0, k, f, tf, rq22, tf22, ek, ho, (+h1 = {(%eu_do : K.Yes(Nn.known(_, N)); kn_u) : K.Yes(Bool.and(True{}, Bool.and(Nn.known(rq, N), t3)))}; +h2 = K.and.r(Nn.known(rq, N), t3, K.and.r(True{}, Bool.and(Nn.known(rq, N), t3), h1)); K.and.l(Nn.known(tf, N), True{}, h2)), en_tf, lv_tf2, pu2_do))); \{}} : @nd2: NrmDo<u2, rq, tf> -> WaitOk<ds, es, N, t2, k>}({\{NrmTup: d2 => +r1 => e1 => hd => h12 => {\{NrmTup: +rq2 => +r22 => e2 => erq => h22 => {\{NrmTup: +tf2 => un2 => e3 => etf => eun => NrmDo{rq2, tf2, (%nrm_lab(un2, Pg.Program.name.unit(), eun) : {u2 == Bk.Term.Tup{Bk.Quan.Q1{}, Lab.do(), Bk.Term.Tup{Bk.Quan.Q1{}, rq2, Bk.Term.Tup{Bk.Quan.Q1{}, tf2, _}}} : Bk.Term}; %e3 : {u2 == Bk.Term.Tup{Bk.Quan.Q1{}, Lab.do(), Bk.Term.Tup{Bk.Quan.Q1{}, rq2, _}} : Bk.Term}; %e2 : {u2 == Bk.Term.Tup{Bk.Quan.Q1{}, Lab.do(), _} : Bk.Term}; %nrm_lab(d2, Sn.Session.name.do(), hd) : {u2 == Bk.Term.Tup{Bk.Quan.Q1{}, _, r1} : Bk.Term}; e1), erq, etf}; \{}} : @x32: NrmTup<r22, Bk.Quan.Q1{}, QN.nrm(tf), Te.Lab.unit()> -> NrmDo<u2, rq, tf>}(nrm_tup(r22, Bk.Quan.Q1{}, QN.nrm(tf), Te.Lab.unit(), h22)); \{}} : @x22: NrmTup<r1, Bk.Quan.Q1{}, QN.nrm(rq), t1> -> NrmDo<u2, rq, tf>}(nrm_tup(r1, Bk.Quan.Q1{}, QN.nrm(rq), t1, h12)); \{}} : @x12: NrmTup<u2, Bk.Quan.Q1{}, Lab.do(), Bk.Term.Tup{Bk.Quan.Q1{}, QN.nrm(rq), t1}> -> NrmDo<u2, rq, tf>}(nrm_tup(u2, Bk.Quan.Q1{}, Lab.do(), Bk.Term.Tup{Bk.Quan.Q1{}, QN.nrm(rq), t1}, (%eu_do : {QN.nrm(u2) == QN.nrm(_) : Bk.Term}; en_u)))); \{}} : @x2: SE.IsDo<u, req1, tf> -> WaitOk<ds, es, N, t2, k>}(SE.do.of(Pg.Program.unbytes(u), u, req1, tf, es_u2)); \{}})); \{}}}; \{}}} : @s2: Maybe<&2, Sn.Session.Step> -> @es_u2: {t4 == s2 : Maybe<&2, Sn.Session.Step>} -> @rel2: Rq.TurnRel(ds, Nu.Turn.ask{req0, f}, s2) -> WaitOk<ds, es, N, t2, k>}(t4, {==}, rel))); \{}} : @tr2: TurnRan<ds, es, N, t2, i0, v0> -> WaitOk<ds, es, N, t2, k>}(run_turn(ds, es, typed, live, st, has, N, a, hmN, Main.q(es, mn), t2, Main.hm(es, mn), k0, waits.ok(rest, ds, es, typed, live, st, has, N, a, hmN, mn, k0, w0), i0, n0, v0, h0)); \{}} : @td2: TurnDone<ds, k0, i0, n0, req0, f> -> WaitOk<ds, es, N, t2, k>}({\{Cd.Step.done: v => er2 => ea2 => TurnDone{v, er2, ea2}; \{Cd.Step.next: _ => er2 => ea2 => K.ff(TurnDone<ds, k0, i0, n0, req0, f>, (%ea2 : {is_ask(Nu.Turn.more{}) == is_ask(_) : Bool}; {==})); \{Cd.Step.stuck: er2 => ea2 => K.ff(TurnDone<ds, k0, i0, n0, req0, f>, (%ea2 : {is_ask(Nu.Turn.none{}) == is_ask(_) : Bool}; {==})); \{Cd.Step.wrong: er2 => ea2 => K.ff(TurnDone<ds, k0, i0, n0, req0, f>, (%ea2 : {is_ask(Nu.Turn.wrong{}) == is_ask(_) : Bool}; {==})); \{}}}}} : @r2: Cd.Step -> @er2: {Te2.run.code(n0, ds, k0, i0) == r2 : Cd.Step} -> @ea2: {Nu.Step.turn(r2) == Nu.Turn.ask{req0, f} : Nu.Turn} -> TurnDone<ds, k0, i0, n0, req0, f>}(Te2.run.code(n0, ds, k0, i0), {==}, e_turn))

# Main entry point for whole_ask.bend: any turn after Waits(js, k, ds) that ends at v has a typed u2 with Term.of(v) == nf(u2)
type TurnTyped<-es: List<&2, Bk.Def>, -X: Bk.Term, -i: List<&2, Word(8n)>, -v: Cd.Val> is Data:
  TurnTyped{u2: Bk.Term, pu: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(X, Pg.Program.bytes(i))>, nt: {Sp.Term.of(v) == By.nf(u2) : Bk.Term}}
