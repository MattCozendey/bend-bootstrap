import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ./par.bend as P

# Reduction under each term form
# ==============================
#
# A run of steps of one part of a term is a run of steps of the term.

def lift(~C: Data, ~F: C -> Bk.Term -> Bk.Term, ~step: @-ds: List<&2, Bk.Def> -> @+c: C -> @+a: Bk.Term -> @+b: Bk.Term -> Th.Par<ds, a, b> -> Th.Par<ds, F(c, a), F(c, b)>, -ds: List<&2, Bk.Def>, +c: C, -from: Bk.Term, -x2: Bk.Term, run: Th.Pars<ds, from, x2>, +x: Bk.Term, same: {x == from : Bk.Term}) -> Th.Pars<ds, F(c, x), F(c, x2)>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, F(c, x), F(c, _)>
      %same : Th.Pars<ds, F(c, x), F(c, _)>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{F(c, mid), step(ds, c, x, mid, (%Equal.sym(Bk.Term, x, from, same) : Th.Par<ds, _, mid>; s)), lift(~C, ~F, ~step, ds, c, mid, x2, rest, mid, {==})}

def ann_x(-ds: List<&2, Bk.Def>, +T: Bk.Term, -from: Bk.Term, -x2: Bk.Term, run: Th.Pars<ds, from, x2>, +x: Bk.Term, same: {x == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Ann{x, T}, Bk.Term.Ann{x2, T}>:
  lift(~Bk.Term, ~(t => a => Bk.Term.Ann{a, t}), ~(d => t => a => b => s => Th.Par.ann{a, b, t, t, s, P.refl(d, t), {==}, {==}}), ds, T, from, x2, run, x, same)

def ann_T(-ds: List<&2, Bk.Def>, +x: Bk.Term, -from: Bk.Term, -T2: Bk.Term, run: Th.Pars<ds, from, T2>, +T: Bk.Term, same: {T == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Ann{x, T}, Bk.Term.Ann{x, T2}>:
  lift(~Bk.Term, ~(t => a => Bk.Term.Ann{t, a}), ~(d => t => a => b => s => Th.Par.ann{t, t, a, b, P.refl(d, t), s, {==}, {==}}), ds, x, from, T2, run, T, same)

def let_v(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, -from: Bk.Term, -v2: Bk.Term, run: Th.Pars<ds, from, v2>, +v: Bk.Term, same: {v == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Let{q, v, f}, Bk.Term.Let{q, v2, f}>:
  lift(~K.P2(Bk.Quan, Bk.Term), ~(p => a => Bk.Term.Let{K.p2.fst(Bk.Quan, Bk.Term, p), a, K.p2.snd(Bk.Quan, Bk.Term, p)}), ~(d => p => a => b => s => Th.Par.lett{K.p2.fst(Bk.Quan, Bk.Term, p), a, b, K.p2.snd(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), s, P.refl(d, K.p2.snd(Bk.Quan, Bk.Term, p)), {==}, {==}}), ds, (q, f), from, v2, run, v, same)

def let_f(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, -from: Bk.Term, -f2: Bk.Term, run: Th.Pars<ds, from, f2>, +f: Bk.Term, same: {f == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Let{q, v, f}, Bk.Term.Let{q, v, f2}>:
  lift(~K.P2(Bk.Quan, Bk.Term), ~(p => a => Bk.Term.Let{K.p2.fst(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), a}), ~(d => p => a => b => s => Th.Par.lett{K.p2.fst(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), a, b, P.refl(d, K.p2.snd(Bk.Quan, Bk.Term, p)), s, {==}, {==}}), ds, (q, v), from, f2, run, f, same)

def typ_q(-ds: List<&2, Bk.Def>, -from: Bk.Term, -q2: Bk.Term, run: Th.Pars<ds, from, q2>, +q: Bk.Term, same: {q == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Typ{q}, Bk.Term.Typ{q2}>:
  lift(~Unit, ~(_ => a => Bk.Term.Typ{a}), ~(_ => _ => a => b => s => Th.Par.typ{a, b, s, {==}, {==}}), ds, Unit{}, from, q2, run, q, same)

def min_a(-ds: List<&2, Bk.Def>, +b: Bk.Term, -from: Bk.Term, -a2: Bk.Term, run: Th.Pars<ds, from, a2>, +a: Bk.Term, same: {a == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Min{a, b}, Bk.Term.Min{a2, b}>:
  lift(~Bk.Term, ~(t => a => Bk.Term.Min{a, t}), ~(d => t => a => b => s => Th.Par.min{a, b, t, t, s, P.refl(d, t), {==}, {==}}), ds, b, from, a2, run, a, same)

def min_b(-ds: List<&2, Bk.Def>, +a: Bk.Term, -from: Bk.Term, -b2: Bk.Term, run: Th.Pars<ds, from, b2>, +b: Bk.Term, same: {b == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Min{a, b}, Bk.Term.Min{a, b2}>:
  lift(~Bk.Term, ~(t => a => Bk.Term.Min{t, a}), ~(d => t => a => b => s => Th.Par.min{t, t, a, b, P.refl(d, t), s, {==}, {==}}), ds, a, from, b2, run, b, same)

def all_A(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +B: Bk.Term, -from: Bk.Term, -A2: Bk.Term, run: Th.Pars<ds, from, A2>, +A: Bk.Term, same: {A == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.All{q, A, B}, Bk.Term.All{q, A2, B}>:
  lift(~K.P2(Bk.Quan, Bk.Term), ~(p => a => Bk.Term.All{K.p2.fst(Bk.Quan, Bk.Term, p), a, K.p2.snd(Bk.Quan, Bk.Term, p)}), ~(d => p => a => b => s => Th.Par.all{K.p2.fst(Bk.Quan, Bk.Term, p), a, b, K.p2.snd(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), s, P.refl(d, K.p2.snd(Bk.Quan, Bk.Term, p)), {==}, {==}}), ds, (q, B), from, A2, run, A, same)

def all_B(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +A: Bk.Term, -from: Bk.Term, -B2: Bk.Term, run: Th.Pars<ds, from, B2>, +B: Bk.Term, same: {B == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.All{q, A, B}, Bk.Term.All{q, A, B2}>:
  lift(~K.P2(Bk.Quan, Bk.Term), ~(p => a => Bk.Term.All{K.p2.fst(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), a}), ~(d => p => a => b => s => Th.Par.all{K.p2.fst(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), a, b, P.refl(d, K.p2.snd(Bk.Quan, Bk.Term, p)), s, {==}, {==}}), ds, (q, A), from, B2, run, B, same)

def lam_f(-ds: List<&2, Bk.Def>, +q: Bk.Quan, -from: Bk.Term, -f2: Bk.Term, run: Th.Pars<ds, from, f2>, +f: Bk.Term, same: {f == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{q, f2}>:
  lift(~Bk.Quan, ~(q0 => a => Bk.Term.Lam{q0, a}), ~(_ => q0 => a => b => s => Th.Par.lam{q0, q0, a, b, s, P.lams_as_refl(q0), {==}, {==}}), ds, q, from, f2, run, f, same)

def app_f(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +x: Bk.Term, -from: Bk.Term, -f2: Bk.Term, run: Th.Pars<ds, from, f2>, +f: Bk.Term, same: {f == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x}>:
  lift(~K.P2(Bk.Quan, Bk.Term), ~(p => a => Bk.Term.App{K.p2.fst(Bk.Quan, Bk.Term, p), a, K.p2.snd(Bk.Quan, Bk.Term, p)}), ~(d => p => a => b => s => Th.Par.app{K.p2.fst(Bk.Quan, Bk.Term, p), a, b, K.p2.snd(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), s, P.refl(d, K.p2.snd(Bk.Quan, Bk.Term, p)), {==}, {==}}), ds, (q, x), from, f2, run, f, same)

def app_x(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, -from: Bk.Term, -x2: Bk.Term, run: Th.Pars<ds, from, x2>, +x: Bk.Term, same: {x == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, x2}>:
  lift(~K.P2(Bk.Quan, Bk.Term), ~(p => a => Bk.Term.App{K.p2.fst(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), a}), ~(d => p => a => b => s => Th.Par.app{K.p2.fst(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), a, b, P.refl(d, K.p2.snd(Bk.Quan, Bk.Term, p)), s, {==}, {==}}), ds, (q, f), from, x2, run, x, same)

def sig_A(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +B: Bk.Term, -from: Bk.Term, -A2: Bk.Term, run: Th.Pars<ds, from, A2>, +A: Bk.Term, same: {A == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Sig{q, A, B}, Bk.Term.Sig{q, A2, B}>:
  lift(~K.P2(Bk.Quan, Bk.Term), ~(p => a => Bk.Term.Sig{K.p2.fst(Bk.Quan, Bk.Term, p), a, K.p2.snd(Bk.Quan, Bk.Term, p)}), ~(d => p => a => b => s => Th.Par.sig{K.p2.fst(Bk.Quan, Bk.Term, p), a, b, K.p2.snd(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), s, P.refl(d, K.p2.snd(Bk.Quan, Bk.Term, p)), {==}, {==}}), ds, (q, B), from, A2, run, A, same)

def sig_B(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +A: Bk.Term, -from: Bk.Term, -B2: Bk.Term, run: Th.Pars<ds, from, B2>, +B: Bk.Term, same: {B == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Sig{q, A, B}, Bk.Term.Sig{q, A, B2}>:
  lift(~K.P2(Bk.Quan, Bk.Term), ~(p => a => Bk.Term.Sig{K.p2.fst(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), a}), ~(d => p => a => b => s => Th.Par.sig{K.p2.fst(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), a, b, P.refl(d, K.p2.snd(Bk.Quan, Bk.Term, p)), s, {==}, {==}}), ds, (q, A), from, B2, run, B, same)

def tup_a(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +b: Bk.Term, -from: Bk.Term, -a2: Bk.Term, run: Th.Pars<ds, from, a2>, +a: Bk.Term, same: {a == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b}>:
  lift(~K.P2(Bk.Quan, Bk.Term), ~(p => a => Bk.Term.Tup{K.p2.fst(Bk.Quan, Bk.Term, p), a, K.p2.snd(Bk.Quan, Bk.Term, p)}), ~(d => p => a => b => s => Th.Par.tup{K.p2.fst(Bk.Quan, Bk.Term, p), a, b, K.p2.snd(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), s, P.refl(d, K.p2.snd(Bk.Quan, Bk.Term, p)), {==}, {==}}), ds, (q, b), from, a2, run, a, same)

def tup_b(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, -from: Bk.Term, -b2: Bk.Term, run: Th.Pars<ds, from, b2>, +b: Bk.Term, same: {b == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a, b2}>:
  lift(~K.P2(Bk.Quan, Bk.Term), ~(p => a => Bk.Term.Tup{K.p2.fst(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), a}), ~(d => p => a => b => s => Th.Par.tup{K.p2.fst(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), K.p2.snd(Bk.Quan, Bk.Term, p), a, b, P.refl(d, K.p2.snd(Bk.Quan, Bk.Term, p)), s, {==}, {==}}), ds, (q, a), from, b2, run, b, same)

def prj_h(-ds: List<&2, Bk.Def>, -from: Bk.Term, -h2: Bk.Term, run: Th.Pars<ds, from, h2>, +h: Bk.Term, same: {h == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Prj{h}, Bk.Term.Prj{h2}>:
  lift(~Unit, ~(_ => a => Bk.Term.Prj{a}), ~(_ => _ => a => b => s => Th.Par.prj{a, b, s, {==}, {==}}), ds, Unit{}, from, h2, run, h, same)

def mat_h(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m: Bk.Term, -from: Bk.Term, -h2: Bk.Term, run: Th.Pars<ds, from, h2>, +h: Bk.Term, same: {h == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, h2, m}>:
  lift(~K.P2(List<&2, Word(8n)>, Bk.Term), ~(p => a => Bk.Term.Mat{K.p2.fst(List<&2, Word(8n)>, Bk.Term, p), a, K.p2.snd(List<&2, Word(8n)>, Bk.Term, p)}), ~(d => p => a => b => s => Th.Par.mat{K.p2.fst(List<&2, Word(8n)>, Bk.Term, p), a, b, K.p2.snd(List<&2, Word(8n)>, Bk.Term, p), K.p2.snd(List<&2, Word(8n)>, Bk.Term, p), s, P.refl(d, K.p2.snd(List<&2, Word(8n)>, Bk.Term, p)), {==}, {==}}), ds, (k, m), from, h2, run, h, same)

def mat_m(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, -from: Bk.Term, -m2: Bk.Term, run: Th.Pars<ds, from, m2>, +m: Bk.Term, same: {m == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, h, m2}>:
  lift(~K.P2(List<&2, Word(8n)>, Bk.Term), ~(p => a => Bk.Term.Mat{K.p2.fst(List<&2, Word(8n)>, Bk.Term, p), K.p2.snd(List<&2, Word(8n)>, Bk.Term, p), a}), ~(d => p => a => b => s => Th.Par.mat{K.p2.fst(List<&2, Word(8n)>, Bk.Term, p), K.p2.snd(List<&2, Word(8n)>, Bk.Term, p), K.p2.snd(List<&2, Word(8n)>, Bk.Term, p), a, b, P.refl(d, K.p2.snd(List<&2, Word(8n)>, Bk.Term, p)), s, {==}, {==}}), ds, (k, h), from, m2, run, m, same)

def eql_a(-ds: List<&2, Bk.Def>, +b: Bk.Term, +T: Bk.Term, -from: Bk.Term, -a2: Bk.Term, run: Th.Pars<ds, from, a2>, +a: Bk.Term, same: {a == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a2, b, T}>:
  lift(~K.P2(Bk.Term, Bk.Term), ~(p => a => Bk.Term.Eql{a, K.p2.fst(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p)}), ~(d => p => a => b => s => Th.Par.eql{a, b, K.p2.fst(Bk.Term, Bk.Term, p), K.p2.fst(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), s, P.refl(d, K.p2.fst(Bk.Term, Bk.Term, p)), P.refl(d, K.p2.snd(Bk.Term, Bk.Term, p)), {==}, {==}}), ds, (b, T), from, a2, run, a, same)

def eql_b(-ds: List<&2, Bk.Def>, +a: Bk.Term, +T: Bk.Term, -from: Bk.Term, -b2: Bk.Term, run: Th.Pars<ds, from, b2>, +b: Bk.Term, same: {b == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a, b2, T}>:
  lift(~K.P2(Bk.Term, Bk.Term), ~(p => a => Bk.Term.Eql{K.p2.fst(Bk.Term, Bk.Term, p), a, K.p2.snd(Bk.Term, Bk.Term, p)}), ~(d => p => a => b => s => Th.Par.eql{K.p2.fst(Bk.Term, Bk.Term, p), K.p2.fst(Bk.Term, Bk.Term, p), a, b, K.p2.snd(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), P.refl(d, K.p2.fst(Bk.Term, Bk.Term, p)), s, P.refl(d, K.p2.snd(Bk.Term, Bk.Term, p)), {==}, {==}}), ds, (a, T), from, b2, run, b, same)

def eql_T(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, -from: Bk.Term, -T2: Bk.Term, run: Th.Pars<ds, from, T2>, +T: Bk.Term, same: {T == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a, b, T2}>:
  lift(~K.P2(Bk.Term, Bk.Term), ~(p => a => Bk.Term.Eql{K.p2.fst(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), a}), ~(d => p => a => b => s => Th.Par.eql{K.p2.fst(Bk.Term, Bk.Term, p), K.p2.fst(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), a, b, P.refl(d, K.p2.fst(Bk.Term, Bk.Term, p)), P.refl(d, K.p2.snd(Bk.Term, Bk.Term, p)), s, {==}, {==}}), ds, (a, b), from, T2, run, T, same)

def rwt_e(-ds: List<&2, Bk.Def>, +P: Bk.Term, +f: Bk.Term, -from: Bk.Term, -e2: Bk.Term, run: Th.Pars<ds, from, e2>, +e: Bk.Term, same: {e == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{e2, P, f}>:
  lift(~K.P2(Bk.Term, Bk.Term), ~(p => a => Bk.Term.Rwt{a, K.p2.fst(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p)}), ~(d => p => a => b => s => Th.Par.rwt{a, b, K.p2.fst(Bk.Term, Bk.Term, p), K.p2.fst(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), s, P.refl(d, K.p2.fst(Bk.Term, Bk.Term, p)), P.refl(d, K.p2.snd(Bk.Term, Bk.Term, p)), {==}, {==}}), ds, (P, f), from, e2, run, e, same)

def rwt_P(-ds: List<&2, Bk.Def>, +e: Bk.Term, +f: Bk.Term, -from: Bk.Term, -P2: Bk.Term, run: Th.Pars<ds, from, P2>, +P: Bk.Term, same: {P == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{e, P2, f}>:
  lift(~K.P2(Bk.Term, Bk.Term), ~(p => a => Bk.Term.Rwt{K.p2.fst(Bk.Term, Bk.Term, p), a, K.p2.snd(Bk.Term, Bk.Term, p)}), ~(d => p => a => b => s => Th.Par.rwt{K.p2.fst(Bk.Term, Bk.Term, p), K.p2.fst(Bk.Term, Bk.Term, p), a, b, K.p2.snd(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), P.refl(d, K.p2.fst(Bk.Term, Bk.Term, p)), s, P.refl(d, K.p2.snd(Bk.Term, Bk.Term, p)), {==}, {==}}), ds, (e, f), from, P2, run, P, same)

def rwt_f(-ds: List<&2, Bk.Def>, +e: Bk.Term, +P: Bk.Term, -from: Bk.Term, -f2: Bk.Term, run: Th.Pars<ds, from, f2>, +f: Bk.Term, same: {f == from : Bk.Term}) -> Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{e, P, f2}>:
  lift(~K.P2(Bk.Term, Bk.Term), ~(p => a => Bk.Term.Rwt{K.p2.fst(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), a}), ~(d => p => a => b => s => Th.Par.rwt{K.p2.fst(Bk.Term, Bk.Term, p), K.p2.fst(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), K.p2.snd(Bk.Term, Bk.Term, p), a, b, P.refl(d, K.p2.fst(Bk.Term, Bk.Term, p)), P.refl(d, K.p2.snd(Bk.Term, Bk.Term, p)), s, {==}, {==}}), ds, (e, P), from, f2, run, f, same)
