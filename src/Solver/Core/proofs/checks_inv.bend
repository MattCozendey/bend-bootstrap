import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./solver_inv.bend as Inv
import ./checks_kept.bend as Kk
import ../../../Theory/proofs/run_type_fits.bend as Rf
import ./solver_every.bend as E

# A run that settles a question, or tells more of it
# ==================================================
#
# The work from a state of the question at the step s: before the run that serves the question, it is the next one to be
# paid, with fuel for it (A); after it, the question is settled, or the step is larger (B). The core that stays is
# linear, so this rides the facts of the work (Inv.all_on).

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

#
# Before the run that pays the price, it is the next one to be paid, with fuel for it (A); after it, what it told stays
# (B). The core that stays is linear, so this rides the facts of the work (Inv.all_on)

# ks: the names of the question q, s: the step that the run starts from
type Ctx is Data:
  Ctx{ks: Names(), q: D.Question, s: Nat}

def Phase.A(+ks: Names(), +open: Names(), +s: Nat, n: Nat, w: V.Work) -> Data:
  match w:
    case V.Work.run{t, V.Run{j, l}}:
      Sp.And<Sp.And<Go.Le(1n, n), Go.Le(l, n)>, Go.Starts<j, t, s, ks, open>>
    case V.Work.idle{_}:
      Empty

def Phase.B(+ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +s: Nat, w: V.Work) -> Data:
  match w:
    case V.Work.idle{t}:
      Go.After<ks, open, over, s, t>
    case V.Work.run{t, _}:
      Go.Kept(1n+s, ks, open, t)

def Pay.U(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, n: Nat, w: V.Work) -> Data:
  match c:
    case Ctx{+ks, +q, +s}:
      Sp.And<Sp.And<Sp.And<{qs == [q] : List<&2, D.Question>}, Go.Asks(q, names, ks)>, Kk.Is(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i))))>, Either<&2, &2, Phase.A(ks, Sl.Instance.open(i), s, n, w), Phase.B(ks, Sl.Instance.open(i), over, s, w)>>

def Pay.F(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, y: V.Worked) -> Data:
  match c:
    case Ctx{+ks, _, +s}:
      Go.After<ks, Sl.Instance.open(i), over, s, Go.Worked.t(y)>

def works_b(w: V.Work, -ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, -s: Nat, h: Go.Works(1n+s, ks, open, w)) -> Phase.B(ks, open, over, s, w):
  match w:
    case V.Work.idle{_}:
      Go.After.more{h}
    case V.Work.run{_, _}:
      h

def Both(+ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +s: Nat, m: Nat, w: V.Work) -> Data:
  Either<&2, &2, Phase.A(ks, open, s, m, w), Phase.B(ks, open, over, s, w)>

# the work after a run that told a
def after_u(+u: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +again: Bool, +ks: Names(), +ea: Go.Asks(q, names, ks), +s: Nat, -m: Nat, a: Go.After<ks, Sl.Instance.open(i), over, s, u>) ->
  Both(ks, Sl.Instance.open(i), over, s, m, Go.Wo(u, i, names, over, q, again)):
  match a:
    case Go.After.done{+h}:
      %Equal.sym(V.Work, Go.Wo(u, i, names, over, q, again), V.Work.idle{u}, Go.settled_idle(u, i, names, over, q, again, ks, ea, h)) : Both(ks, Sl.Instance.open(i), over, s, m, _)
      Inr{Go.After.done{h}}
    case Go.After.more{h}:
      Inr{works_b(Go.Wo(u, i, names, over, q, again), ks, Sl.Instance.open(i), over, s, Go.of_keep(u, i, names, over, q, again, 1n+s, ks, Sl.Instance.open(i), h))}

def or_not(a: Bool, b: Bool, ha: Kk.Is(a), h: Kk.Is(Bool.or(Bool.not(a), b))) -> Kk.Is(b):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff(Kk.Is(False{}), h)
    case False{} _:
      K.ff(Kk.Is(b), ha)

# the job that the core that stays runs again asked for the names of the question, so they are covered
def kept_a(+ds: List<&2, Bk.Def>, j: V.Job, t: V.Tried, +u: V.Tried, +over: Nm.Trie<Bool>, +ks: Names(), +open: Names(), +s: Nat, hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(ds))), hy: {V.Job.stays(j) == True{} : Bool},
  f: Inv.Kept.Facts<ds, V.Job.again(j, t), t, u>, h: Go.Starts<j, t, s, ks, open>) -> Go.After<ks, open, over, s, u>:
  match j t f h:
    case V.Job{+asked, +p, +old, +step, +ch, +fit} V.Tried{+w, +x, +ps, +os, +fs, +rs, +g} Inv.Kept.Facts{+bs, _, el, hf, +ek, e} Go.Starts{+hs, +le, +ep, +hk, +hst}:
      +j2 = {V.Job{asked, p, V.Part.known(step, ps, os, p), step, ch, fit} : V.Job}
      +t2 = {V.Tried{w, x, ps, os, fs, rs, g} : V.Tried}
      +ea = Go.names_eq(asked, ks, or_not(V.Job.stays(V.Job{asked, p, old, step, ch, fit}), V.Names.same(asked, ks), hy, hst))
      +hc = {(%Equal.sym(List<&2, Bk.Def>, V.Kept.book(asked, x), D.Defs.keep(ds, asked), ek) : Kk.Cover(ks, _, V.Part.s(V.Part.known(step, ps, os, p)), ps, os);
        Kk.cover_of(ks, ds, asked, step, ps, os, p, hb, (%Equal.sym(Names(), asked, ks, ea) : Kk.Is(Th.Names.within(ks, _)); Rf.within_refl(ks)))) : Kk.Cover(ks, V.Kept.book(asked, x), V.Part.s(V.Part.known(step, ps, os, p)), ps, os)}
      %Equal.sym(V.Tried, u, V.Tried.kept.of(V.Kept.book(asked, x), bs, j2, t2), e) : Go.After<ks, open, over, s, _>
      Go.kept_ends(bs, j2, t2, s, ks, open, over, Go.Starts{hs, le, ep, hk, hst}, el, hf, hc)

def ran_a(+ds: List<&2, Bk.Def>, +j: V.Job, +t: V.Tried, +u: V.Tried, +over: Nm.Trie<Bool>, +ks: Names(), +open: Names(), +s: Nat, hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(ds))), ri: Inv.Ran.Is<ds, j, t, u>, h: Go.Starts<j, t, s, ks, open>) -> Go.After<ks, open, over, s, u>:
  match ri h:
    case Inv.Ran.fresh{e} h:
      %Equal.sym(V.Tried, u, V.Tried.run(j, t), e) : Go.After<ks, open, over, s, _>
      Go.job_ends(j, t, s, ks, open, over, h)
    case Inv.Ran.kept{hy, f} h:
      kept_a(ds, j, t, u, over, ks, open, s, hb, hy, f, h)

def ran_b(-ds: List<&2, Bk.Def>, +j: V.Job, +t: V.Tried, +u: V.Tried, +ks: Names(), +open: Names(), +s: Nat, h: Go.Kept(1n+s, ks, open, t), ri: Inv.Ran.Is<ds, j, t, u>) -> Go.Kept(1n+s, ks, open, u):
  match ri:
    case Inv.Ran.fresh{e}:
      %Equal.sym(V.Tried, u, V.Tried.run(j, t), e) : Go.Kept(1n+s, ks, open, _)
      Go.run_keep(j, t, 1n+s, ks, open, h)
    case Inv.Ran.kept{_, Inv.Kept.Facts{+bs, _, _, _, _, e}}:
      +j2 = V.Job.again(j, t)
      +ds2 = V.Kept.book(V.Job.asked(j2), V.Tried.x(t))
      %Equal.sym(V.Tried, u, V.Tried.kept.of(ds2, bs, j2, t), e) : Go.Kept(1n+s, ks, open, _)
      Go.kept_of_keep(ds2, bs, j2, t, 1n+s, ks, open, h)

def pay_ran(+u: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +again: Bool, +ks: Names(), +ea: Go.Asks(q, names, ks), +hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i)))), +s: Nat, +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat,
  x: Both(ks, Sl.Instance.open(i), over, s, 1n+m, V.Work.run{t, V.Run{j, l}}), ri: Inv.Ran.Is<Sp.Stay.book(i), j, t, u>) -> Both(ks, Sl.Instance.open(i), over, s, m, Go.Wo(u, i, names, over, q, again)):
  match x:
    case Inl{Sp.And{_, h}}:
      after_u(u, i, names, over, q, again, ks, ea, s, m, ran_a(Sp.Stay.book(i), j, t, u, over, ks, Sl.Instance.open(i), s, hb, ri, h))
    case Inr{h}:
      Inr{works_b(Go.Wo(u, i, names, over, q, again), ks, Sl.Instance.open(i), over, s, Go.of_keep(u, i, names, over, q, again, 1n+s, ks, Sl.Instance.open(i), ran_b(Sp.Stay.book(i), j, t, u, ks, Sl.Instance.open(i), s, h, ri)))}

def pay_step(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat, +u: V.Tried,
  hu: Pay.U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}), ri: Inv.Ran.Is<Sp.Stay.book(i), j, t, u>) -> Pay.U(c, i, names, over, qs, m, V.Work.of(u, i, names, over, qs, again)):
  match c hu:
    case Ctx{+ks, +q, +s} Sp.And{Sp.And{Sp.And{+eq, +ea}, +hb}, x}:
      Sp.And{Sp.And{Sp.And{eq, ea}, hb}, (%Equal.sym(List<&2, D.Question>, qs, [q], eq) : Both(ks, Sl.Instance.open(i), over, s, m, V.Work.of(u, i, names, over, _, again)); pay_ran(u, i, names, over, q, again, ks, ea, hb, s, m, t, j, l, x, ri))}

def pay_wait(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat,
  hu: Pay.U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, 1n+(1n+l)}})) -> Pay.U(c, i, names, over, qs, m, V.Work.run{t, V.Run{j, 1n+l}}):
  match c hu:
    case Ctx{+ks, +q, +s} Sp.And{e, Inl{Sp.And{Sp.And{_, +hl}, h}}}:
      Sp.And{e, Inl{Sp.And{Sp.And{K.le.trans(1n, 1n+l, m, K.le.of_zero(l), hl), hl}, h}}}
    case Ctx{+ks, +q, +s} Sp.And{e, Inr{h}}:
      Sp.And{e, Inr{h}}

def pay_idle(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, -n: Nat, -t: V.Tried, hu: Pay.U(c, i, names, over, qs, n, V.Work.idle{t})) -> Pay.F(c, i, names, over, qs, V.Worked{n, t}):
  match c hu:
    case Ctx{+ks, _, +s} Sp.And{_, Inl{no}}:
      Empty.absurd(Go.After<ks, Sl.Instance.open(i), over, s, t>, no)
    case Ctx{+ks, _, +s} Sp.And{_, Inr{a}}:
      a

def pay_out(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, +t: V.Tried, r: V.Run, hu: Pay.U(c, i, names, over, qs, 0n, V.Work.run{t, r})) -> Pay.F(c, i, names, over, qs, V.Worked{0n, V.Tried.wait(t, r)}):
  match c r hu:
    case Ctx{+ks, _, +s} V.Run{j, l} Sp.And{_, Inl{Sp.And{Sp.And{h1, _}, _}}}:
      K.ff(Go.After<ks, Sl.Instance.open(i), over, s, V.Tried.wait(t, V.Run{j, l})>, h1)
    case Ctx{+ks, _, +s} V.Run{+j, +l} Sp.And{_, Inr{h}}:
      Go.After.more{Go.wait_keep(t, V.Run{j, l}, 1n+s, ks, Sl.Instance.open(i), h)}

