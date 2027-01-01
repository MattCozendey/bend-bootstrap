# The run of one lane, of the joined program
# ==========================================
#
# ./alone_run.bend for a program of Flow as one word, and with what Session says of a book: as ../../proofs/modules.bend for the other machines.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/nums.bend as Nu
import ../../Link/spec.bend as Ls
import ./lanes_boot_regs.bend as Lg
import ./alone_run.bend as Ar
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/join_laws.bend as Jl
import ../../../../Compiler/Select/proofs/join_turns.bend as Jt
import ../../../../Compiler/Select/proofs/better.bend as Be
import ../../../../Compiler/Select/proofs/run_answers.bend as An
import ../../../../Compiler/Select/proofs/run_proof.bend as Pf
import ../../../../Compiler/Select/proofs/spec.bend as Sp
import ../../../../Compiler/proofs/core.bend as Co
import ../../../../Compiler/proofs/memory.bend as Me
import ../../../../Compiler/proofs/answers.bend as Aw
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/Naive/turns.bend as Nv
import ../../tuning.bend as Tune
import ./lanes_program.bend as Pr
import ../../Link/spec.bend as Lk
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/session.bend as Lse
import ../../../../Compiler/Runtime/program.bend as Rp
import ./lanes_boot_zero.bend as Lz
import ../../proofs/modules.bend as Mo
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/lin.bend as Li

def In() -> Data:
  List<&2, Word(8n)>

def St(q: Fs.Prog) -> List<&2, Fl.Block>:
  match q:
    case Fs.Prog{st, _}:
      st

def Ps(q: Fs.Prog) -> List<&2, Fs.Part>:
  match q:
    case Fs.Prog{_, ps}:
      ps

def eta(q: Fs.Prog) -> {Fs.Prog{St(q), Ps(q)} == q : Fs.Prog}:
  match q:
    case Fs.Prog{_, _}:
      {==}

# the source of the linked program
def Src(+q: Fs.Prog) -> Rp.Source:
  Pr.Source(Tune.layout(), St(q), Ps(q))

def Low(+f: Nat, +q: Fs.Prog, +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: List<&2, Bool>) -> Nt.End:
  Ar.Run(f, St(q), Ps(q), i, rs, max, oks)

def Dist(+q: Fs.Prog) -> Data:
  Nu.DistinctKeys(Lk.Source.bodies(Src(q)))

def Ok(+q: Fs.Prog) -> Data:
  {Fs.Prog.is_ok(q) == True{} : Bool}

def good(+q: Fs.Prog, +ok: Ok(q), +d: Dist(q)) -> Ar.Good(St(q), Ps(q)):
  ((%Equal.sym(Fs.Prog, Fs.Prog{St(q), Ps(q)}, q, eta(q)) : Ok(_); ok), d)

# LEMMA: what the run says, Flow says
def says(+q: Fs.Prog, +ok: Ok(q), +d: Dist(q), +f: Nat, +i: In(), +rs: List<&2, In()>, +max: Nat, +fit: Sp.Pages.fit(max), +oks: List<&2, Bool>) -> An.Says(Fs.Prog.blocks(q), rs, None{}, i, Low(f, q, i, rs, max, oks)):
  %eta(q) : An.Says(Fs.Prog.blocks(_), rs, None{}, i, Low(f, q, i, rs, max, oks))
  Ar.says(f, St(q), Ps(q), i, rs, max, oks, good(q, ok, d), fit)

def Steps(+m: Nat, +q: Fs.Prog, +i: In(), +rs: List<&2, In()>) -> Nat:
  Ar.Steps(m, St(q), Ps(q), i, rs)

# LEMMA: what Flow says, the run says, when it has memory
def flow(+m: Nat, +q: Fs.Prog, +i: In(), +rs: List<&2, In()>, +ok: Ok(q), +d: Dist(q), +said: {Sp.End.is_said(Fs.Flow.run(m, q, i, rs)) == True{} : Bool}, +max: Nat, +fit: Sp.Pages.fit(max), +oks: List<&2, Bool>) -> Ar.Told(Low(Steps(m, q, i, rs), q, i, rs, max, oks), Fs.Flow.run(m, q, i, rs)):
  %eta(q) : Ar.Told(Low(Steps(m, q, i, rs), q, i, rs, max, oks), Fs.Flow.run(m, _, i, rs))
  Ar.flow(m, St(q), Ps(q), i, rs, good(q, ok, d), (%Equal.sym(Fs.Prog, Fs.Prog{St(q), Ps(q)}, q, eta(q)) : {Sp.End.is_said(Fs.Flow.run(m, _, i, rs)) == True{} : Bool}; said), max, fit, oks)

# LEMMA: it has memory
def enough(+m: Nat, +n: Nat, +q: Fs.Prog, +i: In(), +rs: List<&2, In()>, +ok: Ok(q), +d: Dist(q), +said: {Sp.End.is_said(Fs.Flow.run(m, q, i, rs)) == True{} : Bool}, +max: Nat, +fit: Sp.Pages.fit(max), +big: Ar.Big(Fs.Flow.words(m, q, i, rs), Fs.Prog.room(q, i, rs), max)) -> {Pf.is_memory(Low(n, q, i, rs, max, Nil{})) == False{} : Bool}:
  +e = {Equal.sym(Fs.Prog, Fs.Prog{St(q), Ps(q)}, q, eta(q)) : {q == Fs.Prog{St(q), Ps(q)} : Fs.Prog}}
  Ar.enough(m, n, St(q), Ps(q), i, rs, good(q, ok, d), (%e : {Sp.End.is_said(Fs.Flow.run(m, _, i, rs)) == True{} : Bool}; said), max, fit, (%e : Ar.Big(Fs.Flow.words(m, _, i, rs), Fs.Prog.room(_, i, rs), max); big))

# A trace
# -------

def said.at(+m: Nat, +q: Fs.Prog, +i: In(), +rs: List<&2, In()>, +tr: Sn.Session.Trace, +e: {Fs.Flow.run(m, q, i, rs) == Nv.Trace.end(tr) : Nt.End}) -> {Sp.End.is_said(Fs.Flow.run(m, q, i, rs)) == True{} : Bool}:
  %Equal.sym(Nt.End, Fs.Flow.run(m, q, i, rs), Nv.Trace.end(tr), e) : {Sp.End.is_said(_) == True{} : Bool}
  Co.said(tr)

def told(+e: Nt.End, +z: Nt.End, +tr: Sn.Session.Trace, +x: {z == Nv.Trace.end(tr) : Nt.End}, h: Ar.Told(e, z)) -> Co.Says(e, tr):
  match h:
    case Inl{a}:
      Co.says.of(e, tr, Inl{Equal.trans(Nt.End, Sp.End.said(e), z, Nv.Trace.end(tr), a, x)})
    case Inr{b}:
      Inr{b}

# LEMMA: a driver with limits, when Flow gives a trace
def limits(+m: Nat, +q: Fs.Prog, +i: In(), +rs: List<&2, In()>, +ok: Ok(q), +d: Dist(q), +tr: Sn.Session.Trace, +e: {Fs.Flow.run(m, q, i, rs) == Nv.Trace.end(tr) : Nt.End}, +max: Nat, +fit: Sp.Pages.fit(max), +oks: List<&2, Bool>) -> Co.Says(Low(Steps(m, q, i, rs), q, i, rs, max, oks), tr):
  told(Low(Steps(m, q, i, rs), q, i, rs, max, oks), Fs.Flow.run(m, q, i, rs), tr, e, flow(m, q, i, rs, ok, d, said.at(m, q, i, rs, tr, e), max, fit, oks))

def decide(+e: Nt.End, +tr: Sn.Session.Trace, h: Co.Says(e, tr), +no: {Pf.is_memory(e) == False{} : Bool}) -> {e == Nv.Trace.end(tr) : Nt.End}:
  match h:
    case Inl{a}:
      a
    case Inr{b}:
      K.ft({e == Nv.Trace.end(tr) : Nt.End}, (%b : {Pf.is_memory(_) == False{} : Bool}; no))

# the memory that the program p asks for is enough for the one of its joined blocks
def Ask(+p: Fs.Prog, +i: In(), +rs: List<&2, In()>, +k: Nat, +max: Nat) -> Data:
  Li.Le(Sp.Need.words(Fs.Flow.words(k, p, i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words()))

def joined(+p: Fs.Prog, +ok: Ok(p), +d: Dist(Js.Prog.join(~Tune.limits(), p)), +i: In(), +us: List<&2, In()>, +k: Nat, +tr: Sn.Session.Trace, +e: {Fs.Flow.run(k, p, i, us) == Nv.Trace.end(tr) : Nt.End}, +max: Nat, +fit: Sp.Pages.fit(max), +big: Ask(p, i, us, k, max), h: Jt.Says(~Tune.limits(), p, i, us, k)) ->
  Sigma<Nat, f => {Low(f, Js.Prog.join(~Tune.limits(), p), i, us, max, Nil{}) == Nv.Trace.end(tr) : Nt.End}>:
  (+b, (+x, +l)) = h
  +y = {Equal.trans(Nt.End, Fs.Flow.run(b, Js.Prog.join(~Tune.limits(), p), i, us), Fs.Flow.run(k, p, i, us), Nv.Trace.end(tr), x, e) : {Fs.Flow.run(b, Js.Prog.join(~Tune.limits(), p), i, us) == Nv.Trace.end(tr) : Nt.End}}
  +o = {Be.ok(~Tune.limits(), p, ok) : Ok(Js.Prog.join(~Tune.limits(), p))}
  (Steps(b, Js.Prog.join(~Tune.limits(), p), i, us), decide(Low(Steps(b, Js.Prog.join(~Tune.limits(), p), i, us), Js.Prog.join(~Tune.limits(), p), i, us, max, Nil{}), tr, limits(b, Js.Prog.join(~Tune.limits(), p), i, us, o, d, tr, y, max, fit, Nil{}),
    enough(b, Steps(b, Js.Prog.join(~Tune.limits(), p), i, us), Js.Prog.join(~Tune.limits(), p), i, us, o, d, said.at(b, Js.Prog.join(~Tune.limits(), p), i, us, tr, y), max, fit,
      Jl.need(Fs.Flow.words(b, Js.Prog.join(~Tune.limits(), p), i, us), Fs.Flow.words(k, p, i, us), Fs.Prog.room(Js.Prog.join(~Tune.limits(), p), i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000), Nat.mul(max, Nt.Page.words()), l, Be.room(~Tune.limits(), p, i, us),
        Me.le.to(Sp.Need.words(Fs.Flow.words(k, p, i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words()), big)))))

# the answers that are not used
def used(+f: Nat, +q: Fs.Prog, +i: In(), +rs: List<&2, In()>, +max: Nat, +tr: Sn.Session.Trace, h: {Low(f, q, i, Aw.used(rs, Aw.reqs(tr)), max, Nil{}) == Nv.Trace.end(tr) : Nt.End}) -> {Low(f, q, i, rs, max, Nil{}) == Nv.Trace.end(tr) : Nt.End}:
  Aw.same.if(Nat.is_le(Rt.Start.pages(~Tune.layout()), max), rs, Nt.Program.turn(f, Ar.Prog(St(q), Ps(q)), i, Ar.State(max, Nil{})), f, Ar.Prog(St(q), Ps(q)), tr, h)

def Enough(+q: Fs.Prog, +i: In(), +rs: List<&2, In()>, +m: Word(Nms.n64()), +tr: Sn.Session.Trace) -> Type:
  Sigma<Nat, f => {Low(f, q, i, rs, Ls.Pages(m), Nil{}) == Nv.Trace.end(tr) : Nt.End}>

def enough.used(+q: Fs.Prog, +i: In(), +rs: List<&2, In()>, +m: Word(Nms.n64()), +tr: Sn.Session.Trace, h: Enough(q, i, Aw.used(rs, Aw.reqs(tr)), m, tr)) -> Enough(q, i, rs, m, tr):
  (+f, e) = h
  (f, used(f, q, i, rs, Ls.Pages(m), tr, e))

def Want(+ds: List<&2, Bk.Def>, +i: In(), +rs: List<&2, In()>, +ns: List<&2, Nat>, +m: Word(Nms.n64())) -> Data:
  Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs))), Nms.n16777216()), Nat.mul(Nms.n65536(), Ls.Pages(m)))

def free.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: Ok(Bp.Book.prog(~Tune.limits(), n, ds, hs)), +d: Dist(Js.Prog.join(~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs))), +i: In(), +rs: List<&2, In()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +m: Word(Nms.n64()),
  +g: {Sn.Session.gives.of(Some{ds}, ns, i, Aw.used(rs, Aw.reqs(tr))) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, +l: Nat, +e: {Sn.Session.largest.of(Some{ds}, ns, i, Aw.used(rs, Aw.reqs(tr))) == l : Nat}, hi: Aw.Few(Con{i, Aw.used(rs, Aw.reqs(tr))}, l),
  big: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(Pg.Form.size.defs(ds), l)), Nms.n16777216()), Nat.mul(Nms.n65536(), Ls.Pages(m))), h: &k: Nat -> {Fs.Flow.run(k, Bp.Book.prog(~Tune.limits(), n, ds, hs), i, Aw.used(rs, Aw.reqs(tr))) == Nv.Trace.end(tr) : Nt.End}) -> Enough(Js.Prog.join(~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs)), i, rs, m, tr):
  (+k, +r) = h
  +p = {Bp.Book.prog(~Tune.limits(), n, ds, hs) : Fs.Prog}
  +us = {Aw.used(rs, Aw.reqs(tr)) : List<&2, In()>}
  +s = {said.at(k, p, i, us, tr, r) : {Sp.End.is_said(Fs.Flow.run(k, p, i, us)) == True{} : Bool}}
  enough.used(Js.Prog.join(~Tune.limits(), p), i, rs, m, tr, joined(p, ok, d, i, us, k, tr, r, Ls.Pages(m), Mo.pages.fit(m),
    Me.book.need(~Tune.limits(), n, ds, hs, hk, i, us, ns, tr, g, l, e, hi, k, Ls.Pages(m), big, Bp.prog.words(~Tune.limits(), n, ds, hs, hk, i, us, k)), Jt.says(~Tune.limits(), p, ok, i, us, k, s)))

def free.used(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: Ok(Bp.Book.prog(~Tune.limits(), n, ds, hs)), +d: Dist(Js.Prog.join(~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs))), +i: In(), +rs: List<&2, In()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +m: Word(Nms.n64()),
  +big: Want(ds, i, rs, ns, m), u: Aw.Used(ds, ns, i, rs, Aw.used(rs, Aw.reqs(tr)), tr)) -> Enough(Js.Prog.join(~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs)), i, rs, m, tr):
  (+g, (+e, hi)) = u
  free.at(n, ds, hs, hk, ok, d, i, rs, ns, tr, m, g, Sn.Session.largest.of(Some{ds}, ns, i, rs), e, hi, big, Co.eval.flow(~Tune.limits(), n, ds, hs, hk, i, Aw.used(rs, Aw.reqs(tr)), ns, tr, g))

# LEMMA: a driver that is free, with the memory that the law asks for
def free(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: Ok(Bp.Book.prog(~Tune.limits(), n, ds, hs)), +d: Dist(Js.Prog.join(~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs))), +i: In(), +rs: List<&2, In()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +m: Word(Nms.n64()),
  +h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, +big: Want(ds, i, rs, ns, m)) -> Enough(Js.Prog.join(~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs)), i, rs, m, tr):
  free.used(n, ds, hs, hk, ok, d, i, rs, ns, tr, m, big, Aw.eval.used(ds, ns, i, rs, tr, h))

# Grows that are all given
# ------------------------

def all.if(b: Bool, +f: Nat, +p: Nt.Program, +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: List<&2, Bool>, +al: Ic.AllTrue(oks)) -> {Nt.Program.run.if(b, _ => Nt.Program.turns(rs, Nt.Program.turn(f, p, i, Ar.State(max, oks)), f, p)) == Nt.Program.run.if(b, _ => Nt.Program.turns(rs, Nt.Program.turn(f, p, i, Ar.State(max, Nil{})), f, p)) : Nt.End}:
  match b:
    case True{}:
      Lse.program.turns.all_true(rs, Nt.Program.turn(f, p, i, Ar.State(max, oks)), Nt.Program.turn(f, p, i, Ar.State(max, Nil{})), f, p, Lse.program.turn.all_true(f, p, i, Lz.Mem(), Lg.Regs(), Rt.Start.pages(~Tune.layout()), max, oks, al))
    case False{}:
      {==}

# LEMMA
def all(+f: Nat, +q: Fs.Prog, +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: List<&2, Bool>, +al: Ic.AllTrue(oks)) -> {Low(f, q, i, rs, max, oks) == Low(f, q, i, rs, max, Nil{}) : Nt.End}:
  all.if(Nat.is_le(Rt.Start.pages(~Tune.layout()), max), f, Ar.Prog(St(q), Ps(q)), i, rs, max, oks, al)
