# roles: real calls end in time
# =============================
#
# Ends.law says that a call that the run has itself ends in so many steps, with any cut that it has. FACT ends says it for a list of such calls. The law is
# used once: whether a call ends in time is a test, so when it fails somewhere there is one call and one cut where it fails.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../target.bend as T
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./talk_held.bend as Th
import ./role_fine.bend as Rf
import ./never.bend as Nv
import ./state.bend as Sa
import ./steps.bend as Sp
import ./main_row_spec.bend as Ms
import ./work_row_spec.bend as Ws
import ./work_chain.bend as Ch
import ./work_real.bend as Re
import ./work_lists.bend as Li
import ./work_pull.bend as Pu
import ./work_one.bend as On
import ./work_report.bend as Rp
import ./work_gives.bend as Gi
import ./queue_facts.bend as Qf
import ./queue_calls.bend as Qa
import ./queue_ends.bend as Qe
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/Native/proofs/same.bend as Sm
import ./call_spec.bend as C
import ./work_near.bend as Ne

# the call of the levels vs with the cut g does not end
def Runs(+bs: List<&2, Fl.Block>, +z: Nat, +g: Nt.Fn, +vs: Fl.Val) -> Data:
  {Sp.Step.is_next(Fl.State.run(z, bs, Ne.Start(bs, g, vs))) == True{} : Bool}

# with some cut of cs it does not
def Cut.fails(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +f: Nt.Fn, +vs: Fl.Val) -> Data:
  Hp.Ex(Nt.Fn, g => Gc.And(C.Cuts.has(cs, f, g, Fl.Val.length(vs)), Runs(bs, z, g, vs)))

def fails.later(+c: Cu.Cut, +rest: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +f: Nt.Fn, +vs: Fl.Val, x: Cut.fails(rest, bs, z, f, vs)) -> Cut.fails(Con{c, rest}, bs, z, f, vs):
  match c x:
    case Cu.Cut{_, _, _, Fl.Block{_, _, _, _}} Tuple{+g, Tuple{+has, +r}}: (g, (Inr{has}, r))

# all of them end, or one does not
def Cuts.all(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +f: Nt.Fn, +vs: Fl.Val) -> Data:
  Gc.Alt(Ne.Cuts.end(cs, bs, z, f, vs), Cut.fails(cs, bs, z, f, vs))

def Is(+h: Nt.Fn, +n: Nat, +f: Nt.Fn, +vs: Fl.Val) -> Bool:
  Nt.Fn.is_eq(h, f) && Nat.is_eq(Nat.sub(n, 1n), Fl.Val.length(vs))

def cuts.con(a: Bool, b: Bool, +h: Nt.Fn, +n: Nat, +m: U32, +u: Nt.Fn, +w: Fl.Way, +k: Nat, +c: Fl.Code, +rest: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +f: Nt.Fn, +vs: Fl.Val, +ea: {Is(h, n, f, vs) == a : Bool}, +eb: {Sp.Step.is_next(Fl.State.run(z, bs, Ne.Start(bs, u, vs))) == b : Bool}, r: Cuts.all(rest, bs, z, f, vs)) ->
  Cuts.all(Con{Cu.Cut{h, n, m, Fl.Block{u, w, k, c}}, rest}, bs, z, f, vs):
  match a b ea eb r:
    case _ _ _ _ Inr{+x}: Inr{fails.later(Cu.Cut{h, n, m, Fl.Block{u, w, k, c}}, rest, bs, z, f, vs, x)}
    case False{} _ +e1 _ Inl{y}: Inl{(Inl{e1}, y)}
    case True{} False{} _ +e2 Inl{y}: Inl{(Inr{e2}, y)}
    case True{} True{} +e1 +e2 Inl{_}: Inr{(u, (Inl{(Sm.fn.eq(h, f, K.and.l(Nt.Fn.is_eq(h, f), Nat.is_eq(Nat.sub(n, 1n), Fl.Val.length(vs)), e1)), ({==}, K.eq.nat(Nat.sub(n, 1n), Fl.Val.length(vs), K.and.r(Nt.Fn.is_eq(h, f), Nat.is_eq(Nat.sub(n, 1n), Fl.Val.length(vs)), e1))))}, e2))}

def cuts.all(cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +f: Nt.Fn, +vs: Fl.Val) -> Cuts.all(cs, bs, z, f, vs):
  match cs:
    case Nil{}: Inl{Unit{}}
    case Con{Cu.Cut{+h, +n, +m, Fl.Block{+u, +w, +k, +c}}, +rest}: cuts.con(Is(h, n, f, vs), Sp.Step.is_next(Fl.State.run(z, bs, Ne.Start(bs, u, vs))), h, n, m, u, w, k, c, rest, bs, z, f, vs, {==}, {==}, cuts.all(rest, bs, z, f, vs))

# A list of calls
# ---------------

def Offer.fails(o: Pa.Offer, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat) -> Data:
  match o:
    case Pa.Offer{+f, +vs, _}: Cut.fails(cs, bs, z, f, vs)

# a call that the run has itself does not end
def Fails(+run: Ro.Run, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat) -> Data:
  Hp.Ex(Pa.Offer, o => Gc.And(Li.Own(run, o), Offer.fails(o, cs, bs, z)))

def works.con(+run: Ro.Run, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +k: U32, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +rest: Li.Tab(), +own: Li.Own(run, Pa.Offer{f, vs, hs}), a: Cuts.all(cs, bs, z, f, vs), r: Gc.Alt(Ne.Works.end(rest, cs, bs, z), Fails(run, cs, bs, z))) -> Gc.Alt(Ne.Works.end(Con{Ro.Row{k, Pa.Offer{f, vs, hs}}, rest}, cs, bs, z), Fails(run, cs, bs, z)):
  match a r:
    case Inl{x} Inl{y}: Inl{(x, y)}
    case Inr{x} _: Inr{(Pa.Offer{f, vs, hs}, (own, x))}
    case Inl{_} Inr{y}: Inr{y}

def works(ws: Li.Tab(), +run: Ro.Run, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, h: Gi.Real(run, ws)) -> Gc.Alt(Ne.Works.end(ws, cs, bs, z), Fails(run, cs, bs, z)):
  match ws h:
    case Nil{} _: Inl{Unit{}}
    case Con{Ro.Row{+k, Pa.Offer{+f, +vs, +hs}}, +rest} Tuple{a, b}: works.con(run, cs, bs, z, k, f, vs, hs, rest, a, cuts.all(cs, bs, z, f, vs), works(rest, run, cs, bs, z, b))

# With the law
# ------------

# what the law says of one run: n steps are enough for each call that it has. The law has the number as a template, and no lemma can take it so
# (handover/helper-step-needs.txt, IV)
def Enough(~limits: Cfg.Limits, run: Ro.Run, +n: Nat) -> Type:
  match run:
    case Ro.Run{+q, _, +i, +rs}: @+u: Pa.Offer -> Nv.Real(q, i, rs, u) -> @+g: Nt.Fn -> Nv.Is.cut(q, g, u) -> {Sp.Step.is_next(Nv.Helper.at(~limits, q, g, u, n)) == False{} : Bool}

def fails.no(~limits: Cfg.Limits, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +n: Nat, en: Enough(~limits, Ro.Run{q, p, i, rs}, n), o: Pa.Offer, +own: Li.Own(Ro.Run{q, p, i, rs}, o), h: Offer.fails(o, Nv.Prog.cuts(q), Re.Bs(~limits, q), n)) -> Empty:
  match o own h:
    case Pa.Offer{+f, +vs, +hs} Tuple{+u, +s} Tuple{+g, Tuple{+has, +r}}:
      K.ft(Empty, Equal.trans(Bool, True{}, Sp.Step.is_next(Nv.Helper.at(~limits, q, g, Pa.Offer{f, vs, hs}, n)), False{}, Equal.sym(Bool, Sp.Step.is_next(Nv.Helper.at(~limits, q, g, Pa.Offer{f, vs, hs}, n)), True{}, r),
        en(Pa.Offer{f, vs, hs})(K.p2.fst(Nv.Real(q, i, rs, Pa.Offer{f, vs, hs}), Sa.Offer.same(u, Pa.Offer{f, vs, hs}), Re.stands.real(q, p, i, rs, u, Pa.Offer{f, vs, hs}, s)))(g)(has)))

def ends.if(~limits: Cfg.Limits, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +n: Nat, en: Enough(~limits, Ro.Run{q, p, i, rs}, n), +ws: Li.Tab(), h: Gc.Alt(Ne.Works.end(ws, Nv.Prog.cuts(q), Re.Bs(~limits, q), n), Fails(Ro.Run{q, p, i, rs}, Nv.Prog.cuts(q), Re.Bs(~limits, q), n))) -> Ne.Works.end(ws, Nv.Prog.cuts(q), Re.Bs(~limits, q), n):
  match h:
    case Inl{a}: a
    case Inr{Tuple{+o, Tuple{+own, x}}}: Empty.absurd(Ne.Works.end(ws, Nv.Prog.cuts(q), Re.Bs(~limits, q), n), fails.no(~limits, q, p, i, rs, n, en, o, own, x))

def known.parts(~limits: Cfg.Limits, +q: Fs.Prog, +r: Sa.Role, +ws: Li.Tab(), +n: Nat, pa: On.Parts(~limits, q, r), h: Ne.Works.end(ws, Nv.Prog.cuts(q), Re.Bs(~limits, q), n)) -> Ch.Known(Some{1n+n}, r, ws):
  match pa:
    case Tuple{+ec, +eb}:
      %Equal.sym(List<&2, Cu.Cut>, Sa.Role.cuts(r), Nv.Prog.cuts(q), ec) : Ne.Works.end(ws, _, Ch.Role.bs(r), n)
      %Equal.sym(List<&2, Fl.Block>, Ch.Role.bs(r), Re.Bs(~limits, q), eb) : Ne.Works.end(ws, Nv.Prog.cuts(q), _, n)
      h

# LAW: real calls of a helper end in n steps
def ends(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +n: Nat, en: Enough(~limits, run, n), +ws: Li.Tab(), +rl: Gi.Real(run, ws)) -> Ch.Known(Some{1n+n}, r, ws):
  match run of en rl:
    case Ro.Run{+q, +p, +i, +rs} Tuple{_, Tuple{+er, _}} en1 +rl1:
      known.parts(~limits, q, r, ws, n, On.role.parts(~memory, ~limits, q, src, max, r, er), ends.if(~limits, q, p, i, rs, n, en1, ws, works(ws, Ro.Run{q, p, i, rs}, Nv.Prog.cuts(q), Re.Bs(~limits, q), n, rl1)))

# In the memory of the WASM target
# --------------------------------

def Wasm.ends(+src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run), +n: Nat, en: Enough(~Tune.limits(), run, n), +ws: Li.Tab(), +rl: Gi.Real(run, ws)) -> Ch.Known(Some{1n+n}, r, ws):
  ends(~Tune.layout(), ~Tune.limits(), src, max, names, r, run, of, n, en, ws, rl)
