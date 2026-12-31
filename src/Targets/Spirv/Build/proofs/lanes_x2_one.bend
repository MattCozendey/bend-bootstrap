# X2: the first module alone, from the start of a run to its end
# ==============================================================
#
# The machine that runs a program for many lanes on one lane does what the source says in Native (lanes_session.bend, Native.law here). A run in Native says what Flow says of the joined blocks (../../../../Compiler/Select/proofs/join_laws.bend).
# LAW ones: so whatever the driver does, that machine ends as Flow does, or by a limit when the driver has one (Rest.one of lanes_x2.bend); and when Flow gives a trace, one number of turns is enough for all drivers of a size.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Session/impl.bend as Se3
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/spec.bend as Sl
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/better.bend as Be
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/join_laws.bend as Jl
import ../../../../Compiler/Select/proofs/join_turns.bend as Jt
import ../../../../Compiler/Select/proofs/run_answers.bend as An
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/proofs/core.bend as Co
import ../../../../Compiler/proofs/memory.bend as Me
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/may.bend as May
import ../../Link/spec.bend as Ls
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/decode_prog.bend as Dp
import ../../Link/proofs/host_step.bend as Hs
import ../../Link/proofs/session.bend as Ss
import ../../proofs/layout_proof.bend as Lyt
import ../../proofs/modules.bend as Mo
import ../../tuning.bend as Tune
import ./lanes_boot.bend as Lb
import ./lanes_session.bend as Ses
import ./lanes_four.bend as R
import ./lanes_x2.bend as X

# The machine
# -----------

def is_on(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.on{_, _, _, _}:
      True{}
    case _:
      False{}

def end.stays(k: Nat, +o: Oc.Outcome, +most: U32) -> {Md.Steps(k, Md.Cfg.end{o}, most) == Md.Cfg.end{o} : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      end.stays(p, o, most)

def bad.stays(k: Nat, +most: U32) -> {Md.Steps(k, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      bad.stays(p, most)

def steps.add(a: Nat, +b: Nat, +c: Md.Cfg, +most: U32) -> {Md.Steps(Nat.add(a, b), c, most) == Md.Steps(b, Md.Steps(a, c, most), most) : Md.Cfg}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, b, Md.Step(c, most), most)

# what is fine later was fine before
def fine.back(+j: Nat, x: Md.Cfg, +most: U32, +z: X.Fixed, h: X.One.fine(Md.Steps(j, x, most), z)) -> X.One.fine(x, z):
  match x h:
    case Md.Cfg.on{_, _, _, _} _:
      Unit{}
    case Md.Cfg.end{+o} g:
      (%end.stays(j, o, most) : X.One.fine(_, z); g)
    case Md.Cfg.bad{} g:
      (%bad.stays(j, most) : X.One.fine(_, z); g)

def fine.on(c: Md.Cfg, +z: X.Fixed, h: {is_on(c) == True{} : Bool}) -> X.One.fine(c, z):
  match c h:
    case Md.Cfg.on{_, _, _, _} _:
      Unit{}
    case Md.Cfg.end{+o} g:
      K.ff(R.Good(X.Fixed.run(z), o), g)
    case Md.Cfg.bad{} g:
      K.ff(Empty, g)

# the machine from x ends well within b turns
def Stops(+z: X.Fixed, +b: Nat, +x: Md.Cfg) -> Data:
  Hp.Ex(Nat, k => Hp.Ex(Oc.Outcome, o => Gc.And(Gc.Le(k, b), Gc.And({Md.Steps(k, x, X.Fixed.most(z)) == Md.Cfg.end{o} : Md.Cfg}, R.Good(X.Fixed.run(z), o)))))

# or it takes more than f turns
def Runs(+z: X.Fixed, +f: Nat, +x: Md.Cfg) -> Data:
  Hp.Ex(Nat, k => Gc.And(Gc.Le(f, k), {is_on(Md.Steps(k, x, X.Fixed.most(z))) == True{} : Bool}))

def before(+f: Nat, +k: Nat, +le: Gc.Le(f, k), +x: Md.Cfg, +most: U32, +z: X.Fixed, h: X.One.fine(Md.Steps(k, x, most), z)) -> X.One.fine(Md.Steps(f, x, most), z):
  fine.back(Nat.sub(k, f), Md.Steps(f, x, most), most, z, (%steps.add(f, Nat.sub(k, f), x, most) : X.One.fine(_, z); (%Equal.sym(Nat, Nat.add(f, Nat.sub(k, f)), k, K.le.sub(f, k, le)) : X.One.fine(Md.Steps(_, x, most), z); h)))

def after(+f: Nat, +k: Nat, +le: Gc.Le(k, f), +x: Md.Cfg, +most: U32, +o: Oc.Outcome, +e: {Md.Steps(k, x, most) == Md.Cfg.end{o} : Md.Cfg}) -> {Md.Steps(f, x, most) == Md.Cfg.end{o} : Md.Cfg}:
  %K.le.sub(k, f, le) : {Md.Steps(_, x, most) == Md.Cfg.end{o} : Md.Cfg}
  %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k, Nat.sub(f, k)), x, most), Md.Steps(Nat.sub(f, k), Md.Steps(k, x, most), most), steps.add(k, Nat.sub(f, k), x, most)) : {_ == Md.Cfg.end{o} : Md.Cfg}
  %Equal.sym(Md.Cfg, Md.Steps(k, x, most), Md.Cfg.end{o}, e) : {Md.Steps(Nat.sub(f, k), _, most) == Md.Cfg.end{o} : Md.Cfg}
  end.stays(Nat.sub(f, k), o, most)

def le.total(a: Nat, b: Nat) -> Gc.Alt(Gc.Le(a, b), Gc.Le(b, a)):
  match a b:
    case 0n +c:
      Inl{K.le.of_zero(c)}
    case 1n++c 0n:
      Inr{K.le.of_zero(1n+c)}
    case 1n+p 1n+q:
      le.total(p, q)

def stops.fine.at(+z: X.Fixed, +x: Md.Cfg, +f: Nat, +k: Nat, +o: Oc.Outcome, +e: {Md.Steps(k, x, X.Fixed.most(z)) == Md.Cfg.end{o} : Md.Cfg}, +g: R.Good(X.Fixed.run(z), o), le: Gc.Alt(Gc.Le(f, k), Gc.Le(k, f))) -> X.One.fine(Md.Steps(f, x, X.Fixed.most(z)), z):
  match le:
    case Inl{+a}:
      before(f, k, a, x, X.Fixed.most(z), z, (%Equal.sym(Md.Cfg, Md.Steps(k, x, X.Fixed.most(z)), Md.Cfg.end{o}, e) : X.One.fine(_, z); g))
    case Inr{+b}:
      %Equal.sym(Md.Cfg, Md.Steps(f, x, X.Fixed.most(z)), Md.Cfg.end{o}, after(f, k, b, x, X.Fixed.most(z), o, e)) : X.One.fine(_, z)
      g

def stops.fine(+z: X.Fixed, +b: Nat, +x: Md.Cfg, +f: Nat, h: Stops(z, b, x)) -> X.One.fine(Md.Steps(f, x, X.Fixed.most(z)), z):
  match h:
    case Tuple{+k, Tuple{+o, Tuple{_, Tuple{+e, +g}}}}:
      stops.fine.at(z, x, f, k, o, e, g, le.total(f, k))

def runs.fine(+z: X.Fixed, +f: Nat, +x: Md.Cfg, h: Runs(z, f, x)) -> X.One.fine(Md.Steps(f, x, X.Fixed.most(z)), z):
  match h:
    case Tuple{+k, Tuple{+le, +e}}:
      before(f, k, le, x, X.Fixed.most(z), z, fine.on(Md.Steps(k, x, X.Fixed.most(z)), z, e))

def stops.stops(+z: X.Fixed, +b: Nat, +x: Md.Cfg, h: Stops(z, b, x)) -> X.One.stops(Some{b}, x, X.Fixed.most(z)):
  match h:
    case Tuple{+k, Tuple{+o, Tuple{+le, Tuple{+e, _}}}}:
      %Equal.sym(Md.Cfg, Md.Steps(b, x, X.Fixed.most(z)), Md.Cfg.end{o}, after(b, k, le, x, X.Fixed.most(z), o, e)) : {X.Cfg.is_end(_) == True{} : Bool}
      {==}

# What a run in Native says
# -------------------------

# the source of the joined program: its blocks as they are
def Src(+q: Fs.Prog) -> Rp.Source:
  Raw.Prog.sel(~Tune.layout(), q)

def Allowed(free: Bool, +oks: List<&2, Bool>) -> Data:
  match free:
    case True{}:
      Ic.AllTrue(oks)
    case False{}:
      Unit

def is_wrong(e: Nt.End) -> Bool:
  match e:
    case Nt.End.wrong{}:
      True{}
    case _:
      False{}

# an end in Native is not wrong; it has no steps left, or it is good for the driver
def Fair(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +e: Nt.End) -> Data:
  Gc.And({is_wrong(e) == False{} : Bool}, Gc.Alt({e == Nt.End.more{} : Nt.End}, R.Good(R.Run{q, i, rs, free}, Ls.End.outcome(e))))

def Low(+f: Nat, +q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +max: Nat, +oks: List<&2, Bool>) -> Nt.End:
  Nt.Program.run(f, Ses.Prog(Src(q)), i, rs, max, oks)

def said.wrong(e: Nt.End, h: {Sl.End.is_said(e) == True{} : Bool}) -> {is_wrong(e) == False{} : Bool}:
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.wrong{}:
      K.ff({True{} == False{} : Bool}, h)
    case Nt.End.more{}:
      {==}

def said.over(e: Nt.End, h: {Sl.End.is_said(e) == True{} : Bool}) -> {R.End.is_over(Sl.End.said(e)) == True{} : Bool}:
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.memory{}:
      h
    case Nt.End.wrong{}:
      h
    case Nt.End.more{}:
      h

def said.outcome(e: Nt.End) -> {Ls.End.outcome(Sl.End.said(e)) == Ls.End.outcome(e) : Oc.Outcome}:
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      {==}

# when the memory can be too small, the driver is not free
def Short(+free: Bool, +e: Nt.End) -> Type:
  @g: {e == Nt.End.memory{} : Nt.End} -> {free == False{} : Bool}

def fair.of(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: T.Bytes(), +rs: X.Bs(), safe: Fs.Safe(p, i, rs), +free: Bool, +e: Nt.End, short: Short(free, e), h: An.Says(Js.New(~Tune.limits(), p), rs, None{}, i, e)) -> Fair(Js.Prog.join(~Tune.limits(), p), i, rs, free, e):
  match h:
    case Inl{Tuple{+m, w}}:
      Empty.absurd(Fair(Js.Prog.join(~Tune.limits(), p), i, rs, free, e), Jt.never(~Tune.limits(), p, ok, i, rs, m, safe, w))
    case Inr{Inl{+g}}:
      %Equal.sym(Nt.End, e, Nt.End.more{}, g) : Fair(Js.Prog.join(~Tune.limits(), p), i, rs, free, _)
      Tuple{{==}, Inl{{==}}}
    case Inr{Inr{Inl{+g}}}:
      +n = {short(g) : {free == False{} : Bool}}
      %Equal.sym(Nt.End, e, Nt.End.memory{}, g) : Fair(Js.Prog.join(~Tune.limits(), p), i, rs, free, _)
      Tuple{{==}, Inr{Inr{Tuple{n, {==}}}}}
    case Inr{Inr{Inr{Tuple{+m, Tuple{+x, +s}}}}}:
      Tuple{said.wrong(e, s), Inr{Inl{Tuple{m, Tuple{Sl.End.said(e), Tuple{x, Tuple{said.over(e, s), said.outcome(e)}}}}}}}

def few(+pages: Word(64n)) -> Sl.Pages.fit(U32.to_nat(Sv.Spirv.most(pages))):
  %Equal.sym(Nat, U32.to_nat(Sv.Spirv.most(pages)), Ls.Pages(pages), Dp.most.to_nat(pages)) : Sl.Pages.fit(_)
  Mo.pages.fit(pages)

# LEMMA: each run in Native of the joined program is fair
def fair(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +f: Nat, +oks: List<&2, Bool>,
  short: Short(free, Low(f, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks))) -> Fair(X.Joined(n, ds, hs), i, rs, free, Low(f, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks)):
  fair.of(R.Prog(n, ds, hs), ok, i, rs, Pr.prog.safe(~Tune.limits(), n, ds, hs, hk, i, rs), free, Low(f, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks), short,
    Jl.joined(~Lyt.memory, ~Tune.limits(), R.Prog(n, ds, hs), ok, i, rs, f, U32.to_nat(Sv.Spirv.most(pages)), few(pages), oks))

# Enough steps
# ------------

# with f0 steps a run in Native comes to its end, whatever the memory grants
def Sure0(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +f0: Nat) -> Type:
  @+oks: List<&2, Bool> -> Allowed(free, oks) -> Gc.And({Rf.End.is_more(Low(f0, q, i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks)) == False{} : Bool}, Fair(q, i, rs, free, Low(f0, q, i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks)))

def trace.more(tr: Se3.Session.Trace) -> {Rf.End.is_more(Nu.Trace.end(tr)) == False{} : Bool}:
  match tr:
    case Se3.Session.Trace.halt{_, _}:
      {==}
    case Se3.Session.Trace.yield{_}:
      {==}

def is_memory(e: Nt.End) -> Bool:
  match e:
    case Nt.End.memory{}:
      True{}
    case _:
      False{}

def trace.memory(tr: Se3.Session.Trace) -> {is_memory(Nu.Trace.end(tr)) == False{} : Bool}:
  match tr:
    case Se3.Session.Trace.halt{_, _}:
      {==}
    case Se3.Session.Trace.yield{_}:
      {==}

def says.more(+e: Nt.End, +tr: Se3.Session.Trace, h: Co.Says(e, tr)) -> {Rf.End.is_more(e) == False{} : Bool}:
  match h:
    case Inl{a}:
      %Equal.sym(Nt.End, e, Nu.Trace.end(tr), a) : {Rf.End.is_more(_) == False{} : Bool}
      trace.more(tr)
    case Inr{b}:
      %Equal.sym(Nt.End, e, Nt.End.memory{}, b) : {Rf.End.is_more(_) == False{} : Bool}
      {==}

# the run of the low language in modules.bend, with the source of the joined blocks and the pages of the machine
def low.is(+p: Fs.Prog, +f: Nat, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +oks: List<&2, Bool>) -> {Low(f, Js.Prog.join(~Tune.limits(), p), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks) == Mo.Low(f, p, i, rs, pages, oks) : Nt.End}:
  %Equal.sym(Nat, U32.to_nat(Sv.Spirv.most(pages)), Ls.Pages(pages), Dp.most.to_nat(pages)) : {Low(f, Js.Prog.join(~Tune.limits(), p), i, rs, _, oks) == Mo.Low(f, p, i, rs, pages, oks) : Nt.End}
  %Be.source(~Tune.layout(), ~Tune.limits(), p) : {Low(f, Js.Prog.join(~Tune.limits(), p), i, rs, Ls.Pages(pages), oks) == Nt.Program.run(f, Rp.Source.program(~Tune.layout(), _), i, rs, Ls.Pages(pages), oks) : Nt.End}
  {==}

def Book(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Data:
  Gc.And(Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool})

# a driver with limits, when Flow gives a trace
def sure.limits.of(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +tr: Se3.Session.Trace,
  h: Mo.Runs(Sl.Prog.source(~Tune.layout(), ~Tune.limits(), R.Prog(n, ds, hs)), i, rs, tr)) -> Sigma<Nat, f0 => Sure0(X.Joined(n, ds, hs), i, rs, False{}, pages, f0)>:
  match h:
    case Tuple{+f0, g}:
      Tuple{f0, +oks => _ => Tuple{
        (%Equal.sym(Nt.End, Low(f0, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks), Mo.Low(f0, R.Prog(n, ds, hs), i, rs, pages, oks), low.is(R.Prog(n, ds, hs), f0, i, rs, pages, oks)) : {Rf.End.is_more(_) == False{} : Bool};
          says.more(Mo.Low(f0, R.Prog(n, ds, hs), i, rs, pages, oks), tr, g(pages)(oks))),
        fair(n, ds, hs, hk, ok, i, rs, False{}, pages, f0, oks, _ => {==})}}

def flow.back(+p: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +tr: Se3.Session.Trace, +m: Nat, +e: {Fs.Flow.run(m, Js.Prog.join(~Tune.limits(), p), i, rs) == Nu.Trace.end(tr) : Nt.End}, h: Jt.Back(~Tune.limits(), p, i, rs, m)) -> &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Nu.Trace.end(tr) : Nt.End}:
  match h:
    case Tuple{+k, g}:
      Tuple{k, Equal.trans(Nt.End, Fs.Flow.run(k, p, i, rs), Fs.Flow.run(m, Js.Prog.join(~Tune.limits(), p), i, rs), Nu.Trace.end(tr), g, e)}

def sure.limits(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +tr: Se3.Session.Trace,
  +m: Nat, +e: {Fs.Flow.run(m, X.Joined(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}) -> Sigma<Nat, f0 => Sure0(X.Joined(n, ds, hs), i, rs, False{}, pages, f0)>:
  sure.limits.of(n, ds, hs, hk, ok, i, rs, pages, tr, Mo.flow.low(R.Prog(n, ds, hs), ok, i, rs, tr, flow.back(R.Prog(n, ds, hs), i, rs, tr, m, e,
    Jt.back(~Tune.limits(), R.Prog(n, ds, hs), ok, i, rs, m, Pr.prog.safe(~Tune.limits(), n, ds, hs, hk, i, rs), (%Equal.sym(Nt.End, Fs.Flow.run(m, X.Joined(n, ds, hs), i, rs), Nu.Trace.end(tr), e) : {Rf.End.is_more(_) == False{} : Bool}; trace.more(tr))))))

# a driver that is free, with the memory that the law asks for
def sure.free.of(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +tr: Se3.Session.Trace,
  h: Mo.Enough(Sl.Prog.source(~Tune.layout(), ~Tune.limits(), R.Prog(n, ds, hs)), i, rs, pages, tr)) -> Sigma<Nat, f0 => Sure0(X.Joined(n, ds, hs), i, rs, True{}, pages, f0)>:
  match h:
    case Tuple{+f0, +g}:
      Tuple{f0, +oks => +al =>
        +e = {Equal.trans(Nt.End, Low(f0, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks), Low(f0, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), Nil{}), Nu.Trace.end(tr),
            Ss.program.run.all_true(f0, Ses.Prog(Src(X.Joined(n, ds, hs))), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks, al),
            Equal.trans(Nt.End, Low(f0, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), Nil{}), Mo.Low(f0, R.Prog(n, ds, hs), i, rs, pages, Nil{}), Nu.Trace.end(tr), low.is(R.Prog(n, ds, hs), f0, i, rs, pages, Nil{}), g))
          : {Low(f0, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks) == Nu.Trace.end(tr) : Nt.End}}
        Tuple{(%Equal.sym(Nt.End, Low(f0, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks), Nu.Trace.end(tr), e) : {Rf.End.is_more(_) == False{} : Bool}; trace.more(tr)),
          fair(n, ds, hs, hk, ok, i, rs, True{}, pages, f0, oks, m => K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, is_memory(Low(f0, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks)), False{},
            Equal.cong(Nt.End, Bool, x => is_memory(x), Nt.End.memory{}, Low(f0, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks), Equal.sym(Nt.End, Low(f0, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks), Nt.End.memory{}, m)),
            (%Equal.sym(Nt.End, Low(f0, X.Joined(n, ds, hs), i, rs, U32.to_nat(Sv.Spirv.most(pages)), oks), Nu.Trace.end(tr), e) : {is_memory(_) == False{} : Bool}; trace.memory(tr)))))}}
