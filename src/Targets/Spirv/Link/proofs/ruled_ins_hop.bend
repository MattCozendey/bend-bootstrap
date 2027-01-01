import Base
import ./valid.bend as Va
import ../../../../Shared/proofs/max.bend as Mx
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./step.bend as Sp
import ./contracts.bend as Ic
import ./rel.bend as Re
import ./frames.bend as Fr
import ./block.bend as Bl
import ./nums.bend as Ln
import ./ruled_host_step.bend as Hsq
import ./exp.bend as Ex
import ./ruled_exp.bend as Exq
import ./cells.bend as Ce
import ./grow.bend as Gw
import ./control.bend as Ct
import ./ruled_control.bend as Ctq
import ./session.bend as Ss
import ./ins_step.bend as Is
import ./ruled_ins_step.bend as Isq
import ./ruled_lead.bend as Ldq
import ./layout.bend as Ly
import ../../../../Shared/proofs/nums.bend as Nu
import ./exp_wits.bend as Ew
import ./ruled_exp_wits.bend as Ewq
import ./ins.bend as I
import ./ruled_ins.bend as Iq
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ../../../../Compiler/Native/proofs/checked_at.bend as Cat
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./ins_hop.bend as Own
import ./ruled_keep.bend as Kq

# Generated from ins_hop.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

# The premises of a run: those of the link without a rule; no cell is half moved; and the rule asks about the marks
def EnvOk(+nr: Ck.Rule, +ev: I.Env, +cl: Own.Cal, +m: Mm.Buffers, +d: Nat) -> Data:
  K.P2(Own.EnvOk(ev, cl, m, d), K.P2(Kq.Done(m), Iq.Ask(nr, I.Env.fs(ev))))

def eo.of(+nr: Ck.Rule, +ev: I.Env, +cl: Own.Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(nr, ev, cl, m, d)) -> Own.EnvOk(ev, cl, m, d):
  (a, _) = eo
  a

def eo.done(+nr: Ck.Rule, +ev: I.Env, +cl: Own.Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(nr, ev, cl, m, d)) -> Kq.Done(m):
  (_, (a, _)) = eo
  a

def eo.marks(+nr: Ck.Rule, +ev: I.Env, +cl: Own.Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(nr, ev, cl, m, d)) -> Iq.Ask(nr, I.Env.fs(ev)):
  (_, (_, a)) = eo
  a

def eo.same3(+nr: Ck.Rule, +ev: I.Env, +cl: Own.Cal, +m: Mm.Buffers, +m1: Mm.Buffers, +d: Nat, +s3: Kq.Same3(m, m1), eo: EnvOk(nr, ev, cl, m, d)) -> EnvOk(nr, ev, cl, m1, d):
  (a, (b, c)) = eo
  (Own.env_ok.same3(ev, cl, m, m1, d, Kq.code(m, m1, s3), a), (Kq.done(m, m1, s3, b), c))

# the run of the code c to the next function
def HopRun(+nr: Ck.Rule, +nf: Nat, +c: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +oks: List<&2, Bool>) -> Nt.Res:
  Hoc.run(nr, nf, c, vs, I.St.nt(st, ev, oks), I.Env.fs(ev))

# and with the words that the gotos go by
def TagRun(+nr: Ck.Rule, +nf: Nat, +c: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +oks: List<&2, Bool>) -> Nt.Res:
  Tg.run(nr, nf, c, vs, I.St.nt(st, ev, oks), I.Env.fs(ev))

def Step5R(+nr: Ck.Rule, +b: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +out: Cd.Out, +mc: I.Mch) -> Data:
  Isq.Step5(Iq.Host(nr), b, I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank, out,
    I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev))

def Before(+nr: Ck.Rule, +w: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Bool, bank => Sigma<&2, &2, List<&2, Nt.Wd>, vs => Sigma<&2, &2, U32, pc => Sigma<&2, &2, U32, kc => Sigma<&2, &2, Cd.Ref, re => Sigma<&2, &2, List<&2, Cd.Instr>, xs =>
    K.P2(Own.SI(ev, cl, bank, vs, st, m), K.P2(Bl.Block(Con{Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}, xs}, I.Env.n(ev), m, pc, kc),
      K.P2(Ctq.RefHolds(Iq.Host(nr), I.Env.two(ev), re, I.Env.n(ev), w, m, Fr.Fp(1n+Own.Cal.sp(cl), I.Env.top(ev), bank)), Aw.At(c, m, pc, U32.from_nat(Fr.Fp(1n+Own.Cal.sp(cl), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+Own.Cal.sp(cl), I.Env.top(ev), bank)), U32.from_nat(1n+Own.Cal.sp(cl)), I.Env.two(ev), 4294967295, gs, I.Env.xs(ev), I.Env.qs(ev)))))>>>>>>

def Lands.word(+nr: Ck.Rule, ws: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  match ws:
    case Con{+w, _}:
      Before(nr, w, ev, cl, st, m, gs, c)
    case Nil{}:
      Empty

def Lands.at(+nr: Ck.Rule, n: Nat, +ws: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  match n:
    case 0n:
      Lands.word(nr, ws, ev, cl, st, m, gs, c)
    case 1n+_:
      Own.There.fun(ws, ev, cl, st, m, gs, c)

def Lands(+nr: Ck.Rule, w: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      Lands.at(nr, n, ws, ev, cl, st, m, gs, c)
    case _:
      Empty

# whether the machine is at the depth 1, where a jump goes to the next function of a call
def Low.is(+cl: Own.Cal) -> Bool:
  U32.is_eq(U32.from_nat(1n+Own.Cal.sp(cl)), 1)

# The next function, and how the last turn of the hop goes to it: by a jump of the code, or by a goto of a word
type Hop is Data:
  Hop{how: Isq.How, f: Nt.Fn}

# the word that the run leaves before the words of the function (../../../../Compiler/Native/proofs/tagged_hop.bend)
def Hop.word(h: Hop) -> Nt.Wd:
  match h:
    case Hop{Isq.How.jump{_, _}, +f}:
      Nt.Wd.fun{f}
    case Hop{Isq.How.goto{+w, _}, +f}:
      Nt.Wd.flat{Con{w, Con{Nt.Wd.fun{f}, Nil{}}}, 0n}

def Hop.f(h: Hop) -> Nt.Fn:
  match h:
    case Hop{_, f}:
      f

def Hop.goto(ws: List<&2, Nt.Wd>) -> Maybe<&2, Hop>:
  match ws:
    case Con{+w, Con{Nt.Wd.fun{+f}, Nil{}}}:
      Some{Hop{Isq.How.goto{w, False{}}, f}}
    case _:
      None{}

def Hop.of(v: Nt.Wd) -> Maybe<&2, Hop>:
  match v:
    case Nt.Wd.fun{+f}:
      Some{Hop{Isq.How.jump{Cd.Word32.fn{f}, False{}}, f}}
    case Nt.Wd.flat{+ws, 0n}:
      Hop.goto(ws)
    case _:
      None{}

def hop.goto.is(ws: List<&2, Nt.Wd>, +h: Hop, e: {Hop.goto(ws) == Some{h} : Maybe<&2, Hop>}) -> {Hop.word(h) == Nt.Wd.flat{ws, 0n} : Nt.Wd}:
  match ws:
    case Nil{}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Nil{}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Nil{}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Nil{}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.ptr{+a1, +a2, +a3, +a4}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.ptr{a1, a2, a3, a4}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.ctor{+a1}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.ctor{a1}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.odd{+a1}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.odd{a1}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.lab{+a1}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.lab{a1}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.rfl{}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.rfl{}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.opq{}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.opq{}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.nil{}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.nil{}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.nat{+a1}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.nat{a1}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.word{+a1, +a2}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.word{a1, a2}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.u32{+a1}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.u32{a1}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.fun{+f}, Nil{}}}:
      %K.some.inj(Hop, Hop{Isq.How.goto{w, False{}}, f}, h, e) : {Hop.word(_) == Nt.Wd.flat{Con{w, Con{Nt.Wd.fun{f}, Nil{}}}, 0n} : Nt.Wd}
      {==}
    case Con{+w, Con{Nt.Wd.fun{+f}, Con{+y, +ys}}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.fun{f}, Con{y, ys}}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.exp{+a1}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.exp{a1}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.none{}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.none{}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.hdr{+a1, +a2}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.hdr{a1, a2}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.fwd{+a1}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.fwd{a1}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.adr{+a1}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.adr{a1}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.num{+a1}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.num{a1}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.arr{+a1, +a2, +a3, +a4}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.arr{a1, a2, a3, a4}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.flat{+a1, +a2}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.flat{a1, a2}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.slot{+a1, +a2}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.slot{a1, a2}, ys}}, 0n} : Nt.Wd}, h, e)
    case Con{+w, Con{Nt.Wd.raw{+a1}, +ys}}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{Con{w, Con{Nt.Wd.raw{a1}, ys}}, 0n} : Nt.Wd}, h, e)

def hop.is(v: Nt.Wd, +h: Hop, e: {Hop.of(v) == Some{h} : Maybe<&2, Hop>}) -> {Hop.word(h) == v : Nt.Wd}:
  match v:
    case Nt.Wd.ptr{+a1, +a2, +a3, +a4}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.ptr{a1, a2, a3, a4} : Nt.Wd}, h, e)
    case Nt.Wd.ctor{+a1}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.ctor{a1} : Nt.Wd}, h, e)
    case Nt.Wd.odd{+a1}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.odd{a1} : Nt.Wd}, h, e)
    case Nt.Wd.lab{+a1}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.lab{a1} : Nt.Wd}, h, e)
    case Nt.Wd.rfl{}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.rfl{} : Nt.Wd}, h, e)
    case Nt.Wd.opq{}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.opq{} : Nt.Wd}, h, e)
    case Nt.Wd.nil{}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.nil{} : Nt.Wd}, h, e)
    case Nt.Wd.nat{+a1}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.nat{a1} : Nt.Wd}, h, e)
    case Nt.Wd.word{+a1, +a2}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.word{a1, a2} : Nt.Wd}, h, e)
    case Nt.Wd.u32{+a1}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.u32{a1} : Nt.Wd}, h, e)
    case Nt.Wd.fun{+f}:
      %K.some.inj(Hop, Hop{Isq.How.jump{Cd.Word32.fn{f}, False{}}, f}, h, e) : {Hop.word(_) == Nt.Wd.fun{f} : Nt.Wd}
      {==}
    case Nt.Wd.exp{+a1}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.exp{a1} : Nt.Wd}, h, e)
    case Nt.Wd.none{}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.none{} : Nt.Wd}, h, e)
    case Nt.Wd.hdr{+a1, +a2}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.hdr{a1, a2} : Nt.Wd}, h, e)
    case Nt.Wd.fwd{+a1}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.fwd{a1} : Nt.Wd}, h, e)
    case Nt.Wd.adr{+a1}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.adr{a1} : Nt.Wd}, h, e)
    case Nt.Wd.num{+a1}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.num{a1} : Nt.Wd}, h, e)
    case Nt.Wd.arr{+a1, +a2, +a3, +a4}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.arr{a1, a2, a3, a4} : Nt.Wd}, h, e)
    case Nt.Wd.flat{+ws, 0n}:
      hop.goto.is(ws, h, e)
    case Nt.Wd.flat{+ws, 1n+(+q)}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.flat{ws, 1n+q} : Nt.Wd}, h, e)
    case Nt.Wd.slot{+a1, +a2}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.slot{a1, a2} : Nt.Wd}, h, e)
    case Nt.Wd.raw{+a1}:
      K.none.some(Hop, {Hop.word(h) == Nt.Wd.raw{a1} : Nt.Wd}, h, e)

# a jump of the code names the function f, and each hop tells by its operation if there are words
def Fits(how: Isq.How, +f: Nt.Fn, +us: List<&2, Nt.Wd>) -> Data:
  match how:
    case Isq.How.jump{+x, +some}:
      K.P2({x == Cd.Word32.fn{f} : Cd.Word32}, {some == Isq.How.any(us) : Bool})
    case Isq.How.goto{_, +some}:
      {some == Isq.How.any(us) : Bool}

# the last of the k steps from c is this hop
def Jumped(+nr: Ck.Rule, +how: Isq.How, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, -c: Md.Cfg, +k: Nat) -> Data:
  K.P2(Fits(how, f, us), Sigma<&2, &2, Bool, bank => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs => Isq.Before(Iq.Host(nr), how, I.Env.n(ev), I.Env.two(ev), I.Env.top(ev), Fr.Depth(Own.Cal.saved(cl)), bank, c, k, 4294967295, Sp.Streams{gs, I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev))>>)

def There.hop(+nr: Ck.Rule, x: Maybe<&2, Hop>, +us: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg) -> Data:
  match x:
    case Some{Hop{+how, +f}}:
      K.P2(Jumped(nr, Isq.How.with(how, Isq.How.any(us)), f, us, ev, cl, c, k), Own.Comes(f, us, ev, cl, st, m, gs, Sure.Last(Iq.Host(nr), Low.is(cl), k, c, I.Env.most(ev))))
    case None{}:
      Empty

def There.fun(+nr: Ck.Rule, ws: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg) -> Data:
  match ws:
    case Con{+v, +us}:
      There.hop(nr, Hop.of(v), us, ev, cl, st, m, gs, k, c)
    case Nil{}:
      Empty

def There.at(+nr: Ck.Rule, n: Nat, +ws: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg) -> Data:
  match n:
    case 0n:
      Lands.word(nr, ws, ev, cl, st, m, gs, Sure.Steps(Iq.Host(nr), k, c, I.Env.most(ev)))
    case 1n+_:
      There.fun(nr, ws, ev, cl, st, m, gs, k, c)

# where the machine is k steps behind c, when the run leaves the word w
def There(+nr: Ck.Rule, w: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg) -> Data:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      There.at(nr, n, ws, ev, cl, st, m, gs, k, c)
    case _:
      Empty

def spent.one(+p: Nat, +nf: Nat, +k: Nat, +e: {nf == 1n+p : Nat}, +h: L.Le(nf, Nat.add(k, p))) -> L.Le(1n, k):
  Li.le([k, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}], Li.E.k{1n}, Li.E.v{0n}, ((%e : L.Le(_, Nat.add(k, p)); h), Unit{}), {==})

# LEMMA: a hop behind k1 steps
def there.hop.add(+nr: Ck.Rule, x: Maybe<&2, Hop>, +us: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k1: Nat, +k2: Nat, +c: Md.Cfg, +hk: L.Le(1n, k2),
  h: There.hop(nr, x, us, ev, cl, st, m, gs, k2, Sure.Steps(Iq.Host(nr), k1, c, I.Env.most(ev)))) -> There.hop(nr, x, us, ev, cl, st, m, gs, Nat.add(k1, k2), c):
  match x:
    case Some{Hop{+how, +f}}:
      ((+ft, (+bank, (+g0, bf))), +cm) = h
      ((ft, (bank, (g0, Isq.before.add(Iq.Host(nr), Isq.How.with(how, Isq.How.any(us)), I.Env.n(ev), I.Env.two(ev), I.Env.top(ev), Fr.Depth(Own.Cal.saved(cl)), bank, c, k1, k2, 4294967295, Sp.Streams{g0, I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev), bf)))),
        (%Equal.sym(Md.Cfg, Sure.Last(Iq.Host(nr), Low.is(cl), Nat.add(k1, k2), c, I.Env.most(ev)), Sure.Last(Iq.Host(nr), Low.is(cl), k2, Sure.Steps(Iq.Host(nr), k1, c, I.Env.most(ev)), I.Env.most(ev)), Sure.last.add(Iq.Host(nr), Low.is(cl), k1, k2, c, I.Env.most(ev), hk)) :
          Own.Comes(f, us, ev, cl, st, m, gs, _); cm))
    case None{}:
      h

def there.add.at(n: Nat, +nr: Ck.Rule, ws: List<&2, Nt.Wd>, +nf: Nat, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k1: Nat, +k2: Nat, +c: Md.Cfg, hs: Own.Spent.at(n, nf, k2),
  h: There.at(nr, n, ws, ev, cl, st, m, gs, k2, Sure.Steps(Iq.Host(nr), k1, c, I.Env.most(ev)))) -> There.at(nr, n, ws, ev, cl, st, m, gs, Nat.add(k1, k2), c):
  match n ws:
    case 0n +ws0:
      %Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), Nat.add(k1, k2), c, I.Env.most(ev)), Sure.Steps(Iq.Host(nr), k2, Sure.Steps(Iq.Host(nr), k1, c, I.Env.most(ev)), I.Env.most(ev)), Hsq.steps.add(Iq.Host(nr), k1, k2, c, I.Env.most(ev))) :
        Lands.word(nr, ws0, ev, cl, st, m, gs, _)
      h
    case 1n+(+p) Con{+v, +us}:
      (+e, +h2) = hs
      there.hop.add(nr, Hop.of(v), us, ev, cl, st, m, gs, k1, k2, c, spent.one(p, nf, k2, e, h2), h)
    case 1n+(+p) Nil{}:
      h

def there.add(+nr: Ck.Rule, w: Nt.Wd, +nf: Nat, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k1: Nat, +k2: Nat, +c: Md.Cfg, hs: Own.Spent(w, nf, k2),
  h: There(nr, w, ev, cl, st, m, gs, k2, Sure.Steps(Iq.Host(nr), k1, c, I.Env.most(ev)))) -> There(nr, w, ev, cl, st, m, gs, Nat.add(k1, k2), c):
  match w:
    case Nt.Wd.flat{+ws, +n}:
      there.add.at(n, nr, ws, nf, ev, cl, st, m, gs, k1, k2, c, hs, h)
    case Nt.Wd.ptr{_, _, _, _}:
      h
    case Nt.Wd.ctor{_}:
      h
    case Nt.Wd.odd{_}:
      h
    case Nt.Wd.lab{_}:
      h
    case Nt.Wd.rfl{}:
      h
    case Nt.Wd.opq{}:
      h
    case Nt.Wd.nil{}:
      h
    case Nt.Wd.nat{_}:
      h
    case Nt.Wd.word{_, _}:
      h
    case Nt.Wd.u32{_}:
      h
    case Nt.Wd.fun{_}:
      h
    case Nt.Wd.exp{_}:
      h
    case Nt.Wd.none{}:
      h
    case Nt.Wd.hdr{_, _}:
      h
    case Nt.Wd.fwd{_}:
      h
    case Nt.Wd.adr{_}:
      h
    case Nt.Wd.num{_}:
      h
    case Nt.Wd.arr{_, _, _, _}:
      h
    case Nt.Wd.slot{_, _}:
      h
    case Nt.Wd.raw{_}:
      h

# LEMMA: deeper than that each step is one of the rule
def low.deep(+cl: Own.Cal, +d: Nat, +h: Li.Le(1n, Own.Cal.sp(cl)), +g: Li.Le(Nat.add(d, 1n+Own.Cal.sp(cl)), 15n)) -> {Low.is(cl) == False{} : Bool}:
  Sure.no.true(Low.is(cl), Iq.low.not(Own.Cal.sp(cl), h, K.le.trans(Own.Cal.sp(cl), Nat.add(d, 1n+Own.Cal.sp(cl)), 15n, K.le.trans(Own.Cal.sp(cl), 1n+Own.Cal.sp(cl), Nat.add(d, 1n+Own.Cal.sp(cl)), K.le.succ(Own.Cal.sp(cl), Own.Cal.sp(cl), K.le.refl(Own.Cal.sp(cl))), K.le.right(d, 1n+Own.Cal.sp(cl))), g)))

# the word of the run without the words of the gotos
def Bare(w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      Nt.Wd.flat{Tg.Plain.at(n, ws), n}
    case w0:
      w0

def bare.hop(h: Hop) -> {Tg.Plain.word(Hop.word(h)) == Nt.Wd.fun{Hop.f(h)} : Nt.Wd}:
  match h:
    case Hop{Isq.How.jump{_, _}, _}:
      {==}
    case Hop{Isq.How.goto{_, _}, _}:
      {==}

def deep.hop(+nr: Ck.Rule, x: Maybe<&2, Hop>, +v: Nt.Wd, +e: {Hop.of(v) == x : Maybe<&2, Hop>}, +us: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg, +lo: {Low.is(cl) == False{} : Bool},
  h: There.hop(nr, x, us, ev, cl, st, m, gs, k, c)) -> Own.There.fun(Con{Tg.Plain.word(v), us}, ev, cl, st, m, gs, Sure.Steps(Iq.Host(nr), k, c, I.Env.most(ev))):
  match x:
    case Some{Hop{+how, +f}}:
      (_, +cm) = h
      %hop.is(v, Hop{how, f}, e) : Own.There.fun(Con{Tg.Plain.word(_), us}, ev, cl, st, m, gs, Sure.Steps(Iq.Host(nr), k, c, I.Env.most(ev)))
      %Equal.sym(Nt.Wd, Tg.Plain.word(Hop.word(Hop{how, f})), Nt.Wd.fun{f}, bare.hop(Hop{how, f})) : Own.There.fun(Con{_, us}, ev, cl, st, m, gs, Sure.Steps(Iq.Host(nr), k, c, I.Env.most(ev)))
      %Sure.last.same(Iq.Forks(nr), nr, False{}, k, c, I.Env.most(ev)) : Own.Comes(f, us, ev, cl, st, m, gs, _)
      %lo : Own.Comes(f, us, ev, cl, st, m, gs, Sure.Last(Iq.Host(nr), _, k, c, I.Env.most(ev)))
      cm
    case None{}:
      Empty.absurd(Own.There.fun(Con{Tg.Plain.word(v), us}, ev, cl, st, m, gs, Sure.Steps(Iq.Host(nr), k, c, I.Env.most(ev))), h)

def deep.at(n: Nat, +nr: Ck.Rule, ws: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg, +lo: {Low.is(cl) == False{} : Bool}, h: There.at(nr, n, ws, ev, cl, st, m, gs, k, c)) ->
  Lands.at(nr, n, Tg.Plain.at(n, ws), ev, cl, st, m, gs, Sure.Steps(Iq.Host(nr), k, c, I.Env.most(ev))):
  match n ws:
    case 0n _:
      h
    case 1n+_ Con{+v, +us}:
      deep.hop(nr, Hop.of(v), v, {==}, us, ev, cl, st, m, gs, k, c, lo, h)
    case 1n+_ Nil{}:
      h

# LEMMA: below the depth 1 each step is one of the rule
def deep(+nr: Ck.Rule, w: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg, +lo: {Low.is(cl) == False{} : Bool}, h: There(nr, w, ev, cl, st, m, gs, k, c)) ->
  Lands(nr, Bare(w), ev, cl, st, m, gs, Sure.Steps(Iq.Host(nr), k, c, I.Env.most(ev))):
  match w:
    case Nt.Wd.flat{+ws, +n}:
      deep.at(n, nr, ws, ev, cl, st, m, gs, k, c, lo, h)
    case Nt.Wd.ptr{_, _, _, _}:
      h
    case Nt.Wd.ctor{_}:
      h
    case Nt.Wd.odd{_}:
      h
    case Nt.Wd.lab{_}:
      h
    case Nt.Wd.rfl{}:
      h
    case Nt.Wd.opq{}:
      h
    case Nt.Wd.nil{}:
      h
    case Nt.Wd.nat{_}:
      h
    case Nt.Wd.word{_, _}:
      h
    case Nt.Wd.u32{_}:
      h
    case Nt.Wd.fun{_}:
      h
    case Nt.Wd.exp{_}:
      h
    case Nt.Wd.none{}:
      h
    case Nt.Wd.hdr{_, _}:
      h
    case Nt.Wd.fwd{_}:
      h
    case Nt.Wd.adr{_}:
      h
    case Nt.Wd.num{_}:
      h
    case Nt.Wd.arr{_, _, _, _}:
      h
    case Nt.Wd.slot{_, _}:
      h
    case Nt.Wd.raw{_}:
      h

def low.zero(s: Nat, h: Li.Le(s, 0n)) -> {U32.is_eq(U32.from_nat(1n+s), 1) == True{} : Bool}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      K.ff({U32.is_eq(U32.from_nat(1n+1n+p), 1) == True{} : Bool}, h)

# a function with an Ins.goto needs so much room that it is called by none
def goto.low(+cl: Own.Cal, +d: Nat, +h: Li.Le(14n, d), +g: Li.Le(Nat.add(d, 1n+Own.Cal.sp(cl)), 15n)) -> {Low.is(cl) == True{} : Bool}:
  low.zero(Own.Cal.sp(cl), Li.le([d, Own.Cal.sp(cl)], [Li.Two{Li.E.k{14n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{15n}}], Li.E.v{1n}, Li.E.k{0n}, (h, (g, Unit{})), {==}))

def low.jumps(b: Bool) -> {(b || Bool.not(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def HopEnd(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +ev: I.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +oks: List<&2, Bool>) -> Type:
  Sigma<&2, &1, Nt.Wd, w_out => Sigma<&2, &1, List<&2, Nt.Wd>, ws2 => Sigma<&2, &1, List<&2, Nt.Wd>, gs_r2 => Sigma<&2, &1, Nat, pg2 =>
    Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m2 => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 =>
      Ce.P2T(
        K.P2(L.Le(k, bound),
          K.P2(Gw.GrantsKept(I.Mch.gs(mc), gs2),
            K.P2(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks),
              K.P2(Kq.Same3(I.Mch.m(mc), m2), K.P2(Own.Spent(w_out, nf, k), There(nr, w_out, ev, cl, I.St{ws2, gs_r2, pg2}, m2, gs2, k, I.Mch.cfg(mc))))))),
        @+tail: List<&2, Bool> ->
          {TagRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks, tail)) ==
           Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), tail}} : Nt.Res})>>>>>>>

def HopWrong(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +oks: List<&2, Bool>) -> Data:
  K.P2(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), {TagRun(nr, nf, body, vs, st, ev, oks) == Nt.Res.wrong{} : Nt.Res})

def HopMore(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +oks: List<&2, Bool>) -> Data:
  K.P2(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), {TagRun(nr, nf, body, vs, st, ev, oks) == Nt.Res.more{} : Nt.Res})

def HopTrap(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +ev: I.Env, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +oks: List<&2, Bool>) -> Data:
  K.P2(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), K.P2({TagRun(nr, nf, body, vs, st, ev, oks) == Nt.Res.trap{} : Nt.Res},
    Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), Hsq.Stop(Iq.Host(nr), I.Mch.cfg(mc), k, Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev)))>))

def ExecOut(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +ev: I.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks =>
    Either<&2, &1, HopWrong(nr, nf, ev, body, vs, st, mc, oks),
      Either<&2, &1, HopMore(nr, nf, ev, body, vs, st, mc, oks),
        Either<&2, &1, HopTrap(nr, bound, nf, ev, body, vs, st, mc, oks), HopEnd(nr, bound, nf, ev, cl, body, vs, st, mc, oks)>>>>

def with.step5(+nr: Ck.Rule, +b: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +r: Cd.Out, +mc: I.Mch, R: Type,
  st5: Step5R(nr, b, ev, cl, bank, vs, st, r, mc),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> L.Le(k1, b) -> Kq.Same3(I.Mch.m(mc), m1) ->
    I.Blk(ev, r, m1, pc1, kc1) -> Own.SI(ev, cl, bank, vs, st, m1) -> Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1) -> R) -> R:
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))) = st5
  k(k1)(m1)(pc1)(kc1)(hk1)(s3_1)(hb1)(hsi1)(at1)

def with.call5(+nr: Ck.Rule, +b: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +ws_args: List<&2, Nt.Wd>, +st: I.St,
  +at_f: U32, +d0: Cd.Out, +mc: I.Mch, R: Type,
  co: Isq.CallOut5(Iq.Host(nr), b, I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, Nv.Wds.length(vs), d0,
    I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> L.Le(1n, k1) -> L.Le(k1, b) -> Kq.Same3(I.Mch.m(mc), m1) ->
    I.Dat(Own.Cal.push(cl, pc_c, bank, vs), m1) ->
    I.Blk(ev, d0, m1, U32.add(pc_c, 4), kc_a) ->
    I.SI(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st, m1) ->
    I.AtF(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, Iq.Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1)) -> R) -> R:
  (+k1, (+m1, (+pc_c, (+kc_a, (+hge1, (+hk1, (+s3_1, (hdat_c, (hb_1, (hsi_1, at_1)))))))))) = co
  k(k1)(m1)(pc_c)(kc_a)(hge1)(hk1)(s3_1)(hdat_c)(hb_1)(hsi_1)(at_1)

def with.jump5(+nr: Ck.Rule, +how: Isq.How, +f: Nt.Fn, +b: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +ws_args: List<&2, Nt.Wd>, +ft: Fits(how, f, ws_args), +st: I.St, +at_f: U32, +mc: I.Mch, R: Type,
  jo: Isq.JumpLast5(Iq.Host(nr), Low.is(cl), how, b, I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), ws_args, Own.Cal.saved(cl), bank, at_f,
    I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> Jumped(nr, how, f, ws_args, ev, cl, I.Mch.cfg(mc), k1) -> L.Le(1n, k1) -> L.Le(k1, b) -> Kq.Same3(I.Mch.m(mc), m1) ->
    Own.SI(ev, cl, Bool.not(bank), ws_args, st, m1) ->
    Own.AtF(ev, cl, Bool.not(bank), I.Mch{Sure.Last(Iq.Host(nr), Low.is(cl), k1, I.Mch.cfg(mc), I.Env.most(ev)), m1, I.Mch.gs(mc)}, U32.add(at_f, 1)) -> R) -> R:
  (+k1, (+m1, (bf, (+hge1, (+hk1, (+s3_1, (hsi_1, at_1))))))) = jo
  k(k1)(m1)((ft, (bank, (I.Mch.gs(mc), bf))))(hge1)(hk1)(s3_1)(hsi_1)(at_1)

def iwo_step5.iwo(+nr: Ck.Rule, +b: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +o1: Cd.Out, +o2: Cd.Out, +mc: I.Mch,
  p: K.P2(I.Iwo(ev, o1), Step5R(nr, b, ev, cl, bank, vs, st, o2, mc))) -> I.Iwo(ev, o1):
  (h, _) = p
  h

def iwo_step5.st(+nr: Ck.Rule, +b: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +o1: Cd.Out, +o2: Cd.Out, +mc: I.Mch,
  p: K.P2(I.Iwo(ev, o1), Step5R(nr, b, ev, cl, bank, vs, st, o2, mc))) -> Step5R(nr, b, ev, cl, bank, vs, st, o2, mc):
  (_, s) = p
  s

def out.wrong(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +ev: I.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch,
  ew: {TagRun(nr, nf, body, vs, st, ev, Nil{}) == Nt.Res.wrong{} : Nt.Res}) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  (Nil{}, Inl{(Is.open_all_true.nil(I.Env.most(ev), I.Mch.gs(mc)), ew)})

def out.more.at(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool,
  +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +k: Nat, +m1: Mm.Buffers, +pc1: U32,
  +hk: L.Le(nf, k),
  em: {TagRun(nr, nf, body, vs, st, ev, Nil{}) == Nt.Res.more{} : Nt.Res},
  at: Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k, m1), pc1)) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  (Nil{}, Inr{Inl{(Is.open_all_true.nil(I.Env.most(ev), I.Mch.gs(mc)), em)}})

def out.trap(+nr: Ck.Rule, +b1: Nat, +bound: Nat, +nf: Nat, +ev: I.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch,
  +hle: L.Le(b1, bound),
  et: {TagRun(nr, nf, body, vs, st, ev, Nil{}) == Nt.Res.trap{} : Nt.Res},
  tr: Isq.TrapOut5(Iq.Host(nr), b1, I.Mch.cfg(mc), I.Env.qs(ev), I.Env.most(ev))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  (+k, (+hk, hend)) = tr
  (Nil{}, Inr{Inr{Inl{(Is.open_all_true.nil(I.Env.most(ev), I.Mch.gs(mc)), (et, (k, (K.le.trans(k, b1, bound, hk, hle), hend))))}}})

def out.end(+nr: Ck.Rule, +b1: Nat, +bound: Nat, +nf: Nat, +ev: I.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +w_out: Nt.Wd, +k: Nat, +m2: Mm.Buffers,
  +hle: L.Le(b1, bound), +hk: L.Le(k, b1), s3: Kq.Same3(I.Mch.m(mc), m2),
  er: @+tail: List<&2, Bool> -> {TagRun(nr, nf, body, vs, st, ev, tail) == Nt.Res.ret{w_out, I.St.nt(st, ev, tail)} : Nt.Res},
  sp: Own.Spent(w_out, nf, k), th: There(nr, w_out, ev, cl, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, m2, I.Mch.gs(mc), k, I.Mch.cfg(mc))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  (Nil{}, Inr{Inr{Inr{(w_out, (I.St.ws(st), (I.St.gs_r(st), (I.St.pg(st), (k, (m2, (I.Mch.gs(mc),
    ((K.le.trans(k, b1, bound, hk, hle), (Gw.grants.kept.same(I.Mch.gs(mc)), (Is.open_all_true.nil(I.Env.most(ev), I.Mch.gs(mc)), (s3, (sp, th))))),
     er))))))))}}})

def Arrives(+nr: Ck.Rule, +b: Nat, +w: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +st: I.St, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m1 => K.P2(L.Le(k, b), K.P2(Kq.Same3(I.Mch.m(mc), m1), Before(nr, w, ev, cl, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, m1, I.Mch.gs(mc), Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev)))))>>

def ret.before(+nr: Ck.Rule, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +e: Nt.Exp, +we: Nt.Wd, +t: Nat, +r: Cd.Out,
  +hsp: Li.Le(2n+Own.Cal.sp(cl), Nu.n16()), +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hn: Exq.NeedRes(Iq.Host(nr), e, True{}, t, Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r), I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.nt(st, ev, Nil{}), vs, Own.Cal.saved(cl), bank, we, Ex.Exp.budget(e),
    I.Mch.cfg(mc), I.Mch.m(mc), pc, 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev))) -> Arrives(nr, Ex.Exp.budget(e), we, ev, cl, st, mc):
  (+k1, (+m1, (+kc1, (+el, (+eh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwe, (rme, (rbe, (nae, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +re = Cd.Exp.ref(e, True{}, t)
  +r1 = Cd.Put(Ma.Op.return{}, re, Cd.Ref.any{}, 0n, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, True{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, I.Env.n(ev), m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, I.Env.n(ev), m1, pc1, kc1); hb1)
  +hsi1 = Is.state_inv.of_exp(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), vs, vs, Own.Cal.saved(cl), bank, I.Mch.m(mc), m1, I.Env.most(ev), sm1, hi1, hsi)
  +he1 = Isq.ref_holds.of_match(Iq.Host(nr), I.Env.two(ev), re, I.Env.n(ev), I.Env.top(ev), 1n+Own.Cal.sp(cl), bank, we, el, eh, m1, Sp.inv.r4(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.nt(st, ev, Nil{}), vs, Own.Cal.saved(cl), bank, m1, hi1), Sp.inv.room(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.nt(st, ev, Nil{}), vs, Own.Cal.saved(cl), bank, m1, hi1), hsp,
    Is.ref_bound.mono(re, Cd.Exp.next(e, True{}, t), I.Env.top(ev), hut, rbe), rwe, rme, nae)
  (k1, (m1, (hk1, (s3_1, (bank, (vs, (pc1, (kc1, (re, (Ex.Out.xs(r), (hsi1, (hb1a, (he1, at1)))))))))))))

def NoneRes(+nr: Ck.Rule, b: Bool, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +st: I.St, +q0: Cd.Out, +mc: I.Mch) -> Data:
  match b:
    case True{}:
      Arrives(nr, 4n, Nt.Status.none(), ev, cl, st, mc)
    case False{}:
      Step5R(nr, 2n, ev, cl, bank, Nt.Wds.snoc(vs, w), st, q0, mc)

def none.true(+nr: Ck.Rule, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +st: I.St, +mc: I.Mch, +q0: Cd.Out, +pc1: U32, +k1: Nat, +m1: Mm.Buffers, +hk1: L.Le(k1, 2n), +s3_1: Kq.Same3(I.Mch.m(mc), m1), +hsi1: Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w), st, m1),
  at1: Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1), peel: Sigma<&2, &2, U32, kc1 => I.Blk(ev, I.FixP1(q0), m1, pc1, kc1)>) -> Arrives(nr, 4n, Nt.Status.none(), ev, cl, st, mc):
  (+kc1, hbp1) = peel
  +n = I.Env.n(ev)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{0}}
  +hbp1a : Bl.Block(Con{ins0, Ex.Out.xs(q0)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(q0, ins0) : Bl.Block(_, n, m1, pc1, kc1); hbp1)
  +rnone : Re.Is(n, Nt.Status.none(), 2, 0) = (({==}, Unit{}), (Equal.sym(U32, Re.Number(n, Cd.Word32.k{2}), 2, Ex.number.k(n, 2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0))))
  +he_none : Ctq.RefHolds(Iq.Host(nr), I.Env.two(ev), Cd.Wd.ref(Nt.Status.none()), n, Nt.Status.none(), m1, Fr.Fp(1n+Own.Cal.sp(cl), I.Env.top(ev), bank)) =
    (2, (0, (rnone, (Equal.sym(U32, Re.Number(n, Cd.Word32.k{2}), 2, Ex.number.k(n, 2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0))))))
  (k1, (m1, (K.le.trans(k1, 2n, 4n, hk1, {==}), (s3_1, (bank, (Nt.Wds.snoc(vs, w), (pc1, (kc1, (Cd.Wd.ref(Nt.Status.none()), (Ex.Out.xs(q0), (hsi1, (hbp1a, (he_none, at1)))))))))))))

def none.false(+nr: Ck.Rule, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +q0: Cd.Out, +pc1: U32, +k1: Nat, +m1: Mm.Buffers, +hk1: L.Le(k1, 2n), +s3_1: Kq.Same3(I.Mch.m(mc), m1), +hsi1: Own.SI(ev, cl, bank, vs, st, m1),
  at1: Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1), peel: Sigma<&2, &2, U32, kc1 => I.Blk(ev, q0, m1, pc1, kc1)>) -> Step5R(nr, 2n, ev, cl, bank, vs, st, q0, mc):
  (+kc1, hbq1) = peel
  (k1, (m1, (pc1, (kc1, (hk1, (s3_1, (hbq1, (hsi1, at1))))))))

def none.split(+nr: Ck.Rule, b: Bool, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +st: I.St, +q0: Cd.Out, +mc: I.Mch, +pc: U32, +kc: U32,
  +hsi: Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w), st, I.Mch.m(mc)), +hb: I.Blk(ev, I.FixTr(Nv.Wds.length(vs), q0), I.Mch.m(mc), pc, kc),
  jr: Exq.JumpRes(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.nt(st, ev, Nil{}), Nt.Wds.snoc(vs, w), Own.Cal.saved(cl), bank,
    Ex.JumpTarget(pc, Cd.Out.count(I.FixTr(Nv.Wds.length(vs), q0)), Bool.pick(U32, b, Cd.Out.count(I.FixP1(q0)), Cd.Out.count(q0))),
    2n, I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev))) -> NoneRes(nr, b, ev, cl, bank, vs, w, st, q0, mc):
  match b jr:
    case True{} Tuple{+k1, Tuple{+m1, Tuple{+hk1, Tuple{+s3_1, Tuple{sm1, Tuple{_, Tuple{_, Tuple{hi1, at1}}}}}}}}:
      +t = Nv.Wds.length(vs)
      +tr = I.FixTr(t, q0)
      none.true(nr, ev, cl, bank, vs, w, st, mc, q0, Ex.JumpTarget(pc, Cd.Out.count(tr), Cd.Out.count(I.FixP1(q0))), k1, m1, hk1, s3_1,
        Is.state_inv.of_exp(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nt.Wds.snoc(vs, w), Nt.Wds.snoc(vs, w), Own.Cal.saved(cl), bank, I.Mch.m(mc), m1, I.Env.most(ev), sm1, hi1, hsi), at1,
        Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), I.FixP1(q0))(I.Env.n(ev))(m1)(pc)(kc)(Kq.block(Ex.Out.xs(tr), I.Env.n(ev), I.Mch.m(mc), m1, pc, kc, s3_1, hb)))
    case False{} Tuple{+k1, Tuple{+m1, Tuple{+hk1, Tuple{+s3_1, Tuple{sm1, Tuple{_, Tuple{_, Tuple{hi1, at1}}}}}}}}:
      +t = Nv.Wds.length(vs)
      +tr = I.FixTr(t, q0)
      none.false(nr, ev, cl, bank, Nt.Wds.snoc(vs, w), st, mc, q0, Ex.JumpTarget(pc, Cd.Out.count(tr), Cd.Out.count(q0)), k1, m1, hk1, s3_1,
        Is.state_inv.of_exp(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nt.Wds.snoc(vs, w), Nt.Wds.snoc(vs, w), Own.Cal.saved(cl), bank, I.Mch.m(mc), m1, I.Env.most(ev), sm1, hi1, hsi), at1,
        Ex.peel.trans(tr, I.FixP1(q0), q0, Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), I.FixP1(q0)), Ex.peel.put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))(I.Env.n(ev))(m1)(pc)(kc)(
          Kq.block(Ex.Out.xs(tr), I.Env.n(ev), I.Mch.m(mc), m1, pc, kc, s3_1, hb)))

def none.check(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +st: I.St, +q0: Cd.Out, +mc: I.Mch, +pc: U32, +kc: U32,
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), I.Env.top(ev)), +hsp: Li.Le(2n+Own.Cal.sp(cl), Nu.n16()), +hbool: Ln.Bools(Ex.Nums.ls(I.Env.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(I.Env.n(ev))),
  +hev: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{b} : Maybe<&2, Bool>},
  +hsi: Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w), st, I.Mch.m(mc)), +hb: I.Blk(ev, I.FixTr(Nv.Wds.length(vs), q0), I.Mch.m(mc), pc, kc), at: Own.AtF(ev, cl, bank, mc, pc)) -> NoneRes(nr, b, ev, cl, bank, vs, w, st, q0, mc):
  ((_, (_, (_, (hvs_w, _)))), _) = hsi
  +n = I.Env.n(ev)
  +top = I.Env.top(ev)
  +t = Nv.Wds.length(vs)
  +fp = Fr.Fp(1n+Own.Cal.sp(cl), top, bank)
  +p1 = I.FixP1(q0)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs_top, Unit{}), {==})
  +hvs1 : Li.Le(Nv.Wds.length(Nt.Wds.snoc(vs, w)), top) =
    (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : Li.Le(_, top); hvs_top)
  Is.with.has5(n, w, I.Mch.m(mc), 0, Nat.add(t, fp), NoneRes(nr, b, ev, cl, bank, vs, w, st, q0, mc),
    Is.words.snoc.last(vs, n, I.Mch.m(mc), 0, fp, w, hvs_w),
    +wl => +wh => +rw => +hh =>
      +hse = Ewq.test.val1(Iq.Host(nr), Nt.Test.none{}, n, Ew.labels.inj(n, hu), {==})(Cd.Ref.local{t})(Cd.Ref.local{t})(w)(w)(b)(wl)(wh)(wl)(wh)(I.Mch.m(mc))(fp)(top)(hbool)(Unit{})(Unit{})(Unit{})(Unit{})(hvs_top)(hvs_top)(hh)(hh)(rw)(rw)(hev)
      none.split(nr, b, ev, cl, bank, vs, w, st, q0, mc, pc, kc, hsi, hb,
        Exq.steps.put(Iq.Host(nr), Cd.Test.steps(Nt.Test.none{}, Cd.Ref.local{t}, Cd.Ref.local{t}), Cd.Out.count(p1), Cd.Out.count(q0), p1, b,
          n, top, I.Env.two(ev), I.St.nt(st, ev, Nil{}), Nt.Wds.snoc(vs, w), Own.Cal.saved(cl), bank,
          I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev),
          Ic.state_inv.gs8(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nt.Wds.snoc(vs, w), Own.Cal.saved(cl), bank, I.Mch.m(mc), I.Env.most(ev), hsi), hvs1, htop, hsp, {==}, hse,
          Ic.state_inv.inv(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nt.Wds.snoc(vs, w), Own.Cal.saved(cl), bank, I.Mch.m(mc), I.Env.most(ev), hsi), hb, at)))

def out.lift_ex(+nr: Ck.Rule, +b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +nf2: Nat, +ev: I.Env, +cl: Own.Cal,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +st: I.St, +st2: I.St, +mc: I.Mch, +k1: Nat, +m1: Mm.Buffers, +gs1: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(I.Mch.m(mc), m1),
  +hmore: L.Le(nf, Nat.add(k1, nf2)), +enf: {nf == nf2 : Nat},
  +hgr1: Gw.GrantsKept(I.Mch.gs(mc), gs1), +ho1: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1),
  erun: @+tail: List<&2, Bool> ->
    {TagRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks1, tail)) == TagRun(nr, nf2, body2, vs2, st2, ev, tail) : Nt.Res},
  sub: ExecOut(nr, b2, nf2, ev, cl, body2, vs2, st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  match sub:
    case Tuple{+oks2, Inl{Tuple{ho2, ew}}}:
      (List.append(&2, Bool, oks1, oks2), Inl{(I.open_all.app(I.Env.most(ev), I.Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
        Equal.trans(Nt.Res, TagRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks1, oks2)),
          TagRun(nr, nf2, body2, vs2, st2, ev, oks2), Nt.Res.wrong{}, erun(oks2), ew))})
    case Tuple{+oks2, Inr{Inl{Tuple{ho2, em}}}}:
      (List.append(&2, Bool, oks1, oks2), Inr{Inl{(I.open_all.app(I.Env.most(ev), I.Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
        Equal.trans(Nt.Res, TagRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks1, oks2)),
          TagRun(nr, nf2, body2, vs2, st2, ev, oks2), Nt.Res.more{}, erun(oks2), em))}})
    case Tuple{+oks2, Inr{Inr{Inl{Tuple{ho2, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (List.append(&2, Bool, oks1, oks2), Inr{Inr{Inl{(I.open_all.app(I.Env.most(ev), I.Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
        (Equal.trans(Nt.Res, TagRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks1, oks2)),
          TagRun(nr, nf2, body2, vs2, st2, ev, oks2), Nt.Res.trap{}, erun(oks2), et),
         (Nat.add(k1, k2), (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
           Hsq.stop.after(Iq.Host(nr), k1, k2, I.Mch.cfg(mc), Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev), hend)))))}}})
    case Tuple{+oks2, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws3, Tuple{+gs_r3, Tuple{+pg3, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr2, Tuple{ho2, Tuple{s3_2, Tuple{+hs2, ht2}}}}}, er}}}}}}}}}}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      (oks, Inr{Inr{Inr{(w_out, (ws3, (gs_r3, (pg3, (Nat.add(k1, k2), (m2, (gs2,
        ((K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
          (Ss.grants.kept.trans(I.Mch.gs(mc), gs1, gs2, hgr1, hgr2),
           (I.open_all.app(I.Env.most(ev), I.Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
            (Kq.then(I.Mch.m(mc), m1, m2, s3_2, s3_1),
             (Own.spent.add(w_out, nf, nf2, k1, k2, hmore, enf, hs2), there.add(nr, w_out, nf2, ev, cl, I.St{ws3, gs_r3, pg3}, m2, gs2, k1, k2, I.Mch.cfg(mc), hs2, ht2)))))),
         +tail =>
           Equal.trans(Nt.Res,
             TagRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks, tail)),
             TagRun(nr, nf2, body2, vs2, st2, ev, List.append(&2, Bool, oks2, tail)),
             Nt.Res.ret{w_out, Nt.State{ws3, gs_r3, pg3, Md.Max(I.Env.most(ev)), tail}},
             (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, oks, tail), List.append(&2, Bool, oks1, List.append(&2, Bool, oks2, tail)), I.list.app.assoc(oks1, oks2, tail)) :
               {TagRun(nr, nf, body, vs, st, ev, _) == TagRun(nr, nf2, body2, vs2, st2, ev, List.append(&2, Bool, oks2, tail)) : Nt.Res};
              erun(List.append(&2, Bool, oks2, tail))),
             er(tail))))))))))}}})

def out.lift(+nr: Ck.Rule, +b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +nf2: Nat, +ev: I.Env, +cl: Own.Cal,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +st: I.St, +st2: I.St, +mc: I.Mch, +k1: Nat, +m1: Mm.Buffers,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(I.Mch.m(mc), m1),
  +hmore: L.Le(nf, Nat.add(k1, nf2)), +enf: {nf == nf2 : Nat},
  erun: @+oks: List<&2, Bool> -> {TagRun(nr, nf, body, vs, st, ev, oks) == TagRun(nr, nf2, body2, vs2, st2, ev, oks) : Nt.Res},
  sub: ExecOut(nr, b2, nf2, ev, cl, body2, vs2, st2, Iq.Mch.step0(nr, mc, ev, k1, m1))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  out.lift_ex(nr, b1, b2, bound, nf, nf2, ev, cl, body, body2, vs, vs2, st, st2, mc, k1, m1, I.Mch.gs(mc), Nil{},
    hle, hk1, s3_1, hmore, enf, Gw.grants.kept.same(I.Mch.gs(mc)), Is.open_all_true.nil(I.Env.most(ev), I.Mch.gs(mc)), erun, sub)

def out.lift_grow(+nr: Ck.Rule, +b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +ev: I.Env, +cl: Own.Cal,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +st: I.St, +st2: I.St, +mc: I.Mch, +k1: Nat, +m1: Mm.Buffers, +gs1: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(I.Mch.m(mc), m1),
  +hgr1: Gw.GrantsKept(I.Mch.gs(mc), gs1), +ho1: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1),
  erun: @+tail: List<&2, Bool> -> {TagRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks1, tail)) == TagRun(nr, nf, body2, vs2, st2, ev, tail) : Nt.Res},
  sub: ExecOut(nr, b2, nf, ev, cl, body2, vs2, st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  out.lift_ex(nr, b1, b2, bound, nf, nf, ev, cl, body, body2, vs, vs2, st, st2, mc, k1, m1, gs1, oks1,
    hle, hk1, s3_1, Li.le([nf, k1], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}), {==}, hgr1, ho1, erun, sub)

def out.chain_call(+nr: Ck.Rule, +b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +st: I.St, +pc_call: U32, +mc: I.Mch, +k1: Nat, +m1: Mm.Buffers,
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, b_d)), bound), +hge1: L.Le(1n, k1), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(I.Mch.m(mc), m1),
  erun: @+oks: List<&2, Bool> ->
    {TagRun(nr, 1n+p, body, vs, st, ev, oks) ==
     Nt.Res.then(Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))) : Nt.Res},
  sub_f: Iq.ExecOut(nr, b_cal, p, ev, Own.Cal.push(cl, pc_call, bank, vs), body_f, vs_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1)),
  cont_d: @+w_out: Nt.Wd -> @+st2: I.St -> @+k2: Nat -> @+m2: Mm.Buffers -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(m1, m2) -> Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m1), ev, k2, m2, gs2), U32.add(pc_call, 4)) ->
    ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m1), ev, k2, m2, gs2))) ->
  ExecOut(nr, bound, 1n+p, ev, cl, body, vs, st, mc):
  match sub_f:
    case Tuple{+oks1, Inl{Tuple{ho1, ew}}}:
      (oks1, Inl{(ho1, Equal.trans(Nt.Res, TagRun(nr, 1n+p, body, vs, st, ev, oks1),
        Nt.Res.then(Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
        Nt.Res.wrong{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.wrong{}, ew)))})
    case Tuple{+oks1, Inr{Inl{Tuple{ho1, em}}}}:
      (oks1, Inr{Inl{(ho1, Equal.trans(Nt.Res, TagRun(nr, 1n+p, body, vs, st, ev, oks1),
        Nt.Res.then(Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
        Nt.Res.more{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.more{}, em)))}})
    case Tuple{+oks1, Inr{Inr{Inl{Tuple{ho1, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (oks1, Inr{Inr{Inl{(ho1, (Equal.trans(Nt.Res, TagRun(nr, 1n+p, body, vs, st, ev, oks1),
        Nt.Res.then(Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
        Nt.Res.trap{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.trap{}, et)),
        (Nat.add(k1, k2),
          (K.le.trans(Nat.add(k1, k2), Nat.add(b1, Nat.add(b_cal, b_d)), bound,
            Li.le([k1, b1, k2, b_cal, b_d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}, (hk1, (hk2, Unit{})), {==}), hle),
           Hsq.stop.after(Iq.Host(nr), k1, k2, I.Mch.cfg(mc), Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev), hend)))))}}})
    case Tuple{+oks1, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr1, Tuple{ho1, Tuple{+s3_2, Tuple{hsi2, at2}}}}}, er_f}}}}}}}}}}}}:
      +st2 : I.St = I.St{ws2, gs_r2, pg2}
      +k12 = Nat.add(k1, k2)
      sub_d = cont_d(w_out)(st2)(k2)(m2)(gs2)(s3_2)(hsi2)(at2)
      sub_d2 : ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, mc, ev, k12, m2, gs2)) =
        (%Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), k12, I.Mch.cfg(mc), I.Env.most(ev)), Sure.Steps(Iq.Host(nr), k2, Sure.Steps(Iq.Host(nr), k1, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev)), Hsq.steps.add(Iq.Host(nr), k1, k2, I.Mch.cfg(mc), I.Env.most(ev))) :
          ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, I.Mch{_, m2, gs2}); sub_d)
      +hle_d = K.le.trans(Nat.add(Nat.add(b1, b_cal), b_d), Nat.add(b1, Nat.add(b_cal, b_d)), bound,
        Li.le([b1, b_cal, b_d], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==}), hle)
      out.lift_grow(nr, Nat.add(b1, b_cal), b_d, bound, 1n+p, ev, cl, body, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k12, m2, gs2, oks1,
        hle_d, Ct.le.add(k1, b1, k2, b_cal, hk1, hk2), Kq.then(I.Mch.m(mc), m1, m2, s3_2, s3_1), hgr1, ho1,
        +tail => Equal.trans(Nt.Res, TagRun(nr, 1n+p, body, vs, st, ev, List.append(&2, Bool, oks1, tail)),
          Nt.Res.then(Iq.InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          TagRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, tail), erun(List.append(&2, Bool, oks1, tail)),
          Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
            Iq.InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), Nt.Res.ret{w_out, I.St.nt(st2, ev, tail)}, er_f(tail))),
        sub_d2)

def with.arrives(+nr: Ck.Rule, +b: Nat, +w: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +st: I.St, +mc: I.Mch, R: Type, h: Arrives(nr, b, w, ev, cl, st, mc),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> L.Le(k1, b) -> Kq.Same3(I.Mch.m(mc), m1) -> Before(nr, w, ev, cl, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, m1, I.Mch.gs(mc), Sure.Steps(Iq.Host(nr), k1, I.Mch.cfg(mc), I.Env.most(ev))) -> R) -> R:
  (+k1, (+m1, (hk, (s3, b1)))) = h
  k(k1)(m1)(hk)(s3)(b1)

def out.chain_fix.ret_check(+nr: Ck.Rule, tb: Maybe<&2, Bool>,
  +b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins, +q0: Cd.Out,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +st: I.St, +st2: I.St, +w_out: Nt.Wd,
  +pc_call: U32, +kc_tr: U32, +mc: I.Mch, +k1: Nat, +k2: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +etb: {Nt.Test.run(Nt.Test.none{}, w_out, w_out) == tb : Maybe<&2, Bool>},
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound),
  +hk12: L.Le(Nat.add(k1, k2), Nat.add(b1, b_cal)), +s3_12: Kq.Same3(I.Mch.m(mc), m2),
  +hgr1: Gw.GrantsKept(I.Mch.gs(mc), gs2), +ho1: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1),
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), I.Env.top(ev)),
  +hsp: Li.Le(2n+Own.Cal.sp(cl), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(I.Env.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(I.Env.n(ev))),
  +hsi2: Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2),
  hb_tr2: I.Blk(ev, I.FixTr(Nv.Wds.length(vs), q0), m2, U32.add(pc_call, 4), kc_tr),
  at2: Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_call, 4)),
  erun: @+oks: List<&2, Bool> ->
    {TagRun(nr, 1n+p, body, vs, st, ev, oks) ==
     Ho.need(Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))) : Nt.Res},
  er_f: @+tail: List<&2, Bool> ->
    {Iq.InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)) == Nt.Res.ret{w_out, I.St.nt(st2, ev, tail)} : Nt.Res},
  cont_d: @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 ->
    Kq.Same3(m2, m3) -> Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m3) -> I.Blk(ev, q0, m3, pc3, kc3) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), ev, k3, m3, gs2), pc3) ->
    ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), ev, k3, m3, gs2))) ->
  ExecOut(nr, bound, 1n+p, ev, cl, body, vs, st, mc):
  match tb etb:
    case None{} enone:
      +er_f0 : {Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1) == Nt.Res.ret{w_out, I.St.nt(st2, ev, Nil{})} : Nt.Res} =
        (%K.app.nil(Bool, oks1) : {Iq.InsRun(nr, p, body_f, vs_args, st, ev, _) == Nt.Res.ret{w_out, I.St.nt(st2, ev, Nil{})} : Nt.Res}; er_f(Nil{}))
      (oks1, Inl{(ho1, K.trans3(Nt.Res, TagRun(nr, 1n+p, body, vs, st, ev, oks1),
        Ho.need(Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
        Ho.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, I.St.nt(st2, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
        Nt.Res.wrong{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Ho.need(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.ret{w_out, I.St.nt(st2, ev, Nil{})}, er_f0),
        Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Ho.need.if(z, w_out, I.St.nt(st2, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          Nt.Test.run(Nt.Test.none{}, w_out, w_out), None{}, enone)))})
    case Some{True{}} +etrue:
      with.arrives(nr, 4n, Nt.Status.none(), ev, cl, st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2),
        ExecOut(nr, bound, 1n+p, ev, cl, body, vs, st, mc),
        none.check(nr, True{}, ev, cl, bank, vs, w_out, st2, q0, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_call, 4), kc_tr, hvs_top, hsp, hbool, hu, etrue, hsi2, hb_tr2, at2),
        +k3 => +m3 => +hk3 => s3_3 => ht3 =>
          +k12 = Nat.add(k1, k2)
          +hk_tot = K.le.trans(Nat.add(k12, k3), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([k12, b1, b_cal, k3, b_d], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.Two{Li.E.v{3n}, Li.E.k{4n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{4n}, Li.E.v{4n}}}}, (hk12, (hk3, Unit{})), {==}), hle)
          (oks1, Inr{Inr{Inr{(Nt.Wd.flat{Con{Nt.Status.none(), Nil{}}, 0n}, (I.St.ws(st2), (I.St.gs_r(st2), (I.St.pg(st2), (Nat.add(k12, k3), (m3, (gs2,
            ((hk_tot, (hgr1, (ho1, (Kq.then(I.Mch.m(mc), m2, m3, s3_3, s3_12),
              (Unit{}, (%Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), Nat.add(k12, k3), I.Mch.cfg(mc), I.Env.most(ev)),
                 Sure.Steps(Iq.Host(nr), k3, Sure.Steps(Iq.Host(nr), k2, Sure.Steps(Iq.Host(nr), k1, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev)), I.Env.most(ev)),
                 Iq.steps.add2(nr, k1, k2, k3, I.Mch.cfg(mc), I.Env.most(ev))) :
                 Before(nr, Nt.Status.none(), ev, cl, I.St{I.St.ws(st2), I.St.gs_r(st2), I.St.pg(st2)}, m3, gs2, _);
               ht3)))))),
             +tail => K.trans3(Nt.Res, TagRun(nr, 1n+p, body, vs, st, ev, List.append(&2, Bool, oks1, tail)),
               Ho.need(Iq.InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
               Ho.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, I.St.nt(st2, ev, tail), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
               Ho.done(Nt.Status.none(), I.St.nt(st2, ev, tail)), erun(List.append(&2, Bool, oks1, tail)),
               Equal.cong(Nt.Res, Nt.Res, z => Ho.need(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
                 Iq.InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), Nt.Res.ret{w_out, I.St.nt(st2, ev, tail)}, er_f(tail)),
               Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Ho.need.if(z, w_out, I.St.nt(st2, ev, tail), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
                 Nt.Test.run(Nt.Test.none{}, w_out, w_out), Some{True{}}, etrue))))))))))}}}))
    case Some{False{}} +efalse:
      with.step5(nr, 2n, ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, q0, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2),
        ExecOut(nr, bound, 1n+p, ev, cl, body, vs, st, mc),
        none.check(nr, False{}, ev, cl, bank, vs, w_out, st2, q0, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_call, 4), kc_tr, hvs_top, hsp, hbool, hu, efalse, hsi2, hb_tr2, at2),
        +k3 => +m3 => +pc3 => +kc3 => +hk3 => +s3_3 => hb3 => hsi3 => at3 =>
          +k123 = Nat.add(Nat.add(k1, k2), k3)
          sub_d = cont_d(k3)(m3)(pc3)(kc3)(s3_3)(hsi3)(hb3)(at3)
          sub_d2 : ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, mc, ev, k123, m3, gs2)) =
            (%Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), k123, I.Mch.cfg(mc), I.Env.most(ev)),
              Sure.Steps(Iq.Host(nr), k3, Sure.Steps(Iq.Host(nr), k2, Sure.Steps(Iq.Host(nr), k1, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev)), I.Env.most(ev)),
              Iq.steps.add2(nr, k1, k2, k3, I.Mch.cfg(mc), I.Env.most(ev))) :
              ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, I.Mch{_, m3, gs2}); sub_d)
          +hle_d = K.le.trans(Nat.add(Nat.add(Nat.add(b1, b_cal), 4n), b_d), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([b1, b_cal, b_d], [], Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{4n}}, Li.E.v{2n}},
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.v{2n}}}}, Unit{}, {==}), hle)
          out.lift_grow(nr, Nat.add(Nat.add(b1, b_cal), 4n), b_d, bound, 1n+p, ev, cl, body, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k123, m3, gs2, oks1,
            hle_d, Ct.le.add(Nat.add(k1, k2), Nat.add(b1, b_cal), k3, 4n, hk12, K.le.trans(k3, 2n, 4n, hk3, {==})),
            Kq.then(I.Mch.m(mc), m2, m3, s3_3, s3_12), hgr1, ho1,
            +tail => K.trans3(Nt.Res, TagRun(nr, 1n+p, body, vs, st, ev, List.append(&2, Bool, oks1, tail)),
              Ho.need(Iq.InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
              Ho.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, I.St.nt(st2, ev, tail), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
              TagRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, tail), erun(List.append(&2, Bool, oks1, tail)),
              Equal.cong(Nt.Res, Nt.Res, z => Ho.need(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
                Iq.InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), Nt.Res.ret{w_out, I.St.nt(st2, ev, tail)}, er_f(tail)),
              Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Ho.need.if(z, w_out, I.St.nt(st2, ev, tail), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
                Nt.Test.run(Nt.Test.none{}, w_out, w_out), Some{False{}}, efalse)),
            sub_d2))

def out.chain_fix(+nr: Ck.Rule, +b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins, +q0: Cd.Out,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +st: I.St, +pc_call: U32, +kc_tr: U32, +mc: I.Mch, +k1: Nat, +m1: Mm.Buffers,
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound),
  +hge1: L.Le(1n, k1), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(I.Mch.m(mc), m1),
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), I.Env.top(ev)),
  +hsp: Li.Le(2n+Own.Cal.sp(cl), Nu.n16()), +hbool: Ln.Bools(Ex.Nums.ls(I.Env.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(I.Env.n(ev))),
  hb_tr1: I.Blk(ev, I.FixTr(Nv.Wds.length(vs), q0), m1, U32.add(pc_call, 4), kc_tr),
  erun: @+oks: List<&2, Bool> ->
    {TagRun(nr, 1n+p, body, vs, st, ev, oks) ==
     Ho.need(Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))) : Nt.Res},
  sub_f: Iq.ExecOut(nr, b_cal, p, ev, Own.Cal.push(cl, pc_call, bank, vs), body_f, vs_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1)),
  cont_d: @+w_out: Nt.Wd -> @+st2: I.St -> @+k2: Nat -> @+k3: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(m1, m2) -> Kq.Same3(m2, m3) -> Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m3) -> I.Blk(ev, q0, m3, pc3, kc3) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m1), ev, k2, m2, gs2), ev, k3, m3, gs2), pc3) ->
    ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m1), ev, k2, m2, gs2), ev, k3, m3, gs2))) ->
  ExecOut(nr, bound, 1n+p, ev, cl, body, vs, st, mc):
  match sub_f:
    case Tuple{+oks1, Inl{Tuple{ho1, ew}}}:
      (oks1, Inl{(ho1, Equal.trans(Nt.Res, TagRun(nr, 1n+p, body, vs, st, ev, oks1),
        Ho.need(Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
        Nt.Res.wrong{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Ho.need(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.wrong{}, ew)))})
    case Tuple{+oks1, Inr{Inl{Tuple{ho1, em}}}}:
      (oks1, Inr{Inl{(ho1, Equal.trans(Nt.Res, TagRun(nr, 1n+p, body, vs, st, ev, oks1),
        Ho.need(Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
        Nt.Res.more{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Ho.need(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.more{}, em)))}})
    case Tuple{+oks1, Inr{Inr{Inl{Tuple{ho1, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (oks1, Inr{Inr{Inl{(ho1, (Equal.trans(Nt.Res, TagRun(nr, 1n+p, body, vs, st, ev, oks1),
        Ho.need(Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
        Nt.Res.trap{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Ho.need(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          Iq.InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.trap{}, et)),
        (Nat.add(k1, k2),
          (K.le.trans(Nat.add(k1, k2), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([k1, b1, k2, b_cal, b_d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.k{4n}, Li.E.v{4n}}}}, (hk1, (hk2, Unit{})), {==}), hle),
           Hsq.stop.after(Iq.Host(nr), k1, k2, I.Mch.cfg(mc), Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev), hend)))))}}})
    case Tuple{+oks1, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr1, Tuple{ho1, Tuple{+s3_2, Tuple{hsi2, at2}}}}}, er_f}}}}}}}}}}}}:
      +st2 : I.St = I.St{ws2, gs_r2, pg2}
      out.chain_fix.ret_check(nr, Nt.Test.run(Nt.Test.none{}, w_out, w_out),
        b1, b_cal, b_d, bound, p, ev, cl, bank, body, body_f, d_ins, q0, vs, vs_args, st, st2, w_out,
        pc_call, kc_tr, mc, k1, k2, m2, gs2, oks1, {==}, hle, Ct.le.add(k1, b1, k2, b_cal, hk1, hk2),
        Kq.then(I.Mch.m(mc), m1, m2, s3_2, s3_1), hgr1, ho1, hvs_top, hsp, hbool, hu,
        hsi2,
        Kq.block(Ex.Out.xs(I.FixTr(Nv.Wds.length(vs), q0)), I.Env.n(ev), m1, m2, U32.add(pc_call, 4), kc_tr, s3_2, hb_tr1),
        at2, erun, er_f,
        +k3 => +m3 => +pc3 => +kc3 => s3_3 => hsi3 => hb3 => at3 => cont_d(w_out)(st2)(k2)(k3)(m2)(m3)(pc3)(kc3)(gs2)(s3_2)(s3_3)(hsi3)(hb3)(at3))

def exec.step_go.peel(+nr: Ck.Rule, +q0: Cd.Out, +m0: Cd.Out, +ev: I.Env, +cl: Own.Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +k: Nat, +m1: Mm.Buffers,
  +hk: L.Le(k, 2n), +s3: Kq.Same3(I.Mch.m(mc), m1), +hsi1: Own.SI(ev, cl, bank, vs, st, m1),
  at1: Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k, m1), Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0))),
  peel: Sigma<&2, &2, U32, kc1 => I.Blk(ev, q0, m1, Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), kc1)>) ->
  Step5R(nr, 2n, ev, cl, bank, vs, st, q0, mc):
  (+kc1, hbq1) = peel
  (k, (m1, (Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), (kc1, (hk, (s3, (hbq1, (hsi1, at1))))))))

def exec.step_go.of(+nr: Ck.Rule, +q0: Cd.Out, +m0: Cd.Out, +ev: I.Env, +cl: Own.Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32,
  pmq: Ex.Peel(m0, q0), +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  +hb: I.Blk(ev, Cd.Go(Cd.Out.count(q0), m0), I.Mch.m(mc), pc, kc),
  jr: Exq.JumpRes(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.nt(st, ev, Nil{}), vs, Own.Cal.saved(cl), bank,
    Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), 2n,
    I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev))) ->
  Step5R(nr, 2n, ev, cl, bank, vs, st, q0, mc):
  (+k, (+m1, (hk, (+s3, (sm, (_, (_, (hi1, at1)))))))) = jr
  +go_o = Cd.Go(Cd.Out.count(q0), m0)
  +hsi1 = Is.state_inv.of_exp(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)),
    vs, vs, Own.Cal.saved(cl), bank, I.Mch.m(mc), m1, I.Env.most(ev), sm, hi1, hsi)
  +hb1 = Kq.block(Ex.Out.xs(go_o), I.Env.n(ev), I.Mch.m(mc), m1, pc, kc, s3, hb)
  exec.step_go.peel(nr, q0, m0, ev, cl, bank, vs, st, mc, pc, k, m1, hk, s3, hsi1, at1,
    Ex.peel.trans(go_o, m0, q0, Ex.peel.go(Cd.Out.count(q0), m0), pmq)(I.Env.n(ev))(m1)(pc)(kc)(hb1))

def exec.step_go(+nr: Ck.Rule, +q0: Cd.Out, +m0: Cd.Out, +ev: I.Env, +cl: Own.Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32,
  +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)), +htop: Li.Le(1n, I.Env.top(ev)), +hsp: Li.Le(2n+Own.Cal.sp(cl), Nu.n16()),
  pmq: Ex.Peel(m0, q0), +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  +hb: I.Blk(ev, Cd.Go(Cd.Out.count(q0), m0), I.Mch.m(mc), pc, kc), at: Own.AtF(ev, cl, bank, mc, pc)) ->
  Step5R(nr, 2n, ev, cl, bank, vs, st, q0, mc):
  exec.step_go.of(nr, q0, m0, ev, cl, bank, vs, st, mc, pc, kc, pmq, hsi, hb,
    Exq.go.step(Iq.Host(nr), Cd.Out.count(q0), m0, I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.nt(st, ev, Nil{}), vs, Own.Cal.saved(cl), bank,
      I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev),
      Ic.state_inv.gs8(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), vs, Own.Cal.saved(cl), bank, I.Mch.m(mc), I.Env.most(ev), hsi),
      hvs_top, htop, hsp,
      Ic.state_inv.inv(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), vs, Own.Cal.saved(cl), bank, I.Mch.m(mc), I.Env.most(ev), hsi), hb, at))

def step5.to_out(+nr: Ck.Rule, +b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +st: I.St, +st2: I.St,
  +r: Cd.Out, +mc: I.Mch, +hle: L.Le(Nat.add(b1, b2), bound),
  erun: @+oks: List<&2, Bool> -> {TagRun(nr, nf, body, vs, st, ev, oks) == TagRun(nr, nf, body2, vs2, st2, ev, oks) : Nt.Res},
  st5: Step5R(nr, b1, ev, cl, bank, vs2, st2, r, mc),
  go: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Kq.Same3(I.Mch.m(mc), m1) -> I.Blk(ev, r, m1, pc1, kc1) -> Own.SI(ev, cl, bank, vs2, st2, m1) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1) ->
    ExecOut(nr, b2, nf, ev, cl, body2, vs2, st2, Iq.Mch.step0(nr, mc, ev, k1, m1))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))) = st5
  out.lift(nr, b1, b2, bound, nf, nf, ev, cl, body, body2, vs, vs2, st, st2, mc, k1, m1, hle, hk1, s3_1,
    Li.le([nf, k1], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}), {==}, erun,
    go(k1)(m1)(pc1)(kc1)(s3_1)(hb1)(hsi1)(at1))

def ins.run.let(+nr: Ck.Rule, nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.let{e, d}, ls, s, fs) == Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Tg.run(nr, nf, d, Nt.Wds.snoc(ls, w), s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.if(+nr: Ck.Rule, nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Nt.Res.if(Ck.State.test(nr, s, o, x, y, ls), u => Tg.run(nr, nf, h, ls, s, fs), u => Tg.run(nr, nf, m, ls, s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.cell(+nr: Ck.Rule, nf: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.cell{t, es, d}, ls, s, fs) == Nt.Res.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Tg.run(nr, nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.store(+nr: Ck.Rule, nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.store{a, i, e, d}, ls, s, fs) == Nt.Res.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, nf, d, ls, s2, fs)))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.set(+nr: Ck.Rule, nf: Nat, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.set{i, e, d}, ls, s, fs) == Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Tg.run(nr, nf, d, ls, Nt.State.set(s, i, w), fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.put(+nr: Ck.Rule, nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.put{a, x, e, d}, ls, s, fs) == Nt.Res.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), p => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, p, b), s2 => Tg.run(nr, nf, d, ls, s2, fs)))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.grow(+nr: Ck.Rule, nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.grow{e, d}, ls, s, fs) == Nt.Res.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Tg.run(nr, nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_get(+nr: Ck.Rule, nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.flat_get{e, d}, ls, s, fs) == Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Tg.run(nr, nf, d, Nt.Wds.snoc(ls, w), s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_set(+nr: Ck.Rule, nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.flat_set{a, e, d}, ls, s, fs) == Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Tg.run(nr, nf, d, ls, s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_grow(+nr: Ck.Rule, nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.flat_grow{e, d}, ls, s, fs) == Nt.Res.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Tg.run(nr, nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.ret(+nr: Ck.Rule, nf: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.ret{e}, ls, s, fs) == Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Ho.done(w, s)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.trap(+nr: Ck.Rule, nf: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, Nt.Ins.trap{}, ls, s, fs) == Nt.Res.trap{} : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.fix.none(+nr: Ck.Rule, nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins,
  +ls: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +oks: List<&2, Bool>,
  h: {Iq.TestRun(nr, o, x, y, ls, st) == None{} : Maybe<&2, Bool>}) ->
  {TagRun(nr, nf, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, st, ev, oks) == Nt.Res.wrong{} : Nt.Res}:
  match nf:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Iq.ExpRun(nr, a, ls, st), w => TagRun(nr, 0n, d, Nt.Wds.snoc(ls, w), st, ev, oks), _ => Nt.Res.more{}),
        Iq.TestRun(nr, o, x, y, ls, st), None{}, h)
    case 1n+p:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Iq.ExpRun(nr, a, ls, st), w => TagRun(nr, 1n+p, d, Nt.Wds.snoc(ls, w), st, ev, oks),
        _ => Nt.Res.words(Iq.ExpsRun(nr, es, ls, st), +ws0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws0)),
          b => Ho.need(Iq.InsRun(nr, p, b, ws0, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, I.Env.fs(ev)))))),
        Iq.TestRun(nr, o, x, y, ls, st), None{}, h)

def ins.run.fix.true(+nr: Ck.Rule, nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins,
  +ls: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +oks: List<&2, Bool>,
  h: {Iq.TestRun(nr, o, x, y, ls, st) == Some{True{}} : Maybe<&2, Bool>}) ->
  {TagRun(nr, nf, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, st, ev, oks) ==
   Nt.Res.word(Iq.ExpRun(nr, a, ls, st), w => TagRun(nr, nf, d, Nt.Wds.snoc(ls, w), st, ev, oks)) : Nt.Res}:
  match nf:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Iq.ExpRun(nr, a, ls, st), w => TagRun(nr, 0n, d, Nt.Wds.snoc(ls, w), st, ev, oks), _ => Nt.Res.more{}),
        Iq.TestRun(nr, o, x, y, ls, st), Some{True{}}, h)
    case 1n+p:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Iq.ExpRun(nr, a, ls, st), w => TagRun(nr, 1n+p, d, Nt.Wds.snoc(ls, w), st, ev, oks),
        _ => Nt.Res.words(Iq.ExpsRun(nr, es, ls, st), +ws0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws0)),
          b => Ho.need(Iq.InsRun(nr, p, b, ws0, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, I.Env.fs(ev)))))),
        Iq.TestRun(nr, o, x, y, ls, st), Some{True{}}, h)

def GoSnoc(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +d_ins: Nt.Ins, +r: Cd.Out, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +mc: I.Mch) -> Type:
  @+w: Nt.Wd -> @+st2: I.St -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> @+gs1: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(I.Mch.m(mc), m1) -> I.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w), m1, pc1, kc1) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w), st2, m1) -> Own.AtF(ev, cl, bank, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1) ->
    ExecOut(nr, Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), nf, ev, cl, d_ins, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1))

def GoSame(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +d_ins: Nt.Ins, +r: Cd.Out, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +mc: I.Mch) -> Type:
  @+st2: I.St -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Kq.Same3(I.Mch.m(mc), m1) -> I.PostOut(ev, Cd.Ins.code(d_ins, Nv.Wds.length(vs), r), m1, pc1, kc1) ->
    Own.SI(ev, cl, bank, vs, st2, m1) -> Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1) ->
    ExecOut(nr, Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), nf, ev, cl, d_ins, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1))

def GoCallee(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +u: Nat) -> Type:
  @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 -> @+f0: Nt.Fn -> @+ar: Nat -> {Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>} ->
    Iq.EnvOk(nr, ev, Own.Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev))) ->
    I.CodeOk(I.Env.at(ev, Nt.Fn.rt{u}), body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, ws_args, m1, U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev))) ->
    I.SI(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st, m1) ->
    I.AtF(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, Iq.Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1)) ->
    Iq.ExecOut(nr, Iq.InsBound(hp, p, body_f, I.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), body_f, ws_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1))

def GoMark(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +u: Nat) -> Type:
  {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == True{} : Bool} -> @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+to_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 -> @+f0: Nt.Fn -> @+ar: Nat ->
    {Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>} -> Re.Place.at(I.Env.n(ev), Nt.Fn.rt{u}, at_f) -> Ly.Lead(Nt.Fn.rt{u}, m1, at_f, to_f) ->
    Iq.EnvOk(nr, ev, Own.Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev))) ->
    I.CodeOk(I.Env.at(ev, Nt.Fn.rt{u}), body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, ws_args, m1, U32.add(to_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev))) ->
    I.SI(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st, m1) ->
    I.AtF(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, Iq.Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1)) ->
    Iq.MarkOut(nr, Iq.CalBound(hp, p, I.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), u, body_f, ws_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1))

def exec.let.of(+nr: Ck.Rule, +hp: Nat, me: Maybe<&2, Nt.Wd>, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {Iq.ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw: I.Iwo(ev, Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.let{e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.let{e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.let{e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.let{e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.let{e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.let(nr, nf, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            Iq.ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+w} +esome:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +_tu11 = Ex.out.top.exp(e, t, t, d0)
      +h1t = I.le2.fst(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0)), Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0)), _tu11)
      +hdt = I.le2.snd(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0)), Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0)), _tu11)
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0)), I.Env.top(ev), h1t, htop_o)
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0)), I.Env.top(ev), hdt, htop_o)
      +_tu12 = Isq.step.let(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank,
        e, w, d0, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
        hvs_top, htop_o, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hve, esome, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(nr, Ex.Exp.budget(e), ev, cl, bank, Nt.Wds.snoc(vs, w), st, d0, d0, mc, _tu12)
      st5 = iwo_step5.st(nr, Ex.Exp.budget(e), ev, cl, bank, Nt.Wds.snoc(vs, w), st, d0, d0, mc, _tu12)
      step5.to_out(nr, Ex.Exp.budget(e), Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, Nt.Ins.let{e, d_ins}, I.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.let{e, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w), st, st, d0, mc, K.le.refl(Iq.InsBound(hp, nf, Nt.Ins.let{e, d_ins}, I.Env.fs(ev))),
        +oks => Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.let{e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w0 => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w0), st, ev, oks)),
          TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks),
          ins.run.let(nr, nf, e, d_ins, vs, I.St.nt(st, ev, oks), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w0 => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w0), st, ev, oks)),
            Iq.ExpRun(nr, e, vs, st), Some{w}, esome)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 =>
          go_d(w)(st)(k1)(m1)(pc1)(kc1)(I.Mch.gs(mc))(s3)(I.post.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, hvs1, htd, hiw_d, hb1))(hsi1)(at1))

def exec.if.branch(+nr: Ck.Rule, +hp: Nat, res: Bool, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch,
  +evx: {Iq.ExpRun(nr, x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {Iq.ExpRun(nr, y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +evt: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +ht_h0: I.BTop(ev, Cd.Ins.code(h_ins, Nv.Wds.length(vs), Cd.Ins.code(m_ins, Nv.Wds.length(vs), r))),
  +hiw_h0: I.Iwo(ev, Cd.Ins.code(h_ins, Nv.Wds.length(vs), Cd.Ins.code(m_ins, Nv.Wds.length(vs), r))),
  st5: Step5R(nr, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st,
    Bool.pick(Cd.Out, res, Cd.Ins.code(h_ins, Nv.Wds.length(vs), Cd.Ins.code(m_ins, Nv.Wds.length(vs), r)),
      Cd.Ins.code(m_ins, Nv.Wds.length(vs), r)), mc),
  go_h: GoSame(nr, hp, nf, h_ins, Cd.Ins.code(m_ins, Nv.Wds.length(vs), r), ev, cl, bank, vs, mc),
  go_m: GoSame(nr, hp, nf, m_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc):
  match res evt st5:
    case True{} +et st0:
      +t = Nv.Wds.length(vs)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      +h0 = Cd.Ins.code(h_ins, t, Cd.Ins.code(m_ins, t, r))
      +et_st = Iq.test.run.eq(nr, o, x, y, vs, st, xw, yw, Some{True{}}, evx, evy, et)
      step5.to_out(nr, bt, Iq.InsBound(hp, nf, h_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, I.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.if{o, x, y, h_ins, m_ins}, h_ins, vs, vs, st, st, h0, mc,
        Ct.le.add(bt, bt, Iq.InsBound(hp, nf, h_ins, I.Env.fs(ev)), Nat.max(Iq.InsBound(hp, nf, h_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, m_ins, I.Env.fs(ev))),
          K.le.refl(bt), Mx.max.l(Iq.InsBound(hp, nf, h_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, m_ins, I.Env.fs(ev)))),
        +oks => Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, oks),
          Nt.Res.if(Iq.TestRun(nr, o, x, y, vs, st), _ => TagRun(nr, nf, h_ins, vs, st, ev, oks), _ => TagRun(nr, nf, m_ins, vs, st, ev, oks)),
          TagRun(nr, nf, h_ins, vs, st, ev, oks),
          ins.run.if(nr, nf, o, x, y, h_ins, m_ins, vs, I.St.nt(st, ev, oks), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => TagRun(nr, nf, h_ins, vs, st, ev, oks), _ => TagRun(nr, nf, m_ins, vs, st, ev, oks)),
            Iq.TestRun(nr, o, x, y, vs, st), Some{True{}}, et_st)),
        st0, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_h(st)(k1)(m1)(pc1)(kc1)(s3)((ht_h0, (hiw_h0, hb1)))(hsi1)(at1))
    case False{} +ef st0:
      +t = Nv.Wds.length(vs)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      +m0 = Cd.Ins.code(m_ins, t, r)
      +h0 = Cd.Ins.code(h_ins, t, m0)
      +ef_st = Iq.test.run.eq(nr, o, x, y, vs, st, xw, yw, Some{False{}}, evx, evy, ef)
      +ht_m0 = K.le.trans(Ex.Out.top(m0), Ex.Out.top(h0), I.Env.top(ev), Is.out.top.ins_code.ge(h_ins, t, m0), ht_h0)
      +hiw_m0 = Is.iwo.drop_ins_code(h_ins, t, m0, I.Env.n(ev), hiw_h0)
      step5.to_out(nr, bt, Iq.InsBound(hp, nf, m_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, I.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.if{o, x, y, h_ins, m_ins}, m_ins, vs, vs, st, st, m0, mc,
        Ct.le.add(bt, bt, Iq.InsBound(hp, nf, m_ins, I.Env.fs(ev)), Nat.max(Iq.InsBound(hp, nf, h_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, m_ins, I.Env.fs(ev))),
          K.le.refl(bt), Mx.max.r(Iq.InsBound(hp, nf, h_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, m_ins, I.Env.fs(ev)))),
        +oks => Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, oks),
          Nt.Res.if(Iq.TestRun(nr, o, x, y, vs, st), _ => TagRun(nr, nf, h_ins, vs, st, ev, oks), _ => TagRun(nr, nf, m_ins, vs, st, ev, oks)),
          TagRun(nr, nf, m_ins, vs, st, ev, oks),
          ins.run.if(nr, nf, o, x, y, h_ins, m_ins, vs, I.St.nt(st, ev, oks), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => TagRun(nr, nf, h_ins, vs, st, ev, oks), _ => TagRun(nr, nf, m_ins, vs, st, ev, oks)),
            Iq.TestRun(nr, o, x, y, vs, st), Some{False{}}, ef_st)),
        st0, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_m(st)(k1)(m1)(pc1)(kc1)(s3)((ht_m0, (hiw_m0, hb1)))(hsi1)(at1))

def exec.if.test(+nr: Ck.Rule, +hp: Nat, mt: Maybe<&2, Bool>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emt: {Nt.Test.run(o, xw, yw) == mt : Maybe<&2, Bool>},
  +evx: {Iq.ExpRun(nr, x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {Iq.ExpRun(nr, y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_h: GoSame(nr, hp, nf, h_ins, Cd.Ins.code(m_ins, Nv.Wds.length(vs), r), ev, cl, bank, vs, mc),
  go_m: GoSame(nr, hp, nf, m_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc):
  match mt emt:
    case None{} enone:
      +ew = Iq.test.run.eq(nr, o, x, y, vs, st, xw, yw, None{}, evx, evy, enone)
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, Nil{}),
          Nt.Res.if(Iq.TestRun(nr, o, x, y, vs, st), _ => TagRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => TagRun(nr, nf, m_ins, vs, st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.if(nr, nf, o, x, y, h_ins, m_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => TagRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => TagRun(nr, nf, m_ins, vs, st, ev, Nil{})),
            Iq.TestRun(nr, o, x, y, vs, st), None{}, ew)))
    case Some{+res} +eres:
      +t = Nv.Wds.length(vs)
      +m0 = Cd.Ins.code(m_ins, t, r)
      +h0 = Cd.Ins.code(h_ins, t, m0)
      +_tu13 = Isq.step.test(Iq.Host(nr), o, x, y, h0, m0, xw, yw, res, I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st),
        vs, Own.Cal.saved(cl), bank, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
        Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
        hvo, hvx, hvy, evx, evy, eres, hiw, hsi, Is.peel.ins_code(h_ins, t, m0), hb, at)
      +hiw_h0 = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st, h0, Bool.pick(Cd.Out, res, h0, m0), mc, _tu13)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st, h0, Bool.pick(Cd.Out, res, h0, m0), mc, _tu13)
      exec.if.branch(nr, hp, res, nf, o, x, y, h_ins, m_ins, r, xw, yw, ev, cl, bank, vs, st, mc, evx, evy, eres,
        I.top.of_test(ev, o, x, y, t, h0, m0, htop_o), hiw_h0, st5, go_h, go_m)

def exec.if.of(+nr: Ck.Rule, +hp: Nat, mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emx: {Iq.ExpRun(nr, x, vs, st) == mx : Maybe<&2, Nt.Wd>}, emy: {Iq.ExpRun(nr, y, vs, st) == my : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_h: GoSame(nr, hp, nf, h_ins, Cd.Ins.code(m_ins, Nv.Wds.length(vs), r), ev, cl, bank, vs, mc),
  go_m: GoSame(nr, hp, nf, m_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc):
  match mx my emx emy:
    case None{} _ ex _:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, Nil{}),
          Nt.Res.if(Iq.TestRun(nr, o, x, y, vs, st), _ => TagRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => TagRun(nr, nf, m_ins, vs, st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.if(nr, nf, o, x, y, h_ins, m_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.if(Nt.Exp.test.run(o, z, Iq.ExpRun(nr, y, vs, st)), _ => TagRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => TagRun(nr, nf, m_ins, vs, st, ev, Nil{})),
            Iq.ExpRun(nr, x, vs, st), None{}, ex)))
    case Some{+xw} None{} ex ey:
      +et = K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, a => b => Nt.Exp.test.run(o, a, b),
        Iq.ExpRun(nr, x, vs, st), Some{xw}, Iq.ExpRun(nr, y, vs, st), None{}, ex, ey)
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, Nil{}),
          Nt.Res.if(Iq.TestRun(nr, o, x, y, vs, st), _ => TagRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => TagRun(nr, nf, m_ins, vs, st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.if(nr, nf, o, x, y, h_ins, m_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => TagRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => TagRun(nr, nf, m_ins, vs, st, ev, Nil{})),
            Iq.TestRun(nr, o, x, y, vs, st), None{}, et)))
    case Some{+xw} Some{+yw} ex ey:
      exec.if.test(nr, hp, Nt.Test.run(o, xw, yw), nf, o, x, y, h_ins, m_ins, r, xw, yw, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, ex, ey, eo, hvs_top, htop_o, hvo, hvx, hvy, hiw, hsi, hb, at, go_h, go_m)

def exec.cell.ok(+nr: Ck.Rule, +hp: Nat, ok: Bool, +nf: Nat, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +vals: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)) && Iq.Room(ct, vals, h, pg) == ok : Bool},
  +evws: {Iq.ExpsRun(nr, es, vs, I.St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hv: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi: Own.SI(ev, cl, bank, vs, I.St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, I.St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}, mc):
  match ok eok:
    case False{} ef:
      +st : I.St = I.St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, TagRun(nr, nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), xs0 => Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
          Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, Nil{}), ct, vals), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.cell(nr, nf, ct, es, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
            Iq.ExpsRun(nr, es, vs, st), Some{vals}, evws),
          Iq.made(nr, False{}, ct, vals, h, ws, gs_rest, pg, Md.Max(I.Env.most(ev)), Nil{}, w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)), ef)))
    case True{} +et:
      +ek = K.and.r(Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)), Iq.Room(ct, vals, h, pg), et)
      +hq = Iq.cell.host(nr, ct, h, K.and.l(Ck.Fork.ok(nr, ct, h), Ck.Puts.ok(nr, h, List.length(&2, Nt.Wd, vals)), K.and.l(Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)), Iq.Room(ct, vals, h, pg), et)))
      +st : I.St = I.St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +h12 = K.and.l(Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), Nt.Cell.fits(ct, Nv.Wds.length(vals), vals), ek)
      +hfits = K.and.r(Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), Nt.Cell.fits(ct, Nv.Wds.length(vals), vals), ek)
      +hgt1 = K.and.l(Nat.is_lt(1n, h), Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), h12)
      +hlen = K.and.r(Nat.is_lt(1n, h), Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), h12)
      +_tu14 = Isq.exps.runs.eval(Iq.Host(nr), es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vals, evws)
      +elen_v = Iq.exps_eval.len(nr, es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, _tu14)
      +hev = Iq.exps_eval.ev(nr, es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, _tu14)
      +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, t, d0)
      +ht_gn = K.le.trans(Ex.Out.top(gnew), Ex.Out.top(Cd.Cell.put(ct, es, t, d0)), I.Env.top(ev), Is.out.top.cell_fields.ge(ct, es, t, gnew), htop_o)
      +_tu15 = Is.out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, t, d0)
      +g1 = I.le2.fst(1n+t, Ex.Out.top(gnew), Ex.Out.top(d0), Ex.Out.top(gnew), _tu15)
      +gd = I.le2.snd(1n+t, Ex.Out.top(gnew), Ex.Out.top(d0), Ex.Out.top(gnew), _tu15)
      +w_out : Nt.Wd = Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}
      +st2 : I.St = I.St{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg}
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(gnew), I.Env.top(ev), g1, ht_gn)
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(gnew), I.Env.top(ev), gd, ht_gn)
      +_tu16 = Isq.step.cell(Iq.Host(nr), ct, es, vals, I.Env.n(ev), I.Env.top(ev), ws, h, gs_rest, pg, vs, Own.Cal.saved(cl), bank, d0,
        I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
        hvs_top, htop_o, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
        hv, elen_v, hev, hgt1, hlen, hfits, hiw, hsi, hb, at, hq, K.and.r(Ck.Fork.ok(nr, ct, h), Ck.Puts.ok(nr, h, List.length(&2, Nt.Wd, vals)), K.and.l(Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)), Iq.Room(ct, vals, h, pg), et)))
      +hiw_d = iwo_step5.iwo(nr, Is.CellBudget(es), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, d0, d0, mc, _tu16)
      st5 = iwo_step5.st(nr, Is.CellBudget(es), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, d0, d0, mc, _tu16)
      step5.to_out(nr, Is.CellBudget(es), Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.cell{ct, es, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, d0, mc, K.le.refl(Iq.InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, I.Env.fs(ev))),
        +oks => K.trans3(Nt.Res, TagRun(nr, nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, oks),
          Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), xs0 => Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, oks), ct, xs0), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
          Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, oks), ct, vals), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
          TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, oks),
          ins.run.cell(nr, nf, ct, es, d_ins, vs, I.St.nt(st, ev, oks), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, oks), ct, xs0), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
            Iq.ExpsRun(nr, es, vs, st), Some{vals}, evws),
          Iq.made(nr, True{}, ct, vals, h, ws, gs_rest, pg, Md.Max(I.Env.most(ev)), oks, w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)), et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 =>
          go_d(w_out)(st2)(k1)(m1)(pc1)(kc1)(I.Mch.gs(mc))(s3)(I.post.snoc(ev, d_ins, r, vs, w_out, m1, pc1, kc1, hvs1, htd, hiw_d, hb1))(hsi1)(at1))

def exec.cell.of(+nr: Ck.Rule, +hp: Nat, mws: Maybe<&2, List<&2, Nt.Wd>>, +nf: Nat, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +emws: {Iq.ExpsRun(nr, es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hv: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), xs0 => Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.cell(nr, nf, ct, es, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
            Iq.ExpsRun(nr, es, vs, st), None{}, enone)))
    case Some{+vals} +evws:
      I.with.split2(Nat, List<&2, Nt.Wd>, h => gs_rest => {I.St.gs_r(st) == Con{Nt.Wd.adr{h}, gs_rest} : List<&2, Nt.Wd>},
        {Ck.State.cell(nr, I.St.nt(st, ev, Nil{}), ct, vals) == Nt.Made.wrong{} : Nt.Made},
        ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc),
        Iq.state.cell.gs.split(nr, I.St.gs_r(st), I.St.ws(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}, ct, vals),
        +h => +gs_rest => +egs =>
          +est : {st == I.St{I.St.ws(st), Con{Nt.Wd.adr{h}, gs_rest}, I.St.pg(st)} : I.St} =
            Equal.trans(I.St, st, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, I.St{I.St.ws(st), Con{Nt.Wd.adr{h}, gs_rest}, I.St.pg(st)},
              I.st.eta(st), Equal.cong(List<&2, Nt.Wd>, I.St, g => I.St{I.St.ws(st), g, I.St.pg(st)}, I.St.gs_r(st), Con{Nt.Wd.adr{h}, gs_rest}, egs))
          %Equal.sym(I.St, st, I.St{I.St.ws(st), Con{Nt.Wd.adr{h}, gs_rest}, I.St.pg(st)}, est) :
            ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, _, mc)
          exec.cell.ok(nr, hp, Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)) && Iq.Room(ct, vals, h, I.St.pg(st)),
            nf, ct, es, d_ins, r, vals, h, gs_rest, ev, cl, bank, vs, I.St.ws(st), I.St.pg(st), mc, pc, kc, d, {==},
            (%est : {Iq.ExpsRun(nr, es, vs, _) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>}; evws),
            eo, hvs_top, htop_o, hv, hiw, (%est : Own.SI(ev, cl, bank, vs, _, I.Mch.m(mc)); hsi), hb, at, go_d),
        er =>
          out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc,
            K.trans3(Nt.Res, TagRun(nr, nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, Nil{}),
              Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), xs0 => Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
              Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, Nil{}), ct, vals), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
              Nt.Res.wrong{}, ins.run.cell(nr, nf, ct, es, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
              Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Ck.State.cell(nr, I.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                Iq.ExpsRun(nr, es, vs, st), Some{vals}, evws),
              Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
                Ck.State.cell(nr, I.St.nt(st, ev, Nil{}), ct, vals), Nt.Made.wrong{}, er))))

def exec.store.ok(+nr: Ck.Rule, +hp: Nat, ok: Bool, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +b: Nat, +ew: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Ck.Put.ok(nr, b) && Iq.Has(b, I.St.pg(st)) == ok : Bool},
  +eva: {Iq.ExpRun(nr, a, vs, st) == Some{aw} : Maybe<&2, Nt.Wd>}, +eplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +eve: {Iq.ExpRun(nr, e, vs, st) == Some{ew} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), Nt.Wd.plus(Some{aw}, i), Some{b},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Iq.ExpRun(nr, a, vs, st), Some{aw}, eva), eplus)
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, TagRun(nr, nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), b0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b0, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
          Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b, ew), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.store(nr, nf, a, i, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b0, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
            Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), Some{b}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
            Iq.ExpRun(nr, e, vs, st), Some{ew}, eve),
          Iq.stored(nr, False{}, b, ew, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}, s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)), ef)))
    case True{} +et:
      +ek = K.and.r(Ck.Put.ok(nr, b), Iq.Has(b, I.St.pg(st)), et)
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), Nt.Wd.plus(Some{aw}, i), Some{b},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Iq.ExpRun(nr, a, vs, st), Some{aw}, eva), eplus)
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +u = Cd.Exp.next(a, False{}, t)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), i, d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.need(e, True{}, u, p1)), I.Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, True{}, u, p1))); Is.out.top.need.ge(e, True{}, u, p1)),
        K.le.trans(Ex.Out.top(Cd.Exp.need(e, True{}, u, p1)), Ex.Out.top(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, t, r)), I.Env.top(ev), Is.out.top.need.ge(a, False{}, t, Cd.Exp.need(e, True{}, u, p1)), htop_o))
      +st2 = I.St.set_ws(st, Nt.Wds.set(I.St.ws(st), b, ew))
      +_tu18 = Isq.step.store(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank,
        a, i, e, aw, b, ew, d0, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
        Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
        hva, hve, eva, eve, eplus, K.and.l(Nt.Mem.has(b, I.St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), ek),
        I.bool.not_eq.false(b, K.and.r(Nt.Mem.has(b, I.St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), ek)), hiw, hsi, hb, at, K.and.l(Ck.Put.ok(nr, b), Iq.Has(b, I.St.pg(st)), et))
      +hiw_d = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu18)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu18)
      step5.to_out(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.store{a, i, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(Iq.InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, I.Env.fs(ev))),
        +oks => K.trans4(Nt.Res, TagRun(nr, nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, oks),
          Nt.Res.adr(Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), b0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, oks), b0, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, oks), b, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
          Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, oks), b, ew), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
          TagRun(nr, nf, d_ins, vs, st2, ev, oks), ins.run.store(nr, nf, a, i, e, d_ins, vs, I.St.nt(st, ev, oks), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, oks), b0, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
            Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), Some{b}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, oks), b, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
            Iq.ExpRun(nr, e, vs, st), Some{ew}, eve),
          Iq.stored(nr, True{}, b, ew, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), oks, s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)), et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def exec.store.e(+nr: Ck.Rule, +hp: Nat, me: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +b: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {Iq.ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eva: {Iq.ExpRun(nr, a, vs, st) == Some{aw} : Maybe<&2, Nt.Wd>}, +eplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), Nt.Wd.plus(Some{aw}, i), Some{b},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Iq.ExpRun(nr, a, vs, st), Some{aw}, eva), eplus)
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, TagRun(nr, nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), b0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b0, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.store(nr, nf, a, i, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b0, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
            Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), Some{b}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
            Iq.ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+ew} eve:
      exec.store.ok(nr, hp, Ck.Put.ok(nr, b) && Iq.Has(b, I.St.pg(st)), nf, a, i, e, d_ins, r, aw, b, ew, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eva, eplus, eve, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d)

def exec.store.plus(+nr: Ck.Rule, +hp: Nat, mp: Maybe<&2, Nat>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emp: {Nt.Wd.plus(Some{aw}, i) == mp : Maybe<&2, Nat>}, +eva: {Iq.ExpRun(nr, a, vs, st) == Some{aw} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match mp emp:
    case None{} enone:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), Nt.Wd.plus(Some{aw}, i), None{},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Iq.ExpRun(nr, a, vs, st), Some{aw}, eva), enone)
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), b0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b0, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.store(nr, nf, a, i, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b0, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
            Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), None{}, ep)))
    case Some{+b} eplus:
      exec.store.e(nr, hp, Iq.ExpRun(nr, e, vs, st), nf, a, i, e, d_ins, r, aw, b, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eva, eplus, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d)

def exec.store.of(+nr: Ck.Rule, +hp: Nat, ma: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  ema: {Iq.ExpRun(nr, a, vs, st) == ma : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match ma ema:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(Iq.ExpRun(nr, a, vs, st), i), b0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b0, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.store(nr, nf, a, i, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.adr(Nt.Wd.plus(z, i), b0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, I.St.nt(st, ev, Nil{}), b0, w), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
            Iq.ExpRun(nr, a, vs, st), None{}, enone)))
    case Some{+aw} eva:
      exec.store.plus(nr, hp, Nt.Wd.plus(Some{aw}, i), nf, a, i, e, d_ins, r, aw, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eva, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d)

def exec.set.of(+nr: Ck.Rule, +hp: Nat, me: Maybe<&2, Nt.Wd>, +nf: Nat, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {Iq.ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +hi8: {Va.Reg.is_set(i) == True{} : Bool}, +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.set{i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.set{i, e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.set{i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.set{i, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.set{i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => TagRun(nr, nf, d_ins, vs, I.St.set_gs(st, Nt.Wds.set(I.St.gs_r(st), i, w)), ev, Nil{})),
          Nt.Res.wrong{}, ins.run.set(nr, nf, i, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => TagRun(nr, nf, d_ins, vs, I.St.set_gs(st, Nt.Wds.set(I.St.gs_r(st), i, w)), ev, Nil{})),
            Iq.ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+w} +esome:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +p1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, t), d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, t, r)), I.Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, True{}, t, p1))); Is.out.top.need.ge(e, True{}, t, p1)), htop_o)
      +st2 = I.St.set_gs(st, Nt.Wds.set(I.St.gs_r(st), i, w))
      +_tu19 = Isq.step.set(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank,
        i, e, w, d0, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
        hi8, Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
        hve, esome, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, vs, st2, d0, d0, mc, _tu19)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, vs, st2, d0, d0, mc, _tu19)
      step5.to_out(nr, Nat.add(Ex.Exp.budget(e), 2n), Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, Nt.Ins.set{i, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.set{i, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(Iq.InsBound(hp, nf, Nt.Ins.set{i, e, d_ins}, I.Env.fs(ev))),
        +oks => Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.set{i, e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w0 => TagRun(nr, nf, d_ins, vs, I.St.set_gs(st, Nt.Wds.set(I.St.gs_r(st), i, w0)), ev, oks)),
          TagRun(nr, nf, d_ins, vs, st2, ev, oks), ins.run.set(nr, nf, i, e, d_ins, vs, I.St.nt(st, ev, oks), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w0 => TagRun(nr, nf, d_ins, vs, I.St.set_gs(st, Nt.Wds.set(I.St.gs_r(st), i, w0)), ev, oks)),
            Iq.ExpRun(nr, e, vs, st), Some{w}, esome)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def exec.put.ok(+nr: Ck.Rule, +hp: Nat, ok: Bool, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Ck.Byte.ok(nr, b) && Iq.Has(b, I.St.pg(st)) == ok : Bool},
  +eva: {Iq.ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {Iq.ExpRun(nr, x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +eve: {Iq.ExpRun(nr, e, vs, st) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +eraw: {Nt.Raw.put(j, Nt.Mem.get(I.St.ws(st), b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      +ep = Iq.put.place.eq(nr, a, x, vs, st, a0, off, b, j, eva, evx, epl)
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.put(nr, nf, a, x, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          K.trans4(Nt.Res,
            Nt.Res.place(Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
            Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
            Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), Nt.Place{b, j}, byte), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
            Nt.Res.state(Ck.State.byte(nr, I.St.nt(st, ev, Nil{}), b, w_new), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
              Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), Some{Nt.Place{b, j}}, ep),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
              Iq.ExpRun(nr, e, vs, st), Some{Nt.Wd.word{8n, byte}}, eve),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Ck.State.put.of(nr, z, I.St.nt(st, ev, Nil{}), b), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
              Nt.Raw.put(j, Nt.Mem.get(I.St.ws(st), b), byte), Some{w_new}, eraw),
            Iq.stored.byte(nr, False{}, b, w_new, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}, s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)), ef))))
    case True{} +et:
      +ek = K.and.r(Ck.Byte.ok(nr, b), Iq.Has(b, I.St.pg(st)), et)
      +ep = Iq.put.place.eq(nr, a, x, vs, st, a0, off, b, j, eva, evx, epl)
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +u = Cd.Exp.next(a, True{}, t)
      +ok2 = Cd.Exp.ok2(a, True{}, t)
      +p2 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0n, d0)
      +n2 = Cd.Exp.need(e, True{}, 1n+t, p2)
      +g1 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2)
      +nx = Cd.Exp.need(x, ok2, u, g1)
      +ht_g1 = K.le.trans(Ex.Out.top(g1), Ex.Out.top(nx), I.Env.top(ev), Is.out.top.need.ge(x, ok2, u, g1),
        K.le.trans(Ex.Out.top(nx), Ex.Out.top(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, t, r)), I.Env.top(ev), Is.out.top.need.ge(a, True{}, t, nx), htop_o))
      +ht_n2 = K.le.trans(Ex.Out.top(n2), Ex.Out.top(g1), I.Env.top(ev),
        K.p2.snd(Li.Le(1n+t, Ex.Out.top(g1)), Li.Le(Ex.Out.top(n2), Ex.Out.top(g1)), Is.out.top.give.ge(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2)), ht_g1)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(n2), I.Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0, Cd.Word32.k{0}}) : Li.Le(_, Ex.Out.top(n2)); Is.out.top.need.ge(e, True{}, 1n+t, p2)), ht_n2)
      +st2 = I.St.set_ws(st, Nt.Wds.set(I.St.ws(st), b, w_new))
      +_tu20 = Isq.step.put(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank,
        a, x, e, a0, off, b, j, byte, w_new, d0, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
        Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
        hva, hvx, hve, eva, evx, eve, epl, K.and.l(Nt.Mem.has(b, I.St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), ek),
        I.bool.not_eq.false(b, K.and.r(Nt.Mem.has(b, I.St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), ek)), eraw, hiw, hsi, hb, at, K.and.l(Ck.Byte.ok(nr, b), Iq.Has(b, I.St.pg(st)), et))
      +hiw_d = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), ev, cl, bank, vs, st2, d0, d0, mc, _tu20)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), ev, cl, bank, vs, st2, d0, d0, mc, _tu20)
      step5.to_out(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))),
        Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.put{a, x, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(Iq.InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, I.Env.fs(ev))),
        +oks => Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, oks),
          Nt.Res.place(Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, oks), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
          TagRun(nr, nf, d_ins, vs, st2, ev, oks), ins.run.put(nr, nf, a, x, e, d_ins, vs, I.St.nt(st, ev, oks), I.Env.fs(ev)),
          K.trans4(Nt.Res,
            Nt.Res.place(Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, oks), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
            Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, oks), Nt.Place{b, j}, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
            Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, oks), Nt.Place{b, j}, byte), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
            Nt.Res.state(Ck.State.byte(nr, I.St.nt(st, ev, oks), b, w_new), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
            TagRun(nr, nf, d_ins, vs, st2, ev, oks),
            Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, oks), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
              Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), Some{Nt.Place{b, j}}, ep),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, oks), Nt.Place{b, j}, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
              Iq.ExpRun(nr, e, vs, st), Some{Nt.Wd.word{8n, byte}}, eve),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Ck.State.put.of(nr, z, I.St.nt(st, ev, oks), b), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
              Nt.Raw.put(j, Nt.Mem.get(I.St.ws(st), b), byte), Some{w_new}, eraw),
            Iq.stored.byte(nr, True{}, b, w_new, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), oks, s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)), et))),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def exec.put.raw(+nr: Ck.Rule, +hp: Nat, mr: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n),
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emr: {Nt.Raw.put(j, Nt.Mem.get(I.St.ws(st), b), byte) == mr : Maybe<&2, Nt.Wd>},
  +eva: {Iq.ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {Iq.ExpRun(nr, x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +eve: {Iq.ExpRun(nr, e, vs, st) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match mr emr:
    case None{} enone:
      +ep = Iq.put.place.eq(nr, a, x, vs, st, a0, off, b, j, eva, evx, epl)
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, TagRun(nr, nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
          Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
          Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), Nt.Place{b, j}, byte), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.put(nr, nf, a, x, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
            Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), Some{Nt.Place{b, j}}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
            Iq.ExpRun(nr, e, vs, st), Some{Nt.Wd.word{8n, byte}}, eve),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Ck.State.put.of(nr, z, I.St.nt(st, ev, Nil{}), b), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
            Nt.Raw.put(j, Nt.Mem.get(I.St.ws(st), b), byte), None{}, enone)))
    case Some{+w_new} eraw:
      exec.put.ok(nr, hp, Ck.Byte.ok(nr, b) && Iq.Has(b, I.St.pg(st)), nf, a, x, e, d_ins, r, a0, off, b, j, byte, w_new,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eva, evx, epl, eve, eraw, eo, hvs_top, htop_o, hva, hvx, hve, hiw, hsi, hb, at, go_d)

def exec.put.e(+nr: Ck.Rule, +hp: Nat, pl: Nt.Place, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  sp: Either<&2, &2, Sigma<&2, &2, Word(8n), byte => {Iq.ExpRun(nr, e, vs, st) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>}>,
    {Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), Nt.Place.of(off, a0), by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))) == Nt.Res.wrong{} : Nt.Res}>,
  epl: {Nt.Place.of(off, a0) == pl : Nt.Place},
  +eva: {Iq.ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {Iq.ExpRun(nr, x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match pl sp epl:
    case Nt.Place{+b, +j} Inl{Tuple{+byte, eve}} epl0:
      exec.put.raw(nr, hp, Nt.Raw.put(j, Nt.Mem.get(I.St.ws(st), b), byte), nf, a, x, e, d_ins, r, a0, off, b, j, byte,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eva, evx, epl0, eve, eo, hvs_top, htop_o, hva, hvx, hve, hiw, hsi, hb, at, go_d)
    case _ Inr{er} _:
      +ep = K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, u => v => Nt.Wd.place(u, v),
        Iq.ExpRun(nr, a, vs, st), Some{Nt.Wd.adr{a0}}, Iq.ExpRun(nr, x, vs, st), Some{Nt.Wd.num{off}}, eva, evx)
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, TagRun(nr, nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
          Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), Nt.Place.of(off, a0), by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.put(nr, nf, a, x, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
            Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), Some{Nt.Place.of(off, a0)}, ep), er))

def exec.put.of(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, a0 => Sigma<&2, &2, Nat, off => K.P2({Iq.ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}, {Iq.ExpRun(nr, x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)) == None{} : Maybe<&2, Nt.Place>}>,
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match sp:
    case Inl{Tuple{+a0, Tuple{+off, Tuple{eva, evx}}}}:
      exec.put.e(nr, hp, Nt.Place.of(off, a0), nf, a, x, e, d_ins, r, a0, off, ev, cl, bank, vs, st, mc, pc, kc, d,
        I.res.byte.split(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), Nt.Place.of(off, a0), by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
        {==}, eva, evx, eo, hvs_top, htop_o, hva, hvx, hve, hiw, hsi, hb, at, go_d)
    case Inr{ep}:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.put(nr, nf, a, x, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(Iq.ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, I.St.nt(st, ev, Nil{}), p0, by), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))))),
            Nt.Wd.place(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), None{}, ep)))

def ins.run.grow_any(+nr: Ck.Rule, is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Tg.run(nr, nf, I.GrowIns(is_flat, e, d), ls, s, fs) == Nt.Res.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(I.GrowFn(is_flat, s, k), w => s2 => Tg.run(nr, nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match is_flat:
    case False{}: ins.run.grow(nr, nf, e, d, ls, s, fs)
    case True{}: ins.run.flat_grow(nr, nf, e, d, ls, s, fs)

def exec.grow.run(+nr: Ck.Rule, +hp: Nat, +is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +xv: Nat,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch,
  +eve: {Iq.ExpRun(nr, e, vs, st) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hvs1: Li.Le(1n+Nv.Wds.length(vs), I.Env.top(ev)),
  +ht_d0: I.BTop(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
  gst: Ce.P2T(I.Iwo(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
    Isq.GrowStep5(Iq.Host(nr), Nat.add(Ex.Exp.budget(e), Nu.n23()), I.Env.n(ev), I.Env.top(ev), I.St.gs_r(st), vs, Own.Cal.saved(cl), bank, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r),
      I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev),
      oks => I.GrowFn(is_flat, I.St.nt(st, ev, oks), xv))),
  go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, I.GrowIns(is_flat, e, d_ins), I.Env.fs(ev)), nf, ev, cl, I.GrowIns(is_flat, e, d_ins), vs, st, mc):
  (+hiw_d, (+oks1, (+w_out, (+ws2, (+pg2, (+gs1, ((+hgr1, (+ho1, (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))))), emade))))))) = gst
  +st2 : I.St = I.St{ws2, I.St.gs_r(st), pg2}
  out.lift_grow(nr, Nat.add(Ex.Exp.budget(e), Nu.n23()), Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, I.GrowIns(is_flat, e, d_ins), I.Env.fs(ev)),
    nf, ev, cl, I.GrowIns(is_flat, e, d_ins), d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k1, m1, gs1, oks1,
    Iq.grow.bound.le(hp, is_flat, nf, e, d_ins, I.Env.fs(ev)), hk1, s3_1, hgr1, ho1,
    +tail => K.trans3(Nt.Res, TagRun(nr, nf, I.GrowIns(is_flat, e, d_ins), vs, st, ev, List.append(&2, Bool, oks1, tail)),
      Nt.Res.num(Iq.ExpRun(nr, e, vs, st), k => Nt.Res.made(I.GrowFn(is_flat, I.St.nt(st, ev, List.append(&2, Bool, oks1, tail)), k), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
      Nt.Res.made(I.GrowFn(is_flat, I.St.nt(st, ev, List.append(&2, Bool, oks1, tail)), xv), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
      TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, tail),
      ins.run.grow_any(nr, is_flat, nf, e, d_ins, vs, I.St.nt(st, ev, List.append(&2, Bool, oks1, tail)), I.Env.fs(ev)),
      Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.num(z, k => Nt.Res.made(I.GrowFn(is_flat, I.St.nt(st, ev, List.append(&2, Bool, oks1, tail)), k), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
        Iq.ExpRun(nr, e, vs, st), Some{Nt.Wd.num{xv}}, eve),
      Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
        I.GrowFn(is_flat, I.St.nt(st, ev, List.append(&2, Bool, oks1, tail)), xv), Nt.Made{w_out, I.St.nt(st2, ev, tail)}, emade(tail))),
    go_d(w_out)(st2)(k1)(m1)(pc1)(kc1)(gs1)(s3_1)(I.post.snoc(ev, d_ins, r, vs, w_out, m1, pc1, kc1, hvs1, ht_d0, hiw_d, hb1))(hsi1)(at1))

def exec.grow.step(+nr: Ck.Rule, +hp: Nat, is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +xv: Nat,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eve: {Iq.ExpRun(nr, e, vs, st) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(I.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool}, +hask: {Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(I.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(I.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, I.GrowIns(is_flat, e, d_ins), I.Env.fs(ev)), nf, ev, cl, I.GrowIns(is_flat, e, d_ins), vs, st, mc):
  match is_flat htop_o hiw hb:
    case False{} +ht0 +hi0 hb0:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.grow{e, d_ins}, t, r)), I.Env.top(ev), Is.out.top.need.ge(e, False{}, t, g0), ht0)
      +_tu21 = Is.out.top.grow.ge(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +g1 = I.le3.b(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu21)
      +gd = I.le3.c(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu21)
      exec.grow.run(nr, hp, False{}, nf, e, d_ins, r, xv, ev, cl, bank, vs, st, mc, eve,
        K.le.trans(1n+t, Ex.Out.top(g0), I.Env.top(ev), g1, ht_g0), K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), I.Env.top(ev), gd, ht_g0),
        Isq.step.grow(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank, e, xv, d0,
          I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
          Own.env_ok.most(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hask, hvs_top, ht0, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
          hve, eve, hi0, hsi, hb0, at), go_d)
    case True{} +ht0 +hi0 hb0:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_grow{e, d_ins}, t, r)), I.Env.top(ev), Is.out.top.need.ge(e, False{}, t, g0), ht0)
      +_tu22 = Is.out.top.grow.ge(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +g1 = I.le3.b(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu22)
      +gd = I.le3.c(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu22)
      exec.grow.run(nr, hp, True{}, nf, e, d_ins, r, xv, ev, cl, bank, vs, st, mc, eve,
        K.le.trans(1n+t, Ex.Out.top(g0), I.Env.top(ev), g1, ht_g0), K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), I.Env.top(ev), gd, ht_g0),
        Isq.step.flat_grow(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank, e, xv, d0,
          I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
          Own.env_ok.most(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hask, hvs_top, ht0, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
          hve, eve, hi0, hsi, hb0, at), go_d)

def exec.grow.of(+nr: Ck.Rule, +hp: Nat, +is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(I.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool}, +hask: {Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(I.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(I.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, I.GrowIns(is_flat, e, d_ins), I.Env.fs(ev)), nf, ev, cl, I.GrowIns(is_flat, e, d_ins), vs, st, mc):
  I.with.split(Nat, k => {Iq.ExpRun(nr, e, vs, st) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>},
    {Nt.Res.num(Iq.ExpRun(nr, e, vs, st), k => Nt.Res.made(I.GrowFn(is_flat, I.St.nt(st, ev, Nil{}), k), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))) == Nt.Res.wrong{} : Nt.Res},
    ExecOut(nr, Iq.InsBound(hp, nf, I.GrowIns(is_flat, e, d_ins), I.Env.fs(ev)), nf, ev, cl, I.GrowIns(is_flat, e, d_ins), vs, st, mc),
    I.res.num.split(Iq.ExpRun(nr, e, vs, st), k => Nt.Res.made(I.GrowFn(is_flat, I.St.nt(st, ev, Nil{}), k), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
    +xv => +eve => exec.grow.step(nr, hp, is_flat, nf, e, d_ins, r, xv, ev, cl, bank, vs, st, mc, pc, kc, d, eve, eo, hvs_top, htop_o, hve, hask, hiw, hsi, hb, at, go_d),
    er =>
      out.wrong(nr, Iq.InsBound(hp, nf, I.GrowIns(is_flat, e, d_ins), I.Env.fs(ev)), nf, ev, cl, I.GrowIns(is_flat, e, d_ins), vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, I.GrowIns(is_flat, e, d_ins), vs, st, ev, Nil{}),
          Nt.Res.num(Iq.ExpRun(nr, e, vs, st), k => Nt.Res.made(I.GrowFn(is_flat, I.St.nt(st, ev, Nil{}), k), w => s2 => Tg.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.grow_any(nr, is_flat, nf, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)), er)))

def exec.flat_get.ok(+nr: Ck.Rule, +hp: Nat, ok: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +a0: Nat,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))) == ok : Bool},
  +eve: {Iq.ExpRun(nr, e, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, TagRun(nr, nf, Nt.Ins.flat_get{e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, e, vs, st)), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
          Nt.Res.word(Nt.Flat.get.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))), Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), a0), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
          Nt.Res.wrong{}, ins.run.flat_get(nr, nf, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(Nt.Flat.get(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), z), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            Iq.ExpRun(nr, e, vs, st), Some{Nt.Wd.adr{a0}}, eve),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.word(Nt.Flat.get.if(k, Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), a0), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, t, r)), I.Env.top(ev), Is.out.top.need.ge(e, True{}, t, g0), htop_o)
      +_tu23 = Is.out.top.give.ge(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0)
      +g1 = I.le2.fst(1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu23)
      +gd = I.le2.snd(1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu23)
      +w_out = Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(I.St.ws(st), Nt.Flat.at())), a0), Nt.Flat.word())
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(g0), I.Env.top(ev), g1, ht_g0)
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), I.Env.top(ev), gd, ht_g0)
      +_tu24 = Isq.step.flat_get(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank,
        e, a0, w_out, d0, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
        hvs_top, htop_o, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hve, eve, et, {==}, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st, d0, d0, mc, _tu24)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st, d0, d0, mc, _tu24)
      step5.to_out(nr, Nat.add(Ex.Exp.budget(e), 2n), Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, I.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.flat_get{e, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st, d0, mc, K.le.refl(Iq.InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, I.Env.fs(ev))),
        +oks => K.trans3(Nt.Res, TagRun(nr, nf, Nt.Ins.flat_get{e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, e, vs, st)), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
          Nt.Res.word(Nt.Flat.get.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))), Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), a0), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
          TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w_out), st, ev, oks), ins.run.flat_get(nr, nf, e, d_ins, vs, I.St.nt(st, ev, oks), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(Nt.Flat.get(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), z), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
            Iq.ExpRun(nr, e, vs, st), Some{Nt.Wd.adr{a0}}, eve),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.word(Nt.Flat.get.if(k, Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), a0), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))), True{}, et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 =>
          go_d(w_out)(st)(k1)(m1)(pc1)(kc1)(I.Mch.gs(mc))(s3)(I.post.snoc(ev, d_ins, r, vs, w_out, m1, pc1, kc1, hvs1, htd, hiw_d, hb1))(hsi1)(at1))

def exec.flat_get.of(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc):
  I.with.split(Nat, a0 => {Iq.ExpRun(nr, e, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
    {Nt.Flat.get(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, e, vs, st)) == None{} : Maybe<&2, Nt.Wd>},
    ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc),
    I.flat.get.split(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, e, vs, st)),
    +a0 => eve =>
      exec.flat_get.ok(nr, hp, Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))), nf, e, d_ins, r, a0,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eve, eo, hvs_top, htop_o, hve, hiw, hsi, hb, at, go_d),
    efg =>
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.flat_get{e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, e, vs, st)), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
          Nt.Res.wrong{}, ins.run.flat_get(nr, nf, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            Nt.Flat.get(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, e, vs, st)), None{}, efg))))

def exec.flat_set.ok(+nr: Ck.Rule, +hp: Nat, ok: Bool, +nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +a0: Nat, +ew: Nt.Wd,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))) == ok : Bool},
  +eve: {Iq.ExpRun(nr, e, vs, st) == Some{ew} : Maybe<&2, Nt.Wd>}, +eva: {Iq.ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, TagRun(nr, nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), w), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), ew), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))), Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), a0, ew), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.flat_set(nr, nf, a, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), w), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
            Iq.ExpRun(nr, e, vs, st), Some{ew}, eve),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), z, ew), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
            Iq.ExpRun(nr, a, vs, st), Some{Nt.Wd.adr{a0}}, eva),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(k, Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), a0, ew), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +u = Cd.Exp.next(a, True{}, t)
      +ok2 = Cd.Exp.ok2(a, True{}, t)
      +p1 = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0n, d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.need(e, ok2, u, p1)), I.Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0, Cd.Word32.k{0}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, ok2, u, p1))); Is.out.top.need.ge(e, ok2, u, p1)),
        K.le.trans(Ex.Out.top(Cd.Exp.need(e, ok2, u, p1)), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, t, r)), I.Env.top(ev), Is.out.top.need.ge(a, True{}, t, Cd.Exp.need(e, ok2, u, p1)), htop_o))
      +ws2 = Nt.Wds.set(I.St.ws(st), Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(I.St.ws(st), Nt.Flat.at())), a0, ew), Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))})
      +st2 = I.St.set_ws(st, ws2)
      +_tu25 = Isq.step.flat_set(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank,
        a, e, a0, ew, d0, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
        Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
        hva, hve, eva, eve, et, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu25)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu25)
      step5.to_out(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.flat_set{a, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(Iq.InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, I.Env.fs(ev))),
        +oks => K.trans4(Nt.Res, TagRun(nr, nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), w), I.St.nt(st, ev, oks)), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), ew), I.St.nt(st, ev, oks)), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))), Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), a0, ew), I.St.nt(st, ev, oks)), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
          TagRun(nr, nf, d_ins, vs, st2, ev, oks), ins.run.flat_set(nr, nf, a, e, d_ins, vs, I.St.nt(st, ev, oks), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), w), I.St.nt(st, ev, oks)), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
            Iq.ExpRun(nr, e, vs, st), Some{ew}, eve),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), z, ew), I.St.nt(st, ev, oks)), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
            Iq.ExpRun(nr, a, vs, st), Some{Nt.Wd.adr{a0}}, eva),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(k, Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), a0, ew), I.St.nt(st, ev, oks)), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))), True{}, et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def exec.flat_set.of(+nr: Ck.Rule, +hp: Nat, me: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eme: {Iq.ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), w), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.flat_set(nr, nf, a, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), w), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
            Iq.ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+ew} +eve:
      I.with.split(Nat, a0 => {Iq.ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
        {Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), ew) == None{} : Maybe<&2, Nt.Wd>},
        ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc),
        I.flat.set.split(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), ew),
        +a0 => eva =>
          exec.flat_set.ok(nr, hp, Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()))), nf, a, e, d_ins, r, a0, ew,
            ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eve, eva, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d),
        efs =>
          out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc,
            K.trans3(Nt.Res, TagRun(nr, nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, Nil{}),
              Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), w), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
              Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), ew), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
              Nt.Res.wrong{}, ins.run.flat_set(nr, nf, a, e, d_ins, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), w), I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev)))),
                Iq.ExpRun(nr, e, vs, st), Some{ew}, eve),
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(z, I.St.nt(st, ev, Nil{})), s2 => Tg.run(nr, nf, d_ins, vs, s2, I.Env.fs(ev))),
                Nt.Flat.set(Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), Iq.ExpRun(nr, a, vs, st), ew), None{}, efs))))

def ret.done(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +e: Nt.Exp, +we: Nt.Wd, +r: Cd.Out, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +eve: {Iq.ExpRun(nr, e, vs, st) == Some{we} : Maybe<&2, Nt.Wd>}, h: Arrives(nr, Ex.Exp.budget(e), we, ev, cl, st, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.ret{e}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc):
  (+k, (+m1, (+hk, (+s3, b)))) = h
  out.end(nr, Ex.Exp.budget(e), Iq.InsBound(hp, nf, Nt.Ins.ret{e}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc, Nt.Wd.flat{Con{we, Nil{}}, 0n}, k, m1,
    K.le.add(Ex.Exp.budget(e), 2n), hk, s3,
    +tail => Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.ret{e}, vs, st, ev, tail),
      Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Ho.done(w, I.St.nt(st, ev, tail))), Ho.done(we, I.St.nt(st, ev, tail)),
      ins.run.ret(nr, nf, e, vs, I.St.nt(st, ev, tail), I.Env.fs(ev)),
      Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Ho.done(w, I.St.nt(st, ev, tail))), Iq.ExpRun(nr, e, vs, st), Some{we}, eve)), Unit{}, b)

def exec.ret.of(+nr: Ck.Rule, +hp: Nat, me: Maybe<&2, Nt.Wd>, +nf: Nat, +e: Nt.Exp, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {Iq.ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.ret{e}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.ret{e}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.ret{e}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.ret{e}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.ret{e}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.ret{e}, vs, st, ev, Nil{}),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), w => Ho.done(w, I.St.nt(st, ev, Nil{}))), Nt.Res.wrong{},
          ins.run.ret(nr, nf, e, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Ho.done(w, I.St.nt(st, ev, Nil{}))), Iq.ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+we} +eve:
      +t = Nv.Wds.length(vs)
      +r1 = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r)
      +hsp = Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo))
      ret.done(nr, hp, nf, e, we, r, ev, cl, bank, vs, st, mc, eve,
        ret.before(nr, ev, cl, bank, vs, st, mc, pc, e, we, t, r, hsp, hsi,
          Isq.exp.need.of_code(Iq.Host(nr), e, True{}, t, r1, I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}, vs, Own.Cal.saved(cl), bank, we, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev), t,
            Ic.state_inv.gs8(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), vs, Own.Cal.saved(cl), bank, I.Mch.m(mc), I.Env.most(ev), hsi), K.le.refl(t), hvs_top, htop_o, hsp, I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hve,
            K.p2.fst(Ex.ExpOk(Is.ScrubExp(e), I.Env.n(ev)), Is.InstrWordsOk(Ex.Out.xs(r), I.Env.n(ev)), Is.need.ok.one(e, True{}, t, Ma.Op.return{}, Cd.Ref.any{}, 0, Cd.Word32.k{0}, r, I.Env.n(ev), t, I.env_ok.bools(ev), hve, hiw)), eve,
            Ic.state_inv.inv(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), vs, Own.Cal.saved(cl), bank, I.Mch.m(mc), I.Env.most(ev), hsi), hb, at)))

def exec.trap(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +r: Cd.Out, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.trap{}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc), at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.trap{}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.trap{}, vs, st, mc):
  out.trap(nr, 3n, Iq.InsBound(hp, nf, Nt.Ins.trap{}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.trap{}, vs, st, mc,
    {==}, ins.run.trap(nr, nf, vs, I.St.nt(st, ev, Nil{}), I.Env.fs(ev)),
    Isq.step.trap(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank, r,
      I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev),
      Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hsi, hb, at))

# behind a call of a function with a mark
def back.call(+nr: Ck.Rule, +hp: Nat, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out, +ws_args: List<&2, Nt.Wd>, +body_f: Nt.Ins, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch,
  +k1: Nat, +m1: Mm.Buffers, +pc_c: U32, +kc_a: U32, +one: {True{} == True{} : Bool}, +hk1: L.Le(k1, Ct.Exps.budget(es)), +s3_1: Kq.Same3(I.Mch.m(mc), m1), +hvs1: Li.Le(1n+Nv.Wds.length(vs), I.Env.top(ev)),
  +ht: I.BTop(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), +hiw: I.Iwo(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), +hb: I.Blk(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r), m1, U32.add(pc_c, 4), kc_a),
  erun: @+oks: List<&2, Bool> -> {TagRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks) == Nt.Res.then(Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))) : Nt.Res},
  o: Iq.MarkOut(nr, Iq.CalBound(hp, p, I.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), u, body_f, ws_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1)),
  go_d: @+w_out: Nt.Wd -> @+st2: I.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(I.Mch.m(mc), m2) -> I.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match o:
    case Inl{e}:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, Nil{}), Nt.Res.then(Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))), Nt.Res.wrong{}, erun(Nil{}),
          Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))), Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, Nil{}), Nt.Res.wrong{}, e)))
    case Inr{Inl{e}}:
      (Nil{}, Inr{Inl{(Is.open_all_true.nil(I.Env.most(ev), I.Mch.gs(mc)),
        Equal.trans(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, Nil{}), Nt.Res.then(Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))), Nt.Res.more{}, erun(Nil{}),
          Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))), Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, Nil{}), Nt.Res.more{}, e)))}})
    case Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{Tuple{+hk2, +kg}, Tuple{+s3_2, Tuple{hsi2, at2}}}, er}}}}}}}}}}:
      +st2 : I.St = I.St{ws2, gs_r2, pg2}
      +k12 = Nat.add(k1, k2)
      +bd = Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev))
      sub_d = go_d(w_out)(st2)(k1)(k2)(m2)(pc_c)(kc_a)(gs2)(Kq.then(I.Mch.m(mc), m1, m2, s3_2, s3_1))(
        I.post.snoc(ev, d_ins, r, vs, w_out, m2, U32.add(pc_c, 4), kc_a, hvs1, ht, hiw, Kq.block(Ex.Out.xs(Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), I.Env.n(ev), m1, m2, U32.add(pc_c, 4), kc_a, s3_2, hb)))(hsi2)(at2)
      sub_d2 : ExecOut(nr, bd, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, mc, ev, k12, m2, gs2)) =
        (%Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), k12, I.Mch.cfg(mc), I.Env.most(ev)), Sure.Steps(Iq.Host(nr), k2, Sure.Steps(Iq.Host(nr), k1, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev)), Hsq.steps.add(Iq.Host(nr), k1, k2, I.Mch.cfg(mc), I.Env.most(ev))) :
          ExecOut(nr, bd, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, I.Mch{_, m2, gs2}); sub_d)
      out.lift_ex(nr, Nat.add(Ct.Exps.budget(es), Iq.CalBound(hp, p, I.Env.fs(ev))), bd, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k12, m2, gs2, Nil{},
        Li.le([Ct.Exps.budget(es), Iq.CalBound(hp, p, I.Env.fs(ev)), bd], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==}),
        Ct.le.add(k1, Ct.Exps.budget(es), k2, Iq.CalBound(hp, p, I.Env.fs(ev)), hk1, hk2), Kq.then(I.Mch.m(mc), m1, m2, s3_2, s3_1),
        K.le.right(k12, 1n+p), {==}, kg, Is.open_all_true.nil(I.Env.most(ev), I.Mch.gs(mc)),
        +oks => Equal.trans(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks), Nt.Res.then(Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))), TagRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, oks), erun(oks),
          Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))), Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, oks), Nt.Res.ret{w_out, I.St.nt(st2, ev, oks)}, er(oks))),
        sub_d2)

def exec.call.plain(+nr: Ck.Rule, +hp: Nat, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +et: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == True{} : Bool}, +nb: {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == False{} : Bool},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: I.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(I.Mch.m(mc), m2) -> I.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
    +t = Nv.Wds.length(vs)
    +sp0 = Own.Cal.sp(cl)
    +d0 = Cd.Ins.code(d_ins, 1n+t, r)
    +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
    I.with.prog_lead(ev, I.Mch.m(mc), Nt.Fn.rt{u}, f0, ar, body_f,
      ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc),
      I.lookup.prog_env(ev, I.Mch.m(mc), Nt.Fn.rt{u}, f0, ar, body_f, Own.env_ok.pe(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hfind),
      +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => hl_f => +hb_f =>
        +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d, hd_lt)
        +hd_sp = Own.env_ok.hd_sp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo))
        +hsp_call : Li.Le(3n+sp0, Nu.n16()) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d, sp0],
            [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
            Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.k{Nu.n16()}, (hd_le, (hd_sp, Unit{})), {==})
        +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), 2n+sp0), 15n) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d, sp0],
            [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
            Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
        +hev = Iq.exps_eval.ev(nr, es, ws_args, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Isq.exps.runs.eval(Iq.Host(nr), es, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), ws_args, evws))
        +ab = I.args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
        +hlen_ws = I.le2.fst(Nv.Wds.length(ws_args), I.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
        +hlim_ws = I.le2.snd(Nv.Wds.length(ws_args), I.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
        +cg = Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0)
        +hvs1 = K.le.trans(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), I.Env.top(ev),
          I.le2.fst(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), cg), htop_o)
        +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), I.Env.top(ev),
          I.le2.snd(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), cg), htop_o)
        +hiw_d0 = Is.iwo.drop_call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0, I.Env.n(ev), hiw)
        +co0 = Isq.call.put5(Iq.Host(nr), es, ws_args, I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank, K.le.of_zero(Own.Cal.sp(cl)),
          Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, d0, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
          Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hsp_call,
          I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hves, hev, hiw, hsi, Unit{}, hb, at)
        co : Isq.CallOut5(Iq.Host(nr), Ct.Exps.budget(es), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, t, d0, I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)) =
          (%I.number.fn.eq(I.Env.n(ev), Nt.Fn.rt{u}, at_f, hpl_f) : Isq.CallOut5(Iq.Host(nr), Ct.Exps.budget(es), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, _, t, d0, I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)); co0)
        c2 : Isq.CallOut5(Iq.Host(nr), Nat.add(Ct.Exps.budget(es), 2n), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, to_f, t, d0, I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)) =
          Ldq.call.of(Iq.Host(nr), Nt.Fn.rt{u}, to_f, Ct.Exps.budget(es), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, t, d0, I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev),
            Own.env_ok.top4(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hlen_ws, hsp_call, nb, eo.done(nr, ev, cl, I.Mch.m(mc), d, eo), hl_f, co)
        with.call5(nr, Nat.add(Ct.Exps.budget(es), 2n), ev, cl, bank, vs, ws_args, st, to_f, d0, mc,
          ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc), c2,
          +k1 => +m1 => +pc_c => +kc_a => +hge1 => +hk1 => +s3_1 => hdat_c => hbd_1 => hsi_1 => at_1 =>
            +eo_cal : Iq.EnvOk(nr, ev, Own.Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev))) =
              ((Own.env_ok.most(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
               (Ss.prog_env.same3(I.Env.c(ev), I.Env.ds(ev), I.Env.top(ev), I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), I.Mch.m(mc), m1, Kq.code(I.Mch.m(mc), m1, s3_1), Own.env_ok.pe(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo))),
                (hdat_c, (hvs1, hd_sp_f)))), (Kq.done(I.Mch.m(mc), m1, s3_1, eo.done(nr, ev, cl, I.Mch.m(mc), d, eo)), (eo.marks(nr, ev, cl, I.Mch.m(mc), d, eo), K.le.add(1n, Own.Cal.sp(cl)))))
            sub_f = Iq.out.weaken(nr, Iq.InsBound(hp, p, body_f, I.Env.fs(ev)), Iq.CalBound(hp, p, I.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), body_f, ws_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1),
              Iq.fn.bound.find(hp, p, I.Env.fs(ev), Nt.Fn.rt{u}, f0, ar, body_f, hfind),
              go_callee(ws_args)(body_f)(to_f)(pc_c)(k1)(m1)(I.ProgBodyKc(body_f, Nv.Wds.length(ws_args), to_f))(f0)(ar)(hfind)(eo_cal)(
                I.prog_body.code_ok(I.Env.at(ev, Nt.Fn.rt{u}), I.Mch.m(mc), m1, Nt.Fn.rt{u}, ar, body_f, to_f, ws_args, Kq.code(I.Mch.m(mc), m1, s3_1), ear, hvi_f, htop_f, hiw_f, hb_f))(hsi_1)(at_1))
            out.chain_call(nr, Nat.add(Ct.Exps.budget(es), 2n), Iq.CalBound(hp, p, I.Env.fs(ev)), Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)), Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)),
              p, ev, cl, bank, Nt.Ins.call{u, es, d_ins}, body_f, d_ins, vs, ws_args, st, pc_c, mc, k1, m1,
              K.le.refl(Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev))), hge1, hk1, s3_1,
              +oks => Equal.trans(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks), Nt.Res.then(Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))), Nt.Res.then(Iq.InsRun(nr, p, body_f, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
                K.trans3(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks),
                Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                Nt.Res.then(Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
                Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, xs0, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
                  Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
                Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                  Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                  Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))), Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, oks), Iq.InsRun(nr, p, body_f, ws_args, st, ev, oks),
                  Iq.call.plain(nr, p, u, body_f, ws_args, st, ev, oks, eo.marks(nr, ev, cl, I.Mch.m(mc), d, eo), nb))),
              sub_f,
              +w_out => +st2 => +k2 => +m2 => +gs2 => +s3_2 => hsi2 => at2 =>
                go_d(w_out)(st2)(k1)(k2)(m2)(pc_c)(kc_a)(gs2)(Kq.then(I.Mch.m(mc), m1, m2, s3_2, s3_1))(
                  I.post.snoc(ev, d_ins, r, vs, w_out, m2, U32.add(pc_c, 4), kc_a, hvs1, ht_d0, hiw_d0,
                    Kq.block(Ex.Out.xs(d0), I.Env.n(ev), m1, m2, U32.add(pc_c, 4), kc_a, s3_2, hbd_1)))(hsi2)(at2))))

def exec.call.bulk(+nr: Ck.Rule, +hp: Nat, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +et: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == True{} : Bool}, +eb: {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == True{} : Bool},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: I.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(I.Mch.m(mc), m2) -> I.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
    +t = Nv.Wds.length(vs)
    +sp0 = Own.Cal.sp(cl)
    +d0 = Cd.Ins.code(d_ins, 1n+t, r)
    +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
    I.with.prog_lead(ev, I.Mch.m(mc), Nt.Fn.rt{u}, f0, ar, body_f,
      ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc),
      I.lookup.prog_env(ev, I.Mch.m(mc), Nt.Fn.rt{u}, f0, ar, body_f, Own.env_ok.pe(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hfind),
      +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => hl_f => +hb_f =>
        +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d, hd_lt)
        +hd_sp = Own.env_ok.hd_sp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo))
        +hsp_call : Li.Le(3n+sp0, Nu.n16()) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d, sp0],
            [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
            Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.k{Nu.n16()}, (hd_le, (hd_sp, Unit{})), {==})
        +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), 2n+sp0), 15n) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d, sp0],
            [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
            Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
        +hev = Iq.exps_eval.ev(nr, es, ws_args, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Isq.exps.runs.eval(Iq.Host(nr), es, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), ws_args, evws))
        +ab = I.args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
        +hlen_ws = I.le2.fst(Nv.Wds.length(ws_args), I.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
        +hlim_ws = I.le2.snd(Nv.Wds.length(ws_args), I.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
        +cg = Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0)
        +hvs1 = K.le.trans(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), I.Env.top(ev),
          I.le2.fst(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), cg), htop_o)
        +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), I.Env.top(ev),
          I.le2.snd(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), cg), htop_o)
        +hiw_d0 = Is.iwo.drop_call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0, I.Env.n(ev), hiw)
        +co0 = Isq.call.put5(Iq.Host(nr), es, ws_args, I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank, K.le.of_zero(Own.Cal.sp(cl)),
          Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, d0, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
          Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hsp_call,
          I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hves, hev, hiw, hsi, Unit{}, hb, at)
        co : Isq.CallOut5(Iq.Host(nr), Ct.Exps.budget(es), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, t, d0, I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)) =
          (%I.number.fn.eq(I.Env.n(ev), Nt.Fn.rt{u}, at_f, hpl_f) : Isq.CallOut5(Iq.Host(nr), Ct.Exps.budget(es), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, _, t, d0, I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)); co0)
        with.call5(nr, Ct.Exps.budget(es), ev, cl, bank, vs, ws_args, st, at_f, d0, mc,
          ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc), co,
          +k1 => +m1 => +pc_c => +kc_a => +hge1 => +hk1 => +s3_1 => hdat_c => hbd_1 => hsi_1 => at_1 =>
            +eo_cal : Iq.EnvOk(nr, ev, Own.Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev))) =
              ((Own.env_ok.most(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
               (Ss.prog_env.same3(I.Env.c(ev), I.Env.ds(ev), I.Env.top(ev), I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), I.Mch.m(mc), m1, Kq.code(I.Mch.m(mc), m1, s3_1), Own.env_ok.pe(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo))),
                (hdat_c, (hvs1, hd_sp_f)))), (Kq.done(I.Mch.m(mc), m1, s3_1, eo.done(nr, ev, cl, I.Mch.m(mc), d, eo)), (eo.marks(nr, ev, cl, I.Mch.m(mc), d, eo), K.le.add(1n, Own.Cal.sp(cl)))))
            back.call(nr, hp, p, u, es, d_ins, r, ws_args, body_f, ev, cl, bank, vs, st, mc, k1, m1, pc_c, kc_a, {==}, hk1, s3_1, hvs1, ht_d0, hiw_d0, hbd_1,
              +oks => K.trans3(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks),
                Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                Nt.Res.then(Iq.CallRun(nr, p, u, body_f, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
                Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, xs0, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
                  Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
                Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                  Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                  Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
              go_mark(eb)(ws_args)(body_f)(at_f)(to_f)(pc_c)(k1)(m1)(I.ProgBodyKc(body_f, Nv.Wds.length(ws_args), to_f))(f0)(ar)(hfind)(hpl_f)(Ldq.lead.same(u, I.Mch.m(mc), m1, at_f, to_f, s3_1, hl_f))(eo_cal)(
                I.prog_body.code_ok(I.Env.at(ev, Nt.Fn.rt{u}), I.Mch.m(mc), m1, Nt.Fn.rt{u}, ar, body_f, to_f, ws_args, Kq.code(I.Mch.m(mc), m1, s3_1), ear, hvi_f, htop_f, hiw_f, hb_f))(hsi_1)(at_1),
              go_d)))

def exec.call.way(+nr: Ck.Rule, +hp: Nat, b: Bool, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +et: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == True{} : Bool}, eb: {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == b : Bool},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: I.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(I.Mch.m(mc), m2) -> I.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match b eb:
    case True{} e:
      exec.call.bulk(nr, hp, p, u, es, d_ins, r, ws_args, f0, ar, body_f, ev, cl, bank, vs, st, mc, pc, kc, d, et, e, evws, hfind, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_mark, go_d)
    case False{} e:
      exec.call.plain(nr, hp, p, u, es, d_ins, r, ws_args, f0, ar, body_f, ev, cl, bank, vs, st, mc, pc, kc, d, et, e, evws, hfind, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_mark, go_d)

def exec.call.arity(+nr: Ck.Rule, +hp: Nat, ok: Bool, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: I.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(I.Mch.m(mc), m2) -> I.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
            Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
            Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
            Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef)))
    case True{} et:
      exec.call.way(nr, hp, Ly.Fn.is_bulk(Nt.Fn.rt{u}), p, u, es, d_ins, r, ws_args, f0, ar, body_f, ev, cl, bank, vs, st, mc, pc, kc, d, et, {==}, evws, hfind, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_mark, go_d)

def exec.call.find(+nr: Ck.Rule, +hp: Nat, mf: Maybe<&2, Nt.Fun>, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emf: {Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}) == mf : Maybe<&2, Nt.Fun>},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: I.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(I.Mch.m(mc), m2) -> I.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
            Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
            Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.call.arity(nr, hp, Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, u, es, d_ins, r, ws_args, f0, ar, body_f,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, evws, hfind, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_mark, go_d)

def exec.call.of(+nr: Ck.Rule, +hp: Nat, mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emws: {Iq.ExpsRun(nr, es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: I.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(I.Mch.m(mc), m2) -> I.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), +b => Nt.Res.then(Iq.CallRun(nr, p, u, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
          Iq.ExpsRun(nr, es, vs, st), None{}, enone))
    case Some{+ws_args} evws:
      exec.call.find(nr, hp, Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}), p, u, es, d_ins, r, ws_args, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_mark, go_d)

def exec.fix.true(+nr: Ck.Rule, +hp: Nat, ma: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  ema: {Iq.ExpRun(nr, a, vs, st) == ma : Maybe<&2, Nt.Wd>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Kq.Same3(I.Mch.m(mc), m_t),
  +et_st: {Iq.TestRun(nr, o, x, y, vs, st) == Some{True{}} : Maybe<&2, Bool>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +ht_h0: I.BTop(ev, I.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_h0: I.Iwo(ev, I.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: Own.SI(ev, cl, bank, vs, st, m_t),
  hb_t: I.Blk(ev, I.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k_t, m_t), pc_t), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match ma ema:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Iq.ExpRun(nr, a, vs, st), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.fix.true(nr, nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{}, et_st),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})), Iq.ExpRun(nr, a, vs, st), None{}, enone)))
    case Some{+wa} +eva:
      +t = Nv.Wds.length(vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +m0 = I.FixM0(u, es, t, q0)
      +gm = I.FixGm(u, es, t, q0)
      +he = Ex.out.top.exp(a, t, t, gm)
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(I.FixH0(a, u, es, t, q0)), I.Env.top(ev),
        I.le2.fst(1n+t, Ex.Out.top(I.FixH0(a, u, es, t, q0)), Ex.Out.top(gm), Ex.Out.top(I.FixH0(a, u, es, t, q0)), he), ht_h0)
      +ht_q0 = K.le.trans(Ex.Out.top(q0), Ex.Out.top(gm), I.Env.top(ev), Is.oe.top(gm, q0, I.fix.oe.gm_q(u, es, t, q0)),
        K.le.trans(Ex.Out.top(gm), Ex.Out.top(I.FixH0(a, u, es, t, q0)), I.Env.top(ev),
          I.le2.snd(1n+t, Ex.Out.top(I.FixH0(a, u, es, t, q0)), Ex.Out.top(gm), Ex.Out.top(I.FixH0(a, u, es, t, q0)), he), ht_h0))
      +hsp = Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo))
      +vs2 = Nt.Wds.snoc(vs, wa)
      +st_let =
        Isq.step.let(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Own.Cal.saved(cl), bank,
          a, wa, gm, Sure.Steps(Iq.Host(nr), k_t, I.Mch.cfg(mc), I.Env.most(ev)), m_t, pc_t, kc_t, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
          hvs_top, ht_h0, hsp, I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hva, eva, hiw_h0, hsi_t, hb_t, at_t)
      +hiw_q0 = Is.oe.iwo(gm, q0, I.fix.oe.gm_q(u, es, t, q0), I.Env.n(ev),
        iwo_step5.iwo(nr, Ex.Exp.budget(a), ev, cl, bank, vs2, st, gm, gm, Iq.Mch.step0(nr, mc, ev, k_t, m_t), st_let))
      with.step5(nr, Ex.Exp.budget(a), ev, cl, bank, vs2, st, gm, Iq.Mch.step0(nr, mc, ev, k_t, m_t),
        ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc),
        iwo_step5.st(nr, Ex.Exp.budget(a), ev, cl, bank, vs2, st, gm, gm, Iq.Mch.step0(nr, mc, ev, k_t, m_t), st_let),
        +k_a => +m_a => +pc_a => +kc_a => +hk_a => +s3_a => hb_a => hsi_a => at_a =>
          with.step5(nr, 2n, ev, cl, bank, vs2, st, q0, Iq.Mch.step0(nr, Iq.Mch.step0(nr, mc, ev, k_t, m_t), ev, k_a, m_a),
            ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc),
            exec.step_go(nr, q0, m0, ev, cl, bank, vs2, st, Iq.Mch.step0(nr, Iq.Mch.step0(nr, mc, ev, k_t, m_t), ev, k_a, m_a), pc_a, kc_a,
              I.snoc.valid_le(vs, wa, I.Env.top(ev), hvs1), Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hsp, Is.oe.peel(m0, q0, I.fix.oe.m_q(u, es, t, q0)), hsi_a, hb_a, at_a),
            +k_g => +m_g => +pc_g => +kc_g => +hk_g => +s3_g => hb_g => hsi_g => at_g =>
              +k_all = Nat.add(Nat.add(k_t, k_a), k_g)
              +s3_all = Kq.then(I.Mch.m(mc), m_a, m_g, s3_g, Kq.then(I.Mch.m(mc), m_t, m_a, s3_a, s3_t))
              +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
              +ba2 = Nat.add(Ex.Exp.budget(a), 2n)
              +b_cal = Nat.add(Nat.add(Ct.Exps.budget(es), 2n), Nat.add(Iq.BoundPrev(hp, nf, I.Env.fs(ev)), 4n))
              +b1 = Nat.add(bt, ba2)
              +hk_all = Li.le([k_t, bt, k_a, Ex.Exp.budget(a), k_g],
                [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}, Li.Two{Li.E.v{4n}, Li.E.k{2n}}],
                Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{4n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.k{2n}}}, (hk_t, (hk_a, (hk_g, Unit{}))), {==})
              +hle = Li.le([bt, ba2, Nat.max(ba2, b_cal), Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev))], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}],
                Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{3n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (Mx.max.l(ba2, b_cal), Unit{}), {==})
              +at_all : Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k_all, m_g), pc_g) =
                (%Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), k_all, I.Mch.cfg(mc), I.Env.most(ev)),
                  Sure.Steps(Iq.Host(nr), k_g, Sure.Steps(Iq.Host(nr), k_a, Sure.Steps(Iq.Host(nr), k_t, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev)), I.Env.most(ev)),
                  Iq.steps.add2(nr, k_t, k_a, k_g, I.Mch.cfg(mc), I.Env.most(ev))) :
                  Own.AtF(ev, cl, bank, I.Mch{_, m_g, I.Mch.gs(mc)}, pc_g); at_g)
              out.lift(nr, b1, Iq.InsBound(hp, nf, d_ins, I.Env.fs(ev)), Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, nf, ev, cl,
                Nt.Ins.fix{o, x, y, a, u, es, d_ins}, d_ins, vs, vs2, st, st, mc, k_all, m_g, hle, hk_all, s3_all,
                Li.le([nf, k_all], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}), {==},
                +oks => Equal.trans(Nt.Res, TagRun(nr, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, oks),
                  Nt.Res.word(Iq.ExpRun(nr, a, vs, st), w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
                  TagRun(nr, nf, d_ins, vs2, st, ev, oks), ins.run.fix.true(nr, nf, o, x, y, a, u, es, d_ins, vs, st, ev, oks, et_st),
                  Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => TagRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)), Iq.ExpRun(nr, a, vs, st), Some{wa}, eva)),
                go_d(wa)(st)(k_all)(m_g)(pc_g)(kc_g)(I.Mch.gs(mc))(s3_all)(I.post.snoc(ev, d_ins, r, vs, wa, m_g, pc_g, kc_g, hvs1, ht_q0, hiw_q0, hb_g))(hsi_g)(at_all))))

def FixFalseGoD(+nr: Ck.Rule, +hp: Nat, +p: Nat, +d_ins: Nt.Ins, +r: Cd.Out, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +mc: I.Mch, +k_t: Nat) -> Type:
  @+w_out: Nt.Wd -> @+st2: I.St -> @+k1: Nat -> @+k2: Nat -> @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(I.Mch.m(mc), m3) -> I.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m3, pc3, kc3) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m3) ->
    Own.AtF(ev, cl, bank, Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k_t, m3), ev, k1, m3, I.Mch.gs(mc)), ev, k2, m3, gs2), ev, k3, m3, gs2), pc3) ->
    ExecOut(nr, Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2,
      Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k_t, m3), ev, k1, m3, I.Mch.gs(mc)), ev, k2, m3, gs2), ev, k3, m3, gs2))

def exec.fix.false.arity(+nr: Ck.Rule, +hp: Nat, ok: Bool, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Kq.Same3(I.Mch.m(mc), m_t),
  +ef_st: {Iq.TestRun(nr, o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo_t: EnvOk(nr, ev, cl, m_t, d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d) == True{} : Bool},
  +ht_m0: I.BTop(ev, I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_m0: I.Iwo(ev, I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: Own.SI(ev, cl, bank, vs, st, m_t),
  hb_t: I.Blk(ev, I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k_t, m_t), pc_t),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, Iq.Mch.step0(nr, mc, ev, k_t, m_t), u),
  go_d: FixFalseGoD(nr, hp, p, d_ins, r, ev, cl, bank, vs, mc, k_t)) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
          Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Ho.need(Iq.InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => Ho.need(Iq.InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Iq.ExpRun(nr, a, vs, st), w => TagRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}),
            _ => Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))))),
            Iq.TestRun(nr, o, x, y, vs, st), Some{False{}}, ef_st),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
            Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Ho.need(Iq.InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
            Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Ho.need(Iq.InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
            Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +sp0 = Own.Cal.sp(cl)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +p1 = I.FixP1(q0)
      +tr = I.FixTr(t, q0)
      +m0 = I.FixM0(u, es, t, q0)
      +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
      I.with.prog_lead(ev, m_t, Nt.Fn.rt{u}, f0, ar, body_f,
        ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc),
        I.lookup.prog_env(ev, m_t, Nt.Fn.rt{u}, f0, ar, body_f, Own.env_ok.pe(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), Cat.found(nr, I.Env.fs(ev), Nt.Fn.rt{u}, Nt.Fun{f0, ar, body_f}, hfind)),
        +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => hl_f => +hb_f =>
          +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d, hd_lt)
          +hd_sp = Own.env_ok.hd_sp(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t))
          +hsp_call : Li.Le(3n+sp0, Nu.n16()) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.k{Nu.n16()}, (hd_le, (hd_sp, Unit{})), {==})
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), 2n+sp0), 15n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
          +hev = Iq.exps_eval.ev(nr, es, ws_args, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st),
            Isq.exps.runs.eval(Iq.Host(nr), es, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), ws_args, evws))
          +ab = I.args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
          +hlen_ws = I.le2.fst(Nv.Wds.length(ws_args), I.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +hlim_ws = I.le2.snd(Nv.Wds.length(ws_args), I.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +cg = Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr)
          +hvs1 = K.le.trans(1n+t, Ex.Out.top(m0), I.Env.top(ev),
            I.le2.fst(1n+t, Ex.Out.top(m0), Ex.Out.top(tr), Ex.Out.top(m0), cg), ht_m0)
          +ht_q0 = K.le.trans(Ex.Out.top(q0), Ex.Out.top(m0), I.Env.top(ev), Is.oe.top(m0, q0, I.fix.oe.m_q(u, es, t, q0)), ht_m0)
          +hiw_q0 = Is.oe.iwo(m0, q0, I.fix.oe.m_q(u, es, t, q0), I.Env.n(ev), hiw_m0)
          +mc_t = Iq.Mch.step0(nr, mc, ev, k_t, m_t)
          +co0 = Isq.call.put5(Iq.Host(nr), es, ws_args, I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank, K.le.of_zero(Own.Cal.sp(cl)),
            Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, tr, I.Mch.cfg(mc_t), m_t, pc_t, kc_t, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
            Own.env_ok.top1(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), K.le.refl(t), hvs_top, ht_m0, hlen_ws, hlim_ws, hsp_call,
            I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), hves, hev, hiw_m0, hsi_t, Unit{}, hb_t, at_t)
          co : Isq.CallOut5(Iq.Host(nr), Ct.Exps.budget(es), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, t, tr, I.Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)) =
            (%I.number.fn.eq(I.Env.n(ev), Nt.Fn.rt{u}, at_f, hpl_f) : Isq.CallOut5(Iq.Host(nr), Ct.Exps.budget(es), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, _, t, tr, I.Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)); co0)
          c2 : Isq.CallOut5(Iq.Host(nr), Nat.add(Ct.Exps.budget(es), 2n), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, to_f, t, tr, I.Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)) =
            Ldq.call.of(Iq.Host(nr), Nt.Fn.rt{u}, to_f, Ct.Exps.budget(es), I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, t, tr, I.Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev),
              Own.env_ok.top4(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), hlen_ws, hsp_call, Iq.plain.no(nr, I.Env.fs(ev), Nt.Fn.rt{u}, Nt.Fun{f0, ar, body_f}, eo.marks(nr, ev, cl, m_t, d, eo_t), hfind), eo.done(nr, ev, cl, m_t, d, eo_t), hl_f, co)
          with.call5(nr, Nat.add(Ct.Exps.budget(es), 2n), ev, cl, bank, vs, ws_args, st, to_f, tr, mc_t,
            ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc), c2,
            +k1 => +m1 => +pc_c => +kc_tr => +hge1 => +hk1 => +s3_1 => hdat_c => hb_tr1 => hsi_1 => at_1 =>
              +eo_cal : Iq.EnvOk(nr, ev, Own.Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev))) =
                ((Own.env_ok.most(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)),
                 (Ss.prog_env.same3(I.Env.c(ev), I.Env.ds(ev), I.Env.top(ev), I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), m_t, m1, Kq.code(m_t, m1, s3_1), Own.env_ok.pe(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t))),
                  (hdat_c, (hvs1, hd_sp_f)))), (Kq.done(m_t, m1, s3_1, eo.done(nr, ev, cl, m_t, d, eo_t)), (eo.marks(nr, ev, cl, m_t, d, eo_t), K.le.add(1n, Own.Cal.sp(cl)))))
              sub_f = Iq.out.weaken(nr, Iq.InsBound(hp, p, body_f, I.Env.fs(ev)), Iq.CalBound(hp, p, I.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), body_f, ws_args, st, Iq.Mch.step0(nr, mc_t, ev, k1, m1),
                Iq.fn.bound.find(hp, p, I.Env.fs(ev), Nt.Fn.rt{u}, f0, ar, body_f, Cat.found(nr, I.Env.fs(ev), Nt.Fn.rt{u}, Nt.Fun{f0, ar, body_f}, hfind)),
                go_callee(ws_args)(body_f)(to_f)(pc_c)(k1)(m1)(I.ProgBodyKc(body_f, Nv.Wds.length(ws_args), to_f))(f0)(ar)(Cat.found(nr, I.Env.fs(ev), Nt.Fn.rt{u}, Nt.Fun{f0, ar, body_f}, hfind))(eo_cal)(
                  I.prog_body.code_ok(I.Env.at(ev, Nt.Fn.rt{u}), m_t, m1, Nt.Fn.rt{u}, ar, body_f, to_f, ws_args, Kq.code(m_t, m1, s3_1), ear, hvi_f, htop_f, hiw_f, hb_f))(hsi_1)(at_1))
              +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
              +ba2 = Nat.add(Ex.Exp.budget(a), 2n)
              +b_cf = Nat.add(Nat.add(Ct.Exps.budget(es), 2n), Nat.add(Iq.CalBound(hp, p, I.Env.fs(ev)), 4n))
              +b_rem = Nat.add(Nat.max(ba2, b_cf), Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)))
              +hle_rem = Li.le([Nat.add(Ct.Exps.budget(es), 2n), Iq.CalBound(hp, p, I.Env.fs(ev)), Nat.max(ba2, b_cf), Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev))],
                [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{4n}}}, Li.E.v{2n}}],
                Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.v{3n}}}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}},
                (Mx.max.r(ba2, b_cf), Unit{}), {==})
              sub_rem = out.chain_fix(nr, Nat.add(Ct.Exps.budget(es), 2n), Iq.CalBound(hp, p, I.Env.fs(ev)), Iq.InsBound(hp, 1n+p, d_ins, I.Env.fs(ev)), b_rem,
                p, ev, cl, bank, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, body_f, d_ins, q0, vs, ws_args, st, pc_c, kc_tr, mc_t, k1, m1,
                hle_rem, hge1, hk1, s3_1, hvs1, Own.env_ok.hsp(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)),
                I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), hb_tr1,
                +oks => K.trans4(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, oks),
                  Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
                  Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Ho.need(Iq.InsRun(nr, p, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                  Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => Ho.need(Iq.InsRun(nr, p, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                  Ho.need(Iq.InsRun(nr, p, body_f, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))),
                  Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Iq.ExpRun(nr, a, vs, st), w => TagRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks),
                    _ => Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))))),
                    Iq.TestRun(nr, o, x, y, vs, st), Some{False{}}, ef_st),
                  Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
                    Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
                  Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Ho.need(Iq.InsRun(nr, p, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                    Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Ho.need(Iq.InsRun(nr, p, b, ws_args, st, ev, oks), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
                    Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                sub_f,
                +w_out => +st2 => +k2 => +k3 => +m2 => +m3 => +pc3 => +kc3 => +gs2 => s3_2 => s3_3 => hsi3 => hb3 => at3 =>
                  go_d(w_out)(st2)(k1)(k2)(k3)(m3)(pc3)(kc3)(gs2)(
                    Kq.then(I.Mch.m(mc), m2, m3, s3_3, Kq.then(I.Mch.m(mc), m1, m2, s3_2, Kq.then(I.Mch.m(mc), m_t, m1, s3_1, s3_t))))(
                    I.post.snoc(ev, d_ins, r, vs, w_out, m3, pc3, kc3, hvs1, ht_q0, hiw_q0, hb3))(hsi3)(at3))
              out.lift(nr, bt, b_rem, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, 1n+p, ev, cl,
                Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs, st, st, mc, k_t, m_t,
                K.le.refl(Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev))), hk_t, s3_t,
                Li.le([k_t, p], [], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==}), {==},
                _ => {==}, sub_rem)))

def exec.fix.false.find(+nr: Ck.Rule, +hp: Nat, mf: Maybe<&2, Nt.Fun>, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  emf: {Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}) == mf : Maybe<&2, Nt.Fun>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Kq.Same3(I.Mch.m(mc), m_t),
  +ef_st: {Iq.TestRun(nr, o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo_t: EnvOk(nr, ev, cl, m_t, d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d) == True{} : Bool},
  +ht_m0: I.BTop(ev, I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_m0: I.Iwo(ev, I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: Own.SI(ev, cl, bank, vs, st, m_t),
  hb_t: I.Blk(ev, I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k_t, m_t), pc_t),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, Iq.Mch.step0(nr, mc, ev, k_t, m_t), u),
  go_d: FixFalseGoD(nr, hp, p, d_ins, r, ev, cl, bank, vs, mc, k_t)) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
          Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Ho.need(Iq.InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Iq.ExpRun(nr, a, vs, st), w => TagRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}),
            _ => Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))))),
            Iq.TestRun(nr, o, x, y, vs, st), Some{False{}}, ef_st),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
            Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Ho.need(Iq.InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))),
            Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.fix.false.arity(nr, hp, Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, o, x, y, a, u, es, d_ins, r, ws_args, f0, ar, body_f,
        ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d, {==}, hk_t, s3_t, ef_st, evws, hfind, eo_t, hvs_top, hves, hd_lt, ht_m0, hiw_m0, hsi_t, hb_t, at_t, go_callee, go_d)

def exec.fix.false.exps(+nr: Ck.Rule, +hp: Nat, mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  emws: {Iq.ExpsRun(nr, es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Kq.Same3(I.Mch.m(mc), m_t),
  +ef_st: {Iq.TestRun(nr, o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>},
  +eo_t: EnvOk(nr, ev, cl, m_t, d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d) == True{} : Bool},
  +ht_m0: I.BTop(ev, I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_m0: I.Iwo(ev, I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: Own.SI(ev, cl, bank, vs, st, m_t),
  hb_t: I.Blk(ev, I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k_t, m_t), pc_t),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, Iq.Mch.step0(nr, mc, ev, k_t, m_t), u),
  go_d: FixFalseGoD(nr, hp, p, d_ins, r, ev, cl, bank, vs, mc, k_t)) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Iq.ExpRun(nr, a, vs, st), w => TagRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}),
            _ => Nt.Res.words(Iq.ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev)))))),
            Iq.TestRun(nr, o, x, y, vs, st), Some{False{}}, ef_st),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Ho.need(Iq.InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Tg.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, I.Env.fs(ev))))),
            Iq.ExpsRun(nr, es, vs, st), None{}, enone)))
    case Some{+ws_args} evws:
      exec.fix.false.find(nr, hp, Ck.Plain.find(nr, I.Env.fs(ev), Nt.Fn.rt{u}), p, o, x, y, a, u, es, d_ins, r, ws_args,
        ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d, {==}, hk_t, s3_t, ef_st, evws, eo_t, hvs_top, hves, hd_lt, ht_m0, hiw_m0, hsi_t, hb_t, at_t, go_callee, go_d)

def GoFixFalse(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +d: Nat) -> Type:
  @+p: Nat -> {nf == 1n+p : Nat} -> @+k_t: Nat -> @+m_t: Mm.Buffers -> @+pc_t: U32 -> @+kc_t: U32 ->
    L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))) -> Kq.Same3(I.Mch.m(mc), m_t) ->
    {Iq.TestRun(nr, o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>} -> EnvOk(nr, ev, cl, m_t, d) ->
    I.PostOut(ev, I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t) ->
    Own.SI(ev, cl, bank, vs, st, m_t) -> Own.AtF(ev, cl, bank, Iq.Mch.step0(nr, mc, ev, k_t, m_t), pc_t) ->
    ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc)

def exec.fix.branch(+nr: Ck.Rule, +hp: Nat, res: Bool, nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +d: Nat,
  +evx: {Iq.ExpRun(nr, x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {Iq.ExpRun(nr, y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +evt: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +ht_h0: I.BTop(ev, I.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_h0: I.Iwo(ev, I.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  st5: Step5R(nr, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st,
    Bool.pick(Cd.Out, res, I.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
      I.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))), mc),
  go_d_true: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc),
  go_false: GoFixFalse(nr, hp, nf, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, d)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match res nf evt st5 go_d_true go_false:
    case True{} +nf0 +et st0 gdt _:
      (+k_t, (+m_t, (+pc_t, (+kc_t, (+hk_t, (+s3_t, (hb_t, (hsi_t, at_t)))))))) = st0
      exec.fix.true(nr, hp, Iq.ExpRun(nr, a, vs, st), nf0, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d,
        {==}, hk_t, s3_t, Iq.test.run.eq(nr, o, x, y, vs, st, xw, yw, Some{True{}}, evx, evy, et), eo, hvs_top, hva, ht_h0, hiw_h0, hsi_t, hb_t, at_t, gdt)
    case False{} 0n +ef st0 _ _:
      (+k_t, (+m_t, (+pc_t, (_, (_, (_, (_, (_, at_t)))))))) = st0
      out.more.at(nr, Iq.InsBound(hp, 0n, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 0n, ev, cl, bank,
        Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc, k_t, m_t, pc_t, Li.le([k_t], [], Li.E.k{0n}, Li.E.v{0n}, Unit{}, {==}),
        Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Iq.ExpRun(nr, a, vs, st), w => TagRun(nr, 0n, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}), _ => Nt.Res.more{}),
          Iq.TestRun(nr, o, x, y, vs, st), Some{False{}}, Iq.test.run.eq(nr, o, x, y, vs, st, xw, yw, Some{False{}}, evx, evy, ef)), at_t)
    case False{} 1n++p +ef st0 _ gfl:
      (+k_t, (+m_t, (+pc_t, (+kc_t, (+hk_t, (+s3_t, (hb_t, (hsi_t, at_t)))))))) = st0
      +t = Nv.Wds.length(vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +m0 = I.FixM0(u, es, t, q0)
      +ht_m0 = K.le.trans(Ex.Out.top(m0), Ex.Out.top(I.FixH0(a, u, es, t, q0)), I.Env.top(ev), Is.oe.top(I.FixH0(a, u, es, t, q0), m0, I.fix.oe.h_m(a, u, es, t, q0)), ht_h0)
      +hiw_m0 = Is.oe.iwo(I.FixH0(a, u, es, t, q0), m0, I.fix.oe.h_m(a, u, es, t, q0), I.Env.n(ev), hiw_h0)
      gfl(p)({==})(k_t)(m_t)(pc_t)(kc_t)(hk_t)(s3_t)(Iq.test.run.eq(nr, o, x, y, vs, st, xw, yw, Some{False{}}, evx, evy, ef))(
        eo.same3(nr, ev, cl, I.Mch.m(mc), m_t, d, s3_t, eo))((ht_m0, (hiw_m0, hb_t)))(hsi_t)(at_t)

def exec.fix.test(+nr: Ck.Rule, +hp: Nat, mt: Maybe<&2, Bool>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emt: {Nt.Test.run(o, xw, yw) == mt : Maybe<&2, Bool>},
  +evx: {Iq.ExpRun(nr, x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {Iq.ExpRun(nr, y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool}, +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d_true: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc),
  go_false: GoFixFalse(nr, hp, nf, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, d)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mt emt:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        ins.run.fix.none(nr, nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{}, Iq.test.run.eq(nr, o, x, y, vs, st, xw, yw, None{}, evx, evy, enone)))
    case Some{+res} +eres:
      +t = Nv.Wds.length(vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +m0 = I.FixM0(u, es, t, q0)
      +gm = I.FixGm(u, es, t, q0)
      +h0 = I.FixH0(a, u, es, t, q0)
      +bo = Bool.pick(Cd.Out, res, h0, m0)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      phm = Ex.peel.trans(h0, gm, m0, Ex.peel.exp(a, t, t, gm), Ex.peel.go(Cd.Out.count(q0), m0))
      +_tu35 = Isq.step.test(Iq.Host(nr), o, x, y, h0, m0, xw, yw, res, I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st),
        vs, Own.Cal.saved(cl), bank, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
        Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
        hvo, hvx, hvy, evx, evy, eres, hiw, hsi, phm, hb, at)
      +hiw_h0 = iwo_step5.iwo(nr, bt, ev, cl, bank, vs, st, h0, bo, mc, _tu35)
      st5 = iwo_step5.st(nr, bt, ev, cl, bank, vs, st, h0, bo, mc, _tu35)
      exec.fix.branch(nr, hp, res, nf, o, x, y, a, u, es, d_ins, r, xw, yw, ev, cl, bank, vs, st, mc, d,
        evx, evy, eres, eo, hvs_top, hva, I.top.of_test(ev, o, x, y, t, h0, m0, htop_o), hiw_h0, st5, go_d_true, go_false)

def exec.fix.of(+nr: Ck.Rule, +hp: Nat, mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emx: {Iq.ExpRun(nr, x, vs, st) == mx : Maybe<&2, Nt.Wd>}, emy: {Iq.ExpRun(nr, y, vs, st) == my : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool}, +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d_true: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc),
  go_false: GoFixFalse(nr, hp, nf, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, d)) ->
  ExecOut(nr, Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mx my emx emy:
    case None{} _ ex _:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        ins.run.fix.none(nr, nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{},
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Iq.ExpRun(nr, y, vs, st)), Iq.ExpRun(nr, x, vs, st), None{}, ex)))
    case Some{+xw} None{} ex ey:
      out.wrong(nr, Iq.InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        ins.run.fix.none(nr, nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{},
          K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, u0 => v0 => Nt.Exp.test.run(o, u0, v0),
            Iq.ExpRun(nr, x, vs, st), Some{xw}, Iq.ExpRun(nr, y, vs, st), None{}, ex, ey)))
    case Some{+xw} Some{+yw} ex ey:
      exec.fix.test(nr, hp, Nt.Test.run(o, xw, yw), nf, o, x, y, a, u, es, d_ins, r, xw, yw, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, ex, ey, eo, hvs_top, htop_o, hvo, hvx, hvy, hva, hiw, hsi, hb, at, go_d_true, go_false)

def exec.jump.arity(+nr: Ck.Rule, +hp: Nat, ok: Bool, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, I.Env.ds(ev)), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc,
        K.trans3(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.jump{f, es}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), f), Nv.Wds.length(ws_args)), _ => Ho.tail(p, f, ws_args, I.St.nt(st, ev, Nil{}))),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), _ => Ho.tail(p, f, ws_args, I.St.nt(st, ev, Nil{}))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), f), Nv.Wds.length(xs0)), _ => Ho.tail(p, f, xs0, I.St.nt(st, ev, Nil{})))),
            Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), _ => Ho.tail(p, f, ws_args, I.St.nt(st, ev, Nil{}))),
            Nt.Fun.find(I.Env.fs(ev), f), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), _ => Ho.tail(p, f, ws_args, I.St.nt(st, ev, Nil{}))),
            Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +sp0 = Own.Cal.sp(cl)
      +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
      I.with.prog_lead(ev, I.Mch.m(mc), f, f0, ar, body_f,
        ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc),
        I.lookup.prog_env(ev, I.Mch.m(mc), f, f0, ar, body_f, Own.env_ok.pe(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hfind),
        +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => _ => +hb_f =>
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(f, I.Env.ds(ev)), 1n+sp0), 15n) =
            Li.le([Nt.Fn.depth(f, I.Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (Own.env_ok.hd_sp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), Unit{})), {==})
          +hev = Iq.exps_eval.ev(nr, es, ws_args, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st),
            Isq.exps.runs.eval(Iq.Host(nr), es, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), ws_args, evws))
          +ab = I.args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
          +hlen_ws = I.le2.fst(Nv.Wds.length(ws_args), I.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +hlim_ws = I.le2.snd(Nv.Wds.length(ws_args), I.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +jo0 = Isq.jump.put5(Iq.Host(nr), Low.is(cl), es, ws_args, I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank,
            Cd.Word32.fn{f}, t, r, I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
            Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
            I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hves, hev, hiw, hsi, Unit{}, hb, at, low.jumps(Low.is(cl)))
          jo : Isq.JumpLast5(Iq.Host(nr), Low.is(cl), Isq.How.jump{Cd.Word32.fn{f}, Isq.How.any(ws_args)}, Ct.Exps.budget(es), I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), ws_args, Own.Cal.saved(cl), bank, at_f, I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)) =
            (%I.number.fn.eq(I.Env.n(ev), f, at_f, hpl_f) : Isq.JumpLast5(Iq.Host(nr), Low.is(cl), Isq.How.jump{Cd.Word32.fn{f}, Isq.How.any(ws_args)}, Ct.Exps.budget(es), I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), ws_args, Own.Cal.saved(cl), bank, _, I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)); jo0)
          with.jump5(nr, Isq.How.jump{Cd.Word32.fn{f}, Isq.How.any(ws_args)}, f, Ct.Exps.budget(es), ev, cl, bank, ws_args, ({==}, {==}), st, at_f, mc,
            ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc), jo,
            +k1 => +m1 => bf => +hge1 => +hk1 => +s3_1 => hsi_1 => at_1 =>
              out.end(nr, Ct.Exps.budget(es), Iq.InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc, Nt.Wd.flat{Con{Nt.Wd.fun{f}, ws_args}, 1n+p}, k1, m1,
                K.le.trans(Ct.Exps.budget(es), Nat.add(Ct.Exps.budget(es), 2n), Nat.add(Nat.add(Ct.Exps.budget(es), 2n), Iq.CalBound(hp, p, I.Env.fs(ev))), K.le.add(Ct.Exps.budget(es), 2n), K.le.add(Nat.add(Ct.Exps.budget(es), 2n), Iq.CalBound(hp, p, I.Env.fs(ev)))), hk1, s3_1,
                +oks => K.trans3(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.jump{f, es}, vs, st, ev, oks),
                  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), f), Nv.Wds.length(ws_args)), _ => Ho.tail(p, f, ws_args, I.St.nt(st, ev, oks))),
                  Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), _ => Ho.tail(p, f, ws_args, I.St.nt(st, ev, oks))),
                  Ho.tail(p, f, ws_args, I.St.nt(st, ev, oks)),
                  Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), f), Nv.Wds.length(xs0)), _ => Ho.tail(p, f, xs0, I.St.nt(st, ev, oks)))),
                    Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
                  Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), _ => Ho.tail(p, f, ws_args, I.St.nt(st, ev, oks))),
                    Nt.Fun.find(I.Env.fs(ev), f), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), _ => Ho.tail(p, f, ws_args, I.St.nt(st, ev, oks))),
                    Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                ({==}, Ct.le.add(1n, k1, p, p, hge1, K.le.refl(p))), (bf, (Bool.not(bank), (at_f, (hpl_f, (hsi_1, at_1))))))))

def exec.jump.find(+nr: Ck.Rule, +hp: Nat, mf: Maybe<&2, Nt.Fun>, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emf: {Nt.Fun.find(I.Env.fs(ev), f) == mf : Maybe<&2, Nt.Fun>},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, I.Env.ds(ev)), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.jump{f, es}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), f), Nv.Wds.length(ws_args)), _ => Ho.tail(p, f, ws_args, I.St.nt(st, ev, Nil{}))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), f), Nv.Wds.length(xs0)), _ => Ho.tail(p, f, xs0, I.St.nt(st, ev, Nil{})))),
            Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), _ => Ho.tail(p, f, ws_args, I.St.nt(st, ev, Nil{}))),
            Nt.Fun.find(I.Env.fs(ev), f), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.jump.arity(nr, hp, Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, f, es, r, ws_args, f0, ar, body_f,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, evws, hfind, eo, hvs_top, htop_o, hves, hd_le, hiw, hsi, hb, at)

def exec.jump.of(+nr: Ck.Rule, +hp: Nat, mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emws: {Iq.ExpsRun(nr, es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, I.Env.ds(ev)), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(I.Env.fs(ev), f), Nv.Wds.length(xs0)), _ => Ho.tail(p, f, xs0, I.St.nt(st, ev, Nil{})))),
          Iq.ExpsRun(nr, es, vs, st), None{}, enone))
    case Some{+ws_args} evws:
      exec.jump.find(nr, hp, Nt.Fun.find(I.Env.fs(ev), f), p, f, es, r, ws_args, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eo, hvs_top, htop_o, hves, hd_le, hiw, hsi, hb, at)

def goto.run.eq(+nr: Ck.Rule, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +oks: List<&2, Bool>,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn,
  evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  eve: {Iq.ExpRun(nr, e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>},
  efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>}) ->
  {TagRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, oks) ==
   Nt.Res.goto(Ck.Plain.find(nr, I.Env.fs(ev), g), Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, oks))) : Nt.Res}:
  K.trans3(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, oks),
    Nt.Res.word(Iq.ExpRun(nr, e, vs, st), +x0 => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), _ => Tg.gone(p, x0, Ho.Name(Nt.Wd.fn(x0)), ws_args, I.St.nt(st, ev, oks)))),
    Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(wg)), Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, Ho.Name(Nt.Wd.fn(wg)), ws_args, I.St.nt(st, ev, oks))),
    Nt.Res.goto(Ck.Plain.find(nr, I.Env.fs(ev), g), Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, oks))),
    Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), +x0 => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), _ => Tg.gone(p, x0, Ho.Name(Nt.Wd.fn(x0)), xs0, I.St.nt(st, ev, oks))))),
      Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
    Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, +x0 => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), _ => Tg.gone(p, x0, Ho.Name(Nt.Wd.fn(x0)), ws_args, I.St.nt(st, ev, oks)))),
      Iq.ExpRun(nr, e, vs, st), Some{wg}, eve),
    Equal.cong(Maybe<&2, Nt.Fn>, Nt.Res, +z => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), z), Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, Ho.Name(z), ws_args, I.St.nt(st, ev, oks))),
      Nt.Wd.fn(wg), Some{g}, efn))

def exec.goto.arity(+nr: Ck.Rule, +hp: Nat, ok: Bool, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body_g: Nt.Ins,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {Iq.ExpRun(nr, e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>}, +efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>},
  +hfind: {Ck.Plain.find(nr, I.Env.fs(ev), g) == Some{Nt.Fun{f0, ar, body_g}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(I.Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match ok eok:
    case False{} +ef:
      +t = Nv.Wds.length(vs)
      +b1 = Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es))
      +_tu38 = Isq.exps.runs.eval(Iq.Host(nr), es, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), ws_args, evws)
      +elen_ws = Iq.exps_eval.len(nr, es, ws_args, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), _tu38)
      +hev = Iq.exps_eval.ev(nr, es, ws_args, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), _tu38)
      I.with.prog_lead(ev, I.Mch.m(mc), g, f0, ar, body_g,
        ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc),
        I.lookup.prog_env(ev, I.Mch.m(mc), g, f0, ar, body_g, Own.env_ok.pe(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), Cat.found(nr, I.Env.fs(ev), g, Nt.Fun{f0, ar, body_g}, hfind)),
        +at_g => +hpl_g => +hlt_ar => _ => _ => _ => +hfat_g => _ => _ => _ =>
          +_tu39 = I.any_takes.prog_env(ev, I.Mch.m(mc), List.length(&2, Nt.Exp, es), Own.env_ok.pe(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hany)
          +hlt_es = I.any_takes.lt(ev, List.length(&2, Nt.Exp, es), _tu39)
          +hle_es = I.any_takes.le(ev, List.length(&2, Nt.Exp, es), _tu39)
          +hlen_ws : Li.Le(Nv.Wds.length(ws_args), I.Env.top(ev)) =
            (%Equal.sym(Nat, Nv.Wds.length(ws_args), List.length(&2, Nt.Exp, es), elen_ws) : Li.Le(_, I.Env.top(ev)); hle_es)
          +hlim_ws : Li.Le(Nv.Wds.length(ws_args), Nu.n32768()) =
            (%Equal.sym(Nat, Nv.Wds.length(ws_args), List.length(&2, Nt.Exp, es), elen_ws) : Li.Le(_, Nu.n32768());
             Li.le([List.length(&2, Nt.Exp, es)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n32768()}}], Li.E.v{0n}, Li.E.k{Nu.n32768()}, (K.lt.le(List.length(&2, Nt.Exp, es), Nu.n32768(), hlt_es), Unit{}), {==}))
          +hne_es : {Nat.is_eq(ar, List.length(&2, Nt.Exp, es)) == False{} : Bool} = (%elen_ws : {Nat.is_eq(ar, _) == False{} : Bool}; ef)
          +et = K.trans3(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
            Nt.Res.goto(Ck.Plain.find(nr, I.Env.fs(ev), g), Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, Nil{}))),
            Nt.Res.goto.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_g, _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, Nil{}))),
            Nt.Res.trap{}, goto.run.eq(nr, p, e, es, vs, st, ev, Nil{}, ws_args, wg, g, evws, eve, efn),
            Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, Nil{}))),
              Ck.Plain.find(nr, I.Env.fs(ev), g), Some{Nt.Fun{f0, ar, body_g}}, hfind),
            Equal.cong(Bool, Nt.Res, k => Nt.Res.goto.if(k, body_g, _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, Nil{}))),
              Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef))
          out.trap(nr, b1, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
            K.le.trans(b1, Nat.add(b1, 2n), Nat.add(Nat.add(b1, 2n), Iq.CalBound(hp, p, I.Env.fs(ev))), K.le.add(b1, 2n), K.le.add(Nat.add(b1, 2n), Iq.CalBound(hp, p, I.Env.fs(ev)))), et,
            Isq.goto.put.wrong5(Iq.Host(nr), Low.is(cl), es, ws_args, I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank,
              e, wg, at_g, U32.from_nat(List.length(&2, Nt.Exp, es)), U32.from_nat(ar), t, r,
              I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
              Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
              I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hve, hves, eve, hev,
              +lo => +hi => hre => I.wd.fn.elo(wg, I.Env.n(ev), g, at_g, efn, hpl_g, lo, hi, hre),
              hfat_g, I.u32.ne.of_nat_ne(ar, List.length(&2, Nt.Exp, es), hlt_ar, hlt_es, hne_es), hiw, hsi, Unit{}, hb, at, goto.low(cl, d, hd14, Own.env_ok.hd_sp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo))))))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +sp0 = Own.Cal.sp(cl)
      +b1 = Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es))
      +_tu38 = Isq.exps.runs.eval(Iq.Host(nr), es, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), ws_args, evws)
      +elen_ws = Iq.exps_eval.len(nr, es, ws_args, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), _tu38)
      +hev = Iq.exps_eval.ev(nr, es, ws_args, vs, I.St.ws(st), I.St.gs_r(st), I.St.pg(st), _tu38)
      +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
      I.with.prog_lead(ev, I.Mch.m(mc), g, f0, ar, body_g,
        ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc),
        I.lookup.prog_env(ev, I.Mch.m(mc), g, f0, ar, body_g, Own.env_ok.pe(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), Cat.found(nr, I.Env.fs(ev), g, Nt.Fun{f0, ar, body_g}, hfind)),
        +at_g => +hpl_g => +hlt_ar => +hvi_g => +htop_g => +hiw_g => +hfat_g => +to_g => _ => +hb_g =>
          +hd_sp_g : Li.Le(Nat.add(Nt.Fn.depth(g, I.Env.ds(ev)), 1n+sp0), 15n) =
            Li.le([Nt.Fn.depth(g, I.Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.v{0n}, Li.E.k{14n}}, Li.Two{Li.E.k{14n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}, (I.fn.depth.le14(g, I.Env.ds(ev)), (hd14, (Own.env_ok.hd_sp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), Unit{}))), {==})
          +ear_es = Equal.trans(Nat, ar, Nv.Wds.length(ws_args), List.length(&2, Nt.Exp, es), ear, elen_ws)
          +_tu40 = I.args.bounds(ev, ar, body_g, ws_args, ear, hlt_ar, htop_g)
          +hlen_ws = I.le2.fst(Nv.Wds.length(ws_args), I.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), _tu40)
          +hlim_ws = I.le2.snd(Nv.Wds.length(ws_args), I.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), _tu40)
          +hfat_es : F.At(I.Mch.m(mc), 3, at_g, U32.from_nat(List.length(&2, Nt.Exp, es))) = (%ear_es : F.At(I.Mch.m(mc), 3, at_g, U32.from_nat(_)); hfat_g)
          jo : Isq.JumpLast5(Iq.Host(nr), Low.is(cl), Isq.How.goto{wg, Isq.How.any(ws_args)}, b1, I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), ws_args, Own.Cal.saved(cl), bank, at_g, I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev)) =
            Isq.goto.put.ok5(Iq.Host(nr), Low.is(cl), es, ws_args, I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank,
              e, wg, at_g, U32.from_nat(List.length(&2, Nt.Exp, es)), t, r,
              I.Mch.cfg(mc), I.Mch.m(mc), pc, kc, 4294967295, I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev), I.Env.most(ev), t,
              Own.env_ok.top1(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, Own.env_ok.hsp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)),
              I.env_ok.bools(ev), Own.env_ok.inj(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo)), hve, hves, eve, hev,
              +lo => +hi => hre => I.wd.fn.elo(wg, I.Env.n(ev), g, at_g, efn, hpl_g, lo, hi, hre), hfat_es, hiw, hsi, Unit{}, hb, at, goto.low(cl, d, hd14, Own.env_ok.hd_sp(ev, cl, I.Mch.m(mc), d, eo.of(nr, ev, cl, I.Mch.m(mc), d, eo))))
          with.jump5(nr, Isq.How.goto{wg, Isq.How.any(ws_args)}, g, b1, ev, cl, bank, ws_args, {==}, st, at_g, mc,
            ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc),
            jo,
            +k1 => +m1 => bf => +hge1 => +hk1 => +s3_1 => hsi_1 => at_1 =>
              out.end(nr, b1, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc, Nt.Wd.flat{Con{Nt.Wd.flat{Con{wg, Con{Nt.Wd.fun{g}, Nil{}}}, 0n}, ws_args}, 1n+p}, k1, m1,
                K.le.trans(b1, Nat.add(b1, 2n), Nat.add(Nat.add(b1, 2n), Iq.CalBound(hp, p, I.Env.fs(ev))), K.le.add(b1, 2n), K.le.add(Nat.add(b1, 2n), Iq.CalBound(hp, p, I.Env.fs(ev)))), hk1, s3_1,
                +oks => K.trans3(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, oks),
                  Nt.Res.goto(Ck.Plain.find(nr, I.Env.fs(ev), g), Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, oks))),
                  Nt.Res.goto.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_g, _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, oks))),
                  Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, oks)), goto.run.eq(nr, p, e, es, vs, st, ev, oks, ws_args, wg, g, evws, eve, efn),
                  Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, oks))),
                    Ck.Plain.find(nr, I.Env.fs(ev), g), Some{Nt.Fun{f0, ar, body_g}}, hfind),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.goto.if(k, body_g, _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, oks))),
                    Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                ({==}, Ct.le.add(1n, k1, p, p, hge1, K.le.refl(p))), (bf, (Bool.not(bank), (at_g, (hpl_g, (hsi_1, at_1))))))))

def exec.goto.find(+nr: Ck.Rule, +hp: Nat, mf: Maybe<&2, Nt.Fun>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emf: {Ck.Plain.find(nr, I.Env.fs(ev), g) == mf : Maybe<&2, Nt.Fun>},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {Iq.ExpRun(nr, e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>}, +efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(I.Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
          Nt.Res.goto(Ck.Plain.find(nr, I.Env.fs(ev), g), Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, Nil{}))),
          Nt.Res.wrong{}, goto.run.eq(nr, p, e, es, vs, st, ev, Nil{}, ws_args, wg, g, evws, eve, efn),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, g, ws_args, I.St.nt(st, ev, Nil{}))),
            Ck.Plain.find(nr, I.Env.fs(ev), g), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_g}} hfind:
      exec.goto.arity(nr, hp, Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, e, es, r, ws_args, wg, g, f0, ar, body_g,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, evws, eve, efn, hfind, eo, hvs_top, htop_o, hve, hves, hany, hd14, hiw, hsi, hb, at)

def exec.goto.fn(+nr: Ck.Rule, +hp: Nat, mg: Maybe<&2, Nt.Fn>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emg: {Nt.Wd.fn(wg) == mg : Maybe<&2, Nt.Fn>},
  +evws: {Iq.ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {Iq.ExpRun(nr, e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(I.Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match mg emg:
    case None{} enone:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        K.trans3(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), +x0 => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), _ => Tg.gone(p, x0, Ho.Name(Nt.Wd.fn(x0)), ws_args, I.St.nt(st, ev, Nil{})))),
          Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(wg)), Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, Ho.Name(Nt.Wd.fn(wg)), ws_args, I.St.nt(st, ev, Nil{}))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), +x0 => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), _ => Tg.gone(p, x0, Ho.Name(Nt.Wd.fn(x0)), xs0, I.St.nt(st, ev, Nil{}))))),
            Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, +x0 => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), _ => Tg.gone(p, x0, Ho.Name(Nt.Wd.fn(x0)), ws_args, I.St.nt(st, ev, Nil{})))),
            Iq.ExpRun(nr, e, vs, st), Some{wg}, eve),
          Equal.cong(Maybe<&2, Nt.Fn>, Nt.Res, +z => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), z), Nv.Wds.length(ws_args), _ => Tg.gone(p, wg, Ho.Name(z), ws_args, I.St.nt(st, ev, Nil{}))),
            Nt.Wd.fn(wg), None{}, enone)))
    case Some{+g} efn:
      exec.goto.find(nr, hp, Ck.Plain.find(nr, I.Env.fs(ev), g), p, e, es, r, ws_args, wg, g, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eve, efn, eo, hvs_top, htop_o, hve, hves, hany, hd14, hiw, hsi, hb, at)

def exec.goto.of(+nr: Ck.Rule, +hp: Nat, mws: Maybe<&2, List<&2, Nt.Wd>>, me: Maybe<&2, Nt.Wd>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  emws: {Iq.ExpsRun(nr, es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>}, eme: {Iq.ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), I.Env.top(ev)),
  +htop_o: I.BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(I.Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: I.Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)),
  hb: I.Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), I.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match mws me emws eme:
    case None{} _ enone _:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), +x0 => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), _ => Tg.gone(p, x0, Ho.Name(Nt.Wd.fn(x0)), xs0, I.St.nt(st, ev, Nil{}))))),
          Iq.ExpsRun(nr, es, vs, st), None{}, enone))
    case Some{+ws_args} None{} evws enone:
      out.wrong(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        Equal.trans(Nt.Res, TagRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
          Nt.Res.word(Iq.ExpRun(nr, e, vs, st), +x0 => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), _ => Tg.gone(p, x0, Ho.Name(Nt.Wd.fn(x0)), ws_args, I.St.nt(st, ev, Nil{})))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Iq.ExpRun(nr, e, vs, st), +x0 => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), _ => Tg.gone(p, x0, Ho.Name(Nt.Wd.fn(x0)), xs0, I.St.nt(st, ev, Nil{}))))),
            Iq.ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, +x0 => Nt.Res.goto(Ck.Plain.named(nr, I.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), _ => Tg.gone(p, x0, Ho.Name(Nt.Wd.fn(x0)), ws_args, I.St.nt(st, ev, Nil{})))),
            Iq.ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+ws_args} Some{+wg} evws eve:
      exec.goto.fn(nr, hp, Nt.Wd.fn(wg), p, e, es, r, ws_args, wg, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eve, eo, hvs_top, htop_o, hve, hves, hany, hd14, hiw, hsi, hb, at)

# The runs without a mark
# -----------------------

# this code calls only Rt.copy, Rt.move and Rt.follow, up to where it goes on with another function
def Clean(c: Nt.Ins) -> Bool:
  match c:
    case Nt.Ins.let{_, d}:
      Clean(d)
    case Nt.Ins.if{_, _, _, h, m}:
      Clean(h) && Clean(m)
    case Nt.Ins.cell{_, _, d}:
      Clean(d)
    case Nt.Ins.store{_, _, _, d}:
      Clean(d)
    case Nt.Ins.set{_, _, d}:
      Clean(d)
    case Nt.Ins.put{_, _, _, d}:
      Clean(d)
    case Nt.Ins.grow{_, d}:
      Clean(d)
    case Nt.Ins.flat_get{_, d}:
      Clean(d)
    case Nt.Ins.flat_set{_, _, d}:
      Clean(d)
    case Nt.Ins.flat_grow{_, d}:
      Clean(d)
    case Nt.Ins.call{+u, _, d}:
      Iq.Kin(u) && Clean(d)
    case Nt.Ins.fix{_, _, _, _, _, _, _}:
      False{}
    case Nt.Ins.jump{_, _}:
      True{}
    case Nt.Ins.goto{_, _}:
      True{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

def mark.none(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: I.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +u: Nat, nb: {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == False{} : Bool}) -> GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u):
  eb => +ws => +body_f => +at_f => +to_f => +pc_c => +k1 => +m1 => +kc_f => +f0 => +ar => _ => _ => _ => _ => _ => _ => _ =>
    K.ft(Iq.MarkOut(nr, Iq.CalBound(hp, p, I.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), u, body_f, ws, st, Iq.Mch.step0(nr, mc, ev, k1, m1)), Equal.trans(Bool, True{}, Ly.Fn.is_bulk(Nt.Fn.rt{u}), False{}, Equal.sym(Bool, Ly.Fn.is_bulk(Nt.Fn.rt{u}), True{}, eb), nb))

def exec.none(+nr: Ck.Rule, +hp: Nat, nf: Nat, c: Nt.Ins, +r: Cd.Out, +ev: I.Env, +cl: Own.Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +kn: {Iq.Kins(I.Env.fs(ev)) == True{} : Bool}, +eo: EnvOk(nr, ev, cl, I.Mch.m(mc), d), +co: I.CodeOk(ev, c, r, vs, I.Mch.m(mc), pc, kc, d),
  +hsi: Own.SI(ev, cl, bank, vs, st, I.Mch.m(mc)), at: Own.AtF(ev, cl, bank, mc, pc), cn: {Clean(c) == True{} : Bool}) ->
  ExecOut(nr, Iq.InsBound(hp, nf, c, I.Env.fs(ev)), nf, ev, cl, c, vs, st, mc):
  match nf c co cn:
    case +nf0 Nt.Ins.let{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      exec.let.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hve, hvs_top, htop0, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1, cn0))
    case +nf0 Nt.Ins.if{+o, +x, +y, +h_ins, +m_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} +cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), m_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvm = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), m_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), v1)
      +hvh = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), v1)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v2)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v2)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v3)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v3)
      exec.if.of(nr, hp, Iq.ExpRun(nr, x, vs, st), Iq.ExpRun(nr, y, vs, st), nf0, o, x, y, h_ins, m_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, h_ins, Cd.Ins.code(m_ins, t, r), ev, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvh, (hvs_top, po)), hsi1, at1, K.and.l(Clean(h_ins), Clean(m_ins), cn0)),
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, m_ins, r, ev, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvm, (hvs_top, po)), hsi1, at1, K.and.r(Clean(h_ins), Clean(m_ins), cn0)))
    case +nf0 Nt.Ins.cell{+ct, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.all_valid(es, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      exec.cell.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), nf0, ct, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1, cn0))
    case +nf0 Nt.Ins.store{+a, +i, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      exec.store.of(nr, hp, Iq.ExpRun(nr, a, vs, st), nf0, a, i, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hva, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1, cn0))
    case +nf0 Nt.Ins.set{+i, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Reg.is_set(i) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Reg.is_set(i) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hi8 = K.and.l(Va.Reg.is_set(i), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Reg.is_set(i), Va.Exp.is_valid(e, t), v1)
      exec.set.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, i, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, hi8, eo, hvs_top, htop0, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1, cn0))
    case +nf0 Nt.Ins.put{+a, +x, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(e, t), v1)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(x, t), v2)
      +hvx = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(x, t), v2)
      exec.put.of(nr, hp, nf0, a, x, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        I.wd.place.split(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), eo, hvs_top, htop0, hva, hvx, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1, cn0))
    case +nf0 Nt.Ins.grow{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hvq = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq)
      +hvd = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      exec.grow.of(nr, hp, False{}, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, K.and.r(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq), hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1, cn0))
    case +nf0 Nt.Ins.flat_get{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      exec.flat_get.of(nr, hp, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1, cn0))
    case +nf0 Nt.Ins.flat_set{+a, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      exec.flat_set.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, a, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hva, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1, cn0))
    case +nf0 Nt.Ins.flat_grow{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hvq = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq)
      +hvd = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      exec.grow.of(nr, hp, True{}, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, K.and.r(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq), hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1, cn0))
    case +nf0 Nt.Ins.ret{+e} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} _:
      exec.ret.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, e, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hvi0, hiw0, hsi, hb0, at)
    case +nf0 Nt.Ins.trap{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, hb0}}}} _:
      exec.trap(nr, hp, nf0, r, ev, cl, bank, vs, st, mc, pc, kc, d, eo, hsi, hb0, at)
    case 0n Nt.Ins.call{+u, +es, +d_ins} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}} _:
      out.more.at(nr, Iq.InsBound(hp, 0n, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.call{u, es, d_ins}, vs, st, mc, 0n, I.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.call{+u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} +cn0:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +hcv = K.and.r(Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d), hcv)
      exec.call.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), p, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hd_lt, hiw0, hsi, hb0, at,
        +ws_args => +body_f => +at_f => +pc_c => +k1 => +m1 => +kc_f => +f0 => +ar0 => +hf => eo1 => co1 => hsi_1 => at_1 =>
          Iq.exec.sub(nr, hp, p, ev, Nt.Fn.rt{u}, Own.Cal.push(cl, pc_c, bank, vs), False{}, body_f, ws_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1), Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), eo1, hsi_1,
            +eo2 => +hsi2 => Iq.exec.none(nr, hp, p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, I.Env.at(ev, Nt.Fn.rt{u}), Own.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), kn, eo2, co1, hsi2, at_1, Iq.kin.body(u, I.Env.fs(ev), f0, ar0, body_f, K.and.l(Iq.Kin(u), Clean(d_ins), cn0), kn, hf))),
        mark.none(nr, hp, p, ev, cl, bank, vs, st, mc, u, Iq.kin.no(u, K.and.l(Iq.Kin(u), Clean(d_ins), cn0))),
        +w_out => +st2 => +k1 => +k2 => +m2 => +pc_c => +kc_a => +gs2 => +s3 => pc0 => hsi2 => at2 =>
          exec.none(nr, hp, 1n+p, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4), kc_a, d, kn, eo.same3(nr, ev, cl, I.Mch.m(mc), m2, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w_out, m2, U32.add(pc_c, 4), kc_a, d, hvd, pc0), hsi2, at2, K.and.r(Iq.Kin(u), Clean(d_ins), cn0)))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} _ cn0:
      K.ff(ExecOut(nr, Iq.InsBound(hp, 0n, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 0n, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc), cn0)
    case 1n++p Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} _ cn0:
      K.ff(ExecOut(nr, Iq.InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, I.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc), cn0)
    case 0n Nt.Ins.jump{+f, +es} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}} _:
      out.more.at(nr, Iq.InsBound(hp, 0n, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.jump{f, es}, vs, st, mc, 0n, I.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.jump{+f, +es} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} _:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, I.Env.ds(ev)), d), hvi0)
      +hd_le = K.and.r(Va.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, I.Env.ds(ev)), d), hvi0)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), v1)
      exec.jump.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), p, f, es, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hd_le, hiw0, hsi, hb0, at)
    case 0n Nt.Ins.goto{+e, +es} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}} _:
      out.more.at(nr, Iq.InsBound(hp, 0n, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.goto{e, es}, vs, st, mc, 0n, I.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.goto{+e, +es} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} _:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), hvi0)
      +hd14 = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), hvi0)
      +v2 = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), v1)
      +hany = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), v1)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.all_valid(es, t), v2)
      +hves = K.and.r(Va.Exp.is_valid(e, t), Va.Exp.all_valid(es, t), v2)
      exec.goto.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), Iq.ExpRun(nr, e, vs, st), p, e, es, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hve, hves, hany, hd14, hiw0, hsi, hb0, at)
