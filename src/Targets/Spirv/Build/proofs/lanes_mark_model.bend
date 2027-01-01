# What a marked call gives in the model
# =====================================
#
# A run under a rule that asks about the marks takes a call of Rt.scan or Rt.slide by Call.run of ../../../../Compiler/Native/proofs/checked.bend. LEMMAS scan, slide: such a call is wrong, or takes more steps, or it gives the state that the mark leaves, for any
# answers of the engine; and then the call starts at a place of ./lanes_mark_rounds.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as Og
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Gd
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Gst
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/bulk_mark_is.bend as Bmi
import ../../../../Compiler/Runtime/proofs/round_oks.bend as Ro
import ../../../../Compiler/Runtime/proofs/round_does.bend as D0
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/same_res.bend as Sm
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/ruled_ins.bend as Iq
import ./lanes_bulk_left.bend as Lf
import ./lanes_bulk_scan.bend as Bsc
import ./lanes_scan_left.bend as Scl
import ./lanes_slide_left.bend as Sld
import ./lanes_slide_law.bend as Sll
import ./lanes_mark_rounds.bend as Mr

# The call
# --------

def CR(+nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +xs: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ck.Call.run(nr, Nt.Fn.rt{u}, xs, s, Nt.Ins.run(p, b, xs, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs))

def R0(+m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.num{0n}, Mr.St(m, gs, pg, max, oks)}

# a: what the whole code gives with no answers
def Met(+nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +us: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +a: Nt.Res, +m2: Ss.Ws(), +gs2: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>) -> Data:
  {CR(nr, p, u, b, us, Ro.State.oks(s, oks), fs) == Ck.Meet(Ro.Res.oks(a, oks), R0(m2, gs2, pg, max, oks)) : Nt.Res}

def met(+nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +us: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +u2: Ss.Ws(), +m2: Ss.Ws(), +gs2: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +mk: {Ck.Marked(nr, Nt.Fn.rt{u}) == True{} : Bool},
  +ent: {Bm.Fn.entry(Nt.Fn.rt{u}, us, Ro.State.oks(s, oks)) == Some{Bm.Entry{u2, Mr.St(m2, gs2, pg, max, oks)}} : Maybe<&2, Bm.Entry>}, +ok: {Ck.Spots.ok(nr, Bm.Fn.writes(Nt.Fn.rt{u}, us, Ro.State.oks(s, oks))) == True{} : Bool},
  +go: {Ck.Ins.run(nr, p, b, u2, Mr.St(m2, gs2, pg, max, oks), fs) == R0(m2, gs2, pg, max, oks) : Nt.Res}, +al: {Nt.Ins.run(p, b, us, Ro.State.oks(s, oks), fs) == Ro.Res.oks(Nt.Ins.run(p, b, us, s, fs), oks) : Nt.Res}) ->
  Met(nr, p, u, b, us, s, fs, Nt.Ins.run(p, b, us, s, fs), m2, gs2, pg, max, oks):
  +t = Ro.State.oks(s, oks)
  +f = {Nt.Fn.rt{u} : Nt.Fn}
  +r = R0(m2, gs2, pg, max, oks)
  +a = Ro.Res.oks(Nt.Ins.run(p, b, us, s, fs), oks)
  %Equal.sym(Bool, Ck.Marked(nr, f), True{}, mk) : {Ck.Call.if(_, nr, f, us, t, Nt.Ins.run(p, b, us, t, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)) == Ck.Meet(a, r) : Nt.Res}
  %Equal.sym(Maybe<&2, Bm.Entry>, Bm.Fn.entry(f, us, t), Some{Bm.Entry{u2, Mr.St(m2, gs2, pg, max, oks)}}, ent) : {Ck.Mark.run(_, Ck.Spots.ok(nr, Bm.Fn.writes(f, us, t)), Nt.Ins.run(p, b, us, t, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)) == Ck.Meet(a, r) : Nt.Res}
  %Equal.sym(Bool, Ck.Spots.ok(nr, Bm.Fn.writes(f, us, t)), True{}, ok) : {Bool.pick(Nt.Res, _, Ck.Meet(Nt.Ins.run(p, b, us, t, fs), Ck.Ins.run(nr, p, b, u2, Mr.St(m2, gs2, pg, max, oks), fs)), Nt.Res.wrong{}) == Ck.Meet(a, r) : Nt.Res}
  %Equal.sym(Nt.Res, Nt.Ins.run(p, b, us, t, fs), a, al) : {Ck.Meet(_, Ck.Ins.run(nr, p, b, u2, Mr.St(m2, gs2, pg, max, oks), fs)) == Ck.Meet(a, r) : Nt.Res}
  %Equal.sym(Nt.Res, Ck.Ins.run(nr, p, b, u2, Mr.St(m2, gs2, pg, max, oks), fs), r, go) : {Ck.Meet(a, _) == Ck.Meet(a, r) : Nt.Res}
  {==}

# what the call gives
def Gives(+nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +us: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +m2: Ss.Ws(), +gs2: Ss.Ws(), +pg: Nat, +max: Nat) -> Type:
  @+oks: List<&2, Bool> -> {CR(nr, p, u, b, us, Ro.State.oks(s, oks), fs) == R0(m2, gs2, pg, max, oks) : Nt.Res}

def Stops(+nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +us: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Gc.Alt({CR(nr, p, u, b, us, Ro.State.oks(s, Nil{}), fs) == Nt.Res.wrong{} : Nt.Res}, {CR(nr, p, u, b, us, Ro.State.oks(s, Nil{}), fs) == Nt.Res.more{} : Nt.Res})

def Out(+nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +us: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +m2: Ss.Ws(), +gs2: Ss.Ws(), +pg: Nat, +max: Nat) -> Type:
  Either<&2, &1, Stops(nr, p, u, b, us, s, fs), Gives(nr, p, u, b, us, s, fs, m2, gs2, pg, max)>

def out.ret(b0: Bool, +nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +us: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +ma: Ss.Ws(), +ga: Ss.Ws(), +pa: Nat, +xa: Nat, +oa: List<&2, Bool>, +m2: Ss.Ws(), +gs2: Ss.Ws(), +pg: Nat, +max: Nat,
  e: {Sm.Same(Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, Nil{})}, R0(m2, gs2, pg, max, Nil{})) == b0 : Bool}, c0: Met(nr, p, u, b, us, s, fs, Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, oa)}, m2, gs2, pg, max, Nil{}),
  cs: @+oks: List<&2, Bool> -> Met(nr, p, u, b, us, s, fs, Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, oa)}, m2, gs2, pg, max, oks)) -> Out(nr, p, u, b, us, s, fs, m2, gs2, pg, max):
  match b0:
    case False{}:
      Inl{Inl{Equal.trans(Nt.Res, CR(nr, p, u, b, us, Ro.State.oks(s, Nil{}), fs), Ck.Meet(Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, Nil{})}, R0(m2, gs2, pg, max, Nil{})), Nt.Res.wrong{}, c0,
        Equal.cong(Bool, Nt.Res, z => Bool.pick(Nt.Res, z, R0(m2, gs2, pg, max, Nil{}), Nt.Res.wrong{}), Sm.Same(Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, Nil{})}, R0(m2, gs2, pg, max, Nil{})), False{}, e))}}
    case True{}:
      +q = {Sm.same.eq(Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, Nil{})}, R0(m2, gs2, pg, max, Nil{}), e) : {Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, Nil{})} == R0(m2, gs2, pg, max, Nil{}) : Nt.Res}}
      Inr{+oks => Equal.trans(Nt.Res, CR(nr, p, u, b, us, Ro.State.oks(s, oks), fs), Ck.Meet(Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, oks)}, R0(m2, gs2, pg, max, oks)), R0(m2, gs2, pg, max, oks), cs(oks),
        (%Equal.sym(Nt.Res, Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, oks)}, R0(m2, gs2, pg, max, oks), Equal.cong(Nt.Res, Nt.Res, z => Ro.Res.oks(z, oks), Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, Nil{})}, R0(m2, gs2, pg, max, Nil{}), q)) : {Ck.Meet(_, R0(m2, gs2, pg, max, oks)) == R0(m2, gs2, pg, max, oks) : Nt.Res};
          Equal.cong(Bool, Nt.Res, z => Bool.pick(Nt.Res, z, R0(m2, gs2, pg, max, oks), Nt.Res.wrong{}), Sm.Same(R0(m2, gs2, pg, max, oks), R0(m2, gs2, pg, max, oks)), True{}, Sm.same.ret(Nt.Wd.num{0n}, Mr.St(m2, gs2, pg, max, oks)))))}

def out(a: Nt.Res, +nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +us: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +m2: Ss.Ws(), +gs2: Ss.Ws(), +pg: Nat, +max: Nat, c0: Met(nr, p, u, b, us, s, fs, a, m2, gs2, pg, max, Nil{}), cs: @+oks: List<&2, Bool> -> Met(nr, p, u, b, us, s, fs, a, m2, gs2, pg, max, oks)) -> Out(nr, p, u, b, us, s, fs, m2, gs2, pg, max):
  match a c0 cs:
    case Nt.Res.ret{+w, Nt.State{+ma, +ga, +pa, +xa, +oa}} d0 ds:
      out.ret(Sm.Same(Nt.Res.ret{w, Mr.St(ma, ga, pa, xa, Nil{})}, R0(m2, gs2, pg, max, Nil{})), nr, p, u, b, us, s, fs, w, ma, ga, pa, xa, oa, m2, gs2, pg, max, {==}, d0, ds)
    case Nt.Res.trap{} d0 _:
      Inl{Inl{d0}}
    case Nt.Res.wrong{} d0 _:
      Inl{Inl{d0}}
    case Nt.Res.more{} d0 _:
      Inl{Inr{d0}}

# The code ends at once
# ---------------------

def quit(+nr: Ck.Rule, p: Nat, +h: Nt.Ins, +x: Nt.Exp, +y: Nt.Exp, +ls: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +e: {Ck.State.test(nr, Mr.St(m, gs, pg, max, oks), Nt.Test.lt{}, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}) -> {Ck.Ins.run(nr, p, Nt.Ins.if{Nt.Test.lt{}, x, y, h, Rt.Ret(Nt.Wd.num{0n})}, ls, Mr.St(m, gs, pg, max, oks), fs) == R0(m, gs, pg, max, oks) : Nt.Res}:
  match p:
    case 0n:
      Gd.if.to(Ck.State.test(nr, Mr.St(m, gs, pg, max, oks), Nt.Test.lt{}, x, y, ls), False{}, u => Ck.Ins.run(nr, 0n, h, ls, Mr.St(m, gs, pg, max, oks), fs), u => Ck.Ins.run(nr, 0n, Rt.Ret(Nt.Wd.num{0n}), ls, Mr.St(m, gs, pg, max, oks), fs), R0(m, gs, pg, max, oks), e, {==})
    case 1n+(+q):
      Gd.if.to(Ck.State.test(nr, Mr.St(m, gs, pg, max, oks), Nt.Test.lt{}, x, y, ls), False{}, u => Ck.Ins.run(nr, 1n+q, h, ls, Mr.St(m, gs, pg, max, oks), fs), u => Ck.Ins.run(nr, 1n+q, Rt.Ret(Nt.Wd.num{0n}), ls, Mr.St(m, gs, pg, max, oks), fs), R0(m, gs, pg, max, oks), e, {==})

def Then(c: Nt.Ins) -> Nt.Ins:
  match c:
    case Nt.Ins.if{_, _, _, h, _}:
      h
    case c0:
      c0

def code.scan(+nr: Ck.Rule, +p: Nat, +x: Nat, +m: Ss.Ws(), +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +le: Li.Le(top, x)) ->
  {Ck.Ins.run(nr, p, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{top}, ur), pg, max, oks), fs) == R0(m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{top}, ur), pg, max, oks) : Nt.Res}:
  quit(nr, p, Then(Gd.Fun.body(Rt.Fun.scan())), Rt.L(0n), Rt.Reg(Nt.Reg.top()), [Nt.Wd.adr{x}], m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{top}, ur), pg, max, oks, fs, Og.lt.no(x, top, le))

def code.slide(+nr: Ck.Rule, +p: Nat, +x: Nat, +j: Nat, +m: Ss.Ws(), +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +le: Li.Le(top, x)) ->
  {Ck.Ins.run(nr, p, Rl.Slide.code(), [Nt.Wd.adr{x}, Nt.Wd.adr{j}], Mr.St(m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{top}, ur), pg, max, oks), fs) == R0(m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{top}, ur), pg, max, oks) : Nt.Res}:
  quit(nr, p, Then(Rl.Slide.code()), Rt.L(0n), Rt.Reg(Nt.Reg.top()), [Nt.Wd.adr{x}, Nt.Wd.adr{j}], m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{top}, ur), pg, max, oks, fs, Og.lt.no(x, top, le))

def linked(+fs: List<&2, Nt.Fun>, h: Iq.Runs(fs)) -> Ro.Entries(Ro.Five(), Ro.Five(), fs):
  ((a, (b, c)), (d, e)) = h
  Ro.five(fs, a, b, c, d, e)

# what a call gives, with the state at its end
def Ends(+nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +us: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +e: Bm.Entry, +pg: Nat, +max: Nat) -> Type:
  Sigma<&2, &1, Ss.Ws(), u2 => Sigma<&2, &1, Ss.Ws(), m2 => Sigma<&2, &1, Ss.Ws(), gs2 => {e == Bm.Entry{u2, Mr.St(m2, gs2, pg, max, Nil{})} : Bm.Entry} & Out(nr, p, u, b, us, s, fs, m2, gs2, pg, max)>>>

# Rt.scan
# -------

# a pass that is done
def Over(+p: Ps.Pass) -> Data:
  Hp.Ex(Ss.Ws(), m => Hp.Ex(Nat, t => Hp.Ex(Nat, x => Gc.And({p == Ps.Pass{m, t, x, False{}} : Ps.Pass}, Li.Le(t, x)))))

def over(p: Ps.Pass, z: {Ps.Pass.more(p) == False{} : Bool}) -> Over(p):
  match p z:
    case Ps.Pass{+m, +t, +x, False{}} z0:
      (m, (t, (x, ({==}, K.lt.not(x, t, z0)))))
    case Ps.Pass{+m, +t, +x, True{}} z0:
      K.ft(Over(Ps.Pass{m, t, x, True{}}), z0)

def Sc.End(+m: Ss.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +t: Nat, +pg: Nat) -> Ps.Pass:
  Ps.Pass.steps(Bm.Many(Lf.Words(pg)), Ps.Pass{m, t, x, False{}}, lo, hi)

def scan.met(+nr: Ck.Rule, +p: Nat, +x: Nat, +m: Ss.Ws(), +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +t: Nat, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}, +ok: {Bm.Scan.right(m, lo, hi, x, t, Lf.Words(pg)) == True{} : Bool},
  +sp: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max), +m2: Ss.Ws(), +t2: Nat, +x2: Nat, +ep: {Sc.End(m, lo, hi, x, t, pg) == Ps.Pass{m2, t2, x2, False{}} : Ps.Pass}, +le: Li.Le(t2, x2), +oks: List<&2, Bool>) ->
  Met(nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max, Nil{}), fs, Nt.Ins.run(p, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max, Nil{}), fs), m2, Mr.G5(hp, lim, lo, hi, t2, ur), pg, max, oks):
  +b = Gd.Fun.body(Rt.Fun.scan())
  +s = {Mr.St(m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max, Nil{}) : Nt.State}
  +en = {(%Equal.sym(Bool, Bm.Scan.right(m, lo, hi, x, t, Lf.Words(pg)), True{}, ok) : {Bool.pick(Maybe<&2, Bm.Entry>, _, Some{Bm.Scan.done(Sc.End(m, lo, hi, x, t, pg), Mr.St(m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max, oks))}, None{}) == Some{Bm.Entry{[Nt.Wd.adr{x2}], Mr.St(m2, Mr.G5(hp, lim, lo, hi, t2, ur), pg, max, oks)}} : Maybe<&2, Bm.Entry>};
    %Equal.sym(Ps.Pass, Sc.End(m, lo, hi, x, t, pg), Ps.Pass{m2, t2, x2, False{}}, ep) : {Some{Bm.Scan.done(_, Mr.St(m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max, oks))} == Some{Bm.Entry{[Nt.Wd.adr{x2}], Mr.St(m2, Mr.G5(hp, lim, lo, hi, t2, ur), pg, max, oks)}} : Maybe<&2, Bm.Entry>};
    {==}) : {Bm.Fn.entry(Nt.Fn.rt{11n}, [Nt.Wd.adr{x}], Ro.State.oks(s, oks)) == Some{Bm.Entry{[Nt.Wd.adr{x2}], Mr.St(m2, Mr.G5(hp, lim, lo, hi, t2, ur), pg, max, oks)}} : Maybe<&2, Bm.Entry>}}
  met(nr, p, 11n, b, [Nt.Wd.adr{x}], s, fs, [Nt.Wd.adr{x2}], m2, Mr.G5(hp, lim, lo, hi, t2, ur), pg, max, oks, mk, en, sp, code.scan(nr, p, x2, m2, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, t2, ur, pg, max, oks, fs, le), Ro.run(p, b, [Nt.Wd.adr{x}], s, fs, Ro.Five(), oks, linked(fs, rn), {==}))

def scan.gs(+nr: Ck.Rule, +p: Nat, +x: Nat, +m: Ss.Ws(), +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +t: Nat, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}, +ok: {Bm.Scan.right(m, lo, hi, x, t, Lf.Words(pg)) == True{} : Bool},
  +sp: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max), h: Over(Sc.End(m, lo, hi, x, t, pg))) ->
  Ends(nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max, Nil{}), fs, Bm.Scan.done(Sc.End(m, lo, hi, x, t, pg), Mr.St(m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max, Nil{})), pg, max):
  (+m2, (+t2, (+x2, (+ep, +le)))) = h
  ([Nt.Wd.adr{x2}], (m2, (Mr.G5(hp, lim, lo, hi, t2, ur),
    (Equal.cong(Ps.Pass, Bm.Entry, z => Bm.Scan.done(z, Mr.St(m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max, Nil{})), Sc.End(m, lo, hi, x, t, pg), Ps.Pass{m2, t2, x2, False{}}, ep),
      out(Nt.Ins.run(p, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max, Nil{}), fs), nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max, Nil{}), fs, m2, Mr.G5(hp, lim, lo, hi, t2, ur), pg, max,
        scan.met(nr, p, x, m, hp, lim, lo, hi, t, ur, pg, max, fs, rn, mk, ok, sp, m2, t2, x2, ep, le, Nil{}), +oks => scan.met(nr, p, x, m, hp, lim, lo, hi, t, ur, pg, max, fs, rn, mk, ok, sp, m2, t2, x2, ep, le, oks))))))

def scan.five(+nr: Ck.Rule, +p: Nat, +x: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}, +ok: {Bm.Scan.right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)) == True{} : Bool},
  +sp: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max), +l1: Li.Le(1n, Lf.Lo(gs)), h: Mr.Five(gs), +ov: Over(Sc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), pg))) ->
  Ends(nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, gs, pg, max, Nil{}), fs, Bm.Scan.done(Sc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), pg), Mr.St(m, gs, pg, max, Nil{})), pg, max):
  (+hp, (+lim, (+from, (+ur, +eg)))) = h
  +lo = Lf.Lo(gs)
  +hi = Lf.Hi(gs)
  +t = Lf.Tp(gs)
  +e2 = {Mr.adr.from(gs, hp, lim, from, Nt.Wd.adr{hi}, Nt.Wd.adr{t}, ur, eg, l1) : {gs == Mr.G5(hp, lim, lo, hi, t, ur) : Ss.Ws()}}
  +sp2 = {(%e2 : Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, _, pg, max); sp) : Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, Mr.G5(hp, lim, lo, hi, t, ur), pg, max)}
  %Equal.sym(Ss.Ws(), gs, Mr.G5(hp, lim, lo, hi, t, ur), e2) : Ends(nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, _, pg, max, Nil{}), fs, Bm.Scan.done(Sc.End(m, lo, hi, x, t, pg), Mr.St(m, _, pg, max, Nil{})), pg, max)
  scan.gs(nr, p, x, m, hp, lim, lo, hi, t, ur, pg, max, fs, rn, mk, ok, sp2, ov)

def no.of(+n: Nat, +s: Ps.Pass, +lo: Nat, +hi: Nat, +end: Nat, h: Bmi.Ends(n, s, lo, hi, end)) -> {Ps.Pass.more(Ps.Pass.steps(n, s, lo, hi)) == False{} : Bool}:
  (a, _) = h
  a

def scan.right(+nr: Ck.Rule, +p: Nat, +x: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}, +ok: {Bm.Scan.right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)) == True{} : Bool},
  +sp: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max), h: Bsc.Right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg))) ->
  Ends(nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, gs, pg, max, Nil{}), fs, Bm.Scan.done(Sc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), pg), Mr.St(m, gs, pg, max, Nil{})), pg, max):
  ((+l2, +lh), ((+hx, +xt), (_, +so))) = h
  +l1 = {Mr.one.of(Lf.Lo(gs), l2) : Li.Le(1n, Lf.Lo(gs))}
  +h1 = {K.le.trans(1n, Lf.Lo(gs), Lf.Hi(gs), l1, lh) : Li.Le(1n, Lf.Hi(gs))}
  scan.five(nr, p, x, m, gs, pg, max, fs, rn, mk, ok, sp, l1, Mr.five(gs, h1, K.le.trans(1n, Lf.Hi(gs), Lf.Tp(gs), h1, K.le.trans(Lf.Hi(gs), x, Lf.Tp(gs), hx, xt))),
    over(Sc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), pg), no.of(Bm.Many(Lf.Words(pg)), Ps.Pass{m, Lf.Tp(gs), x, False{}}, Lf.Lo(gs), Lf.Hi(gs), Lf.Words(pg), Bmi.steps.to(Bm.Many(Lf.Words(pg)), Ps.Pass{m, Lf.Tp(gs), x, False{}}, Lf.Lo(gs), Lf.Hi(gs), Lf.Words(pg), so))))

def scan.some(+nr: Ck.Rule, +p: Nat, +x: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}, +e: Bm.Entry, +sp: Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max),
  h: Gc.And({Bm.Scan.right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)) == True{} : Bool}, {Bm.Scan.done(Sc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), pg), Mr.St(m, gs, pg, max, Nil{})) == e : Bm.Entry})) ->
  Ends(nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, gs, pg, max, Nil{}), fs, e, pg, max):
  (+ok, +ee) = h
  %ee : Ends(nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], Mr.St(m, gs, pg, max, Nil{}), fs, _, pg, max)
  scan.right(nr, p, x, m, gs, pg, max, fs, rn, mk, ok, sp, Bsc.right.of(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg), ok))

def scan.shape(+nr: Ck.Rule, +p: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}, +e: Bm.Entry, +sp: Mr.May(nr, 11n, us, m, gs, pg, max), h: Bsc.Shape(us, Mr.St(m, gs, pg, max, Nil{}), e)) ->
  Ends(nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), us, Mr.St(m, gs, pg, max, Nil{}), fs, e, pg, max):
  (+x, (+eu, +ea)) = h
  +sp2 = {(%eu : Mr.May(nr, 11n, _, m, gs, pg, max); sp) : Mr.May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max)}
  %Equal.sym(Ss.Ws(), us, [Nt.Wd.adr{x}], eu) : Ends(nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), _, Mr.St(m, gs, pg, max, Nil{}), fs, e, pg, max)
  scan.some(nr, p, x, m, gs, pg, max, fs, rn, mk, e, sp2, Sll.pick.some(Bm.Scan.right(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg)), Bm.Scan.done(Sc.End(m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), pg), Mr.St(m, gs, pg, max, Nil{})), e, ea))

# LEMMA
def scan(+nr: Ck.Rule, +p: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}, +e: Bm.Entry, +sp: Mr.May(nr, 11n, us, m, gs, pg, max), h: {Bm.Fn.entry(Nt.Fn.rt{11n}, us, Mr.St(m, gs, pg, max, Nil{})) == Some{e} : Maybe<&2, Bm.Entry>}) ->
  Ends(nr, p, 11n, Gd.Fun.body(Rt.Fun.scan()), us, Mr.St(m, gs, pg, max, Nil{}), fs, e, pg, max):
  scan.shape(nr, p, us, m, gs, pg, max, fs, rn, mk, e, sp, Bsc.shape(us, Mr.St(m, gs, pg, max, Nil{}), e, h))

# Rt.slide
# --------

# the words that the slide leaves
def Sd.ws(+m: Ss.Ws(), +i: Nat, +j: Nat, +to: Nat, +t: Nat) -> Ss.Ws():
  Bm.Down(Nat.sub(t, i), Nat.sub(i, j), to, t, m, i, j)

def Sd.us(+i: Nat, +j: Nat, +t: Nat) -> Ss.Ws():
  [Nt.Wd.adr{Nat.add(Nat.sub(t, i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(t, i), j)}]

def slide.met(+nr: Ck.Rule, +p: Nat, +i: Nat, +j: Nat, +m: Ss.Ws(), +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +t: Nat, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{12n}) == True{} : Bool}, +ok: {Bm.Slide.right(m, i, j, to, t, Lf.Words(pg)) == True{} : Bool},
  +sp: Mr.May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, Mr.H5(hp, lim, from, to, t, ur), pg, max), +it: Li.Le(i, t), +oks: List<&2, Bool>) ->
  Met(nr, p, 12n, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Mr.St(m, Mr.H5(hp, lim, from, to, t, ur), pg, max, Nil{}), fs, Nt.Ins.run(p, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Mr.St(m, Mr.H5(hp, lim, from, to, t, ur), pg, max, Nil{}), fs), Sd.ws(m, i, j, to, t), Mr.H5(hp, lim, from, to, t, ur), pg, max, oks):
  +gs = Mr.H5(hp, lim, from, to, t, ur)
  +s = {Mr.St(m, gs, pg, max, Nil{}) : Nt.State}
  +en = {(%Equal.sym(Bool, Bm.Slide.right(m, i, j, to, t, Lf.Words(pg)), True{}, ok) : {Bool.pick(Maybe<&2, Bm.Entry>, _, Some{Bm.Entry{Sd.us(i, j, t), Mr.St(Sd.ws(m, i, j, to, t), gs, pg, max, oks)}}, None{}) == Some{Bm.Entry{Sd.us(i, j, t), Mr.St(Sd.ws(m, i, j, to, t), gs, pg, max, oks)}} : Maybe<&2, Bm.Entry>};
    {==}) : {Bm.Fn.entry(Nt.Fn.rt{12n}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Ro.State.oks(s, oks)) == Some{Bm.Entry{Sd.us(i, j, t), Mr.St(Sd.ws(m, i, j, to, t), gs, pg, max, oks)}} : Maybe<&2, Bm.Entry>}}
  met(nr, p, 12n, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], s, fs, Sd.us(i, j, t), Sd.ws(m, i, j, to, t), gs, pg, max, oks, mk, en, sp, code.slide(nr, p, Nat.add(Nat.sub(t, i), i), Nat.add(Nat.sub(t, i), j), Sd.ws(m, i, j, to, t), hp, lim, from, Nt.Wd.adr{to}, t, ur, pg, max, oks, fs, Mr.le.eq(t, Nat.add(Nat.sub(t, i), i), Equal.sym(Nat, Nat.add(Nat.sub(t, i), i), t, Gst.gap(i, t, it)))), Ro.run(p, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], s, fs, Ro.Five(), oks, linked(fs, rn), {==}))

def En(+m: Ss.Ws(), +i: Nat, +j: Nat, +to: Nat, +t: Nat, +gs: Ss.Ws(), +pg: Nat, +max: Nat) -> Bm.Entry:
  Bm.Entry{Sd.us(i, j, t), Mr.St(Sd.ws(m, i, j, to, t), gs, pg, max, Nil{})}

def slide.gs(+nr: Ck.Rule, +p: Nat, +i: Nat, +j: Nat, +m: Ss.Ws(), +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +t: Nat, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{12n}) == True{} : Bool}, +ok: {Bm.Slide.right(m, i, j, to, t, Lf.Words(pg)) == True{} : Bool},
  +sp: Mr.May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, Mr.H5(hp, lim, from, to, t, ur), pg, max), +it: Li.Le(i, t)) ->
  Ends(nr, p, 12n, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Mr.St(m, Mr.H5(hp, lim, from, to, t, ur), pg, max, Nil{}), fs, En(m, i, j, to, t, Mr.H5(hp, lim, from, to, t, ur), pg, max), pg, max):
  (Sd.us(i, j, t), (Sd.ws(m, i, j, to, t), (Mr.H5(hp, lim, from, to, t, ur), ({==},
    out(Nt.Ins.run(p, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Mr.St(m, Mr.H5(hp, lim, from, to, t, ur), pg, max, Nil{}), fs), nr, p, 12n, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Mr.St(m, Mr.H5(hp, lim, from, to, t, ur), pg, max, Nil{}), fs, Sd.ws(m, i, j, to, t), Mr.H5(hp, lim, from, to, t, ur), pg, max,
      slide.met(nr, p, i, j, m, hp, lim, from, to, t, ur, pg, max, fs, rn, mk, ok, sp, it, Nil{}), +oks => slide.met(nr, p, i, j, m, hp, lim, from, to, t, ur, pg, max, fs, rn, mk, ok, sp, it, oks))))))

def slide.five(+nr: Ck.Rule, +p: Nat, +i: Nat, +j: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{12n}) == True{} : Bool}, +ok: {Bm.Slide.right(m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg)) == True{} : Bool}, +sp: Mr.May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, gs, pg, max), +it: Li.Le(i, Lf.Tp(gs)), h: Mr.Five(gs)) ->
  Ends(nr, p, 12n, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Mr.St(m, gs, pg, max, Nil{}), fs, En(m, i, j, Lf.Hi(gs), Lf.Tp(gs), gs, pg, max), pg, max):
  (+hp, (+lim, (+from, (+ur, +e2)))) = h
  +to = Lf.Hi(gs)
  +t = Lf.Tp(gs)
  +sp2 = {(%e2 : Mr.May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, _, pg, max); sp) : Mr.May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, Mr.H5(hp, lim, from, to, t, ur), pg, max)}
  %Equal.sym(Ss.Ws(), gs, Mr.H5(hp, lim, from, to, t, ur), e2) : Ends(nr, p, 12n, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Mr.St(m, _, pg, max, Nil{}), fs, En(m, i, j, to, t, _, pg, max), pg, max)
  slide.gs(nr, p, i, j, m, hp, lim, from, to, t, ur, pg, max, fs, rn, mk, ok, sp2, it)

def slide.right(+nr: Ck.Rule, +p: Nat, +i: Nat, +j: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{12n}) == True{} : Bool}, +ok: {Bm.Slide.right(m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg)) == True{} : Bool}, +sp: Mr.May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, gs, pg, max),
  h: Sll.Right(m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg))) ->
  Ends(nr, p, 12n, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Mr.St(m, gs, pg, max, Nil{}), fs, En(m, i, j, Lf.Hi(gs), Lf.Tp(gs), gs, pg, max), pg, max):
  (_, ((+it, _), ((+o1, (_, +tt)), _))) = h
  slide.five(nr, p, i, j, m, gs, pg, max, fs, rn, mk, ok, sp, it, Mr.five(gs, o1, K.le.trans(1n, Lf.Hi(gs), Lf.Tp(gs), o1, tt)))

def slide.some(+nr: Ck.Rule, +p: Nat, +i: Nat, +j: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{12n}) == True{} : Bool}, +e: Bm.Entry, +sp: Mr.May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, gs, pg, max),
  h: Gc.And({Bm.Slide.right(m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg)) == True{} : Bool}, {En(m, i, j, Lf.Hi(gs), Lf.Tp(gs), gs, pg, max) == e : Bm.Entry})) -> Ends(nr, p, 12n, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Mr.St(m, gs, pg, max, Nil{}), fs, e, pg, max):
  (+ok, +ee) = h
  %ee : Ends(nr, p, 12n, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Mr.St(m, gs, pg, max, Nil{}), fs, _, pg, max)
  slide.right(nr, p, i, j, m, gs, pg, max, fs, rn, mk, ok, sp, Sll.right.of(m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg), ok))

def slide.shape(+nr: Ck.Rule, +p: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{12n}) == True{} : Bool}, +e: Bm.Entry, +sp: Mr.May(nr, 12n, us, m, gs, pg, max), h: Sll.Shape(us, Mr.St(m, gs, pg, max, Nil{}), e)) ->
  Ends(nr, p, 12n, Rl.Slide.code(), us, Mr.St(m, gs, pg, max, Nil{}), fs, e, pg, max):
  (+i, (+j, (+eu, +ea))) = h
  +sp2 = {(%eu : Mr.May(nr, 12n, _, m, gs, pg, max); sp) : Mr.May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, gs, pg, max)}
  %Equal.sym(Ss.Ws(), us, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], eu) : Ends(nr, p, 12n, Rl.Slide.code(), _, Mr.St(m, gs, pg, max, Nil{}), fs, e, pg, max)
  slide.some(nr, p, i, j, m, gs, pg, max, fs, rn, mk, e, sp2, Sll.pick.some(Bm.Slide.right(m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg)), En(m, i, j, Lf.Hi(gs), Lf.Tp(gs), gs, pg, max), e, ea))

# LEMMA
def slide(+nr: Ck.Rule, +p: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{12n}) == True{} : Bool}, +e: Bm.Entry, +sp: Mr.May(nr, 12n, us, m, gs, pg, max), h: {Bm.Fn.entry(Nt.Fn.rt{12n}, us, Mr.St(m, gs, pg, max, Nil{})) == Some{e} : Maybe<&2, Bm.Entry>}) ->
  Ends(nr, p, 12n, Rl.Slide.code(), us, Mr.St(m, gs, pg, max, Nil{}), fs, e, pg, max):
  slide.shape(nr, p, us, m, gs, pg, max, fs, rn, mk, e, sp, Sll.shape(us, Mr.St(m, gs, pg, max, Nil{}), e, h))
