# The function that waits has no mark
# ===================================
#
# For Run.run.law of ./lanes_x2_runs.bend. FACT free: in a program that is never wrong, a function that waits for the input has a block, so it is no function of the runtime that copies or fills (Free of ./lanes_run_turn.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../tuning.bend as Tune
import ./alone_x2.bend as Ax
import ./lane_funs.bend as Lf
import ./lane_named.bend as Nm
import ./lanes_few.bend as Fw
import ./lanes_four.bend as R
import ./lanes_live.bend as V
import ./lanes_native.bend as Na
import ./lanes_now.bend as N
import ./lanes_x2.bend as X
import ./lanes_x2_code.bend as Xc
import ./lanes_x2_laws.bend as L
import ./lanes_x2_legal.bend as Lg
import ./lanes_x2_rest.bend as Xr
import ./lanes_run_turn.bend as Rn
import ./seen_law/marks.bend as Mk

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Find(+bs: Bls(), +f: Nt.Fn) -> Data:
  Hp.Ex(Fl.Block, b => {Fl.Block.find(bs, f) == Some{b} : Maybe<&2, Fl.Block>})

def wrong.if(b: Bool, +bs: Bls(), +f: Nt.Fn, +vs: Fl.Val, +i: List<&2, Word(8n)>, +e: {Fl.Block.find(bs, f) == None{} : Maybe<&2, Fl.Block>}) -> {Fl.State.step.if(b, bs, Fs.Turn.start(Some{Fl.Val.fun{f, vs}}, i)) == Fl.Step.wrong{} : Fl.Step}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), None{}, e) : {Fl.Step.app.enter(_, False{}, Fl.Val.con{Fs.Bytes.val(i), vs}, Nil{}) == Fl.Step.wrong{} : Fl.Step}
      {==}
    case False{}:
      {==}

def find.if(m: Maybe<&2, Fl.Block>, +bs: Bls(), +f: Nt.Fn, +vs: Fl.Val, +i: List<&2, Word(8n)>, +e: {Fl.Block.find(bs, f) == m : Maybe<&2, Fl.Block>}, never: V.Never(bs, X.Start(Some{Fl.Val.fun{f, vs}}, i))) -> Find(bs, f):
  match m e:
    case Some{+b} e:
      (b, e)
    case None{} e:
      Empty.absurd(Find(bs, f), never(1n)(wrong.if(Fl.State.is_fine(Fs.Turn.start(Some{Fl.Val.fun{f, vs}}, i)), bs, f, vs, i, e)))

def plain.of(+st: Bls(), +ps: Pts(), +named: Nm.Named(st, ps), +few: Lf.Few(st), +f: Nt.Fn, h: Find(Lf.Blocks(st, ps), f)) -> {Ck.Is.bulk(f) == False{} : Bool}:
  (+b, e) = h
  Mk.block.no(st, ps, named, few, f, b, e)

def named(+st: Bls(), +ps: Pts(), ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}) -> Nm.Named(st, ps):
  +a = Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())
  +b = Fs.Parts.are_named(ps)
  +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
  +c = Fs.Block.takes(Fl.Block.find(bs, Nt.Fn.rt{Fs.Prog.start()}), 1n)
  +d = Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), bs)
  +ab = {K.and.l(a && b, c, K.and.l(a && b && c, d, ok)) : {(a && b) == True{} : Bool}}
  (K.and.l(a, b, ab), Nm.weak.parts(ps, K.and.r(a, b, ab)))

def plain.at(+st: Bls(), +ps: Pts(), +d: Ax.Dist(Fs.Prog{st, ps}), +f: Nt.Fn, +nm: Nm.Named(st, ps), h: Find(Lf.Blocks(st, ps), f)) -> {Ck.Is.bulk(f) == False{} : Bool}:
  (+n1, _) = nm
  plain.of(st, ps, nm, Fw.few(Tune.layout(), st, ps, n1, d), f, h)

def plain(q: Fs.Prog, +ok: Xc.Ok(q), +d: Ax.Dist(q), +f: Nt.Fn, h: Find(Fs.Prog.blocks(q), f)) -> {Ck.Is.bulk(f) == False{} : Bool}:
  match q ok d h:
    case Fs.Prog{+st, +ps} +ok +d h:
      plain.at(st, ps, d, f, named(st, ps, ok), h)

def never.of(+bs: Bls(), +s: Fl.Step, h: V.Right(bs, s)) -> V.Never(bs, s):
  (nv, _) = h
  nv

def never(+z: X.Fixed, +s: Fl.Step, l: L.Legal(z, s)) -> V.Never(N.Prog.blocks(X.Fixed.g(z)), s):
  never.of(N.Prog.blocks(X.Fixed.g(z)), s, Lg.right.runs(z, s, l))

def blocks(+q: Fs.Prog, +m: X.Made, h: X.Made.fine(m, q)) -> {Fs.Prog.blocks(q) == N.Prog.blocks(X.Made.g(m)) : Bls()}:
  (e, _) = h
  e

def legal(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), t: L.Turn.at(z, s, xs)) -> L.Legal(z, s):
  (fi, (+t, (+n, (+asked, (+k, (+j, rest)))))) = t
  (fi, (t, (n, (xs, (asked, (k, (j, rest)))))))

def never.at(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), t: L.Turn.at(z, s, xs)) -> V.Never(N.Prog.blocks(X.Fixed.g(z)), s):
  never(z, s, legal(z, s, xs, t))

def fine.at(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), t: L.Turn.at(z, s, xs)) -> X.Fixed.fine(z):
  (fi, _) = t
  fi

def fun.at(z: X.Fixed, +f: Nt.Fn, +vs: Fl.Val, +i: List<&2, Word(8n)>, +fi: X.Fixed.fine(z), nv: V.Never(N.Prog.blocks(X.Fixed.g(z)), X.Start(Some{Fl.Val.fun{f, vs}}, i))) -> {Ck.Is.bulk(f) == False{} : Bool}:
  match z fi nv:
    case X.Fixed{R.Run{+q, +i0, +rs, +free}, +m, +pages, +groups, +lim} +fi nv:
      +z = {X.Fixed{R.Run{q, i0, rs, free}, m, pages, groups, lim} : X.Fixed}
      +mf = {Xr.made(z, fi) : X.Made.fine(m, q)}
      plain(q, Xc.is_ok(z, Xr.source(z, fi)), Na.dist(m, q, mf), f, (%Equal.sym(Bls(), Fs.Prog.blocks(q), N.Prog.blocks(X.Made.g(m)), blocks(q, m, mf)) : Find(_, f); find.if(Fl.Block.find(X.Fixed.blocks(z), f), X.Fixed.blocks(z), f, vs, i, {==}, nv)))

# FACT
def free(+z: X.Fixed, k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +xs: X.Bs(), +t: L.Turn.at(z, X.Start(k, i), xs)) -> Rn.Free(k):
  match k t:
    case None{} _:
      Unit{}
    case Some{Fl.Val.fun{+f, +vs}} +t:
      +s = X.Start(Some{Fl.Val.fun{f, vs}}, i)
      fun.at(z, f, vs, i, fine.at(z, s, xs, t), never.at(z, s, xs, t))
    case Some{Fl.Val.lab{_}} _:
      Unit{}
    case Some{Fl.Val.rfl{}} _:
      Unit{}
    case Some{Fl.Val.opq{}} _:
      Unit{}
    case Some{Fl.Val.tup{_, _, _}} _:
      Unit{}
    case Some{Fl.Val.ctor{_, _}} _:
      Unit{}
    case Some{Fl.Val.nat{_}} _:
      Unit{}
    case Some{Fl.Val.u32{_}} _:
      Unit{}
    case Some{Fl.Val.word{_, _}} _:
      Unit{}
    case Some{Fl.Val.exp{_, _}} _:
      Unit{}
    case Some{Fl.Val.odd{_}} _:
      Unit{}
    case Some{Fl.Val.nil{}} _:
      Unit{}
    case Some{Fl.Val.con{_, _}} _:
      Unit{}
