# gc_steps.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Shared/proofs/kit.bend as K
import ./plain_gc_heap.bend as Hp0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp9
import ../../../../../Compiler/Runtime/proofs/bulk_call.bend as Bc
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/proofs/view.bend as Nv

def run.up(+own9: Ow.Own, +p: Nat, +k: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.Ins.run(own9, k, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, +j: Nat, +ej: {Nat.add(j, k) == p : Nat},
  m: Sp.Alt({Gv9.Ins.run(own9, k, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Ins.run(own9, Nat.add(j, k), c, ls, s, fs) == Gv9.Ins.run(own9, k, c, ls, s, fs) : Nt.Res})) -> {Gv9.Ins.run(own9, p, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}:
  match m:
    case Inl{h}:
      Me0.more.no({Gv9.Ins.run(own9, p, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, Gv9.Ins.run(own9, k, c, ls, s, fs), w, t, e, h)
    case Inr{h}:
      %ej : {Gv9.Ins.run(own9, _, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}
      Equal.trans(Nt.Res, Gv9.Ins.run(own9, Nat.add(j, k), c, ls, s, fs), Gv9.Ins.run(own9, k, c, ls, s, fs), Nt.Res.ret{w, t}, h, e)

def go.up(+own9: Ow.Own, +p: Nat, +k: Nat, +f: Nt.Fn, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.Go(own9, k, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, +j: Nat, +ej: {Nat.add(j, k) == p : Nat},
  m: Sp.Alt({Gv9.Go(own9, k, f, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Go(own9, Nat.add(j, k), f, c, ls, s, fs) == Gv9.Go(own9, k, f, c, ls, s, fs) : Nt.Res})) -> {Gv9.Go(own9, p, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}:
  match m:
    case Inl{h}:
      Me0.more.no({Gv9.Go(own9, p, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, Gv9.Go(own9, k, f, c, ls, s, fs), w, t, e, h)
    case Inr{h}:
      %ej : {Gv9.Go(own9, _, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}
      Equal.trans(Nt.Res, Gv9.Go(own9, Nat.add(j, k), f, c, ls, s, fs), Gv9.Go(own9, k, f, c, ls, s, fs), Nt.Res.ret{w, t}, h, e)

def run.down(+own9: Ow.Own, +p: Nat, +k: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.Ins.run(own9, k, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, +lt: Sp.Le(1n+p, k), +j: Nat, +ej: {Nat.add(j, p) == k : Nat},
  m: Sp.Alt({Gv9.Ins.run(own9, p, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Ins.run(own9, Nat.add(j, p), c, ls, s, fs) == Gv9.Ins.run(own9, p, c, ls, s, fs) : Nt.Res})) -> Me0.Later(p, k, Gv9.Ins.run(own9, p, c, ls, s, fs), Nt.Res.ret{w, t}):
  match m:
    case Inl{h}:
      Inr{(h, K.le.lt(p, k, lt))}
    case Inr{h}:
      Inl{Equal.trans(Nt.Res, Gv9.Ins.run(own9, p, c, ls, s, fs), Gv9.Ins.run(own9, Nat.add(j, p), c, ls, s, fs), Nt.Res.ret{w, t}, Equal.sym(Nt.Res, Gv9.Ins.run(own9, Nat.add(j, p), c, ls, s, fs), Gv9.Ins.run(own9, p, c, ls, s, fs), h),
        (%Equal.sym(Nat, Nat.add(j, p), k, ej) : {Gv9.Ins.run(own9, _, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}; e : {Gv9.Ins.run(own9, Nat.add(j, p), c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}))}

def go.down(+own9: Ow.Own, +p: Nat, +k: Nat, +f: Nt.Fn, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.Go(own9, k, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, +lt: Sp.Le(1n+p, k), +j: Nat, +ej: {Nat.add(j, p) == k : Nat},
  m: Sp.Alt({Gv9.Go(own9, p, f, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Go(own9, Nat.add(j, p), f, c, ls, s, fs) == Gv9.Go(own9, p, f, c, ls, s, fs) : Nt.Res})) -> Me0.Later(p, k, Gv9.Go(own9, p, f, c, ls, s, fs), Nt.Res.ret{w, t}):
  match m:
    case Inl{h}:
      Inr{(h, K.le.lt(p, k, lt))}
    case Inr{h}:
      Inl{Equal.trans(Nt.Res, Gv9.Go(own9, p, f, c, ls, s, fs), Gv9.Go(own9, Nat.add(j, p), f, c, ls, s, fs), Nt.Res.ret{w, t}, Equal.sym(Nt.Res, Gv9.Go(own9, Nat.add(j, p), f, c, ls, s, fs), Gv9.Go(own9, p, f, c, ls, s, fs), h),
        (%Equal.sym(Nat, Nat.add(j, p), k, ej) : {Gv9.Go(own9, _, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}; e : {Gv9.Go(own9, Nat.add(j, p), f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}))}

def go.later(+own9: Ow.Own, +p: Nat, +k: Nat, +f: Nt.Fn, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.Go(own9, k, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, o: Sp.Alt(Sp.Le(k, p), Sp.Le(1n+p, k))) ->
  Me0.Later(p, k, Gv9.Go(own9, p, f, c, ls, s, fs), Nt.Res.ret{w, t}):
  match o:
    case Inl{+le}:
      +j = Nat.sub(p, k)
      Inl{go.up(own9, p, k, f, c, ls, s, fs, w, t, e, j, Me0.gap(k, p, le), Bc.same.call(Gv9.rule(own9), f, ls, s, Nt.Ins.run(k, c, ls, s, fs), Nt.Ins.run(Nat.add(j, k), c, ls, s, fs), +ws2 => +s0 => Gv9.Ins.run(own9, k, c, ws2, s0, fs), +ws2 => +s0 => Gv9.Ins.run(own9, Nat.add(j, k), c, ws2, s0, fs), Hp9.more(k, j, c, ls, s, fs), +ws2 => +s0 => Hp0.more(own9, k, j, c, ws2, s0, fs)))}
    case Inr{+lt}:
      +j = Nat.sub(k, p)
      go.down(own9, p, k, f, c, ls, s, fs, w, t, e, lt, j, Me0.gap(p, k, K.le.trans(p, 1n+p, k, K.le.succ(p, p, K.le.refl(p)), lt)), Bc.same.call(Gv9.rule(own9), f, ls, s, Nt.Ins.run(p, c, ls, s, fs), Nt.Ins.run(Nat.add(j, p), c, ls, s, fs), +ws2 => +s0 => Gv9.Ins.run(own9, p, c, ws2, s0, fs), +ws2 => +s0 => Gv9.Ins.run(own9, Nat.add(j, p), c, ws2, s0, fs), Hp9.more(p, j, c, ls, s, fs), +ws2 => +s0 => Hp0.more(own9, p, j, c, ws2, s0, fs)))

def code.later(+own9: Ow.Own, +f: Nt.Fn, m: Maybe<&2, Nt.Ins>, +p: Nat, +k: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Nt.Res.code(m, +c => Gv9.Go(own9, k, f, c, ws, s, fs)) == Nt.Res.ret{w, t} : Nt.Res}) ->
  Me0.Later(p, k, Nt.Res.code(m, +c => Gv9.Go(own9, p, f, c, ws, s, fs)), Nt.Res.ret{w, t}):
  match m:
    case Some{+c}:
      go.later(own9, p, k, f, c, ws, s, fs, w, t, e, M.le.or(k, p))
    case None{}:
      Inl{e}

def later(+own9: Ow.Own, +p: Nat, +k: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, e: {Sp0.Fn.run(own9, k, f, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}) -> Me0.Later(p, k, Sp0.Fn.run(own9, p, f, ws, s, fs), Nt.Res.ret{w, t}):
  code.later(own9, f, Nt.Fun.code(Nt.Fun.find(fs, f), Nv.Wds.length(ws)), p, k, ws, s, fs, w, t, e)
