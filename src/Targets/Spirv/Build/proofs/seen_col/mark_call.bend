# A call of a function with a mark, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend)
# ========================================================================================================================
#
# LEMMAS: puts, the places of a mark can be written when none of them is shut. fun.mark, what the call gives: from the plain run of the whole code, and from the run of the code on the words and the state that the mark leaves.

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/bulk_call.bend as Bc
import ../../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./plain_gc_does.bend as D0
import ./plain_gc_spec.bend as Sp0

# LEMMA
def puts(+own9: Gv9.Low, +a: Nat, n: Nat, +h: Sp.Le(Gv9.Lo(own9), a), f: Gv9.Free(own9, a, n)) -> {Ck.Puts.ok(Gv9.rule(own9), a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +f0 = {f : Gv9.Free(own9, a, 1n+p)}
      K.and.i(Ck.Put.ok(Gv9.rule(own9), Nat.add(p, a)), Ck.Puts.ok(Gv9.rule(own9), a, p),
        Gv9.put(own9, Nat.add(p, a), K.le.trans(Gv9.Lo(own9), a, Nat.add(p, a), h, L.le.up(p, a)), Gv9.cut(own9, a, 1n+p, p, 1n, L.le.eq(Nat.add(p, 1n), 1n+p, K.add.comm(p, 1n)), f0)),
        puts(own9, a, p, h, Gv9.cut(own9, a, 1n+p, 0n, p, K.le.succ(p, p, K.le.refl(p)), f0)))

# LEMMA
def fun.mark(+own9: Gv9.Low, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws2: List<&2, Nt.Wd>, +s2: Nt.State, +w: Nt.Wd, +t: Nt.State, +find: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>},
  +len: {Nat.is_eq(n, Nv.Wds.length(ws)) == True{} : Bool}, b: {Ck.Is.bulk(f) == True{} : Bool}, e: {Bm.Fn.entry(f, ws, s) == Some{Bm.Entry{ws2, s2}} : Maybe<&2, Bm.Entry>}, ok: {Ck.Spots.ok(Gv9.rule(own9), Bm.Fn.writes(f, ws, s)) == True{} : Bool},
  a: {Sp.Fn.run(1n+q, f, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, g: D0.Does(own9, c, q, ws2, s2, fs, Nt.Res.ret{w, t})) -> {Sp0.Fn.run(own9, 1n+q, f, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}:
  +r = {Nt.Res.ret{w, t} : Nt.Res}
  +all = {(%len : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Nt.Ins.run(1n+q, c, ws, s, fs)) == r : Nt.Res};
    (%find : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c => Nt.Ins.run(1n+q, c, ws, s, fs)) == r : Nt.Res}; a)) : {Nt.Ins.run(1n+q, c, ws, s, fs) == r : Nt.Res}}
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), +c => Gv9.Go(own9, 1n+q, f, c, ws, s, fs)) == r : Nt.Res}
  %Equal.sym(Bool, Nat.is_eq(n, Nv.Wds.length(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), +c => Gv9.Go(own9, 1n+q, f, c, ws, s, fs)) == r : Nt.Res}
  Bc.call.of(Gv9.rule(own9), f, ws, s, Nt.Ins.run(1n+q, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Gv9.rule(own9), 1n+q, c, ws2, s0, fs), ws2, s2, w, t, b, e, ok, all, D0.does.ok(own9, c, q, ws2, s2, fs, r, g))
