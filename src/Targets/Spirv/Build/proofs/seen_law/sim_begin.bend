# sim_begin.bend, for runs that keep the rule Wd of ../kept_here.bend. Made by handover/inside/kept_law.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../seen_far/plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Select/proofs/sim_begin.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ./sim_spec.bend as Ss0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/impl.bend as Sl

def fn.run(+own9: Gv9.Wide, +n: Nat, +f: Nt.Fn, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n0, c0}} : Maybe<&2, Nt.Fun>}, len: {Nv.Wds.length(ws) == n0 : Nat}, no: {Ck.Is.bulk(f) == False{} : Bool}) -> {Gc0.Fn.at(own9, n, f, ws, s, fs) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}:
  %Equal.sym(Bool, Ck.Is.bulk(f), False{}, no) : {Nt.Res.code(Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), Nv.Wds.length(ws)), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n0, c0}}, found) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code.if(Nat.is_eq(n0, Nv.Wds.length(ws)), c0), Some{c0}, Me0.code.if(Nat.is_eq(n0, Nv.Wds.length(ws)), c0, Me0.takes(n0, ws, len))) : {Nt.Res.code(_, c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}
  {==}

def wd.run(+own9: Gv9.Wide, +n: Nat, +w: Nt.Wd, +f: Nt.Fn, fn: {Nt.Wd.fn(w) == Some{f} : Maybe<&2, Nt.Fn>}, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n0, c0}} : Maybe<&2, Nt.Fun>}, len: {Nv.Wds.length(ws) == n0 : Nat}, no: {Ck.Is.bulk(f) == False{} : Bool}) ->
  {Gc0.Wd.run(own9, n, w, ws, s, fs) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w), Some{f}, fn) : {Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, _), Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}
  %Equal.sym(Bool, Ck.Is.bulk(f), False{}, no) : {Nt.Res.goto(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n0, c0}}, found) : {Nt.Res.goto(_, Nv.Wds.length(ws), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) == Gv9.Ins.run(own9, n, c0, ws, s, fs) : Nt.Res}
  Me0.goto.if(Nat.is_eq(n0, Nv.Wds.length(ws)), c0, c => Gv9.Ins.run(own9, n, c, ws, s, fs), Me0.takes(n0, ws, len))

def go.run.of(+own9: Gv9.Wide, o: Ss.Go, +n: Nat, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n0, c0}} : Maybe<&2, Nt.Fun>}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +no: {Ck.Is.bulk(f) == False{} : Bool}) ->
  {Ss0.Go.run(own9, n, o, ws, s, fs) == Gc0.Fn.at(own9, n, f, ws, s, fs) : Nt.Res}:
  match o:
    case Ss.Go.jump{+f1}:
      Equal.cong(Nt.Fn, Nt.Res, f2 => Gc0.Fn.at(own9, n, f2, ws, s, fs), f1, f, K.some.inj(Nt.Fn, f1, f, names))
    case Ss.Go.goto{+w}:
      Equal.trans(Nt.Res, Gc0.Wd.run(own9, n, w, ws, s, fs), Gv9.Ins.run(own9, n, c0, ws, s, fs), Gc0.Fn.at(own9, n, f, ws, s, fs), wd.run(own9, n, w, f, names, n0, c0, ws, s, fs, found, len, no),
        Equal.sym(Nt.Res, Gc0.Fn.at(own9, n, f, ws, s, fs), Gv9.Ins.run(own9, n, c0, ws, s, fs), fn.run(own9, n, f, n0, c0, ws, s, fs, found, len, no)))

def go.run(+own9: Gv9.Wide, m0: Nat, +o: Ss.Go, +n: Nat, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>},
  +len: {Nv.Wds.length(ws) == n0 : Nat}, +no: {Ck.Is.bulk(f) == False{} : Bool}) -> {Ss0.Go.run(own9, n, o, ws, s, fs) == Gc0.Fn.at(own9, n, f, ws, s, fs) : Nt.Res}:
  match m0:
    case 0n:
      go.run.of(own9, o, n, f, names, n0, c0, ws, s, fs, found, len, no)
    case 1n+(+a):
      go.run.of(own9, o, n, f, names, n0, Me0.Head.ins(a, f, n0, c0), ws, s, fs, found, len, no)
