# sim_tail.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/own/sim_tail.bend as Me0
import ./own_sim_heap.bend as ShQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_env.bend as SeQ0
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ./own_sim_end.bend as SnQ0
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ./own_sim_call.bend as ScQ0
import ../../../../../Shared/proofs/kit.bend as K

def frames.head(+own9: Ow.Own, fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), k, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), w)) ->
  {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{k, 0n}, ls) == Some{Me9.Frames.head(fs)} : Maybe<&2, Nt.Wd>}:
  match fs:
    case Nil{}:
      Me0.head.of(own9, h, Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{k, 0n}, ls), Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}, ShQ0.load(own9, x, fine, h, ShQ.tight.live(own9, x, h, live), Nt.Cell.frame{}, {==}, False{}, Re.Pair.trees(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.leaf{Nt.Wd.none{}}), w, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, {==}, {==}, k, ls, g))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      Me0.head.of(own9, h, Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{k, 0n}, ls), Nt.Wd.hdr{2n+Fl.Val.length(vs), f}, ShQ0.load(own9, x, fine, h, ShQ.tight.live(own9, x, h, live), Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(rest), Re.Val.tree(vs, True{})}}, w, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, {==}, {==}, k, ls, g))

def Frame.held(+own9: Ow.Own, +pt: Sp.Pt) -> Data:
  SeQ0.Evals(own9, Sp.Pt.k(pt), Re.Frames.tree(Sp.Pt.fs(pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt))

def if.pick(+own9: Ow.Own, c: Bool, h: Ss.Here, +o: Nt.Test, +e1: Nt.Exp, +x1: Nt.Exp, +x2: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, t: {Gv9.State.test(own9, SsQ.Here.state(own9, h), o, e1, Sl.Exp.any(), ls) == Some{c} : Maybe<&2, Bool>}, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Me9.Exp.pick(c, x1, x2), ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.if{o, e1, Sl.Exp.any(), x1, x2}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match c h:
    case True{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, Ow.state(own9, m, r0, g0), o, e1, Sl.Exp.any(), ls), Some{True{}}, t) : {Nt.Exp.if.run(_, Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), x1, ls), Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), x2, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g
    case False{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, Ow.state(own9, m, r0, g0), o, e1, Sl.Exp.any(), ls), Some{False{}}, t) : {Nt.Exp.if.run(_, Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), x1, ls), Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), x2, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g

def fun.code(+own9: Ow.Own, l: Nat, +f: Nt.Fn, +xs: Gc.Tree, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Sv.Ad, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), i)} : Maybe<&2, Nt.Wd>},
  holds: SsQ.Here.holds(own9, h, Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), i))) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Exp.code(ea), ls) == Some{Me9.Held.head(l, Nt.Wd.fun{f}, f)} : Maybe<&2, Nt.Wd>}:
  match l:
    case 0n:
      if.pick(own9, False{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.fun{f}, SnQ0.test.one(own9, h, Nt.Test.ptr{}, ea, ls, Nt.Wd.fun{f}, False{}, g, {==}), g)
    case 1n+(+p):
      if.pick(own9, True{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.hdr{2n+p, f}, SnQ0.test.one(own9, h, Nt.Test.ptr{}, ea, ls, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, True{}, g, {==}),
        Me0.head.of(own9, h, Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{ea, 0n}, ls), Nt.Wd.hdr{2n+p, f}, ShQ0.load(own9, x, fine, h, ShQ.tight.live(own9, x, h, live), Nt.Cell.fun{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, {==}, {==}, ea, ls, g)))

def exp.code(+own9: Ow.Own, l: Nat, +f: Nt.Fn, +xs: Gc.Tree, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Sv.Ad, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Tree.word(Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), i)} : Maybe<&2, Nt.Wd>},
  holds: SsQ.Here.holds(own9, h, Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), Sv.Tree.word(Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), i))) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Exp.code(ea), ls) == Some{Me9.Held.head(l, Nt.Wd.exp{f}, f)} : Maybe<&2, Nt.Wd>}:
  match l:
    case 0n:
      if.pick(own9, False{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.exp{f}, SnQ0.test.one(own9, h, Nt.Test.ptr{}, ea, ls, Nt.Wd.exp{f}, False{}, g, {==}), g)
    case 1n+(+p):
      if.pick(own9, True{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.hdr{2n+p, f}, SnQ0.test.one(own9, h, Nt.Test.ptr{}, ea, ls, Nt.Wd.ptr{Nt.Cell.exp{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, True{}, g, {==}),
        Me0.head.of(own9, h, Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{ea, 0n}, ls), Nt.Wd.hdr{2n+p, f}, ShQ0.load(own9, x, fine, h, ShQ.tight.live(own9, x, h, live), Nt.Cell.exp{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}, Nt.Wd.ptr{Nt.Cell.exp{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, {==}, {==}, ea, ls, g)))

def call.exps(+own9: Ow.Own, d0: Bool, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +ef: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +wf: Nt.Wd, +wx: Nt.Wd, +wk: Nt.Wd, g1: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ef, ls) == Some{wf} : Maybe<&2, Nt.Wd>}, g2: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), eb, ls) == Some{wx} : Maybe<&2, Nt.Wd>},
  g3: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exps(own9, SsQ.Here.state(own9, h), Sl.Call.words(d0, ef, eb, k), ls) == Some{Me9.Call.ws(d0, wf, wx, wk)} : Maybe<&2, List<&2, Nt.Wd>>}:
  match d0:
    case False{}:
      ScQ0.exps.con(own9, h, ef, [eb, k], ls, wf, [wx, wk], g1, ScQ0.exps.con(own9, h, eb, [k], ls, wx, [wk], g2, ScQ0.exps.one(own9, h, k, ls, wk, g3)))
    case True{}:
      ScQ0.exps.con(own9, h, ef, [eb, k, Nt.Exp.imm{Nt.Wd.nil{}}], ls, wf, [wx, wk, Nt.Wd.nil{}], g1, ScQ0.exps.con(own9, h, eb, [k, Nt.Exp.imm{Nt.Wd.nil{}}], ls, wx, [wk, Nt.Wd.nil{}], g2,
        ScQ0.exps.con(own9, h, k, [Nt.Exp.imm{Nt.Wd.nil{}}], ls, wk, [Nt.Wd.nil{}], g3, ScQ0.exps.one(own9, h, Nt.Exp.imm{Nt.Wd.nil{}}, ls, Nt.Wd.nil{}, SeQ0.exp.imm(own9, h, Nt.Wd.nil{}, ls)))))

def imm.word(+own9: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.imm{w}, ls) == Some{y} : Maybe<&2, Nt.Wd>}) -> {w == y : Nt.Wd}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      K.some.inj(Nt.Wd, w, y, g)

def exps.inv(+own9: Ow.Own, h: Ss.Here, +e1: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, g: {Gv9.State.exps(own9, SsQ.Here.state(own9, h), Con{e1, es}, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) -> Me9.Cons(Gv9.State.exp(own9, SsQ.Here.state(own9, h), e1, ls), Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls), ws):
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      Me9.cons.inv(Gv9.State.exp(own9, Ow.state(own9, m, r, g0), e1, ls), Gv9.State.exps(own9, Ow.state(own9, m, r, g0), es, ls), ws, g)

def exps.then.of(+own9: Ow.Own, +h: Ss.Here, +e1: Nt.Exp, +rest: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +wk: Nt.Wd, i: Me9.Cons(Gv9.State.exp(own9, SsQ.Here.state(own9, h), e1, ls), Gv9.State.exps(own9, SsQ.Here.state(own9, h), rest, ls), ws), +k: Nt.Exp,
  more: @+vs: List<&2, Nt.Wd> -> {Gv9.State.exps(own9, SsQ.Here.state(own9, h), rest, ls) == Some{vs} : Maybe<&2, List<&2, Nt.Wd>>} -> {Gv9.State.exps(own9, SsQ.Here.state(own9, h), List.append(&2, Nt.Exp, rest, [k]), ls) == Some{List.append(&2, Nt.Wd, vs, [wk])} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Gv9.State.exps(own9, SsQ.Here.state(own9, h), Con{e1, List.append(&2, Nt.Exp, rest, [k])}, ls) == Some{List.append(&2, Nt.Wd, ws, [wk])} : Maybe<&2, List<&2, Nt.Wd>>}:
  match i:
    case Tuple{+w, Tuple{+ws1, Tuple{g1, Tuple{g2, q}}}}:
      %q : {Gv9.State.exps(own9, SsQ.Here.state(own9, h), Con{e1, List.append(&2, Nt.Exp, rest, [k])}, ls) == Some{List.append(&2, Nt.Wd, _, [wk])} : Maybe<&2, List<&2, Nt.Wd>>}
      ScQ0.exps.con(own9, h, e1, List.append(&2, Nt.Exp, rest, [k]), ls, w, List.append(&2, Nt.Wd, ws1, [wk]), g1, more(ws1, g2))

def exps.then(+own9: Ow.Own, es: List<&2, Nt.Exp>, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, g: {Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +k: Nt.Exp, +wk: Nt.Wd, +gk: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.State.exps(own9, SsQ.Here.state(own9, h), List.append(&2, Nt.Exp, es, [k]), ls) == Some{List.append(&2, Nt.Wd, ws, [wk])} : Maybe<&2, List<&2, Nt.Wd>>}:
  match es:
    case Nil{}:
      %K.some.inj(List<&2, Nt.Wd>, Nil{}, ws, Equal.trans(Maybe<&2, List<&2, Nt.Wd>>, Some{Nil{}}, Gv9.State.exps(own9, SsQ.Here.state(own9, h), Nil{}, ls), Some{ws}, Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Gv9.State.exps(own9, SsQ.Here.state(own9, h), Nil{}, ls), Some{Nil{}}, ScQ0.exps.nil(own9, h, ls)), g)) :
        {Gv9.State.exps(own9, SsQ.Here.state(own9, h), [k], ls) == Some{List.append(&2, Nt.Wd, _, [wk])} : Maybe<&2, List<&2, Nt.Wd>>}
      ScQ0.exps.one(own9, h, k, ls, wk, gk)
    case Con{+e1, +rest}:
      exps.then.of(own9, h, e1, rest, ls, ws, wk, exps.inv(own9, h, e1, rest, ls, ws, g), k, +vs => g2 => exps.then(own9, rest, h, ls, vs, g2, k, wk, gk))
