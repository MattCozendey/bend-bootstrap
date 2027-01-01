# gc_steps.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Shared/proofs/kit.bend as K
import ./plain_gc_heap.bend as Hp0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp9
import ../../../../../Compiler/Runtime/proofs/bulk_call.bend as Bc
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Native/proofs/checked_at.bend as At

def run.up(+own9: Gv9.Low, +p: Nat, +k: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.Ins.run(own9, k, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, +j: Nat, +ej: {Nat.add(j, k) == p : Nat},
  m: Sp.Alt({Gv9.Ins.run(own9, k, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Ins.run(own9, Nat.add(j, k), c, ls, s, fs) == Gv9.Ins.run(own9, k, c, ls, s, fs) : Nt.Res})) -> {Gv9.Ins.run(own9, p, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}:
  match m:
    case Inl{h}:
      Me0.more.no({Gv9.Ins.run(own9, p, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, Gv9.Ins.run(own9, k, c, ls, s, fs), w, t, e, h)
    case Inr{h}:
      %ej : {Gv9.Ins.run(own9, _, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}
      Equal.trans(Nt.Res, Gv9.Ins.run(own9, Nat.add(j, k), c, ls, s, fs), Gv9.Ins.run(own9, k, c, ls, s, fs), Nt.Res.ret{w, t}, h, e)

def go.up(+own9: Gv9.Low, +p: Nat, +k: Nat, +f: Nt.Fn, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.Go(own9, k, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, +j: Nat, +ej: {Nat.add(j, k) == p : Nat},
  m: Sp.Alt({Gv9.Go(own9, k, f, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Go(own9, Nat.add(j, k), f, c, ls, s, fs) == Gv9.Go(own9, k, f, c, ls, s, fs) : Nt.Res})) -> {Gv9.Go(own9, p, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}:
  match m:
    case Inl{h}:
      Me0.more.no({Gv9.Go(own9, p, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, Gv9.Go(own9, k, f, c, ls, s, fs), w, t, e, h)
    case Inr{h}:
      %ej : {Gv9.Go(own9, _, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}
      Equal.trans(Nt.Res, Gv9.Go(own9, Nat.add(j, k), f, c, ls, s, fs), Gv9.Go(own9, k, f, c, ls, s, fs), Nt.Res.ret{w, t}, h, e)

def run.down(+own9: Gv9.Low, +p: Nat, +k: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.Ins.run(own9, k, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, +lt: Sp.Le(1n+p, k), +j: Nat, +ej: {Nat.add(j, p) == k : Nat},
  m: Sp.Alt({Gv9.Ins.run(own9, p, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Ins.run(own9, Nat.add(j, p), c, ls, s, fs) == Gv9.Ins.run(own9, p, c, ls, s, fs) : Nt.Res})) -> Me0.Later(p, k, Gv9.Ins.run(own9, p, c, ls, s, fs), Nt.Res.ret{w, t}):
  match m:
    case Inl{h}:
      Inr{(h, K.le.lt(p, k, lt))}
    case Inr{h}:
      Inl{Equal.trans(Nt.Res, Gv9.Ins.run(own9, p, c, ls, s, fs), Gv9.Ins.run(own9, Nat.add(j, p), c, ls, s, fs), Nt.Res.ret{w, t}, Equal.sym(Nt.Res, Gv9.Ins.run(own9, Nat.add(j, p), c, ls, s, fs), Gv9.Ins.run(own9, p, c, ls, s, fs), h),
        (%Equal.sym(Nat, Nat.add(j, p), k, ej) : {Gv9.Ins.run(own9, _, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}; e : {Gv9.Ins.run(own9, Nat.add(j, p), c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}))}

def go.down(+own9: Gv9.Low, +p: Nat, +k: Nat, +f: Nt.Fn, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.Go(own9, k, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, +lt: Sp.Le(1n+p, k), +j: Nat, +ej: {Nat.add(j, p) == k : Nat},
  m: Sp.Alt({Gv9.Go(own9, p, f, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Go(own9, Nat.add(j, p), f, c, ls, s, fs) == Gv9.Go(own9, p, f, c, ls, s, fs) : Nt.Res})) -> Me0.Later(p, k, Gv9.Go(own9, p, f, c, ls, s, fs), Nt.Res.ret{w, t}):
  match m:
    case Inl{h}:
      Inr{(h, K.le.lt(p, k, lt))}
    case Inr{h}:
      Inl{Equal.trans(Nt.Res, Gv9.Go(own9, p, f, c, ls, s, fs), Gv9.Go(own9, Nat.add(j, p), f, c, ls, s, fs), Nt.Res.ret{w, t}, Equal.sym(Nt.Res, Gv9.Go(own9, Nat.add(j, p), f, c, ls, s, fs), Gv9.Go(own9, p, f, c, ls, s, fs), h),
        (%Equal.sym(Nat, Nat.add(j, p), k, ej) : {Gv9.Go(own9, _, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}; e : {Gv9.Go(own9, Nat.add(j, p), f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}))}

def go.later(+own9: Gv9.Low, +p: Nat, +k: Nat, +f: Nt.Fn, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.Go(own9, k, f, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, o: Sp.Alt(Sp.Le(k, p), Sp.Le(1n+p, k))) ->
  Me0.Later(p, k, Gv9.Go(own9, p, f, c, ls, s, fs), Nt.Res.ret{w, t}):
  match o:
    case Inl{+le}:
      +j = Nat.sub(p, k)
      Inl{go.up(own9, p, k, f, c, ls, s, fs, w, t, e, j, Me0.gap(k, p, le), Bc.same.call(Gv9.rule(own9), f, ls, s, Nt.Ins.run(k, c, ls, s, fs), Nt.Ins.run(Nat.add(j, k), c, ls, s, fs), +ws2 => +s0 => Gv9.Ins.run(own9, k, c, ws2, s0, fs), +ws2 => +s0 => Gv9.Ins.run(own9, Nat.add(j, k), c, ws2, s0, fs), Hp9.more(k, j, c, ls, s, fs), +ws2 => +s0 => Hp0.more(own9, k, j, c, ws2, s0, fs)))}
    case Inr{+lt}:
      +j = Nat.sub(k, p)
      go.down(own9, p, k, f, c, ls, s, fs, w, t, e, lt, j, Me0.gap(p, k, K.le.trans(p, 1n+p, k, K.le.succ(p, p, K.le.refl(p)), lt)), Bc.same.call(Gv9.rule(own9), f, ls, s, Nt.Ins.run(p, c, ls, s, fs), Nt.Ins.run(Nat.add(j, p), c, ls, s, fs), +ws2 => +s0 => Gv9.Ins.run(own9, p, c, ws2, s0, fs), +ws2 => +s0 => Gv9.Ins.run(own9, Nat.add(j, p), c, ws2, s0, fs), Hp9.more(p, j, c, ls, s, fs), +ws2 => +s0 => Hp0.more(own9, p, j, c, ws2, s0, fs)))

def code.later(+own9: Gv9.Low, +f: Nt.Fn, m: Maybe<&2, Nt.Ins>, +p: Nat, +k: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +e: {Nt.Res.code(m, +c => Gv9.Go(own9, k, f, c, ws, s, fs)) == Nt.Res.ret{w, t} : Nt.Res}) ->
  Me0.Later(p, k, Nt.Res.code(m, +c => Gv9.Go(own9, p, f, c, ws, s, fs)), Nt.Res.ret{w, t}):
  match m:
    case Some{+c}:
      go.later(own9, p, k, f, c, ws, s, fs, w, t, e, M.le.or(k, p))
    case None{}:
      Inl{e}

def later(+own9: Gv9.Low, +p: Nat, +k: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, e: {Sp0.Fn.run(own9, k, f, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}) -> Me0.Later(p, k, Sp0.Fn.run(own9, p, f, ws, s, fs), Nt.Res.ret{w, t}):
  code.later(own9, f, Nt.Fun.code(Nt.Fun.find(fs, f), Nv.Wds.length(ws)), p, k, ws, s, fs, w, t, e)

def call.step(+own9: Gv9.Low, +q: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +t: Nt.State, +e: {Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +g: {Sp0.Fn.run(own9, q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}) -> {Gv9.Ins.run(own9, 1n+q, Nt.Ins.call{u, es, d}, ls, s, fs) == Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), t, fs) : Nt.Res}:
  +r = Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), t, fs)
  D.words.to(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), +b => Nt.Res.then(Gv9.Go(own9, q, Nt.Fn.rt{u}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), r, e,
    D.code.then(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), +b => Gv9.Go(own9, q, Nt.Fn.rt{u}, b, ws, s, fs), w, t, w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g, {==}))

def call.more(+own9: Gv9.Low, +q: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +e: {Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +g: {Sp0.Fn.run(own9, q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.more{} : Nt.Res}) -> {Gv9.Ins.run(own9, 1n+q, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.more{} : Nt.Res}:
  D.words.to(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), +b => Nt.Res.then(Gv9.Go(own9, q, Nt.Fn.rt{u}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), Nt.Res.more{}, e,
    Me0.code.more(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), +b => Gv9.Go(own9, q, Nt.Fn.rt{u}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), g))

def if.yes(+own9: Gv9.Low, +q: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, e: {Gv9.State.test(own9, s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}) ->
  {Gv9.Ins.run(own9, 1n+q, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Gv9.Ins.run(own9, 1n+q, h, ls, s, fs) : Nt.Res}:
  D.if.to(Gv9.State.test(own9, s, o, x, y, ls), True{}, u => Gv9.Ins.run(own9, 1n+q, h, ls, s, fs), u => Gv9.Ins.run(own9, 1n+q, m, ls, s, fs), Gv9.Ins.run(own9, 1n+q, h, ls, s, fs), e, {==})

def if.no(+own9: Gv9.Low, +q: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, e: {Gv9.State.test(own9, s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Gv9.Ins.run(own9, 1n+q, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Gv9.Ins.run(own9, 1n+q, m, ls, s, fs) : Nt.Res}:
  D.if.to(Gv9.State.test(own9, s, o, x, y, ls), False{}, u => Gv9.Ins.run(own9, 1n+q, h, ls, s, fs), u => Gv9.Ins.run(own9, 1n+q, m, ls, s, fs), Gv9.Ins.run(own9, 1n+q, m, ls, s, fs), e, {==})

def fun.code(+own9: Gv9.Low, d: Nt.Fun, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, find: {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(D.Fun.takes(d), Nv.Wds.length(ws)) == True{} : Bool}) ->
  {Sp0.Fn.run(own9, q, D.Fun.name(d), ws, s, fs) == Gv9.Ins.run(own9, q, D.Fun.body(d), ws, s, fs) : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c => Gv9.Ins.run(own9, q, c, ws, s, fs)) == Gv9.Ins.run(own9, q, c, ws, s, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, Nv.Wds.length(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Gv9.Ins.run(own9, q, c, ws, s, fs)) == Gv9.Ins.run(own9, q, c, ws, s, fs) : Nt.Res}
      {==}

# the same for a function without a mark. This one holds: at a mark a run does more than the code
def free.code(+own9: Gv9.Low, d: Nt.Fun, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, find: {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(D.Fun.takes(d), Nv.Wds.length(ws)) == True{} : Bool}, no: {Ck.Is.bulk(D.Fun.name(d)) == False{} : Bool}) ->
  {Sp0.Fn.run(own9, q, D.Fun.name(d), ws, s, fs) == Gv9.Ins.run(own9, q, D.Fun.body(d), ws, s, fs) : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Bool, Ck.Marked(Gv9.rule(own9), f), False{}, At.unmarked(Gv9.rule(own9), f, no)) : {Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), Nv.Wds.length(ws)), +c => Ck.Call.if(_, Gv9.rule(own9), f, ws, s, Nt.Ins.run(q, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Gv9.rule(own9), q, c, ws2, s0, fs))) == Gv9.Ins.run(own9, q, c, ws, s, fs) : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c => Gv9.Ins.run(own9, q, c, ws, s, fs)) == Gv9.Ins.run(own9, q, c, ws, s, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, Nv.Wds.length(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Gv9.Ins.run(own9, q, c, ws, s, fs)) == Gv9.Ins.run(own9, q, c, ws, s, fs) : Nt.Res}
      {==}

# the run at a function without a mark is the run where no mark may be
def free.at(+own9: Gv9.Low, +n: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, no: {Ck.Is.bulk(f) == False{} : Bool}) -> {Sp0.Fn.run(own9, n, f, ws, s, fs) == Sp0.Fn.at(own9, n, f, ws, s, fs) : Nt.Res}:
  %Equal.sym(Bool, Ck.Marked(Gv9.rule(own9), f), False{}, At.unmarked(Gv9.rule(own9), f, no)) : {Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), +c => Ck.Call.if(_, Gv9.rule(own9), f, ws, s, Nt.Ins.run(n, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Gv9.rule(own9), n, c, ws2, s0, fs))) == Nt.Res.code(Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), List.length(&2, Nt.Wd, ws)), c => Gv9.Ins.run(own9, n, c, ws, s, fs)) : Nt.Res}
  {==}
