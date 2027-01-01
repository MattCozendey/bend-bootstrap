# The collector is no call of Flow
# ================================
#
# The names of the functions that a call of Flow goes to (N.Fns of ./lanes_now.bend) are those of the blocks and of six functions of the runtime. LEMMA collector: Rt.collect is none of them; LEMMA output: Rt.output is none. LEMMA none: a name that is not there has no block.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lane_funs.bend as La
import ./lane_named.bend as Nm
import ./lanes_block.bend as Bl
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu

def May() -> Data:
  Maybe<&2, Fl.Block>

# f is no name of a block, nor one of the six
def has.if(b: Bool, +x: Fl.Block, +rest: S.Blocks(), +f: Nt.Fn, +eb: {Fl.Block.is_at(x, f) == b : Bool}, +e: {Fl.Block.find.if(b, x, u => Fl.Block.find(rest, f)) == None{} : May()}, r: {Fl.Block.find(rest, f) == None{} : May()} -> {Tu.Fns.has(N.Fns(rest), f) == False{} : Bool}) -> {(b || Tu.Fns.has(N.Fns(rest), f)) == False{} : Bool}:
  match b:
    case True{}:
      K.none.some(Fl.Block, {(True{} || Tu.Fns.has(N.Fns(rest), f)) == False{} : Bool}, x, Equal.sym(May(), Some{x}, None{}, e))
    case False{}:
      r(e)

def has(bs: S.Blocks(), +f: Nt.Fn, +six: {Tu.Fns.has(N.Fns(Nil{}), f) == False{} : Bool}, +e: {Fl.Block.find(bs, f) == None{} : May()}) -> {Tu.Fns.has(N.Fns(bs), f) == False{} : Bool}:
  match bs:
    case Nil{}:
      six
    case Con{Fl.Block{+g, +w, +n, +c}, +rest}:
      has.if(Nt.Fn.is_eq(g, f), Fl.Block{g, w, n, c}, rest, f, {==}, e, k => has(rest, f, six, k))

def none.if(b: Bool, +x: Fl.Block, +rest: S.Blocks(), +f: Nt.Fn, h: {(b || Tu.Fns.has(N.Fns(rest), f)) == False{} : Bool}, r: {Tu.Fns.has(N.Fns(rest), f) == False{} : Bool} -> {Fl.Block.find(rest, f) == None{} : May()}) -> {Fl.Block.find.if(b, x, u => Fl.Block.find(rest, f)) == None{} : May()}:
  match b:
    case True{}:
      K.ft({Fl.Block.find.if(True{}, x, u => Fl.Block.find(rest, f)) == None{} : May()}, h)
    case False{}:
      r(h)

# LEMMA
def none(bs: S.Blocks(), +f: Nt.Fn, +h: {Tu.Fns.has(N.Fns(bs), f) == False{} : Bool}) -> {Fl.Block.find(bs, f) == None{} : May()}:
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{+g, +w, +n, +c}, +rest}:
      none.if(Nt.Fn.is_eq(g, f), Fl.Block{g, w, n, c}, rest, f, h, k => none(rest, f, k))

# one of the six is there
def six.in(bs: S.Blocks(), +f: Nt.Fn, +h: {Tu.Fns.has(N.Fns(Nil{}), f) == True{} : Bool}) -> {Tu.Fns.has(N.Fns(bs), f) == True{} : Bool}:
  match bs:
    case Nil{}:
      h
    case Con{Fl.Block{+g, _, _, _}, +rest}:
      %Equal.sym(Bool, Tu.Fns.has(N.Fns(rest), f), True{}, six.in(rest, f, h)) : {(Nt.Fn.is_eq(g, f) || _) == True{} : Bool}
      K.or.t(Nt.Fn.is_eq(g, f))

# The names of the runtime
# ------------------------

# no block of the runtime for Flow has the name f, no block of a program has such a name, and it is none of the six
def Own(+f: Nt.Fn) -> Data:
  Gc.And({Fl.Block.find(F.Prog.rt(), f) == None{} : May()}, Gc.And({La.is_low(f) == False{} : Bool}, {Tu.Fns.has(N.Fns(Nil{}), f) == False{} : Bool}))

def own.collect(n: Nat, h: Gc.Le(n, Nu.n40())) -> Own(Nt.Fn.rt{Sl.Rt.collect(n)}):
  match n:
    case 0n:
      ({==}, ({==}, {==}))
    case 1n:
      ({==}, ({==}, {==}))
    case 2n:
      ({==}, ({==}, {==}))
    case 3n:
      ({==}, ({==}, {==}))
    case 4n:
      ({==}, ({==}, {==}))
    case 5n:
      ({==}, ({==}, {==}))
    case 6n:
      ({==}, ({==}, {==}))
    case 7n:
      ({==}, ({==}, {==}))
    case 8n:
      ({==}, ({==}, {==}))
    case 9n:
      ({==}, ({==}, {==}))
    case 10n:
      ({==}, ({==}, {==}))
    case 11n:
      ({==}, ({==}, {==}))
    case 12n:
      ({==}, ({==}, {==}))
    case 13n:
      ({==}, ({==}, {==}))
    case 14n:
      ({==}, ({==}, {==}))
    case 15n:
      ({==}, ({==}, {==}))
    case 16n:
      ({==}, ({==}, {==}))
    case 17n:
      ({==}, ({==}, {==}))
    case 18n:
      ({==}, ({==}, {==}))
    case 19n:
      ({==}, ({==}, {==}))
    case 20n:
      ({==}, ({==}, {==}))
    case 21n:
      ({==}, ({==}, {==}))
    case 22n:
      ({==}, ({==}, {==}))
    case 23n:
      ({==}, ({==}, {==}))
    case 24n:
      ({==}, ({==}, {==}))
    case 25n:
      ({==}, ({==}, {==}))
    case 26n:
      ({==}, ({==}, {==}))
    case 27n:
      ({==}, ({==}, {==}))
    case 28n:
      ({==}, ({==}, {==}))
    case 29n:
      ({==}, ({==}, {==}))
    case 30n:
      ({==}, ({==}, {==}))
    case 31n:
      ({==}, ({==}, {==}))
    case 32n:
      ({==}, ({==}, {==}))
    case 33n:
      ({==}, ({==}, {==}))
    case 34n:
      ({==}, ({==}, {==}))
    case 35n:
      ({==}, ({==}, {==}))
    case 36n:
      ({==}, ({==}, {==}))
    case 37n:
      ({==}, ({==}, {==}))
    case 38n:
      ({==}, ({==}, {==}))
    case 39n:
      ({==}, ({==}, {==}))
    case 40n:
      ({==}, ({==}, {==}))
    case 41n+(+p):
      Empty.absurd(Own(Nt.Fn.rt{Sl.Rt.collect(41n+p)}), K.ff(Empty, h))

def find.if(m: May(), +st: S.Blocks(), +ps: List<&2, Fs.Part>, +named: Nm.Named(st, ps), +few: La.Few(st), +f: Nt.Fn, +low: {La.is_low(f) == False{} : Bool}, +e: {Fl.Block.find(F.Prog.own(st, ps), f) == m : May()}) -> {m == None{} : May()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      K.ft({Some{x} == None{} : May()}, Equal.trans(Bool, True{}, La.is_low(f), False{}, Equal.sym(Bool, La.is_low(f), True{}, Nm.low.found(st, ps, named, few, f, x, e)), low))

def find(+st: S.Blocks(), +ps: List<&2, Fs.Part>, +named: Nm.Named(st, ps), +few: La.Few(st), +f: Nt.Fn, +rt: {Fl.Block.find(F.Prog.rt(), f) == None{} : May()}, +low: {La.is_low(f) == False{} : Bool}) -> {Fl.Block.find(La.Blocks(st, ps), f) == None{} : May()}:
  Equal.trans(May(), Fl.Block.find(La.Blocks(st, ps), f), Maybe.or(&2, Fl.Block, Fl.Block.find(F.Prog.rt(), f), Fl.Block.find(F.Prog.own(st, ps), f)), None{}, F.block.app(F.Prog.rt(), F.Prog.own(st, ps), f),
    (%Equal.sym(May(), Fl.Block.find(F.Prog.rt(), f), None{}, rt) : {Maybe.or(&2, Fl.Block, _, Fl.Block.find(F.Prog.own(st, ps), f)) == None{} : May()}; find.if(Fl.Block.find(F.Prog.own(st, ps), f), st, ps, named, few, f, low, {==})))

def out(x: Ss.Fix, +f: Nt.Fn, fine: Nm.Fix.fine(x), lanes: Bl.Fix.lanes(x), o: Own(f)) -> {Tu.Fns.has(N.Fns(Ss.Fix.bs(x)), f) == False{} : Bool}:
  match x fine lanes:
    case Ss.Fix{+y, _, _, +st, +ps} Tuple{_, Tuple{+named, _}} Tuple{_, Tuple{_, Tuple{_, +few}}}:
      (rt, (low, +six)) = o
      has(La.Blocks(st, ps), f, six, find(st, ps, named, few, f, rt, low))

# LEMMA
def collector(+x: Ss.Fix, +n: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +h: Gc.Le(n, Nu.n40())) -> {Tu.Fns.has(N.Fns(Ss.Fix.bs(x)), Nt.Fn.rt{Sl.Rt.collect(n)}) == False{} : Bool}:
  out(x, Nt.Fn.rt{Sl.Rt.collect(n)}, fine, lanes, own.collect(n, h))

# LEMMA
def output(+x: Ss.Fix, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x)) -> {Tu.Fns.has(N.Fns(Ss.Fix.bs(x)), Nt.Fn.rt{Sl.Rt.output()}) == False{} : Bool}:
  out(x, Nt.Fn.rt{Sl.Rt.output()}, fine, lanes, ({==}, ({==}, {==})))

def block.none(w: Fl.Way, +vs: Fl.Val, +fs: S.Frames()) -> {Ss.Block.step(w, None{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}:
  match w:
    case Fl.Way.fun{_}:
      {==}
    case Fl.Way.run{}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.frame{}:
      {==}

def block(+w: Fl.Way, +bs: S.Blocks(), +f: Nt.Fn, +vs: Fl.Val, +fs: S.Frames(), +e: {Fl.Block.find(bs, f) == None{} : May()}) -> {Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs) == Fl.Step.wrong{} : Fl.Step}:
  %Equal.sym(May(), Fl.Block.find(bs, f), None{}, e) : {Ss.Block.step(w, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}
  block.none(w, vs, fs)

# LEMMA: a call whose function is none of these has no step
def call(+bs: S.Blocks(), c: Ss.Call, +h: {Tu.Fns.has(N.Fns(bs), Ss.Call.fn(c)) == False{} : Bool}) -> {Ss.Call.step(bs, c) == Fl.Step.wrong{} : Fl.Step}:
  match c:
    case Ss.Call.block{+f, w, +vs, +fs}:
      block(w, bs, f, vs, fs, none(bs, f, h))
    case Ss.Call.done{+v}:
      K.ft({Ss.Call.step(bs, Ss.Call.done{v}) == Fl.Step.wrong{} : Fl.Step}, Equal.trans(Bool, True{}, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.done{v})), False{}, Equal.sym(Bool, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.done{v})), True{}, six.in(bs, Ss.Call.fn(Ss.Call.done{v}), {==})), h))
    case Ss.Call.eval{+v, +fs}:
      K.ft({Ss.Call.step(bs, Ss.Call.eval{v, fs}) == Fl.Step.wrong{} : Fl.Step}, Equal.trans(Bool, True{}, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.eval{v, fs})), False{}, Equal.sym(Bool, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.eval{v, fs})), True{}, six.in(bs, Ss.Call.fn(Ss.Call.eval{v, fs}), {==})), h))
    case Ss.Call.apply{True{}, +f, +p, +fs}:
      K.ft({Ss.Call.step(bs, Ss.Call.apply{True{}, f, p, fs}) == Fl.Step.wrong{} : Fl.Step}, Equal.trans(Bool, True{}, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.apply{True{}, f, p, fs})), False{}, Equal.sym(Bool, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.apply{True{}, f, p, fs})), True{}, six.in(bs, Ss.Call.fn(Ss.Call.apply{True{}, f, p, fs}), {==})), h))
    case Ss.Call.call{True{}, +q, +f, +x, +fs}:
      K.ft({Ss.Call.step(bs, Ss.Call.call{True{}, q, f, x, fs}) == Fl.Step.wrong{} : Fl.Step}, Equal.trans(Bool, True{}, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.call{True{}, q, f, x, fs})), False{}, Equal.sym(Bool, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.call{True{}, q, f, x, fs})), True{}, six.in(bs, Ss.Call.fn(Ss.Call.call{True{}, q, f, x, fs}), {==})), h))
    case Ss.Call.apply{False{}, +f, +p, +fs}:
      K.ft({Ss.Call.step(bs, Ss.Call.apply{False{}, f, p, fs}) == Fl.Step.wrong{} : Fl.Step}, Equal.trans(Bool, True{}, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.apply{False{}, f, p, fs})), False{}, Equal.sym(Bool, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.apply{False{}, f, p, fs})), True{}, six.in(bs, Ss.Call.fn(Ss.Call.apply{False{}, f, p, fs}), {==})), h))
    case Ss.Call.call{False{}, +q, +f, +x, +fs}:
      K.ft({Ss.Call.step(bs, Ss.Call.call{False{}, q, f, x, fs}) == Fl.Step.wrong{} : Fl.Step}, Equal.trans(Bool, True{}, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.call{False{}, q, f, x, fs})), False{}, Equal.sym(Bool, Tu.Fns.has(N.Fns(bs), Ss.Call.fn(Ss.Call.call{False{}, q, f, x, fs})), True{}, six.in(bs, Ss.Call.fn(Ss.Call.call{False{}, q, f, x, fs}), {==})), h))
