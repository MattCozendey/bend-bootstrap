# The lane stands at its call, as the walk of a turn asks it, from the state
# ==========================================================================
#
# Here of ./lanes_meets.bend, of the call c of the task: First.law, Meets.law and Next begin with it. ./lanes_stands_now.bend (the first lane) and ./lanes_stands_piece.bend (a lane with a piece) give the place, the engine and the words. To that come
#
#   LEMMA plain   the function of a call has no mark, when Flow has a rule for the call: a mark is on a function of the runtime only (or Flow is wrong there, which M.Right excludes)
#   LEMMA holds   the words of the list hold the trees of the watched frames
#   LEMMA first   Here for the first lane, with the shown cells of its call and all other places of now
#   LEMMA piece   Here for the lane 1 + j, with the cells Then of ./lanes_stands_piece.bend
#
# Premises: Slice (the program and the sizes of the buffers in the slice of the call), and Few: the program has fewer functions for its start than the runtime leaves names for

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/layout.bend as Ly
import ../../tuning.bend as Tn
import ./lane_funs.bend as La
import ./lane_named.bend as Nm
import ./seen_law/marks.bend as Mk
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_says.bend as Sy
import ./lanes_turns.bend as Tu
import ./lanes_meets.bend as Mt
import ./lanes_stands_watch.bend as Wt
import ./lanes_stands_first.bend as Fi
import ./lanes_stands_now.bend as No
import ./lanes_stands_piece.bend as Pi

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# The function of a call has no mark
# ----------------------------------

def rt.plain(u: Nat, h: {Ck.Is.bulk(Nt.Fn.rt{u}) == False{} : Bool}) -> {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == False{} : Bool}:
  match u h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n _:
      {==}
    case 10n _:
      {==}
    case 11n h:
      K.ft({Ly.Fn.is_bulk(Nt.Fn.rt{11n}) == False{} : Bool}, h)
    case 12n h:
      K.ft({Ly.Fn.is_bulk(Nt.Fn.rt{12n}) == False{} : Bool}, h)
    case 13n+_ _:
      {==}

def mark.plain(f: Nt.Fn, h: {Ck.Is.bulk(f) == False{} : Bool}) -> {Ly.Fn.is_bulk(f) == False{} : Bool}:
  match f h:
    case Nt.Fn.def{_, _, _} _:
      {==}
    case Nt.Fn.rt{u} h:
      rt.plain(u, h)

def Plain(+bs: S.Blocks(), +c: Ss.Call) -> Data:
  Gc.Alt({Ss.Call.step(bs, c) == Fl.Step.wrong{} : Fl.Step}, {Ly.Fn.is_bulk(Ss.Call.fn(c)) == False{} : Bool})

def none(+bs: S.Blocks(), +f: Nt.Fn, w: Fl.Way, +vs: Fl.Val, +fs: S.Frames(), +e: {Fl.Block.find(bs, f) == None{} : Maybe<&2, Fl.Block>}) -> Plain(bs, Ss.Call.block{f, w, vs, fs}):
  match w:
    case Fl.Way.run{}:
      Inl{%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), None{}, e) : {Ss.Block.step(Fl.Way.run{}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}; {==}}
    case Fl.Way.exp{}:
      Inl{%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), None{}, e) : {Ss.Block.step(Fl.Way.exp{}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}; {==}}
    case Fl.Way.frame{}:
      Inl{%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), None{}, e) : {Ss.Block.step(Fl.Way.frame{}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}; {==}}
    case Fl.Way.fun{+d}:
      Inl{%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), None{}, e) : {Ss.Block.step(Fl.Way.fun{d}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}; {==}}

def found(m: Maybe<&2, Fl.Block>, +st: Bls(), +ps: Pts(), +named: Nm.Named(st, ps), +few: La.Few(st), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: S.Frames(), +e: {Fl.Block.find(La.Blocks(st, ps), f) == m : Maybe<&2, Fl.Block>}) -> Plain(La.Blocks(st, ps), Ss.Call.block{f, w, vs, fs}):
  match m:
    case None{}:
      none(La.Blocks(st, ps), f, w, vs, fs, e)
    case Some{+x}:
      Inr{mark.plain(f, Mk.block.no(st, ps, named, few, f, x, e))}

# LEMMA
def plain(+st: Bls(), +ps: Pts(), +named: Nm.Named(st, ps), +few: La.Few(st), c: Ss.Call) -> Plain(La.Blocks(st, ps), c):
  match c:
    case Ss.Call.block{+f, +w, +vs, +fs}:
      found(Fl.Block.find(La.Blocks(st, ps), f), st, ps, named, few, f, w, vs, fs, {==})
    case Ss.Call.done{_}:
      Inr{{==}}
    case Ss.Call.eval{_, _}:
      Inr{{==}}
    case Ss.Call.apply{True{}, _, _, _}:
      Inr{{==}}
    case Ss.Call.apply{False{}, _, _, _}:
      Inr{{==}}
    case Ss.Call.call{True{}, _, _, _, _}:
      Inr{{==}}
    case Ss.Call.call{False{}, _, _, _, _}:
      Inr{{==}}

# The watched words
# -----------------

# LEMMA
def holds(xs: List<&2, S.Frames()>, +m: Words(), +y: S.Lay, +ks: Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(xs, m, y, ks, a, w, n)) -> Sy.Watch.holds(Wt.Trees(xs), m, y, ks, a):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{Tuple{x, _}, more}:
      (x, holds(rest, m, y, ks, 1n+a, w, n, more))

# Here
# ----

# x without a limit, and with n as the most pages. Fix.fine and the blocks are as in x
def With(x: Ss.Fix, +n: Nat) -> Ss.Fix:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Ss.Fix{y, Gc.Lim.none{}, n, st, ps}

def Fix.few(x: Ss.Fix) -> Data:
  match x:
    case Ss.Fix{_, _, _, +st, _}:
      La.Few(st)

# a run of c is wrong, or the lane is at c
def At(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +s: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +cs: S.Cells) -> Data:
  Gc.Alt(Mt.Near(x, Mt.Pose{c, k, m, s, zs}), Mt.Here(g, x, l, Mt.Pose{c, k, m, s, zs}, z, u, cs))

def lanes.of(+y: Rt.Layout, +n: Nat, +st: Bls(), +ps: Pts(), +e: {y == Tn.layout() : Rt.Layout}, +few: La.Few(st)) -> Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, n, st, ps}):
  ({==}, ((%Equal.sym(Rt.Layout, y, Tn.layout(), e) : Rv.Wide(_); {==}), ((%Equal.sym(Rt.Layout, y, Tn.layout(), e) : Gc.Le(8n, Rt.Layout.old(_)); {==}), few)))

def here(+g: N.Prog, +y: Rt.Layout, +n: Nat, +st: Bls(), +ps: Pts(), +l: Nat, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +s: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +ks: Spots(), +ns: Spots(), +ss: List<&2, S.Lane>,
  +eg: {N.Prog.blocks(g) == La.Blocks(st, ps) : S.Blocks()}, +e: {y == Tn.layout() : Rt.Layout}, +few: La.Few(st), +fi: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, n, st, ps}), p: Plain(La.Blocks(st, ps), c), t: S.Call.suits(N.Prog.blocks(g), c), sc: N.Scan.none(u, N.Prog.two(g)),
  wh: Sy.Watch.holds(zs, m, S.Space.lay(s), ks, S.Space.watch(s, 0n)), a: N.Prog.calls(g, l, c, k, z, u, S.Cells{m, ks, ns, ss}, s), sd: Pi.Here(g, Ss.Fix{y, Gc.Lim.none{}, n, st, ps}, l, c, z, u, S.Cells{m, ks, ns, ss}, s, k, zs)) -> At(g, Ss.Fix{y, Gc.Lim.none{}, n, st, ps}, l, c, k, m, s, zs, z, u, S.Cells{m, ks, ns, ss}):
  match p t sd:
    case Inl{w} _ _:
      Inl{(0n, (Mt.Pose{c, k, m, s, zs}, ({==}, (Inl{{==}}, Inl{w}))))}
    case Inr{b} Tuple{gd, th} Tuple{+p, Tuple{+e2, Tuple{+ws, Tuple{+o, Tuple{Tuple{ew, wf}, st2}}}}}:
      Inr{({==}, (wh, (((fi, lanes.of(y, n, st, ps, e, few)), (((b, th), sc), gd)), (p, (e2, (ws, (o, ((a, (ew, wf)), st2))))))))}

def named.of(+y: Rt.Layout, +n: Nat, +st: Bls(), +ps: Pts(), h: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, n, st, ps})) -> Nm.Named(st, ps):
  (_, (a, _)) = h
  a

def layout.of(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, h: No.Facts(g, q, cs, v, mo, p, kk, cl, ck)) -> {N.Prog.layout(g) == Tn.layout() : Rt.Layout}:
  (_, (_, (_, (_, e)))) = h
  e

def holds.of(+own: Maybe<&2, S.Own>, +c: Ss.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: Words(), +ks: Spots(), +s: S.Space, h: No.Watches(own, c, k, es, xs, m, ks, s)) -> Sy.Watch.holds(Wt.Trees(No.Kinds(own, c, es, xs)), m, S.Space.lay(s), ks, S.Space.watch(s, 0n)):
  (_, w) = h
  holds(No.Kinds(own, c, es, xs), m, S.Space.lay(s), ks, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(c)), w)

# LEMMA. The first lane was at its call c with the slice u, the memory m and the shown cells ks. v, cs: the state of now
def first(g: N.Prog, x: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: No.Facts(g, q, cs, v, mo, p, kk, cl, ck), of: {S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 0n, c, k, z, u, Se.Cells.seen(cs, m, ks), s), sl: Fi.Slice(g, With(x, N.Pages.most()), u, m), few: Fix.few(x), fi: Nm.Fix.fine(x), sc: N.Scan.none(u, N.Prog.two(g)), t: S.Call.suits(N.Prog.blocks(g), c)) ->
  At(g, With(x, N.Pages.most()), 0n, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, Se.Cells.seen(cs, m, ks)):
  match g x cs fa of mr wa a sl few fi sc t:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} Ss.Fix{+y2, +l2, +n2, +st, +ps} S.Cells{+m0, +shown, +notes, +ss} +fa +of +mr +wa +a +sl +few +fi sc +t:
      +r = {No.same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m, sl) : Gc.And({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()})}
      +e = {L.fst({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r) : {y2 == y : Rt.Layout}}
      +eb = {L.snd({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r) : {bs == La.Blocks(st, ps) : S.Blocks()}}
      +g = {N.Prog{bs, ns, y, top, tw, ms} : N.Prog}
      here(g, y2, N.Pages.most(), st, ps, 0n, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, ks, notes, ss, eb, Equal.trans(Rt.Layout, y2, y, Tn.layout(), e, layout.of(g, q, S.Cells{m0, shown, notes, ss}, v, mo, p, kk, cl, ck, fa)), few, fi,
        plain(st, ps, named.of(y2, N.Pages.most(), st, ps, fi), few, c), t, sc, holds.of(own, c, k, es, xs, m, ks, s, No.watches(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, wa)), a,
        No.stands(g, Ss.Fix{y2, l2, n2, st, ps}, S.Cells{m0, shown, notes, ss}, v, mo, p, kk, cl, ck, q, s, c, k, z, u, m, ks, own, es, xs, ys, w, two, fa, of, mr, wa, a, sl))

def calls.then(g: N.Prog, +j: Nat, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +cu: Spots(), +s: S.Space, a: N.Prog.calls(g, 1n+j, c, k, z, u, S.Cells{m, ks, notes, ss}, s)) -> N.Prog.calls(g, 1n+j, c, k, z, u, S.Cells{m, ks, cu, Nil{}}, s):
  match g a:
    case N.Prog{+bs, +ns, +y, +top, +two, +ms} a:
      Pi.calls.cut(bs, ns, y, top, two, ms, 1n+j, c, k, z, u, m, ks, notes, ss, cu, s, a)

def piece.of(+g: N.Prog, +y2: Rt.Layout, +st: Bls(), +ps: Pts(), +j: Nat, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +s: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +m0: Words(), +shown: Spots(), +ks: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +y: Rt.Layout,
  +eg: {N.Prog.blocks(g) == La.Blocks(st, ps) : S.Blocks()}, +e: {y2 == Tn.layout() : Rt.Layout}, +few: La.Few(st), +fi: Nm.Fix.fine(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}), +p: Plain(La.Blocks(st, ps), c), +t: S.Call.suits(N.Prog.blocks(g), c), +sc: N.Scan.none(u, N.Prog.two(g)),
  +wh: Sy.Watch.holds(zs, m, S.Space.lay(s), ks, S.Space.watch(s, 0n)), +a: N.Prog.calls(g, 1n+j, c, k, z, u, S.Cells{m, ks, notes, ss}, s),
  sd: Hp.Ex(Nat, t => Hp.Ex(Nat, pg => Pi.Here(g, Ss.Fix{y2, Gc.Lim.none{}, pg, st, ps}, 1n+j, c, z, u, Pi.Then(S.Cells{m0, shown, notes, ss}, y, j, m, ks, t), s, k, zs)))) ->
  Hp.Ex(Nat, t => Hp.Ex(Nat, pg => At(g, Ss.Fix{y2, Gc.Lim.none{}, pg, st, ps}, 1n+j, c, k, m, s, zs, z, u, Pi.Then(S.Cells{m0, shown, notes, ss}, y, j, m, ks, t)))):
  match sd:
    case Tuple{+t0, Tuple{+pg, h}}:
      (t0, (pg, here(g, y2, pg, st, ps, 1n+j, c, k, m, s, zs, z, u, ks, Pi.Cut(Pi.Places(y, j, notes, ss), t0), Nil{}, eg, e, few, fi, p, t, sc, wh, calls.then(g, j, c, k, z, u, m, ks, notes, ss, Pi.Cut(Pi.Places(y, j, notes, ss), t0), s, a), h)))

# LEMMA. The lane 1 + j was at its call c with the slice u, the memory m and the shown cells ks. v, cs: the state of now. t: the words of the memory at the call, pg: the pages up to the end of its piece
def piece(g: N.Prog, x: Ss.Fix, cs: S.Cells, +j: Nat, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: No.Facts(g, q, cs, v, mo, p, kk, cl, ck), he: N.Helper.far(1n+j, N.Prog.layout(g), u, ks, s), of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 1n+j, c, k, z, u, Se.Cells.seen(cs, m, ks), s), sl: Pi.Slice(g, With(x, 0n), j, u, m), few: Fix.few(x), fi: Nm.Fix.fine(x), sc: N.Scan.none(u, N.Prog.two(g)), t: S.Call.suits(N.Prog.blocks(g), c)) ->
  Hp.Ex(Nat, t => Hp.Ex(Nat, pg => At(g, With(x, pg), 1n+j, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, Pi.Then(cs, N.Prog.layout(g), j, m, ks, t)))):
  match g x cs fa he of mr wa a sl few fi sc t:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} Ss.Fix{+y2, +l2, +n2, +st, +ps} S.Cells{+m0, +shown, +notes, +ss} +fa he +of +mr +wa +a +sl +few +fi sc +t:
      +r = {Pi.same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}, j, u, m, sl) : Gc.And({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()})}
      +e = {L.fst({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r) : {y2 == y : Rt.Layout}}
      +eb = {L.snd({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r) : {bs == La.Blocks(st, ps) : S.Blocks()}}
      +g = {N.Prog{bs, ns, y, top, tw, ms} : N.Prog}
      piece.of(g, y2, st, ps, j, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, m0, shown, ks, notes, ss, y, eb, Equal.trans(Rt.Layout, y2, y, Tn.layout(), e, layout.of(g, q, S.Cells{m0, shown, notes, ss}, v, mo, p, kk, cl, ck, fa)), few, fi,
        plain(st, ps, named.of(y2, 0n, st, ps, fi), few, c), t, sc, holds.of(own, c, k, es, xs, m, ks, s, No.watches(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, wa)), a,
        Pi.stands(g, Ss.Fix{y2, l2, n2, st, ps}, S.Cells{m0, shown, notes, ss}, j, v, mo, p, kk, cl, ck, q, s, c, k, z, u, m, ks, own, es, xs, ys, w, two, fa, he, of, mr, wa, a, sl))
