# The input of a turn, by a run that keeps a rule
# ===============================================
#
# For Run.run.law of ./lanes_x2_runs.bend. The legs of Rt.run and of Rt.input are those of ../../../../Compiler/Select/proofs/own/begin_walk.bend, here for a rule R that shuts words below the nursery only, and not the bottom frame (Under, Open).
# LEMMA begins: Rt.run comes where the plain run comes (On of ./lanes_run_legs.bend), if the code of Rt.turn does so from each state that the input leaves.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_same.bend as Cs
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Gl
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rg
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_begin.bend as Tb
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/turn_input.bend as Me9
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/own/begin_found.bend as Bf
import ../../../../Compiler/Select/proofs/own/begin_walk.bend as Bw
import ../../../../Compiler/Select/proofs/own/deep.bend as Dd
import ../../../../Compiler/Select/proofs/own/own_turn_begin.bend as TbN
import ../../../../Compiler/Select/proofs/own/own_turn_input.bend as TiN
import ../../../../Compiler/Select/proofs/own/own_turn_spec.bend as TsN
import ../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../Link/proofs/ins_walk.bend as Wk
import ./lanes_run_legs.bend as Rl

def Words() -> Data:
  List<&2, Nt.Wd>

def Forks() -> Data:
  Maybe<&2, List<&2, Nat>>

# the rule: all words but 0 may be loaded (mk), and the words sh are shut
def R(+sh: Ck.Spans(), +fk: Forks(), +mk: Bool) -> Ck.Rule:
  Ck.Rule{0n, Nil{}, Nil{}, sh, fk, mk}

# What the rule lets a run do
# ---------------------------

# the spans sh end before the word st
def Under(sh: Ck.Spans(), +st: Nat) -> Data:
  match sh:
    case Nil{}:
      Unit
    case Con{Ck.Span{+a, +n}, rest}:
      Gc.And(Gc.Le(Nat.add(n, a), st), Under(rest, st))

# the words 2 and 3, of the bottom frame, are not shut
def Open(+sh: Ck.Spans()) -> Data:
  Gc.And({Ck.In(sh, 2n) == False{} : Bool}, {Ck.In(sh, 3n) == False{} : Bool})

def past(+a: Nat, +n: Nat, +x: Nat, +r: Bool, +st: Nat, l: Gc.Le(Nat.add(n, a), st), +up: Gc.Le(st, x), h: {r == False{} : Bool}) -> {((Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) || r) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_lt(x, Nat.add(n, a)), False{}, Os.lt.no(x, Nat.add(n, a), K.le.trans(Nat.add(n, a), st, x, l, up))) : {((Nat.is_le(a, x) && _) || r) == False{} : Bool}
  %Equal.sym(Bool, Nat.is_le(a, x) && False{}, False{}, Os.and.false(Nat.is_le(a, x))) : {(_ || r) == False{} : Bool}
  h

def under.not(sh: Ck.Spans(), +st: Nat, +x: Nat, +up: Gc.Le(st, x), u: Under(sh, st)) -> {Ck.In(sh, x) == False{} : Bool}:
  match sh u:
    case Nil{} _:
      {==}
    case Con{Ck.Span{+a, +n}, +rest} Tuple{l, more}:
      past(a, n, x, Ck.In(rest, x), st, l, up, under.not(rest, st, x, up, more))

def put(+sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +x: Nat, h: {Ck.In(sh, x) == False{} : Bool}) -> {Ck.Put.ok(R(sh, fk, mk), x) == True{} : Bool}:
  %Equal.sym(Bool, Ck.In(sh, x), False{}, h) : {(Nat.is_le(0n, x) && (True{} && Bool.not(_))) == True{} : Bool}
  Os.and.two(Nat.is_le(0n, x), True{}, K.le.of_zero(x), {==})

# two words from a on may be stored
def two(+sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +st: Nat, +a: Nat, +up: Gc.Le(st, a), +u: Under(sh, st)) -> {Ck.Puts.ok(R(sh, fk, mk), a, 2n) == True{} : Bool}:
  Os.and.two(Ck.Put.ok(R(sh, fk, mk), 1n+a), Ck.Put.ok(R(sh, fk, mk), a) && True{}, put(sh, fk, mk, 1n+a, under.not(sh, st, 1n+a, K.le.succ(st, a, up), u)),
    Os.and.two(Ck.Put.ok(R(sh, fk, mk), a), True{}, put(sh, fk, mk, a, under.not(sh, st, a, up, u)), {==}))

def fork(+sh: Ck.Spans(), fk: Forks(), +mk: Bool, +a: Nat) -> {Ck.Fork.ok(R(sh, fk, mk), Me9.Byte.cell(), a) == True{} : Bool}:
  match fk:
    case Some{_}:
      {==}
    case None{}:
      {==}

def past0(mk: Bool, +x: Nat, h: Gc.Le(1n, x)) -> {Ck.Past0(mk, x) == True{} : Bool}:
  match mk:
    case True{}:
      h
    case False{}:
      {==}

def load(+sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +x: Nat, h: Gc.Le(1n, x)) -> {Ck.Ok(R(sh, fk, mk), x) == True{} : Bool}:
  Os.or.l(Nat.is_le(0n, x) && (Ck.Past0(mk, x) && True{}), False{}, Os.and.two(Nat.is_le(0n, x), Ck.Past0(mk, x) && True{}, K.le.of_zero(x), Os.and.two(Ck.Past0(mk, x), True{}, past0(mk, x, h), {==})))

# a byte behind the word 0 is loaded as without the rule
def byte.at(+sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +m: Words(), +pages: Nat, +a: Nat, +i: Nat, +h: Gc.Le(1n, a)) -> {Ck.Mem.byte(R(sh, fk, mk), m, pages, Nt.Place{a, i}) == Nt.Mem.byte(m, pages, Nt.Place{a, i}) : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Ck.Ok(R(sh, fk, mk), a), True{}, load(sh, fk, mk, a, h)) : {Nt.Raw.get(Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pages, Nt.Wd.adr{a}, 0n), None{}), i) == Nt.Mem.byte(m, pages, Nt.Place{a, i}) : Maybe<&2, Nt.Wd>}
  {==}

def byte(k: Nat, +sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +m: Words(), +pages: Nat, +a: Nat, +h: Gc.Le(1n, a)) -> {Ck.Mem.byte(R(sh, fk, mk), m, pages, Nt.Place.of(k, a)) == Nt.Mem.byte(m, pages, Nt.Place.of(k, a)) : Maybe<&2, Nt.Wd>}:
  match k:
    case 0n:
      byte.at(sh, fk, mk, m, pages, a, 0n, h)
    case 1n:
      byte.at(sh, fk, mk, m, pages, a, 1n, h)
    case 2n:
      byte.at(sh, fk, mk, m, pages, a, 2n, h)
    case 3n:
      byte.at(sh, fk, mk, m, pages, a, 3n, h)
    case 4n:
      byte.at(sh, fk, mk, m, pages, a, 4n, h)
    case 5n:
      byte.at(sh, fk, mk, m, pages, a, 5n, h)
    case 6n:
      byte.at(sh, fk, mk, m, pages, a, 6n, h)
    case 7n:
      byte.at(sh, fk, mk, m, pages, a, 7n, h)
    case 8n+(+p):
      byte(p, sh, fk, mk, m, pages, 1n+a, K.le.succ(1n, a, h))

# the new cell of a byte is made as without the rule
def cell(+sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +s: Nt.State, +ws: Words(), +two: {List.length(&2, Nt.Wd, ws) == 2n : Nat}, +h: {Ck.Puts.ok(R(sh, fk, mk), Ck.State.next(s), 2n) == True{} : Bool}) -> {Ck.State.cell(R(sh, fk, mk), s, Me9.Byte.cell(), ws) == Nt.State.cell(s, Me9.Byte.cell(), ws) : Nt.Made}:
  +a = Ck.State.next(s)
  %Equal.sym(Bool, Ck.Cell.ok(R(sh, fk, mk), Me9.Byte.cell(), a, List.length(&2, Nt.Wd, ws)), True{}, Os.and.two(Ck.Fork.ok(R(sh, fk, mk), Me9.Byte.cell(), a), Ck.Puts.ok(R(sh, fk, mk), a, List.length(&2, Nt.Wd, ws)), fork(sh, fk, mk, a),
    (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), 2n, two) : {Ck.Puts.ok(R(sh, fk, mk), a, _) == True{} : Bool}; h))) : {Bool.pick(Nt.Made, _, Nt.State.cell(s, Me9.Byte.cell(), ws), Nt.Made.wrong{}) == Nt.State.cell(s, Me9.Byte.cell(), ws) : Nt.Made}
  {==}

# The legs
# --------

def res.state(+w: Maybe<&2, Nt.State>, +t: Nt.State, -f: Nt.State -> Nt.Res, e: {w == Some{t} : Maybe<&2, Nt.State>}) -> {Nt.Res.state(w, f) == f(t) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.State>, w, Some{t}, e) : {Nt.Res.state(_, f) == f(t) : Nt.Res}
  {==}

# the word i of the bottom frame gets w
def store(+sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +p: Nat, +i: Nat, +w: Nt.Wd, +c: Nt.Ins, +ls: Words(), +m: Words(), +gs: Words(), +pg: Nat, +mx: Nat, +ak: List<&2, Bool>, +fs: P.Fs(), +t: Nt.State, +o: {Ck.In(sh, Nat.add(i, Rt.Bottom.frame())) == False{} : Bool},
  +e: {Nt.State.store(Nt.State{m, gs, pg, mx, ak}, Nat.add(i, Rt.Bottom.frame()), w) == Some{t} : Maybe<&2, Nt.State>}) ->
  {Cs.Run(R(sh, fk, mk), 1n+p, Nt.Ins.store{Rt.A(Rt.Bottom.frame()), i, Rt.W(w), c}, ls, Nt.State{m, gs, pg, mx, ak}, fs) == Cs.Run(R(sh, fk, mk), 1n+p, c, ls, t, fs) : Nt.Res}:
  +b = Nat.add(i, Rt.Bottom.frame())
  +s = {Nt.State{m, gs, pg, mx, ak} : Nt.State}
  res.state(Ck.State.store(R(sh, fk, mk), s, b, w), t, s2 => Cs.Run(R(sh, fk, mk), 1n+p, c, ls, s2, fs),
    (%Equal.sym(Bool, Ck.Put.ok(R(sh, fk, mk), b), True{}, put(sh, fk, mk, b, o)) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(s, b, w), None{}) == Some{t} : Maybe<&2, Nt.State>}; e))

def start.leg(+own9: Dd.Deep(), +sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +o2: {Ck.In(sh, 2n) == False{} : Bool}, +o3: {Ck.In(sh, 3n) == False{} : Bool}, +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: P.Fs(), +q: Gc.Lim, +max: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(Dd.own(own9), y, q, max, r, g, new, old), +a: Nat, +n: Nat) ->
  {Cs.Run(R(sh, fk, mk), 1n+p, Tb.Run.code(), Tb.Run.locals(a, n), Ow.state(Dd.own(own9), m, r, g), fs) == Leg.jump(p, Nt.Fn.rt{Rt.Rt.input()}, Bw.Args(a, n, Nt.Wd.ctor{Pg.Program.name.nil()}), Ow.state(Dd.own(own9), Tb.Bottom.put(m), r, g)) : Nt.Res}:
  +o = R(sh, fk, mk)
  +ls = Tb.Run.locals(a, n)
  +hdr = {Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}
  +end = Ow.Top(g)
  +four = TbN.ends.past(own9, y, fine, q, max, r, g, new, old, live)
  +s = Ow.state(Dd.own(own9), m, r, g)
  +m1 = Nt.Mem.put([hdr], m, 2n)
  +s1 = Ow.state(Dd.own(own9), m1, r, g)
  +s2 = Ow.state(Dd.own(own9), Tb.Bottom.put(m), r, g)
  +e = Leg.jump(p, Nt.Fn.rt{Rt.Rt.input()}, Bw.Args(a, n, Nt.Wd.ctor{Pg.Program.name.nil()}), s2)
  Equal.trans(Nt.Res, Cs.Run(o, 1n+p, Tb.Run.code(), ls, s, fs), Cs.Run(o, 1n+p, Tb.Run.next(), ls, s1, fs), e,
    store(sh, fk, mk, p, 0n, hdr, Tb.Run.next(), ls, m, Ow.regs(Dd.own(own9), r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g), fs, s1, o2, Ow.store(Dd.own(own9), y, q, max, m, r, g, new, old, live, 2n, hdr, K.le.lt(2n, end, K.le.trans(3n, 4n, end, {==}, four)), {==})),
    Equal.trans(Nt.Res, Cs.Run(o, 1n+p, Tb.Run.next(), ls, s1, fs), Cs.Run(o, 1n+p, Tb.Run.call(), ls, s2, fs), e,
      store(sh, fk, mk, p, 1n, Nt.Wd.none{}, Tb.Run.call(), ls, m1, Ow.regs(Dd.own(own9), r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g), fs, s2, o3, Ow.store(Dd.own(own9), y, q, max, m1, r, g, new, old, live, 3n, Nt.Wd.none{}, K.le.lt(3n, end, four), {==})), {==}))

def last.leg(+own9: Dd.Deep(), +sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +p: Nat, +fs: P.Fs(), +a: Nat, +w: Nt.Wd, +m: Words(), +r: Gc.Regs, +g: Hp.Eng) ->
  {Cs.Run(R(sh, fk, mk), 1n+p, Me9.Input.code(), Bw.Args(a, 0n, w), Ow.state(Dd.own(own9), m, r, g), fs) == Leg.jump(p, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ow.state(Dd.own(own9), m, r, g)) : Nt.Res}:
  {==}

def res.word(+x: Maybe<&2, Nt.Wd>, +w: Nt.Wd, -f: Nt.Wd -> Nt.Res, e: {x == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Res.word(x, f) == f(w) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{w}, e) : {Nt.Res.word(_, f) == f(w) : Nt.Res}
  {==}

def res.cell(+x: Maybe<&2, Words()>, +ws: Words(), -made: Words() -> Nt.Made, +w: Nt.Wd, +t: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, e: {x == Some{ws} : Maybe<&2, Words()>}, h: {made(ws) == Nt.Made{w, t} : Nt.Made}) ->
  {Nt.Res.words(x, ws => Nt.Res.made(made(ws), f)) == f(w)(t) : Nt.Res}:
  %Equal.sym(Maybe<&2, Words()>, x, Some{ws}, e) : {Nt.Res.words(_, ws => Nt.Res.made(made(ws), f)) == f(w)(t) : Nt.Res}
  %Equal.sym(Nt.Made, made(ws), Nt.Made{w, t}, h) : {Nt.Res.made(_, f) == f(w)(t) : Nt.Res}
  {==}

# the number of bytes goes down
def less(+sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +p: Nat, +fs: P.Fs(), +a: Nat, +k: Nat, +w: Nt.Wd, +m: Words(), +gs: Words(), +pg: Nat, +mx: Nat, +ak: List<&2, Bool>, +fits: {Nt.Nat.fits(k) == True{} : Bool}) ->
  {Cs.Run(R(sh, fk, mk), 1n+p, Me9.Input.code(), Bw.Args(a, 1n+k, w), Nt.State{m, gs, pg, mx, ak}, fs) == Cs.Run(R(sh, fk, mk), 1n+p, Me9.Input.cell(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}], Nt.State{m, gs, pg, mx, ak}, fs) : Nt.Res}:
  res.word(Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+k}, Nt.Wd.num{1n}), Nt.Wd.num{k}, v => Cs.Run(R(sh, fk, mk), 1n+p, Me9.Input.cell(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, v], Nt.State{m, gs, pg, mx, ak}, fs), Me9.one.less(k, fits))

def more(+sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +p: Nat, +fs: P.Fs(), +a: Nat, +k: Nat, +x: Word(8n), +w: Nt.Wd, +m: Words(), +gs: Words(), +pg: Nat, +mx: Nat, +ak: List<&2, Bool>, +w2: Nt.Wd, +s2: Nt.State,
  +one: {Ck.Mem.byte(R(sh, fk, mk), m, pg, Nt.Place.of(k, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, +made: {Ck.State.cell(R(sh, fk, mk), Nt.State{m, gs, pg, mx, ak}, Me9.Byte.cell(), Me9.Byte.wds(x, w)) == Nt.Made{w2, s2} : Nt.Made}) ->
  {Cs.Run(R(sh, fk, mk), 1n+p, Me9.Input.cell(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}], Nt.State{m, gs, pg, mx, ak}, fs) == Cs.Run(R(sh, fk, mk), 1n+p, Me9.Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2], s2, fs) : Nt.Res}:
  +o = R(sh, fk, mk)
  +s = {Nt.State{m, gs, pg, mx, ak} : Nt.State}
  +ls1 = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}] : Words()}
  res.cell(Ck.State.exps(o, s, Me9.Input.exps(), ls1), Me9.Byte.wds(x, w), ws => Ck.State.cell(o, s, Me9.Byte.cell(), ws), w2, s2, v => s3 => Cs.Run(o, 1n+p, Me9.Input.again(), Nt.Wds.snoc(ls1, v), s3, fs),
    (%Equal.sym(Maybe<&2, Nt.Wd>, Ck.Mem.byte(o, m, pg, Nt.Place.of(k, a)), Some{Nt.Wd.word{8n, x}}, one) : {Nt.Wds.cons(_, Some{[w]}) == Some{Me9.Byte.wds(x, w)} : Maybe<&2, Words()>}; {==}), made)

# the last jump of Rt.input, in any state
def again(+o: Ck.Rule, +p: Nat, +a: Nat, +k: Nat, +w: Nt.Wd, +w2: Nt.Wd, s2: Nt.State, +fs: P.Fs()) ->
  {Cs.Run(o, 1n+p, Me9.Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2], s2, fs) == Leg.jump(p, Nt.Fn.rt{Rt.Rt.input()}, Bw.Args(a, k, w2), s2) : Nt.Res}:
  match s2:
    case Nt.State{_, _, _, _, _}:
      {==}

# one byte more
def round.at(+sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +p: Nat, +fs: P.Fs(), +a: Nat, +k: Nat, +x: Word(8n), +w: Nt.Wd, +m: Words(), +gs: Words(), +pg: Nat, +mx: Nat, +ak: List<&2, Bool>, +w2: Nt.Wd, +s2: Nt.State, +fits: {Nt.Nat.fits(k) == True{} : Bool},
  +byte: {Ck.Mem.byte(R(sh, fk, mk), m, pg, Nt.Place.of(k, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, +made: {Ck.State.cell(R(sh, fk, mk), Nt.State{m, gs, pg, mx, ak}, Me9.Byte.cell(), Me9.Byte.wds(x, w)) == Nt.Made{w2, s2} : Nt.Made}) ->
  {Cs.Run(R(sh, fk, mk), 1n+p, Me9.Input.code(), Bw.Args(a, 1n+k, w), Nt.State{m, gs, pg, mx, ak}, fs) == Leg.jump(p, Nt.Fn.rt{Rt.Rt.input()}, Bw.Args(a, k, w2), s2) : Nt.Res}:
  +o = R(sh, fk, mk)
  +s = {Nt.State{m, gs, pg, mx, ak} : Nt.State}
  +ls = Bw.Args(a, 1n+k, w)
  +ls1 = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}] : Words()}
  +ls2 = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2] : Words()}
  +e = Leg.jump(p, Nt.Fn.rt{Rt.Rt.input()}, Bw.Args(a, k, w2), s2)
  Equal.trans(Nt.Res, Cs.Run(o, 1n+p, Me9.Input.code(), ls, s, fs), Cs.Run(o, 1n+p, Me9.Input.cell(), ls1, s, fs), e, less(sh, fk, mk, p, fs, a, k, w, m, gs, pg, mx, ak, fits),
    Equal.trans(Nt.Res, Cs.Run(o, 1n+p, Me9.Input.cell(), ls1, s, fs), Cs.Run(o, 1n+p, Me9.Input.again(), ls2, s2, fs), e, more(sh, fk, mk, p, fs, a, k, x, w, m, gs, pg, mx, ak, w2, s2, byte, made), again(o, p, a, k, w, w2, s2, fs)))

# Where the nursery begins
# ------------------------

# the lane o begins at st
def Begins(o: Ow.Own, +st: Nat) -> Data:
  match o:
    case Ow.Own.all{}:
      Empty
    case Ow.Own.lane{+p, _, _, _, _, _, _, _, _, _}:
      {Lm.Start(p) == st : Nat}

# the next cell is not before it
def high(o: Ow.Own, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +st: Nat, live: Ow.Live(o, y, lq, max, r, g, new, old), b: Begins(o, st), +n: Nat, +room: Gc.Le(Nat.add(n, Gc.Regs.hp(r)), Hp.Regs.most(y, r))) -> Gc.Le(st, Gc.Regs.hp(r)):
  match o live b:
    case Ow.Own.all{} _ b:
      Empty.absurd(Gc.Le(st, Gc.Regs.hp(r)), b)
    case Ow.Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{f, Tuple{Tuple{Tuple{ak, Tuple{le, _}}, _}, Tuple{Tuple{at, _}, _}}} b:
      %b : Gc.Le(_, Gc.Regs.hp(r))
      Gl.fst(Gc.Le(Lm.Start(p), Gc.Regs.hp(r)), Gc.And(Hp.Spots.apart(ts, Gc.Regs.hp(r), n), Hp.Spots.apart(ks, Gc.Regs.hp(r), n)), Os.lane.free(y, p, ks, ts, ens, r, new, old, (f, (ak, (at, le))), n, room))

# The loop
# --------

def no(mk: Bool) -> {(mk && False{}) == False{} : Bool}:
  Os.and.false(mk)

# there is room for one cell
def ready.two(+own9: Dd.Deep(), +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +k: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  ready: TiN.Ready(own9, y, lq, max, fl, ak, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old})) -> Gc.Le(Nat.add(2n, Gc.Regs.hp(r)), Hp.Regs.most(y, r)):
  (_, (_, (_, (_, (_, (_, (room, _))))))) = ready
  Sh.cell.most(y, r, 2n, Sh.room.sum(r, 2n, Nat.add(k, k), Me9.room.two(r, k, room)))

# one leg of Rt.input that takes the byte x
def round.leg(+own9: Dd.Deep(), +sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: P.Fs(), +lq: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +rest: List<&2, Word(8n)>, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +one: Gc.Le(1n, a), +st: Nat, +b: Begins(Dd.own(own9), st), +u: Under(sh, st),
  +ready: TiN.Ready(own9, y, lq, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old})) ->
  {Cs.Run(R(sh, fk, mk), 1n+p, Me9.Input.code(), Bw.Args(a, 1n+By.len(rest), w), Ow.state(Dd.own(own9), m, r, g), fs) ==
    Leg.jump(p, Nt.Fn.rt{Rt.Rt.input()}, Bw.Args(a, By.len(rest), Me9.Byte.word(x, w, r)), SsQ.Here.state(Dd.own(own9), ShQ.Here.made(Dd.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w)))) : Nt.Res}:
  +bs = By.Back(Con{x, rest}, xs)
  +k = By.len(rest)
  +end = Ow.Top(g)
  +o = R(sh, fk, mk)
  +s = Ow.state(Dd.own(own9), m, r, g)
  +t = SsQ.Here.state(Dd.own(own9), ShQ.Here.made(Dd.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w)))
  +ws = Me9.Byte.wds(x, w)
  +live = TiN.ready.live(own9, y, lq, max, fl, ak, z, bs, a, 1n+k, xs, w, m, r, g, new, old, ready)
  +pg = Ow.pages(g)
  +bd = TiN.bounds(own9, y, fine, lq, max, fl, ak, z, bs, a, k, xs, w, m, r, g, new, old, ready)
  +up = high(Dd.own(own9), y, lq, max, r, g, new, old, st, live, b, 2n, ready.two(own9, y, lq, max, fl, ak, z, bs, a, k, xs, w, m, r, g, new, old, ready))
  round.at(sh, fk, mk, p, fs, a, k, x, w, m, Ow.regs(Dd.own(own9), r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g), Me9.Byte.word(x, w, r), t,
    Ft.below(k, end, Ow.cap.of(g, end, Ow.engine(Dd.own(own9), y, lq, max, r, g, new, old, live), pg), Gl.fst(Gc.Le(k, end), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), bd)),
    Equal.trans(Maybe<&2, Nt.Wd>, Ck.Mem.byte(o, m, Hp.Eng.pages(g), Nt.Place.of(k, a)), Nt.Mem.byte(m, Hp.Eng.pages(g), Nt.Place.of(k, a)), Some{Nt.Wd.word{8n, x}}, byte(k, sh, fk, mk, m, Hp.Eng.pages(g), a, one),
      By.byte.at(k, bs, x, m, Hp.Eng.pages(g), end, a, pg, Gl.snd(Gc.Le(k, end), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), bd), By.back.next(rest, x, xs), TiN.ready.words(own9, y, lq, max, fl, ak, z, bs, a, 1n+k, xs, w, m, r, g, new, old, ready))),
    Equal.trans(Nt.Made, Ck.State.cell(o, s, Me9.Byte.cell(), ws), Nt.State.cell(s, Me9.Byte.cell(), ws), Nt.Made{Me9.Byte.word(x, w, r), t},
      cell(sh, fk, mk, s, ws, {==}, (%Equal.sym(Nat, Ck.State.next(s), Gc.Regs.hp(r), Os.next.hp(Dd.own(own9), m, r, g)) : {Ck.Puts.ok(o, _, 2n) == True{} : Bool}; two(sh, fk, mk, st, Gc.Regs.hp(r), up, u))),
      TiN.made.state(own9, y, x, xs, w, lq, max, m, r, g, new, old, TiN.byte.made(own9, y, fine, lq, max, fl, ak, z, bs, a, k, x, xs, w, m, r, g, new, old, ready))))

# the code of Rt.turn comes where the plain run comes, from each state that the input i leaves
def End(+aim: Wk.Aim, +own9: Dd.Deep(), +sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +y: Rt.Layout, +fs: P.Fs(), +lq: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +i: List<&2, Word(8n)>) -> Type:
  @+w: Nt.Wd -> @+h: Ss.Here -> TsN.Begun(own9, y, lq, max, fl, ak, z, i, h, w) -> Rl.On(aim, R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], SsQ.Here.state(Dd.own(own9), h))

def loop(+own9: Dd.Deep(), +sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +aim: Wk.Aim, rs: List<&2, Word(8n)>, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: P.Fs(), +linked: Bf.Has(fs), +lq: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, h: Ss.Here, +one: Gc.Le(1n, a), +st: Nat, +b: Begins(Dd.own(own9), st), +u: Under(sh, st),
  +ready: TiN.Ready(own9, y, lq, max, fl, ak, z, By.Back(rs, xs), a, By.len(rs), xs, w, h), end: End(aim, own9, sh, fk, mk, y, fs, lq, max, fl, ak, z, By.Back(rs, xs))) -> Rl.On(aim, R(sh, fk, mk), fs, 2n+By.len(rs), Me9.Input.code(), Bw.Args(a, By.len(rs), w), SsQ.Here.state(Dd.own(own9), h)):
  match rs h:
    case Nil{} Ss.Here{+m, +r, +g, +new, +old}:
      +s = Ow.state(Dd.own(own9), m, r, g)
      Rl.jump(aim, R(sh, fk, mk), fs, 1n, Me9.Input.code(), Bw.Args(a, 0n, w), s, Nt.Fn.rt{Rt.Rt.turn()}, [w], s, Ts.Turn.code(), no(mk), Bw.code(fs, Rt.Rt.turn(), 1n, Ts.Turn.code(), Bf.turn(fs, linked), 1n, {==}),
        last.leg(own9, Nil{}, None{}, False{}, 1n, fs, a, w, m, r, g), last.leg(own9, sh, fk, mk, 1n, fs, a, w, m, r, g),
        end(w)(Ss.Here{m, r, g, new, old})(TiN.last.begun(own9, y, lq, max, fl, ak, z, a, xs, w, m, r, g, new, old, TiN.ready.as(own9, y, lq, max, fl, ak, z, By.Back(Nil{}, xs), xs, a, By.len(Nil{}), 0n, xs, w, Ss.Here{m, r, g, new, old}, {==}, {==}, ready))))
    case Con{+x, +rest} Ss.Here{+m, +r, +g, +new, +old}:
      +k = By.len(rest)
      +w2 = Me9.Byte.word(x, w, r)
      +bs = By.Back(Con{x, rest}, xs)
      +h2 = ShQ.Here.made(Dd.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))
      +rd = {TiN.ready.as(own9, y, lq, max, fl, ak, z, bs, bs, a, By.len(Con{x, rest}), 1n+k, xs, w, Ss.Here{m, r, g, new, old}, {==}, {==}, ready) : TiN.Ready(own9, y, lq, max, fl, ak, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old})}
      Rl.jump(aim, R(sh, fk, mk), fs, 2n+k, Me9.Input.code(), Bw.Args(a, 1n+k, w), Ow.state(Dd.own(own9), m, r, g), Nt.Fn.rt{Rt.Rt.input()}, Bw.Args(a, k, w2), SsQ.Here.state(Dd.own(own9), h2), Me9.Input.code(), no(mk), Bw.code(fs, Rt.Rt.input(), 3n, Me9.Input.code(), Bf.input(fs, linked), 3n, {==}),
        round.leg(own9, Nil{}, None{}, False{}, 2n+k, y, fine, fs, lq, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, one, st, b, Unit{}, rd), round.leg(own9, sh, fk, mk, 2n+k, y, fine, fs, lq, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, one, st, b, u, rd),
        loop(own9, sh, fk, mk, aim, rest, y, fine, fs, linked, lq, max, fl, ak, z, a, Con{x, xs}, w2, h2, one, st, b, u,
          TiN.ready.back(own9, y, lq, max, fl, ak, z, a, k, x, rest, xs, Con{x, xs}, w2, h2, TiN.round.of(own9, y, lq, max, fl, ak, z, bs, a, k, x, xs, w, m, r, g, new, old, rd, Ow.low.of(Dd.own(own9), y, fine, lq, max, r, g, new, old, TiN.ready.live(own9, y, lq, max, fl, ak, z, bs, a, 1n+k, xs, w, m, r, g, new, old, rd)), TiN.byte.made(own9, y, fine, lq, max, fl, ak, z, bs, a, k, x, xs, w, m, r, g, new, old, rd))), end))

def loop.all(+own9: Dd.Deep(), +sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +aim: Wk.Aim, +i: List<&2, Word(8n)>, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: P.Fs(), +linked: Bf.Has(fs), +lq: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +w: Nt.Wd, +h: Ss.Here, +one: Gc.Le(1n, a), +st: Nat, +b: Begins(Dd.own(own9), st), +u: Under(sh, st),
  ready: TiN.Ready(own9, y, lq, max, fl, ak, z, i, a, By.len(i), Nil{}, w, h), end: End(aim, own9, sh, fk, mk, y, fs, lq, max, fl, ak, z, i)) -> Rl.On(aim, R(sh, fk, mk), fs, 2n+By.len(i), Me9.Input.code(), Bw.Args(a, By.len(i), w), SsQ.Here.state(Dd.own(own9), h)):
  +rs = By.Back(i, Nil{})
  +e = By.back.twice(i)
  +l = Equal.trans(Nat, By.len(rs), Nat.add(By.len(i), 0n), By.len(i), By.back.len(i, Nil{}), K.add.zero(By.len(i)))
  +r0 = {(%Equal.sym(Nat, By.len(rs), By.len(i), l) : TiN.Ready(own9, y, lq, max, fl, ak, z, i, a, _, Nil{}, w, h); ready) : TiN.Ready(own9, y, lq, max, fl, ak, z, i, a, By.len(rs), Nil{}, w, h)}
  +r1 = {(%Equal.sym(List<&2, Word(8n)>, By.Back(rs, Nil{}), i, e) : TiN.Ready(own9, y, lq, max, fl, ak, z, _, a, By.len(rs), Nil{}, w, h); r0) : TiN.Ready(own9, y, lq, max, fl, ak, z, By.Back(rs, Nil{}), a, By.len(rs), Nil{}, w, h)}
  %l : Rl.On(aim, R(sh, fk, mk), fs, 2n+_, Me9.Input.code(), Bw.Args(a, _, w), SsQ.Here.state(Dd.own(own9), h))
  loop(own9, sh, fk, mk, aim, rs, y, fine, fs, linked, lq, max, fl, ak, z, a, Nil{}, w, h, one, st, b, u, r1, (%Equal.sym(List<&2, Word(8n)>, By.Back(rs, Nil{}), i, e) : End(aim, own9, sh, fk, mk, y, fs, lq, max, fl, ak, z, _); end))

# LEMMA
def begins(+own9: Dd.Deep(), +sh: Ck.Spans(), +fk: Forks(), +mk: Bool, +o2: {Ck.In(sh, 2n) == False{} : Bool}, +o3: {Ck.In(sh, 3n) == False{} : Bool}, +st: Nat, +b: Begins(Dd.own(own9), st), +u: Under(sh, st), +aim: Wk.Aim, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: P.Fs(), +linked: Bf.Has(fs), +lq: Gc.Lim, +max: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +z: Gc.Tree, +i: List<&2, Word(8n)>, +a: Nat, +ws: Words(), +fl: Nt.Wd, +fe: Bf.Since(Dd.own(own9), m, fl),
  input: Dd.Input.is(Dd.own(own9), y, lq, max, z, i, a, Hp.Turned.goes{ws, m, r, g, new, old}), +free: Ss.T(Ts.Tree.is_free(z)), end: End(aim, own9, sh, fk, mk, y, fs, lq, max, fl, Hp.Eng.oks(g), z, i)) ->
  Rl.On(aim, R(sh, fk, mk), fs, 3n+By.len(i), Tb.Run.code(), Tb.Run.locals(a, By.len(i)), Ow.state(Dd.own(own9), m, r, g)):
  (+live, (hz, (_, (words, (room, (low, (_, +four))))))) = input
  +n = By.len(i)
  +nil = {Nt.Wd.ctor{Pg.Program.name.nil()} : Nt.Wd}
  Rl.jump(aim, R(sh, fk, mk), fs, 2n+n, Tb.Run.code(), Tb.Run.locals(a, n), Ow.state(Dd.own(own9), m, r, g), Nt.Fn.rt{Rt.Rt.input()}, Bw.Args(a, n, nil), Ow.state(Dd.own(own9), Tb.Bottom.put(m), r, g), Me9.Input.code(), no(mk), Bw.code(fs, Rt.Rt.input(), 3n, Me9.Input.code(), Bf.input(fs, linked), 3n, {==}),
    start.leg(own9, Nil{}, None{}, False{}, {==}, {==}, 2n+n, y, fine, fs, lq, max, m, r, g, new, old, live, a, n), start.leg(own9, sh, fk, mk, o2, o3, 2n+n, y, fine, fs, lq, max, m, r, g, new, old, live, a, n),
    loop.all(own9, sh, fk, mk, aim, i, y, fine, fs, linked, lq, max, fl, Hp.Eng.oks(g), z, a, nil, Ss.Here{Tb.Bottom.put(m), r, g, new, old}, K.le.trans(1n, 4n, a, {==}, four), st, b, u, TbN.start.ready(own9, y, fine, lq, max, m, r, g, new, old, fl, fe, z, i, a, live, hz, words, room, low, four, free), end))
