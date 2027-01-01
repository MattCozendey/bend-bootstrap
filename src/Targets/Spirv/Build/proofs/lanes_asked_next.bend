# What is asked of a run is asked of it behind a jump too
# ======================================================
#
# For ./lanes_follows_law.bend. Run.asked of ../../Link/proofs/asked.bend goes along the run of a function into the next one. LEMMA next: where the run of a function goes on with the function g (by ../../../../Compiler/Native/proofs/tagged_hop.bend), what is asked there is what was asked from the start. It speaks of Native alone.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../Link/proofs/asked.bend as Ad
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_walk.bend as Wkq
import ../../Machine/proofs/host/more.bend as Mo

def On.fun(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State) -> Bool:
  Ad.On.code(Wkq.Code(nr, f, ws, fs), b => Ad.Here(j, p) || Ad.Run.asked(ak, nr, p, b, j, ws, s, fs))

# v says the function: it is there alone, or behind the word that a goto went by
def On.pair(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), +p: Nat, vs: P.Wds(), +ws: P.Wds(), +s: Nt.State) -> Bool:
  match vs:
    case Con{_, Con{Nt.Wd.fun{+f}, Nil{}}}:
      On.fun(ak, nr, j, fs, p, f, ws, s)
    case _:
      True{}

def On.hop(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), +p: Nat, v: Nt.Wd, +ws: P.Wds(), +s: Nt.State) -> Bool:
  match v:
    case Nt.Wd.fun{+f}:
      On.fun(ak, nr, j, fs, p, f, ws, s)
    case Nt.Wd.flat{vs, 0n}:
      On.pair(ak, nr, j, fs, p, vs, ws, s)
    case _:
      True{}

def On.at(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), n: Nat, ws: P.Wds(), +s: Nt.State) -> Bool:
  match n ws:
    case 1n+(+p) Con{v, +us}:
      On.hop(ak, nr, j, fs, p, v, us, s)
    case _ _:
      True{}

# what is asked behind the run r
def Left(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{ws, n}, +s}:
      On.at(ak, nr, j, fs, n, ws, s)
    case _:
      True{}

def Fine(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), r: Nt.Res, q: Bool) -> Type:
  {q == True{} : Bool} -> {Left(ak, nr, j, fs, r) == True{} : Bool}

def word(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -q: Nt.Wd -> Bool, next: @+x: Nt.Wd -> Fine(ak, nr, j, fs, f(x), q(x))) -> Fine(ak, nr, j, fs, Nt.Res.word(w, f), Ad.On.word(w, q)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => {==}

def words(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), w: Maybe<&2, P.Wds()>, -f: P.Wds() -> Nt.Res, -q: P.Wds() -> Bool, next: @+x: P.Wds() -> Fine(ak, nr, j, fs, f(x), q(x))) -> Fine(ak, nr, j, fs, Nt.Res.words(w, f), Ad.On.words(w, q)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => {==}

def adr(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -q: Nat -> Bool, next: @+x: Nat -> Fine(ak, nr, j, fs, f(x), q(x))) -> Fine(ak, nr, j, fs, Nt.Res.adr(w, f), Ad.On.adr(w, q)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => {==}

def place(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -q: Nt.Place -> Bool, next: @+x: Nt.Place -> Fine(ak, nr, j, fs, f(x), q(x))) -> Fine(ak, nr, j, fs, Nt.Res.place(w, f), Ad.On.place(w, q)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => {==}

def state(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -q: Nt.State -> Bool, next: @+x: Nt.State -> Fine(ak, nr, j, fs, f(x), q(x))) -> Fine(ak, nr, j, fs, Nt.Res.state(w, f), Ad.On.state(w, q)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => {==}

def code(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -q: Nt.Ins -> Bool, next: @+x: Nt.Ins -> Fine(ak, nr, j, fs, f(x), q(x))) -> Fine(ak, nr, j, fs, Nt.Res.code(w, f), Ad.On.code(w, q)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => {==}

def made(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -q: Nt.Wd -> Nt.State -> Bool, next: @+w: Nt.Wd -> @+s: Nt.State -> Fine(ak, nr, j, fs, f(w)(s), q(w)(s))) -> Fine(ak, nr, j, fs, Nt.Res.made(r, f), Ad.On.made(r, q)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      h => {==}

def then(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -q: Nt.Wd -> Nt.State -> Bool, next: @+w: Nt.Wd -> @+s: Nt.State -> Fine(ak, nr, j, fs, f(w)(s), q(w)(s))) -> Fine(ak, nr, j, fs, Nt.Res.then(r, f), Ad.On.then(r, q)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      h => {==}
    case Nt.Res.more{}:
      h => {==}
    case Nt.Res.wrong{}:
      h => {==}

def need.if(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -v: Bool, next: Fine(ak, nr, j, fs, f(w)(s), v)) -> Fine(ak, nr, j, fs, Ho.need.if(b, w, s, f), Ad.On.some(b, v)):
  match b:
    case Some{True{}}:
      h => {==}
    case Some{False{}}:
      next
    case None{}:
      h => {==}

def need(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -q: Nt.Wd -> Nt.State -> Bool, next: @+w: Nt.Wd -> @+s: Nt.State -> Fine(ak, nr, j, fs, f(w)(s), q(w)(s))) -> Fine(ak, nr, j, fs, Ho.need(r, f), Ad.On.need(r, q)):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(ak, nr, j, fs, Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, q(w)(s), next(w)(s))
    case Nt.Res.trap{}:
      h => {==}
    case Nt.Res.more{}:
      h => {==}
    case Nt.Res.wrong{}:
      h => {==}

def if(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -e: Unit -> Nt.Res, -q: Unit -> Bool, -r: Unit -> Bool, yes: Fine(ak, nr, j, fs, f(Unit{}), q(Unit{})), no: Fine(ak, nr, j, fs, e(Unit{}), r(Unit{}))) -> Fine(ak, nr, j, fs, Nt.Res.if(b, f, e), Ad.On.test(b, q, r)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      h => {==}

def fix(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -e: Unit -> Nt.Res, -q: Nt.Wd -> Bool, -r: Unit -> Bool, yes: @+x: Nt.Wd -> Fine(ak, nr, j, fs, f(x), q(x)), no: Fine(ak, nr, j, fs, e(Unit{}), r(Unit{}))) -> Fine(ak, nr, j, fs, Nt.Res.fix(b, w, f, e), Ad.On.test(b, u => Ad.On.word(w, q), r)):
  match b:
    case Some{True{}}:
      word(ak, nr, j, fs, w, f, q, yes)
    case Some{False{}}:
      no
    case None{}:
      h => {==}

def num(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -q: Nat -> Bool, next: @+x: Nat -> Fine(ak, nr, j, fs, f(x), q(x))) -> Fine(ak, nr, j, fs, Nt.Res.num(w, f), Ad.On.num(w, q)):
  match w:
    case Some{Nt.Wd.num{+x}}:
      next(x)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      h => {==}
    case Some{Nt.Wd.ctor{_}}:
      h => {==}
    case Some{Nt.Wd.odd{_}}:
      h => {==}
    case Some{Nt.Wd.lab{_}}:
      h => {==}
    case Some{Nt.Wd.rfl{}}:
      h => {==}
    case Some{Nt.Wd.opq{}}:
      h => {==}
    case Some{Nt.Wd.nil{}}:
      h => {==}
    case Some{Nt.Wd.nat{_}}:
      h => {==}
    case Some{Nt.Wd.word{_, _}}:
      h => {==}
    case Some{Nt.Wd.u32{_}}:
      h => {==}
    case Some{Nt.Wd.fun{_}}:
      h => {==}
    case Some{Nt.Wd.exp{_}}:
      h => {==}
    case Some{Nt.Wd.none{}}:
      h => {==}
    case Some{Nt.Wd.hdr{_, _}}:
      h => {==}
    case Some{Nt.Wd.fwd{_}}:
      h => {==}
    case Some{Nt.Wd.adr{_}}:
      h => {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      h => {==}
    case Some{Nt.Wd.flat{_, _}}:
      h => {==}
    case Some{Nt.Wd.slot{_, _}}:
      h => {==}
    case Some{Nt.Wd.raw{_}}:
      h => {==}
    case None{}:
      h => {==}

def byte.n(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -q: Word(8n) -> Bool, next: @+x: Word(8n) -> Fine(ak, nr, j, fs, f(x), q(x))) -> Fine(ak, nr, j, fs, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), Ad.On.byte(Some{Nt.Wd.word{n, b}}, q)):
  match n b:
    case 0n _:
      h => {==}
    case 1n _:
      h => {==}
    case 2n _:
      h => {==}
    case 3n _:
      h => {==}
    case 4n _:
      h => {==}
    case 5n _:
      h => {==}
    case 6n _:
      h => {==}
    case 7n _:
      h => {==}
    case 8n +b0:
      next(b0)
    case 9n+_ _:
      h => {==}

def byte(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -q: Word(8n) -> Bool, next: @+x: Word(8n) -> Fine(ak, nr, j, fs, f(x), q(x))) -> Fine(ak, nr, j, fs, Nt.Res.byte(w, f), Ad.On.byte(w, q)):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      byte.n(ak, nr, j, fs, n, b, f, q, next)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      h => {==}
    case Some{Nt.Wd.ctor{_}}:
      h => {==}
    case Some{Nt.Wd.odd{_}}:
      h => {==}
    case Some{Nt.Wd.lab{_}}:
      h => {==}
    case Some{Nt.Wd.rfl{}}:
      h => {==}
    case Some{Nt.Wd.opq{}}:
      h => {==}
    case Some{Nt.Wd.nil{}}:
      h => {==}
    case Some{Nt.Wd.nat{_}}:
      h => {==}
    case Some{Nt.Wd.u32{_}}:
      h => {==}
    case Some{Nt.Wd.fun{_}}:
      h => {==}
    case Some{Nt.Wd.exp{_}}:
      h => {==}
    case Some{Nt.Wd.none{}}:
      h => {==}
    case Some{Nt.Wd.hdr{_, _}}:
      h => {==}
    case Some{Nt.Wd.fwd{_}}:
      h => {==}
    case Some{Nt.Wd.adr{_}}:
      h => {==}
    case Some{Nt.Wd.num{_}}:
      h => {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      h => {==}
    case Some{Nt.Wd.flat{_, _}}:
      h => {==}
    case Some{Nt.Wd.slot{_, _}}:
      h => {==}
    case Some{Nt.Wd.raw{_}}:
      h => {==}
    case None{}:
      h => {==}

# only the second of two facts is for the rest
def second(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), -r: Nt.Res, +a: Bool, -b: Bool, next: Fine(ak, nr, j, fs, r, b)) -> Fine(ak, nr, j, fs, r, a && b):
  h => next(K.and.r(a, b, h))

# The jumps
# ---------

def push(h: Bool, +c: Maybe<&2, Nt.Ins>, -r: Nt.Ins -> Bool, e: {(h || Ad.On.code(c, r)) == True{} : Bool}) -> {Ad.On.code(c, b => h || r(b)) == True{} : Bool}:
  match h c:
    case True{} Some{_}:
      {==}
    case True{} None{}:
      {==}
    case False{} Some{_}:
      e
    case False{} None{}:
      {==}

def jump(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, c: Maybe<&2, Nt.Ins>) -> Fine(ak, nr, j, fs, Nt.Res.code(c, _ => Ho.tail(p, f, ws, s)), Ad.Last(ws, Mo.Asks.zo(ak)) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(ak, nr, p, b, j, ws, s, fs)))):
  match c:
    case Some{_}:
      h => push(Ad.Here(j, p), Wkq.Code(nr, f, ws, fs), b => Ad.Run.asked(ak, nr, p, b, j, ws, s, fs), K.and.r(Ad.Last(ws, Mo.Asks.zo(ak)), Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(ak, nr, p, b, j, ws, s, fs)), h))
    case None{}:
      h => {==}

def const.if(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), b: Bool, +c: Nt.Ins, +r: Nt.Res, e: {Left(ak, nr, j, fs, r) == True{} : Bool}) -> {Left(ak, nr, j, fs, Nt.Res.goto.if(b, c, _ => r)) == True{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

def const(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), d: Maybe<&2, Nt.Fun>, +n: Nat, +r: Nt.Res, e: {Left(ak, nr, j, fs, r) == True{} : Bool}) -> {Left(ak, nr, j, fs, Nt.Res.goto(d, n, _ => r)) == True{} : Bool}:
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      const.if(ak, nr, j, fs, Nat.is_eq(m, n), c, r, e)
    case None{}:
      {==}

def goto(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), +p: Nat, +x: Nt.Wd, y: Maybe<&2, Nt.Fn>, +ws: P.Wds(), +s: Nt.State) ->
  Fine(ak, nr, j, fs, Nt.Res.goto(Ck.Plain.named(nr, fs, y), List.length(&2, Nt.Wd, ws), _ => Tg.gone(p, x, Ho.Name(y), ws, s)), Ad.Last(ws, Mo.Asks.zo(ak)) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, y), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(ak, nr, p, b, j, ws, s, fs)))):
  match y:
    case Some{+f}:
      h => const(ak, nr, j, fs, Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), Tg.gone(p, x, f, ws, s), push(Ad.Here(j, p), Wkq.Code(nr, f, ws, fs), b => Ad.Run.asked(ak, nr, p, b, j, ws, s, fs), K.and.r(Ad.Last(ws, Mo.Asks.zo(ak)), Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(ak, nr, p, b, j, ws, s, fs)), h)))
    case None{}:
      h => {==}

# The run
# -------

def ret(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), x: Maybe<&2, Nt.Wd>, +s: Nt.State) -> {Left(ak, nr, j, fs, Nt.Res.word(x, w => Ho.done(w, s))) == True{} : Bool}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def run(n: Nat, c: Nt.Ins, +ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), +ls: P.Wds(), +s: Nt.State) -> Fine(ak, nr, j, fs, Tg.run(nr, n, c, ls, s, fs), Ad.Run.asked(ak, nr, n, c, j, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      word(ak, nr, j, fs, Ck.State.exp(nr, s, e, ls), w => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Ad.Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), +w => run(n0, d, ak, nr, j, fs, Nt.Wds.snoc(ls, w), s))
    case +n0 Nt.Ins.if{+o, +x, +y, +h, +m}:
      if(ak, nr, j, fs, Ck.State.test(nr, s, o, x, y, ls), u => Tg.run(nr, n0, h, ls, s, fs), u => Tg.run(nr, n0, m, ls, s, fs), u => Ad.Run.asked(ak, nr, n0, h, j, ls, s, fs), u => Ad.Run.asked(ak, nr, n0, m, j, ls, s, fs), run(n0, h, ak, nr, j, fs, ls, s), run(n0, m, ak, nr, j, fs, ls, s))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      words(ak, nr, j, fs, Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => (Ad.Clears(ak, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]) && Ad.On.made(Ck.State.cell(nr, s, t, ws), w => s2 => (Ad.Frame(w, Mo.Asks.zo(ak)) && Ad.Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => second(ak, nr, j, fs, Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), Ad.Clears(ak, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]), Ad.On.made(Ck.State.cell(nr, s, t, ws), w => s2 => (Ad.Frame(w, Mo.Asks.zo(ak)) && Ad.Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs))), made(ak, nr, j, fs, Ck.State.cell(nr, s, t, ws), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => (Ad.Frame(w, Mo.Asks.zo(ak)) && Ad.Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), +w => +s2 => second(ak, nr, j, fs, Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), Ad.Frame(w, Mo.Asks.zo(ak)), Ad.Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), run(n0, d, ak, nr, j, fs, Nt.Wds.snoc(ls, w), s2)))))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      adr(ak, nr, j, fs, Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, n0, d, ls, s2, fs))), b => Ad.On.word(Ck.State.exp(nr, s, e, ls), w => (Ad.Store(ak, b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Ad.Run.asked(ak, nr, n0, d, j, ls, s2, fs)))), +b => word(ak, nr, j, fs, Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, n0, d, ls, s2, fs)), w => (Ad.Store(ak, b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Ad.Run.asked(ak, nr, n0, d, j, ls, s2, fs))), +w => second(ak, nr, j, fs, Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, n0, d, ls, s2, fs)), Ad.Store(ak, b, w), Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Ad.Run.asked(ak, nr, n0, d, j, ls, s2, fs)), state(ak, nr, j, fs, Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, n0, d, ls, s2, fs), s2 => Ad.Run.asked(ak, nr, n0, d, j, ls, s2, fs), +s2 => run(n0, d, ak, nr, j, fs, ls, s2)))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      word(ak, nr, j, fs, Ck.State.exp(nr, s, e, ls), w => Tg.run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), w => (Ad.Sets(ak, i, w, s) && Ad.Run.asked(ak, nr, n0, d, j, ls, Nt.State.set(s, i, w), fs)), +w => second(ak, nr, j, fs, Tg.run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), Ad.Sets(ak, i, w, s), Ad.Run.asked(ak, nr, n0, d, j, ls, Nt.State.set(s, i, w), fs), run(n0, d, ak, nr, j, fs, ls, Nt.State.set(s, i, w))))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      place(ak, nr, j, fs, Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), p => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, p, b), s2 => Tg.run(nr, n0, d, ls, s2, fs))), p => (Ad.Put(ak, p) && Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Ad.Run.asked(ak, nr, n0, d, j, ls, s2, fs)))), +p => second(ak, nr, j, fs, Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, p, b), s2 => Tg.run(nr, n0, d, ls, s2, fs))), Ad.Put(ak, p), Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Ad.Run.asked(ak, nr, n0, d, j, ls, s2, fs))), byte(ak, nr, j, fs, Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, p, b), s2 => Tg.run(nr, n0, d, ls, s2, fs)), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Ad.Run.asked(ak, nr, n0, d, j, ls, s2, fs)), +b => state(ak, nr, j, fs, Ck.State.put(nr, s, p, b), s2 => Tg.run(nr, n0, d, ls, s2, fs), s2 => Ad.Run.asked(ak, nr, n0, d, j, ls, s2, fs), +s2 => run(n0, d, ak, nr, j, fs, ls, s2)))))
    case +n0 Nt.Ins.grow{+e, +d}:
      num(ak, nr, j, fs, Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Ad.On.made(Nt.State.grow(s, k), w => s2 => Ad.Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), +k => made(ak, nr, j, fs, Nt.State.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ad.Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => run(n0, d, ak, nr, j, fs, Nt.Wds.snoc(ls, w), s2)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      word(ak, nr, j, fs, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Ad.Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), +w => run(n0, d, ak, nr, j, fs, Nt.Wds.snoc(ls, w), s))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      word(ak, nr, j, fs, Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Tg.run(nr, n0, d, ls, s2, fs)), w => Ad.On.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ad.Run.asked(ak, nr, n0, d, j, ls, s2, fs)), +w => state(ak, nr, j, fs, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Tg.run(nr, n0, d, ls, s2, fs), s2 => Ad.Run.asked(ak, nr, n0, d, j, ls, s2, fs), +s2 => run(n0, d, ak, nr, j, fs, ls, s2)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      num(ak, nr, j, fs, Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Ad.On.made(Nt.State.flat.grow(s, k), w => s2 => Ad.Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), +k => made(ak, nr, j, fs, Nt.State.flat.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ad.Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => run(n0, d, ak, nr, j, fs, Nt.Wds.snoc(ls, w), s2)))
    case 0n Nt.Ins.call{_, _, _}:
      h => {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      words(ak, nr, j, fs, Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Ad.On.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => (Ad.On.call(Ck.Marked(nr, Nt.Fn.rt{f}), ak, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Ad.Run.asked(ak, nr, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ad.Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => code(ak, nr, j, fs, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => (Ad.On.call(Ck.Marked(nr, Nt.Fn.rt{f}), ak, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Ad.Run.asked(ak, nr, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ad.Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), +b => second(ak, nr, j, fs, Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), Ad.On.call(Ck.Marked(nr, Nt.Fn.rt{f}), ak, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Ad.Run.asked(ak, nr, p, b, None{}, ws2, s0, fs)), Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ad.Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), then(ak, nr, j, fs, Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ad.Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => run(1n+p, d, ak, nr, j, fs, Nt.Wds.snoc(ls, w), s2)))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      fix(ak, nr, j, fs, Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Tg.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => Ad.Run.asked(ak, nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs), u => True{}, +w => run(0n, d, ak, nr, j, fs, Nt.Wds.snoc(ls, w), s), h => {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      fix(ak, nr, j, fs, Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Ad.Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs), u => Ad.On.words(Ck.State.exps(nr, s, es, ls), ws => Ad.On.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => (Ad.Run.asked(ak, nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ad.Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))))), +w => run(1n+p, d, ak, nr, j, fs, Nt.Wds.snoc(ls, w), s), words(ak, nr, j, fs, Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Ad.On.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => (Ad.Run.asked(ak, nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ad.Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => code(ak, nr, j, fs, Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => (Ad.Run.asked(ak, nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ad.Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), +b => second(ak, nr, j, fs, Ho.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), Ad.Run.asked(ak, nr, p, b, None{}, ws, s, fs), Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ad.Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), need(ak, nr, j, fs, Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ad.Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => run(1n+p, d, ak, nr, j, fs, Nt.Wds.snoc(ls, w), s2))))))
    case 0n Nt.Ins.jump{_, _}:
      h => {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      words(ak, nr, j, fs, Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s)), ws => (Ad.Last(ws, Mo.Asks.zo(ak)) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(ak, nr, p, b, j, ws, s, fs)))), +ws => jump(ak, nr, j, fs, p, f, ws, s, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws))))
    case 0n Nt.Ins.goto{_, _}:
      h => {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      words(ak, nr, j, fs, Ck.State.exps(nr, s, es, ls), ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Tg.gone(p, x, Ho.Name(Nt.Wd.fn(x)), ws, s))), ws => Ad.On.word(Ck.State.exp(nr, s, i, ls), x => (Ad.Last(ws, Mo.Asks.zo(ak)) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(ak, nr, p, b, j, ws, s, fs))))), +ws => word(ak, nr, j, fs, Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Tg.gone(p, x, Ho.Name(Nt.Wd.fn(x)), ws, s)), x => (Ad.Last(ws, Mo.Asks.zo(ak)) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(ak, nr, p, b, j, ws, s, fs)))), +x => goto(ak, nr, j, fs, p, x, Nt.Wd.fn(x), ws, s)))
    case 0n Nt.Ins.ret{+e}:
      h => ret(ak, nr, j, fs, Ck.State.exp(nr, s, e, ls), s)
    case 1n+_ Nt.Ins.ret{+e}:
      h => ret(ak, nr, j, fs, Ck.State.exp(nr, s, e, ls), s)
    case 0n Nt.Ins.trap{}:
      h => {==}
    case 1n+_ Nt.Ins.trap{}:
      h => {==}

def left.tail(how: Isq.How, +ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), +p: Nat, +g: Nt.Fn, +vs: P.Wds(), +s2: Nt.State, h: {Left(ak, nr, j, fs, Wkq.Tail(how, p, g, vs, s2)) == True{} : Bool}) -> {On.fun(ak, nr, j, fs, p, g, vs, s2) == True{} : Bool}:
  match how:
    case Isq.How.jump{_, _}:
      h
    case Isq.How.goto{_, _}:
      h

def words.if(w: Bool, +q: Bool, +t: Bool, h: {(Bool.not(w) || q) == True{} : Bool}, next: {q == True{} : Bool} -> {t == True{} : Bool}) -> {(Bool.not(w) || t) == True{} : Bool}:
  match w:
    case True{}:
      next(h)
    case False{}:
      {==}

# LEMMA. The run from c goes on with the function g, whose code is b, with p steps left
def next(+how: Isq.How, +ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +fs: P.Fs(), +n: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +p: Nat, +g: Nt.Fn, +vs: P.Wds(), +s2: Nt.State, +b: Nt.Ins, +e: {Tg.run(nr, n, c, ls, s, fs) == Wkq.Tail(how, p, g, vs, s2) : Nt.Res}, +eb: {Wkq.Code(nr, g, vs, fs) == Some{b} : Maybe<&2, Nt.Ins>},
  h: {(Bool.not(Mo.Asks.words(ak)) || Ad.Run.asked(ak, nr, n, c, j, ls, s, fs)) == True{} : Bool}) -> Ad.Asked(ak, nr, j, p, b, vs, s2, fs):
  words.if(Mo.Asks.words(ak), Ad.Run.asked(ak, nr, n, c, j, ls, s, fs), Ad.Here(j, p) || Ad.Run.asked(ak, nr, p, b, j, vs, s2, fs), h, q =>
    (%eb : {Ad.On.code(_, b9 => Ad.Here(j, p) || Ad.Run.asked(ak, nr, p, b9, j, vs, s2, fs)) == True{} : Bool}; left.tail(how, ak, nr, j, fs, p, g, vs, s2, (%e : {Left(ak, nr, j, fs, _) == True{} : Bool}; run(n, c, ak, nr, j, fs, ls, s)(q)))))
