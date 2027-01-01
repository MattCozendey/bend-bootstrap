# What the run of Native does, so that each turn of it has the right words
# ======================================================================
#
# Turn.more of ../../Machine/proofs/host/more.bend has clauses on words: what a register gets, what goes to the word that counts the watched frames, and the address of a frame. No rule of ../../../../Compiler/Native/proofs/checked.bend says them, and a state that only fits the machine may break them. Run.asked says them of the run of
# Native: it goes along the run that keeps the rule nr, also into the functions that it calls, and looks at each word. A place where that run is wrong, or has no more steps, asks nothing.
#
#   first    a helper stores nothing in the word 0
#   sets     no lane writes the registers 12, 17, 19 and 20, which say where its space is. In a helper: the registers 7 to 11, and those from 21 on, get nothing (the machine has its counts of the pages in 8 to 11), the registers 6 (the end of the memory), 13 (where the old space starts) and 14 (the gaps) get what they have, each other one a word with a high half that is 0
#   ends     in the first lane: the end of the memory gets the end of the pages that there are, an address that is no lower, with a high half that is 0. 13 gets what it has or what 20 has, 14 the number 0. 0, 1, 2 and 4 get a word with a high half that is 0
#   counts   only a store goes to the word that counts the watched frames and to the last one of these words, of a word with a high half that is 0
#   frames   a new frame, and a frame that is the last word of a jump or a goto, is at an address that the rule of ak lets the lane load

import Base
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../Machine/proofs/host/more.bend as Mo
import ./ins_walk.bend as Wk

def Wds() -> Data:
  List<&2, Nt.Wd>

# Words
# -----

# the word is an address or a number with a high half that is 0
def Low(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.adr{a}:
      Nat.is_lt(a, Q.times2(29n, 1n))
    case Nt.Wd.num{_}:
      True{}
    case _:
      False{}

# w is there, and v is the same address or number
def Same(w: Maybe<&2, Nt.Wd>, v: Nt.Wd) -> Bool:
  match w v:
    case Some{Nt.Wd.adr{a}} Nt.Wd.adr{b}:
      Nat.is_eq(a, b)
    case Some{Nt.Wd.num{a}} Nt.Wd.num{b}:
      Nat.is_eq(a, b)
    case _ _:
      False{}

def Rises(w: Maybe<&2, Nt.Wd>, v: Nt.Wd) -> Bool:
  match w v:
    case Some{Nt.Wd.adr{a}} Nt.Wd.adr{b}:
      Nat.is_le(a, b)
    case _ _:
      False{}

def Reg(s: Nt.State, +i: Nat) -> Maybe<&2, Nt.Wd>:
  match s:
    case Nt.State{_, gs, _, _, _}:
      Nt.Wds.get(gs, i)

# a frame is where the rule lets the lane load
def Frame(w: Nt.Wd, +zo: Ck.Rule) -> Bool:
  match w:
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, +a, _}:
      Ck.Ok(zo, a)
    case _:
      True{}

def Last(ws: Wds(), +zo: Ck.Rule) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{w, Nil{}}:
      Frame(w, zo)
    case Con{_, Con{x, rest}}:
      Last(Con{x, rest}, zo)

# One step
# --------

# the registers that say where the space of a lane is
def Fixed(+i: Nat) -> Bool:
  (Nat.is_eq(i, Rl.Reg.start()) || Nat.is_eq(i, Rl.Reg.lim())) || (Nat.is_eq(i, Rl.Reg.base()) || Nat.is_eq(i, Rl.Reg.slide()))

# the end of the pages of s
def Top(s: Nt.State) -> Nat:
  match s:
    case Nt.State{_, _, pages, _, _}:
      Nat.mul(pages, Nt.Page.words())

def Set.help(+i: Nat, +w: Nt.Wd, +s: Nt.State) -> Bool:
  (Nat.is_lt(i, Nt.Reg.next()) || (Nat.is_le(12n, i) && Nat.is_le(i, Rl.Reg.slide()))) && (Low(w) && Mo.Then(Nat.is_eq(i, Nt.Reg.end()) || (Nat.is_eq(i, Rl.Reg.old()) || Nat.is_eq(i, Rl.Reg.gaps())), Same(Reg(s, i), w)))

def Set.first(+i: Nat, +w: Nt.Wd, +s: Nt.State) -> Bool:
  (Mo.Then(Nat.is_lt(i, Nt.Reg.to()) || Nat.is_eq(i, Nt.Reg.top()), Low(w)) && Mo.Then(Nat.is_eq(i, Nt.Reg.end()), Low(w) && (Rises(Reg(s, i), w) && Same(Some{Nt.Wd.adr{Top(s)}}, w)))) &&
    (Mo.Then(Nat.is_eq(i, Rl.Reg.old()), Same(Reg(s, i), w) || Same(Reg(s, Rl.Reg.slide()), w)) && Mo.Then(Nat.is_eq(i, Rl.Reg.gaps()), Same(Some{Nt.Wd.num{0n}}, w)))

def Set.in(helper: Bool, +i: Nat, +w: Nt.Wd, +s: Nt.State) -> Bool:
  match helper:
    case True{}:
      Bool.not(Fixed(i)) && Set.help(i, w, s)
    case False{}:
      Bool.not(Fixed(i)) && Set.first(i, w, s)

def Sets(ak: Mo.Asks, +i: Nat, +w: Nt.Wd, +s: Nt.State) -> Bool:
  match ak:
    case Mo.Asks{_, helper, _, _, _}:
      Set.in(helper, i, w, s)

def Count(ak: Mo.Asks) -> Maybe<&2, Nat>:
  match ak:
    case Mo.Asks{_, _, c, _, _}:
      c

def Is(c: Maybe<&2, Nat>, +b: Nat) -> Bool:
  match c:
    case Some{a}:
      Nat.is_eq(a, b)
    case None{}:
      False{}

# the last one of the words for the watched frames
def Last.at(c: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match c:
    case Some{a}:
      Some{Nat.add(Mo.Last(), a)}
    case None{}:
      None{}

# the count is none of the n words from a on
def Off(c: Maybe<&2, Nat>, +a: Nat, +n: Nat) -> Bool:
  match c:
    case Some{+x}:
      Bool.not(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a)))
    case None{}:
      True{}

def Offs(ps: List<&2, Sp.Spot>, +c: Maybe<&2, Nat>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Sp.Spot{a, n}, rest}:
      Off(c, a, n) && Offs(rest, c)

def Helper(ak: Mo.Asks) -> Bool:
  match ak:
    case Mo.Asks{_, helper, _, _, _}:
      helper

# the word 0, when the lane is a helper
def Zero(ak: Mo.Asks) -> Maybe<&2, Nat>:
  match ak:
    case Mo.Asks{_, True{}, _, _, _}:
      Some{0n}
    case Mo.Asks{_, False{}, _, _, _}:
      None{}

def Store(+ak: Mo.Asks, +b: Nat, +w: Nt.Wd) -> Bool:
  Bool.not(Is(Zero(ak), b)) && Mo.Then(Is(Count(ak), b) || Is(Last.at(Count(ak)), b), Low(w))

def Put(+ak: Mo.Asks, p: Nt.Place) -> Bool:
  match p:
    case Nt.Place{+a, _}:
      Bool.not(Is(Zero(ak), a)) && Bool.not(Is(Count(ak), a) || Is(Last.at(Count(ak)), a))

# what is stored at once is none of these words
def Clears(+ak: Mo.Asks, +ps: List<&2, Sp.Spot>) -> Bool:
  Offs(ps, Zero(ak)) && (Offs(ps, Count(ak)) && Offs(ps, Last.at(Count(ak))))

# Along a run
# -----------

def On.word(x: Maybe<&2, Nt.Wd>, f: Nt.Wd -> Bool) -> Bool:
  match x:
    case Some{w}:
      f(w)
    case None{}:
      True{}

def On.words(x: Maybe<&2, Wds()>, f: Wds() -> Bool) -> Bool:
  match x:
    case Some{w}:
      f(w)
    case None{}:
      True{}

def On.adr(x: Maybe<&2, Nat>, f: Nat -> Bool) -> Bool:
  match x:
    case Some{w}:
      f(w)
    case None{}:
      True{}

def On.place(x: Maybe<&2, Nt.Place>, f: Nt.Place -> Bool) -> Bool:
  match x:
    case Some{w}:
      f(w)
    case None{}:
      True{}

def On.state(x: Maybe<&2, Nt.State>, f: Nt.State -> Bool) -> Bool:
  match x:
    case Some{w}:
      f(w)
    case None{}:
      True{}

def On.code(x: Maybe<&2, Nt.Ins>, f: Nt.Ins -> Bool) -> Bool:
  match x:
    case Some{w}:
      f(w)
    case None{}:
      True{}

def On.num(x: Maybe<&2, Nt.Wd>, f: Nat -> Bool) -> Bool:
  match x:
    case Some{Nt.Wd.num{n}}:
      f(n)
    case _:
      True{}

def On.byte(x: Maybe<&2, Nt.Wd>, f: Word(8n) -> Bool) -> Bool:
  match x:
    case Some{Nt.Wd.word{8n, b}}:
      f(b)
    case _:
      True{}

def On.test(x: Maybe<&2, Bool>, f: Unit -> Bool, g: Unit -> Bool) -> Bool:
  match x:
    case Some{True{}}:
      f(Unit{})
    case Some{False{}}:
      g(Unit{})
    case None{}:
      True{}

def On.made(x: Nt.Made, f: Nt.Wd -> Nt.State -> Bool) -> Bool:
  match x:
    case Nt.Made{w, s}:
      f(w, s)
    case Nt.Made.wrong{}:
      True{}

def On.then(x: Nt.Res, f: Nt.Wd -> Nt.State -> Bool) -> Bool:
  match x:
    case Nt.Res.ret{w, s}:
      f(w, s)
    case _:
      True{}

def On.some(none: Maybe<&2, Bool>, r: Bool) -> Bool:
  match none:
    case Some{False{}}:
      r
    case _:
      True{}

# as Nt.Res.need: with no value the function ends
def On.need(x: Nt.Res, f: Nt.Wd -> Nt.State -> Bool) -> Bool:
  match x:
    case Nt.Res.ret{+w, s}:
      On.some(Nt.Test.run(Nt.Test.none{}, w, w), f(w, s))
    case _:
      True{}

def On.fn(x: Maybe<&2, Nt.Fun>, +n: Nat, f: Nt.Ins -> Bool) -> Bool:
  On.code(Nt.Fun.code(x, n), f)

# a function with a mark goes on behind the mark
def On.mark(x: Maybe<&2, Bm.Entry>, f: @+ws: Wds() -> @+s: Nt.State -> Bool) -> Bool:
  match x:
    case Some{Bm.Entry{+ws, +s}}:
      f(ws)(s)
    case None{}:
      True{}

def On.call(bulk: Bool, +ak: Mo.Asks, +f: Nt.Fn, +ws: Wds(), +s: Nt.State, go: @+ws: Wds() -> @+s: Nt.State -> Bool) -> Bool:
  match bulk:
    case True{}:
      Clears(ak, Bm.Fn.writes(f, ws, s)) && On.mark(Bm.Fn.entry(f, ws, s), go)
    case False{}:
      go(ws)(s)

# the run stops here, with p steps left
def Here(j: Maybe<&2, Nat>, +p: Nat) -> Bool:
  match j:
    case Some{k}:
      Nat.is_le(p, k)
    case None{}:
      False{}

# j: with how many steps left the run stops at the start of a function, if it does. A function that is called runs to its end
def Run.asked(+ak: Mo.Asks, +nr: Ck.Rule, n: Nat, c: Nt.Ins, +j: Maybe<&2, Nat>, +ls: Wds(), +s: Nt.State, +fs: P.Fs()) -> Bool:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      On.word(Ck.State.exp(nr, s, e, ls), w => Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      On.test(Ck.State.test(nr, s, o, x, y, ls), u => Run.asked(ak, nr, n0, h, j, ls, s, fs), u => Run.asked(ak, nr, n0, m, j, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, es, d}:
      On.words(Ck.State.exps(nr, s, es, ls), +ws => Clears(ak, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]) && On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => Frame(w, Mo.Asks.zo(ak)) && Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      On.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), +b => On.word(Ck.State.exp(nr, s, e, ls), +w => Store(ak, b, w) && On.state(Ck.State.store(nr, s, b, w), s2 => Run.asked(ak, nr, n0, d, j, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, e, d}:
      On.word(Ck.State.exp(nr, s, e, ls), +w => Sets(ak, i, w, s) && Run.asked(ak, nr, n0, d, j, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{a, x, e, d}:
      On.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), +p => Put(ak, p) && On.byte(Ck.State.exp(nr, s, e, ls), b => On.state(Ck.State.put(nr, s, p, b), s2 => Run.asked(ak, nr, n0, d, j, ls, s2, fs))))
    case +n0 Nt.Ins.grow{e, d}:
      On.num(Ck.State.exp(nr, s, e, ls), k => On.made(Nt.State.grow(s, k), w => s2 => Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{e, d}:
      On.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      On.word(Ck.State.exp(nr, s, e, ls), w => On.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Run.asked(ak, nr, n0, d, j, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      On.num(Ck.State.exp(nr, s, e, ls), k => On.made(Nt.State.flat.grow(s, k), w => s2 => Run.asked(ak, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      True{}
    case 1n+(+p) Nt.Ins.call{+f, es, +d}:
      On.words(Ck.State.exps(nr, s, es, ls), +ws => On.fn(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => On.call(Ck.Marked(nr, Nt.Fn.rt{f}), ak, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Run.asked(ak, nr, p, b, None{}, ws2, s0, fs)) &&
        On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      On.test(Ck.State.test(nr, s, o, x, y, ls), u => On.word(Ck.State.exp(nr, s, a, ls), w => Run.asked(ak, nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs)), u => True{})
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, +f, es, +d}:
      On.test(Ck.State.test(nr, s, o, x, y, ls), u => On.word(Ck.State.exp(nr, s, a, ls), w => Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs)), u =>
        On.words(Ck.State.exps(nr, s, es, ls), +ws => On.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => Run.asked(ak, nr, p, b, None{}, ws, s, fs) &&
          On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Run.asked(ak, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      True{}
    case 1n+(+p) Nt.Ins.jump{f, es}:
      On.words(Ck.State.exps(nr, s, es, ls), +ws => Last(ws, Mo.Asks.zo(ak)) && (Here(j, p) || On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Run.asked(ak, nr, p, b, j, ws, s, fs))))
    case 0n Nt.Ins.goto{_, _}:
      True{}
    case 1n+(+p) Nt.Ins.goto{i, es}:
      On.words(Ck.State.exps(nr, s, es, ls), +ws => On.word(Ck.State.exp(nr, s, i, ls), x => Last(ws, Mo.Asks.zo(ak)) && (Here(j, p) || On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Run.asked(ak, nr, p, b, j, ws, s, fs)))))
    case _ Nt.Ins.ret{_}:
      True{}
    case _ Nt.Ins.trap{}:
      True{}

# The premise
# -----------

# with how many steps left the run comes to the aim a
def Aim.left(a: Wk.Aim) -> Maybe<&2, Nat>:
  match a:
    case Wk.Aim.stop{P.Stop{j, _, _, _}}:
      Some{j}
    case _:
      None{}

# the run of c with n steps to where j says does what ak asks. ak may ask for no words at all
def Asked(+ak: Mo.Asks, +nr: Ck.Rule, +j: Maybe<&2, Nat>, +n: Nat, +c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: P.Fs()) -> Data:
  {(Bool.not(Mo.Asks.words(ak)) || (Here(j, n) || Run.asked(ak, nr, n, c, j, ls, s, fs))) == True{} : Bool}
