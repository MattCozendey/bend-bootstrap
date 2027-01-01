# The run of a lane passes Asked, one part at a time
# ===================================================
#
# Run.asked of ../../Link/proofs/asked.bend looks at each word of a run for all that the machine asks. Walk is the same run with one of its clauses (Part), so each clause has a proof of its own. LEMMA join: a run that passes its three parts passes Run.asked.
#   sets     a helper: what goes into a register
#   ends     the first lane: the end of the memory
#   zero     a helper: nothing goes to the word 0. And count
#   count    the first lane: what goes to the word a, which counts the watched frames, and to the last one of these words
#   frames   a new frame, and one that is the last word of a jump, is where the rule zo lets a lane load

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../Machine/proofs/host/more.bend as Mo
import ../../Link/proofs/asked.bend as Ad

type Part is Data:
  Part.sets{}
  Part.ends{}
  Part.zero{a: Nat}
  Part.count{a: Nat}
  Part.frames{zo: Ck.Rule}

# One step
# --------

def At.set(pt: Part, +i: Nat, +w: Nt.Wd, +s: Nt.State) -> Bool:
  match pt:
    case Part.sets{}:
      Ad.Set.in(True{}, i, w, s)
    case Part.ends{}:
      Ad.Set.in(False{}, i, w, s)
    case _:
      True{}

# b is one of the two words
def Two(+a: Nat, +b: Nat) -> Bool:
  Nat.is_eq(a, b) || Nat.is_eq(Nat.add(Mo.Last(), a), b)

def At.store(pt: Part, +b: Nat, +w: Nt.Wd) -> Bool:
  match pt:
    case Part.zero{+a}:
      Bool.not(Nat.is_eq(0n, b)) && Mo.Then(Two(a, b), Ad.Low(w))
    case Part.count{+a}:
      Mo.Then(Two(a, b), Ad.Low(w))
    case _:
      True{}

def At.put.of(pt: Part, +a: Nat) -> Bool:
  match pt:
    case Part.zero{+c}:
      Bool.not(Nat.is_eq(0n, a)) && Bool.not(Two(c, a))
    case Part.count{+c}:
      Bool.not(Two(c, a))
    case _:
      True{}

def At.put(pt: Part, p: Nt.Place) -> Bool:
  match p:
    case Nt.Place{+a, _}:
      At.put.of(pt, a)

def At.clears(pt: Part, +ps: List<&2, Sp.Spot>) -> Bool:
  match pt:
    case Part.zero{+c}:
      Ad.Offs(ps, Some{0n}) && (Ad.Offs(ps, Some{c}) && Ad.Offs(ps, Some{Nat.add(Mo.Last(), c)}))
    case Part.count{+c}:
      Ad.Offs(ps, Some{c}) && Ad.Offs(ps, Some{Nat.add(Mo.Last(), c)})
    case _:
      True{}

def At.frame(pt: Part, w: Nt.Wd) -> Bool:
  match pt:
    case Part.frames{+zo}:
      Ad.Frame(w, zo)
    case _:
      True{}

def At.last(pt: Part, ws: Ad.Wds()) -> Bool:
  match pt:
    case Part.frames{+zo}:
      Ad.Last(ws, zo)
    case _:
      True{}

def On.call(bulk: Bool, +pt: Part, +f: Nt.Fn, +ws: Ad.Wds(), +s: Nt.State, go: @+ws: Ad.Wds() -> @+s: Nt.State -> Bool) -> Bool:
  match bulk:
    case True{}:
      At.clears(pt, Bm.Fn.writes(f, ws, s)) && Ad.On.mark(Bm.Fn.entry(f, ws, s), go)
    case False{}:
      go(ws)(s)

# Along a run
# -----------

# as Ad.Run.asked, for the part pt
def Walk(+pt: Part, +nr: Ck.Rule, n: Nat, c: Nt.Ins, +j: Maybe<&2, Nat>, +ls: Ad.Wds(), +s: Nt.State, +fs: P.Fs()) -> Bool:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Ad.On.word(Ck.State.exp(nr, s, e, ls), w => Walk(pt, nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Ad.On.test(Ck.State.test(nr, s, o, x, y, ls), u => Walk(pt, nr, n0, h, j, ls, s, fs), u => Walk(pt, nr, n0, m, j, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, es, d}:
      Ad.On.words(Ck.State.exps(nr, s, es, ls), +ws => At.clears(pt, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]) && Ad.On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => At.frame(pt, w) && Walk(pt, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      Ad.On.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), +b => Ad.On.word(Ck.State.exp(nr, s, e, ls), +w => At.store(pt, b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(pt, nr, n0, d, j, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, e, d}:
      Ad.On.word(Ck.State.exp(nr, s, e, ls), +w => At.set(pt, i, w, s) && Walk(pt, nr, n0, d, j, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{a, x, e, d}:
      Ad.On.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), +p => At.put(pt, p) && Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(pt, nr, n0, d, j, ls, s2, fs))))
    case +n0 Nt.Ins.grow{e, d}:
      Ad.On.num(Ck.State.exp(nr, s, e, ls), k => Ad.On.made(Nt.State.grow(s, k), w => s2 => Walk(pt, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{e, d}:
      Ad.On.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Walk(pt, nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      Ad.On.word(Ck.State.exp(nr, s, e, ls), w => Ad.On.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Walk(pt, nr, n0, d, j, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      Ad.On.num(Ck.State.exp(nr, s, e, ls), k => Ad.On.made(Nt.State.flat.grow(s, k), w => s2 => Walk(pt, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      True{}
    case 1n+(+p) Nt.Ins.call{+f, es, +d}:
      Ad.On.words(Ck.State.exps(nr, s, es, ls), +ws => Ad.On.fn(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => On.call(Ck.Marked(nr, Nt.Fn.rt{f}), pt, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(pt, nr, p, b, None{}, ws2, s0, fs)) &&
        Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(pt, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      Ad.On.test(Ck.State.test(nr, s, o, x, y, ls), u => Ad.On.word(Ck.State.exp(nr, s, a, ls), w => Walk(pt, nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs)), u => True{})
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, +f, es, +d}:
      Ad.On.test(Ck.State.test(nr, s, o, x, y, ls), u => Ad.On.word(Ck.State.exp(nr, s, a, ls), w => Walk(pt, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs)), u =>
        Ad.On.words(Ck.State.exps(nr, s, es, ls), +ws => Ad.On.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => Walk(pt, nr, p, b, None{}, ws, s, fs) &&
          Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(pt, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      True{}
    case 1n+(+p) Nt.Ins.jump{f, es}:
      Ad.On.words(Ck.State.exps(nr, s, es, ls), +ws => At.last(pt, ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(pt, nr, p, b, j, ws, s, fs))))
    case 0n Nt.Ins.goto{_, _}:
      True{}
    case 1n+(+p) Nt.Ins.goto{i, es}:
      Ad.On.words(Ck.State.exps(nr, s, es, ls), +ws => Ad.On.word(Ck.State.exp(nr, s, i, ls), x => At.last(pt, ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(pt, nr, p, b, j, ws, s, fs)))))
    case _ Nt.Ins.ret{_}:
      True{}
    case _ Nt.Ins.trap{}:
      True{}

# The parts of a lane
# -------------------

# what is asked of a lane. a: the word that counts its watched frames
def Ask(+helper: Bool, +a: Nat, +zo: Ck.Rule, +ss: Mo.Vs()) -> Mo.Asks:
  Mo.Asks{zo, helper, Some{a}, ss, True{}}

def Regs(helper: Bool) -> Part:
  match helper:
    case True{}:
      Part.sets{}
    case False{}:
      Part.ends{}

def Words(helper: Bool, +a: Nat) -> Part:
  match helper:
    case True{}:
      Part.zero{a}
    case False{}:
      Part.count{a}

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def set.join(h: Bool, +a: Nat, +zo: Ck.Rule, +ss: Mo.Vs(), +i: Nat, +w: Nt.Wd, +s: Nt.State, e: T(At.set(Regs(h), i, w, s))) -> T(Ad.Sets(Ask(h, a, zo, ss), i, w, s)):
  match h:
    case True{}:
      e
    case False{}:
      e

def store.join(h: Bool, +a: Nat, +zo: Ck.Rule, +ss: Mo.Vs(), +b: Nat, +w: Nt.Wd, e: T(At.store(Words(h, a), b, w))) -> T(Ad.Store(Ask(h, a, zo, ss), b, w)):
  match h:
    case True{}:
      e
    case False{}:
      e

def put.join(h: Bool, +a: Nat, +zo: Ck.Rule, +ss: Mo.Vs(), p: Nt.Place, e: T(At.put(Words(h, a), p))) -> T(Ad.Put(Ask(h, a, zo, ss), p)):
  match h p:
    case True{} Nt.Place{_, _}:
      e
    case False{} Nt.Place{_, _}:
      e

def offs.none(ps: List<&2, Sp.Spot>) -> T(Ad.Offs(ps, None{})):
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{_, _}, rest}:
      offs.none(rest)

def clears.join(h: Bool, +a: Nat, +zo: Ck.Rule, +ss: Mo.Vs(), +ps: List<&2, Sp.Spot>, e: T(At.clears(Words(h, a), ps))) -> T(Ad.Clears(Ask(h, a, zo, ss), ps)):
  match h:
    case True{}:
      e
    case False{}:
      K.and.i(Ad.Offs(ps, None{}), Ad.Offs(ps, Some{a}) && Ad.Offs(ps, Some{Nat.add(Mo.Last(), a)}), offs.none(ps), e)

# Three runs as one
# -----------------

def on.word(x: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Bool, -g: Nt.Wd -> Bool, -h: Nt.Wd -> Bool, -k: Nt.Wd -> Bool, e1: T(Ad.On.word(x, f)), e2: T(Ad.On.word(x, g)), e3: T(Ad.On.word(x, h)), next: @+y0: Nt.Wd -> T(f(y0)) -> T(g(y0)) -> T(h(y0)) -> T(k(y0))) -> T(Ad.On.word(x, k)):
  match x:
    case Some{+w}:
      next(w)(e1)(e2)(e3)
    case None{}:
      {==}

def on.words(x: Maybe<&2, Ad.Wds()>, -f: Ad.Wds() -> Bool, -g: Ad.Wds() -> Bool, -h: Ad.Wds() -> Bool, -k: Ad.Wds() -> Bool, e1: T(Ad.On.words(x, f)), e2: T(Ad.On.words(x, g)), e3: T(Ad.On.words(x, h)), next: @+y0: Ad.Wds() -> T(f(y0)) -> T(g(y0)) -> T(h(y0)) -> T(k(y0))) -> T(Ad.On.words(x, k)):
  match x:
    case Some{+w}:
      next(w)(e1)(e2)(e3)
    case None{}:
      {==}

def on.adr(x: Maybe<&2, Nat>, -f: Nat -> Bool, -g: Nat -> Bool, -h: Nat -> Bool, -k: Nat -> Bool, e1: T(Ad.On.adr(x, f)), e2: T(Ad.On.adr(x, g)), e3: T(Ad.On.adr(x, h)), next: @+y0: Nat -> T(f(y0)) -> T(g(y0)) -> T(h(y0)) -> T(k(y0))) -> T(Ad.On.adr(x, k)):
  match x:
    case Some{+w}:
      next(w)(e1)(e2)(e3)
    case None{}:
      {==}

def on.place(x: Maybe<&2, Nt.Place>, -f: Nt.Place -> Bool, -g: Nt.Place -> Bool, -h: Nt.Place -> Bool, -k: Nt.Place -> Bool, e1: T(Ad.On.place(x, f)), e2: T(Ad.On.place(x, g)), e3: T(Ad.On.place(x, h)), next: @+y0: Nt.Place -> T(f(y0)) -> T(g(y0)) -> T(h(y0)) -> T(k(y0))) -> T(Ad.On.place(x, k)):
  match x:
    case Some{+w}:
      next(w)(e1)(e2)(e3)
    case None{}:
      {==}

def on.state(x: Maybe<&2, Nt.State>, -f: Nt.State -> Bool, -g: Nt.State -> Bool, -h: Nt.State -> Bool, -k: Nt.State -> Bool, e1: T(Ad.On.state(x, f)), e2: T(Ad.On.state(x, g)), e3: T(Ad.On.state(x, h)), next: @+y0: Nt.State -> T(f(y0)) -> T(g(y0)) -> T(h(y0)) -> T(k(y0))) -> T(Ad.On.state(x, k)):
  match x:
    case Some{+w}:
      next(w)(e1)(e2)(e3)
    case None{}:
      {==}

def on.code(x: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Bool, -g: Nt.Ins -> Bool, -h: Nt.Ins -> Bool, -k: Nt.Ins -> Bool, e1: T(Ad.On.code(x, f)), e2: T(Ad.On.code(x, g)), e3: T(Ad.On.code(x, h)), next: @+y0: Nt.Ins -> T(f(y0)) -> T(g(y0)) -> T(h(y0)) -> T(k(y0))) -> T(Ad.On.code(x, k)):
  match x:
    case Some{+w}:
      next(w)(e1)(e2)(e3)
    case None{}:
      {==}

def on.num(x: Maybe<&2, Nt.Wd>, -f: Nat -> Bool, -g: Nat -> Bool, -h: Nat -> Bool, -k: Nat -> Bool, e1: T(Ad.On.num(x, f)), e2: T(Ad.On.num(x, g)), e3: T(Ad.On.num(x, h)), next: @+y0: Nat -> T(f(y0)) -> T(g(y0)) -> T(h(y0)) -> T(k(y0))) -> T(Ad.On.num(x, k)):
  match x:
    case Some{Nt.Wd.num{+n}}:
      next(n)(e1)(e2)(e3)
    case Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def on.byte.n(n: Nat, +x: Word(n), -f: Word(8n) -> Bool, -g: Word(8n) -> Bool, -h: Word(8n) -> Bool, -k: Word(8n) -> Bool, e1: T(Ad.On.byte(Some{Nt.Wd.word{n, x}}, f)), e2: T(Ad.On.byte(Some{Nt.Wd.word{n, x}}, g)), e3: T(Ad.On.byte(Some{Nt.Wd.word{n, x}}, h)), next: @+y0: Word(8n) -> T(f(y0)) -> T(g(y0)) -> T(h(y0)) -> T(k(y0))) -> T(Ad.On.byte(Some{Nt.Wd.word{n, x}}, k)):
  match n x:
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
    case 8n +b:
      next(b)(e1)(e2)(e3)
    case 9n+_ _:
      {==}

def on.byte(x: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Bool, -g: Word(8n) -> Bool, -h: Word(8n) -> Bool, -k: Word(8n) -> Bool, e1: T(Ad.On.byte(x, f)), e2: T(Ad.On.byte(x, g)), e3: T(Ad.On.byte(x, h)), next: @+y0: Word(8n) -> T(f(y0)) -> T(g(y0)) -> T(h(y0)) -> T(k(y0))) -> T(Ad.On.byte(x, k)):
  match x:
    case Some{Nt.Wd.word{+n, +b}}:
      on.byte.n(n, b, f, g, h, k, e1, e2, e3, next)
    case Some{Nt.Wd.num{_}}:
      {==}
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def on.made(x: Nt.Made, -f: Nt.Wd -> Nt.State -> Bool, -g: Nt.Wd -> Nt.State -> Bool, -h: Nt.Wd -> Nt.State -> Bool, -k: Nt.Wd -> Nt.State -> Bool, e1: T(Ad.On.made(x, f)), e2: T(Ad.On.made(x, g)), e3: T(Ad.On.made(x, h)), next: @+y0: Nt.Wd -> @+y1: Nt.State -> T(f(y0)(y1)) -> T(g(y0)(y1)) -> T(h(y0)(y1)) -> T(k(y0)(y1))) -> T(Ad.On.made(x, k)):
  match x:
    case Nt.Made{+w, +s}:
      next(w)(s)(e1)(e2)(e3)
    case Nt.Made.wrong{}:
      {==}

def on.then(x: Nt.Res, -f: Nt.Wd -> Nt.State -> Bool, -g: Nt.Wd -> Nt.State -> Bool, -h: Nt.Wd -> Nt.State -> Bool, -k: Nt.Wd -> Nt.State -> Bool, e1: T(Ad.On.then(x, f)), e2: T(Ad.On.then(x, g)), e3: T(Ad.On.then(x, h)), next: @+y0: Nt.Wd -> @+y1: Nt.State -> T(f(y0)(y1)) -> T(g(y0)(y1)) -> T(h(y0)(y1)) -> T(k(y0)(y1))) -> T(Ad.On.then(x, k)):
  match x:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)(e1)(e2)(e3)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def on.some(x: Maybe<&2, Bool>, -f: Bool, -g: Bool, -h: Bool, -k: Bool, e1: T(Ad.On.some(x, f)), e2: T(Ad.On.some(x, g)), e3: T(Ad.On.some(x, h)), next: T(f) -> T(g) -> T(h) -> T(k)) -> T(Ad.On.some(x, k)):
  match x:
    case Some{False{}}:
      next(e1)(e2)(e3)
    case Some{True{}}:
      {==}
    case None{}:
      {==}

def on.need(x: Nt.Res, -f: Nt.Wd -> Nt.State -> Bool, -g: Nt.Wd -> Nt.State -> Bool, -h: Nt.Wd -> Nt.State -> Bool, -k: Nt.Wd -> Nt.State -> Bool, e1: T(Ad.On.need(x, f)), e2: T(Ad.On.need(x, g)), e3: T(Ad.On.need(x, h)),
  next: @+y0: Nt.Wd -> @+y1: Nt.State -> T(f(y0)(y1)) -> T(g(y0)(y1)) -> T(h(y0)(y1)) -> T(k(y0)(y1))) -> T(Ad.On.need(x, k)):
  match x:
    case Nt.Res.ret{+w, +s}:
      on.some(Nt.Test.run(Nt.Test.none{}, w, w), f(w)(s), g(w)(s), h(w)(s), k(w)(s), e1, e2, e3, next(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def on.test(x: Maybe<&2, Bool>, -f: Unit -> Bool, -g: Unit -> Bool, -h: Unit -> Bool, -k: Unit -> Bool, -f2: Unit -> Bool, -g2: Unit -> Bool, -h2: Unit -> Bool, -k2: Unit -> Bool, e1: T(Ad.On.test(x, f, f2)), e2: T(Ad.On.test(x, g, g2)), e3: T(Ad.On.test(x, h, h2)),
  yes: T(f(Unit{})) -> T(g(Unit{})) -> T(h(Unit{})) -> T(k(Unit{})), no: T(f2(Unit{})) -> T(g2(Unit{})) -> T(h2(Unit{})) -> T(k2(Unit{}))) -> T(Ad.On.test(x, k, k2)):
  match x:
    case Some{True{}}:
      yes(e1)(e2)(e3)
    case Some{False{}}:
      no(e1)(e2)(e3)
    case None{}:
      {==}

def on.fn(+x: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Bool, -g: Nt.Ins -> Bool, -h: Nt.Ins -> Bool, -k: Nt.Ins -> Bool, e1: T(Ad.On.fn(x, n, f)), e2: T(Ad.On.fn(x, n, g)), e3: T(Ad.On.fn(x, n, h)), next: @+y0: Nt.Ins -> T(f(y0)) -> T(g(y0)) -> T(h(y0)) -> T(k(y0))) -> T(Ad.On.fn(x, n, k)):
  on.code(Nt.Fun.code(x, n), f, g, h, k, e1, e2, e3, next)

def on.or(x: Bool, -f: Bool, -g: Bool, -h: Bool, -k: Bool, e1: T(x || f), e2: T(x || g), e3: T(x || h), next: T(f) -> T(g) -> T(h) -> T(k)) -> T(x || k):
  match x:
    case True{}:
      {==}
    case False{}:
      next(e1)(e2)(e3)

def on.mark(x: Maybe<&2, Bm.Entry>, -f: @+y0: Ad.Wds() -> @+y1: Nt.State -> Bool, -g: @+y0: Ad.Wds() -> @+y1: Nt.State -> Bool, -h: @+y0: Ad.Wds() -> @+y1: Nt.State -> Bool, -k: @+y0: Ad.Wds() -> @+y1: Nt.State -> Bool, e1: T(Ad.On.mark(x, f)), e2: T(Ad.On.mark(x, g)), e3: T(Ad.On.mark(x, h)),
  next: @+y0: Ad.Wds() -> @+y1: Nt.State -> T(f(y0)(y1)) -> T(g(y0)(y1)) -> T(h(y0)(y1)) -> T(k(y0)(y1))) -> T(Ad.On.mark(x, k)):
  match x:
    case Some{Bm.Entry{+ws, +s}}:
      next(ws)(s)(e1)(e2)(e3)
    case None{}:
      {==}

def on.call(bulk: Bool, +hp: Bool, +a: Nat, +zo: Ck.Rule, +ss: Mo.Vs(), +f9: Nt.Fn, +ws: Ad.Wds(), +s: Nt.State, -f: @+y0: Ad.Wds() -> @+y1: Nt.State -> Bool, -g: @+y0: Ad.Wds() -> @+y1: Nt.State -> Bool, -h: @+y0: Ad.Wds() -> @+y1: Nt.State -> Bool, -k: @+y0: Ad.Wds() -> @+y1: Nt.State -> Bool, e1: T(On.call(bulk, Regs(hp), f9, ws, s, f)), +e2: T(On.call(bulk, Words(hp, a), f9, ws, s, g)), e3: T(On.call(bulk, Part.frames{zo}, f9, ws, s, h)),
  next: @+y0: Ad.Wds() -> @+y1: Nt.State -> T(f(y0)(y1)) -> T(g(y0)(y1)) -> T(h(y0)(y1)) -> T(k(y0)(y1))) -> T(Ad.On.call(bulk, Ask(hp, a, zo, ss), f9, ws, s, k)):
  match bulk:
    case True{}:
      K.and.i(Ad.Clears(Ask(hp, a, zo, ss), Bm.Fn.writes(f9, ws, s)), Ad.On.mark(Bm.Fn.entry(f9, ws, s), k), clears.join(hp, a, zo, ss, Bm.Fn.writes(f9, ws, s), K.and.l(At.clears(Words(hp, a), Bm.Fn.writes(f9, ws, s)), Ad.On.mark(Bm.Fn.entry(f9, ws, s), g), e2)),
        on.mark(Bm.Fn.entry(f9, ws, s), f, g, h, k, K.and.r(At.clears(Regs(hp), Bm.Fn.writes(f9, ws, s)), Ad.On.mark(Bm.Fn.entry(f9, ws, s), f), e1), K.and.r(At.clears(Words(hp, a), Bm.Fn.writes(f9, ws, s)), Ad.On.mark(Bm.Fn.entry(f9, ws, s), g), e2),
          K.and.r(At.clears(Part.frames{zo}, Bm.Fn.writes(f9, ws, s)), Ad.On.mark(Bm.Fn.entry(f9, ws, s), h), e3), next))
    case False{}:
      next(ws)(s)(e1)(e2)(e3)

# LEMMA: a run that passes the three parts of a lane passes all that is asked of it
def join(+h: Bool, +a: Nat, +zo: Ck.Rule, +ss: Mo.Vs(), +nr: Ck.Rule, n: Nat, c: Nt.Ins, +j: Maybe<&2, Nat>, +ls: Ad.Wds(), +s: Nt.State, +fs: P.Fs(), +e1: T(Walk(Regs(h), nr, n, c, j, ls, s, fs)), +e2: T(Walk(Words(h, a), nr, n, c, j, ls, s, fs)), +e3: T(Walk(Part.frames{zo}, nr, n, c, j, ls, s, fs))) ->
  T(Ad.Run.asked(Ask(h, a, zo, ss), nr, n, c, j, ls, s, fs)):
  match n c e1 e2 e3:
    case +n0 Nt.Ins.let{+e, +d} +x1 +x2 +x3:
      on.word(Ck.State.exp(nr, s, e, ls), w => Walk(Regs(h), nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), x1, x2, x3, +w => +a1 => +b1 => +c1 => join(h, a, zo, ss, nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs, a1, b1, c1))
    case +n0 Nt.Ins.if{+o, +x, +y, +yes, +no} +x1 +x2 +x3:
      on.test(Ck.State.test(nr, s, o, x, y, ls), u => Walk(Regs(h), nr, n0, yes, j, ls, s, fs), u => Walk(Words(h, a), nr, n0, yes, j, ls, s, fs), u => Walk(Part.frames{zo}, nr, n0, yes, j, ls, s, fs), u => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, yes, j, ls, s, fs), u => Walk(Regs(h), nr, n0, no, j, ls, s, fs), u => Walk(Words(h, a), nr, n0, no, j, ls, s, fs), u => Walk(Part.frames{zo}, nr, n0, no, j, ls, s, fs), u => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, no, j, ls, s, fs), x1, x2, x3, +a2 => +b2 => +c2 => join(h, a, zo, ss, nr, n0, yes, j, ls, s, fs, a2, b2, c2), +a2 => +b2 => +c2 => join(h, a, zo, ss, nr, n0, no, j, ls, s, fs, a2, b2, c2))
    case +n0 Nt.Ins.cell{+t, +es, +d} +x1 +x2 +x3:
      on.words(Ck.State.exps(nr, s, es, ls), +ws => (At.clears(Regs(h), [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]) && Ad.On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => (At.frame(Regs(h), w) && Walk(Regs(h), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => (At.clears(Words(h, a), [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]) && Ad.On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => (At.frame(Words(h, a), w) && Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => (At.clears(Part.frames{zo}, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]) && Ad.On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => (At.frame(Part.frames{zo}, w) && Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => (Ad.Clears(Ask(h, a, zo, ss), [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]) && Ad.On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => (Ad.Frame(w, zo) && Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), x1, x2, x3, +ws => +a3 => +b3 => +c3 => K.and.i(Ad.Clears(Ask(h, a, zo, ss), [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]), Ad.On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => (Ad.Frame(w, zo) && Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs))), clears.join(h, a, zo, ss, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}], K.and.l(At.clears(Words(h, a), [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]), Ad.On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => (At.frame(Words(h, a), w) && Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs))), b3)), on.made(Ck.State.cell(nr, s, t, ws), +w => s2 => (At.frame(Regs(h), w) && Walk(Regs(h), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), +w => s2 => (At.frame(Words(h, a), w) && Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), +w => s2 => (At.frame(Part.frames{zo}, w) && Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), +w => s2 => (Ad.Frame(w, zo) && Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), K.and.r(At.clears(Regs(h), [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]), Ad.On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => (At.frame(Regs(h), w) && Walk(Regs(h), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs))), a3), K.and.r(At.clears(Words(h, a), [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]), Ad.On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => (At.frame(Words(h, a), w) && Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs))), b3), K.and.r(At.clears(Part.frames{zo}, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]), Ad.On.made(Ck.State.cell(nr, s, t, ws), +w => s2 => (At.frame(Part.frames{zo}, w) && Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs))), c3), +w => +s2 => +a5 => +b5 => +c5 => K.and.i(Ad.Frame(w, zo), Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), K.and.l(At.frame(Part.frames{zo}, w), Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), c5), join(h, a, zo, ss, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs, K.and.r(At.frame(Regs(h), w), Walk(Regs(h), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), a5), K.and.r(At.frame(Words(h, a), w), Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), b5), K.and.r(At.frame(Part.frames{zo}, w), Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), c5))))))
    case +n0 Nt.Ins.store{+a0, +i, +e, +d} +x1 +x2 +x3:
      on.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a0, ls), i), +b => Ad.On.word(Ck.State.exp(nr, s, e, ls), +w => (At.store(Regs(h), b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(Regs(h), nr, n0, d, j, ls, s2, fs)))), +b => Ad.On.word(Ck.State.exp(nr, s, e, ls), +w => (At.store(Words(h, a), b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs)))), +b => Ad.On.word(Ck.State.exp(nr, s, e, ls), +w => (At.store(Part.frames{zo}, b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(Part.frames{zo}, nr, n0, d, j, ls, s2, fs)))), +b => Ad.On.word(Ck.State.exp(nr, s, e, ls), +w => (Ad.Store(Ask(h, a, zo, ss), b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, s2, fs)))), x1, x2, x3, +b => +a7 => +b7 => +c7 => on.word(Ck.State.exp(nr, s, e, ls), +w => (At.store(Regs(h), b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(Regs(h), nr, n0, d, j, ls, s2, fs))), +w => (At.store(Words(h, a), b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs))), +w => (At.store(Part.frames{zo}, b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(Part.frames{zo}, nr, n0, d, j, ls, s2, fs))), +w => (Ad.Store(Ask(h, a, zo, ss), b, w) && Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, s2, fs))), a7, b7, c7, +w => +a8 => +b8 => +c8 => K.and.i(Ad.Store(Ask(h, a, zo, ss), b, w), Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, s2, fs)), store.join(h, a, zo, ss, b, w, K.and.l(At.store(Words(h, a), b, w), Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs)), b8)), on.state(Ck.State.store(nr, s, b, w), s2 => Walk(Regs(h), nr, n0, d, j, ls, s2, fs), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs), s2 => Walk(Part.frames{zo}, nr, n0, d, j, ls, s2, fs), s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, s2, fs), K.and.r(At.store(Regs(h), b, w), Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(Regs(h), nr, n0, d, j, ls, s2, fs)), a8), K.and.r(At.store(Words(h, a), b, w), Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs)), b8), K.and.r(At.store(Part.frames{zo}, b, w), Ad.On.state(Ck.State.store(nr, s, b, w), s2 => Walk(Part.frames{zo}, nr, n0, d, j, ls, s2, fs)), c8), +s2 => +a10 => +b10 => +c10 => join(h, a, zo, ss, nr, n0, d, j, ls, s2, fs, a10, b10, c10)))))
    case +n0 Nt.Ins.set{+i, +e, +d} +x1 +x2 +x3:
      on.word(Ck.State.exp(nr, s, e, ls), +w => (At.set(Regs(h), i, w, s) && Walk(Regs(h), nr, n0, d, j, ls, Nt.State.set(s, i, w), fs)), +w => (At.set(Words(h, a), i, w, s) && Walk(Words(h, a), nr, n0, d, j, ls, Nt.State.set(s, i, w), fs)), +w => (At.set(Part.frames{zo}, i, w, s) && Walk(Part.frames{zo}, nr, n0, d, j, ls, Nt.State.set(s, i, w), fs)), +w => (Ad.Sets(Ask(h, a, zo, ss), i, w, s) && Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, Nt.State.set(s, i, w), fs)), x1, x2, x3, +w => +a11 => +b11 => +c11 => K.and.i(Ad.Sets(Ask(h, a, zo, ss), i, w, s), Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, Nt.State.set(s, i, w), fs), set.join(h, a, zo, ss, i, w, s, K.and.l(At.set(Regs(h), i, w, s), Walk(Regs(h), nr, n0, d, j, ls, Nt.State.set(s, i, w), fs), a11)), join(h, a, zo, ss, nr, n0, d, j, ls, Nt.State.set(s, i, w), fs, K.and.r(At.set(Regs(h), i, w, s), Walk(Regs(h), nr, n0, d, j, ls, Nt.State.set(s, i, w), fs), a11), K.and.r(At.set(Words(h, a), i, w, s), Walk(Words(h, a), nr, n0, d, j, ls, Nt.State.set(s, i, w), fs), b11), K.and.r(At.set(Part.frames{zo}, i, w, s), Walk(Part.frames{zo}, nr, n0, d, j, ls, Nt.State.set(s, i, w), fs), c11))))
    case +n0 Nt.Ins.put{+a0, +x, +e, +d} +x1 +x2 +x3:
      on.place(Nt.Wd.place(Ck.State.exp(nr, s, a0, ls), Ck.State.exp(nr, s, x, ls)), +p => (At.put(Regs(h), p) && Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(Regs(h), nr, n0, d, j, ls, s2, fs)))), +p => (At.put(Words(h, a), p) && Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs)))), +p => (At.put(Part.frames{zo}, p) && Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(Part.frames{zo}, nr, n0, d, j, ls, s2, fs)))), +p => (Ad.Put(Ask(h, a, zo, ss), p) && Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, s2, fs)))), x1, x2, x3, +p => +a13 => +b13 => +c13 => K.and.i(Ad.Put(Ask(h, a, zo, ss), p), Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, s2, fs))), put.join(h, a, zo, ss, p, K.and.l(At.put(Words(h, a), p), Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs))), b13)), on.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(Regs(h), nr, n0, d, j, ls, s2, fs)), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs)), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(Part.frames{zo}, nr, n0, d, j, ls, s2, fs)), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, s2, fs)), K.and.r(At.put(Regs(h), p), Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(Regs(h), nr, n0, d, j, ls, s2, fs))), a13), K.and.r(At.put(Words(h, a), p), Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs))), b13), K.and.r(At.put(Part.frames{zo}, p), Ad.On.byte(Ck.State.exp(nr, s, e, ls), b => Ad.On.state(Ck.State.put(nr, s, p, b), s2 => Walk(Part.frames{zo}, nr, n0, d, j, ls, s2, fs))), c13), +b => +a15 => +b15 => +c15 => on.state(Ck.State.put(nr, s, p, b), s2 => Walk(Regs(h), nr, n0, d, j, ls, s2, fs), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs), s2 => Walk(Part.frames{zo}, nr, n0, d, j, ls, s2, fs), s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, s2, fs), a15, b15, c15, +s2 => +a16 => +b16 => +c16 => join(h, a, zo, ss, nr, n0, d, j, ls, s2, fs, a16, b16, c16)))))
    case +n0 Nt.Ins.grow{+e, +d} +x1 +x2 +x3:
      on.num(Ck.State.exp(nr, s, e, ls), k => Ad.On.made(Nt.State.grow(s, k), w => s2 => Walk(Regs(h), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), k => Ad.On.made(Nt.State.grow(s, k), w => s2 => Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), k => Ad.On.made(Nt.State.grow(s, k), w => s2 => Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), k => Ad.On.made(Nt.State.grow(s, k), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), x1, x2, x3, +k => +a17 => +b17 => +c17 => on.made(Nt.State.grow(s, k), w => s2 => Walk(Regs(h), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), a17, b17, c17, +w => +s2 => +a18 => +b18 => +c18 => join(h, a, zo, ss, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs, a18, b18, c18)))
    case +n0 Nt.Ins.flat_get{+e, +d} +x1 +x2 +x3:
      on.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Walk(Regs(h), nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), x1, x2, x3, +w => +a19 => +b19 => +c19 => join(h, a, zo, ss, nr, n0, d, j, Nt.Wds.snoc(ls, w), s, fs, a19, b19, c19))
    case +n0 Nt.Ins.flat_set{+a0, +e, +d} +x1 +x2 +x3:
      on.word(Ck.State.exp(nr, s, e, ls), w => Ad.On.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a0, ls), w), s), s2 => Walk(Regs(h), nr, n0, d, j, ls, s2, fs)), w => Ad.On.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a0, ls), w), s), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs)), w => Ad.On.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a0, ls), w), s), s2 => Walk(Part.frames{zo}, nr, n0, d, j, ls, s2, fs)), w => Ad.On.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a0, ls), w), s), s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, s2, fs)), x1, x2, x3, +w => +a20 => +b20 => +c20 => on.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a0, ls), w), s), s2 => Walk(Regs(h), nr, n0, d, j, ls, s2, fs), s2 => Walk(Words(h, a), nr, n0, d, j, ls, s2, fs), s2 => Walk(Part.frames{zo}, nr, n0, d, j, ls, s2, fs), s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, ls, s2, fs), a20, b20, c20, +s2 => +a21 => +b21 => +c21 => join(h, a, zo, ss, nr, n0, d, j, ls, s2, fs, a21, b21, c21)))
    case +n0 Nt.Ins.flat_grow{+e, +d} +x1 +x2 +x3:
      on.num(Ck.State.exp(nr, s, e, ls), k => Ad.On.made(Nt.State.flat.grow(s, k), w => s2 => Walk(Regs(h), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), k => Ad.On.made(Nt.State.flat.grow(s, k), w => s2 => Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), k => Ad.On.made(Nt.State.flat.grow(s, k), w => s2 => Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), k => Ad.On.made(Nt.State.flat.grow(s, k), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), x1, x2, x3, +k => +a22 => +b22 => +c22 => on.made(Nt.State.flat.grow(s, k), w => s2 => Walk(Regs(h), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Walk(Words(h, a), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Walk(Part.frames{zo}, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), a22, b22, c22, +w => +s2 => +a23 => +b23 => +c23 => join(h, a, zo, ss, nr, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs, a23, b23, c23)))
    case 0n Nt.Ins.call{_, _, _} +x1 +x2 +x3:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d} +x1 +x2 +x3:
      on.words(Ck.State.exps(nr, s, es, ls), +ws => Ad.On.fn(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Regs(h), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Regs(h), nr, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => Ad.On.fn(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Words(h, a), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Words(h, a), nr, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => Ad.On.fn(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Part.frames{zo}, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Part.frames{zo}, nr, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => Ad.On.fn(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (Ad.On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Ask(h, a, zo, ss), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), x1, x2, x3, +ws => +a24 => +b24 => +c24 => on.fn(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Regs(h), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Regs(h), nr, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), +b => (On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Words(h, a), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Words(h, a), nr, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), +b => (On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Part.frames{zo}, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Part.frames{zo}, nr, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), +b => (Ad.On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Ask(h, a, zo, ss), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), a24, b24, c24, +b => +a25 => +b25 => +c25 => K.and.i(Ad.On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Ask(h, a, zo, ss), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, None{}, ws2, s0, fs)), Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), on.call(Ck.Marked(nr, Nt.Fn.rt{f}), h, a, zo, ss, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Regs(h), nr, p, b, None{}, ws2, s0, fs), +ws2 => +s0 => Walk(Words(h, a), nr, p, b, None{}, ws2, s0, fs), +ws2 => +s0 => Walk(Part.frames{zo}, nr, p, b, None{}, ws2, s0, fs), +ws2 => +s0 => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, None{}, ws2, s0, fs), K.and.l(On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Regs(h), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Regs(h), nr, p, b, None{}, ws2, s0, fs)), Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), a25), K.and.l(On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Words(h, a), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Words(h, a), nr, p, b, None{}, ws2, s0, fs)), Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), b25), K.and.l(On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Part.frames{zo}, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Part.frames{zo}, nr, p, b, None{}, ws2, s0, fs)), Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), c25), +ws2 => +s0 => +a26 => +b26 => +c26 => join(h, a, zo, ss, nr, p, b, None{}, ws2, s0, fs, a26, b26, c26)), on.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), K.and.r(On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Regs(h), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Regs(h), nr, p, b, None{}, ws2, s0, fs)), Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), a25), K.and.r(On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Words(h, a), Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Words(h, a), nr, p, b, None{}, ws2, s0, fs)), Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), b25), K.and.r(On.call(Ck.Marked(nr, Nt.Fn.rt{f}), Part.frames{zo}, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Walk(Part.frames{zo}, nr, p, b, None{}, ws2, s0, fs)), Ad.On.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), c25), +w => +s2 => +a27 => +b27 => +c27 => join(h, a, zo, ss, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs, a27, b27, c27)))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a0, _, _, +d} +x1 +x2 +x3:
      on.test(Ck.State.test(nr, s, o, x, y, ls), u => Ad.On.word(Ck.State.exp(nr, s, a0, ls), w => Walk(Regs(h), nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs)), u => Ad.On.word(Ck.State.exp(nr, s, a0, ls), w => Walk(Words(h, a), nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs)), u => Ad.On.word(Ck.State.exp(nr, s, a0, ls), w => Walk(Part.frames{zo}, nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs)), u => Ad.On.word(Ck.State.exp(nr, s, a0, ls), w => Ad.Run.asked(Ask(h, a, zo, ss), nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs)), u => True{}, u => True{}, u => True{}, u => True{}, x1, x2, x3, +a28 => +b28 => +c28 => on.word(Ck.State.exp(nr, s, a0, ls), w => Walk(Regs(h), nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Walk(Words(h, a), nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Walk(Part.frames{zo}, nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Ad.Run.asked(Ask(h, a, zo, ss), nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs), a28, b28, c28, +w => +a29 => +b29 => +c29 => join(h, a, zo, ss, nr, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs, a29, b29, c29)), +a28 => +b28 => +c28 => {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a0, +f, +es, +d} +x1 +x2 +x3:
      on.test(Ck.State.test(nr, s, o, x, y, ls), u => Ad.On.word(Ck.State.exp(nr, s, a0, ls), w => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs)), u => Ad.On.word(Ck.State.exp(nr, s, a0, ls), w => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs)), u => Ad.On.word(Ck.State.exp(nr, s, a0, ls), w => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs)), u => Ad.On.word(Ck.State.exp(nr, s, a0, ls), w => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs)), u => Ad.On.words(Ck.State.exps(nr, s, es, ls), +ws => Ad.On.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (Walk(Regs(h), nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))))), u => Ad.On.words(Ck.State.exps(nr, s, es, ls), +ws => Ad.On.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (Walk(Words(h, a), nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))))), u => Ad.On.words(Ck.State.exps(nr, s, es, ls), +ws => Ad.On.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (Walk(Part.frames{zo}, nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))))), u => Ad.On.words(Ck.State.exps(nr, s, es, ls), +ws => Ad.On.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))))), x1, x2, x3, +a30 => +b30 => +c30 => on.word(Ck.State.exp(nr, s, a0, ls), w => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs), w => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs), a30, b30, c30, +w => +a31 => +b31 => +c31 => join(h, a, zo, ss, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs, a31, b31, c31)), +a30 => +b30 => +c30 => on.words(Ck.State.exps(nr, s, es, ls), +ws => Ad.On.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (Walk(Regs(h), nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => Ad.On.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (Walk(Words(h, a), nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => Ad.On.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (Walk(Part.frames{zo}, nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => Ad.On.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), a30, b30, c30, +ws => +a32 => +b32 => +c32 => on.fn(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => (Walk(Regs(h), nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), +b => (Walk(Words(h, a), nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), +b => (Walk(Part.frames{zo}, nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), +b => (Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), a32, b32, c32, +b => +a33 => +b33 => +c33 => K.and.i(Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, None{}, ws, s, fs), Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), join(h, a, zo, ss, nr, p, b, None{}, ws, s, fs, K.and.l(Walk(Regs(h), nr, p, b, None{}, ws, s, fs), Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), a33), K.and.l(Walk(Words(h, a), nr, p, b, None{}, ws, s, fs), Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), b33), K.and.l(Walk(Part.frames{zo}, nr, p, b, None{}, ws, s, fs), Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), c33)), on.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ad.Run.asked(Ask(h, a, zo, ss), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), K.and.r(Walk(Regs(h), nr, p, b, None{}, ws, s, fs), Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Regs(h), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), a33), K.and.r(Walk(Words(h, a), nr, p, b, None{}, ws, s, fs), Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Words(h, a), nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), b33), K.and.r(Walk(Part.frames{zo}, nr, p, b, None{}, ws, s, fs), Ad.On.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Walk(Part.frames{zo}, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), c33), +w => +s2 => +a35 => +b35 => +c35 => join(h, a, zo, ss, nr, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs, a35, b35, c35))))))
    case 0n Nt.Ins.jump{_, _} +x1 +x2 +x3:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es} +x1 +x2 +x3:
      on.words(Ck.State.exps(nr, s, es, ls), +ws => (At.last(Regs(h), ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Regs(h), nr, p, b, j, ws, s, fs)))), +ws => (At.last(Words(h, a), ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Words(h, a), nr, p, b, j, ws, s, fs)))), +ws => (At.last(Part.frames{zo}, ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs)))), +ws => (Ad.Last(ws, zo) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, j, ws, s, fs)))), x1, x2, x3, +ws => +a36 => +b36 => +c36 => K.and.i(Ad.Last(ws, zo), (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, j, ws, s, fs))), K.and.l(At.last(Part.frames{zo}, ws), (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs))), c36), on.or(Ad.Here(j, p), Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Regs(h), nr, p, b, j, ws, s, fs)), Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Words(h, a), nr, p, b, j, ws, s, fs)), Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs)), Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, j, ws, s, fs)), K.and.r(At.last(Regs(h), ws), (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Regs(h), nr, p, b, j, ws, s, fs))), a36), K.and.r(At.last(Words(h, a), ws), (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Words(h, a), nr, p, b, j, ws, s, fs))), b36), K.and.r(At.last(Part.frames{zo}, ws), (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs))), c36), +a38 => +b38 => +c38 => on.fn(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Walk(Regs(h), nr, p, b, j, ws, s, fs), b => Walk(Words(h, a), nr, p, b, j, ws, s, fs), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs), b => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, j, ws, s, fs), a38, b38, c38, +b => +a39 => +b39 => +c39 => join(h, a, zo, ss, nr, p, b, j, ws, s, fs, a39, b39, c39)))))
    case 0n Nt.Ins.goto{_, _} +x1 +x2 +x3:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es} +x1 +x2 +x3:
      on.words(Ck.State.exps(nr, s, es, ls), +ws => Ad.On.word(Ck.State.exp(nr, s, i, ls), x => (At.last(Regs(h), ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Regs(h), nr, p, b, j, ws, s, fs))))), +ws => Ad.On.word(Ck.State.exp(nr, s, i, ls), x => (At.last(Words(h, a), ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Words(h, a), nr, p, b, j, ws, s, fs))))), +ws => Ad.On.word(Ck.State.exp(nr, s, i, ls), x => (At.last(Part.frames{zo}, ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs))))), +ws => Ad.On.word(Ck.State.exp(nr, s, i, ls), x => (Ad.Last(ws, zo) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, j, ws, s, fs))))), x1, x2, x3, +ws => +a40 => +b40 => +c40 => on.word(Ck.State.exp(nr, s, i, ls), x => (At.last(Regs(h), ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Regs(h), nr, p, b, j, ws, s, fs)))), x => (At.last(Words(h, a), ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Words(h, a), nr, p, b, j, ws, s, fs)))), x => (At.last(Part.frames{zo}, ws) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs)))), x => (Ad.Last(ws, zo) && (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, j, ws, s, fs)))), a40, b40, c40, +x => +a41 => +b41 => +c41 => K.and.i(Ad.Last(ws, zo), (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, j, ws, s, fs))), K.and.l(At.last(Part.frames{zo}, ws), (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs))), c41), on.or(Ad.Here(j, p), Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Regs(h), nr, p, b, j, ws, s, fs)), Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Words(h, a), nr, p, b, j, ws, s, fs)), Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs)), Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, j, ws, s, fs)), K.and.r(At.last(Regs(h), ws), (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Regs(h), nr, p, b, j, ws, s, fs))), a41), K.and.r(At.last(Words(h, a), ws), (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Words(h, a), nr, p, b, j, ws, s, fs))), b41), K.and.r(At.last(Part.frames{zo}, ws), (Ad.Here(j, p) || Ad.On.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs))), c41), +a43 => +b43 => +c43 => on.fn(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Walk(Regs(h), nr, p, b, j, ws, s, fs), b => Walk(Words(h, a), nr, p, b, j, ws, s, fs), b => Walk(Part.frames{zo}, nr, p, b, j, ws, s, fs), b => Ad.Run.asked(Ask(h, a, zo, ss), nr, p, b, j, ws, s, fs), a43, b43, c43, +b => +a44 => +b44 => +c44 => join(h, a, zo, ss, nr, p, b, j, ws, s, fs, a44, b44, c44))))))
    case _ Nt.Ins.ret{_} +x1 +x2 +x3:
      {==}
    case _ Nt.Ins.trap{} +x1 +x2 +x3:
      {==}
