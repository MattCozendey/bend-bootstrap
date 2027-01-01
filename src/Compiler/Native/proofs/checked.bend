import Base
import ../impl.bend as Nt
import ../../Runtime/proofs/gc_spec.bend as Sp
import ../../Runtime/proofs/bulk_mark.bend as Bm
import ./same_res.bend as Sm

# A run that keeps a rule
# =======================
#
# These are the runs of ../impl.bend with one difference: what the rule does not allow is wrong. A load outside of its places has no word, a store there is wrong, and so is a new cell that has a word there. The rule
# also says where the frame of a fork may be made. So a run here that has a result is the same run there, and each word that it loads, stores or makes keeps the rule. An address alone decides.

# n words from the word a on
type Span is Data:
  Span{a: Nat, n: Nat}

def Spans() -> Data:
  List<&2, Span>

# lo: no word before it, but those of seen. seen: words that may be loaded and not stored. off: words that may be neither. shut: words that may be loaded only.
# forks: the addresses at which a frame may be made, or none for each address. marks: if the run asks that a heap is right at a mark
type Rule is Data:
  Rule{lo: Nat, seen: Spans(), off: Spans(), shut: Spans(), forks: Maybe<&2, List<&2, Nat>>, marks: Bool}

# everything is allowed
def Rule.all() -> Rule:
  Rule{0n, Nil{}, Nil{}, Nil{}, None{}, False{}}

def Words() -> Data:
  List<&2, Nt.Wd>

def In(ps: Spans(), +x: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{Span{+a, +n}, rest}:
      (Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) || In(rest, x)

def Among(as: List<&2, Nat>, +x: Nat) -> Bool:
  match as:
    case Nil{}:
      False{}
    case Con{a, rest}:
      Nat.is_eq(a, x) || Among(rest, x)

# the word 0 is the result of a turn: a lane (marks) may store it, but it never loads it
def Past0(marks: Bool, +x: Nat) -> Bool:
  match marks:
    case True{}:
      Nat.is_le(1n, x)
    case False{}:
      True{}

def Rule.past0(o: Rule, +x: Nat) -> Bool:
  match o:
    case Rule{_, _, _, _, _, marks}:
      Past0(marks, x)

# the word x may be loaded
def Ok(o: Rule, +x: Nat) -> Bool:
  match o:
    case Rule{lo, seen, off, _, _, marks}:
      (Nat.is_le(lo, x) && (Past0(marks, x) && Bool.not(In(off, x)))) || In(seen, x)

# the word x may be stored
def Put.ok(o: Rule, +x: Nat) -> Bool:
  match o:
    case Rule{lo, _, off, shut, _, _}:
      Nat.is_le(lo, x) && (Bool.not(In(off, x)) && Bool.not(In(shut, x)))

# one byte of the word x may be stored: the word is read first
def Byte.ok(+o: Rule, +x: Nat) -> Bool:
  Rule.past0(o, x) && Put.ok(o, x)

# n words from a on
def Puts.ok(+o: Rule, +a: Nat, n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Put.ok(o, Nat.add(p, a)) && Puts.ok(o, a, p)

# the address of the word i of w
def Adr(w: Nt.Wd, +i: Nat) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      Nat.add(i, a)
    case Nt.Wd.adr{a}:
      Nat.add(i, a)
    case _:
      0n

# The runs
# --------

def Mem.load(+own9: Rule, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> Maybe<&2, Nt.Wd>:
  Bool.pick(Maybe<&2, Nt.Wd>, Ok(own9, Adr(w, i)), Nt.Mem.load(m, pages, w, i), None{})

def Mem.byte(+own9: Rule, m: List<&2, Nt.Wd>, pages: Nat, p: Nt.Place) -> Maybe<&2, Nt.Wd>:
  match p:
    case Nt.Place{a, i}:
      Nt.Raw.get(Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n), i)

def Exp.load.run(+own9: Rule, m: List<&2, Nt.Wd>, pages: Nat, w: Maybe<&2, Nt.Wd>, i: Nat) -> Maybe<&2, Nt.Wd>:
  match w:
    case Some{x}:
      Mem.load(own9, m, pages, x, i)
    case None{}:
      None{}

def Exp.field.if(+own9: Rule, ok: Bool, m: List<&2, Nt.Wd>, pages: Nat, w: Nt.Wd, i: Nat) -> Maybe<&2, Nt.Wd>:
  match ok w:
    case True{} Nt.Wd.ptr{t, d, a, u}:
      Mem.load(own9, m, pages, Nt.Wd.ptr{t, d, a, u}, i)
    case True{} w0:
      Nt.Wd.part(w0, i)
    case False{} _:
      None{}

def Exp.field.run(+own9: Rule, m: List<&2, Nt.Wd>, pages: Nat, k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Maybe<&2, Nt.Wd>:
  match w:
    case Some{+x}:
      Exp.field.if(own9, Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, pages, x, i)
    case None{}:
      None{}

def Exp.byte.run(+own9: Rule, m: List<&2, Nt.Wd>, pages: Nat, a: Maybe<&2, Nt.Wd>, x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  match a x:
    case Some{Nt.Wd.adr{b}} Some{Nt.Wd.num{n}}:
      Mem.byte(own9, m, pages, Nt.Place.of(n, b))
    case _ _:
      None{}

def Exp.run(+own9: Rule, e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat) -> Maybe<&2, Nt.Wd>:
  match e:
    case Nt.Exp.loc{i}:
      Nt.Wds.get(ls, i)
    case Nt.Exp.imm{w}:
      Some{w}
    case Nt.Exp.reg{i}:
      Nt.Wds.get(gs, i)
    case Nt.Exp.load{x, i}:
      Exp.load.run(own9, m, pages, Exp.run(own9, x, ls, m, gs, pages), i)
    case Nt.Exp.field{k, x, i}:
      Exp.field.run(own9, m, pages, k, Exp.run(own9, x, ls, m, gs, pages), i)
    case Nt.Exp.byte{x, y}:
      Exp.byte.run(own9, m, pages, Exp.run(own9, x, ls, m, gs, pages), Exp.run(own9, y, ls, m, gs, pages))
    case Nt.Exp.op{o, x, y}:
      Nt.Exp.op.run(o, Exp.run(own9, x, ls, m, gs, pages), Exp.run(own9, y, ls, m, gs, pages))
    case Nt.Exp.if{o, x, y, a, b}:
      Nt.Exp.if.run(Nt.Exp.test.run(o, Exp.run(own9, x, ls, m, gs, pages), Exp.run(own9, y, ls, m, gs, pages)),
        Exp.run(own9, a, ls, m, gs, pages), Exp.run(own9, b, ls, m, gs, pages))

def Exp.runs(+own9: Rule, es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat) -> Maybe<&2, List<&2, Nt.Wd>>:
  match es:
    case Nil{}:
      Some{Nil{}}
    case Con{e, rest}:
      Nt.Wds.cons(Exp.run(own9, e, ls, m, gs, pages), Exp.runs(own9, rest, ls, m, gs, pages))

def State.exp(+own9: Rule, s: Nt.State, e: Nt.Exp, ls: List<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  match s:
    case Nt.State{m, gs, pages, _, _}:
      Exp.run(own9, e, ls, m, gs, pages)

def State.exps(+own9: Rule, s: Nt.State, es: List<&2, Nt.Exp>, ls: List<&2, Nt.Wd>) -> Maybe<&2, List<&2, Nt.Wd>>:
  match s:
    case Nt.State{m, gs, pages, _, _}:
      Exp.runs(own9, es, ls, m, gs, pages)

def State.test(+own9: Rule, +s: Nt.State, o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +ls: List<&2, Nt.Wd>) -> Maybe<&2, Bool>:
  Nt.Exp.test.run(o, State.exp(own9, s, x, ls), State.exp(own9, s, y, ls))

# the word at a gets w
def State.store(+own9: Rule, +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.State>:
  Bool.pick(Maybe<&2, Nt.State>, Put.ok(own9, a), Nt.State.store(s, a, w), None{})

# the word at a gets w, which has one byte of its own
def State.byte(+own9: Rule, +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.State>:
  Bool.pick(Maybe<&2, Nt.State>, Byte.ok(own9, a), Nt.State.store(s, a, w), None{})

def State.put.of(+own9: Rule, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> Maybe<&2, Nt.State>:
  match w:
    case Some{+x}:
      State.byte(own9, s, a, x)
    case None{}:
      None{}

def State.put(+own9: Rule, +s: Nt.State, p: Nt.Place, b: Word(8n)) -> Maybe<&2, Nt.State>:
  match p:
    case Nt.Place{+a, i}:
      State.put.of(own9, Nt.Raw.put(i, Nt.State.get(s, a), b), s, a)

# where the next cell goes
def State.next(s: Nt.State) -> Nat:
  match s:
    case Nt.State{_, Con{Nt.Wd.adr{h}, _}, _, _, _}:
      h
    case _:
      0n

# a frame may be made at the address a
def Fork.ok(o: Rule, t: Nt.Cell, +a: Nat) -> Bool:
  match o t:
    case Rule{_, _, _, _, Some{as}, _} Nt.Cell.frame{}:
      Among(as, a)
    case _ _:
      True{}

def Cell.ok(+o: Rule, +t: Nt.Cell, +a: Nat, +n: Nat) -> Bool:
  Fork.ok(o, t, a) && Puts.ok(o, a, n)

def State.cell(+own9: Rule, +s: Nt.State, +t: Nt.Cell, +ws: Words()) -> Nt.Made:
  Bool.pick(Nt.Made, Cell.ok(own9, t, State.next(s), List.length(&2, Nt.Wd, ws)), Nt.State.cell(s, t, ws), Nt.Made.wrong{})

# The two functions with a mark
# -----------------------------
#
# Rt.scan (11) and Rt.slide (12) start with a mark (../../Runtime/proofs/bulk_mark.bend): there a machine does the work of the function in turns of its own. So a run here takes them only by a call, on a heap that is
# right for the mark, when it may write all the places that the mark writes, and when the code after the mark gives what the whole code gives. Each other way to them is wrong.

def Is.bulk(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.rt{+u}:
      Nat.is_eq(u, 11n) || Nat.is_eq(u, 12n)
    case Nt.Fn.def{_, _, _}:
      False{}

# f has a mark that the rule asks about
def Marked(o: Rule, +f: Nt.Fn) -> Bool:
  match o:
    case Rule{_, _, _, _, _, m}:
      m && Is.bulk(f)

# the function f, when it has no mark
def Plain.find(+o: Rule, +fs: List<&2, Nt.Fun>, +f: Nt.Fn) -> Maybe<&2, Nt.Fun>:
  Bool.pick(Maybe<&2, Nt.Fun>, Marked(o, f), None{}, Nt.Fun.find(fs, f))

def Plain.named(+o: Rule, +fs: List<&2, Nt.Fun>, f: Maybe<&2, Nt.Fn>) -> Maybe<&2, Nt.Fun>:
  match f:
    case Some{+g}:
      Plain.find(o, fs, g)
    case None{}:
      None{}

def Spots.ok(+o: Rule, ps: List<&2, Sp.Spot>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Sp.Spot{+a, +n}, r}:
      Puts.ok(o, a, n) && Spots.ok(o, r)

# all: what the whole code gives. go: what the code gives from words and a state on
def Is.more(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      False{}
    case Nt.Res.trap{}:
      False{}
    case Nt.Res.wrong{}:
      False{}
    case Nt.Res.more{}:
      True{}

# the one result of two runs; wrong when both come to an end and are not the same
def Meet(+all: Nt.Res, +r: Nt.Res) -> Nt.Res:
  Bool.pick(Nt.Res, Is.more(all) || Is.more(r), Nt.Res.more{}, Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{}))

def Mark.run(e: Maybe<&2, Bm.Entry>, ok: Bool, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res) -> Nt.Res:
  match e:
    case Some{Bm.Entry{+ws, +s}}:
      Bool.pick(Nt.Res, ok, Meet(all, go(ws)(s)), Nt.Res.wrong{})
    case None{}:
      Nt.Res.wrong{}

def Call.if(bulk: Bool, +o: Rule, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res) -> Nt.Res:
  match bulk:
    case True{}:
      Mark.run(Bm.Fn.entry(f, ws, s), Spots.ok(o, Bm.Fn.writes(f, ws, s)), all, go)
    case False{}:
      go(ws)(s)

# a call of f with the words ws in s
def Call.run(+o: Rule, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res) -> Nt.Res:
  Call.if(Marked(o, f), o, f, ws, s, all, go)

def Ins.run(+own9: Rule, n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Nt.Res.word(State.exp(own9, s, e, ls), w => Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Nt.Res.if(State.test(own9, s, o, x, y, ls), u => Ins.run(own9, n0, h, ls, s, fs), u => Ins.run(own9, n0, m, ls, s, fs))
    case +n0 Nt.Ins.cell{t, es, d}:
      Nt.Res.words(State.exps(own9, s, es, ls), ws => Nt.Res.made(State.cell(own9, s, t, ws), w => s2 => Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      Nt.Res.adr(Nt.Wd.plus(State.exp(own9, s, a, ls), i), b => Nt.Res.word(State.exp(own9, s, e, ls), w =>
        Nt.Res.state(State.store(own9, s, b, w), s2 => Ins.run(own9, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{i, e, d}:
      Nt.Res.word(State.exp(own9, s, e, ls), w => Ins.run(own9, n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{a, x, e, d}:
      Nt.Res.place(Nt.Wd.place(State.exp(own9, s, a, ls), State.exp(own9, s, x, ls)), p => Nt.Res.byte(State.exp(own9, s, e, ls), b =>
        Nt.Res.state(State.put(own9, s, p, b), s2 => Ins.run(own9, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{e, d}:
      Nt.Res.num(State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{e, d}:
      Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), State.exp(own9, s, e, ls)), w => Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      Nt.Res.word(State.exp(own9, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), State.exp(own9, s, a, ls), w), s), s2 => Ins.run(own9, n0, d, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      Nt.Res.num(State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.call{+f, es, +d}:
      Nt.Res.words(State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b =>
        Nt.Res.then(Call.run(own9, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ins.run(own9, p, b, ws2, s0, fs)), w => s2 => Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      Nt.Res.fix(State.test(own9, s, o, x, y, ls), State.exp(own9, s, a, ls), w => Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{})
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, f, es, +d}:
      Nt.Res.fix(State.test(own9, s, o, x, y, ls), State.exp(own9, s, a, ls), w => Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u =>
        Nt.Res.words(State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Plain.find(own9, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
          Nt.Res.need(Ins.run(own9, p, b, ws, s, fs), w => s2 => Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Nt.Res.more{}
    case 1n+p Nt.Ins.jump{f, es}:
      Nt.Res.words(State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Plain.find(own9, fs, f), List.length(&2, Nt.Wd, ws)), b => Ins.run(own9, p, b, ws, s, fs)))
    case 0n Nt.Ins.goto{_, _}:
      Nt.Res.more{}
    case 1n+p Nt.Ins.goto{i, es}:
      Nt.Res.words(State.exps(own9, s, es, ls), +ws => Nt.Res.word(State.exp(own9, s, i, ls), x =>
        Nt.Res.goto(Plain.named(own9, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ins.run(own9, p, b, ws, s, fs))))
    case _ Nt.Ins.ret{e}:
      Nt.Res.word(State.exp(own9, s, e, ls), w => Nt.Res.ret{w, s})
    case _ Nt.Ins.trap{}:
      Nt.Res.trap{}
