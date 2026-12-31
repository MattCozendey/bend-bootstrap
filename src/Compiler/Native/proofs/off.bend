# Which words of the memory a run loads and stores
# ================================================
#
# Off says that a run of Native touches none of the n words from a on: no load, no store and no new cell has one of them. It is about the places, and not about what is there: a store of the same word is a store too.
# all: to the end, with each function that it goes on in; else up to its first jump, as run of ./leg.bend. A function that is called is always followed to its end. Where the run has no next step, Off asks nothing more.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt

def Wds() -> Data:
  List<&2, Nt.Wd>

def And(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

# the words that are left alone: n from a on
type Span is Data:
  Span{a: Nat, n: Nat}

# the m words from i on are none of them
def Clear(q: Span, +i: Nat, +m: Nat) -> Data:
  match q:
    case Span{+a, +n}:
      {(Nat.is_le(Nat.add(m, i), a) || Nat.is_le(Nat.add(n, a), i)) == True{} : Bool}

def Clear.at(+q: Span, i: Maybe<&2, Nat>) -> Data:
  match i:
    case Some{+x}:
      Clear(q, x, 1n)
    case None{}:
      Unit

# the word that has the byte
def Clear.place(+q: Span, p: Maybe<&2, Nt.Place>) -> Data:
  match p:
    case Some{Nt.Place{+a, _}}:
      Clear(q, a, 1n)
    case None{}:
      Unit

def To.if(b: Maybe<&2, Bool>, f: Unit -> Data, g: Unit -> Data) -> Data:
  match b:
    case Some{True{}}:
      f(Unit{})
    case Some{False{}}:
      g(Unit{})
    case None{}:
      Unit

# Expressions
# -----------

# each load of e. Only one part of an `if` runs
def Loads(e: Nt.Exp, +ls: Wds(), +s: Nt.State, +q: Span) -> Data:
  match e:
    case Nt.Exp.loc{_}:
      Unit
    case Nt.Exp.imm{_}:
      Unit
    case Nt.Exp.reg{_}:
      Unit
    case Nt.Exp.load{+x, i}:
      And(Loads(x, ls, s, q), Clear.at(q, Nt.Wd.plus(Nt.State.exp(s, x, ls), i)))
    case Nt.Exp.field{_, +x, i}:
      And(Loads(x, ls, s, q), Clear.at(q, Nt.Wd.plus(Nt.State.exp(s, x, ls), i)))
    case Nt.Exp.byte{+x, +y}:
      And(Loads(x, ls, s, q), And(Loads(y, ls, s, q), Clear.place(q, Nt.Wd.place(Nt.State.exp(s, x, ls), Nt.State.exp(s, y, ls)))))
    case Nt.Exp.op{_, x, y}:
      And(Loads(x, ls, s, q), Loads(y, ls, s, q))
    case Nt.Exp.if{o, +x, +y, a, b}:
      And(And(Loads(x, ls, s, q), Loads(y, ls, s, q)), To.if(Nt.State.test(s, o, x, y, ls), u => Loads(a, ls, s, q), u => Loads(b, ls, s, q)))

def Loads.all(es: List<&2, Nt.Exp>, +ls: Wds(), +s: Nt.State, +q: Span) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      And(Loads(e, ls, s, q), Loads.all(rest, ls, s, q))

# The next step, when there is one
# --------------------------------

def To.word(w: Maybe<&2, Nt.Wd>, f: Nt.Wd -> Data) -> Data:
  match w:
    case Some{x}:
      f(x)
    case None{}:
      Unit

def To.words(ws: Maybe<&2, Wds()>, f: Wds() -> Data) -> Data:
  match ws:
    case Some{xs}:
      f(xs)
    case None{}:
      Unit

def To.state(s: Maybe<&2, Nt.State>, f: Nt.State -> Data) -> Data:
  match s:
    case Some{t}:
      f(t)
    case None{}:
      Unit

def To.made(r: Nt.Made, f: Nt.Wd -> Nt.State -> Data) -> Data:
  match r:
    case Nt.Made{w, s}:
      f(w)(s)
    case Nt.Made.wrong{}:
      Unit

def To.then(r: Nt.Res, f: Nt.Wd -> Nt.State -> Data) -> Data:
  match r:
    case Nt.Res.ret{w, s}:
      f(w)(s)
    case Nt.Res.trap{}:
      Unit
    case Nt.Res.wrong{}:
      Unit
    case Nt.Res.more{}:
      Unit

def To.code(c: Maybe<&2, Nt.Ins>, f: Nt.Ins -> Data) -> Data:
  match c:
    case Some{x}:
      f(x)
    case None{}:
      Unit

def To.num(w: Maybe<&2, Nt.Wd>, f: Nat -> Data) -> Data:
  match w:
    case Some{Nt.Wd.num{n}}:
      f(n)
    case _:
      Unit

def To.adr(a: Maybe<&2, Nat>, f: Nat -> Data) -> Data:
  match a:
    case Some{x}:
      f(x)
    case None{}:
      Unit

def To.place(p: Maybe<&2, Nt.Place>, f: Nt.Place -> Data) -> Data:
  match p:
    case Some{x}:
      f(x)
    case None{}:
      Unit

def To.byte(w: Maybe<&2, Nt.Wd>, f: Word(8n) -> Data) -> Data:
  match w:
    case Some{Nt.Wd.word{8n, b}}:
      f(b)
    case _:
      Unit

def To.fn(f: Maybe<&2, Nt.Fn>, g: Nt.Fn -> Data) -> Data:
  match f:
    case Some{x}:
      g(x)
    case None{}:
      Unit

def To.all(all: Bool, f: Unit -> Data) -> Data:
  match all:
    case True{}:
      f(Unit{})
    case False{}:
      Unit

# where the next cell of so many words comes
def New(s: Nt.State, +q: Span, +m: Nat) -> Data:
  match s:
    case Nt.State{_, Con{Nt.Wd.adr{h}, _}, _, _, _}:
      Clear(q, h, m)
    case _:
      Unit

# The run
# -------

def Enter(+f: Nt.Fn, +ws: Wds(), +fs: List<&2, Nt.Fun>, g: Nt.Ins -> Data) -> Data:
  To.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), g)

def Off(+all: Bool, n: Nat, c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +q: Span) -> Data:
  match n c:
    case +n0 Nt.Ins.let{+e, d}:
      And(Loads(e, ls, s, q), To.word(Nt.State.exp(s, e, ls), w => Off(all, n0, d, Nt.Wds.snoc(ls, w), s, fs, q)))
    case +n0 Nt.Ins.if{o, +x, +y, h, m}:
      And(And(Loads(x, ls, s, q), Loads(y, ls, s, q)), To.if(Nt.State.test(s, o, x, y, ls), u => Off(all, n0, h, ls, s, fs, q), u => Off(all, n0, m, ls, s, fs, q)))
    case +n0 Nt.Ins.cell{t, +es, d}:
      And(And(Loads.all(es, ls, s, q), New(s, q, List.length(&2, Nt.Exp, es))), To.words(Nt.State.exps(s, es, ls), ws => To.made(Nt.State.cell(s, t, ws), w => s2 => Off(all, n0, d, Nt.Wds.snoc(ls, w), s2, fs, q))))
    case +n0 Nt.Ins.store{+a, +i, +e, d}:
      And(And(And(Loads(a, ls, s, q), Loads(e, ls, s, q)), Clear.at(q, Nt.Wd.plus(Nt.State.exp(s, a, ls), i))),
        To.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => To.word(Nt.State.exp(s, e, ls), w => To.state(Nt.State.store(s, b, w), s2 => Off(all, n0, d, ls, s2, fs, q)))))
    case +n0 Nt.Ins.set{i, +e, d}:
      And(Loads(e, ls, s, q), To.word(Nt.State.exp(s, e, ls), w => Off(all, n0, d, ls, Nt.State.set(s, i, w), fs, q)))
    case +n0 Nt.Ins.put{+a, +x, +e, d}:
      And(And(And(Loads(a, ls, s, q), And(Loads(x, ls, s, q), Loads(e, ls, s, q))), Clear.place(q, Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)))),
        To.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), p => To.byte(Nt.State.exp(s, e, ls), b => To.state(Nt.State.put(s, p, b), s2 => Off(all, n0, d, ls, s2, fs, q)))))
    case +n0 Nt.Ins.grow{+e, d}:
      And(Loads(e, ls, s, q), To.num(Nt.State.exp(s, e, ls), k => To.made(Nt.State.grow(s, k), w => s2 => Off(all, n0, d, Nt.Wds.snoc(ls, w), s2, fs, q))))
    case +n0 Nt.Ins.flat_get{+e, d}:
      And(Loads(e, ls, s, q), To.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Off(all, n0, d, Nt.Wds.snoc(ls, w), s, fs, q)))
    case +n0 Nt.Ins.flat_set{+a, +e, d}:
      And(And(Loads(a, ls, s, q), Loads(e, ls, s, q)), To.word(Nt.State.exp(s, e, ls), w => To.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Off(all, n0, d, ls, s2, fs, q))))
    case +n0 Nt.Ins.flat_grow{+e, d}:
      And(Loads(e, ls, s, q), To.num(Nt.State.exp(s, e, ls), k => To.made(Nt.State.flat.grow(s, k), w => s2 => Off(all, n0, d, Nt.Wds.snoc(ls, w), s2, fs, q))))
    case 0n Nt.Ins.call{_, es, _}:
      Loads.all(es, ls, s, q)
    case 1n+(+p) Nt.Ins.call{f, +es, +d}:
      And(Loads.all(es, ls, s, q), To.words(Nt.State.exps(s, es, ls), +ws => Enter(Nt.Fn.rt{f}, ws, fs, +b => And(Off(True{}, p, b, ws, s, fs, q), To.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Off(all, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, q))))))
    case 0n Nt.Ins.fix{o, +x, +y, +a, _, es, d}:
      And(And(Loads(x, ls, s, q), Loads(y, ls, s, q)), To.if(Nt.State.test(s, o, x, y, ls), u => And(Loads(a, ls, s, q), To.word(Nt.State.exp(s, a, ls), w => Off(all, 0n, d, Nt.Wds.snoc(ls, w), s, fs, q))), u => Loads.all(es, ls, s, q)))
    case 1n+(+p) Nt.Ins.fix{o, +x, +y, +a, f, +es, +d}:
      And(And(Loads(x, ls, s, q), Loads(y, ls, s, q)), To.if(Nt.State.test(s, o, x, y, ls), u => And(Loads(a, ls, s, q), To.word(Nt.State.exp(s, a, ls), w => Off(all, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, q))), u =>
        And(Loads.all(es, ls, s, q), To.words(Nt.State.exps(s, es, ls), +ws => Enter(Nt.Fn.rt{f}, ws, fs, +b => And(Off(True{}, p, b, ws, s, fs, q), To.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Off(all, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, q))))))))
    case 0n Nt.Ins.jump{_, es}:
      Loads.all(es, ls, s, q)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      And(Loads.all(es, ls, s, q), To.all(all, u => To.words(Nt.State.exps(s, es, ls), +ws => Enter(f, ws, fs, b => Off(True{}, p, b, ws, s, fs, q)))))
    case 0n Nt.Ins.goto{i, es}:
      And(Loads(i, ls, s, q), Loads.all(es, ls, s, q))
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      And(And(Loads(i, ls, s, q), Loads.all(es, ls, s, q)), To.all(all, u => To.words(Nt.State.exps(s, es, ls), +ws => To.word(Nt.State.exp(s, i, ls), x => To.fn(Nt.Wd.fn(x), +f => Enter(f, ws, fs, b => Off(True{}, p, b, ws, s, fs, q)))))))
    case _ Nt.Ins.ret{e}:
      Loads(e, ls, s, q)
    case _ Nt.Ins.trap{}:
      Unit
