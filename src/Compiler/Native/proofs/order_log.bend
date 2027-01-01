import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as P
import ./checked.bend as Ck
import ./hop.bend as Own
import ./checked_hop.bend as Hoc
import ./logged.bend as Lg
import ./tagged_hop.bend as Tg

# A run to the next function that says how it went there, and which frames it made
# ================================================================================
#
# run is the run of ./tagged_hop.bend, and in front of its result stand the notes of ./logged.bend: the address of each frame that it made, and a mark for each call of a function that is no helper.

# Some: the address of a frame. None: the mark
def Notes() -> Data:
  List<&2, Maybe<&2, Nat>>

def Pre1(x: Maybe<&2, Nat>, r: Nt.Res) -> Nt.Res:
  match x:
    case Some{+a}:
      Lg.Note(r, a)
    case None{}:
      Lg.Mark(r)

def Pre(ls: Notes(), +r: Nt.Res) -> Nt.Res:
  match ls:
    case Nil{}:
      r
    case Con{x, rest}:
      Pre1(x, Pre(rest, r))

# the note of a call of u
def Lo(u: Nat) -> Notes():
  Bool.pick(Notes(), Ck.Among(Lg.Helpers(), u), Nil{}, Con{None{}, Nil{}})

def Cells(t: Nt.Cell, w: Nt.Wd) -> Notes():
  match t:
    case Nt.Cell.frame{}:
      Con{Some{Ck.Adr(w, 0n)}, Nil{}}
    case _:
      Nil{}

def run(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Nt.Res.if(Ck.State.test(nr, s, o, x, y, ls), u => run(nr, n0, h, ls, s, fs), u => run(nr, n0, m, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, es, d}:
      Nt.Res.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), +w => s2 => Pre(Cells(t, w), run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case +n0 Nt.Ins.store{a, i, e, d}:
      Nt.Res.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w =>
        Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => run(nr, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{i, e, d}:
      Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => run(nr, n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{a, x, e, d}:
      Nt.Res.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), p => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b =>
        Nt.Res.state(Ck.State.put(nr, s, p, b), s2 => run(nr, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{e, d}:
      Nt.Res.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{e, d}:
      Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => run(nr, n0, d, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      Nt.Res.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.call{+f, es, +d}:
      Pre(Lo(f), Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b =>
        Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      Nt.Res.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{})
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, +f, es, +d}:
      Nt.Res.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u =>
        Pre(Lo(f), Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
          Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))))
    case 0n Nt.Ins.jump{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.jump{+f, es}:
      Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s)))
    case 0n Nt.Ins.goto{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.goto{i, es}:
      Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), +x =>
        Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Tg.gone(p, x, Own.Name(Nt.Wd.fn(x)), ws, s))))
    case _ Nt.Ins.ret{e}:
      Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Own.done(w, s))
    case _ Nt.Ins.trap{}:
      Nt.Res.trap{}

# Notes in front of an end that has none
# --------------------------------------

def one.wrong(x: Maybe<&2, Nat>) -> {Pre1(x, Nt.Res.wrong{}) == Nt.Res.wrong{} : Nt.Res}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def pre.wrong(ls: Notes()) -> {Pre(ls, Nt.Res.wrong{}) == Nt.Res.wrong{} : Nt.Res}:
  match ls:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nt.Res, Pre1(x, Pre(rest, Nt.Res.wrong{})), Pre1(x, Nt.Res.wrong{}), Nt.Res.wrong{}, Equal.cong(Nt.Res, Nt.Res, z => Pre1(x, z), Pre(rest, Nt.Res.wrong{}), Nt.Res.wrong{}, pre.wrong(rest)), one.wrong(x))

def one.more(x: Maybe<&2, Nat>) -> {Pre1(x, Nt.Res.more{}) == Nt.Res.more{} : Nt.Res}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def pre.more(ls: Notes()) -> {Pre(ls, Nt.Res.more{}) == Nt.Res.more{} : Nt.Res}:
  match ls:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nt.Res, Pre1(x, Pre(rest, Nt.Res.more{})), Pre1(x, Nt.Res.more{}), Nt.Res.more{}, Equal.cong(Nt.Res, Nt.Res, z => Pre1(x, z), Pre(rest, Nt.Res.more{}), Nt.Res.more{}, pre.more(rest)), one.more(x))

def one.trap(x: Maybe<&2, Nat>) -> {Pre1(x, Nt.Res.trap{}) == Nt.Res.trap{} : Nt.Res}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def pre.trap(ls: Notes()) -> {Pre(ls, Nt.Res.trap{}) == Nt.Res.trap{} : Nt.Res}:
  match ls:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nt.Res, Pre1(x, Pre(rest, Nt.Res.trap{})), Pre1(x, Nt.Res.trap{}), Nt.Res.trap{}, Equal.cong(Nt.Res, Nt.Res, z => Pre1(x, z), Pre(rest, Nt.Res.trap{}), Nt.Res.trap{}, pre.trap(rest)), one.trap(x))

def pre.add(a: Notes(), +b: Notes(), +r: Nt.Res) -> {Pre(List.append(&2, Maybe<&2, Nat>, a, b), r) == Pre(a, Pre(b, r)) : Nt.Res}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Nt.Res, Nt.Res, z => Pre1(x, z), Pre(List.append(&2, Maybe<&2, Nat>, rest, b), r), Pre(rest, Pre(b, r)), pre.add(rest, b, r))
