# collector: Rt.scan as steps on the words
# ========================================
#
# Rt.scan, Rt.follow, Rt.move and Rt.copy call each other. Here is what they do as one row of steps: a step looks at one word, and
# moves the cell that it points to. After a cell has moved the last word of the old space comes next (Rt.follow), else the word at x.
# The shader goes the same steps on the halves of the words (Targets/Spirv/Machine/proofs/bulk_spec.bend), some of them in a turn.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_move.bend as Mv
import ./gc_inv.bend as In
import ./gc_look.bend as Lk
import ./gc_scan.bend as Sc

def Ws() -> Data:
  List<&2, Nt.Wd>

# the words, the end of the old space, the local of Rt.scan, and whether the last word comes next
type Pass is Data:
  Pass{ws: List<&2, Nt.Wd>, top: Nat, x: Nat, last: Bool}

def Before(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# n: the size of the cell at b, which goes to top. The word at a points to it
def Grown(n: Maybe<&2, Nt.Wd>, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat) -> Pass:
  match n:
    case Some{Nt.Wd.num{+k}}:
      Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}}
    case _:
      Pass{ws, top, x, False{}}

# f: the first word of the cell at b
def Moved(f: Nt.Wd, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat) -> Pass:
  match f:
    case Nt.Wd.fwd{+c}:
      Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), top, x, False{}}
    case +f0:
      Grown(Nt.Op.size.of(t, f0), t, d, o, b, ws, a, top, x)

# w: the word at a. The cells from lo to hi move
def Pass.at(w: Nt.Wd, +ws: Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat) -> Pass:
  match w:
    case Nt.Wd.ptr{+t, +d, +b, +o}:
      Bool.pick(Pass, Bool.and(Nat.is_le(lo, b), Nat.is_lt(b, hi)), Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), Pass{ws, top, x, False{}})
    case _:
      Pass{ws, top, x, False{}}

def Pass.next(+ws: Ws(), +top: Nat, +x: Nat, last: Bool, +lo: Nat, +hi: Nat) -> Pass:
  match last:
    case True{}:
      Pass.at(Nt.Mem.get(ws, Before(top)), ws, Before(top), top, x, lo, hi)
    case False{}:
      Pass.at(Nt.Mem.get(ws, x), ws, x, top, 1n+x, lo, hi)

def Pass.step(s: Pass, +lo: Nat, +hi: Nat) -> Pass:
  match s:
    case Pass{+ws, +top, +x, last}:
      Pass.next(ws, top, x, last, lo, hi)

def Pass.more(s: Pass) -> Bool:
  match s:
    case Pass{_, top, x, last}:
      Bool.or(last, Nat.is_lt(x, top))

# at most n steps
def Pass.steps(n: Nat, +s: Pass, +lo: Nat, +hi: Nat) -> Pass:
  match n:
    case 0n:
      s
    case 1n+p:
      Bool.pick(Pass, Pass.more(s), Pass.steps(p, Pass.step(s, lo, hi), lo, hi), s)

def Pass.words(s: Pass) -> Ws():
  match s:
    case Pass{ws, _, _, _}:
      ws

def Pass.up(s: Pass) -> Nat:
  match s:
    case Pass{_, top, _, _}:
      top

# What a step asks of its word
# ----------------------------

# the pointer to b points past the cells that move
def Past(+b: Nat, +lo: Nat, +hi: Nat) -> Data:
  Sp.And({Nt.Nat.fits(b) == True{} : Bool}, Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)))

# or to one of them: this has moved, or it is whole, below the old space's end, and there is room for it
def Cell(+t: Nt.Cell, +b: Nat, +ws: Ws(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat) -> Data:
  Sp.And(Sp.And(Sp.Le(lo, b), Sp.Le(1n+b, hi)), Sp.Alt(Hp.Ex(Nat, c => Sp.And({Nt.Mem.get(ws, b) == Nt.Wd.fwd{c} : Nt.Wd}, Sp.Le(1n+c, end))),
    Hp.Ex(Nat, k => Sp.And(Sp.And({Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(ws, b), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {Nt.Op.size.of(t, Nt.Mem.get(ws, b)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}),
      Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(Nat.add(k, b), hi), Sp.And(Sp.Le(Nat.add(k, b), top), Sp.Le(Nat.add(k, top), end))))))))

def Word.fine(+w: Nt.Wd, +ws: Ws(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat) -> Data:
  Sp.Alt({Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
    Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, b => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, Sp.Alt(Past(b, lo, hi), Cell(t, b, ws, top, lo, hi, end))))))))

def Pass.fine(s: Pass, +lo: Nat, +hi: Nat, +end: Nat) -> Data:
  match s:
    case Pass{+ws, +top, +x, last}:
      Word.fine(Nt.Mem.get(ws, Bool.pick(Nat, last, Before(top), x)), ws, top, lo, hi, end)

def If(b: Bool, d: Data) -> Data:
  match b:
    case True{}:
      d
    case False{}:
      Unit

# each of the n steps finds such a word
def Fine(n: Nat, +s: Pass, +lo: Nat, +hi: Nat, +end: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      If(Pass.more(s), Sp.And(Pass.fine(s, lo, hi, end), Fine(p, Pass.step(s, lo, hi), lo, hi, end)))

# The code
# --------

# when the steps from x on come to an end within n of them, Rt.scan ends with the same words and the same end of the old space
def Scan.code() -> Type:
  @+v: Lk.Env -> @+z: In.Zone -> @+n: Nat -> @+k: Nat -> @+ws: Ws() -> @+top: Nat -> @+x: Nat -> @fv: Lk.Env.fine(v) -> @two: Sp.Le(2n, x) -> @low: Sp.Le(2n, In.Zone.lo(z)) -> @ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)) -> @high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)) ->
  @xt: Sp.Le(x, top) -> @te: Sp.Le(top, Lk.Env.end(v)) -> @fuel: Sp.Le(Nat.add(n, 3n+In.Zone.hi(z)), k) -> @fine: Fine(n, Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)) ->
  @ends: {Pass.more(Pass.steps(n, Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool} ->
    {Sc.Scan(v, z, k, x, ws, top) ==
      Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, Pass.words(Pass.steps(n, Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z))), Pass.up(Pass.steps(n, Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z))))} : Nt.Res}
