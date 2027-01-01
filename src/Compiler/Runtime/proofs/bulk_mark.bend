import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./scan_steps.bend as S
import ./lane_slide.bend as Ls

# What a mark does at the start of a function
# ===========================================
#
# On the machine two functions of the runtime, Rt.scan (11) and Rt.slide (12), start with a mark: there a lane does the work of the function in turns of its own, and then goes on in the plain code, which finds
# nothing more to do. Here is what the mark does with the words of the function and with the state. A heap that is not right has no entry: on such a heap the marked turns are not the plain code
# (../../../Targets/Spirv/Link/proofs/scan_apart.bend).

def Words() -> Data:
  List<&2, Nt.Wd>

# the words of a function and the state, where its code starts
type Entry is Data:
  Entry{ws: List<&2, Nt.Wd>, s: Nt.State}

def Is.some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

# the answer of a test is no
def Is.no(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      Bool.not(b)
    case None{}:
      False{}

# the address in a word, or 0: no place that the marks need starts there
def Adr(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.adr{a}:
      a
    case _:
      0n

def State.end(s: Nt.State) -> Nat:
  match s:
    case Nt.State{_, _, pg, _, _}:
      Nat.mul(pg, Nt.Page.words())

# Rt.scan
# -------

# the pointer to b points past the cells that move
def Past.ok(+b: Nat, +lo: Nat, +hi: Nat) -> Bool:
  Nt.Nat.fits(b) && (Nat.is_lt(b, lo) || Nat.is_le(hi, b))

# the cell has the size n, is whole, and there is room for it
def Size.ok(n: Maybe<&2, Nt.Wd>, +b: Nat, +top: Nat, +hi: Nat, +end: Nat) -> Bool:
  match n:
    case Some{Nt.Wd.num{+k}}:
      Nat.is_le(1n, k) && (Nat.is_le(Nat.add(k, b), hi) && (Nat.is_le(Nat.add(k, b), top) && Nat.is_le(Nat.add(k, top), end)))
    case _:
      False{}

# f: the first word of the cell at b
def First.ok(f: Nt.Wd, +t: Nt.Cell, +b: Nat, +top: Nat, +hi: Nat, +end: Nat) -> Bool:
  match f:
    case Nt.Wd.fwd{c}:
      Nat.is_lt(c, top)
    case +f0:
      Is.no(Nt.Test.run(Nt.Test.fwd{}, f0, Nt.Wd.none{})) && Size.ok(Nt.Op.size.of(t, f0), b, top, hi, end)

def Cell.ok(+t: Nt.Cell, +b: Nat, +ws: Words(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat) -> Bool:
  (Nat.is_le(lo, b) && Nat.is_lt(b, hi)) && First.ok(Nt.Mem.get(ws, b), t, b, top, hi, end)

def Word.ok(w: Nt.Wd, +ws: Words(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat) -> Bool:
  match w:
    case Nt.Wd.ptr{+t, _, +b, _}:
      Past.ok(b, lo, hi) || Cell.ok(t, b, ws, top, lo, hi, end)
    case +w0:
      Is.no(Nt.Test.run(Nt.Test.ptr{}, w0, Nt.Wd.none{}))

def Pass.ok(s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat) -> Bool:
  match s:
    case S.Pass{+ws, +top, +x, last}:
      Word.ok(Nt.Mem.get(ws, Bool.pick(Nat, last, S.Before(top), x)), ws, top, lo, hi, end)

# each of the n steps finds such a word, and the last one ends the scan
def Steps.ok(n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat) -> Bool:
  match n:
    case 0n:
      Bool.not(S.Pass.more(s))
    case 1n+p:
      Bool.pick(Bool, S.Pass.more(s), Pass.ok(s, lo, hi, end) && Steps.ok(p, S.Pass.step(s, lo, hi), lo, hi, end), True{})

# as many steps as there can be: each one goes on by a word, or makes the old space longer
def Many(+end: Nat) -> Nat:
  Nat.add(end, end)

def Scan.right(+m: Words(), +lo: Nat, +hi: Nat, +x: Nat, +top: Nat, +end: Nat) -> Bool:
  (Nat.is_le(2n, lo) && Nat.is_le(lo, hi)) && ((Nat.is_le(hi, x) && Nat.is_le(x, top)) && (Nat.is_le(top, end) && Steps.ok(Many(end), S.Pass{m, top, x, False{}}, lo, hi, end)))

# the state with the words and the end of the old space of e
def State.with(s: Nt.State, +m: Words(), +top: Nat) -> Nt.State:
  match s:
    case Nt.State{_, gs, pg, max, oks}:
      Nt.State{m, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{top}), pg, max, oks}

def Scan.done(e: S.Pass, +s: Nt.State) -> Entry:
  match e:
    case S.Pass{+m, +top, +x, _}:
      Entry{[Nt.Wd.adr{x}], State.with(s, m, top)}

def Scan.at(+x: Nat, s: Nt.State) -> Maybe<&2, Entry>:
  match s:
    case Nt.State{+m, +gs, +pg, +max, +oks}:
      +lo = Adr(Nt.Mem.get(gs, Nt.Reg.from()))
      +hi = Adr(Nt.Mem.get(gs, Nt.Reg.to()))
      +top = Adr(Nt.Mem.get(gs, Nt.Reg.top()))
      +end = Nat.mul(pg, Nt.Page.words())
      Bool.pick(Maybe<&2, Entry>, Scan.right(m, lo, hi, x, top, end), Some{Scan.done(S.Pass.steps(Many(end), S.Pass{m, top, x, False{}}, lo, hi), Nt.State{m, gs, pg, max, oks})}, None{})

def Scan.entry(ws: Words(), +s: Nt.State) -> Maybe<&2, Entry>:
  match ws:
    case [Nt.Wd.adr{+x}]:
      Scan.at(x, s)
    case _:
      None{}

# Rt.slide
# --------

# ws after n rounds: the words from i on go to j
def Down(n: Nat, +x: Nat, +to: Nat, +top: Nat, +ws: Words(), +i: Nat, +j: Nat) -> Words():
  match n:
    case 0n:
      ws
    case 1n+p:
      Down(p, x, to, top, Nt.Wds.set(ws, j, Ls.Shift.word(x, to, top, Nt.Mem.get(ws, i))), 1n+i, 1n+j)

# the code finds out for each of the n words from i on whether it is a pointer
def Asks.ok(n: Nat, +ws: Words(), +i: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Is.some(Bool, Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, i), Nt.Wd.none{})) && Asks.ok(p, ws, 1n+i)

def Slide.right(+m: Words(), +i: Nat, +j: Nat, +to: Nat, +top: Nat, +end: Nat) -> Bool:
  (Nat.is_le(2n, j) && Nat.is_le(j, i)) && ((Nat.is_le(i, top) && Nat.is_le(top, end)) && (((Nat.is_le(1n, to) && Nat.is_le(Nat.sub(i, j), to)) && Nat.is_le(to, top)) && Asks.ok(Nat.sub(top, i), m, i)))

def Slide.at(+i: Nat, +j: Nat, s: Nt.State) -> Maybe<&2, Entry>:
  match s:
    case Nt.State{+m, +gs, +pg, +max, +oks}:
      +to = Adr(Nt.Mem.get(gs, Nt.Reg.to()))
      +top = Adr(Nt.Mem.get(gs, Nt.Reg.top()))
      +c = Nat.sub(top, i)
      Bool.pick(Maybe<&2, Entry>, Slide.right(m, i, j, to, top, Nat.mul(pg, Nt.Page.words())), Some{Entry{[Nt.Wd.adr{Nat.add(c, i)}, Nt.Wd.adr{Nat.add(c, j)}], Nt.State{Down(c, Nat.sub(i, j), to, top, m, i, j), gs, pg, max, oks}}}, None{})

def Slide.entry(ws: Words(), +s: Nt.State) -> Maybe<&2, Entry>:
  match ws:
    case [Nt.Wd.adr{+i}, Nt.Wd.adr{+j}]:
      Slide.at(i, j, s)
    case _:
      None{}

# The two functions
# -----------------

# the function u of the runtime starts with the words ws in s. None: the heap is not right for its mark
def Rt.entry(+u: Nat, +ws: Words(), +s: Nt.State) -> Maybe<&2, Entry>:
  Bool.pick(Maybe<&2, Entry>, Nat.is_eq(u, 11n), Scan.entry(ws, s), Bool.pick(Maybe<&2, Entry>, Nat.is_eq(u, 12n), Slide.entry(ws, s), Some{Entry{ws, s}}))

def Fn.entry(f: Nt.Fn, +ws: Words(), +s: Nt.State) -> Maybe<&2, Entry>:
  match f:
    case Nt.Fn.rt{u}:
      Rt.entry(u, ws, s)
    case Nt.Fn.def{_, _, _}:
      Some{Entry{ws, s}}

def Pass.top(s: S.Pass) -> Nat:
  match s:
    case S.Pass{_, top, _, _}:
      top

# the end of the old space after the scan
def Scan.top(+m: Words(), +lo: Nat, +hi: Nat, +x: Nat, +top: Nat, +end: Nat) -> Nat:
  Pass.top(S.Pass.steps(Many(end), S.Pass{m, top, x, False{}}, lo, hi))

# Where a mark writes: the places that Rt.scan writes from lo to hi and from x to the end of the old space that it leaves, and those that Rt.slide writes from j to the end of the old space
def Rt.writes(u: Nat, ws: Words(), s: Nt.State) -> List<&2, Sp.Spot>:
  match ws s:
    case [Nt.Wd.adr{+x}] Nt.State{+m, +gs, +pg, _, _}:
      +lo = Adr(Nt.Mem.get(gs, Nt.Reg.from()))
      +hi = Adr(Nt.Mem.get(gs, Nt.Reg.to()))
      Bool.pick(List<&2, Sp.Spot>, Nat.is_eq(u, 11n), [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(Scan.top(m, lo, hi, x, Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), x)}], Nil{})
    case [_, Nt.Wd.adr{+j}] Nt.State{_, +gs, _, _, _}:
      Bool.pick(List<&2, Sp.Spot>, Nat.is_eq(u, 12n), [Sp.Spot{j, Nat.sub(Adr(Nt.Mem.get(gs, Nt.Reg.top())), j)}], Nil{})
    case _ _:
      Nil{}

def Fn.writes(f: Nt.Fn, +ws: Words(), +s: Nt.State) -> List<&2, Sp.Spot>:
  match f:
    case Nt.Fn.rt{u}:
      Rt.writes(u, ws, s)
    case Nt.Fn.def{_, _, _}:
      Nil{}

# a function without a mark
def entry.plain() -> {Fn.entry(Nt.Fn.rt{5n}, Nil{}, Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}) == Some{Entry{Nil{}, Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}}} : Maybe<&2, Entry>}:
  {==}
