import Base
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../impl.bend as Nt
import ./checked.bend as Ck

# A run that is refused pages only when there is no room
# ======================================================
#
# The engine of a run has its answers in a list (oks of the state), and a run alone does not know why one of them is a no. Fair says of each grow on the run that keeps the rule nr (./checked.bend), and of each one in the calls that it makes, that a no comes only when
# the host has less than room for the pages that are there and two times those that the code asks for. It is two times, and not one: the host may have given pages that the code has not counted yet, and the code asks for what is missing by its own count.
#
# room: the most pages of the host. For a run that stops in the middle each step of it counts, up to the end of the steps n.

def Words() -> Data:
  List<&2, Nt.Wd>

# for each x that m has
def Each(-A: Data, +m: Maybe<&2, A>, -f: A -> Type) -> Type:
  @+x: A -> @has: {m == Some{x} : Maybe<&2, A>} -> f(x)

def Each.made(+r: Nt.Made, -f: Nt.Wd -> Nt.State -> Type) -> Type:
  @+w: Nt.Wd -> @+s: Nt.State -> @has: {r == Nt.Made{w, s} : Nt.Made} -> f(w)(s)

def Each.ret(+r: Nt.Res, -f: Nt.Wd -> Nt.State -> Type) -> Type:
  @+w: Nt.Wd -> @+s: Nt.State -> @has: {r == Nt.Res.ret{w, s} : Nt.Res} -> f(w)(s)

def Each.num(+w: Maybe<&2, Nt.Wd>, -f: Nat -> Type) -> Type:
  @+k: Nat -> @has: {w == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>} -> f(k)

def Each.byte(+w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Type) -> Type:
  @+b: Word(8n) -> @has: {w == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>} -> f(b)

def Each.if(+b: Maybe<&2, Bool>, -F: Type, -G: Type) -> Type:
  (@yes: {b == Some{True{}} : Maybe<&2, Bool>} -> F) & (@no: {b == Some{False{}} : Maybe<&2, Bool>} -> G)

# the code asks for k pages more than p
def No.fair(oks: List<&2, Bool>, +room: Nat, +max: Nat, +p: Nat, +k: Nat) -> Data:
  match oks:
    case Con{False{}, _}:
      Gc.Alt(Gc.Lt(max, Nat.add(k, p)), Gc.Lt(room, Nat.add(p, Nat.add(k, k))))
    case _:
      Unit

def Grow.fair(s: Nt.State, +room: Nat, +k: Nat) -> Data:
  match s:
    case Nt.State{_, _, +pages, +max, +oks}:
      No.fair(oks, room, max, pages, k)

def Flat.fair(s: Nt.State, +room: Nat, +k: Nat) -> Data:
  match s:
    case Nt.State{+m, _, _, +max, +oks}:
      No.fair(oks, room, max, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), k)

def Fair(+nr: Ck.Rule, +room: Nat, n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Type:
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Each(Nt.Wd, Ck.State.exp(nr, s, e, ls), w => Fair(nr, room, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{+o, +x, +y, +h, +m}:
      Each.if(Ck.State.test(nr, s, o, x, y, ls), Fair(nr, room, n0, h, ls, s, fs), Fair(nr, room, n0, m, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Each(Words(), Ck.State.exps(nr, s, es, ls), ws => Each.made(Ck.State.cell(nr, s, t, ws), w => s2 => Fair(nr, room, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Each(Nat, Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Each(Nt.Wd, Ck.State.exp(nr, s, e, ls), w => Each(Nt.State, Ck.State.store(nr, s, b, w), s2 => Fair(nr, room, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Each(Nt.Wd, Ck.State.exp(nr, s, e, ls), w => Fair(nr, room, n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Each(Nt.Place, Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Each.byte(Ck.State.exp(nr, s, e, ls), b => Each(Nt.State, Ck.State.put(nr, s, q, b), s2 => Fair(nr, room, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Each.num(Ck.State.exp(nr, s, e, ls), k => Grow.fair(s, room, k) & Each.made(Nt.State.grow(s, k), w => s2 => Fair(nr, room, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Each(Nt.Wd, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Fair(nr, room, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Each(Nt.Wd, Ck.State.exp(nr, s, e, ls), w => Each(Nt.State, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Fair(nr, room, n0, d, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Each.num(Ck.State.exp(nr, s, e, ls), k => Flat.fair(s, room, k) & Each.made(Nt.State.flat.grow(s, k), w => s2 => Fair(nr, room, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Unit
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Each(Words(), Ck.State.exps(nr, s, es, ls), ws => Each(Nt.Ins, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
        (@plain: {Ck.Marked(nr, Nt.Fn.rt{f}) == False{} : Bool} -> Fair(nr, room, p, b, ws, s, fs)) &
          Each.ret(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Fair(nr, room, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      Each.if(Ck.State.test(nr, s, o, x, y, ls), Each(Nt.Wd, Ck.State.exp(nr, s, a, ls), w => Fair(nr, room, 0n, d, Nt.Wds.snoc(ls, w), s, fs)), Unit)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Each.if(Ck.State.test(nr, s, o, x, y, ls), Each(Nt.Wd, Ck.State.exp(nr, s, a, ls), w => Fair(nr, room, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs)),
        Each(Words(), Ck.State.exps(nr, s, es, ls), ws => Each(Nt.Ins, Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
          Fair(nr, room, p, b, ws, s, fs) & Each.ret(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Fair(nr, room, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Unit
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Each(Words(), Ck.State.exps(nr, s, es, ls), ws => Each(Nt.Ins, Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), b => Fair(nr, room, p, b, ws, s, fs)))
    case 0n Nt.Ins.goto{_, _}:
      Unit
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Each(Words(), Ck.State.exps(nr, s, es, ls), ws => Each(Nt.Wd, Ck.State.exp(nr, s, i, ls), x => Each(Nt.Ins, Nt.Fun.code(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws)), b => Fair(nr, room, p, b, ws, s, fs))))
    case _ Nt.Ins.ret{_}:
      Unit
    case _ Nt.Ins.trap{}:
      Unit
