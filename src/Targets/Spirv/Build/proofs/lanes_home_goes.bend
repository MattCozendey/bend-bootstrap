# lanes: the way back gives the state
# ===================================
#
# Aside.law of lanes_home_aside.bend says N.Root.aside from three things. This law gives them, from the state in which the host refused memory (Stand) and the turn with Back.go (lanes_home_kept.bend). m is a memory whose words are there: of it only the bottom
# frame and the words between the start of the old space and the word b count, which no lane writes since the checkpoint.

import Base
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/fetch.bend as Fe
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tu
import ./lanes_boots_act.bend as Boa
import ./lanes_clean_code.bend as Cc
import ./lanes_ground.bend as Eg
import ./lanes_home.bend as Hm
import ./lanes_home_kept.bend as Hk
import ./lanes_loads.bend as Lo
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw

# The state before
# ----------------

# the memory did not get smaller since the checkpoint. e: how many words it has now
def Ends(h: Ss.Here, +e: Nat) -> Data:
  match h:
    case Ss.Here{_, Gc.Regs{_, _, _, _, _, _, e0, _}, _, _, _}:
      Gc.Le(e0, e)

# the words of the checkpoint are in the memory. f: the word of the arrays
def Cells(+nn: Lr.Nums, +ms: Lw.Marks(), +y: Rt.Layout, +b: Nat, +m: H.Mem(), +f: Nt.Wd, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Lw.Has(nn, ms, f, bs, 1, 1n), Gc.And(Lw.Has(nn, ms, Nt.Mem.get(m, 2n), bs, 1, 2n), Lw.Has(nn, ms, Nt.Mem.get(m, 3n), bs, 1, 3n))), Lw.Words(Hp.Mem.words(Eg.Below(y, b), m, Rt.Layout.old(y)), nn, ms, bs, 1, Rt.Layout.old(y)))

def Zeros(js: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      Gc.And(S.Control.is(bs, j, 0), Zeros(rest, bs))

# the high halves of the registers, and the words of N.Calm. Back.go writes the two of to and full (23 and 27) itself
def Highs() -> List<&2, U32>:
  [1, 5, 17, 19, 21, 25, 41, 43, 45, 51, 55, 57]

# the word of the arrays, when they are empty: a is where they end, or 0, and p how many pages they have. ws: the words that the arrays left behind these seven. The way back does not write them, and most are not 0
def Blank(+a: Nat, +p: Nat, +ws: List<&2, Nt.Wd>) -> Nt.Wd:
  Nt.Wd.flat{Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{a}, Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{0n}, ws}}}}}}}, p}

def Arrays.words(flat: Bool, +nn: Lr.Nums, +f: Nt.Wd, +bs: Mm.Buffers) -> Data:
  match flat:
    case False{}:
      Ls.Arrays(f, nn, bs)
    case True{}:
      Hp.Ex(Nat, a => Hp.Ex(Nat, p => Hp.Ex(List<&2, Nt.Wd>, ws => Gc.And({f == Blank(a, p, ws) : Nt.Wd}, Gc.And(Gc.And({Nu.fits(Nms.n31(), Nat.add(List.length(&2, Nt.Wd, ws), 8n)) == True{} : Bool}, Ls.Words(ws, nn, bs, 2, 7n)), Gc.And(Ls.Has(nn, Nt.Wd.num{a}, bs, 2, 1n), Ls.Counts(Lr.Nums.has_host(nn), bs, 2, 18n, p)))))))

# f: this word after the way back. With arrays only their end and their pages stay. Without, all stays
def Arrays(flat: Bool, +nn: Lr.Nums, +max: Nat, +f: Nt.Wd, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(As.Flat.is(f, Nil{}, max), As.Flat.is(f, Nil{}, N.Pages.most())), Gc.And(Arrays.words(flat, nn, f, bs), S.Arrays.zero(bs, f)))

# the words that the turn leaves, but for those of the checkpoint. p: the pages of the memory
def Rest(+flat: Bool, +nn: Lr.Nums, +max: Nat, +y: Rt.Layout, +tp: Nat, +two: Nat, +b: Nat, +e: Nat, +p: Nat, +next: Nt.Wd, +f: Nt.Wd, +bs: Mm.Buffers) -> Data:
  Gc.And(Zeros(Highs(), bs), Gc.And(Gc.And(Gc.And({e == Nat.mul(p, N.Page.words()) : Nat}, Gc.Le(b, e)), Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most()))), Gc.And(Gc.And(Ls.Has(nn, Nt.Wd.adr{e}, bs, 0, 14n), Ls.Counts(True{}, bs, 1, 16n, p)),
    Gc.And(Ls.Has(nn, next, bs, 0, 15n), Gc.And(Arrays(flat, nn, max, f, bs), Gc.And(Gc.And({Me.Read(bs, 1, 129) == Some{0} : Maybe<&2, U32>}, {Me.Read(bs, 1, 2047) == Some{0} : Maybe<&2, U32>}),
      Gc.And(Gc.And(N.Scan.none(bs, two), S.Link.is(bs, two, G.At.asks(), 0)), Gc.And(N.Class.now(bs, two), Gc.And(Fr.Room(bs, tp), N.Ground.frame(0n, nn, tp, bs))))))))))

# what the module has for the call: at the place fw of its function the number ar of its words, and at z the function that loads them
def Loader(+nn: Lr.Nums, +tp: Nat, +fw: U32, +ar: U32, +k: Nat, +z: U32, +kc: U32, +bs: Mm.Buffers) -> Data:
  Gc.And(Fe.At(bs, 3, fw, ar), Gc.And({1n+k == U32.to_nat(ar) : Nat}, Gc.And(Gc.And(Gc.Le(3n, tp), Gc.And(Gc.Le(U32.to_nat(ar), tp), Gc.Le(U32.to_nat(ar), 41n))), Bl.Block(Lo.Code(k, 0n, ar), nn, bs, U32.add(z, 1), kc))))

# STATEMENT. ep: the epoch before
def Goes.law() -> Type:
  @+flat: Bool -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+n: U32 -> @+tb: U32 -> @+i: U32 -> @+z: U32 -> @+le: U32 -> @+g: N.Prog -> @+q: Ss.Fix -> @+c: Ss.Call -> @+b: Nat -> @+m: H.Mem() -> @+e: Nat -> @+p: Nat -> @+next: Nt.Wd -> @+f: Nt.Wd -> @+h: Ss.Here -> @+a: Nat -> @+fw: U32 -> @+ws: H.Mem() -> @+ar: U32 -> @+k: Nat -> @+kc: U32 -> @+ep: U32 ->
    {N.Prog.layout(g) == Tu.layout() : Rt.Layout} -> {Eg.Fix.layout(q) == N.Prog.layout(g) : Rt.Layout} -> Boa.Fits(N.Prog.two(g)) -> {N.Prog.nums(g) == Lw.Marked(N.Prog.nums(g), Hm.Prog.marks(g)) : Lr.Nums} -> {N.Prog.two(g) == Nat.double(Hm.Prog.top(g)) : Nat} ->
      Hk.Ready(flat, vs, bs, N.Prog.two(g), n, tb, i, z, le) -> S.Link.is(bs, N.Prog.two(g), G.At.epoch(), ep) -> Eg.Kept(q, N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), m, bs, c, b, h, a, fw, ws) -> Eg.Sure(N.Prog.layout(g), m, b, h, a, ws) -> {List.length(&2, Nt.Wd, ws) == U32.to_nat(ar) : Nat} -> Ends(h, e) ->
        Cells(N.Prog.nums(g), Hm.Prog.marks(g), N.Prog.layout(g), b, m, f, bs) -> Rest(flat, N.Prog.nums(g), Ss.Fix.max(q), N.Prog.layout(g), Hm.Prog.top(g), N.Prog.two(g), b, e, p, next, f, bs) -> Loader(N.Prog.nums(g), Hm.Prog.top(g), fw, ar, k, z, kc, bs) ->
          Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And(Hk.Runs(flat, vs, bs, N.Prog.two(g), n, tb, i, z, le, cs, ds), N.Root.aside.far(None{}, g, q, U32.add(ep, 1), c, b, ds))))
