# A state at the first call that is written down
# ==============================================
#
# Arrives of lanes_boots.bend, all of it, on buffers with the program of lanes_shown.bend, that begins at its function A with no frame below. The machine is at A, in the memory of one lane as Start of the first module makes it: 18 pages, the
# nursery and the old space where the layout has them, no cell. The first lane alone has words here: Arrives speaks of its view only.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/writes.bend as W
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/group.bend as Sl2
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_words.bend as Lw
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_real.bend as R
import ./lanes_real_code.bend as Rc
import ./lanes_jumps_real.bend as Jr
import ./lanes_show.bend as Sh
import ./lanes_shown.bend as Sn
import ./lanes_tasks_steps.bend as Ts
import ./lanes_all_proof.bend as P
import ./lanes_all_more.bend as Mo
import ./lanes_boots.bend as B
import ./lanes_real_offer.bend as Ro
import ./lanes_done_fives.bend as Fv5
import ../../../../Shared/proofs/u32_group.bend as Gr5
import ../../Shader/proofs/meaning.bend as Me5
import ../../Machine/proofs/group.bend as Sl5
import ../../Machine/proofs/writes.bend as W5
import ../../Machine/proofs/slice.bend as Sc5
import ../../Machine/proofs/first_view.bend as Fw5

def Nums() -> Lr.Nums:
  Ro.Nums()

def Marks() -> Lw.Marks():
  Ro.Marks()

def Lo(w: Nt.Wd) -> U32:
  Ro.Lo(w)

def Hi(w: Nt.Wd) -> U32:
  Ro.Hi(w)

def Raws(n: Nat, ws: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Ro.Raws(n, ws)

# the call of A
def Call() -> Ss.Call:
  Ss.Call.block{Sn.A(), Fl.Way.run{}, Fl.Val.nil{}, Nil{}}

def Begin() -> Fl.Step:
  Ss.Call.step(Sn.Bs(), Call())

# The memory: the bottom frame, how many frames the lane watches, and how many fewer than 64 words a collection keeps
# -------------------------------------------------------------------------------------------------------------------

def Zero() -> Nt.Wd:
  Nt.Wd.num{0n}

def Mem.s0() -> List<&2, Nt.Wd>:
  Raws(446n, [Ro.Kept()])

def Mem.s1() -> List<&2, Nt.Wd>:
  Con{Zero(), Raws(512n, Mem.s0())}

def Mem() -> List<&2, Nt.Wd>:
  Raws(2n, Con{Ro.Done(), Con{Nt.Wd.none{}, Raws(60n, Mem.s1())}})

def Root() -> S.Space:
  Sh.Space.empty(64n, 1024n, 1472n, 1024n, 1536n, U32.to_nat(147456), Nt.Wd.num{0n})

def Cs() -> S.Cells:
  B.One(Mem(), Root())

# The buffers
# -----------

def Control() -> Mm.Buffer:
  Mm.Buffer{512, Jr.Words(Ro.Join([Jr.Spot{2, 1000}, Jr.Spot{32, 18}, Jr.Spot{34, 18}, Jr.Spot{36, 1}, Jr.Spot{38, 1}, Jr.Spot{64, 338}, Jr.Spot{65, 68}, Jr.Spot{144, Lo(Ro.Bottom())}, Jr.Spot{145, Hi(Ro.Bottom())}], Ro.Join(Ro.Machine(0, 6), Ro.Regs(0, 8192, 8192, 11776, 12288, 1179648)))), Tr.Tree.none{}}

def Cells() -> Mm.Buffer:
  Mm.Buffer{294912, Jr.Words([Jr.Spot{4, Lo(Ro.Done())}, Jr.Spot{5, Hi(Ro.Done())}, Jr.Spot{6, Lo(Nt.Wd.none{})}, Jr.Spot{7, Hi(Nt.Wd.none{})}, Jr.Spot{2046, Lo(Ro.Kept())}, Jr.Spot{2047, Hi(Ro.Kept())}]), Tr.Tree.none{}}

def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 8}]), Tr.Tree.none{}}), 1, Cells()), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Control())

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def is.one(m: Maybe<&2, U32>, +x: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{y}:
      U32.is_eq(y, x)

# the word i of control is x
def Is(+i: U32, +x: U32) -> Bool:
  is.one(Me.Read(Bs(), 0, i), x)

def one(m: Maybe<&2, U32>, +x: U32, h: Yes(is.one(m, x))) -> {m == Some{x} : Maybe<&2, U32>}:
  match m h:
    case None{} z:
      Empty.absurd({None{} == Some{x} : Maybe<&2, U32>}, (%z : Bool.pick(Data, _, Empty, Unit); Unit{}))
    case Some{+y} e:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, x, Uw.u32.eq(y, x, e))

def reads(+i: U32, +x: U32, h: Yes(Is(i, x))) -> {Me.Read(Bs(), 0, i) == Some{x} : Maybe<&2, U32>}:
  one(Me.Read(Bs(), 0, i), x, h)

def at(+i: U32, +x: U32, e: Yes(Is(i, x))) -> {Me.Read(Bs(), 0, i) == Some{x} : Maybe<&2, U32>}:
  reads(i, x, e)

# the address a, at the place i of 64 bits
def adr(+i: Nat, +a: Nat, +x: U32, low: Cc.Low(a), e: {Cd.Low8(a) == x : U32}, h: Yes(Is((Ls.At(i)), x)), g: Yes(Is((U32.add(Ls.At(i), 1)), 0))) ->
  Ls.Has(Nums(), Nt.Wd.adr{a}, Bs(), 0, i):
  Cc.adr.has(Nums(), a, Bs(), i, low, ((%Equal.sym(U32, Cd.Low8(a), x, e) : {Me.Read(Bs(), 0, Ls.At(i)) == Some{_} : Maybe<&2, U32>}; at(Ls.At(i), x, h)), at(U32.add(Ls.At(i), 1), 0, g)))

def zero(+i: Nat, h: Yes(Is((Ls.At(i)), 0)), g: Yes(Is((U32.add(Ls.At(i), 1)), 0))) -> Ls.Has(Nums(), Nt.Wd.num{0n}, Bs(), 0, i):
  (0, (0, ((({==}, Unit{}), ({==}, {==})), (at(Ls.At(i), 0, h), at(U32.add(Ls.At(i), 1), 0, g)))))

# a word w at the place i of 64 bits
def word(+i: Nat, +w: Nt.Wd, k: Lr.Is(Nums(), w, Lo(w), Hi(w)), h: Yes(Is((Ls.At(i)), Lo(w))), g: Yes(Is((U32.add(Ls.At(i), 1)), Hi(w)))) -> Ls.Has(Nums(), w, Bs(), 0, i):
  (Lo(w), (Hi(w), (k, (at(Ls.At(i), Lo(w), h), at(U32.add(Ls.At(i), 1), Hi(w), g)))))

def Up(n: Nat, +i: Nat) -> Nat:
  match n:
    case 0n:
      i
    case 1n+p:
      Up(p, 1n+i)

# the memory has the n words from the word i on
def Mems(n: Nat, +i: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.and(Bool.and(Me.Has(Cells(), Ls.At(i)), Me.Has(Cells(), U32.add(Ls.At(i), 1))), Mems(p, 1n+i))

def Cell.value(+i: U32) -> U32:
  U32{Mm.Buffer.word(Cells(), i)}

def cell.some(q: Bool, +i: U32, e: {Me.Has(Cells(), i) == q : Bool}, h: Yes(q)) -> {Me.Read(Bs(), 1, i) == Some{Cell.value(i)} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Me.Has(Cells(), i), True{}, Equal.trans(Bool, Me.Has(Cells(), i), q, True{}, e, h)) : {Bool.pick(Maybe<&2, U32>, _, Some{Cell.value(i)}, None{}) == Some{Cell.value(i)} : Maybe<&2, U32>}
  {==}

def Words(+ws: List<&2, Nt.Wd>, +i: Nat) -> Data:
  Lw.Words(ws, Nums(), Marks(), Bs(), 1, i)

def raws(n: Nat, +i: Nat, +ws: List<&2, Nt.Wd>, +h: Yes(Mems(n, i)), k: Words(ws, Up(n, i))) -> Words(Raws(n, ws), i):
  match n:
    case 0n:
      k
    case 1n++p:
      +a = Me.Has(Cells(), Ls.At(i))
      +b = Me.Has(Cells(), U32.add(Ls.At(i), 1))
      +c = K.and.l(Bool.and(a, b), Mems(p, 1n+i), h)
      ((Cell.value(Ls.At(i)), (Cell.value(U32.add(Ls.At(i), 1)), (Unit{}, (cell.some(a, Ls.At(i), {==}, K.and.l(a, b, c)), cell.some(b, U32.add(Ls.At(i), 1), {==}, K.and.r(a, b, c)))))),
        raws(p, 1n+i, ws, K.and.r(Bool.and(a, b), Mems(p, 1n+i), h), k))

def mem.done() -> Lw.Has(Nums(), Marks(), Ro.Done(), Bs(), 1, 2n):
  (Lo(Ro.Done()), (Hi(Ro.Done()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==}))))

def mem.none() -> Lw.Has(Nums(), Marks(), Nt.Wd.none{}, Bs(), 1, 3n):
  (Lo(Nt.Wd.none{}), (Hi(Nt.Wd.none{}), ((({==}, Unit{}), ({==}, {==})), ({==}, {==}))))

def mem.kept(+i: Nat, h: W.Holds(Bs(), 1, Ls.At(i), Lo(Ro.Kept()), Hi(Ro.Kept()))) -> Lw.Has(Nums(), Marks(), Ro.Kept(), Bs(), 1, i):
  (Lo(Ro.Kept()), (Hi(Ro.Kept()), ((({==}, Unit{}), ({==}, {==})), h)))

def mem.zero(+i: Nat, h: W.Holds(Bs(), 1, Ls.At(i), 0, 0)) -> Lw.Has(Nums(), Marks(), Zero(), Bs(), 1, i):
  (0, (0, ((({==}, Unit{}), ({==}, {==})), h)))

def words.s0() -> Words(Mem.s0(), 577n):
  raws(446n, 577n, [Ro.Kept()], {==}, (mem.kept(1023n, ({==}, {==})), Unit{}))

def words.s1() -> Words(Mem.s1(), 64n):
  (mem.zero(64n, ({==}, {==})), raws(512n, 65n, Mem.s0(), {==}, words.s0()))

def memory() -> Words(Mem(), 0n):
  raws(2n, 0n, Con{Ro.Done(), Con{Nt.Wd.none{}, Raws(60n, Mem.s1())}}, {==}, (mem.done(), (mem.none(), raws(60n, 4n, Mem.s1(), {==}, words.s1()))))

# The call
# --------

def space() -> S.Space.at(Nums(), Bs(), Root()):
  ((adr(8n, 1024n, 8192, Rc.low(1024, 1024n, {==}, {==}), {==}, {==}, {==}),
    (adr(9n, 1472n, 11776, Rc.low(1472, 1472n, {==}, {==}), {==}, {==}, {==}),
    (adr(10n, 1536n, 12288, Rc.low(1536, 1536n, {==}, {==}), {==}, {==}, {==}),
    (adr(11n, 1600n, 12800, Rc.low(1600, 1600n, {==}, {==}), {==}, {==}, {==}),
    (adr(12n, 1536n, 12288, Rc.low(1536, 1536n, {==}, {==}), {==}, {==}, {==}),
    (adr(13n, 1600n, 12800, Rc.low(1600, 1600n, {==}, {==}), {==}, {==}, {==}),
    (adr(14n, U32.to_nat(147456), 1179648, Rc.low(147456, U32.to_nat(147456), {==}, {==}), {==}, {==}, {==}),
    (zero(15n, {==}, {==}), Unit{})))))))),
    (adr(20n, 1024n, 8192, Rc.low(1024, 1024n, {==}, {==}), {==}, {==}, {==}), (adr(21n, 1536n, 12288, Rc.low(1536, 1536n, {==}, {==}), {==}, {==}, {==}), (zero(22n, {==}, {==}),
      (adr(25n, 1472n, 11776, Rc.low(1472, 1472n, {==}, {==}), {==}, {==}, {==}), adr(27n, 1024n, 8192, Rc.low(1024, 1024n, {==}, {==}), {==}, {==}, {==}))))))

def flats() -> Ah.Flats(Mem(), N.Pages.most()):
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==}))))))

def arrays() -> S.Arrays.at(0n, Nums(), Bs(), Mem(), Root()):
  (((Unit{}, (1n, ({==}, ({==}, ({==}, ((at(36, 1, {==}), at(37, 0, {==})), (at(38, 1, {==}), at(39, 0, {==})))))))), Unit{}),
    (18n, ({==}, (18n, ({==}, ({==}, ({==}, ((at(32, 18, {==}), at(33, 0, {==})), (at(34, 18, {==}), at(35, 0, {==}))))))))))

# the one word of the call is the bottom frame
def Args() -> List<&2, Nt.Wd>:
  [Ro.Bottom()]

def args() -> Ls.Words(Args(), Nums(), Bs(), 0, 72n):
  (word(72n, Ro.Bottom(), (({==}, Unit{}), ({==}, {==})), {==}, {==}), Unit{})

def holds() -> S.Holds.all(Mem(), S.Space.lay(Root()), Nil{}, Ss.Call.trees(Call()), Args()):
  (Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}}))))}, Unit{})

def call() -> N.Call.at(Nums(), Marks(), 4n, 0n, Call(), Ro.Bottom(), Ro.Cpu(6), Bs(), Cs(), Root()):
  (False{}, (5, (Args(), (({==}, ({==}, {==})), ({==}, ({==}, (args(), (({==}, holds()), (memory(), (space(), ((({==}, {==}), ((at(57, 0, {==}), Unit{}), adr(28n, 1536n, 12288, Rc.low(1536, 1536n, {==}, {==}), {==}, {==}, {==}))), (arrays(), (flats(), ({==}, ((at(0, 0, {==}), at(5, 0, {==})), ((305, (True{}, ({==}, (at(64, 338, {==}), at(65, 68, {==}))))), Unit{}))))))))))))))))

def cells() -> S.Cells.fine(Ro.Layout(), Cs()):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{}), (({==}, (Unit{}, (Unit{}, Unit{}))), {==}))

def places() -> N.Cells.real(Ro.Layout(), Bs(), Cs()):
  (({==}, ({==}, ({==}, Unit{}))), (294912, ({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))

# the watched frames, the nursery and the old space do not meet
def order() -> N.Spaces.order([S.Lane{0n, Root()}], Ro.Layout()):
  (({==}, {==}), Unit{})

# the bottom frame is in the memory of the module
def told() -> Se.Cells.told(Nums(), Marks(), Bs(), Cs()):
  ((mem.done(), (mem.none(), Unit{})), Unit{})

# THE STATE: all that Arrives says
def arrives() -> B.Arrives(Ro.Prog(), Ro.Fix(), Begin(), Ro.Cpu(6), Bs()):
  (Call(), ((0n, {==}), (Unit{}, (({==}, {==}), (at(0, 0, {==}), ((at(480, 0, {==}), at(481, 0, {==})), (Mem(), (Root(), (Ro.Bottom(),
    (call(), ((cells(), (places(), told())), ((order(), (({==}, (0n, ({==}, ({==}, {==})))), (0, (at(433, 0, {==}), ({==}, {==}))))), (((18n, ({==}, ({==}, {==}))), ({==}, Unit{})), (({==}, (Nil{}, (Unit{}, Unit{}))), ({==}, ({==}, {==}))))))))))))))))

# the words of control, when 0 is written into the word 5, which has it already
def fives(n: Nat, +m: Mm.Buffers, +i5: W5.In(m, 0, 5), +h: S.Control.is(m, 5, 0)) -> Sc5.Words.same(n, Fv5.Put(m, 0), m, Gr5.U(0n)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ((%Equal.sym(U32, U32.add(Gr5.U(0n), Gr5.U(p)), Gr5.U(p), Fw5.zero.add(Gr5.U(p))) : {Me5.Read(Fv5.Put(m, 0), 0, Gr5.U(p)) == Me5.Read(m, 0, _) : Maybe<&2, U32>};
        Equal.sym(Maybe<&2, U32>, Me5.Read(m, 0, Gr5.U(p)), Me5.Read(Fv5.Put(m, 0), 0, Gr5.U(p)), Fv5.same(U32.is_eq(Gr5.U(p), 5), m, 0, Gr5.U(p), {==}, i5, h))), fives(p, m, i5, h))

def five() -> B.Fives(N.Prog.two(Ro.Prog()), Bs(), Bs()):
  (0, (fives(Sl5.Slice.size(N.Prog.two(Ro.Prog())), Bs(), (512, ({==}, {==})), at(5, 0, {==})), ({==}, ({==}, ({==}, {==})))))

# the first lane has not found that it is short
def short.word() -> S.Link.is(Bs(), N.Prog.two(Ro.Prog()), G.At.short(), 0):
  at(U32.add(Gr5.U(Sl5.Slice.links(N.Prog.two(Ro.Prog()))), G.At.short()), 0, {==})

def short() -> B.Short.exact(N.Prog.two(Ro.Prog()), Bs()):
  (0, (short.word(), Inl{{==}}))

# and it came there with no step since then
def came() -> B.Came(True{}, Ro.Prog(), Ro.Fix(), Begin(), Ro.Cpu(6), Bs()):
  (({==}, ((18, (294912, (at(34, 18, {==}), ({==}, ({==}, (18, (({==}, {==}), {==}))))))), ((8192, (at(40, 8192, {==}), {==})), short()))), (Ro.Cpu(6), (Bs(), (({==}, (Bs(), (five(), (Nil{}, (Nil{}, (({==}, Inl{{==}}), ({==}, ({==}, {==})))))))), arrives()))))
