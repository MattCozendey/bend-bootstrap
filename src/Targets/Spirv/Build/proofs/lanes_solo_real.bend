# lanes: a real state in which the premises of Host.law hold for the first module
# ===============================================================================
#
# As lanes_boots_real.bend, with the same program, but with 4194304 turns in each dispatch: so the program ends in its 22nd dispatch, when the first module still runs. These are the words of control that are not 0 after it. The words 46
# and 47, where Wait.shader counts and keeps, are not here, as the law speaks of the machine without them. Behind the machine all words are 0, and so are the slices of the other lanes. The Way has one step left.

import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/frames.bend as Fr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sw
import ../../../../Shared/proofs/nat.bend as Na
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_jumps_real.bend as Jr
import ./lanes_real_offer.bend as Lo
import ./lanes_boots.bend as B
import ../../Link/proofs/rel.bend as Rel
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as H
import ./lanes_solo.bend as So
import ./lanes_solo_host.bend as Sh
import ./lanes_boots_real.bend as Lr

# The words
# ---------

def Two() -> Nat:
  98n

def Spots() -> List<&2, Jr.Spot>:
  [Jr.Spot{0, 6}, Jr.Spot{2, 4194303}, Jr.Spot{3, 1350}, Jr.Spot{4, 1350}, Jr.Spot{6, 316}, Jr.Spot{7, 64}, Jr.Spot{8, 113}, Jr.Spot{10, 4294967295}, Jr.Spot{16, 1719936}, Jr.Spot{18, 2104832},
    Jr.Spot{20, 2105344}, Jr.Spot{22, 3591840}, Jr.Spot{24, 2746144}, Jr.Spot{26, 3110736}, Jr.Spot{28, 10551296}, Jr.Spot{30, 2105352}, Jr.Spot{31, 1376}, Jr.Spot{32, 161}, Jr.Spot{34, 161}, Jr.Spot{36, 1},
    Jr.Spot{38, 1}, Jr.Spot{40, 8192}, Jr.Spot{42, 2105344}, Jr.Spot{50, 2104832}, Jr.Spot{52, 1}, Jr.Spot{54, 8192}, Jr.Spot{56, 2105344}, Jr.Spot{64, 276}, Jr.Spot{65, 64}, Jr.Spot{66, 38177},
    Jr.Spot{67, 211}, Jr.Spot{68, 34183}, Jr.Spot{69, 309}, Jr.Spot{70, 33783}, Jr.Spot{71, 407}, Jr.Spot{72, 57201}, Jr.Spot{73, 505}, Jr.Spot{74, 33696}, Jr.Spot{75, 554}, Jr.Spot{128, 1},
    Jr.Spot{130, 8192}, Jr.Spot{132, 2}, Jr.Spot{134, 2746144}, Jr.Spot{135, 4}, Jr.Spot{136, 4}, Jr.Spot{226, 1}, Jr.Spot{228, 8192}, Jr.Spot{230, 3}, Jr.Spot{232, 2746144}, Jr.Spot{233, 4},
    Jr.Spot{234, 4}, Jr.Spot{325, 695514640}, Jr.Spot{326, 2746144}, Jr.Spot{333, 695514640}, Jr.Spot{334, 24088}, Jr.Spot{335, 42880}, Jr.Spot{336, 1719560}, Jr.Spot{337, 1632}, Jr.Spot{338, 3069719461}, Jr.Spot{339, 2192},
    Jr.Spot{340, 4162457811}, Jr.Spot{341, 2192}, Jr.Spot{342, 2937209976}, Jr.Spot{343, 2192}, Jr.Spot{344, 1642078158}, Jr.Spot{345, 2192}, Jr.Spot{346, 329377656}, Jr.Spot{347, 2192}, Jr.Spot{348, 903717595}, Jr.Spot{349, 2192},
    Jr.Spot{350, 658775147}, Jr.Spot{351, 2192}, Jr.Spot{352, 4255191667}, Jr.Spot{353, 2192}, Jr.Spot{354, 1858804867}, Jr.Spot{355, 2192}, Jr.Spot{356, 1649593068}, Jr.Spot{357, 2192}, Jr.Spot{358, 13865}, Jr.Spot{359, 26497},
    Jr.Spot{360, 31837}, Jr.Spot{361, 18304}, Jr.Spot{362, 3}, Jr.Spot{363, 2192}, Jr.Spot{364, 8648}, Jr.Spot{365, 1632}, Jr.Spot{366, 8264}, Jr.Spot{367, 744975858}, Jr.Spot{423, 695514640}, Jr.Spot{424, 16},
    Jr.Spot{425, 1568}, Jr.Spot{427, 695514640}, Jr.Spot{428, 2746144}, Jr.Spot{430, 16}, Jr.Spot{431, 1568}, Jr.Spot{432, 14182}, Jr.Spot{433, 26498}, Jr.Spot{434, 1719768}, Jr.Spot{435, 1632}, Jr.Spot{436, 1942359800},
    Jr.Spot{437, 2192}, Jr.Spot{438, 2920377434}, Jr.Spot{439, 2192}, Jr.Spot{440, 1771598906}, Jr.Spot{441, 2192}, Jr.Spot{442, 2234727989}, Jr.Spot{443, 2192}, Jr.Spot{444, 1681395621}, Jr.Spot{445, 2192}, Jr.Spot{446, 823219045},
    Jr.Spot{447, 2192}, Jr.Spot{448, 1578657237}, Jr.Spot{449, 2192}, Jr.Spot{450, 4091500182}, Jr.Spot{451, 2192}, Jr.Spot{452, 1536279478}, Jr.Spot{453, 2192}, Jr.Spot{454, 3178357636}, Jr.Spot{455, 2192}, Jr.Spot{456, 14182},
    Jr.Spot{457, 26498}, Jr.Spot{458, 31837}, Jr.Spot{459, 18304}, Jr.Spot{460, 7}, Jr.Spot{461, 2192}, Jr.Spot{462, 8672}, Jr.Spot{463, 1632}, Jr.Spot{465, 926443664}, Jr.Spot{520, 2426120}, Jr.Spot{522, 520},
    Jr.Spot{526, 3110736}, Jr.Spot{532, 524288}, Jr.Spot{538, 40092}, Jr.Spot{540, 3591840}, Jr.Spot{542, 65536}, Jr.Spot{618, 2426080}, Jr.Spot{620, 5}, Jr.Spot{622, 26}, Jr.Spot{624, 3110736}, Jr.Spot{626, 2105344},
    Jr.Spot{628, 3591840}, Jr.Spot{634, 524594}, Jr.Spot{716, 2746120}, Jr.Spot{718, 12628}, Jr.Spot{719, 26496}, Jr.Spot{720, 2425408}, Jr.Spot{721, 1632}, Jr.Spot{722, 2425408}, Jr.Spot{724, 2746136}, Jr.Spot{728, 2426112},
    Jr.Spot{730, 3066288}, Jr.Spot{814, 2746136}, Jr.Spot{816, 5}, Jr.Spot{817, 2064}, Jr.Spot{818, 2746144}, Jr.Spot{820, 2746120}, Jr.Spot{822, 2746088}, Jr.Spot{826, 2426120}, Jr.Spot{828, 3066304}, Jr.Spot{912, 2746136},
    Jr.Spot{914, 5}, Jr.Spot{915, 2064}, Jr.Spot{916, 3}, Jr.Spot{918, 2746120}, Jr.Spot{920, 2746120}, Jr.Spot{921, 1632}, Jr.Spot{922, 2746096}, Jr.Spot{924, 3066888}, Jr.Spot{1010, 2746096}, Jr.Spot{1012, 1895856},
    Jr.Spot{1013, 744975858}, Jr.Spot{1014, 1895856}, Jr.Spot{1016, 2746104}, Jr.Spot{1018, 2746104}, Jr.Spot{1019, 744975858}, Jr.Spot{1020, 2746112}, Jr.Spot{1108, 1895856}, Jr.Spot{1109, 744975858}, Jr.Spot{1110, 3597918476}, Jr.Spot{1111, 2192},
    Jr.Spot{1112, 2}, Jr.Spot{1114, 2746104}, Jr.Spot{1116, 2746104}, Jr.Spot{1117, 744975858}, Jr.Spot{1120, 3066696}, Jr.Spot{1206, 2106024}, Jr.Spot{1208, 3066920}, Jr.Spot{1304, 2105800}, Jr.Spot{1306, 3066696}, Jr.Spot{1308, 4},
    Jr.Spot{1312, 3066728}, Jr.Spot{1402, 2105832}, Jr.Spot{1404, 3066728}]

def Size() -> U32:
  229376

def Control() -> Mm.Buffer:
  Mm.Buffer{Size(), Jr.Words(Spots()), Tr.Tree.none{}}

def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 98}]), Tr.Tree.none{}}), 1, Mm.Buffer{2637824, Tr.Tree.none{}, Tr.Tree.none{}}), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Control())

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Is(+i: U32, +x: U32) -> Bool:
  Lo.is.one(Me.Read(Bs(), 0, i), x)

def Start(+l: Nat) -> U32:
  Gr.U(Nat.mul(l, 3392n))

# The slices
# ----------

def fits() -> A.Fits(Two()):
  {==}

def Value(+i: U32) -> U32:
  U32{Mm.Buffer.word(Control(), i)}

def some(q: Bool, +i: U32, e: {Me.Has(Control(), i) == q : Bool}, h: Yes(q)) -> {Me.Read(Bs(), 0, i) == Some{Value(i)} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Me.Has(Control(), i), True{}, Equal.trans(Bool, Me.Has(Control(), i), q, True{}, e, h)) : {Bool.pick(Maybe<&2, U32>, _, Some{Value(i)}, None{}) == Some{Value(i)} : Maybe<&2, U32>}
  {==}

def most() -> Gc.Le(Nat.mul(64n, 3392n), U32.to_nat(Size())):
  {==}

# control has the word p of the slice l
def has(+l: Nat, +p: Nat, +hl: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, 3392n)) -> Yes(Me.Has(Control(), U32.add(Start(l), Gr.U(p)))):
  +i = Nat.add(Nat.mul(l, 3392n), p)
  +in = {A.inside(l, p, 3392n, hl, hp) : Gc.Le(1n+i, Nat.mul(64n, 3392n))}
  +f30 = Nm.fits.le(Nu.n30(), i, Nat.mul(64n, 3392n), K.lt.weak(i, Nat.mul(64n, 3392n), K.le.lt(i, Nat.mul(64n, 3392n), in)), fits())
  %Equal.sym(U32, U32.add(Gr.U(Nat.mul(l, 3392n)), Gr.U(p)), Gr.U(i), Gr.add.nat(Nat.mul(l, 3392n), p)) : Yes(Me.Has(Control(), _))
  K.and.i(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), Size()), Fr.lt.pow30(i, f30), H.before.size(i, Size(), K.le.lt(i, U32.to_nat(Size()), K.le.trans(1n+i, Nat.mul(64n, 3392n), U32.to_nat(Size()), in, most()))))

def there(n: Nat, +l: Nat, +hl: Gc.Le(1n+l, 64n), +hn: Gc.Le(n, 3392n)) -> Sw.Words.there(n, Bs(), Start(l)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +i = U32.add(Start(l), Gr.U(p))
      ((Value(i), some(Me.Has(Control(), i), i, {==}, has(l, p, hl, hn))), there(p, l, hl, K.lt.weak(p, 3392n, K.le.lt(p, 3392n, hn))))

def V(+l: Nat) -> Mm.Buffers:
  Sw.Of(Bs(), Start(l), 3392n)

def view(+l: Nat, +hl: Gc.Le(1n+l, 64n)) -> S.View.of(Bs(), l, Two(), V(l)):
  Sw.view(Bs(), Start(l), 3392n, {==}, {==}, there(3392n, l, hl, K.le.refl(3392n)))

# the word p of the slice l, by a test on control
def at(+l: Nat, +p: Nat, +x: U32, +hl: Gc.Le(1n+l, 64n), +hp: Yes(Nat.is_lt(p, 3392n)), e: Yes(Is(U32.add(Start(l), Gr.U(p)), x))) -> {Me.Read(V(l), 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(V(l), 0, Gr.U(p)), Me.Read(Bs(), 0, U32.add(Start(l), Gr.U(p))), Some{x}, Sc.words.at(3392n, V(l), Bs(), Start(l), p, hp, K.p2.fst(Sc.Words.same(3392n, V(l), Bs(), Start(l)), K.P2({W.Size(V(l), 0) == Some{Gr.U(3392n)} : Maybe<&2, U32>}, Sc.Shared.same(V(l), Bs())), view(l, hl))),
    Lo.one(Me.Read(Bs(), 0, U32.add(Start(l), Gr.U(p))), x, e))

# the link c of the slice l is x, as control says
def T(+l: Nat, +c: Nat, +x: U32) -> Bool:
  Is(U32.add(Start(l), Gr.U(Nat.add(3264n, c))), x)

def link(+l: Nat, +c: Nat, +x: U32, +hl: Gc.Le(1n+l, 64n), +hc: Yes(Nat.is_lt(c, 128n)), e: Yes(T(l, c, x))) -> S.Link.is(V(l), Two(), Gr.U(c), x):
  %Equal.sym(U32, U32.add(Gr.U(3264n), Gr.U(c)), Gr.U(Nat.add(3264n, c)), Gr.add.nat(3264n, c)) : {Me.Read(V(l), 0, _) == Some{x} : Maybe<&2, U32>}
  at(l, Nat.add(3264n, c), x, hl, hc, e)

# The lanes
# ---------

def Low(+l: Nat) -> Data:
  Gc.Le(1n+l, 64n)

def Names() -> Rel.Nums:
  N.Prog.nums(Lo.Prog())

# the words of the lane l that the machine keeps at 0
def Nulls(ps: List<&2, Nat>, +l: Nat) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+p, rest}:
      (Nat.is_lt(p, 3392n) && Is(U32.add(Start(l), Gr.U(p)), 0)) && Nulls(rest, l)

def nulls(ps: List<&2, Nat>, +l: Nat, +hl: Low(l), +h: Yes(Nulls(ps, l))) -> A.Zeros(ps, V(l)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      +a = K.and.l(Nat.is_lt(p, 3392n) && Is(U32.add(Start(l), Gr.U(p)), 0), Nulls(rest, l), h)
      ((%Equal.sym(U32, U32.from_nat(p), Gr.U(p), Nm.u32.from(p)) : {Me.Read(V(l), 0, _) == Some{0} : Maybe<&2, U32>}; at(l, p, 0, hl, K.and.l(Nat.is_lt(p, 3392n), Is(U32.add(Start(l), Gr.U(p)), 0), a), K.and.r(Nat.is_lt(p, 3392n), Is(U32.add(Start(l), Gr.U(p)), 0), a))), nulls(rest, l, hl, K.and.r(Nat.is_lt(p, 3392n) && Is(U32.add(Start(l), Gr.U(p)), 0), Nulls(rest, l), h)))

def blank(+l: Nat, +hl: Low(l), +h: Yes(Nulls(A.Halves(), l))) -> A.Blank(Names(), V(l)):
  A.blank.zero(Names(), V(l), nulls(A.Halves(), l, hl, h))

def Rested(+l: Nat) -> Data:
  Sigma<&2, &2, Mm.Buffers, v => Gc.And(Gc.And(S.View.of(Bs(), l, Two(), v), A.Sound(Names(), v)), Gc.Alt(Gc.And(Sigma<&2, &2, U32, x => Gc.And(S.Link.is(v, Two(), G.At.epoch(), x), S.Yes(U32.is_lt(x, 0)))>, A.Made(v, Two(), 0)), Gc.And(S.Link.is(v, Two(), G.At.epoch(), 0), A.Rests(v, Two(), 0))))>

# its status is 0, and those words
def Calm(+l: Nat) -> Bool:
  Is(U32.add(Start(l), Gr.U(0n)), 0) && Nulls(A.Halves(), l)

# the words of the lane that count are 0
def Old(+l: Nat) -> Bool:
  Nat.is_le(1n+l, 64n) && (Calm(l) && (T(l, 47n, 0) && (T(l, 104n, 0) && (T(l, 17n, 0) && (T(l, 44n, 0) && (T(l, 45n, 0) && ((T(l, 86n, 0) && T(l, 87n, 0)) && (T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 0)))))))))

def Olds(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Old(1n+p) && Olds(p)

def nine(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +h: Bool, +i: Bool, +j: Bool, +x: Yes(a && (b && (c && (d && (e && (f && (g && (h && (i && j)))))))))) -> Gc.And(Gc.And(Yes(a), Gc.And(Yes(b), Yes(c))), Gc.And(Gc.And(Yes(d), Gc.And(Yes(e), Yes(f))), Gc.And(Gc.And(Yes(g), Yes(h)), Gc.And(Yes(i), Yes(j))))):
  +x1 = K.and.r(a, b && (c && (d && (e && (f && (g && (h && (i && (j)))))))), x)
  +x2 = K.and.r(b, c && (d && (e && (f && (g && (h && (i && (j))))))), x1)
  +x3 = K.and.r(c, d && (e && (f && (g && (h && (i && (j)))))), x2)
  +x4 = K.and.r(d, e && (f && (g && (h && (i && (j))))), x3)
  +x5 = K.and.r(e, f && (g && (h && (i && (j)))), x4)
  +x6 = K.and.r(f, g && (h && (i && (j))), x5)
  +x7 = K.and.r(g, h && (i && (j)), x6)
  +x8 = K.and.r(h, i && (j), x7)
  ((K.and.l(a, b && (c && (d && (e && (f && (g && (h && (i && (j)))))))), x), (K.and.l(b, c && (d && (e && (f && (g && (h && (i && (j))))))), x1), K.and.l(c, d && (e && (f && (g && (h && (i && (j)))))), x2))), ((K.and.l(d, e && (f && (g && (h && (i && (j))))), x3), (K.and.l(e, f && (g && (h && (i && (j)))), x4), K.and.l(f, g && (h && (i && (j))), x5))), ((K.and.l(g, h && (i && (j)), x6), K.and.l(h, i && (j), x7)), (K.and.l(i, j, x8), K.and.r(i, j, x8)))))

# control itself has the link c of the first lane
def first(+c: U32, +x: U32, e: Yes(Is(U32.add(3264, c), x))) -> S.Link.is(Bs(), Two(), c, x):
  Lo.one(Me.Read(Bs(), 0, U32.add(3264, c)), x, e)

# another lane has no work, and the other bank is not used
def old.of(+l: Nat, x: Gc.And(Gc.And(Yes(Nat.is_le(1n+l, 64n)), Gc.And(Yes(Calm(l)), Yes(T(l, 47n, 0)))), Gc.And(Gc.And(Yes(T(l, 104n, 0)), Gc.And(Yes(T(l, 17n, 0)), Yes(T(l, 44n, 0)))), Gc.And(Gc.And(Yes(T(l, 45n, 0)), Yes(T(l, 86n, 0) && T(l, 87n, 0))), Gc.And(Yes(T(l, 48n, 0)), Yes(Is(U32.add(3264, U32.add(90, S.Class(l))), 0))))))) -> Gc.And(Rested(l), S.Bank.of(Bs(), Two(), 0, l)):
  ((+hl, (+b, c)), ((d, (e, f)), ((g, +m), (i, j)))) = x
  ((V(l), ((view(l, hl), (at(l, 0n, 0, hl, {==}, K.and.l(Is(U32.add(Start(l), Gr.U(0n)), 0), Nulls(A.Halves(), l), b)), blank(l, hl, K.and.r(Is(U32.add(Start(l), Gr.U(0n)), 0), Nulls(A.Halves(), l), b)))), Inr{(link(l, 47n, 0, hl, {==}, c), (Inl{link(l, 87n, 0, hl, {==}, K.and.r(T(l, 86n, 0), T(l, 87n, 0), m))}, (link(l, 104n, 0, hl, {==}, d), ((link(l, 17n, 0, hl, {==}, e), (link(l, 44n, 0, hl, {==}, f), link(l, 45n, 0, hl, {==}, g))), (0, (link(l, 86n, 0, hl, {==}, K.and.l(T(l, 86n, 0), T(l, 87n, 0), m)), {==}))))))})),
    (V(l), (view(l, hl), (0, (0, (link(l, 48n, 0, hl, {==}, i), (first(U32.add(90, S.Class(l)), 0, j), {==})))))))

def old(+l: Nat, +h: Yes(Old(l))) -> Gc.And(Rested(l), S.Bank.of(Bs(), Two(), 0, l)):
  old.of(l, nine(Nat.is_le(1n+l, 64n), Calm(l), T(l, 47n, 0), T(l, 104n, 0), T(l, 17n, 0), T(l, 44n, 0), T(l, 45n, 0), T(l, 86n, 0) && T(l, 87n, 0), T(l, 48n, 0), Is(U32.add(3264, U32.add(90, S.Class(l))), 0), h))

def quiet(n: Nat, +h: Yes(Olds(n))) -> A.Quiet(n, Names(), Two(), 0, Bs()):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (K.p2.fst(Rested(1n+p), S.Bank.of(Bs(), Two(), 0, 1n+p), old(1n+p, K.and.l(Old(1n+p), Olds(p), h))), quiet(p, K.and.r(Old(1n+p), Olds(p), h)))

def next(p: Nat) -> {0 == N.Bank.next(0, 1n, 1n, 1n+p) : U32}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def banks(n: Nat, +h: Yes(Olds(n))) -> N.Banks.next(n, Bs(), Two(), 0, 1n, 1n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ((%next(p) : S.Bank.of(Bs(), Two(), _, 1n+p); K.p2.snd(Rested(1n+p), S.Bank.of(Bs(), Two(), 0, 1n+p), old(1n+p, K.and.l(Old(1n+p), Olds(p), h)))), banks(p, K.and.r(Old(1n+p), Olds(p), h)))

def boards() -> N.Boards.quiet(1n, Bs(), Two(), 0, 0):
  ((V(0n), (view(0n, {==}), (0, (link(0n, 109n, 0, {==}, {==}, {==}), Inr{({==}, {==})})))), Unit{})

# The state
# ---------

def olds() -> Yes(Olds(63n)):
  {==}

def rest() -> A.Rest(Lr.Prog(), 0, 0, 1n, Bs()):
  (((fits(), {==}), (quiet(63n, olds()), boards())), ((first(50, 0, {==}), (Inl{({==}, (0, (first(82, 0, {==}), {==})))}, first(52, 0, {==}))), ({==}, (first(48, 0, {==}), banks(63n, olds())))))

def reg(+p: Nat, +x: U32, +hp: Yes(Nat.is_lt(p, 3392n)), e: Yes(Is(U32.add(Start(0n), Gr.U(p)), x))) -> S.Control.is(V(0n), Gr.U(p), x):
  at(0n, p, x, {==}, hp, e)

def zero(+c: Nat, +hc: Yes(Nat.is_lt(c, 128n)), e: Yes(T(0n, c, 0))) -> S.Link.is(V(0n), Two(), Gr.U(c), 0):
  link(0n, c, 0, {==}, hc, e)

def root.quiet() -> B.Root.quiet(Two(), 0, V(0n)):
  ((zero(17n, {==}, {==}), (zero(20n, {==}, {==}), (zero(21n, {==}, {==}), (zero(44n, {==}, {==}), zero(45n, {==}, {==}))))),
    (((zero(119n, {==}, {==}), zero(104n, {==}, {==})), ((0, (zero(49n, {==}, {==}), Inr{{==}})), (zero(47n, {==}, {==}), {==}))), ((0, (zero(100n, {==}, {==}), {==})), (zero(124n, {==}, {==}), (zero(125n, {==}, {==}), (zero(127n, {==}, {==}), (zero(80n, {==}, {==}), (zero(84n, {==}, {==}), (0, (zero(57n, {==}, {==}), {==}))))))))))

def memory.at() -> {Mm.Buffers.at(V(0n), 1) == Mm.Buffers.at(Bs(), 1) : Maybe<&2, Mm.Buffer>}:
  H.memory.same(V(0n), Bs(), Two(), view(0n, {==}))

def memory() -> B.Memory(V(0n)):
  (2637824, (Equal.trans(Maybe<&2, U32>, W.Size(V(0n), 1), W.Size(Bs(), 1), Some{2637824}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(V(0n), 1), Mm.Buffers.at(Bs(), 1), memory.at()), {==}), ({==}, {==})))

def count() -> B.Count.zero(V(0n)):
  Inr{(reg(54n, 8192, {==}, {==}), (Equal.trans(Maybe<&2, U32>, Me.Read(V(0n), 1, 128), Me.Read(Bs(), 1, 128), Some{0},
    Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 128)), Mm.Buffers.at(V(0n), 1), Mm.Buffers.at(Bs(), 1), memory.at()), {==}), H.arrays.there(Bs(), V(0n), H.arrays.view(V(0n), Bs(), Two(), view(0n, {==})), (0, {==}))))}

def ends(+d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +keep: Bool, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +six: S.Control.is(v, 0, 6), n: So.Near(keep, N.Prog.two(g), v, u)) -> So.Way.at(So.Goes(0n, d, g, fx, s), H.Later(0n, d, g, fx, s), d, g, fx, s, xs, z, u, B.Status(u), Lr.Ended()):
  ((e, _), _) = n
  %Lr.status(v, u, six, e) : So.Way.at(So.Goes(0n, d, g, fx, s), H.Later(0n, d, g, fx, s), d, g, fx, s, xs, z, u, _, Lr.Ended())
  Unit{}

# the Way has one step: the status is 6 in all buffers that are near
def way(+d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +keep: Bool, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +six: S.Control.is(v, 0, 6), t: S.Placed(z)) -> So.Way(1n, d, g, fx, s, keep, Lr.Ended(), xs, z, v):
  (t, +u => n => ends(d, g, fx, keep, s, xs, z, v, u, six, n))

def asks.of(+d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, w: S.View.of(Mm.Buffers.settle(cs), 0n, N.Prog.two(g), v), c: S.Cpu.saved(z, v), q: So.Blank(v, N.Prog.two(g)), r: A.Rest(g, 0, 0, 1n, Mm.Buffers.settle(cs)), m: B.Memory(v), k: B.Count.zero(v),
  +six: S.Control.is(v, 0, 6), five: S.Control.is(v, 5, 0), t: S.Placed(z)) -> Sh.Asks(1n, d, Lr.Ended(), g, fx, s, 0, 1n, xs, cs):
  (v, (z, (((w, c), ((q, r), (((6, six), five), (m, k)))), way(d, g, fx, H.Keep(Sv.Spirv.control(v, 0)), s, xs, z, v, six, t))))

def saved() -> S.Cpu.saved(Lr.Cpu(), V(0n)):
  (reg(6n, 316, {==}, {==}), (reg(7n, 64, {==}, {==}), (reg(8n, 113, {==}, {==}), (reg(9n, 0, {==}, {==}), reg(10n, 4294967295, {==}, {==})))))

# THE STATE: the premise of the law
def state(+s: Fl.Step, +xs: Md.Bytes()) -> Sh.Asks(1n, Lr.Driver(), Lr.Ended(), Lr.Prog(), Lr.Fix(), s, 0, 1n, xs, Bs()):
  asks.of(Lr.Driver(), Lr.Prog(), Lr.Fix(), s, xs, Lr.Cpu(), V(0n), Bs(), view(0n, {==}), saved(), (root.quiet(), (zero(89n, {==}, {==}), zero(123n, {==}, {==}))), rest(), memory(), count(), reg(0n, 6, {==}, {==}), reg(5n, 0, {==}, {==}), {==})

# ALL PREMISES OF Host.law of lanes_solo_host.bend HOLD TOGETHER
def premises(+s: Fl.Step, +xs: Md.Bytes(), +x: Nat) -> Gc.And(S.Yes(U32.is_lt(B.Driver.most(Lr.Driver()), 65536)), B.Driver.gives(Lr.Driver(), Some{x})) & Sh.Asks(1n, Lr.Driver(), Lr.Ended(), Lr.Prog(), Lr.Fix(), s, 0, 1n, xs, Bs()):
  (({==}, Inr{{==}}), state(s, xs))
