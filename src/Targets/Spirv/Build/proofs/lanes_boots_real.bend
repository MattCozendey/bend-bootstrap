# lanes: a real state in which the premises of Host.law hold
# ===========================================================
#
# The program is src/Targets/shared/tests/progs/turns.bend, with three responses, 500 turns and 8 lanes in each dispatch. These are the words of control that are not 0 after its last dispatch, as the reader of the lanes
# saw them. Lanes have worked in this run, and the epoch is 1. The program has ended with a value that is neither a result nor a request, so the status is 6 and the Road has one step left. The memory is written with no
# word, as no clause but that of the count reads it here, and the count is 0 in the run too.
# A Road of more steps is not shown: it speaks of the turns of the program for all buffers that are near.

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
import ../../Link/proofs/rel.bend as Lr
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as H

# The words
# ---------

def Two() -> Nat:
  98n

def Spots() -> List<&2, Jr.Spot>:
  [Jr.Spot{0, 6}, Jr.Spot{2, 499}, Jr.Spot{3, 1350}, Jr.Spot{4, 1350}, Jr.Spot{6, 316}, Jr.Spot{7, 64}, Jr.Spot{8, 113}, Jr.Spot{10, 4294967295},
    Jr.Spot{11, 10}, Jr.Spot{12, 1}, Jr.Spot{13, 19005516}, Jr.Spot{14, 217089}, Jr.Spot{15, 63}, Jr.Spot{16, 1719936}, Jr.Spot{18, 2104832}, Jr.Spot{20, 2105344},
    Jr.Spot{22, 3591840}, Jr.Spot{24, 2746144}, Jr.Spot{26, 3110736}, Jr.Spot{28, 42008576}, Jr.Spot{30, 2105352}, Jr.Spot{31, 1376}, Jr.Spot{32, 641}, Jr.Spot{34, 644},
    Jr.Spot{36, 1}, Jr.Spot{38, 1}, Jr.Spot{40, 8192}, Jr.Spot{42, 2105344}, Jr.Spot{50, 2104832}, Jr.Spot{52, 1}, Jr.Spot{54, 8192}, Jr.Spot{56, 2105344},
    Jr.Spot{64, 276}, Jr.Spot{65, 64}, Jr.Spot{66, 38177}, Jr.Spot{67, 211}, Jr.Spot{68, 34183}, Jr.Spot{69, 309}, Jr.Spot{128, 1}, Jr.Spot{130, 8192},
    Jr.Spot{132, 2}, Jr.Spot{134, 2746144}, Jr.Spot{135, 4}, Jr.Spot{136, 4}, Jr.Spot{226, 1}, Jr.Spot{228, 8192}, Jr.Spot{230, 3}, Jr.Spot{232, 2746144},
    Jr.Spot{233, 4}, Jr.Spot{234, 4}, Jr.Spot{325, 695514640}, Jr.Spot{326, 2746144}, Jr.Spot{333, 695514640}, Jr.Spot{334, 24088}, Jr.Spot{335, 42880}, Jr.Spot{336, 1719560},
    Jr.Spot{337, 1632}, Jr.Spot{338, 3069719461}, Jr.Spot{339, 2192}, Jr.Spot{340, 4162457811}, Jr.Spot{341, 2192}, Jr.Spot{342, 2937209976}, Jr.Spot{343, 2192}, Jr.Spot{344, 1642078158},
    Jr.Spot{345, 2192}, Jr.Spot{346, 329377656}, Jr.Spot{347, 2192}, Jr.Spot{348, 903717595}, Jr.Spot{349, 2192}, Jr.Spot{350, 658775147}, Jr.Spot{351, 2192}, Jr.Spot{352, 4255191667},
    Jr.Spot{353, 2192}, Jr.Spot{354, 1858804867}, Jr.Spot{355, 2192}, Jr.Spot{356, 1649593068}, Jr.Spot{357, 2192}, Jr.Spot{358, 13865}, Jr.Spot{359, 26497}, Jr.Spot{360, 31837},
    Jr.Spot{361, 18304}, Jr.Spot{362, 3}, Jr.Spot{363, 2192}, Jr.Spot{364, 8648}, Jr.Spot{365, 1632}, Jr.Spot{366, 8264}, Jr.Spot{367, 744975858}, Jr.Spot{423, 695514640},
    Jr.Spot{424, 16}, Jr.Spot{425, 1568}, Jr.Spot{427, 695514640}, Jr.Spot{428, 2746144}, Jr.Spot{430, 16}, Jr.Spot{431, 1568}, Jr.Spot{432, 14182}, Jr.Spot{433, 26498},
    Jr.Spot{434, 1719768}, Jr.Spot{435, 1632}, Jr.Spot{436, 1942359800}, Jr.Spot{437, 2192}, Jr.Spot{438, 2920377434}, Jr.Spot{439, 2192}, Jr.Spot{440, 1771598906}, Jr.Spot{441, 2192},
    Jr.Spot{442, 2234727989}, Jr.Spot{443, 2192}, Jr.Spot{444, 1681395621}, Jr.Spot{445, 2192}, Jr.Spot{446, 823219045}, Jr.Spot{447, 2192}, Jr.Spot{448, 1578657237}, Jr.Spot{449, 2192},
    Jr.Spot{450, 4091500182}, Jr.Spot{451, 2192}, Jr.Spot{452, 1536279478}, Jr.Spot{453, 2192}, Jr.Spot{454, 3178357636}, Jr.Spot{455, 2192}, Jr.Spot{456, 14182}, Jr.Spot{457, 26498},
    Jr.Spot{458, 31837}, Jr.Spot{459, 18304}, Jr.Spot{460, 7}, Jr.Spot{461, 2192}, Jr.Spot{462, 8672}, Jr.Spot{463, 1632}, Jr.Spot{465, 926443664}, Jr.Spot{520, 2426120},
    Jr.Spot{522, 520}, Jr.Spot{526, 3110736}, Jr.Spot{532, 524288}, Jr.Spot{538, 40092}, Jr.Spot{540, 3591840}, Jr.Spot{542, 65536}, Jr.Spot{618, 2426080}, Jr.Spot{620, 5},
    Jr.Spot{622, 26}, Jr.Spot{624, 3110736}, Jr.Spot{626, 2105344}, Jr.Spot{628, 3591840}, Jr.Spot{634, 524594}, Jr.Spot{716, 2746144}, Jr.Spot{718, 2426080}, Jr.Spot{720, 5},
    Jr.Spot{722, 1}, Jr.Spot{724, 2746216}, Jr.Spot{814, 2426152}, Jr.Spot{816, 2746216}, Jr.Spot{818, 1}, Jr.Spot{3287, 7}, Jr.Spot{3311, 1}, Jr.Spot{3312, 1},
    Jr.Spot{3313, 2}, Jr.Spot{3314, 1}, Jr.Spot{3315, 1}, Jr.Spot{3318, 33}, Jr.Spot{3319, 7}, Jr.Spot{3322, 2105352}, Jr.Spot{3323, 22361}, Jr.Spot{3324, 2105344},
    Jr.Spot{3325, 2630296}, Jr.Spot{3326, 2106056}, Jr.Spot{3327, 2629640}, Jr.Spot{3328, 31522816}, Jr.Spot{3329, 5}, Jr.Spot{3346, 8}, Jr.Spot{3347, 8}, Jr.Spot{3357, 1},
    Jr.Spot{3358, 1}, Jr.Spot{3359, 1}, Jr.Spot{3365, 526}, Jr.Spot{3370, 8}, Jr.Spot{3371, 8}, Jr.Spot{3372, 8}, Jr.Spot{3373, 65536}, Jr.Spot{3374, 31522816},
    Jr.Spot{3378, 65536}, Jr.Spot{3379, 31522816}, Jr.Spot{3384, 31522816}, Jr.Spot{3385, 1}, Jr.Spot{3390, 712}, Jr.Spot{3398, 22664}, Jr.Spot{3399, 162}, Jr.Spot{3400, 211},
    Jr.Spot{3401, 1}, Jr.Spot{3402, 4294967295}, Jr.Spot{3408, 2170928}, Jr.Spot{3410, 2432512}, Jr.Spot{3412, 2433024}, Jr.Spot{3414, 2957312}, Jr.Spot{3416, 2433024}, Jr.Spot{3418, 2957312},
    Jr.Spot{3420, 6356992}, Jr.Spot{3432, 2170928}, Jr.Spot{3434, 2433024}, Jr.Spot{3442, 2432512}, Jr.Spot{3446, 2170880}, Jr.Spot{3448, 2433024}, Jr.Spot{3717, 2064}, Jr.Spot{3718, 2105432},
    Jr.Spot{3719, 756360690}, Jr.Spot{3720, 932739453}, Jr.Spot{3721, 2192}, Jr.Spot{3722, 2170880}, Jr.Spot{3723, 1632}, Jr.Spot{3724, 2170912}, Jr.Spot{3725, 961885426}, Jr.Spot{3726, 24589},
    Jr.Spot{3727, 34690}, Jr.Spot{3728, 2258115692}, Jr.Spot{3729, 2192}, Jr.Spot{3814, 2170912}, Jr.Spot{3815, 961885426}, Jr.Spot{3816, 2105432}, Jr.Spot{3817, 756360690}, Jr.Spot{3818, 2258115692},
    Jr.Spot{3819, 2192}, Jr.Spot{3820, 2170880}, Jr.Spot{3821, 1632}, Jr.Spot{3823, 2064}, Jr.Spot{3824, 932739452}, Jr.Spot{3825, 2192}, Jr.Spot{3826, 932739453}, Jr.Spot{3827, 2192},
    Jr.Spot{6679, 7}, Jr.Spot{6703, 1}, Jr.Spot{6704, 1}, Jr.Spot{6720, 31522816}, Jr.Spot{6721, 3}, Jr.Spot{6742, 1}, Jr.Spot{6758, 31522816}, Jr.Spot{6761, 2},
    Jr.Spot{6765, 65536}, Jr.Spot{6770, 65536}, Jr.Spot{6791, 64}, Jr.Spot{6792, 113}, Jr.Spot{6794, 4294967295}, Jr.Spot{10071, 6}, Jr.Spot{10095, 1}, Jr.Spot{10096, 1},
    Jr.Spot{10157, 65536}, Jr.Spot{10162, 65536}, Jr.Spot{10183, 64}, Jr.Spot{10184, 113}, Jr.Spot{10186, 4294967295}, Jr.Spot{13463, 6}, Jr.Spot{13487, 1}, Jr.Spot{13488, 1},
    Jr.Spot{13549, 65536}, Jr.Spot{13554, 65536}, Jr.Spot{13575, 64}, Jr.Spot{13576, 113}, Jr.Spot{13578, 4294967295}, Jr.Spot{16855, 4}, Jr.Spot{16879, 1}, Jr.Spot{16880, 1},
    Jr.Spot{16941, 65536}, Jr.Spot{16946, 65536}, Jr.Spot{16967, 64}, Jr.Spot{16968, 113}, Jr.Spot{16970, 4294967295}, Jr.Spot{20247, 4}, Jr.Spot{20271, 1}, Jr.Spot{20272, 1},
    Jr.Spot{20333, 65536}, Jr.Spot{20338, 65536}, Jr.Spot{20359, 64}, Jr.Spot{20360, 113}, Jr.Spot{20362, 4294967295}, Jr.Spot{23639, 4}, Jr.Spot{23663, 1}, Jr.Spot{23664, 1},
    Jr.Spot{23725, 65536}, Jr.Spot{23730, 65536}, Jr.Spot{23751, 64}, Jr.Spot{23752, 113}, Jr.Spot{23754, 4294967295}, Jr.Spot{27031, 4}, Jr.Spot{27055, 1}, Jr.Spot{27056, 1},
    Jr.Spot{27117, 65536}, Jr.Spot{27122, 65536}]

def Size() -> U32:
  229376

def Control() -> Mm.Buffer:
  Mm.Buffer{Size(), Jr.Words(Spots()), Tr.Tree.none{}}

def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 98}]), Tr.Tree.none{}}), 1, Mm.Buffer{10551296, Tr.Tree.none{}, Tr.Tree.none{}}), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Control())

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

def Names() -> Lr.Nums:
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
  Sigma<&2, &2, Mm.Buffers, v => Gc.And(Gc.And(S.View.of(Bs(), l, Two(), v), A.Sound(Names(), v)), Gc.Alt(Gc.And(Sigma<&2, &2, U32, x => Gc.And(S.Link.is(v, Two(), G.At.epoch(), x), S.Yes(U32.is_lt(x, 1)))>, A.Made(v, Two(), 1)), Gc.And(S.Link.is(v, Two(), G.At.epoch(), 1), A.Rests(v, Two(), 1))))>

# the status of the lane is 0, and those words
def Zero(+l: Nat) -> Bool:
  Is(U32.add(Start(l), Gr.U(0n)), 0) && Nulls(A.Halves(), l)

def calm(+l: Nat, +hl: Low(l), +h: Yes(Zero(l))) -> A.Sound(Names(), V(l)):
  (at(l, 0n, 0, hl, {==}, K.and.l(Is(U32.add(Start(l), Gr.U(0n)), 0), Nulls(A.Halves(), l), h)), blank(l, hl, K.and.r(Is(U32.add(Start(l), Gr.U(0n)), 0), Nulls(A.Halves(), l), h)))

# a lane of the last dispatch. m: the word 86
def young(+l: Nat, +m: U32, +hl: Low(l), hs: Yes(Zero(l)), a: Yes(T(l, 47n, 1)), b: Yes(T(l, 104n, 0)), c: Yes(T(l, 17n, 0)), c4: Yes(T(l, 44n, 0)), c5: Yes(T(l, 45n, 0)), d: Yes(T(l, 86n, m)), e: S.Yes(U32.is_lt(m, 2)), f: Yes(T(l, 87n, 0))) -> Rested(l):
  (V(l), ((view(l, hl), calm(l, hl, hs)), Inr{(link(l, 47n, 1, hl, {==}, a), (Inl{link(l, 87n, 0, hl, {==}, f)}, (link(l, 104n, 0, hl, {==}, b), ((link(l, 17n, 0, hl, {==}, c), (link(l, 44n, 0, hl, {==}, c4), link(l, 45n, 0, hl, {==}, c5))), (m, (link(l, 86n, m, hl, {==}, d), e))))))}))

# a lane that has never been there
def Old(+l: Nat) -> Bool:
  Nat.is_le(1n+l, 64n) && (T(l, 47n, 0) && (T(l, 86n, 0) && (T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 1))))

def Olds(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      (Old(8n+p) && Zero(8n+p)) && Olds(p)

def old(+l: Nat, +h0: Yes(Old(l) && Zero(l))) -> Rested(l):
  +h = K.and.l(Old(l), Zero(l), h0)
  +hl = K.and.l(Nat.is_le(1n+l, 64n), T(l, 47n, 0) && (T(l, 86n, 0) && (T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 1))), h)
  +h1 = K.and.r(Nat.is_le(1n+l, 64n), T(l, 47n, 0) && (T(l, 86n, 0) && (T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 1))), h)
  +h2 = K.and.r(T(l, 47n, 0), T(l, 86n, 0) && (T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 1)), h1)
  (V(l), ((view(l, hl), calm(l, hl, K.and.r(Old(l), Zero(l), h0))), Inl{((0, (link(l, 47n, 0, hl, {==}, K.and.l(T(l, 47n, 0), T(l, 86n, 0) && (T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 1)), h1)), {==})),
    (0, (link(l, 86n, 0, hl, {==}, K.and.l(T(l, 86n, 0), T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 1), h2)), {==})))}))

def quiet(n: Nat, +h: Yes(Olds(n))) -> A.Quiet(Nat.add(n, 7n), Names(), Two(), 1, Bs()):
  match n:
    case 0n:
      (young(7n, 0, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), (young(6n, 0, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), (young(5n, 0, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), (young(4n, 0, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
        (young(3n, 0, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), (young(2n, 0, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), (young(1n, 1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), Unit{})))))))
    case 1n++p:
      ((%K.add.comm(7n, p) : Rested(1n+_); old(8n+p, K.and.l(Old(8n+p) && Zero(8n+p), Olds(p), h))), quiet(p, K.and.r(Old(8n+p) && Zero(8n+p), Olds(p), h)))

def board(+l: Nat, +hl: Low(l), e: Yes(T(l, 114n, 65536))) -> N.Board.quiet(Bs(), Two(), 1, 1, l):
  (V(l), (view(l, hl), (65536, (link(l, 114n, 65536, hl, {==}, e), Inr{({==}, {==})}))))

def boards() -> N.Boards.quiet(8n, Bs(), Two(), 1, 1):
  (board(7n, {==}, {==}), (board(6n, {==}, {==}), (board(5n, {==}, {==}), (board(4n, {==}, {==}), (board(3n, {==}, {==}), (board(2n, {==}, {==}), (board(1n, {==}, {==}), (board(0n, {==}, {==}), Unit{}))))))))

# control itself has the link c of the first lane
def first(+c: U32, +x: U32, e: Yes(Is(U32.add(3264, c), x))) -> S.Link.is(Bs(), Two(), c, x):
  Lo.one(Me.Read(Bs(), 0, U32.add(3264, c)), x, e)

def bank(+l: Nat, +x: U32, +y: U32, +hl: Low(l), a: Yes(T(l, 48n, x)), b: Yes(Is(U32.add(3264, U32.add(90, S.Class(l))), y)), z: {U32.xor(x, y) == 1 : U32}) -> S.Bank.of(Bs(), Two(), 1, l):
  (V(l), (view(l, hl), (x, (y, (link(l, 48n, x, hl, {==}, a), (first(U32.add(90, S.Class(l)), y, b), z))))))

def bank.old(+l: Nat, +h: Yes(Old(l))) -> S.Bank.of(Bs(), Two(), 1, l):
  +h1 = K.and.r(Nat.is_le(1n+l, 64n), T(l, 47n, 0) && (T(l, 86n, 0) && (T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 1))), h)
  +h2 = K.and.r(T(l, 47n, 0), T(l, 86n, 0) && (T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 1)), h1)
  +h3 = K.and.r(T(l, 86n, 0), T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 1), h2)
  bank(l, 0, 1, K.and.l(Nat.is_le(1n+l, 64n), T(l, 47n, 0) && (T(l, 86n, 0) && (T(l, 48n, 0) && Is(U32.add(3264, U32.add(90, S.Class(l))), 1))), h), K.and.l(T(l, 48n, 0), Is(U32.add(3264, U32.add(90, S.Class(l))), 1), h3),
    K.and.r(T(l, 48n, 0), Is(U32.add(3264, U32.add(90, S.Class(l))), 1), h3), {==})

def next(p: Nat) -> {1 == N.Bank.next(1, 8n, 8n, 8n+p) : U32}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def banks(n: Nat, +h: Yes(Olds(n))) -> N.Banks.next(Nat.add(n, 7n), Bs(), Two(), 1, 8n, 8n):
  match n:
    case 0n:
      (bank(7n, 1, 0, {==}, {==}, {==}, {==}), (bank(6n, 1, 0, {==}, {==}, {==}, {==}), (bank(5n, 1, 0, {==}, {==}, {==}, {==}), (bank(4n, 1, 0, {==}, {==}, {==}, {==}),
        (bank(3n, 1, 0, {==}, {==}, {==}, {==}), (bank(2n, 1, 0, {==}, {==}, {==}, {==}), (bank(1n, 1, 0, {==}, {==}, {==}, {==}), Unit{})))))))
    case 1n++p:
      ((%K.add.comm(7n, p) : S.Bank.of(Bs(), Two(), N.Bank.next(1, 8n, 8n, 1n+_), 1n+_); %next(p) : S.Bank.of(Bs(), Two(), _, 8n+p); bank.old(8n+p, K.and.l(Old(8n+p), Zero(8n+p), K.and.l(Old(8n+p) && Zero(8n+p), Olds(p), h)))), banks(p, K.and.r(Old(8n+p) && Zero(8n+p), Olds(p), h)))

# The state
# ---------

# the size of the frames is that of the run. The blocks and the numbers of the program are those of lanes_real_offer.bend: no clause reads them here
def Prog() -> N.Prog:
  N.Prog{N.Prog.blocks(Lo.Prog()), N.Prog.nums(Lo.Prog()), N.Prog.layout(Lo.Prog()), 49n, Two(), Lo.Marks()}

def Fix() -> Ss.Fix:
  Lo.Fix()

def Turn(+s: Fl.Step) -> N.Turn:
  N.Turn{Prog(), Lo.Fix(), s, 1, 1, 8n}

def Driver() -> B.Driver:
  B.Driver{True{}, 4096}

def Ended() -> B.Says:
  B.Says.gives{Fs.Turn.none{}}

def Cpu() -> S.Cpu:
  S.Cpu{316, 64, 113, 0, 4294967295}

def olds() -> Yes(Olds(56n)):
  {==}

def rest() -> A.Rest(Prog(), 1, 1, 8n, Bs()):
  (((fits(), {==}), (quiet(56n, olds()), boards())), ((first(51, 1, {==}), (Inr{first(83, 8, {==})}, first(53, 0, {==}))), ({==}, (first(48, 1, {==}), banks(56n, olds())))))

def reg(+p: Nat, +x: U32, +hp: Yes(Nat.is_lt(p, 3392n)), e: Yes(Is(U32.add(Start(0n), Gr.U(p)), x))) -> S.Control.is(V(0n), Gr.U(p), x):
  at(0n, p, x, {==}, hp, e)

def zero(+c: Nat, +hc: Yes(Nat.is_lt(c, 128n)), e: Yes(T(0n, c, 0))) -> S.Link.is(V(0n), Two(), Gr.U(c), 0):
  link(0n, c, 0, {==}, hc, e)

def root.quiet() -> B.Root.quiet(Two(), 1, V(0n)):
  ((zero(17n, {==}, {==}), (zero(20n, {==}, {==}), (zero(21n, {==}, {==}), (zero(44n, {==}, {==}), zero(45n, {==}, {==}))))),
    (((zero(119n, {==}, {==}), zero(104n, {==}, {==})), ((2, (link(0n, 49n, 2, {==}, {==}, {==}), Inl{{==}})), (link(0n, 47n, 1, {==}, {==}, {==}), {==}))), ((0, (zero(100n, {==}, {==}), {==})), (zero(124n, {==}, {==}), (zero(125n, {==}, {==}), (zero(127n, {==}, {==}), (zero(80n, {==}, {==}), (zero(84n, {==}, {==}), (0, (zero(57n, {==}, {==}), {==}))))))))))

def memory.at() -> {Mm.Buffers.at(V(0n), 1) == Mm.Buffers.at(Bs(), 1) : Maybe<&2, Mm.Buffer>}:
  H.memory.same(V(0n), Bs(), Two(), view(0n, {==}))

def memory() -> B.Memory(V(0n)):
  (10551296, (Equal.trans(Maybe<&2, U32>, W.Size(V(0n), 1), W.Size(Bs(), 1), Some{10551296}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(V(0n), 1), Mm.Buffers.at(Bs(), 1), memory.at()), {==}), ({==}, {==})))

def count() -> B.Count.zero(V(0n)):
  Inr{(reg(54n, 8192, {==}, {==}), (Equal.trans(Maybe<&2, U32>, Me.Read(V(0n), 1, 128), Me.Read(Bs(), 1, 128), Some{0},
    Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 128)), Mm.Buffers.at(V(0n), 1), Mm.Buffers.at(Bs(), 1), memory.at()), {==}), H.arrays.there(Bs(), V(0n), H.arrays.view(V(0n), Bs(), Two(), view(0n, {==})), (0, {==}))))}

# the Road has one step: the status is 6 in all buffers that are near. v: the slice of the first lane, of which only this counts
def status(+v: Mm.Buffers, +u: Mm.Buffers, +six: S.Control.is(v, 0, 6), e: {Me.Read(v, 0, 0) == Me.Read(u, 0, 0) : Maybe<&2, U32>}) -> {6n == B.Status(u) : Nat}:
  Equal.cong(U32, Nat, y => U32.to_nat(y), 6, Sv.Spirv.control(u, 0), Equal.sym(U32, Sv.Spirv.control(u, 0), 6, H.control(u, 0, 6, Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{6}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(u, 0, 0), e), six))))

def ends(+d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +keep: Bool, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +six: S.Control.is(v, 0, 6), n: B.Near(keep, N.Prog.two(g), v, u)) -> B.Road.at(H.Later(0n, d, g, fx, s), d, g, fx, s, xs, z, u, B.Status(u), Ended()):
  ((e, _), _) = n
  %status(v, u, six, e) : B.Road.at(H.Later(0n, d, g, fx, s), d, g, fx, s, xs, z, u, _, Ended())
  Unit{}

def road(+d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +keep: Bool, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +six: S.Control.is(v, 0, 6), t: S.Placed(z)) -> B.Road(1n, d, g, fx, s, keep, Ended(), xs, z, v):
  (t, +u => n => ends(d, g, fx, keep, s, xs, z, v, u, six, n))

def root.of(+d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +e: U32, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, w: S.View.of(cs, 0n, N.Prog.two(g), v), c: S.Cpu.saved(z, v), q: B.Root.quiet(N.Prog.two(g), e, v), m: B.Memory(v), k: B.Count.zero(v),
  short: S.Link.is(v, N.Prog.two(g), G.At.short(), 0), asks: S.Link.is(v, N.Prog.two(g), G.At.asks(), 0), +six: S.Control.is(v, 0, 6), five: S.Control.is(v, 5, 0), t: S.Placed(z)) -> B.Root(False{}, 1n, d, g, fx, s, e, Ended(), xs, cs):
  (v, (z, ((w, (c, (q, (m, k)))), Inl{(((0, (short, {==})), (6, (six, (Inr{five}, (0, (asks, Inl{({==}, {==})})))))), road(d, g, fx, Bool.not(U32.is_eq(Sv.Spirv.control(v, 0), 0)), s, xs, z, v, six, t))})))

def saved() -> S.Cpu.saved(Cpu(), V(0n)):
  (reg(6n, 316, {==}, {==}), (reg(7n, 64, {==}, {==}), (reg(8n, 113, {==}, {==}), (reg(9n, 0, {==}, {==}), reg(10n, 4294967295, {==}, {==})))))

def root(+s: Fl.Step, +xs: Md.Bytes()) -> B.Root(False{}, 1n, Driver(), Prog(), Fix(), s, 1, Ended(), xs, Bs()):
  root.of(Driver(), Prog(), Fix(), s, 1, xs, Cpu(), V(0n), Bs(), view(0n, {==}), saved(), root.quiet(), memory(), count(), zero(89n, {==}, {==}), zero(123n, {==}, {==}), reg(0n, 6, {==}, {==}), reg(5n, 0, {==}, {==}), {==})

# THE STATE, of buffers without marks: the premise of Host.law
def state(+s: Fl.Step, +xs: Md.Bytes()) -> B.Boots(False{}, 1n, Driver(), Ended(), Turn(s), xs, Bs()):
  (root(s, xs), A.rest.to(Turn(s), Prog(), 1, 1, 8n, Bs(), rest()))

# ALL PREMISES OF Host.law HOLD TOGETHER: the law asks for these three, for each answer x of the driver
def premises(+s: Fl.Step, +xs: Md.Bytes(), +x: Nat) -> Gc.And(S.Yes(U32.is_lt(B.Driver.most(Driver()), 65536)), B.Driver.gives(Driver(), Some{x})) & B.Boots(False{}, 1n, Driver(), Ended(), Turn(s), xs, Bs()):
  (({==}, Inr{{==}}), state(s, xs))
