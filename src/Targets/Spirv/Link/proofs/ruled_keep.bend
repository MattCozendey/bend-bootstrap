import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ./step.bend as Sp
import ./state.bend as St
import ./frames.bend as Fr
import ./may_slots.bend as Ms
import ./host_step.bend as Hs
import ../../Model/shared/shared/tree.bend as Tr
import ./valid.bend as Va
import ../../../../Shared/proofs/u32.bend as Ue
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/mark.bend as Mk
import ./rel.bend as Re
import ./block.bend as Bl
import ./buffers.bend as Bf
import ./layout.bend as Ly
import ./lead.bend as Ld

# What the steps of the link leave alone
# ======================================
#
# No step of the link writes the code. And none but the ones at a mark writes the two links of control that say which cell is half moved (Mk.Whole of ../../Machine/proofs/host/mark.bend). Same3 says both, so that the next mark finds no such cell.

# The links
# ---------

# the place of the link i of a machine whose frames have two qwords
def At(+two: U32, +i: U32) -> U32:
  U32.add(Gr.U(Sl.Slice.links(U32.to_nat(two))), i)

# it is none of the first words, and no word of the frames
def Out(+two: U32, +j: U32) -> Bool:
  Bool.not(U32.is_lt(j, 12)) && Bool.not(My.Under(two, j))

# The links are behind the frames. That is so for each code that the compiler gives (Fr.Room), and for another one nothing is said
def Far(+two: U32) -> Bool:
  (Out(two, At(two, G.At.follow())) && Out(two, At(two, G.At.copy()))) && (Out(two, At(two, 98)) && Out(two, At(two, 99)))

def Some.is(x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{_}:
      True{}
    case None{}:
      False{}

# the slice has the two words behind the links, which a scan writes too
def Long(+two: U32, +m: Mm.Buffers) -> Bool:
  Some.is(Me.Read(m, 0, At(two, 98))) && Some.is(Me.Read(m, 0, At(two, 99)))

def Two.of(x: Maybe<&2, U32>) -> U32:
  Maybe.default(&2, U32, x, 0)

# what the code says of the frames
def Two(+m: Mm.Buffers) -> U32:
  Two.of(Me.Read(m, 3, 4))

def Whole.at(+two: U32, +m: Mm.Buffers) -> Bool:
  Bool.pick(Bool, Far(two), Mk.Whole(m, U32.to_nat(two)) && Long(two, m), True{})

# no cell is half moved, and there is room for a turn with the cells
def Whole(+m: Mm.Buffers) -> Bool:
  Whole.at(Two(m), m)

def Done(+m: Mm.Buffers) -> Data:
  {Whole(m) == True{} : Bool}

def Keep(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  {Whole(m2) == Whole(m) : Bool}

def Same3(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2(Bl.Same3(m, m2), Keep(m, m2))

# the code is as it was
def code(+m: Mm.Buffers, +m2: Mm.Buffers, s: Same3(m, m2)) -> Bl.Same3(m, m2):
  (a, _) = s
  a

def done(+m: Mm.Buffers, +m2: Mm.Buffers, s: Same3(m, m2), h: Done(m)) -> Done(m2):
  (_, k) = s
  Equal.trans(Bool, Whole(m2), Whole(m), True{}, k, h)

# m1 to m2, and m to m1
def trans(+m2: Mm.Buffers, +m1: Mm.Buffers, +m: Mm.Buffers, a: Same3(m1, m2), b: Same3(m, m1)) -> Same3(m, m2):
  (a1, a2) = a
  (b1, b2) = b
  (Bf.trans(3, m2, m1, m, a1, b1), Equal.trans(Bool, Whole(m2), Whole(m1), Whole(m), a2, b2))

def refl(+m: Mm.Buffers) -> Same3(m, m):
  ({==}, {==})

# both links are as they were
def links(+two: U32, +m: Mm.Buffers, +m2: Mm.Buffers, a: {Me.Read(m2, 0, At(two, G.At.follow())) == Me.Read(m, 0, At(two, G.At.follow())) : Maybe<&2, U32>}, b: {Me.Read(m2, 0, At(two, G.At.copy())) == Me.Read(m, 0, At(two, G.At.copy())) : Maybe<&2, U32>}) ->
  {Mk.Whole(m2, U32.to_nat(two)) == Mk.Whole(m, U32.to_nat(two)) : Bool}:
  K.cong2(Maybe<&2, U32>, Maybe<&2, U32>, Bool, x => y => Mk.Nought(x) && Mk.Nought(y), Me.Read(m2, 0, At(two, G.At.follow())), Me.Read(m, 0, At(two, G.At.follow())), Me.Read(m2, 0, At(two, G.At.copy())), Me.Read(m, 0, At(two, G.At.copy())), a, b)

def longs(+two: U32, +m: Mm.Buffers, +m2: Mm.Buffers, a: {Me.Read(m2, 0, At(two, 98)) == Me.Read(m, 0, At(two, 98)) : Maybe<&2, U32>}, b: {Me.Read(m2, 0, At(two, 99)) == Me.Read(m, 0, At(two, 99)) : Maybe<&2, U32>}) -> {Long(two, m2) == Long(two, m) : Bool}:
  K.cong2(Maybe<&2, U32>, Maybe<&2, U32>, Bool, x => y => Some.is(x) && Some.is(y), Me.Read(m2, 0, At(two, 98)), Me.Read(m, 0, At(two, 98)), Me.Read(m2, 0, At(two, 99)), Me.Read(m, 0, At(two, 99)), a, b)

# a step that changes no word of control behind the first ones and the frames
def Aside.at(+j: U32, +two: U32, +m: Mm.Buffers, +m2: Mm.Buffers) -> Type:
  {Out(two, j) == True{} : Bool} -> {Me.Read(m2, 0, j) == Me.Read(m, 0, j) : Maybe<&2, U32>}

def Aside(+two: U32, +m: Mm.Buffers, +m2: Mm.Buffers) -> Type:
  Aside.at(At(two, G.At.follow()), two, m, m2) & Aside.at(At(two, G.At.copy()), two, m, m2) & Aside.at(At(two, 98), two, m, m2) & Aside.at(At(two, 99), two, m, m2)

def aside.if(b: Bool, +two: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +e: {Far(two) == b : Bool}, h: Aside(two, m, m2)) ->
  {Bool.pick(Bool, b, Mk.Whole(m2, U32.to_nat(two)) && Long(two, m2), True{}) == Bool.pick(Bool, b, Mk.Whole(m, U32.to_nat(two)) && Long(two, m), True{}) : Bool}:
  match b h:
    case True{} Tuple{f, Tuple{g, Tuple{k, l}}}:
      K.cong2(Bool, Bool, Bool, x => y => x && y, Mk.Whole(m2, U32.to_nat(two)), Mk.Whole(m, U32.to_nat(two)), Long(two, m2), Long(two, m),
        links(two, m, m2, f(K.and.l(Out(two, At(two, G.At.follow())), Out(two, At(two, G.At.copy())), K.and.l(Out(two, At(two, G.At.follow())) && Out(two, At(two, G.At.copy())), Out(two, At(two, 98)) && Out(two, At(two, 99)), e))), g(K.and.r(Out(two, At(two, G.At.follow())), Out(two, At(two, G.At.copy())), K.and.l(Out(two, At(two, G.At.follow())) && Out(two, At(two, G.At.copy())), Out(two, At(two, 98)) && Out(two, At(two, 99)), e)))),
        longs(two, m, m2, k(K.and.l(Out(two, At(two, 98)), Out(two, At(two, 99)), K.and.r(Out(two, At(two, G.At.follow())) && Out(two, At(two, G.At.copy())), Out(two, At(two, 98)) && Out(two, At(two, 99)), e))), l(K.and.r(Out(two, At(two, 98)), Out(two, At(two, 99)), K.and.r(Out(two, At(two, G.At.follow())) && Out(two, At(two, G.At.copy())), Out(two, At(two, 98)) && Out(two, At(two, 99)), e)))))
    case False{} _:
      {==}

def two.same(+m: Mm.Buffers, +m2: Mm.Buffers, s: Bl.Same3(m, m2)) -> {Two(m2) == Two(m) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, x => Two.of(x), Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Bl.same3.read(m, m2, 4, s))

def aside(+m: Mm.Buffers, +m2: Mm.Buffers, +s: Bl.Same3(m, m2), h: Aside(Two(m), m, m2)) -> Same3(m, m2):
  (s, (%Equal.sym(U32, Two(m2), Two(m), two.same(m, m2, s)) : {Whole.at(_, m2) == Whole.at(Two(m), m) : Bool}; aside.if(Far(Two(m)), Two(m), m, m2, {==}, h)))

# What a step writes
# ------------------

def not.l(a: Bool, +b: Bool, h: {(Bool.not(a) && Bool.not(b)) == True{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def out.low(+two: U32, +j: U32, h: {Out(two, j) == True{} : Bool}) -> {Bool.not(U32.is_lt(j, 12)) == True{} : Bool}:
  not.l(U32.is_lt(j, 12), My.Under(two, j), h)

def low.at(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(ws, m, m2), +j: U32, h: {Out(Two(m), j) == True{} : Bool}) -> {Me.Read(m2, 0, j) == Me.Read(m, 0, j) : Maybe<&2, U32>}:
  Lo.other(ws, m, m2, 0, j, l, out.low(Two(m), j, h))

# the first words, which the host writes too
def low(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(ws, m, m2)) -> Same3(m, m2):
  aside(m, m2, Bl.same3.low(ws, m, m2, l), (+h => low.at(ws, m, m2, l, At(Two(m), G.At.follow()), h), (+h => low.at(ws, m, m2, l, At(Two(m), G.At.copy()), h), (+h => low.at(ws, m, m2, l, At(Two(m), 98), h), +h => low.at(ws, m, m2, l, At(Two(m), 99), h)))))

def no.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def apart.if(b: Bool, +two: U32, +i: U32, +j: U32, +e: {U32.is_eq(j, i) == b : Bool}, +u: {My.Under(two, i) == True{} : Bool}, +h: {My.Under(two, j) == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({False{} == True{} : Bool}, Equal.trans(Bool, True{}, My.Under(two, i), False{}, Equal.sym(Bool, My.Under(two, i), True{}, u), (%Ue.u32.eq(j, i, e) : {My.Under(two, _) == False{} : Bool}; h)))
    case False{}:
      {==}

# a word of the frames is not one behind them
def apart(+two: U32, +i: U32, +j: U32, +u: {My.Under(two, i) == True{} : Bool}, +h: {Out(two, j) == True{} : Bool}) -> {W.Apart(0, i, 0, j) == True{} : Bool}:
  apart.if(U32.is_eq(j, i), two, i, j, {==}, u, no.true(My.Under(two, j), K.and.r(Bool.not(U32.is_lt(j, 12)), Bool.not(My.Under(two, j)), h)))

def two.is(+m: Mm.Buffers, +two: U32, r4: F.At(m, 3, 4, two)) -> {Two(m) == two : U32}:
  Equal.cong(Maybe<&2, U32>, U32, x => Two.of(x), Me.Read(m, 3, 4), Some{two}, r4)

# LEMMA. Two words of the frames, or before them
def put(+two: U32, +m: Mm.Buffers, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, +p: W.Put(m, 0, i, l, h, m2), +r4: F.At(m, 3, 4, two), +u1: {My.Under(two, i) == True{} : Bool}, +u2: {My.Under(two, U32.add(i, 1)) == True{} : Bool}) -> Same3(m, m2):
  aside(m, m2, Bl.same3.put(m, 0, i, l, h, m2, p, {==}),
    (%Equal.sym(U32, Two(m), two, two.is(m, two, r4)) : Aside(_, m, m2); (+o => W.puts.other(m, 0, i, l, h, m2, 0, At(two, G.At.follow()), p, apart(two, i, At(two, G.At.follow()), u1, o), apart(two, U32.add(i, 1), At(two, G.At.follow()), u2, o)), (+o => W.puts.other(m, 0, i, l, h, m2, 0, At(two, G.At.copy()), p, apart(two, i, At(two, G.At.copy()), u1, o), apart(two, U32.add(i, 1), At(two, G.At.copy()), u2, o)), (+o => W.puts.other(m, 0, i, l, h, m2, 0, At(two, 98), p, apart(two, i, At(two, 98), u1, o), apart(two, U32.add(i, 1), At(two, 98), u2, o)), +o => W.puts.other(m, 0, i, l, h, m2, 0, At(two, 99), p, apart(two, i, At(two, 99), u1, o), apart(two, U32.add(i, 1), At(two, 99), u2, o)))))))

# the slot q, of any frame
def slot(+top: Nat, +m: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +m2: Mm.Buffers, +p: W.Put(m, 0, St.At(q), l, h, m2), +hr: Fr.Room(m, top), +g: Li.Le(1n+q, Fr.Frame.end(top))) -> Same3(m, m2):
  +two = U32.from_nat(Nat.double(top))
  +r4 = K.p2.snd(Fr.Space(m, 0, Fr.Frame.end(top)), F.At(m, 3, 4, two), hr)
  put(two, m, St.At(q), l, h, m2, p, r4, Ms.far.one(m, top, two, q, r4, hr, g), Ms.far.two(m, top, two, q, r4, hr, g))

# the slot d of the frame that runs
def local(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +d: Nat, +m: Mm.Buffers, +l: U32, +h: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), l, h, m2), +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), +hd: Li.Le(1n+d, top)) -> Same3(m, m2):
  slot(top, m, Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank)), l, h, m2, p, Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi),
    (%K.add.comm(Fr.Fp(Fr.Depth(cs), top, bank), d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(Fr.Depth(cs), top, bank, d, hsp, hd)))

# one before the frames: a register, or a saved place
def first(+two: U32, +m: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +m2: Mm.Buffers, +p: W.Put(m, 0, St.At(q), l, h, m2), +r4: F.At(m, 3, 4, two), +g: Li.Le(1n+q, 64n)) -> Same3(m, m2):
  put(two, m, St.At(q), l, h, m2, p, r4, Ms.low.one(two, q, g), Ms.low.two(two, q, g))

# the place that a call keeps
def save(+top: Nat, +m: Mm.Buffers, +sp: Nat, +l: U32, +h: U32, +m2: Mm.Buffers, +p: W.Put(m, 0, St.At(Nat.add(Nu.n32(), sp)), l, h, m2), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nu.n16())) -> Same3(m, m2):
  first(U32.from_nat(Nat.double(top)), m, Nat.add(Nu.n32(), sp), l, h, m2, p, K.p2.snd(Fr.Space(m, 0, Fr.Frame.end(top)), F.At(m, 3, 4, U32.from_nat(Nat.double(top))), hr),
    Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{Nu.n32()}, Li.E.v{0n}}}, Li.E.k{64n}, (hsp, Unit{}), {==}))

# one of the 24 registers
def reg(+two: U32, +m: Mm.Buffers, +i: Nat, +l: U32, +h: U32, +m2: Mm.Buffers, +p: W.Put(m, 0, St.At(Nat.add(8n, i)), l, h, m2), +r4: F.At(m, 3, 4, two), +hv: {Va.Reg.is_valid(i) == True{} : Bool}) -> Same3(m, m2):
  first(two, m, Nat.add(8n, i), l, h, m2, p, r4, Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}}, Li.E.k{64n}, (Va.small(i, hv), Unit{}), {==}))

# one word
def write(+two: U32, +m: Mm.Buffers, +i: U32, +v: U32, +m2: Mm.Buffers, +w: {Me.Write(m, 0, i, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +r4: F.At(m, 3, 4, two), +u: {My.Under(two, i) == True{} : Bool}) -> Same3(m, m2):
  aside(m, m2, Bl.same3.write(m, 0, i, v, m2, w, {==}), (%Equal.sym(U32, Two(m), two, two.is(m, two, r4)) : Aside(_, m, m2); (+o => W.other(m, 0, i, v, m2, 0, At(two, G.At.follow()), w, apart(two, i, At(two, G.At.follow()), u, o)), (+o => W.other(m, 0, i, v, m2, 0, At(two, G.At.copy()), w, apart(two, i, At(two, G.At.copy()), u, o)), (+o => W.other(m, 0, i, v, m2, 0, At(two, 98), w, apart(two, i, At(two, 98), u, o)), +o => W.other(m, 0, i, v, m2, 0, At(two, 99), w, apart(two, i, At(two, 99), u, o)))))))

def far(+b: U32, +i: U32, +j: U32, h: {U32.is_eq(0, b) == False{} : Bool}) -> {W.Apart(b, i, 0, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(0, b), False{}, h) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(j, i))) == True{} : Bool}
  {==}

# the same, when the word of the code is known behind it
def write.back(+two: U32, +m: Mm.Buffers, +i: U32, +v: U32, +m2: Mm.Buffers, +w: {Me.Write(m, 0, i, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +r4: F.At(m2, 3, 4, two), +u: {My.Under(two, i) == True{} : Bool}) -> Same3(m, m2):
  write(two, m, i, v, m2, w, Equal.trans(Maybe<&2, U32>, Me.Read(m, 3, 4), Me.Read(m2, 3, 4), Some{two}, Equal.sym(Maybe<&2, U32>, Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Bl.same3.read(m, m2, 4, Bl.same3.write(m, 0, i, v, m2, w, {==}))), r4), u)

# words of another buffer than control
def put.far(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, +p: W.Put(m, b, i, l, h, m2), +n3: {U32.is_eq(3, b) == False{} : Bool}, +n0: {U32.is_eq(0, b) == False{} : Bool}) -> Same3(m, m2):
  aside(m, m2, Bl.same3.put(m, b, i, l, h, m2, p, n3), (+o => W.puts.other(m, b, i, l, h, m2, 0, At(Two(m), G.At.follow()), p, far(b, i, At(Two(m), G.At.follow()), n0), far(b, U32.add(i, 1), At(Two(m), G.At.follow()), n0)), (+o => W.puts.other(m, b, i, l, h, m2, 0, At(Two(m), G.At.copy()), p, far(b, i, At(Two(m), G.At.copy()), n0), far(b, U32.add(i, 1), At(Two(m), G.At.copy()), n0)), (+o => W.puts.other(m, b, i, l, h, m2, 0, At(Two(m), 98), p, far(b, i, At(Two(m), 98), n0), far(b, U32.add(i, 1), At(Two(m), 98), n0)), +o => W.puts.other(m, b, i, l, h, m2, 0, At(Two(m), 99), p, far(b, i, At(Two(m), 99), n0), far(b, U32.add(i, 1), At(Two(m), 99), n0))))))

def write.far(+m: Mm.Buffers, +b: U32, +i: U32, +v: U32, +m2: Mm.Buffers, +w: {Me.Write(m, b, i, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +n3: {U32.is_eq(3, b) == False{} : Bool}, +n0: {U32.is_eq(0, b) == False{} : Bool}) -> Same3(m, m2):
  aside(m, m2, Bl.same3.write(m, b, i, v, m2, w, n3), (+o => W.other(m, b, i, v, m2, 0, At(Two(m), G.At.follow()), w, far(b, i, At(Two(m), G.At.follow()), n0)), (+o => W.other(m, b, i, v, m2, 0, At(Two(m), G.At.copy()), w, far(b, i, At(Two(m), G.At.copy()), n0)), (+o => W.other(m, b, i, v, m2, 0, At(Two(m), 98), w, far(b, i, At(Two(m), 98), n0)), +o => W.other(m, b, i, v, m2, 0, At(Two(m), 99), w, far(b, i, At(Two(m), 99), n0))))))

# another buffer than control grows
def resize(+m: Mm.Buffers, +b: U32, +sz: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>, +n3: {U32.is_eq(3, b) == False{} : Bool}, +n0: {U32.is_eq(0, b) == False{} : Bool}) -> Same3(m, Hs.Resize(m, b, sz, ws, cs)):
  aside(m, Hs.Resize(m, b, sz, ws, cs), Hs.resize.at.other(m, b, 3, sz, ws, cs, n3),
    (+o => Hs.resize.read.other(m, b, 0, At(Two(m), G.At.follow()), sz, ws, cs, n0), (+o => Hs.resize.read.other(m, b, 0, At(Two(m), G.At.copy()), sz, ws, cs, n0), (+o => Hs.resize.read.other(m, b, 0, At(Two(m), 98), sz, ws, cs, n0), +o => Hs.resize.read.other(m, b, 0, At(Two(m), 99), sz, ws, cs, n0)))))

# What stays with the code
# ------------------------

def read(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, s: Same3(m, m2)) -> {Me.Read(m2, 3, i) == Me.Read(m, 3, i) : Maybe<&2, U32>}:
  Bl.same3.read(m, m2, i, code(m, m2, s))

def block(+xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, s: Same3(m, m2), h: Bl.Block(xs, n, m, pc, kc)) -> Bl.Block(xs, n, m2, pc, kc):
  Bl.block.same3(xs, n, m, m2, pc, kc, code(m, m2, s), h)

def at(+m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +w: U32, s: Same3(m, m2), h: F.At(m, 3, pc, w)) -> F.At(m2, 3, pc, w):
  Ld.at.same3(m, m2, pc, w, code(m, m2, s), h)

def skip(+i: Nat, +d: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, s: Same3(m, m2), h: Ly.Skip(i, d, m, pc)) -> Ly.Skip(i, d, m2, pc):
  Ld.skip.same3(i, d, m, m2, pc, code(m, m2, s), h)

# m to m1, and m1 to m2
def then(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, a: Same3(m1, m2), b: Same3(m, m1)) -> Same3(m, m2):
  trans(m2, m1, m, a, b)
