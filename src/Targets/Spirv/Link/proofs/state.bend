import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/awake.bend as Aw
import ./rel.bend as Re
import ../../../../Shared/proofs/nums.bend as Nms

# A state of Native in the machine's buffers
# ==========================================
#
# A buffer is a list of words of 64 bits here, each one two words of the buffer, the low half first:
# 0, control: the registers of Native from 8 on, then the pages (Counts), the calls that have not returned
# from 32 on, and the frames from 64 on; 1, the cells; 2, the arrays.

# the place of the word i of 64 bits
def At(i: Nat) -> U32:
  O.Left(U32.from_nat(i), 1n)

# the word i of the buffer b is w
def Has(+n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +b: U32, +i: Nat) -> Data:
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), W.Holds(m, b, At(i), lo, hi))>>

# the words ws are there from the word i on
def Words(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +i: Nat) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{+w, rest}:
      K.P2(Has(n, w, m, b, i), Words(rest, n, m, b, 1n+i))

# what control says of p pages: a lane among others finds 0 there (w: the program has a host)
def Shown(w: Bool, p: Nat) -> U32:
  Bool.pick(U32, w, U32.from_nat(p), 0)

# The buffer b has room for p pages and more. The program counts them in the register i, and in the next one
# those that the host gave, which may be more
def Counts(+w: Bool, +m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat) -> Data:
  Sigma<&2, &2, Nat, q => K.P2({Nat.is_le(p, q) == True{} : Bool}, K.P2({Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, K.P2({W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
    K.P2(W.Holds(m, 0, At(i), Shown(w, p), 0), W.Holds(m, 0, At(1n+i), Shown(w, q), 0)))))>

def counts.own(+w: Bool, h: {w == True{} : Bool}, +m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, c: Counts(True{}, m, b, i, p)) -> Counts(w, m, b, i, p):
  %Equal.sym(Bool, w, True{}, h) : Counts(_, m, b, i, p)
  c

def counts.mine(+w: Bool, h: {w == True{} : Bool}, +m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, c: Counts(w, m, b, i, p)) -> Counts(True{}, m, b, i, p):
  %h : Counts(_, m, b, i, p)
  c

# the arrays are the word 1 of the memory of Native (defaulting to Nil{} / 1 page before first flat_set/flat_grow)
def Arrays(+w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers) -> Data:
  K.P2(Words(Nt.Flat.ws(w), n, m, 2, 0n), Counts(Re.Nums.has_host(n), m, 2, Nms.n18(), Nt.Flat.pages(w)))

# The registers of the program, in the slots from 8 on. One lane has 8 of them. The runtime of a lane among others has up to 24, and the counts of pages stand in the slots 16 to 19:
# so its registers 8 to 11 are blank, a word of which nothing is known, and no code uses them (./valid.bend)
def Blank() -> Nt.Wd:
  Nt.Wd.raw{Nil{}}

def Blanks(k: Nat, gs: List<&2, Nt.Wd>) -> Data:
  match k gs:
    case 0n _:
      Unit
    case 1n+_ Nil{}:
      Unit
    case 1n+p Con{w, rest}:
      K.P2({w == Blank() : Nt.Wd}, Blanks(p, rest))

# the first k words, and then 4 blanks
def Gap(k: Nat, gs: List<&2, Nt.Wd>) -> Data:
  match k gs:
    case 0n gs0:
      Blanks(4n, gs0)
    case 1n+_ Nil{}:
      Unit
    case 1n+p Con{_, rest}:
      Gap(p, rest)

def Regs(+gs: List<&2, Nt.Wd>) -> Data:
  K.P2(Li.Le(Nv.Wds.length(gs), 24n), Gap(8n, gs))

def regs.le(+gs: List<&2, Nt.Wd>, h: Regs(gs)) -> Li.Le(Nv.Wds.length(gs), 24n):
  (l, _) = h
  l

def gap.nil(k: Nat) -> Gap(k, Nil{}):
  match k:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

def gap.few(k: Nat, gs: List<&2, Nt.Wd>, h: Li.Le(Nv.Wds.length(gs), k)) -> Gap(k, gs):
  match k gs h:
    case 0n Nil{} _:
      Unit{}
    case 0n Con{w, rest} h0:
      K.ff(Gap(0n, Con{w, rest}), h0)
    case 1n+_ Nil{} _:
      Unit{}
    case 1n+p Con{_, rest} h0:
      gap.few(p, rest, h0)

# one lane
def regs.one(+gs: List<&2, Nt.Wd>, +h: Li.Le(Nv.Wds.length(gs), 8n)) -> Regs(gs):
  (K.le.trans(Nv.Wds.length(gs), 8n, 24n, h, {==}), gap.few(8n, gs, h))

def gap.set(k: Nat, gs: List<&2, Nt.Wd>, i: Nat, +w: Nt.Wd, l: Li.Le(1n+i, k), h: Gap(k, gs)) -> Gap(k, Nt.Wds.set(gs, i, w)):
  match k gs i l h:
    case 0n gs0 i0 l0 _:
      K.ff(Gap(0n, Nt.Wds.set(gs0, i0, w)), l0)
    case 1n+p Nil{} 0n _ _:
      gap.nil(p)
    case 1n+(+p) Nil{} 1n+j l0 _:
      gap.set(p, Nil{}, j, w, l0, gap.nil(p))
    case 1n+_ Con{_, _} 0n _ h0:
      h0
    case 1n+p Con{_, rest} 1n+j l0 h0:
      gap.set(p, rest, j, w, l0, h0)

def blanks.nil(k: Nat) -> Blanks(k, Nil{}):
  match k:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

# behind the gap. A list that ends before gets blanks up to there
def blanks.far(k: Nat, gs: List<&2, Nt.Wd>, i: Nat, +w: Nt.Wd, l: Li.Le(k, i), h: Blanks(k, gs)) -> Blanks(k, Nt.Wds.set(gs, i, w)):
  match k gs i l h:
    case 0n _ _ _ _:
      Unit{}
    case 1n+p gs0 0n l0 _:
      K.ff(Blanks(1n+p, Nt.Wds.set(gs0, 0n, w)), l0)
    case 1n+(+p) Nil{} 1n+j l0 _:
      ({==}, blanks.far(p, Nil{}, j, w, l0, blanks.nil(p)))
    case 1n+p Con{_, rest} 1n+j l0 Tuple{e, more}:
      (e, blanks.far(p, rest, j, w, l0, more))

def gap.far(k: Nat, gs: List<&2, Nt.Wd>, i: Nat, +w: Nt.Wd, l: Li.Le(Nat.add(k, 4n), i), h: Gap(k, gs)) -> Gap(k, Nt.Wds.set(gs, i, w)):
  match k gs i l h:
    case 0n gs0 i0 l0 h0:
      blanks.far(4n, gs0, i0, w, l0, h0)
    case 1n+p gs0 0n l0 _:
      K.ff(Gap(1n+p, Nt.Wds.set(gs0, 0n, w)), l0)
    case 1n+(+p) Nil{} 1n+j l0 _:
      gap.far(p, Nil{}, j, w, l0, gap.nil(p))
    case 1n+p Con{_, rest} 1n+j l0 h0:
      gap.far(p, rest, j, w, l0, h0)

def Is(+n: Re.Nums, s: Nt.State, +m: Mm.Buffers) -> Data:
  match s:
    case Nt.State{+ws, gs, +p, _, _}:
      K.P2(Words(gs, n, m, 0, 8n), K.P2(Words(ws, n, m, 1, 0n), K.P2(Counts(Re.Nums.has_host(n), m, 1, Nms.n16(), p), Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m))))

# One word of many
# ----------------

def word.get(ws: List<&2, Nt.Wd>, k: Nat, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +i: Nat, +w: Nt.Wd, h: Words(ws, n, m, b, i), e: {List.get(&2, Nt.Wd, ws, k) == Some{w} : Maybe<&2, Nt.Wd>}) -> Has(n, w, m, b, Nat.add(k, i)):
  match ws k h:
    case Nil{} k0 _:
      K.none.some(Nt.Wd, Has(n, w, m, b, Nat.add(k0, i)), w, e)
    case Con{+v, _} 0n Tuple{x, _}:
      %K.some.inj(Nt.Wd, v, w, e) : Has(n, _, m, b, i)
      x
    case Con{_, rest} 1n++j Tuple{_, more}:
      %K.add.succ(j, i) : Has(n, w, m, b, _)
      word.get(rest, j, n, m, b, 1n+i, w, more, e)

# Slot addresses (At)
# -------------------

def at.u(+i: Nat) -> {At(i) == Gr.U(Nat.double(i)) : U32}:
  %Equal.sym(U32, U32.from_nat(i), Gr.U(i), N.u32.from(i)) : {O.Left(_, 1n) == Gr.U(Nat.double(i)) : U32}
  Nu.left(1n, i)

def at.next.u(+i: Nat) -> {U32.add(At(i), 1) == Gr.U(1n+Nat.double(i)) : U32}:
  %Equal.sym(U32, At(i), Gr.U(Nat.double(i)), at.u(i)) : {U32.add(_, 1) == Gr.U(1n+Nat.double(i)) : U32}
  %K.add.comm(Nat.double(i), 1n) : {U32.add(Gr.U(Nat.double(i)), 1) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(i), 1n)), U32.add(Gr.U(Nat.double(i)), Gr.U(1n)), Gr.nat(Nat.double(i), 1n))

def at.place(+a: Nat, +b: Nat) -> {At(Nat.add(a, b)) == S.Place(U32.from_nat(a), U32.from_nat(b)) : U32}:
  %Equal.sym(U32, U32.from_nat(a), Gr.U(a), N.u32.from(a)) : {O.Left(U32.from_nat(Nat.add(a, b)), 1n) == O.Left(U32.add(_, U32.from_nat(b)), 1n) : U32}
  %Equal.sym(U32, U32.from_nat(b), Gr.U(b), N.u32.from(b)) : {O.Left(U32.from_nat(Nat.add(a, b)), 1n) == O.Left(U32.add(Gr.U(a), _), 1n) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(a, b)), Gr.U(Nat.add(a, b)), N.u32.from(Nat.add(a, b))) : {O.Left(_, 1n) == O.Left(U32.add(Gr.U(a), Gr.U(b)), 1n) : U32}
  Equal.cong(U32, U32, x => O.Left(x, 1n), Gr.U(Nat.add(a, b)), U32.add(Gr.U(a), Gr.U(b)), Gr.nat(a, b))

def eq.dbl.succ(n: Nat) -> {Nat.is_eq(Nat.double(n), 1n+Nat.double(n)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      eq.dbl.succ(p)

def at.ne.next(+i: Nat, +hi: {N.fits(Nms.n31(), i) == True{} : Bool}) -> {U32.is_eq(At(i), U32.add(At(i), 1)) == False{} : Bool}:
  %Equal.sym(U32, At(i), Gr.U(Nat.double(i)), at.u(i)) : {U32.is_eq(_, U32.add(At(i), 1)) == False{} : Bool}
  %Equal.sym(U32, U32.add(At(i), 1), Gr.U(1n+Nat.double(i)), at.next.u(i)) : {U32.is_eq(Gr.U(Nat.double(i)), _) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(Nat.double(i)), Gr.U(1n+Nat.double(i))), Nat.is_eq(Nat.double(i), 1n+Nat.double(i)), False{},
    Nu.eq(Nat.double(i), 1n+Nat.double(i), Q.fits.double(i, Nms.n31(), hi), Q.fits.bit(True{}, i, Nms.n31(), hi)),
    eq.dbl.succ(i))

def eq.dbl.dbl(i: Nat, j: Nat) -> {Nat.is_eq(Nat.double(i), Nat.double(j)) == Nat.is_eq(i, j) : Bool}:
  match i j:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.dbl.dbl(p, q)

def eq.dbl.odd(i: Nat, j: Nat) -> {Nat.is_eq(Nat.double(i), 1n+Nat.double(j)) == False{} : Bool}:
  match i j:
    case 0n _:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.dbl.odd(p, q)

def eq.odd.dbl(i: Nat, j: Nat) -> {Nat.is_eq(1n+Nat.double(i), Nat.double(j)) == False{} : Bool}:
  match i j:
    case _ 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      eq.odd.dbl(p, q)

def apart.ne(+b: U32, +i: U32, +j: U32, h: {U32.is_eq(j, i) == False{} : Bool}) -> {W.Apart(b, i, b, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, h) : {Bool.or(Bool.not(U32.is_eq(b, b)), Bool.not(_)) == True{} : Bool}
  K.or.t(Bool.not(U32.is_eq(b, b)))

def apart.buf(+b: U32, +i: U32, +c: U32, +j: U32, h: {U32.is_eq(c, b) == False{} : Bool}) -> {W.Apart(b, i, c, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(c, b), False{}, h) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(j, i))) == True{} : Bool}
  {==}

def apart.at.ll(+b: U32, +i: Nat, +j: Nat, +hi: {N.fits(Nms.n31(), i) == True{} : Bool}, +hj: {N.fits(Nms.n31(), j) == True{} : Bool}, +hne: {Nat.is_eq(j, i) == False{} : Bool}) ->
  {W.Apart(b, At(i), b, At(j)) == True{} : Bool}:
  apart.ne(b, At(i), At(j),
    (%Equal.sym(U32, At(j), Gr.U(Nat.double(j)), at.u(j)) : {U32.is_eq(_, At(i)) == False{} : Bool};
     %Equal.sym(U32, At(i), Gr.U(Nat.double(i)), at.u(i)) : {U32.is_eq(Gr.U(Nat.double(j)), _) == False{} : Bool};
     Equal.trans(Bool, U32.is_eq(Gr.U(Nat.double(j)), Gr.U(Nat.double(i))), Nat.is_eq(Nat.double(j), Nat.double(i)), False{},
       Nu.eq(Nat.double(j), Nat.double(i), Q.fits.double(j, Nms.n31(), hj), Q.fits.double(i, Nms.n31(), hi)),
       Equal.trans(Bool, Nat.is_eq(Nat.double(j), Nat.double(i)), Nat.is_eq(j, i), False{}, eq.dbl.dbl(j, i), hne))))

def apart.at.hl(+b: U32, +i: Nat, +j: Nat, +hi: {N.fits(Nms.n31(), i) == True{} : Bool}, +hj: {N.fits(Nms.n31(), j) == True{} : Bool}) ->
  {W.Apart(b, U32.add(At(i), 1), b, At(j)) == True{} : Bool}:
  apart.ne(b, U32.add(At(i), 1), At(j),
    (%Equal.sym(U32, At(j), Gr.U(Nat.double(j)), at.u(j)) : {U32.is_eq(_, U32.add(At(i), 1)) == False{} : Bool};
     %Equal.sym(U32, U32.add(At(i), 1), Gr.U(1n+Nat.double(i)), at.next.u(i)) : {U32.is_eq(Gr.U(Nat.double(j)), _) == False{} : Bool};
     Equal.trans(Bool, U32.is_eq(Gr.U(Nat.double(j)), Gr.U(1n+Nat.double(i))), Nat.is_eq(Nat.double(j), 1n+Nat.double(i)), False{},
       Nu.eq(Nat.double(j), 1n+Nat.double(i), Q.fits.double(j, Nms.n31(), hj), Q.fits.bit(True{}, i, Nms.n31(), hi)),
       eq.dbl.odd(j, i))))

def apart.at.lh(+b: U32, +i: Nat, +j: Nat, +hi: {N.fits(Nms.n31(), i) == True{} : Bool}, +hj: {N.fits(Nms.n31(), j) == True{} : Bool}) ->
  {W.Apart(b, At(i), b, U32.add(At(j), 1)) == True{} : Bool}:
  apart.ne(b, At(i), U32.add(At(j), 1),
    (%Equal.sym(U32, U32.add(At(j), 1), Gr.U(1n+Nat.double(j)), at.next.u(j)) : {U32.is_eq(_, At(i)) == False{} : Bool};
     %Equal.sym(U32, At(i), Gr.U(Nat.double(i)), at.u(i)) : {U32.is_eq(Gr.U(1n+Nat.double(j)), _) == False{} : Bool};
     Equal.trans(Bool, U32.is_eq(Gr.U(1n+Nat.double(j)), Gr.U(Nat.double(i))), Nat.is_eq(1n+Nat.double(j), Nat.double(i)), False{},
       Nu.eq(1n+Nat.double(j), Nat.double(i), Q.fits.bit(True{}, j, Nms.n31(), hj), Q.fits.double(i, Nms.n31(), hi)),
       eq.odd.dbl(j, i))))

def apart.at.hh(+b: U32, +i: Nat, +j: Nat, +hi: {N.fits(Nms.n31(), i) == True{} : Bool}, +hj: {N.fits(Nms.n31(), j) == True{} : Bool}, +hne: {Nat.is_eq(j, i) == False{} : Bool}) ->
  {W.Apart(b, U32.add(At(i), 1), b, U32.add(At(j), 1)) == True{} : Bool}:
  apart.ne(b, U32.add(At(i), 1), U32.add(At(j), 1),
    (%Equal.sym(U32, U32.add(At(j), 1), Gr.U(1n+Nat.double(j)), at.next.u(j)) : {U32.is_eq(_, U32.add(At(i), 1)) == False{} : Bool};
     %Equal.sym(U32, U32.add(At(i), 1), Gr.U(1n+Nat.double(i)), at.next.u(i)) : {U32.is_eq(Gr.U(1n+Nat.double(j)), _) == False{} : Bool};
     Equal.trans(Bool, U32.is_eq(Gr.U(1n+Nat.double(j)), Gr.U(1n+Nat.double(i))), Nat.is_eq(1n+Nat.double(j), 1n+Nat.double(i)), False{},
       Nu.eq(1n+Nat.double(j), 1n+Nat.double(i), Q.fits.bit(True{}, j, Nms.n31(), hj), Q.fits.bit(True{}, i, Nms.n31(), hi)),
       Equal.trans(Bool, Nat.is_eq(Nat.double(j), Nat.double(i)), Nat.is_eq(j, i), False{}, eq.dbl.dbl(j, i), hne))))

# What the host and the machine write between two dispatches
# ----------------------------------------------------------

def far(+b: U32, +j: U32, h: {U32.is_eq(b, 0) == False{} : Bool}) -> Lo.Yes(Lo.Far(b, j)):
  %Equal.sym(Bool, U32.is_eq(b, 0), False{}, h) : Lo.Yes(Bool.or(Bool.not(_), Bool.not(U32.is_lt(j, 12))))
  {==}

def far.ctl(+j: U32, h: {U32.is_lt(j, 12) == False{} : Bool}) -> Lo.Yes(Lo.Far(0, j)):
  %Equal.sym(Bool, U32.is_lt(j, 12), False{}, h) : Lo.Yes(Bool.or(False{}, Bool.not(_)))
  {==}

def at.far.lo(+i: Nat, +hi: {N.fits(Nms.n31(), i) == True{} : Bool}, +hge: Li.Le(6n, i)) -> Lo.Yes(Lo.Far(0, At(i))):
  far.ctl(At(i),
    (%Equal.sym(U32, At(i), Gr.U(Nat.double(i)), at.u(i)) : {U32.is_lt(_, 12) == False{} : Bool};
     Nu.lt.no(Nat.double(i), 12n, Q.fits.double(i, Nms.n31(), hi), {==},
       Li.le([i], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}, Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{12n}, Li.E.d{Li.E.v{0n}}, (hge, (hge, Unit{})), {==}))))

def at.far.hi(+i: Nat, +hi: {N.fits(Nms.n31(), i) == True{} : Bool}, +hge: Li.Le(6n, i)) -> Lo.Yes(Lo.Far(0, U32.add(At(i), 1))):
  far.ctl(U32.add(At(i), 1),
    (%Equal.sym(U32, U32.add(At(i), 1), Gr.U(1n+Nat.double(i)), at.next.u(i)) : {U32.is_lt(_, 12) == False{} : Bool};
     Nu.lt.no(1n+Nat.double(i), 12n, Q.fits.bit(True{}, i, Nms.n31(), hi), {==},
       Li.le([i], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}, Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{12n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (hge, (hge, Unit{})), {==}))))

def holds.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +j: U32, +lo: U32, +hi: U32,
  +l: Lo.Lows(vs, m, m2), f1: Lo.Yes(Lo.Far(b, j)), f2: Lo.Yes(Lo.Far(b, U32.add(j, 1))), h: W.Holds(m, b, j, lo, hi)) ->
  W.Holds(m2, b, j, lo, hi):
  (x, y) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, j), Me.Read(m, b, j), Some{lo}, Lo.other(vs, m, m2, b, j, l, f1), x),
   Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(j, 1)), Me.Read(m, b, U32.add(j, 1)), Some{hi}, Lo.other(vs, m, m2, b, U32.add(j, 1), l, f2), y))

def word.low(+vs: List<&2, Lo.Low>, +n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat, +l: Lo.Lows(vs, m, m2), +g: {U32.is_eq(b, 0) == False{} : Bool}, h: Has(n, w, m, b, i)) -> Has(n, w, m2, b, i):
  (+lo, h1) = h
  (+hi, h2) = h1
  (r, h3) = h2
  (lo, (hi, (r, holds.low(vs, m, m2, b, At(i), lo, hi, l, far(b, At(i), g), far(b, U32.add(At(i), 1), g), h3))))

# LAW: cells and arrays stay as they are
def words.low(ws: List<&2, Nt.Wd>, +vs: List<&2, Lo.Low>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat, +l: Lo.Lows(vs, m, m2), +g: {U32.is_eq(b, 0) == False{} : Bool}, h: Words(ws, n, m, b, i)) -> Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x, more}:
      (word.low(vs, n, w, m, m2, b, i, l, g, x), words.low(rest, vs, n, m, m2, b, 1n+i, l, g, more))

def word.low.ctl(+vs: List<&2, Lo.Low>, +n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +m2: Mm.Buffers, +i: Nat, +l: Lo.Lows(vs, m, m2), +hi: {N.fits(Nms.n31(), i) == True{} : Bool}, +hge: Li.Le(6n, i), h: Has(n, w, m, 0, i)) -> Has(n, w, m2, 0, i):
  (+lo, h1) = h
  (+hi0, h2) = h1
  (r, h3) = h2
  (lo, (hi0, (r, holds.low(vs, m, m2, 0, At(i), lo, hi0, l, at.far.lo(i, hi, hge), at.far.hi(i, hi, hge), h3))))

# LAW: control slots from 6 on (registers, locals) stay as they are under Lows
def words.low.ctl(ws: List<&2, Nt.Wd>, +vs: List<&2, Lo.Low>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +i: Nat, +l: Lo.Lows(vs, m, m2),
  +hge: Li.Le(6n, i), +hf: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(ws), i)) == True{} : Bool}, h: Words(ws, n, m, 0, i)) ->
  Words(ws, n, m2, 0, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x, more}:
      +hi = N.fits.le(Nms.n31(), i, 1n+Nat.add(Nv.Wds.length(rest), i),
        Li.le([i, Nv.Wds.length(rest)], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hf)
      +hnext = {(%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), 1n+Nat.add(Nv.Wds.length(rest), i), K.add.succ(Nv.Wds.length(rest), i)) : {N.fits(Nms.n31(), _) == True{} : Bool}; hf) : {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(rest), 1n+i)) == True{} : Bool}}
      (word.low.ctl(vs, n, w, m, m2, i, l, hi, hge, x),
       words.low.ctl(rest, vs, n, m, m2, 1n+i, l, K.le.succ(6n, i, hge), hnext, more))

# LAW: page counts stay as they are under Lows
def counts.low(+w: Bool, +vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +l: Lo.Lows(vs, m, m2),
  +hge: Li.Le(6n, i), +hf: {N.fits(Nms.n31(), 1n+i) == True{} : Bool}, h: Counts(w, m, b, i, p)) -> Counts(w, m2, b, i, p):
  (+q, h1) = h
  (le, h2) = h1
  (lt, h3) = h2
  (sz, h4) = h3
  (hp, hq) = h4
  +hi = N.fits.le(Nms.n31(), i, 1n+i, K.le.succ(i, i, K.le.refl(i)), hf)
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, Lo.size(vs, m, m2, b, l), sz),
    (holds.low(vs, m, m2, 0, At(i), Shown(w, p), 0, l, at.far.lo(i, hi, hge), at.far.hi(i, hi, hge), hp),
     holds.low(vs, m, m2, 0, At(1n+i), Shown(w, q), 0, l, at.far.lo(1n+i, hf, K.le.succ(6n, i, hge)), at.far.hi(1n+i, hf, K.le.succ(6n, i, hge)), hq))))))

def arrays.map(+w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, h: Arrays(w, n, m),
  fw: @+ws: List<&2, Nt.Wd> -> Words(ws, n, m, 2, 0n) -> Words(ws, n, m2, 2, 0n),
  fc: @+p: Nat -> Counts(Re.Nums.has_host(n), m, 2, Nms.n18(), p) -> Counts(Re.Nums.has_host(n), m2, 2, Nms.n18(), p)) -> Arrays(w, n, m2):
  (a, b) = h
  (fw(Nt.Flat.ws(w))(a), fc(Nt.Flat.pages(w))(b))

def arrays.low(+w: Nt.Wd, +vs: List<&2, Lo.Low>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(vs, m, m2), h: Arrays(w, n, m)) -> Arrays(w, n, m2):
  arrays.map(w, n, m, m2, h, +ws => a => words.low(ws, vs, n, m, m2, 2, 0n, l, {==}, a), +p => b => counts.low(Re.Nums.has_host(n), vs, m, m2, 2, Nms.n18(), p, l, {==}, {==}, b))

def State.regs(s: Nt.State) -> List<&2, Nt.Wd>:
  match s:
    case Nt.State{_, gs, _, _, _}:
      gs

# LAW: the state of Native stays as it was under Lows
def is.low(+vs: List<&2, Lo.Low>, +n: Re.Nums, s: Nt.State, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(vs, m, m2),
  +hf: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(State.regs(s)), 8n)) == True{} : Bool},
  h: Is(n, s, m)) -> Is(n, s, m2):
  match s h:
    case Nt.State{+ws, gs, +p, _, _} Tuple{hgs, Tuple{hws, Tuple{hcnt, harr}}}:
      (words.low.ctl(gs, vs, n, m, m2, 8n, l, {==}, hf, hgs),
       (words.low(ws, vs, n, m, m2, 1, 0n, l, {==}, hws),
        (counts.low(Re.Nums.has_host(n), vs, m, m2, 1, Nms.n16(), p, l, {==}, {==}, hcnt),
         arrays.low(Nt.Mem.get(ws, Nt.Flat.at()), vs, n, m, m2, l, harr))))

# LAW: code in buffer 3 stays as it was under Lows

# What a 64-bit write (T.Puts) preserves and updates
# --------------------------------------------------

def holds.put.other(+m: Mm.Buffers, +b0: U32, +j0: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +b: U32, +j: U32, +lo: U32, +hi: U32,
  +p: W.Put(m, b0, j0, l0, h0, m2),
  g1: {W.Apart(b0, j0, b, j) == True{} : Bool}, g2: {W.Apart(b0, U32.add(j0, 1), b, j) == True{} : Bool},
  g3: {W.Apart(b0, j0, b, U32.add(j, 1)) == True{} : Bool}, g4: {W.Apart(b0, U32.add(j0, 1), b, U32.add(j, 1)) == True{} : Bool},
  h: W.Holds(m, b, j, lo, hi)) -> W.Holds(m2, b, j, lo, hi):
  (x, y) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, j), Me.Read(m, b, j), Some{lo}, W.puts.other(m, b0, j0, l0, h0, m2, b, j, p, g1, g2), x),
   Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(j, 1)), Me.Read(m, b, U32.add(j, 1)), Some{hi}, W.puts.other(m, b0, j0, l0, h0, m2, b, U32.add(j, 1), p, g3, g4), y))

def word.put.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +b: U32, +i: Nat,
  +p: W.Put(m, b0, j0, l0, h0, m2), +hne: {U32.is_eq(b, b0) == False{} : Bool}, h: Has(n, w, m, b, i)) -> Has(n, w, m2, b, i):
  (+lo, h1) = h
  (+hi, h2) = h1
  (r, h3) = h2
  (lo, (hi, (r, holds.put.other(m, b0, j0, l0, h0, m2, b, At(i), lo, hi, p,
    apart.buf(b0, j0, b, At(i), hne), apart.buf(b0, U32.add(j0, 1), b, At(i), hne),
    apart.buf(b0, j0, b, U32.add(At(i), 1), hne), apart.buf(b0, U32.add(j0, 1), b, U32.add(At(i), 1), hne), h3))))

def words.put.buf(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b0: U32, +j0: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +b: U32, +i: Nat,
  +p: W.Put(m, b0, j0, l0, h0, m2), +hne: {U32.is_eq(b, b0) == False{} : Bool}, h: Words(ws, n, m, b, i)) -> Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x, more}:
      (word.put.buf(m, b0, j0, l0, h0, m2, n, w, b, i, p, hne, x),
       words.put.buf(rest, m, b0, j0, l0, h0, m2, n, b, 1n+i, p, hne, more))

def word.put.at(+m: Mm.Buffers, +b: U32, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat,
  +p: W.Put(m, b, At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool}, +hi: {N.fits(Nms.n31(), i) == True{} : Bool},
  +hne: {Nat.is_eq(i, k) == False{} : Bool}, h: Has(n, w, m, b, i)) -> Has(n, w, m2, b, i):
  (+lo, h1) = h
  (+hi0, h2) = h1
  (r, h3) = h2
  (lo, (hi0, (r, holds.put.other(m, b, At(k), l0, h0, m2, b, At(i), lo, hi0, p,
    apart.at.ll(b, k, i, hk, hi, hne), apart.at.hl(b, k, i, hk, hi),
    apart.at.lh(b, k, i, hk, hi), apart.at.hh(b, k, i, hk, hi, hne), h3))))

# writing at k >= i + len(ws) leaves Words(ws, ..., i) unchanged
def words.put.above(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b: U32, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat,
  +p: W.Put(m, b, At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool},
  +hle: Li.Le(Nat.add(Nv.Wds.length(ws), i), k), h: Words(ws, n, m, b, i)) -> Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x, more}:
      +hlt = Li.le([i, Nv.Wds.length(rest), k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +hi = N.fits.le(Nms.n31(), i, k, Li.le([i, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hlt, Unit{}), {==}), hk)
      +hle2 = {(%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), 1n+Nat.add(Nv.Wds.length(rest), i), K.add.succ(Nv.Wds.length(rest), i)) : Li.Le(_, k); hle) : Li.Le(Nat.add(Nv.Wds.length(rest), 1n+i), k)}
      (word.put.at(m, b, k, l0, h0, m2, n, w, i, p, hk, hi, K.lt.ne(i, k, K.le.lt(i, k, hlt)), x),
       words.put.above(rest, m, b, k, l0, h0, m2, n, 1n+i, p, hk, hle2, more))

# LAW: writing at the end of ws extends Words by Nt.Wds.snoc
def words.put.snoc(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat,
  +p: W.Put(m, b, At(Nat.add(Nv.Wds.length(ws), i)), l0, h0, m2),
  +hk: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(ws), i)) == True{} : Bool},
  hr: Re.Is(n, w, l0, h0), h: Words(ws, n, m, b, i)) -> Words(Nt.Wds.snoc(ws, w), n, m2, b, i):
  match ws h:
    case Nil{} _:
      ((l0, (h0, (hr, W.puts.there(m, b, At(i), l0, h0, m2, at.ne.next(i, hk), p)))), Unit{})
    case Con{+v, +rest} Tuple{x, more}:
      +k : Nat = 1n+Nat.add(Nv.Wds.length(rest), i)
      +hlt = Li.le([i, Nv.Wds.length(rest)], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==})
      +hi = N.fits.le(Nms.n31(), i, k, Li.le([i, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hlt, Unit{}), {==}), hk)
      +ek = K.add.succ(Nv.Wds.length(rest), i)
      (word.put.at(m, b, k, l0, h0, m2, n, v, i, p, hk, hi, K.lt.ne(i, k, K.le.lt(i, k, hlt)), x),
       words.put.snoc(rest, m, b, l0, h0, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), k, ek) : W.Put(m, b, At(_), l0, h0, m2); p),
         (%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), k, ek) : {N.fits(Nms.n31(), _) == True{} : Bool}; hk), hr, more))

# writing to buffer 0 at slot k >= 20 leaves Counts(m, b, i, p) unchanged (for i = 16 or 18)
def counts.put.ctl(+w: Bool, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +b: U32, +i: Nat, +pg: Nat,
  +p: W.Put(m, 0, At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool}, +hlt: Li.Le(2n+i, k), h: Counts(w, m, b, i, pg)) ->
  Counts(w, m2, b, i, pg):
  (+q, h1) = h
  (le, h2) = h1
  (lt, h3) = h2
  (sz, h4) = h3
  (hp, hq) = h4
  +hi = N.fits.le(Nms.n31(), i, k, Li.le([i, k], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hlt, Unit{}), {==}), hk)
  +hi1 = N.fits.le(Nms.n31(), 1n+i, k, Li.le([i, k], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hlt, Unit{}), {==}), hk)
  +ne0 = K.lt.ne(i, k, K.le.lt(i, k, Li.le([i, k], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hlt, Unit{}), {==})))
  +ne1 = K.lt.ne(1n+i, k, K.le.lt(1n+i, k, hlt))
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, At(k), l0, h0, m2, b, p), sz),
    (holds.put.other(m, 0, At(k), l0, h0, m2, 0, At(i), Shown(w, pg), 0, p,
      apart.at.ll(0, k, i, hk, hi, ne0), apart.at.hl(0, k, i, hk, hi), apart.at.lh(0, k, i, hk, hi), apart.at.hh(0, k, i, hk, hi, ne0), hp),
     holds.put.other(m, 0, At(k), l0, h0, m2, 0, At(1n+i), Shown(w, q), 0, p,
      apart.at.ll(0, k, 1n+i, hk, hi1, ne1), apart.at.hl(0, k, 1n+i, hk, hi1), apart.at.lh(0, k, 1n+i, hk, hi1), apart.at.hh(0, k, 1n+i, hk, hi1, ne1), hq))))))

def arrays.put.ctl(w: Nt.Wd, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums,
  +p: W.Put(m, 0, At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool}, +h20: Li.Le(Nms.n20(), k), h: Arrays(w, n, m)) -> Arrays(w, n, m2):
  arrays.map(w, n, m, m2, h, +ws => a => words.put.buf(ws, m, 0, At(k), l0, h0, m2, n, 2, 0n, p, {==}, a), +pg => b => counts.put.ctl(Re.Nums.has_host(n), m, k, l0, h0, m2, 2, Nms.n18(), pg, p, hk, h20, b))

# LAW: writing to a local (k >= 20, above registers and counts) leaves Is(n, s, m) unchanged
def is.put.ctl(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, s: Nt.State,
  +p: W.Put(m, 0, At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool}, +h20: Li.Le(Nms.n20(), k),
  +hgs: Li.Le(Nat.add(Nv.Wds.length(State.regs(s)), 8n), k),
  h: Is(n, s, m)) -> Is(n, s, m2):
  match s h:
    case Nt.State{+ws, gs, +pg, _, _} Tuple{hg, Tuple{hw, Tuple{hc, ha}}}:
      (words.put.above(gs, m, 0, k, l0, h0, m2, n, 8n, p, hk, hgs, hg),
       (words.put.buf(ws, m, 0, At(k), l0, h0, m2, n, 1, 0n, p, {==}, hw),
        (counts.put.ctl(Re.Nums.has_host(n), m, k, l0, h0, m2, 1, Nms.n16(), pg, p, hk, Li.le([k], [Li.Two{Li.E.k{Nms.n20()}, Li.E.v{0n}}], Li.E.k{Nms.n18()}, Li.E.v{0n}, (h20, Unit{}), {==}), hc),
         arrays.put.ctl(Nt.Mem.get(ws, Nt.Flat.at()), m, k, l0, h0, m2, n, p, hk, h20, ha))))

# LAW: writing to buffer 0 leaves Code in buffer 3 unchanged

# LAW: writing to buffer 0 at slot k >= 6 leaves Aw.Calm unchanged
def calm.put.ctl(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +two: U32,
  +p: W.Put(m, 0, At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool}, +hge: Li.Le(6n, k), h: Aw.Calm(m, two)) -> Aw.Calm(m2, two):
  (bg, h1) = h
  (r0, h2) = h1
  (r1, r4) = h2
  +ne0 = K.lt.ne(0n, k, K.le.lt(0n, k, Li.le([k], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (hge, Unit{}), {==})))
  (Lo.big.move(m, m2, bg, W.puts.size(m, 0, At(k), l0, h0, m2, 0, p)),
   (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 0), Me.Read(m, 0, 0), Some{0},
     W.puts.other(m, 0, At(k), l0, h0, m2, 0, 0, p, apart.at.ll(0, k, 0n, hk, {==}, ne0), apart.at.hl(0, k, 0n, hk, {==})), r0),
    (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 1), Me.Read(m, 0, 1), Some{0},
     W.puts.other(m, 0, At(k), l0, h0, m2, 0, 1, p, apart.at.lh(0, k, 0n, hk, {==}), apart.at.hh(0, k, 0n, hk, {==}, ne0)), r1),
     Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Some{two},
      W.puts.other(m, 0, At(k), l0, h0, m2, 3, 4, p, {==}, {==}), r4))))
