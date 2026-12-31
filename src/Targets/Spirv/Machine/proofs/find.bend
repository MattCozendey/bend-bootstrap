import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/value.bend as Vl
import ./operand.bend as O
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./lets.bend as L

# Bits.find finds the lane that has the offer
# ===========================================

def Xs() -> Data:
  List<&2, U32>

# numbers of words
# ----------------

def ge.not(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def cmp.small(+a: Nat, +b: Nat, ha: S.Small(a), hb: S.Small(b)) -> {U32.cmp(Gr.U(a), Gr.U(b)) == Nat.cmp(a, b) : Cmp}:
  No.cmp(Nu.n32(), a, b, S.small.fits(a, ha), S.small.fits(b, hb))

def ge.small(+a: Nat, +b: Nat, ha: S.Small(a), hb: S.Small(b)) -> {U32.is_ge(Gr.U(a), Gr.U(b)) == Nat.is_ge(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(Gr.U(a), Gr.U(b)), Nat.cmp(a, b), cmp.small(a, b, ha, hb))

def lt.small(+a: Nat, +b: Nat, ha: S.Small(a), hb: S.Small(b)) -> {U32.is_lt(Gr.U(a), Gr.U(b)) == Nat.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Gr.U(a), Gr.U(b)), Nat.cmp(a, b), cmp.small(a, b, ha, hb))

def ge.le(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == True{} : Bool}) -> Li.Le(b, a):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+b):
      K.ff(Li.Le(1n+b, 0n), h)
    case 1n+(+a) 0n:
      {==}
    case 1n+(+a) 1n+(+b):
      ge.le(a, b, h)

def ge.lt(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == False{} : Bool}) -> Li.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.ft(Li.Le(1n, 0n), h)
    case 0n 1n+(+b):
      K.le.of_zero(b)
    case 1n+(+a) 0n:
      K.ft(Li.Le(2n+a, 0n), h)
    case 1n+(+a) 1n+(+b):
      ge.lt(a, b, h)

def sub.small(+a: Nat, +b: Nat, h: Li.Le(b, a)) -> {U32.sub(Gr.U(a), Gr.U(b)) == Gr.U(Nat.sub(a, b)) : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.sub(Nu.n32(), N.from(Nu.n32(), a), N.from(Nu.n32(), b)), N.from(Nu.n32(), Nat.sub(a, b)), N.sub.le(a, b, Nu.n32(), h))

# A step
# ------

# the offer is the one with t before it among the lanes from j on, whose offers are the columns of ys
def At(+ws: Xs(), +t: Nat, +j: Nat, +ys: Xs()) -> Data:
  K.P2(L.Room(ws), L.Has.all([L.Known{G.T2(), Gr.U(t)}, L.Known{G.J(), Gr.U(j)}, L.Known{G.GL(), C.Col(2n, ys)}, L.Known{G.GH(), C.Col(3n, ys)}, L.Known{G.CL(), C.Col(4n, ys)}], ws))

# the code c takes the lane from vs to a state where the offer r of hs is among m lanes; base: the number of the first lane of hs
def Went(+c: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +hs: Xs(), +base: Nat, +r: Nat, +m: Nat) -> Type:
  Sigma<Xs(), ws => Sigma<Nat, i => Sigma<Nat, t => S.Near(hs, r, i, t, m) & At(ws, t, Nat.add(base, i), Bt.After(i, hs)) &
    {Me.Code.run(c, n, 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & Bt.Vars.but(Bt.Find.vars(), vs, ws)>>>

# the word w is the number m, which is a shift of a word
def Shift(+m: Nat, +w: U32) -> Data:
  K.P2({w == Gr.U(m) : U32}, K.P2({U32.to_nat(w) == m : Nat}, K.P2(Li.Le(m, 16n), {U32.sub(U32.shln(1, U32.to_nat(w)), 1) == C.Mask(m) : U32})))

def Known(+t: Nat, +j: Nat, +ys: Xs()) -> L.Sets():
  [L.Known{G.T2(), Gr.U(t)}, L.Known{G.J(), Gr.U(j)}, L.Known{G.GL(), C.Col(2n, ys)}, L.Known{G.GH(), C.Col(3n, ys)}, L.Known{G.CL(), C.Col(4n, ys)}]

def Body(+w: U32) -> Sh.Code:
  Ma.Let(G.T2(), Ma.Sub(G.V(G.T2()), G.V(G.KL())), Ma.Let(G.GL(), Ma.Shr(G.V(G.GL()), w), Ma.Let(G.GH(), Ma.Shr(G.V(G.GH()), w), Ma.Let(G.CL(), Ma.Shr(G.V(G.CL()), w), Ma.Let(G.J(), Ma.Add(G.V(G.J()), G.K(w)), Ma.End())))))

def step.open(+w: U32) -> {G.Bits.step(w) == Ma.Let(G.KL(), G.Offers(G.K(U32.sub(U32.shln(1, U32.to_nat(w)), 1)), G.V(G.GL()), G.V(G.GH()), G.V(G.CL())), G.When(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Body(w))) : Sh.Code}:
  {==}

def shr.if(b: Bool, +k: Nat, +x: U32, e: {b == True{} : Bool}) -> {Me.Of(Vl.Int.shift.if(Nu.n32(), b, Sx.Opc.ShiftRightLogical{}, Me.Word.of(x), k)) == Some{O.Right(x, k)} : Maybe<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({None{} == Some{O.Right(x, k)} : Maybe<&2, U32>}, e)

def shr.by(+m: Nat, +w: U32, +x: U32, +e: {U32.to_nat(w) == m : Nat}, h: Li.Le(m, 16n)) -> {Me.Bin.eval(Sh.Bin.shr{}, x, w) == Some{O.Right(x, m)} : Maybe<&2, U32>}:
  %Equal.sym(Nat, U32.to_nat(w), m, e) : {Me.Of(Vl.Int.shift(Nu.n32(), Sx.Opc.ShiftRightLogical{}, Me.Word.of(x), _)) == Some{O.Right(x, m)} : Maybe<&2, U32>}
  shr.if(Nat.is_lt(m, Nu.n32()), m, x, K.le.lt(m, Nu.n32(), K.le.trans(1n+m, 17n, Nu.n32(), h, {==})))

# the word of the lanes behind the next m ones
def shr.lanes(+m: Nat, +w: U32, +k: Nat, +i: Nat, +hs: Xs(), +e: {U32.to_nat(w) == m : Nat}, +h: Li.Le(m, 16n), +g: Li.Le(List.length(&2, U32, hs), Nu.n32())) ->
    {Me.Bin.eval(Sh.Bin.shr{}, C.Col(k, Bt.After(i, hs)), w) == Some{C.Col(k, Bt.After(Nat.add(i, m), hs))} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shr{}, C.Col(k, Bt.After(i, hs)), w), Some{O.Right(C.Col(k, Bt.After(i, hs)), m)}, Some{C.Col(k, Bt.After(Nat.add(i, m), hs))}, shr.by(m, w, C.Col(k, Bt.After(i, hs)), e, h),
    Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, O.Right(C.Col(k, Bt.After(i, hs)), m), C.Col(k, Bt.After(Nat.add(i, m), hs)),
      (%S.after.after(i, m, hs) : {O.Right(C.Col(k, Bt.After(i, hs)), m) == C.Col(k, _) : U32};
       C.right.col(m, k, Bt.After(i, hs), S.after.long(i, Nu.n32(), hs, K.le.trans(List.length(&2, U32, hs), Nu.n32(), Nat.add(i, Nu.n32()), g, K.le.right(i, Nu.n32())))))))

def add.lanes(+base: Nat, +i: Nat, +m: Nat, +w: U32, +e: {w == Gr.U(m) : U32}) -> {Some{U32.add(Gr.U(Nat.add(base, i)), w)} == Some{Gr.U(Nat.add(base, Nat.add(i, m)))} : Maybe<&2, U32>}:
  %Equal.sym(U32, w, Gr.U(m), e) : {Some{U32.add(Gr.U(Nat.add(base, i)), _)} == Some{Gr.U(Nat.add(base, Nat.add(i, m)))} : Maybe<&2, U32>}
  %Gr.nat(Nat.add(base, i), m) : {Some{_} == Some{Gr.U(Nat.add(base, Nat.add(i, m)))} : Maybe<&2, U32>}
  Equal.cong(Nat, Maybe<&2, U32>, n => Some{Gr.U(n)}, Nat.add(Nat.add(base, i), m), Nat.add(base, Nat.add(i, m)), K.add.assoc(base, i, m))

def Told(+t: Nat, +j: Nat, +ys: Xs(), +o: Nat) -> L.Sets():
  Con{L.Known{G.KL(), Gr.U(o)}, Known(t, j, ys)}

# after the body: s of the offers are left
def Moved(+s: Nat, +j: Nat, +zs: Xs(), +us: L.Sets()) -> L.Sets():
  Con{L.Known{G.J(), Gr.U(j)}, Con{L.Known{G.CL(), C.Col(4n, zs)}, Con{L.Known{G.GH(), C.Col(3n, zs)}, Con{L.Known{G.GL(), C.Col(2n, zs)}, Con{L.Known{G.T2(), Gr.U(s)}, us}}}}}

def body(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +hs: Xs(), +base: Nat, +i: Nat, +t: Nat, +o: Nat, +m: Nat, +w: U32, +sh: Shift(m, w), +g: Li.Le(List.length(&2, U32, hs), Nu.n32()), +l: Li.Le(o, t), +r: L.Room(vs)) ->
    {Me.Code.run(Body(w), n, 0, 0, L.Puts(Told(t, Nat.add(base, i), Bt.After(i, hs), o), vs), bs) ==
      Some{Me.St{L.Puts(Moved(Nat.sub(t, o), Nat.add(base, Nat.add(i, m)), Bt.After(Nat.add(i, m), hs), Told(t, Nat.add(base, i), Bt.After(i, hs), o)), vs), bs}} : Maybe<&2, Me.St>}:
  match sh:
    case (+a, (+b, (+c, _))):
      +ys = Bt.After(i, hs)
      +zs = Bt.After(Nat.add(i, m), hs)
      +u0 = Told(t, Nat.add(base, i), ys, o)
      +u1 : L.Sets() = Con{L.Known{G.T2(), Gr.U(Nat.sub(t, o))}, u0}
      +u2 : L.Sets() = Con{L.Known{G.GL(), C.Col(2n, zs)}, u1}
      +u3 : L.Sets() = Con{L.Known{G.GH(), C.Col(3n, zs)}, u2}
      +u4 : L.Sets() = Con{L.Known{G.CL(), C.Col(4n, zs)}, u3}
      +c5 = Ma.End()
      +c4 = Ma.Let(G.J(), Ma.Add(G.V(G.J()), G.K(w)), c5)
      +c3 = Ma.Let(G.CL(), Ma.Shr(G.V(G.CL()), w), c4)
      +c2 = Ma.Let(G.GH(), Ma.Shr(G.V(G.GH()), w), c3)
      +c1 = Ma.Let(G.GL(), Ma.Shr(G.V(G.GL()), w), c2)
      +end = {Some{Me.St{L.Puts(Moved(Nat.sub(t, o), Nat.add(base, Nat.add(i, m)), zs, u0), vs), bs}} : Maybe<&2, Me.St>}
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Body(w), n, 0, 0, L.Puts(u0, vs), bs), Me.Code.run(c1, n, 0, 0, L.Puts(u1, vs), bs), end,
        L.set(G.T2(), Ma.Sub(G.V(G.T2()), G.V(G.KL())), c1, n, u0, vs, bs, Gr.U(Nat.sub(t, o)), r, {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.sub(Gr.U(t), Gr.U(o)), Gr.U(Nat.sub(t, o)), sub.small(t, o, l))),
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c1, n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(c2, n, 0, 0, L.Puts(u2, vs), bs), end, L.set(G.GL(), Ma.Shr(G.V(G.GL()), w), c2, n, u1, vs, bs, C.Col(2n, zs), r, {==}, shr.lanes(m, w, 2n, i, hs, b, c, g)),
          Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c2, n, 0, 0, L.Puts(u2, vs), bs), Me.Code.run(c3, n, 0, 0, L.Puts(u3, vs), bs), end, L.set(G.GH(), Ma.Shr(G.V(G.GH()), w), c3, n, u2, vs, bs, C.Col(3n, zs), r, {==}, shr.lanes(m, w, 3n, i, hs, b, c, g)),
            Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c3, n, 0, 0, L.Puts(u3, vs), bs), Me.Code.run(c4, n, 0, 0, L.Puts(u4, vs), bs), end, L.set(G.CL(), Ma.Shr(G.V(G.CL()), w), c4, n, u3, vs, bs, C.Col(4n, zs), r, {==}, shr.lanes(m, w, 4n, i, hs, b, c, g)),
              L.set(G.J(), Ma.Add(G.V(G.J()), G.K(w)), c5, n, u4, vs, bs, Gr.U(Nat.add(base, Nat.add(i, m))), r, {==}, add.lanes(base, i, m, w, a))))))

# what holds after it
def at.told(+vs: Xs(), +t: Nat, +j: Nat, +ys: Xs(), +o: Nat, +r: L.Room(vs)) -> At(L.Puts(Told(t, j, ys, o), vs), t, j, ys):
  +us = Told(t, j, ys, o)
  (L.room.puts(us, vs, r), (L.knows(us, vs, G.T2(), Gr.U(t), r, {==}, {==}), (L.knows(us, vs, G.J(), Gr.U(j), r, {==}, {==}), (L.knows(us, vs, G.GL(), C.Col(2n, ys), r, {==}, {==}),
    (L.knows(us, vs, G.GH(), C.Col(3n, ys), r, {==}, {==}), (L.knows(us, vs, G.CL(), C.Col(4n, ys), r, {==}, {==}), Unit{}))))))

def at.moved(+vs: Xs(), +s: Nat, +j: Nat, +zs: Xs(), +us: L.Sets(), +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us))) -> At(L.Puts(Moved(s, j, zs, us), vs), s, j, zs):
  +ws = Moved(s, j, zs, us)
  (L.room.puts(ws, vs, r), (L.knows(ws, vs, G.T2(), Gr.U(s), r, g, {==}), (L.knows(ws, vs, G.J(), Gr.U(j), r, g, {==}), (L.knows(ws, vs, G.GL(), C.Col(2n, zs), r, g, {==}),
    (L.knows(ws, vs, G.GH(), C.Col(3n, zs), r, g, {==}), (L.knows(ws, vs, G.CL(), C.Col(4n, zs), r, g, {==}), Unit{}))))))

def step.if(b: Bool, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +hs: Xs(), +base: Nat, +rk: Nat, +i: Nat, +t: Nat, +m: Nat, +w: U32, +sh: Shift(m, w), +g: Li.Le(List.length(&2, U32, hs), Nu.n32()), +r: L.Room(vs),
    +e: {Nat.is_ge(t, A.Opens(A.First(m, Bt.After(i, hs)))) == b : Bool}, near: S.Near(hs, rk, i, t, Nat.add(m, m)),
    +run: {Me.Code.run(G.Bits.step(w), n, 0, 0, vs, bs) == L.Branch(b, Body(w), Ma.End(), n, L.Puts(Told(t, Nat.add(base, i), Bt.After(i, hs), A.Opens(A.First(m, Bt.After(i, hs)))), vs), bs) : Maybe<&2, Me.St>}) ->
    Went(G.Bits.step(w), n, vs, bs, hs, base, rk, m):
  match b:
    case True{}:
      +ys = Bt.After(i, hs)
      +o = A.Opens(A.First(m, ys))
      +l = ge.le(t, o, e)
      +us = Told(t, Nat.add(base, i), ys, o)
      +ns = Moved(Nat.sub(t, o), Nat.add(base, Nat.add(i, m)), Bt.After(Nat.add(i, m), hs), us)
      (L.Puts(ns, vs), (Nat.add(i, m), (Nat.sub(t, o), (S.near.high(hs, rk, i, t, m, m, near, l), (at.moved(vs, Nat.sub(t, o), Nat.add(base, Nat.add(i, m)), Bt.After(Nat.add(i, m), hs), us, r, {==}),
        (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Bits.step(w), n, 0, 0, vs, bs), Me.Code.run(Body(w), n, 0, 0, L.Puts(us, vs), bs), Some{Me.St{L.Puts(ns, vs), bs}}, run, body(n, vs, bs, hs, base, i, t, o, m, w, sh, g, l, r)),
          L.but(ns, Bt.Find.vars(), vs, r, {==}, {==})))))))
    case False{}:
      +ys = Bt.After(i, hs)
      +o = A.Opens(A.First(m, ys))
      +us = Told(t, Nat.add(base, i), ys, o)
      (L.Puts(us, vs), (i, (t, (S.near.low(hs, rk, i, t, m, Nat.add(m, m), near, ge.lt(t, o, e)), (at.told(vs, t, Nat.add(base, i), ys, o, r), (run, L.but(us, Bt.Find.vars(), vs, r, {==}, {==})))))))

# the question that a step asks
def step.run(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +j: Nat, +t: Nat, +m: Nat, +w: U32, sh: Shift(m, w), +st: S.Small(t), +so: S.Small(A.Opens(A.First(m, ys))), a: At(vs, t, j, ys)) ->
    {Me.Code.run(G.Bits.step(w), n, 0, 0, vs, bs) == L.Branch(Nat.is_ge(t, A.Opens(A.First(m, ys))), Body(w), Ma.End(), n, L.Puts(Told(t, j, ys, A.Opens(A.First(m, ys))), vs), bs) : Maybe<&2, Me.St>}:
  match sh a:
    case Tuple{_, (_, (+c, +k))} Tuple{+r, +has}:
      +o = A.Opens(A.First(m, ys))
      +us = Known(t, j, ys)
      +e = G.Offers(G.K(U32.sub(U32.shln(1, U32.to_nat(w)), 1)), G.V(G.GL()), G.V(G.GH()), G.V(G.CL()))
      +d = G.When(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Body(w))
      +b = Nat.is_ge(t, o)
      %L.selfs(us, vs, has) : {Me.Code.run(G.Bits.step(w), n, 0, 0, _, bs) == L.Branch(b, Body(w), Ma.End(), n, L.Puts(Told(t, j, ys, o), vs), bs) : Maybe<&2, Me.St>}
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Bits.step(w), n, 0, 0, L.Puts(us, vs), bs), Me.Code.run(d, n, 0, 0, L.Puts(Told(t, j, ys, o), vs), bs), L.Branch(b, Body(w), Ma.End(), n, L.Puts(Told(t, j, ys, o), vs), bs),
        L.set(G.KL(), e, d, n, us, vs, bs, Gr.U(o), r, {==},
          Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, C.Offs(U32.sub(U32.shln(1, U32.to_nat(w)), 1), C.Col(2n, ys), C.Col(3n, ys), C.Col(4n, ys)), Gr.U(o),
            (%Equal.sym(U32, U32.sub(U32.shln(1, U32.to_nat(w)), 1), C.Mask(m), k) : {C.Offs(_, C.Col(2n, ys), C.Col(3n, ys), C.Col(4n, ys)) == Gr.U(o) : U32}; C.offs(m, ys, K.le.trans(m, 16n, Nu.n32(), c, {==}))))),
        L.if(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Body(w), Ma.End(), n, Told(t, j, ys, o), vs, bs, Me.Bit(b), b, r, {==}, Equal.cong(Bool, Maybe<&2, U32>, x => Some{Me.Bit(x)}, U32.is_ge(Gr.U(t), Gr.U(o)), b, ge.small(t, o, st, so)), L.bit.ne(b)))

def near.small(+hs: Xs(), +rk: Nat, +i: Nat, +t: Nat, +m: Nat, +s: S.Small(A.Opens(hs)), h: S.Near(hs, rk, i, t, m)) -> S.Small(t):
  match h:
    case (_, l):
      +o = A.Opens(A.First(m, Bt.After(i, hs)))
      K.le.trans(t, o, 448n, K.le.trans(t, 1n+t, o, K.le.succ(t, t, K.le.refl(t)), l), S.first.small(m, Bt.After(i, hs), S.after.small(i, hs, s)))

def step(+m: Nat, +w: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +hs: Xs(), +base: Nat, +rk: Nat, +i: Nat, +t: Nat, +sh: Shift(m, w), +g: Li.Le(List.length(&2, U32, hs), Nu.n32()), +s: S.Small(A.Opens(hs)),
    +near: S.Near(hs, rk, i, t, Nat.add(m, m)), +a: At(vs, t, Nat.add(base, i), Bt.After(i, hs))) -> Went(G.Bits.step(w), n, vs, bs, hs, base, rk, m):
  +ys = Bt.After(i, hs)
  step.if(Nat.is_ge(t, A.Opens(A.First(m, ys))), n, vs, bs, hs, base, rk, i, t, m, w, sh, g, K.p2.fst(L.Room(vs), L.Has.all(Known(t, Nat.add(base, i), ys), vs), a), {==}, near,
    step.run(n, vs, bs, ys, Nat.add(base, i), t, m, w, sh, near.small(hs, rk, i, t, Nat.add(m, m), s, near), S.first.small(m, ys, S.after.small(i, hs, s)), a))

# one code after another
def went.join(+c: Sh.Code, +d: Sh.Code, +n: U32, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +hs: Xs(), +base: Nat, +rk: Nat, +q: Nat, +run: {Me.Code.run(c, n, 0, 0, vs, bs) == Some{Me.St{us, bs}} : Maybe<&2, Me.St>}, but: Bt.Vars.but(Bt.Find.vars(), vs, us),
    a: Went(d, n, us, bs, hs, base, rk, q)) -> Went(G.Seq(c, d), n, vs, bs, hs, base, rk, q):
  match a:
    case (+ws, (+i, (+t, (near, (at, (+go, more)))))):
      (ws, (i, (t, (near, (at, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Seq(c, d), n, 0, 0, vs, bs), Me.Code.run(d, n, 0, 0, us, bs), Some{Me.St{ws, bs}}, L.seq(c, d, n, vs, bs, us, bs, run), go),
        L.but.trans(Bt.Find.vars(), vs, us, ws, but, more)))))))

def went.then(+c: Sh.Code, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +hs: Xs(), +base: Nat, +rk: Nat, +m: Nat, +q: Nat, a: Went(c, n, vs, bs, hs, base, rk, m),
    next: @+ws: Xs() -> @+i: Nat -> @+t: Nat -> S.Near(hs, rk, i, t, m) -> At(ws, t, Nat.add(base, i), Bt.After(i, hs)) -> Went(d, n, ws, bs, hs, base, rk, q)) -> Went(G.Seq(c, d), n, vs, bs, hs, base, rk, q):
  match a:
    case (+ws, (+i, (+t, (near, (at, (+run, but)))))):
      went.join(c, d, n, vs, ws, bs, hs, base, rk, q, run, but, next(ws)(i)(t)(near)(at))

def shift16() -> Shift(16n, 16):
  ({==}, ({==}, ({==}, {==})))

def shift8() -> Shift(8n, 8):
  ({==}, ({==}, ({==}, {==})))

def shift4() -> Shift(4n, 4):
  ({==}, ({==}, ({==}, {==})))

def shift2() -> Shift(2n, 2):
  ({==}, ({==}, ({==}, {==})))

def shift1() -> Shift(1n, 1):
  ({==}, ({==}, ({==}, {==})))

def Five() -> Sh.Code:
  G.Seq(G.Bits.step(16), G.Seq(G.Bits.step(8), G.Seq(G.Bits.step(4), G.Seq(G.Bits.step(2), G.Bits.step(1)))))

# among 32 lanes the five steps leave one
def five(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +hs: Xs(), +base: Nat, +rk: Nat, +i: Nat, +t: Nat, +g: Li.Le(List.length(&2, U32, hs), Nu.n32()), +s: S.Small(A.Opens(hs)),
    +near: S.Near(hs, rk, i, t, 32n), +a: At(vs, t, Nat.add(base, i), Bt.After(i, hs))) -> Went(Five(), n, vs, bs, hs, base, rk, 1n):
  went.then(G.Bits.step(16), G.Seq(G.Bits.step(8), G.Seq(G.Bits.step(4), G.Seq(G.Bits.step(2), G.Bits.step(1)))), n, vs, bs, hs, base, rk, 16n, 1n, step(16n, 16, n, vs, bs, hs, base, rk, i, t, shift16(), g, s, near, a),
    +v1 => +i1 => +t1 => +n1 => +a1 => went.then(G.Bits.step(8), G.Seq(G.Bits.step(4), G.Seq(G.Bits.step(2), G.Bits.step(1))), n, v1, bs, hs, base, rk, 8n, 1n, step(8n, 8, n, v1, bs, hs, base, rk, i1, t1, shift8(), g, s, n1, a1),
      +v2 => +i2 => +t2 => +n2 => +a2 => went.then(G.Bits.step(4), G.Seq(G.Bits.step(2), G.Bits.step(1)), n, v2, bs, hs, base, rk, 4n, 1n, step(4n, 4, n, v2, bs, hs, base, rk, i2, t2, shift4(), g, s, n2, a2),
        +v3 => +i3 => +t3 => +n3 => +a3 => went.then(G.Bits.step(2), G.Bits.step(1), n, v3, bs, hs, base, rk, 2n, 1n, step(2n, 2, n, v3, bs, hs, base, rk, i3, t3, shift2(), g, s, n3, a3),
          +v4 => +i4 => +t4 => +n4 => +a4 => step(1n, 1, n, v4, bs, hs, base, rk, i4, t4, shift1(), g, s, n4, a4)))))
