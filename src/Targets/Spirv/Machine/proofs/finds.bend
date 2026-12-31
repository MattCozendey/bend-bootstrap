import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./operand.bend as O
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./lets.bend as L
import ./find.bend as F

# A free lane finds the offer that is for it
# ==========================================

def Xs() -> Data:
  List<&2, U32>

def Low(+xs: Xs()) -> Xs():
  A.First(32n, xs)

def High(+xs: Xs()) -> Xs():
  Bt.After(32n, xs)

def Offers() -> Sh.Exp:
  G.Offers(G.None32(), G.V(G.GL()), G.V(G.GH()), G.V(G.CL()))

def Others() -> Sh.Code:
  Ma.Let(G.GL(), G.V(G.OH()), Ma.Let(G.GH(), G.V(G.PH()), Ma.Let(G.CL(), G.V(G.QH()), Ma.Let(G.J(), G.K(32), Ma.End()))))

def Other() -> Sh.Code:
  Ma.Let(G.T2(), Ma.Sub(G.V(G.T2()), G.V(G.KL())), Others())

def Choose() -> Sh.Code:
  G.Seq(G.When(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Other()), F.Five())

# what is known at the start
def Known(+r: Nat, +xs: Xs()) -> L.Sets():
  [L.Known{G.T2(), Gr.U(r)}, L.Known{G.OL(), C.Col(2n, xs)}, L.Known{G.OH(), C.Col(2n, High(xs))}, L.Known{G.PL(), C.Col(3n, xs)}, L.Known{G.PH(), C.Col(3n, High(xs))}, L.Known{G.QL(), C.Col(4n, xs)}, L.Known{G.QH(), C.Col(4n, High(xs))}]

def Four(+r: Nat, +xs: Xs()) -> L.Sets():
  Con{L.Known{G.CL(), C.Col(4n, xs)}, Con{L.Known{G.GH(), C.Col(3n, xs)}, Con{L.Known{G.GL(), C.Col(2n, xs)}, Con{L.Known{G.J(), 0}, Known(r, xs)}}}}

def Told(+r: Nat, +xs: Xs(), +o: Nat) -> L.Sets():
  Con{L.Known{G.KL(), Gr.U(o)}, Four(r, xs)}

def Moved(+r: Nat, +xs: Xs(), +o: Nat) -> L.Sets():
  Con{L.Known{G.J(), 32}, Con{L.Known{G.CL(), C.Col(4n, High(xs))}, Con{L.Known{G.GH(), C.Col(3n, High(xs))}, Con{L.Known{G.GL(), C.Col(2n, High(xs))}, Con{L.Known{G.T2(), Gr.U(Nat.sub(r, o))}, Told(r, xs, o)}}}}}

def known(+vs: Xs(), +r: Nat, +xs: Xs(), b: Bt.Board.read(vs, xs), t: Bt.Vars.has(vs, G.T2(), Gr.U(r))) -> L.Has.all(Known(r, xs), vs):
  match b:
    case (_, (_, ((a1, a2), ((b1, b2), (c1, c2))))):
      (t, (a1, (a2, (b1, (b2, (c1, (c2, Unit{})))))))

# up to the question
def start(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +r: Nat, +xs: Xs(), +ro: L.Room(vs), +h: L.Has.all(Known(r, xs), vs)) ->
    {Me.Code.run(G.Bits.find(), n, 0, 0, vs, bs) == Me.Code.run(Choose(), n, 0, 0, L.Puts(Told(r, xs, A.Opens(Low(xs))), vs), bs) : Maybe<&2, Me.St>}:
  +o = A.Opens(Low(xs))
  +u0 = Known(r, xs)
  +u1 : L.Sets() = Con{L.Known{G.J(), 0}, u0}
  +u2 : L.Sets() = Con{L.Known{G.GL(), C.Col(2n, xs)}, u1}
  +u3 : L.Sets() = Con{L.Known{G.GH(), C.Col(3n, xs)}, u2}
  +u4 : L.Sets() = Con{L.Known{G.CL(), C.Col(4n, xs)}, u3}
  +c5 = Choose()
  +c4 = Ma.Let(G.KL(), Offers(), c5)
  +c3 = Ma.Let(G.CL(), G.V(G.QL()), c4)
  +c2 = Ma.Let(G.GH(), G.V(G.PL()), c3)
  +c1 = Ma.Let(G.GL(), G.V(G.OL()), c2)
  +end = Me.Code.run(c5, n, 0, 0, L.Puts(Told(r, xs, o), vs), bs)
  %L.selfs(u0, vs, h) : {Me.Code.run(G.Bits.find(), n, 0, 0, _, bs) == end : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Bits.find(), n, 0, 0, L.Puts(u0, vs), bs), Me.Code.run(c1, n, 0, 0, L.Puts(u1, vs), bs), end, L.set(G.J(), G.K(0), c1, n, u0, vs, bs, 0, ro, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c1, n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(c2, n, 0, 0, L.Puts(u2, vs), bs), end, L.set(G.GL(), G.V(G.OL()), c2, n, u1, vs, bs, C.Col(2n, xs), ro, {==}, {==}),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c2, n, 0, 0, L.Puts(u2, vs), bs), Me.Code.run(c3, n, 0, 0, L.Puts(u3, vs), bs), end, L.set(G.GH(), G.V(G.PL()), c3, n, u2, vs, bs, C.Col(3n, xs), ro, {==}, {==}),
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c3, n, 0, 0, L.Puts(u3, vs), bs), Me.Code.run(c4, n, 0, 0, L.Puts(u4, vs), bs), end, L.set(G.CL(), G.V(G.QL()), c4, n, u3, vs, bs, C.Col(4n, xs), ro, {==}, {==}),
          L.set(G.KL(), Offers(), c5, n, u4, vs, bs, Gr.U(o), ro, {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, C.Offs(C.Mask(32n), C.Col(2n, xs), C.Col(3n, xs), C.Col(4n, xs)), Gr.U(o), C.offs(32n, xs, {==})))))))

# the other half of the lanes
def other(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +r: Nat, +xs: Xs(), +o: Nat, +ro: L.Room(vs), h: Li.Le(o, r)) ->
    {Me.Code.run(Other(), n, 0, 0, L.Puts(Told(r, xs, o), vs), bs) == Some{Me.St{L.Puts(Moved(r, xs, o), vs), bs}} : Maybe<&2, Me.St>}:
  +us : L.Sets() = Con{L.Known{G.T2(), Gr.U(Nat.sub(r, o))}, Told(r, xs, o)}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Other(), n, 0, 0, L.Puts(Told(r, xs, o), vs), bs), Me.Code.run(Others(), n, 0, 0, L.Puts(us, vs), bs), Some{Me.St{L.Puts(Moved(r, xs, o), vs), bs}},
    L.set(G.T2(), Ma.Sub(G.V(G.T2()), G.V(G.KL())), Others(), n, Told(r, xs, o), vs, bs, Gr.U(Nat.sub(r, o)), ro, {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.sub(Gr.U(r), Gr.U(o)), Gr.U(Nat.sub(r, o)), F.sub.small(r, o, h))),
    L.row(Others(), n, us, vs, bs, Moved(r, xs, o), ro, {==}, {==}, {==}))

# the offer that comes out
def Found(+n: U32, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +xs: Xs(), +r: Nat) -> Type:
  Sigma<Xs(), ws => Sigma<Nat, j => Sigma<Nat, k => {Nat.add(A.Opens(A.First(j, xs)), k) == r : Nat} & Li.Le(1n+k, A.Open(Gr.Nth(j, xs))) &
    {Me.Code.run(F.Five(), n, 0, 0, us, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & Bt.Vars.has(ws, G.J(), Gr.U(j)) & Bt.Vars.has(ws, G.T2(), Gr.U(k)) & Bt.Vars.but(Bt.Find.vars(), vs, ws)>>>

def low.is(+xs: Xs(), +i: Nat, +t: Nat, +r: Nat, h: K.P2({Nat.add(A.Opens(A.First(i, Low(xs))), t) == r : Nat}, Li.Le(1n+t, A.Open(Gr.Nth(i, Low(xs)))))) ->
    K.P2({Nat.add(A.Opens(A.First(i, xs)), t) == r : Nat}, Li.Le(1n+t, A.Open(Gr.Nth(i, xs)))):
  match h:
    case (e, +l):
      +b = K.le.trans(1n+i, List.length(&2, U32, Low(xs)), 32n, S.open.in(i, Low(xs), t, l), S.first.long(32n, xs))
      ((%S.first.first(i, 32n, xs, K.le.trans(i, 1n+i, 32n, K.le.succ(i, i, K.le.refl(i)), b)) : {Nat.add(A.Opens(_), t) == r : Nat}; e), (%S.nth.first(i, 32n, xs, b) : Li.Le(1n+t, A.Open(_)); l))

def low.done(+n: U32, +vs: Xs(), +us: Xs(), +ws: Xs(), +bs: Mm.Buffers, +xs: Xs(), +r: Nat, +j: Nat, +k: Nat, h: K.P2({Nat.add(A.Opens(A.First(j, xs)), k) == r : Nat}, Li.Le(1n+k, A.Open(Gr.Nth(j, xs)))),
    run: {Me.Code.run(F.Five(), n, 0, 0, us, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}, a: Bt.Vars.has(ws, G.J(), Gr.U(j)), b: Bt.Vars.has(ws, G.T2(), Gr.U(k)), but: Bt.Vars.but(Bt.Find.vars(), vs, ws)) -> Found(n, vs, us, bs, xs, r):
  match h:
    case (e, l):
      (ws, (j, (k, (e, (l, (run, (a, (b, but))))))))

def low.end(+n: U32, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +xs: Xs(), +r: Nat, but: Bt.Vars.but(Bt.Find.vars(), vs, us), w: F.Went(F.Five(), n, us, bs, Low(xs), 0n, r, 1n)) -> Found(n, vs, us, bs, xs, r):
  match w:
    case (+ws, (+i, (+t, (near, ((_, (a, (b, _))), (run, more)))))):
      low.done(n, vs, us, ws, bs, xs, r, i, t, low.is(xs, i, t, r, S.near.end(Low(xs), r, i, t, near)), run, b, a, L.but.trans(Bt.Find.vars(), vs, us, ws, but, more))

def high.is(+xs: Xs(), +i: Nat, +t: Nat, +s: Nat, +r: Nat, +q: {Nat.add(A.Opens(Low(xs)), s) == r : Nat}, h: K.P2({Nat.add(A.Opens(A.First(i, High(xs))), t) == s : Nat}, Li.Le(1n+t, A.Open(Gr.Nth(i, High(xs)))))) ->
    K.P2({Nat.add(A.Opens(A.First(Nat.add(32n, i), xs)), t) == r : Nat}, Li.Le(1n+t, A.Open(Gr.Nth(Nat.add(32n, i), xs)))):
  match h:
    case (e, l):
      +o = A.Opens(Low(xs))
      +p = A.Opens(A.First(i, High(xs)))
      ((%Equal.sym(Nat, A.Opens(A.First(Nat.add(32n, i), xs)), Nat.add(o, p), S.opens.parts(32n, i, xs)) : {Nat.add(_, t) == r : Nat};
        %Equal.sym(Nat, Nat.add(Nat.add(o, p), t), Nat.add(o, Nat.add(p, t)), K.add.assoc(o, p, t)) : {_ == r : Nat};
        %Equal.sym(Nat, Nat.add(p, t), s, e) : {Nat.add(o, _) == r : Nat}; q), (%S.nth.after(32n, i, xs) : Li.Le(1n+t, A.Open(_)); l))

def high.end(+n: U32, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +xs: Xs(), +s: Nat, +r: Nat, +q: {Nat.add(A.Opens(Low(xs)), s) == r : Nat}, but: Bt.Vars.but(Bt.Find.vars(), vs, us), w: F.Went(F.Five(), n, us, bs, High(xs), 32n, s, 1n)) -> Found(n, vs, us, bs, xs, r):
  match w:
    case (+ws, (+i, (+t, (near, ((_, (a, (b, _))), (run, more)))))):
      low.done(n, vs, us, ws, bs, xs, r, Nat.add(32n, i), t, high.is(xs, i, t, s, r, q, S.near.end(High(xs), s, i, t, near)), run, b, a, L.but.trans(Bt.Find.vars(), vs, us, ws, but, more))

def at.known(+us: L.Sets(), +vs: Xs(), +t: Nat, +j: Nat, +ys: Xs(), +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), a: {L.Look(us, vs, G.T2()) == Some{Gr.U(t)} : Maybe<&2, U32>}, b: {L.Look(us, vs, G.J()) == Some{Gr.U(j)} : Maybe<&2, U32>},
    c: {L.Look(us, vs, G.GL()) == Some{C.Col(2n, ys)} : Maybe<&2, U32>}, d: {L.Look(us, vs, G.GH()) == Some{C.Col(3n, ys)} : Maybe<&2, U32>}, e: {L.Look(us, vs, G.CL()) == Some{C.Col(4n, ys)} : Maybe<&2, U32>}) -> F.At(L.Puts(us, vs), t, j, ys):
  (L.room.puts(us, vs, r), (L.knows(us, vs, G.T2(), Gr.U(t), r, g, a), (L.knows(us, vs, G.J(), Gr.U(j), r, g, b), (L.knows(us, vs, G.GL(), C.Col(2n, ys), r, g, c), (L.knows(us, vs, G.GH(), C.Col(3n, ys), r, g, d), (L.knows(us, vs, G.CL(), C.Col(4n, ys), r, g, e), Unit{}))))))

def col.low(+k: Nat, +xs: Xs()) -> {Some{C.Col(k, xs)} == Some{C.Col(k, Low(xs))} : Maybe<&2, U32>}:
  Equal.cong(Word(Nu.n32()), Maybe<&2, U32>, w => Some{U32{w}}, Bt.Column(Nu.n32(), k, xs), Bt.Column(Nu.n32(), k, Low(xs)), Equal.sym(Word(Nu.n32()), Bt.Column(Nu.n32(), k, Low(xs)), Bt.Column(Nu.n32(), k, xs), S.column.first(Nu.n32(), k, xs)))

# what was only read is as it was
def but.over(+us: L.Sets(), +ks: Xs(), +vs: Xs(), +r: Nat, +xs: Xs(), +ro: L.Room(vs), +kn: L.Has.all(Known(r, xs), vs), +g: L.Yes(L.Sets.ok(us)), +a: L.Yes(L.Sets.of(us, ks))) -> Bt.Vars.but(ks, vs, L.Puts(us, L.Puts(Known(r, xs), vs))):
  %Equal.sym(Xs(), L.Puts(Known(r, xs), vs), vs, L.selfs(Known(r, xs), vs, kn)) : Bt.Vars.but(ks, vs, L.Puts(us, _))
  L.but(us, ks, vs, ro, g, a)

def Told.new(+r: Nat, +xs: Xs(), +o: Nat) -> L.Sets():
  [L.Known{G.KL(), Gr.U(o)}, L.Known{G.CL(), C.Col(4n, xs)}, L.Known{G.GH(), C.Col(3n, xs)}, L.Known{G.GL(), C.Col(2n, xs)}, L.Known{G.J(), 0}]

def Moved.new(+r: Nat, +xs: Xs(), +o: Nat) -> L.Sets():
  Con{L.Known{G.J(), 32}, Con{L.Known{G.CL(), C.Col(4n, High(xs))}, Con{L.Known{G.GH(), C.Col(3n, High(xs))}, Con{L.Known{G.GL(), C.Col(2n, High(xs))}, Con{L.Known{G.T2(), Gr.U(Nat.sub(r, o))}, Told.new(r, xs, o)}}}}}

def Went(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +r: Nat, +us: Xs()) -> Type:
  Sigma<Xs(), ws => {Me.Code.run(G.When(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Other()), n, 0, 0, us, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & Found(n, vs, ws, bs, xs, r)>

def half(b: Bool, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +r: Nat, +ro: L.Room(vs), +kn: L.Has.all(Known(r, xs), vs), +g: Li.Le(List.length(&2, U32, xs), 64n), +h: Li.Le(1n+r, A.Opens(xs)), +e: {Nat.is_ge(r, A.Opens(Low(xs))) == b : Bool},
    run: {Me.Code.run(G.When(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Other()), n, 0, 0, L.Puts(Told(r, xs, A.Opens(Low(xs))), vs), bs) == L.Branch(b, Other(), Ma.End(), n, L.Puts(Told(r, xs, A.Opens(Low(xs))), vs), bs) : Maybe<&2, Me.St>}) ->
    Went(n, vs, bs, xs, r, L.Puts(Told(r, xs, A.Opens(Low(xs))), vs)):
  match b:
    case True{}:
      +o = A.Opens(Low(xs))
      +hs = High(xs)
      +us = Moved(r, xs, o)
      +s = Nat.sub(r, o)
      +l = F.ge.le(r, o, e)
      +q = K.le.sub(o, r, l)
      +long = S.after.long(32n, 32n, xs, g)
      (L.Puts(us, vs), (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.When(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Other()), n, 0, 0, L.Puts(Told(r, xs, o), vs), bs), Me.Code.run(Other(), n, 0, 0, L.Puts(Told(r, xs, o), vs), bs), Some{Me.St{L.Puts(us, vs), bs}}, run, other(n, vs, bs, r, xs, o, ro, l)),
        high.end(n, vs, L.Puts(us, vs), bs, xs, s, r, q, but.over(Moved.new(r, xs, o), Bt.Find.vars(), vs, r, xs, ro, kn, {==}, {==}), F.five(n, L.Puts(us, vs), bs, hs, 32n, s, 0n, s, long, S.after.small(32n, xs, S.opens.small(xs, g)),
          ({==}, (%Equal.sym(Xs(), A.First(32n, hs), hs, S.first.all(32n, hs, long)) : Li.Le(1n+s, A.Opens(_));
            Li.lin([o, s, A.Opens(hs)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==},
              ((%S.opens.halves(32n, xs) : Li.Le(1n+Nat.add(o, s), _); %Equal.sym(Nat, Nat.add(o, s), r, q) : Li.Le(1n+_, A.Opens(xs)); h), {==})))),
          at.known(us, vs, s, 32n, hs, ro, {==}, {==}, {==}, {==}, {==}, {==})))))
    case False{}:
      +o = A.Opens(Low(xs))
      +hs = Low(xs)
      +us = Told(r, xs, o)
      (L.Puts(us, vs), (run, low.end(n, vs, L.Puts(us, vs), bs, xs, r, but.over(Told.new(r, xs, o), Bt.Find.vars(), vs, r, xs, ro, kn, {==}, {==}), F.five(n, L.Puts(us, vs), bs, hs, 0n, r, 0n, r, S.first.long(32n, xs), S.first.small(32n, xs, S.opens.small(xs, g)),
        ({==}, (%Equal.sym(Xs(), A.First(32n, hs), hs, S.first.all(32n, hs, S.first.long(32n, xs))) : Li.Le(1n+r, A.Opens(_)); F.ge.lt(r, o, e))),
        at.known(us, vs, r, 0n, hs, ro, {==}, {==}, {==}, col.low(2n, xs), col.low(3n, xs), col.low(4n, xs))))))

def ask(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +r: Nat, +ro: L.Room(vs), +sr: S.Small(r), +so: S.Small(A.Opens(Low(xs)))) ->
    {Me.Code.run(G.When(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Other()), n, 0, 0, L.Puts(Told(r, xs, A.Opens(Low(xs))), vs), bs) ==
      L.Branch(Nat.is_ge(r, A.Opens(Low(xs))), Other(), Ma.End(), n, L.Puts(Told(r, xs, A.Opens(Low(xs))), vs), bs) : Maybe<&2, Me.St>}:
  +o = A.Opens(Low(xs))
  L.if(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Other(), Ma.End(), n, Told(r, xs, o), vs, bs, Me.Bit(Nat.is_ge(r, o)), Nat.is_ge(r, o), ro, {==},
    Equal.cong(Bool, Maybe<&2, U32>, x => Some{Me.Bit(x)}, U32.is_ge(Gr.U(r), Gr.U(o)), Nat.is_ge(r, o), F.ge.small(r, o, sr, so)), L.bit.ne(Nat.is_ge(r, o)))

# the statement
def Done(+n: U32, +l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs()) -> Type:
  Sigma<Xs(), ws => Sigma<Nat, j => Sigma<Nat, k => A.Takes(xs, l, j, k) & A.Yes(Nat.is_lt(j, List.length(&2, U32, xs))) &
    {Me.Code.run(G.Bits.find(), n, 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & Bt.Vars.has(ws, G.J(), Gr.U(j)) & Bt.Vars.has(ws, G.T2(), Gr.U(k)) & Bt.Vars.but(Bt.Find.vars(), vs, ws)>>>

def done.found(+n: U32, +l: Nat, +vs: Xs(), +us: Xs(), +hs: Xs(), +bs: Mm.Buffers, +xs: Xs(), fr: A.Yes(A.Free(Gr.Nth(l, xs))),
    +go: {Me.Code.run(G.Bits.find(), n, 0, 0, vs, bs) == Me.Code.run(Choose(), n, 0, 0, us, bs) : Maybe<&2, Me.St>},
    +run: {Me.Code.run(G.When(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Other()), n, 0, 0, us, bs) == Some{Me.St{hs, bs}} : Maybe<&2, Me.St>}, f: Found(n, vs, hs, bs, xs, A.Frees(A.First(l, xs)))) -> Done(n, l, vs, bs, xs):
  match f:
    case (+ws, (+j, (+k, (e, (+h, (+five, (a, (b, but)))))))):
      (ws, (j, (k, ((fr, (e, K.le.lt(k, A.Open(Gr.Nth(j, xs)), h))), (K.le.lt(j, List.length(&2, U32, xs), S.open.in(j, xs, k, h)),
        (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Bits.find(), n, 0, 0, vs, bs), Me.Code.run(Choose(), n, 0, 0, us, bs), Some{Me.St{ws, bs}}, go,
          Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Choose(), n, 0, 0, us, bs), Me.Code.run(F.Five(), n, 0, 0, hs, bs), Some{Me.St{ws, bs}}, L.seq(G.When(Ma.Ge(G.V(G.T2()), G.V(G.KL())), Other()), F.Five(), n, us, bs, hs, bs, run), five)),
          (a, (b, but))))))))

def done.went(+n: U32, +l: Nat, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +xs: Xs(), fr: A.Yes(A.Free(Gr.Nth(l, xs))),
    +go: {Me.Code.run(G.Bits.find(), n, 0, 0, vs, bs) == Me.Code.run(Choose(), n, 0, 0, us, bs) : Maybe<&2, Me.St>}, w: Went(n, vs, bs, xs, A.Frees(A.First(l, xs)), us)) -> Done(n, l, vs, bs, xs):
  match w:
    case (+hs, (+run, f)):
      done.found(n, l, vs, us, hs, bs, xs, fr, go, run, f)

def finds.of(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs(), +g: Li.Le(List.length(&2, U32, xs), 64n), +ro: L.Room(vs), b: Bt.Board.read(vs, xs), t: Bt.Vars.has(vs, G.T2(), Gr.U(A.Frees(A.First(l, xs)))),
    fr: A.Yes(A.Free(Gr.Nth(l, xs))), +h: Li.Le(1n+A.Frees(A.First(l, xs)), A.Opens(xs))) -> Done(Gr.U(l), l, vs, bs, xs):
  +r = A.Frees(A.First(l, xs))
  +o = A.Opens(Low(xs))
  +sm = S.opens.small(xs, g)
  +sr = K.le.trans(r, A.Opens(xs), 448n, K.le.trans(r, 1n+r, A.Opens(xs), K.le.succ(r, r, K.le.refl(r)), h), sm)
  +kn = known(vs, r, xs, b, t)
  done.went(Gr.U(l), l, vs, L.Puts(Told(r, xs, o), vs), bs, xs, fr, start(Gr.U(l), vs, bs, r, xs, ro, kn),
    half(Nat.is_ge(r, o), Gr.U(l), vs, bs, xs, r, ro, kn, g, h, {==}, ask(Gr.U(l), vs, bs, xs, r, ro, sr, S.first.small(32n, xs, sm))))

def room(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, k: Bt.Knows(vs, bs, two, l, b, e)) -> L.Room(vs):
  match k:
    case (r, _):
      r

def finds() -> Bt.Finds():
  +vs => +bs => +two => +l => +b => +e => +xs => +g => k => bo => t => fr => h =>
    finds.of(vs, bs, l, xs, g, room(vs, bs, two, l, b, e, k), bo, t, fr, K.lt.le(A.Frees(A.First(l, xs)), A.Opens(xs), h))
