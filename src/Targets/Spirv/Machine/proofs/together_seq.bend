import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ./writes.bend as W
import ./together.bend as T
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./together_shader.bend as Ss
import ./together_same.bend as Sa
import ./together_alike.bend as Ak
import ./together_order.bend as Or
import ./together_law.bend as Tl
import ./zones.bend as Zo
import ./deals.bend as D
import ./spared.bend as Sp

# Lanes one after the other, and each alone
# =========================================
#
# M1 (./together_law.bend) asks what each lane touches when it is alone with the buffers m of the start, and that it ends there. But a proof about the lanes goes from one to the next: the lane l starts with what the
# lanes before it left. Here: when each lane, in that order, ends and stays in what the deal ds gives it, then it does the same alone, so they never race. ds is one deal, of the start of the dispatch.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# the lanes from l on, w of them, one after the other from the buffers u
def Seq(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +u: Mm.Buffers) -> Data:
  match w:
    case 0n:
      Unit
    case 1n++p:
      Sigma<&2, &2, Me.St, x => K.P2({T.Run(s, vs, k, Gr.U(l), u) == Some{x} : Mst()}, K.P2(Zo.Inside(T.Touched(s, vs, k, Gr.U(l), u), D.Zones(l, ds)), Seq(p, 1n+l, s, vs, k, ds, T.St.buffers(x))))>

# u is what the first i lanes made of m
def Past(i: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match i:
    case 0n:
      {u == m : Mm.Buffers}
    case 1n++p:
      Sigma<&2, &2, Mm.Buffers, v => K.P2(Past(p, s, vs, k, ds, m, v), Sigma<&2, &2, Me.St, x => K.P2({T.Run(s, vs, k, Gr.U(p), v) == Some{x} : Mst()}, K.P2(Zo.Inside(T.Touched(s, vs, k, Gr.U(p), v), D.Zones(p, ds)), {u == T.St.buffers(x) : Mm.Buffers}))>)>

# Another lane keeps what this one touches
# ----------------------------------------

# LEMMA: spared.bend for a whole shader
def spared(s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers, +x: Me.St, +b: U32, +j: U32, +h: {T.Run(s, vs, k, n, m) == Some{x} : Mst()}, +o: Yes(Sp.Spares(T.Touched(s, vs, k, n, m), b, j))) -> Sp.Same(m, C.St.bs(x), b, j):
  match s h o:
    case Sh.Shader{_, +a, +t, +c, +d} +h1 +o1:
      +ta = T.Code.touches(a, n, 0, 0, vs, m)
      +tl = Ak.Loops(a, t, c, k, n, vs, m)
      +te = Ak.Ends(a, t, c, d, k, n, vs, m)
      +o2 = {Sp.both.r(ta, T.Both(tl, te), b, j, o1) : Yes(Sp.Spares(T.Both(tl, te), b, j))}
      C.ran(Sp.Same(m, C.St.bs(x), b, j), Ak.Went(a, t, c, k, n, vs, m), ws => bs => Me.Code.run(d, n, 0, 0, ws, bs), x, h1,
        +ws => +ds => +p => +q => C.ran(Sp.Same(m, C.St.bs(x), b, j), Ak.Begins(a, n, vs, m), ws1 => bs => Lo.Loop.run(k, t, c, n, ws1, bs), Me.St{ws, ds}, p,
          +us => +cs => +p2 => +q2 => Sp.same.then(m, cs, C.St.bs(x), b, j, Sp.code(a, n, 0, 0, vs, m, Me.St{us, cs}, b, j, p2, Sp.both.l(ta, T.Both(tl, te), b, j, o1)),
            Sp.same.then(cs, ds, C.St.bs(x), b, j, Sp.loop(k, t, c, n, us, cs, Me.St{ws, ds}, b, j, q2, Sp.after(Ak.Begins(a, n, vs, m), us, cs, vs1 => bs => T.Loop.touches(k, t, c, n, vs1, bs), b, j, p2, Sp.both.l(tl, te, b, j, o2))),
              Sp.code(d, n, 0, 0, ws, ds, x, b, j, q, Sp.after(Ak.Went(a, t, c, k, n, vs, m), ws, ds, vs1 => bs => T.Code.touches(d, n, 0, 0, vs1, bs), b, j, p, Sp.both.r(tl, te, b, j, o2)))))))

def spares.bits(p: Bool, q: Bool, v: Bool, w: Bool, h: Yes(Bool.not(p) || Bool.not(q) || (Bool.not(v) && Bool.not(w)))) -> Yes(Bool.or(Bool.not(v), Bool.or(Bool.not(p), Bool.not(q)))):
  match p q v w h:
    case False{} _ False{} _ _:
      {==}
    case False{} _ True{} _ _:
      {==}
    case True{} False{} False{} _ _:
      {==}
    case True{} False{} True{} _ _:
      {==}
    case True{} True{} False{} _ _:
      {==}
    case True{} True{} True{} _ no:
      no

def one(x: T.Touch, +w: Bool, +b: U32, +j: U32, h: Yes(T.Touch.is_apart(x, T.Touch{w, b, j}))) -> Yes(Sp.Touch.spares(x, b, j)):
  match x h:
    case T.Touch{+v, +c, +i} +g:
      %Or.eq.sym(c, b) : Yes(Bool.or(Bool.not(v), Bool.or(Bool.not(_), Bool.not(U32.is_eq(j, i)))))
      %Or.eq.sym(i, j) : Yes(Bool.or(Bool.not(v), Bool.or(Bool.not(U32.is_eq(c, b)), Bool.not(_))))
      spares.bits(U32.is_eq(c, b), U32.is_eq(i, j), v, w, g)

# all touches of a lane spare a word of another lane
def all(xs: T.Touches(), +zs: Zo.Zones(), +ys: Zo.Zones(), +w: Bool, +b: U32, +j: U32, h: Zo.Inside(xs, zs), +g: Yes(Zo.Zones.have(ys, T.Touch{w, b, j})), +o: Yes(Zo.Zones.are_apart(zs, ys))) -> Yes(Sp.Spares(xs, b, j)):
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Tuple{a, r}:
      K.and.i(Sp.Touch.spares(x, b, j), Sp.Spares(rest, b, j), one(x, w, b, j, Zo.zones(zs, ys, x, T.Touch{w, b, j}, a, g, o)), all(rest, zs, ys, w, b, j, r, g, o))

# LEMMA: after the run of one lane, each word that another one may touch is as before
def kept(ts: T.Touches(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +v: Mm.Buffers, +x: Me.St, +zs: Zo.Zones(), +ys: Zo.Zones(), +r: {T.Run(s, vs, k, n, v) == Some{x} : Mst()}, +i: Zo.Inside(T.Touched(s, vs, k, n, v), zs), +o: Yes(Zo.Zones.are_apart(zs, ys)), h: Zo.Inside(ts, ys)) -> Sa.Agree(ts, C.St.bs(x), v):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+w, +b, +j}, +rest} Tuple{+a, t}:
      (K.p2.fst({Me.Read(C.St.bs(x), b, j) == Me.Read(v, b, j) : Mu()}, {W.Size(C.St.bs(x), b) == W.Size(v, b) : Mu()}, spared(s, vs, k, n, v, x, b, j, r, all(T.Touched(s, vs, k, n, v), zs, ys, w, b, j, i, a, o))), kept(rest, s, vs, k, n, v, x, zs, ys, r, i, o, t))

def agree.refl(ts: T.Touches(), +m: Mm.Buffers) -> Sa.Agree(ts, m, m):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{_, +b, +i}, rest}:
      ({==}, agree.refl(rest, m))

def agree.trans(ts: T.Touches(), +a: Mm.Buffers, +b: Mm.Buffers, +c: Mm.Buffers, h: Sa.Agree(ts, a, b), g: Sa.Agree(ts, b, c)) -> Sa.Agree(ts, a, c):
  match ts h g:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{_, +d, +i}, rest} Tuple{x, xs} Tuple{y, ys}:
      (Equal.trans(Mu(), Me.Read(a, d, i), Me.Read(b, d, i), Me.Read(c, d, i), x, y), agree.trans(rest, a, b, c, xs, ys))

def buffers.of(x: Me.St) -> {C.St.bs(x) == T.St.buffers(x) : Mm.Buffers}:
  match x:
    case Me.St{_, _}:
      {==}

def lt.self(j: Nat, h: Yes(Nat.is_lt(j, j))) -> {True{} == False{} : Bool}:
  match j:
    case 0n:
      K.ff(({True{} == False{} : Bool}), h)
    case 1n+p:
      lt.self(p, h)

def not.same.if(b: Bool, +i: Nat, +j: Nat, +e: {Nat.is_eq(i, j) == b : Bool}, h: Yes(Nat.is_lt(i, j))) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      lt.self(j, (%K.eq.nat(i, j, e) : Yes(Nat.is_lt(_, j)); h))

def not.same(+i: Nat, +j: Nat, +h: Yes(Nat.is_lt(i, j))) -> {Nat.is_eq(i, j) == False{} : Bool}:
  not.same.if(Nat.is_eq(i, j), i, j, {==}, h)

# LEMMA: so what the lane j may touch is on u as it was at the start, when only lanes before j had their turn
def back(i: Nat, +j: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +u: Mm.Buffers, +ts: T.Touches(), +fine: Yes(D.Deals.fine(ds)), +le: Yes(Nat.is_le(i, j)), p: Past(i, s, vs, k, ds, m, u), +h: Zo.Inside(ts, D.Zones(j, ds))) -> Sa.Agree(ts, u, m):
  match i le p:
    case 0n _ e:
      %Equal.sym(Mm.Buffers, u, m, e) : Sa.Agree(ts, _, m)
      agree.refl(ts, m)
    case 1n++q +l1 Tuple{+v, Tuple{past, Tuple{+x, Tuple{+r, Tuple{+inn, +e}}}}}:
      +lt = K.le.lt(q, j, l1)
      agree.trans(ts, u, v, m, (%Equal.sym(Mm.Buffers, u, C.St.bs(x), Equal.trans(Mm.Buffers, u, T.St.buffers(x), C.St.bs(x), e, Equal.sym(Mm.Buffers, C.St.bs(x), T.St.buffers(x), buffers.of(x)))) : Sa.Agree(ts, _, v);
        kept(ts, s, vs, k, Gr.U(q), v, x, D.Zones(q, ds), D.Zones(j, ds), r, inn, D.two(ds, q, j, not.same(q, j, lt), fine), h)), back(q, j, s, vs, k, ds, m, v, ts, fine, K.lt.weak(q, j, lt), past, h))

# One lane alone
# --------------

# LEMMA
def alike(s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +u: Mm.Buffers, +m: Mm.Buffers, +x: Me.St, +r: {T.Run(s, vs, k, n, u) == Some{x} : Mst()}, +a: Sa.Agree(T.Touched(s, vs, k, n, u), u, m)) ->
    K.P2({T.Touched(s, vs, k, n, m) == T.Touched(s, vs, k, n, u) : T.Touches()}, Sa.Res(T.Touched(s, vs, k, n, u), T.Run(s, vs, k, n, m), x)):
  match s r a:
    case Sh.Shader{_, +c1, +t, +b, +c2} +r1 +a1:
      +ts = Ss.Touched(c1, t, b, c2, k, n, vs, u)
      (Ak.shader(c1, t, b, c2, k, n, vs, ts, u, m, x, r1, Tl.subs.all(ts), a1), Sa.shader(c1, t, b, c2, k, n, vs, ts, u, m, x, r1, Tl.subs.all(ts), a1))

def ends.of(+q: Mst(), +ts: T.Touches(), +x: Me.St, h: Sa.Res(ts, q, x)) -> Yes(Maybe.is_some(&2, Me.St, q)):
  match h:
    case (+u2, (e, _)):
      %Equal.sym(Mst(), q, Some{Me.St{C.St.vs(x), u2}}, e) : Yes(Maybe.is_some(&2, Me.St, _))
      {==}

# each of the lanes from l on, w of them, ends alone with m
def Alone(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +m: Mm.Buffers) -> Data:
  match w:
    case 0n:
      Unit
    case 1n++p:
      K.P2(Yes(Maybe.is_some(&2, Me.St, T.Run(s, vs, k, Gr.U(l), m))), Alone(p, 1n+l, s, vs, k, m))

def Each(+w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers) -> Data:
  K.P2(Zo.All.inside(Tl.Touches.of(w, l, s, vs, k, m), D.Lanes(w, l, ds)), Alone(w, l, s, vs, k, m))

def with(+w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, i: Zo.Inside(T.Touched(s, vs, k, Gr.U(l), m), D.Zones(l, ds)), a: Yes(Maybe.is_some(&2, Me.St, T.Run(s, vs, k, Gr.U(l), m))), h: Each(w, 1n+l, s, vs, k, ds, m)) -> Each(1n+w, l, s, vs, k, ds, m):
  (x, y) = h
  ((i, x), (a, y))

def first(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +u: Mm.Buffers, +m: Mm.Buffers, +x: Me.St, +zs: Zo.Zones(), i: Zo.Inside(T.Touched(s, vs, k, n, u), zs), h: K.P2({T.Touched(s, vs, k, n, m) == T.Touched(s, vs, k, n, u) : T.Touches()}, Sa.Res(T.Touched(s, vs, k, n, u), T.Run(s, vs, k, n, m), x))) ->
    K.P2(Zo.Inside(T.Touched(s, vs, k, n, m), zs), Yes(Maybe.is_some(&2, Me.St, T.Run(s, vs, k, n, m)))):
  (e, r) = h
  ((%Equal.sym(T.Touches(), T.Touched(s, vs, k, n, m), T.Touched(s, vs, k, n, u), e) : Zo.Inside(_, zs); i), ends.of(T.Run(s, vs, k, n, m), T.Touched(s, vs, k, n, u), x, r))

def join(+w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, a: K.P2(Zo.Inside(T.Touched(s, vs, k, Gr.U(l), m), D.Zones(l, ds)), Yes(Maybe.is_some(&2, Me.St, T.Run(s, vs, k, Gr.U(l), m)))), h: Each(w, 1n+l, s, vs, k, ds, m)) -> Each(1n+w, l, s, vs, k, ds, m):
  (i, r) = a
  with(w, l, s, vs, k, ds, m, i, r, h)

def each(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +u: Mm.Buffers, +fine: Yes(D.Deals.fine(ds)), +p: Past(l, s, vs, k, ds, m, u), h: Seq(w, l, s, vs, k, ds, u)) -> Each(w, l, s, vs, k, ds, m):
  match w h:
    case 0n _:
      (Unit{}, Unit{})
    case 1n++q Tuple{+x, Tuple{+r, Tuple{+i, rest}}}:
      +ts = T.Touched(s, vs, k, Gr.U(l), u)
      join(q, l, s, vs, k, ds, m, first(s, vs, k, Gr.U(l), u, m, x, D.Zones(l, ds), i, alike(s, vs, k, Gr.U(l), u, m, x, r, back(l, l, s, vs, k, ds, m, u, ts, fine, K.le.refl(l), p, i))),
        each(q, 1n+l, s, vs, k, ds, m, T.St.buffers(x), fine, (u, (p, (x, (r, (i, {==}))))), rest))

# LAW: lanes that end and stay in their deal, one after the other, never race when each is alone with the buffers of the start. This is the premise of M1
def apart(+w: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +fine: Yes(D.Deals.fine(ds)), h: Seq(w, 0n, s, vs, k, ds, m)) -> Or.Apart(Tl.Touches.of(w, 0n, s, vs, k, m)):
  D.apart(Tl.Touches.of(w, 0n, s, vs, k, m), w, ds, fine, K.p2.fst(Zo.All.inside(Tl.Touches.of(w, 0n, s, vs, k, m), D.Lanes(w, 0n, ds)), Alone(w, 0n, s, vs, k, m), each(w, 0n, s, vs, k, ds, m, m, fine, {==}, h)))

# LAW: and each of them ends alone
def alone(+w: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +m: Mm.Buffers, +fine: Yes(D.Deals.fine(ds)), h: Seq(w, 0n, s, vs, k, ds, m)) -> Alone(w, 0n, s, vs, k, m):
  K.p2.snd(Zo.All.inside(Tl.Touches.of(w, 0n, s, vs, k, m), D.Lanes(w, 0n, ds)), Alone(w, 0n, s, vs, k, m), each(w, 0n, s, vs, k, ds, m, m, fine, {==}, h))

# A word that nobody writes
# -------------------------

# no lane from l on, w of them, may write the word j of the buffer b
def Nobody(w: Nat, +l: Nat, +ds: D.Deals(), +b: U32, +j: U32) -> Data:
  match w:
    case 0n:
      Unit
    case 1n++p:
      K.P2({Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, b, j}) == False{} : Bool}, Nobody(p, 1n+l, ds, b, j))

def no.write(v: Bool, p: Bool, q: Bool, +c: U32, +i: U32, +b: U32, +j: U32, +zs: Zo.Zones(), +ep: {U32.is_eq(b, c) == p : Bool}, +eq: {U32.is_eq(j, i) == q : Bool}, a: Yes(Zo.Zones.have(zs, T.Touch{v, c, i})), n: {Zo.Zones.have(zs, T.Touch{True{}, b, j}) == False{} : Bool}) ->
    Yes(Bool.or(Bool.not(v), Bool.or(Bool.not(p), Bool.not(q)))):
  match v p q ep eq a:
    case False{} _ _ _ _ _:
      {==}
    case True{} False{} _ _ _ _:
      {==}
    case True{} True{} False{} _ _ _:
      {==}
    case True{} True{} True{} +e1 +e2 a1:
      Equal.trans(Bool, False{}, Zo.Zones.have(zs, T.Touch{True{}, b, j}), True{}, Equal.sym(Bool, Zo.Zones.have(zs, T.Touch{True{}, b, j}), False{}, n), (%Equal.sym(U32, b, c, Q.eq.of(b, c, e1)) : Yes(Zo.Zones.have(zs, T.Touch{True{}, _, j})); %Equal.sym(U32, j, i, Q.eq.of(j, i, e2)) : Yes(Zo.Zones.have(zs, T.Touch{True{}, c, _})); a1))

def none(ts: T.Touches(), +zs: Zo.Zones(), +b: U32, +j: U32, h: Zo.Inside(ts, zs), +n: {Zo.Zones.have(zs, T.Touch{True{}, b, j}) == False{} : Bool}) -> Yes(Sp.Spares(ts, b, j)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{T.Touch{+v, +c, +i}, +rest} Tuple{a, r}:
      K.and.i(Sp.Touch.spares(T.Touch{v, c, i}, b, j), Sp.Spares(rest, b, j), no.write(v, U32.is_eq(b, c), U32.is_eq(j, i), c, i, b, j, zs, {==}, {==}, a, n), none(rest, zs, b, j, r, n))

# LAW: lanes that stay in their deal keep a word that nobody may write
def still(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +ds: D.Deals(), +u: Mm.Buffers, +z: Mm.Buffers, +b: U32, +j: U32, h: Seq(w, l, s, vs, k, ds, u), n: Nobody(w, l, ds, b, j), +r: {T.Runs(w, l, s, vs, k, u) == Some{z} : Maybe<&2, Mm.Buffers>}) -> {Me.Read(z, b, j) == Me.Read(u, b, j) : Mu()}:
  match w h n:
    case 0n _ _:
      %K.some.inj(Mm.Buffers, u, z, r) : {Me.Read(_, b, j) == Me.Read(u, b, j) : Mu()}
      {==}
    case 1n++p Tuple{+x, Tuple{+e, Tuple{i, rest}}} Tuple{no, more}:
      Equal.trans(Mu(), Me.Read(z, b, j), Me.Read(T.St.buffers(x), b, j), Me.Read(u, b, j), still(p, 1n+l, s, vs, k, ds, T.St.buffers(x), z, b, j, rest, more, (%e : {Maybe.bind(&2, Me.St, Mm.Buffers, _, y => T.Runs(p, 1n+l, s, vs, k, T.St.buffers(y))) == Some{z} : Maybe<&2, Mm.Buffers>}; r)),
        (%buffers.of(x) : {Me.Read(_, b, j) == Me.Read(u, b, j) : Mu()}; K.p2.fst({Me.Read(C.St.bs(x), b, j) == Me.Read(u, b, j) : Mu()}, {W.Size(C.St.bs(x), b) == W.Size(u, b) : Mu()}, spared(s, vs, k, Gr.U(l), u, x, b, j, e, none(T.Touched(s, vs, k, Gr.U(l), u), D.Zones(l, ds), b, j, i, no)))))
