# What no run of the lane changes
# ===============================
#
# LEMMA run: any code leaves the length of each buffer, and the program when it puts nothing there. With w it also leaves the word 2 of control, which says how many turns a dispatch has: then the code writes only words of the lane
# whose place stands in it, and does not set the two variables by which it finds them. It goes from a run that has an end to what the run did.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Ub
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_boots.bend as Bo
import ./lanes_known_on.bend as Ko

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ends() -> Data:
  Maybe<&2, Me.St>

# The places
# ----------

def Var.is(e: Sh.Exp, +i: U32) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{j}:
      U32.is_eq(j, i)
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{_, _, _}:
      False{}
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Add.is(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      True{}
    case Sh.Bin.sub{}:
      False{}
    case Sh.Bin.mul{}:
      False{}
    case Sh.Bin.div{}:
      False{}
    case Sh.Bin.mod{}:
      False{}
    case Sh.Bin.and{}:
      False{}
    case Sh.Bin.or{}:
      False{}
    case Sh.Bin.xor{}:
      False{}
    case Sh.Bin.shl{}:
      False{}
    case Sh.Bin.shr{}:
      False{}
    case Sh.Bin.eq{}:
      False{}
    case Sh.Bin.ne{}:
      False{}
    case Sh.Bin.lt{}:
      False{}
    case Sh.Bin.ge{}:
      False{}

# a constant below 128
def Low(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{x}:
      U32.is_lt(x, 128)
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{_, _, _}:
      False{}
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

# a constant below 128 that is not 2, or a link
def Inner(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{+x}:
      U32.is_lt(x, 128) && Bool.not(U32.is_eq(2, x))
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Add.is(o) && (Var.is(x, G.Rel()) && Low(y))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Place(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      False{}
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Add.is(o) && (Var.is(x, G.Base()) && Inner(y))
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Puts.ok(w: Bool, +b: U32, +e: Sh.Exp) -> Bool:
  match w:
    case True{}:
      Bool.not(U32.is_eq(b, 0)) || Place(e)
    case False{}:
      True{}

def Sets.ok(w: Bool, +i: U32) -> Bool:
  match w:
    case True{}:
      Bool.not(U32.is_eq(i, G.Base())) && Bool.not(U32.is_eq(i, G.Rel()))
    case False{}:
      Bool.not(U32.is_eq(i, G.Turns()))

def Ok(c: Sh.Code, +w: Bool) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{i, _, d}:
      Sets.ok(w, i) && Ok(d, w)
    case Sh.Code.put{+b, e, _, d}:
      (Bool.not(U32.is_eq(3, b)) && Puts.ok(w, b, e)) && Ok(d, w)
    case Sh.Code.if{_, a, b, d}:
      Ok(a, w) && (Ok(b, w) && Ok(d, w))
    case Sh.Code.switch{_, a, d}:
      Ok(a, w) && Ok(d, w)
    case Sh.Code.case{a, d}:
      Ok(a, w) && Ok(d, w)

# What stays
# ----------

def Two.same(w: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match w:
    case True{}:
      {Me.Read(cs, 0, 2) == Me.Read(bs, 0, 2) : Mu()}
    case False{}:
      Unit

def Like(+vs: Vs(), +ws: Vs(), +i: U32) -> Data:
  {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}

def Hold(w: Bool, +vs: Vs(), +ws: Vs()) -> Data:
  match w:
    case True{}:
      Gc.And(Like(vs, ws, G.Base()), Like(vs, ws, G.Rel()))
    case False{}:
      Like(vs, ws, G.Turns())

def Kept(+w: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Bo.Sizes(bs, cs), Gc.And(Sc.Buffer.same(cs, bs, 3), Two.same(w, bs, cs)))

def Same(+w: Bool, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  Gc.And(Hold(w, vs, ws), Kept(w, bs, cs))

def word.none(w: Bool, +bs: Mm.Buffers) -> Two.same(w, bs, bs):
  match w:
    case True{}:
      {==}
    case False{}:
      Unit{}

def hold.none(w: Bool, +vs: Vs()) -> Hold(w, vs, vs):
  match w:
    case True{}:
      ({==}, {==})
    case False{}:
      {==}

def kept.none(+w: Bool, +bs: Mm.Buffers) -> Kept(w, bs, bs):
  (({==}, ({==}, ({==}, {==}))), ({==}, word.none(w, bs)))

def word.then(w: Bool, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, a: Two.same(w, as, bs), b: Two.same(w, bs, cs)) -> Two.same(w, as, cs):
  match w:
    case True{}:
      Equal.trans(Mu(), Me.Read(cs, 0, 2), Me.Read(bs, 0, 2), Me.Read(as, 0, 2), b, a)
    case False{}:
      Unit{}

def like.then(+us: Vs(), +vs: Vs(), +ws: Vs(), +i: U32, a: Like(us, vs, i), b: Like(vs, ws, i)) -> Like(us, ws, i):
  Equal.trans(Mu(), Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Me.At(U32, us, i, 0), b, a)

def hold.then(w: Bool, +us: Vs(), +vs: Vs(), +ws: Vs(), a: Hold(w, us, vs), b: Hold(w, vs, ws)) -> Hold(w, us, ws):
  match w a b:
    case True{} Tuple{a1, a2} Tuple{b1, b2}:
      (like.then(us, vs, ws, G.Base(), a1, b1), like.then(us, vs, ws, G.Rel(), a2, b2))
    case False{} a1 b1:
      like.then(us, vs, ws, G.Turns(), a1, b1)

def size.then(+as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: U32, a: {Wr.Size(bs, k) == Wr.Size(as, k) : Mu()}, b: {Wr.Size(cs, k) == Wr.Size(bs, k) : Mu()}) -> {Wr.Size(cs, k) == Wr.Size(as, k) : Mu()}:
  Equal.trans(Mu(), Wr.Size(cs, k), Wr.Size(bs, k), Wr.Size(as, k), b, a)

def kept.then(+w: Bool, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, a: Kept(w, as, bs), b: Kept(w, bs, cs)) -> Kept(w, as, cs):
  match a b:
    case Tuple{Tuple{a0, Tuple{a1, Tuple{a2, a3}}}, Tuple{ap, aw}} Tuple{Tuple{b0, Tuple{b1, Tuple{b2, b3}}}, Tuple{bp, bw}}:
      ((size.then(as, bs, cs, 0, a0, b0), (size.then(as, bs, cs, 1, a1, b1), (size.then(as, bs, cs, 2, a2, b2), size.then(as, bs, cs, 3, a3, b3)))),
        (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), Mm.Buffers.at(as, 3), bp, ap), word.then(w, as, bs, cs, aw, bw)))

def then(+w: Bool, +us: Vs(), +as: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, a: Same(w, us, as, vs, bs), b: Same(w, vs, bs, ws, cs)) -> Same(w, us, as, ws, cs):
  match a b:
    case Tuple{a1, a2} Tuple{b1, b2}:
      (hold.then(w, us, vs, ws, a1, b1), kept.then(w, as, bs, cs, a2, b2))

# where the lane finds its words. l: the lane
def Known(w: Bool, +l: Nat, +two: Nat, +vs: Vs()) -> Data:
  match w:
    case True{}:
      Gc.And(S.Vars.has(vs, G.Base(), Ko.Start(l, two)), S.Vars.has(vs, G.Rel(), Ko.Rel(two)))
    case False{}:
      Unit

def like.has(+vs: Vs(), +ws: Vs(), +i: U32, +x: U32, a: Like(vs, ws, i), h: S.Vars.has(vs, i, x)) -> S.Vars.has(ws, i, x):
  Equal.trans(Mu(), Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Some{x}, a, h)

def known.on(w: Bool, +l: Nat, +two: Nat, +vs: Vs(), +ws: Vs(), h: Hold(w, vs, ws), k: Known(w, l, two, vs)) -> Known(w, l, two, ws):
  match w h k:
    case True{} Tuple{h1, h2} Tuple{k1, k2}:
      (like.has(vs, ws, G.Base(), Ko.Start(l, two), h1, k1), like.has(vs, ws, G.Rel(), Ko.Rel(two), h2, k2))
    case False{} _ _:
      Unit{}

# A place is not the word 2
# -------------------------

def Fits(+l: Nat, +two: Nat) -> Data:
  Fn.Fits(Nat.add(Nat.mul(l, Ko.Size(two)), Ko.Size(two)))

def Off(+j: U32) -> Data:
  {U32.is_eq(2, j) == False{} : Bool}

def off.three(n: Nat, +f: Fn.Fits(n), +h: Gc.Le(3n, n)) -> Off(Gr.U(n)):
  match n:
    case 0n:
      K.ff(Off(Gr.U(0n)), h)
    case 1n:
      K.ff(Off(Gr.U(1n)), h)
    case 2n:
      K.ff(Off(Gr.U(2n)), h)
    case 3n+(+p):
      Fn.eq(2n, 3n+p, {==}, f)

def as.nat(+q: U32) -> {Gr.U(U32.to_nat(q)) == q : U32}:
  %N.u32.from(U32.to_nat(q)) : {_ == q : U32}
  Ub.back(q)

def off.sum(+a: Nat, +q: U32, +top: Nat, +f: Fn.Fits(top), +le: Gc.Le(Nat.add(a, U32.to_nat(q)), top), +h: Gc.Le(3n, Nat.add(a, U32.to_nat(q)))) -> Off(U32.add(Gr.U(a), q)):
  +n = Nat.add(a, U32.to_nat(q))
  +e = {Equal.trans(U32, Gr.U(n), U32.add(Gr.U(a), Gr.U(U32.to_nat(q))), U32.add(Gr.U(a), q), Gr.nat(a, U32.to_nat(q)), Equal.cong(U32, U32, x => U32.add(Gr.U(a), x), Gr.U(U32.to_nat(q)), q, as.nat(q))) : {Gr.U(n) == U32.add(Gr.U(a), q) : U32}}
  %e : Off(_)
  off.three(n, N.fits.le(Nu.n32(), n, top, le, f), h)

def low.nat(+q: U32, +h: {U32.is_lt(q, 128) == True{} : Bool}) -> Gc.Le(1n+U32.to_nat(q), 128n):
  K.lt.le(U32.to_nat(q), 128n, Q.lt.nat(q, 128, h))

# a word of the machine
def off.low(l: Nat, +two: Nat, +q: U32, +f: Fits(l, two), +h: {U32.is_lt(q, 128) == True{} : Bool}, +ne: Off(q)) -> Off(U32.add(Ko.Start(l, two), q)):
  match l:
    case 0n:
      %Equal.sym(U32, U32.add(0, q), q, Gr.zero.l(q)) : Off(_)
      ne
    case 1n+(+k):
      +a = Nat.mul(1n+k, Ko.Size(two))
      +m = U32.to_nat(q)
      +lt = {K.le.trans(m, 128n, Ko.Size(two), K.le.trans(m, 1n+m, 128n, K.le.succ(m, m, K.le.refl(m)), low.nat(q, h)), K.le.add(128n, Sl.Slice.links(two))) : Gc.Le(m, Ko.Size(two))}
      off.sum(a, q, Nat.add(a, Ko.Size(two)), f, K.le.mono(a, m, Ko.Size(two), lt), {==})

# a link
def off.link(+l: Nat, +two: Nat, +q: U32, +f: Fits(l, two), +h: {U32.is_lt(q, 128) == True{} : Bool}) -> Off(U32.add(Ko.Start(l, two), U32.add(Ko.Rel(two), q))):
  +a = Nat.mul(l, Ko.Size(two))
  +k = Sl.Slice.links(two)
  +m = U32.to_nat(q)
  +e = {Gr.eq([a, k], [q], Gr.G.a{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.v{0n}}}, {==}) : {U32.add(Gr.U(Nat.add(a, k)), q) == U32.add(Gr.U(a), U32.add(Gr.U(k), q)) : U32}}
  +up = {K.le.trans(m, 1n+m, 128n, K.le.succ(m, m, K.le.refl(m)), low.nat(q, h)) : Gc.Le(m, 128n)}
  %e : Off(_)
  off.sum(Nat.add(a, k), q, Nat.add(a, Ko.Size(two)), f, Li.le([a, k, m], [Li.Two{Li.E.v{2n}, Li.E.k{128n}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, (up, Unit{}), {==}),
    K.le.trans(3n, k, Nat.add(Nat.add(a, k), m), {==}, Li.le([a, k, m], [], Li.E.v{1n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Unit{}, {==})))

# from the value of the place to the numbers in it
def none(-A: Data, +x: U32, h: {None{} == Some{x} : Mu()}) -> A:
  K.none.some(U32, A, x, h)

def Sum(+x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And({Me.Exp.eval(x, n, vs, bs) == Some{a} : Mu()}, Gc.And({Me.Exp.eval(y, n, vs, bs) == Some{b} : Mu()}, {U32.add(a, b) == j : U32}))))

def sum.y(m: Mu(), +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, +a: U32, ha: {Me.Exp.eval(x, n, vs, bs) == Some{a} : Mu()}, e: {Me.Exp.eval(y, n, vs, bs) == m : Mu()}, h: {Maybe.bind(&2, U32, U32, m, d => Me.Bin.eval(Sh.Bin.add{}, a, d)) == Some{j} : Mu()}) -> Sum(x, y, n, vs, bs, j):
  match m:
    case None{}:
      none(Sum(x, y, n, vs, bs, j), j, h)
    case Some{+b}:
      (a, (b, (ha, (e, K.some.inj(U32, U32.add(a, b), j, h)))))

def sum.x(m: Mu(), +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, e: {Me.Exp.eval(x, n, vs, bs) == m : Mu()}, h: {Maybe.bind(&2, U32, U32, m, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, bs), d => Me.Bin.eval(Sh.Bin.add{}, c, d))) == Some{j} : Mu()}) -> Sum(x, y, n, vs, bs, j):
  match m:
    case None{}:
      none(Sum(x, y, n, vs, bs, j), j, h)
    case Some{+a}:
      sum.y(Me.Exp.eval(y, n, vs, bs), x, y, n, vs, bs, j, a, e, {==}, h)

def sum(o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, +t: {Add.is(o) == True{} : Bool}, h: {Me.Exp.eval(Sh.Exp.op{o, x, y}, n, vs, bs) == Some{j} : Mu()}) -> Sum(x, y, n, vs, bs, j):
  match o:
    case Sh.Bin.add{}:
      sum.x(Me.Exp.eval(x, n, vs, bs), x, y, n, vs, bs, j, {==}, h)
    case Sh.Bin.sub{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.mul{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.div{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.mod{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.and{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.or{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.xor{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.shl{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.shr{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.eq{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.ne{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.lt{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)
    case Sh.Bin.ge{}:
      K.ff(Sum(x, y, n, vs, bs, j), t)

# the value of a variable
def var.of(e: Sh.Exp, +i: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, +a: U32, +t: {Var.is(e, i) == True{} : Bool}, +k: S.Vars.has(vs, i, x), +h: {Me.Exp.eval(e, n, vs, bs) == Some{a} : Mu()}) -> {a == x : U32}:
  match e:
    case Sh.Exp.var{+j}:
      K.some.inj(U32, a, x, Equal.trans(Mu(), Some{a}, Me.At(U32, vs, j, 0), Some{x}, Equal.sym(Mu(), Me.At(U32, vs, j, 0), Some{a}, h), (%Equal.sym(U32, j, i, Q.eq.of(j, i, t)) : {Me.At(U32, vs, _, 0) == Some{x} : Mu()}; k)))
    case Sh.Exp.k{_}:
      K.ff({a == x : U32}, t)
    case Sh.Exp.at{_, _}:
      K.ff({a == x : U32}, t)
    case Sh.Exp.op{_, _, _}:
      K.ff({a == x : U32}, t)
    case Sh.Exp.ones{_}:
      K.ff({a == x : U32}, t)
    case Sh.Exp.pick{_, _, _}:
      K.ff({a == x : U32}, t)
    case Sh.Exp.lane{}:
      K.ff({a == x : U32}, t)

def low.of(e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +a: U32, +t: {Low(e) == True{} : Bool}, +h: {Me.Exp.eval(e, n, vs, bs) == Some{a} : Mu()}) -> {U32.is_lt(a, 128) == True{} : Bool}:
  match e:
    case Sh.Exp.k{+x}:
      %K.some.inj(U32, x, a, h) : {U32.is_lt(_, 128) == True{} : Bool}
      t
    case Sh.Exp.var{_}:
      K.ff({U32.is_lt(a, 128) == True{} : Bool}, t)
    case Sh.Exp.at{_, _}:
      K.ff({U32.is_lt(a, 128) == True{} : Bool}, t)
    case Sh.Exp.op{_, _, _}:
      K.ff({U32.is_lt(a, 128) == True{} : Bool}, t)
    case Sh.Exp.ones{_}:
      K.ff({U32.is_lt(a, 128) == True{} : Bool}, t)
    case Sh.Exp.pick{_, _, _}:
      K.ff({U32.is_lt(a, 128) == True{} : Bool}, t)
    case Sh.Exp.lane{}:
      K.ff({U32.is_lt(a, 128) == True{} : Bool}, t)

def link.of(+l: Nat, +two: Nat, +f: Fits(l, two), +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +q: U32, +k: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +tx: {Var.is(x, G.Rel()) == True{} : Bool}, +ty: {Low(y) == True{} : Bool}, r: Sum(x, y, n, vs, bs, q)) -> Off(U32.add(Ko.Start(l, two), q)):
  match r:
    case Tuple{+a, Tuple{+b, Tuple{+ha, Tuple{+hb, +e}}}}:
      %e : Off(U32.add(Ko.Start(l, two), _))
      %Equal.sym(U32, a, Ko.Rel(two), var.of(x, G.Rel(), n, vs, bs, Ko.Rel(two), a, tx, k, ha)) : Off(U32.add(Ko.Start(l, two), U32.add(_, b)))
      off.link(l, two, b, f, low.of(y, n, vs, bs, b, ty, hb))

def inner.of(e: Sh.Exp, +l: Nat, +two: Nat, +f: Fits(l, two), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +q: U32, +k: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +t: {Inner(e) == True{} : Bool}, +h: {Me.Exp.eval(e, n, vs, bs) == Some{q} : Mu()}) -> Off(U32.add(Ko.Start(l, two), q)):
  match e:
    case Sh.Exp.k{+x}:
      %K.some.inj(U32, x, q, h) : Off(U32.add(Ko.Start(l, two), _))
      off.low(l, two, x, f, K.and.l(U32.is_lt(x, 128), Bool.not(U32.is_eq(2, x)), t), K.not.t(U32.is_eq(2, x), K.and.r(U32.is_lt(x, 128), Bool.not(U32.is_eq(2, x)), t)))
    case Sh.Exp.op{+o, +x, +y}:
      +t2 = {K.and.r(Add.is(o), Var.is(x, G.Rel()) && Low(y), t) : {Bool.and(Var.is(x, G.Rel()), Low(y)) == True{} : Bool}}
      link.of(l, two, f, x, y, n, vs, bs, q, k, K.and.l(Var.is(x, G.Rel()), Low(y), t2), K.and.r(Var.is(x, G.Rel()), Low(y), t2), sum(o, x, y, n, vs, bs, q, K.and.l(Add.is(o), Var.is(x, G.Rel()) && Low(y), t), h))
    case Sh.Exp.var{_}:
      K.ff(Off(U32.add(Ko.Start(l, two), q)), t)
    case Sh.Exp.at{_, _}:
      K.ff(Off(U32.add(Ko.Start(l, two), q)), t)
    case Sh.Exp.ones{_}:
      K.ff(Off(U32.add(Ko.Start(l, two), q)), t)
    case Sh.Exp.pick{_, _, _}:
      K.ff(Off(U32.add(Ko.Start(l, two), q)), t)
    case Sh.Exp.lane{}:
      K.ff(Off(U32.add(Ko.Start(l, two), q)), t)

def place.sum(+l: Nat, +two: Nat, +f: Fits(l, two), +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, +k: Known(True{}, l, two, vs), +tx: {Var.is(x, G.Base()) == True{} : Bool}, +ty: {Inner(y) == True{} : Bool}, r: Sum(x, y, n, vs, bs, j)) -> Off(j):
  match k r:
    case Tuple{+k1, +k2} Tuple{+a, Tuple{+b, Tuple{+ha, Tuple{+hb, +e}}}}:
      %e : Off(_)
      %Equal.sym(U32, a, Ko.Start(l, two), var.of(x, G.Base(), n, vs, bs, Ko.Start(l, two), a, tx, k1, ha)) : Off(U32.add(_, b))
      inner.of(y, l, two, f, n, vs, bs, b, k2, ty, hb)

# LEMMA
def place(e: Sh.Exp, +l: Nat, +two: Nat, +f: Fits(l, two), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, +k: Known(True{}, l, two, vs), +t: {Place(e) == True{} : Bool}, +h: {Me.Exp.eval(e, n, vs, bs) == Some{j} : Mu()}) -> Off(j):
  match e:
    case Sh.Exp.op{+o, +x, +y}:
      +t2 = {K.and.r(Add.is(o), Var.is(x, G.Base()) && Inner(y), t) : {Bool.and(Var.is(x, G.Base()), Inner(y)) == True{} : Bool}}
      place.sum(l, two, f, x, y, n, vs, bs, j, k, K.and.l(Var.is(x, G.Base()), Inner(y), t2), K.and.r(Var.is(x, G.Base()), Inner(y), t2), sum(o, x, y, n, vs, bs, j, K.and.l(Add.is(o), Var.is(x, G.Base()) && Inner(y), t), h))
    case Sh.Exp.k{_}:
      K.ff(Off(j), t)
    case Sh.Exp.var{_}:
      K.ff(Off(j), t)
    case Sh.Exp.at{_, _}:
      K.ff(Off(j), t)
    case Sh.Exp.ones{_}:
      K.ff(Off(j), t)
    case Sh.Exp.pick{_, _, _}:
      K.ff(Off(j), t)
    case Sh.Exp.lane{}:
      K.ff(Off(j), t)

# One step
# --------

def set.one(w: Bool, +vs: Vs(), +i: U32, +x: U32, +t: {Sets.ok(w, i) == True{} : Bool}) -> Hold(w, vs, Me.With(U32, vs, i, 0, x)):
  match w:
    case True{}:
      +a = {U32.is_eq(i, G.Base()) : Bool}
      +b = {U32.is_eq(i, G.Rel()) : Bool}
      (Le.with.other(vs, i, G.Base(), 0, x, K.not.t(a, K.and.l(Bool.not(a), Bool.not(b), t))), Le.with.other(vs, i, G.Rel(), 0, x, K.not.t(b, K.and.r(Bool.not(a), Bool.not(b), t))))
    case False{}:
      Le.with.other(vs, i, G.Turns(), 0, x, K.not.t(U32.is_eq(i, G.Turns()), t))

def put.word.if(z: Bool, +l: Nat, +two: Nat, +f: Fits(l, two), +e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +b: U32, +j: U32, +x: U32, +cs: Mm.Buffers, +k: Known(True{}, l, two, vs), +ez: {U32.is_eq(b, 0) == z : Bool}, +t: {Bool.or(Bool.not(z), Place(e)) == True{} : Bool}, +h: {Me.Exp.eval(e, n, vs, bs) == Some{j} : Mu()},
  +p: {Me.Write(bs, b, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Two.same(True{}, bs, cs):
  match z:
    case True{}:
      Wr.other(bs, b, j, x, cs, 0, 2, p, (%Equal.sym(Bool, U32.is_eq(2, j), False{}, place(e, l, two, f, n, vs, bs, j, k, t, h)) : {Bool.or(Bool.not(U32.is_eq(0, b)), Bool.not(_)) == True{} : Bool}; K.or.t(Bool.not(U32.is_eq(0, b)))))
    case False{}:
      Wr.other(bs, b, j, x, cs, 0, 2, p, (%Equal.sym(Bool, U32.is_eq(0, b), False{}, Q.eq.sym(b, 0, False{}, ez)) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(2, j))) == True{} : Bool}; {==}))

def put.word(w: Bool, +l: Nat, +two: Nat, +f: Fits(l, two), +e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +b: U32, +j: U32, +x: U32, +cs: Mm.Buffers, +k: Known(w, l, two, vs), +t: {Puts.ok(w, b, e) == True{} : Bool}, +h: {Me.Exp.eval(e, n, vs, bs) == Some{j} : Mu()}, +p: {Me.Write(bs, b, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Two.same(w, bs, cs):
  match w:
    case True{}:
      put.word.if(U32.is_eq(b, 0), l, two, f, e, n, vs, bs, b, j, x, cs, k, {==}, t, h, p)
    case False{}:
      Unit{}

def put.one(+w: Bool, +l: Nat, +two: Nat, +f: Fits(l, two), +e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +b: U32, +j: U32, +x: U32, +cs: Mm.Buffers, +k: Known(w, l, two, vs), +t: {Bool.and(Bool.not(U32.is_eq(3, b)), Puts.ok(w, b, e)) == True{} : Bool}, +h: {Me.Exp.eval(e, n, vs, bs) == Some{j} : Mu()},
  +p: {Me.Write(bs, b, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Same(w, vs, bs, vs, cs):
  (hold.none(w, vs), ((Wr.size(bs, b, j, x, cs, 0, p), (Wr.size(bs, b, j, x, cs, 1, p), (Wr.size(bs, b, j, x, cs, 2, p), Wr.size(bs, b, j, x, cs, 3, p)))),
    (Sp.write.at(Mm.Buffers.at(bs, b), bs, b, j, x, cs, 3, K.not.t(U32.is_eq(3, b), K.and.l(Bool.not(U32.is_eq(3, b)), Puts.ok(w, b, e), t)), p), put.word(w, l, two, f, e, n, vs, bs, b, j, x, cs, k, K.and.r(Bool.not(U32.is_eq(3, b)), Puts.ok(w, b, e), t), h, p))))

# The run
# -------

def Step(+c: Sh.Code, +w: Bool, +l: Nat, +two: Nat, +n: U32) -> Type:
  @+k: U32 -> @+i: U32 -> @+vs: Vs() -> @+bs: Mm.Buffers -> @+ws: Vs() -> @+cs: Mm.Buffers -> Known(w, l, two, vs) -> {Me.Code.run(c, n, k, i, vs, bs) == Some{Me.St{ws, cs}} : Ends()} -> Same(w, vs, bs, ws, cs)

def end.of(+w: Bool, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +h: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Ends()}) -> Same(w, vs, bs, ws, cs):
  +e = {K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h) : {Me.St{vs, bs} == Me.St{ws, cs} : Me.St}}
  %Equal.cong(Me.St, Vs(), x => C.St.vs(x), Me.St{vs, bs}, Me.St{ws, cs}, e) : Same(w, vs, bs, _, cs)
  %Equal.cong(Me.St, Mm.Buffers, x => C.St.bs(x), Me.St{vs, bs}, Me.St{ws, cs}, e) : Same(w, vs, bs, vs, _)
  (hold.none(w, vs), kept.none(w, bs))

def go(+w: Bool, +l: Nat, +two: Nat, +n: U32, +d: Sh.Code, +k: U32, +i: U32, +us: Vs(), +as: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +kn: Known(w, l, two, us), +a: Same(w, us, as, vs, bs), more: Step(d, w, l, two, n), h: {Me.Code.run(d, n, k, i, vs, bs) == Some{Me.St{ws, cs}} : Ends()}) -> Same(w, us, as, ws, cs):
  then(w, us, as, vs, bs, ws, cs, a, more(k)(i)(vs)(bs)(ws)(cs)(known.on(w, l, two, us, vs, K.p2.fst(Hold(w, us, vs), Kept(w, as, bs), a), kn))(h))

def set.of(+w: Bool, +l: Nat, +two: Nat, +n: U32, +j: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +kn: Known(w, l, two, vs), +t: {Sets.ok(w, j) == True{} : Bool}, more: Step(d, w, l, two, n),
  s: Sigma<U32, x => {Me.Exp.eval(e, n, vs, bs) == Some{x} : Mu()} & {Me.Code.run(d, n, k, i, Me.With(U32, vs, j, 0, x), bs) == Some{Me.St{ws, cs}} : Ends()}>) -> Same(w, vs, bs, ws, cs):
  match s:
    case (+x, (_, h)):
      go(w, l, two, n, d, k, i, vs, bs, Me.With(U32, vs, j, 0, x), bs, ws, cs, kn, (set.one(w, vs, j, x, t), kept.none(w, bs)), more, h)

def write.of(+w: Bool, +l: Nat, +two: Nat, +f: Fits(l, two), +n: U32, +b: U32, +a: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +kn: Known(w, l, two, vs), +t: {Bool.and(Bool.not(U32.is_eq(3, b)), Puts.ok(w, b, a)) == True{} : Bool}, more: Step(d, w, l, two, n), +j: U32, +x: U32,
  +ha: {Me.Exp.eval(a, n, vs, bs) == Some{j} : Mu()}, s: Sigma<Mm.Buffers, ds => {Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & {Me.Code.run(d, n, k, i, vs, ds) == Some{Me.St{ws, cs}} : Ends()}>) -> Same(w, vs, bs, ws, cs):
  match s:
    case (+ds, (+p, h)):
      go(w, l, two, n, d, k, i, vs, bs, vs, ds, ws, cs, kn, put.one(w, l, two, f, a, n, vs, bs, b, j, x, ds, kn, t, ha, p), more, h)

def value.of(+w: Bool, +l: Nat, +two: Nat, +f: Fits(l, two), +n: U32, +b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +kn: Known(w, l, two, vs), +t: {Bool.and(Bool.not(U32.is_eq(3, b)), Puts.ok(w, b, a)) == True{} : Bool}, more: Step(d, w, l, two, n), +j: U32, +ha: {Me.Exp.eval(a, n, vs, bs) == Some{j} : Mu()},
  s: Sigma<U32, x => {Me.Exp.eval(e, n, vs, bs) == Some{x} : Mu()} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds)) == Some{Me.St{ws, cs}} : Ends()}>) -> Same(w, vs, bs, ws, cs):
  match s:
    case (+x, (_, h)):
      write.of(w, l, two, f, n, b, a, d, k, i, vs, bs, ws, cs, kn, t, more, j, x, ha, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds), Me.St{ws, cs}, h))

def put.of(+w: Bool, +l: Nat, +two: Nat, +f: Fits(l, two), +n: U32, +b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +kn: Known(w, l, two, vs), +t: {Bool.and(Bool.not(U32.is_eq(3, b)), Puts.ok(w, b, a)) == True{} : Bool}, more: Step(d, w, l, two, n),
  s: Sigma<U32, j => {Me.Exp.eval(a, n, vs, bs) == Some{j} : Mu()} & {Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds))) == Some{Me.St{ws, cs}} : Ends()}>) -> Same(w, vs, bs, ws, cs):
  match s:
    case (+j, (+ha, h)):
      value.of(w, l, two, f, n, b, a, e, d, k, i, vs, bs, ws, cs, kn, t, more, j, ha, Ro.bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds)), Me.St{ws, cs}, h))

def either(q: Bool, +w: Bool, +l: Nat, +two: Nat, +n: U32, +a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +o: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +kn: Known(w, l, two, vs), fa: Step(a, w, l, two, n), fb: Step(b, w, l, two, n), h: {Bool.pick(Ends(), q, Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, o, vs, bs)) == Some{Me.St{ws, cs}} : Ends()}) -> Same(w, vs, bs, ws, cs):
  match q:
    case True{}:
      fa(k)(i)(vs)(bs)(ws)(cs)(kn)(h)
    case False{}:
      fb(k)(o)(vs)(bs)(ws)(cs)(kn)(h)

def if.then(+w: Bool, +l: Nat, +two: Nat, +n: U32, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +x: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +kn: Known(w, l, two, vs), fa: Step(a, w, l, two, n), fb: Step(b, w, l, two, n), more: Step(d, w, l, two, n),
  s: Sigma<Vs(), us => Sigma<Mm.Buffers, ds => {Bool.pick(Ends(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)) == Some{Me.St{us, ds}} : Ends()} & {Me.Code.run(d, n, k, i, us, ds) == Some{Me.St{ws, cs}} : Ends()}>>) -> Same(w, vs, bs, ws, cs):
  match s:
    case (+us, (+ds, (h1, h2))):
      go(w, l, two, n, d, k, i, vs, bs, us, ds, ws, cs, kn, either(U32.is_ne(x, 0), w, l, two, n, a, b, k, i, i, vs, bs, us, ds, kn, fa, fb, h1), more, h2)

def if.of(+w: Bool, +l: Nat, +two: Nat, +n: U32, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +kn: Known(w, l, two, vs), fa: Step(a, w, l, two, n), fb: Step(b, w, l, two, n), more: Step(d, w, l, two, n),
  s: Sigma<U32, x => {Me.Exp.eval(t, n, vs, bs) == Some{x} : Mu()} & {Me.St.then(Bool.pick(Ends(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => ds => Me.Code.run(d, n, k, i, us, ds)) == Some{Me.St{ws, cs}} : Ends()}>) -> Same(w, vs, bs, ws, cs):
  match s:
    case (+x, (_, h)):
      if.then(w, l, two, n, a, b, d, k, i, x, vs, bs, ws, cs, kn, fa, fb, more, Ro.then.split(Bool.pick(Ends(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => ds => Me.Code.run(d, n, k, i, us, ds), Me.St{ws, cs}, h))

def switch.then(+w: Bool, +l: Nat, +two: Nat, +n: U32, +a: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +x: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +kn: Known(w, l, two, vs), fa: Step(a, w, l, two, n), more: Step(d, w, l, two, n),
  s: Sigma<Vs(), us => Sigma<Mm.Buffers, ds => {Me.Code.run(a, n, x, 0, vs, bs) == Some{Me.St{us, ds}} : Ends()} & {Me.Code.run(d, n, k, i, us, ds) == Some{Me.St{ws, cs}} : Ends()}>>) -> Same(w, vs, bs, ws, cs):
  match s:
    case (+us, (+ds, (h1, h2))):
      go(w, l, two, n, d, k, i, vs, bs, us, ds, ws, cs, kn, fa(x)(0)(vs)(bs)(us)(ds)(kn)(h1), more, h2)

def switch.of(+w: Bool, +l: Nat, +two: Nat, +n: U32, +t: Sh.Exp, +a: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +kn: Known(w, l, two, vs), fa: Step(a, w, l, two, n), more: Step(d, w, l, two, n),
  s: Sigma<U32, x => {Me.Exp.eval(t, n, vs, bs) == Some{x} : Mu()} & {Me.St.then(Me.Code.run(a, n, x, 0, vs, bs), us => ds => Me.Code.run(d, n, k, i, us, ds)) == Some{Me.St{ws, cs}} : Ends()}>) -> Same(w, vs, bs, ws, cs):
  match s:
    case (+x, (_, h)):
      switch.then(w, l, two, n, a, d, k, i, x, vs, bs, ws, cs, kn, fa, more, Ro.then.split(Me.Code.run(a, n, x, 0, vs, bs), us => ds => Me.Code.run(d, n, k, i, us, ds), Me.St{ws, cs}, h))

# LEMMA
def run(c: Sh.Code, +w: Bool, +l: Nat, +two: Nat, +f: Fits(l, two), +n: U32, +t: {Ok(c, w) == True{} : Bool}) -> Step(c, w, l, two, n):
  match c:
    case Sh.Code.end{}:
      +k => +i => +vs => +bs => +ws => +cs => _ => h => end.of(w, vs, bs, ws, cs, h)
    case Sh.Code.set{+j, +e, +d}:
      +k => +i => +vs => +bs => +ws => +cs => kn => h => set.of(w, l, two, n, j, e, d, k, i, vs, bs, ws, cs, kn, K.and.l(Sets.ok(w, j), Ok(d, w), t), run(d, w, l, two, f, n, K.and.r(Sets.ok(w, j), Ok(d, w), t)),
        Ro.bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, j, 0, x), bs), Me.St{ws, cs}, h))
    case Sh.Code.put{+b, +a, +e, +d}:
      +k => +i => +vs => +bs => +ws => +cs => kn => h => put.of(w, l, two, f, n, b, a, e, d, k, i, vs, bs, ws, cs, kn, K.and.l(Bool.not(U32.is_eq(3, b)) && Puts.ok(w, b, a), Ok(d, w), t), run(d, w, l, two, f, n, K.and.r(Bool.not(U32.is_eq(3, b)) && Puts.ok(w, b, a), Ok(d, w), t)),
        Ro.bind.split(U32, Me.St, Me.Exp.eval(a, n, vs, bs), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds))), Me.St{ws, cs}, h))
    case Sh.Code.if{+e, +a, +b, +d}:
      +r = {K.and.r(Ok(a, w), Ok(b, w) && Ok(d, w), t) : {Bool.and(Ok(b, w), Ok(d, w)) == True{} : Bool}}
      +k => +i => +vs => +bs => +ws => +cs => kn => h => if.of(w, l, two, n, e, a, b, d, k, i, vs, bs, ws, cs, kn, run(a, w, l, two, f, n, K.and.l(Ok(a, w), Ok(b, w) && Ok(d, w), t)), run(b, w, l, two, f, n, K.and.l(Ok(b, w), Ok(d, w), r)), run(d, w, l, two, f, n, K.and.r(Ok(b, w), Ok(d, w), r)),
        Ro.bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Me.St.then(Bool.pick(Ends(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => ds => Me.Code.run(d, n, k, i, us, ds)), Me.St{ws, cs}, h))
    case Sh.Code.switch{+e, +a, +d}:
      +k => +i => +vs => +bs => +ws => +cs => kn => h => switch.of(w, l, two, n, e, a, d, k, i, vs, bs, ws, cs, kn, run(a, w, l, two, f, n, K.and.l(Ok(a, w), Ok(d, w), t)), run(d, w, l, two, f, n, K.and.r(Ok(a, w), Ok(d, w), t)),
        Ro.bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, bs), us => ds => Me.Code.run(d, n, k, i, us, ds)), Me.St{ws, cs}, h))
    case Sh.Code.case{+a, +d}:
      +k => +i => +vs => +bs => +ws => +cs => kn => h => either(U32.is_eq(i, k), w, l, two, n, a, d, k, i, U32.inc(i), vs, bs, ws, cs, kn, run(a, w, l, two, f, n, K.and.l(Ok(a, w), Ok(d, w), t)), run(d, w, l, two, f, n, K.and.r(Ok(a, w), Ok(d, w), t)), h)
