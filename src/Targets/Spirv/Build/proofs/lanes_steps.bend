# The jumps of a lane that have to do with forks: small steps of their proofs
# ===========================================================================
#
# The runs are those of ../../Machine/proofs/lets.bend, stores.bend and rows.bend. Here: that all variables are there, that a word that can be read can be written, that
# two words of a slice are not the same, and which words a run left as they were.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp

# All variables are there
# -----------------------

def Head(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{x, _}:
      x

def Tail(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# a list whose first n places can be seen
def Shape(n: Nat, +xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      Con{Head(xs), Shape(p, Tail(xs))}

def shape(n: Nat, +m: Nat, xs: List<&2, U32>, h: {List.length(&2, U32, xs) == Nat.add(n, m) : Nat}) -> {Shape(n, xs) == xs : List<&2, U32>}:
  match n xs:
    case 0n _:
      {==}
    case 1n++p Nil{}:
      K.zero.succ({Shape(1n+p, Nil{}) == Nil{} : List<&2, U32>}, Nat.add(p, m), h)
    case 1n++p Con{+x, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, Shape(p, rest), rest, shape(p, m, rest, K.succ.inj(List.length(&2, U32, rest), Nat.add(p, m), h)))

# LEMMA: a list of so many variables has each of the machine's
def room(+vs: List<&2, U32>, h: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}) -> Le.Room(vs):
  %shape(85n, 2n, vs, h) : Le.Room(_)
  {==}

# Words that are there
# --------------------

def in.has(q: Bool, +d: Mm.Buffer, +i: U32, +x: U32, h: {Bool.pick(Maybe<&2, U32>, q, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{x} : Maybe<&2, U32>}) -> {q == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      K.none.some(U32, {False{} == True{} : Bool}, x, h)

def in.of(a: Maybe<&2, Mm.Buffer>, +v: Mm.Buffers, +b: U32, +i: U32, +x: U32, e: {Mm.Buffers.at(v, b) == a : Maybe<&2, Mm.Buffer>}, h: {Maybe.bind(&2, Mm.Buffer, U32, a, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}) -> W.In(v, b, i):
  match a:
    case None{}:
      K.none.some(U32, W.In(v, b, i), x, h)
    case Some{+d}:
      (Mm.Buffer.size(d), ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, b), Some{d}, e) : {W.Size.of(_) == Some{Mm.Buffer.size(d)} : Maybe<&2, U32>}; {==}), in.has(Me.Has(d, i), d, i, x, h)))

# LEMMA: a word that can be read can be written
def in.read(+v: Mm.Buffers, +b: U32, +i: U32, +x: U32, h: {Me.Read(v, b, i) == Some{x} : Maybe<&2, U32>}) -> W.In(v, b, i):
  in.of(Mm.Buffers.at(v, b), v, b, i, x, {==}, h)

def in.some(+v: Mm.Buffers, +b: U32, +i: U32, h: J.Read.some(v, b, i)) -> W.In(v, b, i):
  (+x, e) = h
  in.read(v, b, i, x, e)

# Places of a slice
# -----------------

def far.if(q: Bool, +r: U32, +i: U32, +j: U32, h: {U32.is_eq(i, j) == False{} : Bool}, e: {U32.is_eq(U32.add(r, i), U32.add(r, j)) == q : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      %h : {True{} == _ : Bool}
      %Gr.cancel(i, j, r, Equal.trans(U32, U32.add(i, r), U32.add(r, i), U32.add(j, r), Gr.comm(i, r), Equal.trans(U32, U32.add(r, i), U32.add(r, j), U32.add(j, r), Q.eq.of(U32.add(r, i), U32.add(r, j), e), Gr.comm(r, j)))) : {True{} == U32.is_eq(i, _) : Bool}
      Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i))

# LEMMA: two places of a slice are not one
def far(+r: U32, +i: U32, +j: U32, h: {U32.is_eq(i, j) == False{} : Bool}) -> {U32.is_eq(U32.add(r, i), U32.add(r, j)) == False{} : Bool}:
  far.if(U32.is_eq(U32.add(r, i), U32.add(r, j)), r, i, j, h, {==})

# Which words a run wrote
# -----------------------

def Places(cs: St.Stores(), +b: U32) -> List<&2, U32>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{St.Store{c, +j, _}, +rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(c, b), Con{j, Places(rest, b)}, Places(rest, b))

def not.if(q: Bool, +a: Bool, +js: List<&2, U32>, +j: U32, +i: U32, +m: Bool, next: {J.Words.has(js, i) == False{} : Bool} -> {m == True{} : Bool}, h: {J.Words.has(Bool.pick(List<&2, U32>, q, Con{j, js}, js), i) == False{} : Bool}, +e: {U32.is_eq(j, i) == a : Bool}) ->
  {Bool.and(Bool.not(Bool.and(q, a)), m) == True{} : Bool}:
  match q a:
    case False{} _:
      next(h)
    case True{} False{}:
      next((%e : {Bool.or(_, J.Words.has(js, i)) == False{} : Bool}; h))
    case True{} True{}:
      K.ft({False{} == True{} : Bool}, (%e : {Bool.or(_, J.Words.has(js, i)) == False{} : Bool}; h))

def not(cs: St.Stores(), +b: U32, +i: U32, h: {J.Words.has(Places(cs, b), i) == False{} : Bool}) -> {St.Not(cs, b, i) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{St.Store{+c, +j, +x}, +rest}:
      not.if(U32.is_eq(c, b), U32.is_eq(j, i), Places(rest, b), j, i, St.Not(rest, b, i), k => not(rest, b, i, k), h, {==})

# LEMMA: a run leaves all words but those that it wrote
def only(+cs: St.Stores(), +v: Mm.Buffers, +b: U32, +t: St.There(cs, v)) -> J.Only(v, St.After(cs, v), b, Places(cs, b)):
  +i => h => St.kept(cs, v, b, i, t, not(cs, b, i, h))

# the same words in the other order
def turn(a: Bool, b: Bool, c: Bool, h: {Bool.or(a, Bool.or(b, Bool.or(c, False{}))) == False{} : Bool}) -> {Bool.or(c, Bool.or(b, Bool.or(a, False{}))) == False{} : Bool}:
  match a b c:
    case False{} False{} False{}:
      {==}
    case True{} _ _:
      K.ft({Bool.or(c, Bool.or(b, True{})) == False{} : Bool}, h)
    case False{} True{} _:
      K.ft({Bool.or(c, True{}) == False{} : Bool}, h)
    case False{} False{} True{}:
      h

# Steps on a list of variables of which nothing is asked
# ------------------------------------------------------

# a write goes on top of those before it, and the run goes on to the end e
def put(+b: U32, +a: Sh.Exp, +y: Sh.Exp, +d: Sh.Code, +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +j: U32, +x: U32, +e: R.End(), t: St.There(cs, v), ha: R.Is(a, vs, St.After(cs, v), j), hy: R.Is(y, vs, St.After(cs, v), x), i: W.In(v, b, j),
  next: {Me.Code.run(d, 0, 0, 0, vs, St.After(Con{St.Store{b, j, x}, cs}, v)) == e : R.End()}) -> {Me.Code.run(Sh.Code.put{b, a, y, d}, 0, 0, 0, vs, St.After(cs, v)) == e : R.End()}:
  R.put(o => {o == e : R.End()}, b, a, y, d, 0, 0, vs, St.After(cs, v), j, x, St.After(Con{St.Store{b, j, x}, cs}, v), ha, hy, St.write(cs, v, b, j, x, t, i), next)

# Shifts
# ------

def shl.is(x: U32) -> {O.Left(x, 2n) == U32.shln(x, 2n) : U32}:
  match x:
    case U32{+w}:
      {==}

def shl(+x: U32) -> {Me.Bin.eval(Sh.Bin.shl{}, x, 2) == Some{U32.shln(x, 2n)} : Maybe<&2, U32>}:
  %shl.is(x) : {Me.Bin.eval(Sh.Bin.shl{}, x, 2) == Some{_} : Maybe<&2, U32>}
  Wo.shl(x, 2)

def half.double(n: Nat) -> {Q.half(Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, z => 1n+z, Q.half(Nat.double(p)), p, half.double(p))

def eight(+n: Nat) -> {Nat.mul(8n, n) == Nat.double(Nat.double(Nat.double(n))) : Nat}:
  Li.eq([n], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}}}}}}, Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Unit{}, {==}, {==})

# LEMMA: the address of a record in bytes, as a place in the buffer of the cells
def place(+id: Nat, +h: {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}) -> {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{Ls.At(id)} : Maybe<&2, U32>}:
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{_} : Maybe<&2, U32>}
  %half.double(Nat.double(id)) : {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{Gr.U(_)} : Maybe<&2, U32>}
  %half.double(Nat.double(Nat.double(id))) : {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{Gr.U(Q.half(_))} : Maybe<&2, U32>}
  %eight(id) : {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{Gr.U(Q.half(Q.half(_)))} : Maybe<&2, U32>}
  %Fn.right(2n, Nat.mul(8n, id), h) : {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{_} : Maybe<&2, U32>}
  Wo.shr(S.Bytes(id), 2)

def shr.is(x: U32) -> {O.Right(x, 2n) == U32.shrn(x, 2n) : U32}:
  match x:
    case U32{+w}:
      {==}

def shr(+x: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{U32.shrn(x, 2n)} : Maybe<&2, U32>}:
  %shr.is(x) : {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{_} : Maybe<&2, U32>}
  Wo.shr(x, 2)

# Steps when some variables and words are known
# ---------------------------------------------
# As in rows.bend, and the run goes on to its end e.

# the expression e has the value x
def Ev(+e: Sh.Exp, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +x: U32) -> Data:
  {Ro.Ev(e, 0, us, vs, cs, v) == Some{x} : Maybe<&2, U32>}

def ev.op(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +x: U32, +y: U32, +z: U32, ha: Ev(a, us, vs, cs, v, x), hb: Ev(b, us, vs, cs, v, y), hz: {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>}) ->
  Ev(Sh.Exp.op{o, a, b}, us, vs, cs, v, z):
  %Equal.sym(Maybe<&2, U32>, Ro.Ev(a, 0, us, vs, cs, v), Some{x}, ha) : {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Ro.Ev(b, 0, us, vs, cs, v), d => Me.Bin.eval(o, c, d))) == Some{z} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Ro.Ev(b, 0, us, vs, cs, v), Some{y}, hb) : {Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, x, d)) == Some{z} : Maybe<&2, U32>}
  hz

def ev.at(+b: U32, +e: Sh.Exp, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +i: U32, +x: U32, h: Ev(e, us, vs, cs, v, i), g: {St.Get(cs, v, b, i) == Some{x} : Maybe<&2, U32>}) -> Ev(Sh.Exp.at{b, e}, us, vs, cs, v, x):
  %Equal.sym(Maybe<&2, U32>, Ro.Ev(e, 0, us, vs, cs, v), Some{i}, h) : {Maybe.bind(&2, U32, U32, _, j => St.Get(cs, v, b, j)) == Some{x} : Maybe<&2, U32>}
  g

def Go(+c: Sh.Code, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +e: R.End()) -> Data:
  {Me.Code.run(c, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v)) == e : R.End()}

def go.set(+i: U32, +a: Sh.Exp, +d: Sh.Code, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +x: U32, +e: R.End(), r: Le.Room(vs), g: Le.Yes(Le.Sets.ok(us)), t: St.There(cs, v), h: Ev(a, us, vs, cs, v, x), next: Go(d, Con{Le.Known{i, x}, us}, vs, cs, v, e)) ->
  Go(Sh.Code.set{i, a, d}, us, vs, cs, v, e):
  Equal.trans(R.End(), Me.Code.run(Sh.Code.set{i, a, d}, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v)), Me.Code.run(d, 0, 0, 0, Le.Puts(Con{Le.Known{i, x}, us}, vs), St.After(cs, v)), e, Ro.set(i, a, d, 0, us, vs, cs, v, x, r, g, t, h), next)

def go.put(+b: U32, +a: Sh.Exp, +y: Sh.Exp, +d: Sh.Code, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +j: U32, +x: U32, +e: R.End(), r: Le.Room(vs), g: Le.Yes(Le.Sets.ok(us)), t: St.There(cs, v), k: Ev(a, us, vs, cs, v, j), h: Ev(y, us, vs, cs, v, x), i: W.In(v, b, j),
  next: Go(d, us, vs, Con{St.Store{b, j, x}, cs}, v, e)) -> Go(Sh.Code.put{b, a, y, d}, us, vs, cs, v, e):
  Equal.trans(R.End(), Me.Code.run(Sh.Code.put{b, a, y, d}, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v)), Me.Code.run(d, 0, 0, 0, Le.Puts(us, vs), St.After(Con{St.Store{b, j, x}, cs}, v)), e, Ro.put(b, a, y, d, 0, us, vs, cs, v, j, x, r, g, t, k, h, i), next)

def ev.is(+a: Sh.Exp, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +x: U32, r: Le.Room(vs), g: Le.Yes(Le.Sets.ok(us)), t: St.There(cs, v), h: Ev(a, us, vs, cs, v, x)) -> R.Is(a, Le.Puts(us, vs), St.After(cs, v), x):
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(a, 0, Le.Puts(us, vs), St.After(cs, v)), Ro.Ev(a, 0, us, vs, cs, v), Some{x}, Ro.ev(a, 0, us, vs, cs, v, r, g, t), h)

# the question t has the answer yes, or no: G.When
def go.yes(+a: Sh.Exp, +d: Sh.Code, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +x: U32, +e: R.End(), r: Le.Room(vs), g: Le.Yes(Le.Sets.ok(us)), t: St.There(cs, v), h: Ev(a, us, vs, cs, v, x), y: {U32.is_ne(x, 0) == True{} : Bool}, next: Go(d, us, vs, cs, v, e)) ->
  Go(G.When(a, d), us, vs, cs, v, e):
  R.if.yes(o => {o == e : R.End()}, a, d, Ma.End(), Ma.End(), 0, 0, Le.Puts(us, vs), St.After(cs, v), x, ev.is(a, us, vs, cs, v, x, r, g, t, h), y,
    Equal.trans(R.End(), R.Then(Me.Code.run(d, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v)), Ma.End(), 0, 0), Me.Code.run(d, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v)), e, Jp.nothing(Me.Code.run(d, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v)), 0, 0), next))

def go.no(+a: Sh.Exp, +d: Sh.Code, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +x: U32, r: Le.Room(vs), g: Le.Yes(Le.Sets.ok(us)), t: St.There(cs, v), h: Ev(a, us, vs, cs, v, x), y: {U32.is_ne(x, 0) == False{} : Bool}) ->
  Go(G.When(a, d), us, vs, cs, v, Some{Me.St{Le.Puts(us, vs), St.After(cs, v)}}):
  R.if.no(o => {o == Some{Me.St{Le.Puts(us, vs), St.After(cs, v)}} : R.End()}, a, d, Ma.End(), Ma.End(), 0, 0, Le.Puts(us, vs), St.After(cs, v), x, ev.is(a, us, vs, cs, v, x, r, g, t, h), y, {==})

# How many variables there are
# ----------------------------

def with.if(q: Bool, +a: U32, +x: U32, +rest: List<&2, U32>, +ws: List<&2, U32>, h: {List.length(&2, U32, ws) == List.length(&2, U32, rest) : Nat}) ->
  {List.length(&2, U32, Bool.pick(List<&2, U32>, q, Con{x, rest}, Con{a, ws})) == 1n+List.length(&2, U32, rest) : Nat}:
  match q:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, ws), List.length(&2, U32, rest), h)

def with.len(xs: List<&2, U32>, +i: U32, +j: U32, +x: U32) -> {List.length(&2, U32, Me.With(U32, xs, i, j, x)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      with.if(U32.is_eq(j, i), a, x, rest, Me.With(U32, rest, i, U32.inc(j), x), with.len(rest, i, U32.inc(j), x))

# the end e has as many variables as vs
def Same(+vs: List<&2, U32>, e: R.End()) -> Data:
  match e:
    case None{}:
      Unit
    case Some{Me.St{ws, _}}:
      {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}

def same.bind(-A: Data, m: Maybe<&2, A>, +vs: List<&2, U32>, -f: A -> R.End(), next: @+x: A -> Same(vs, f(x))) -> Same(vs, Maybe.bind(&2, A, Me.St, m, f)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      next(x)

def same.on(e: R.End(), +vs: List<&2, U32>, +ws: List<&2, U32>, +g: {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}, h: Same(ws, e)) -> Same(vs, e):
  match e h:
    case None{} _:
      Unit{}
    case Some{Me.St{+zs, _}} h0:
      Equal.trans(Nat, List.length(&2, U32, zs), List.length(&2, U32, ws), List.length(&2, U32, vs), h0, g)

def same.then(e: R.End(), +vs: List<&2, U32>, f: List<&2, U32> -> Mm.Buffers -> R.End(), h: Same(vs, e), next: @+ws: List<&2, U32> -> @+u: Mm.Buffers -> Same(ws, f(ws)(u))) -> Same(vs, Me.St.then(e, f)):
  match e h:
    case None{} _:
      Unit{}
    case Some{Me.St{+ws, +u}} +g:
      same.on(f(ws)(u), vs, ws, g, next(ws)(u))

def same.pick(q: Bool, +vs: List<&2, U32>, +a: R.End(), +b: R.End(), h: Same(vs, a), g: Same(vs, b)) -> Same(vs, Bool.pick(R.End(), q, a, b)):
  match q:
    case True{}:
      h
    case False{}:
      g

# LEMMA
def same(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +v: Mm.Buffers) -> Same(vs, Me.Code.run(c, n, k, i, vs, v)):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+j, +e, +d}:
      same.bind(U32, Me.Exp.eval(e, n, vs, v), vs, x => Me.Code.run(d, n, k, i, Me.With(U32, vs, j, 0, x), v), +x => same.on(Me.Code.run(d, n, k, i, Me.With(U32, vs, j, 0, x), v), vs, Me.With(U32, vs, j, 0, x), with.len(vs, j, 0, x), same(d, n, k, i, Me.With(U32, vs, j, 0, x), v)))
    case Sh.Code.put{+b, +a, +e, +d}:
      same.bind(U32, Me.Exp.eval(a, n, vs, v), vs, +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), u => Me.Code.run(d, n, k, i, vs, u))),
        +j => same.bind(U32, Me.Exp.eval(e, n, vs, v), vs, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), u => Me.Code.run(d, n, k, i, vs, u)),
          +x => same.bind(Mm.Buffers, Me.Write(v, b, j, x), vs, u => Me.Code.run(d, n, k, i, vs, u), +u => same(d, n, k, i, vs, u))))
    case Sh.Code.if{+t, +a, +b, +d}:
      same.bind(U32, Me.Exp.eval(t, n, vs, v), vs, x => Me.St.then(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), ws => u => Me.Code.run(d, n, k, i, ws, u)),
        +x => same.then(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), vs, ws => u => Me.Code.run(d, n, k, i, ws, u),
          same.pick(U32.is_ne(x, 0), vs, Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v), same(a, n, k, i, vs, v), same(b, n, k, i, vs, v)), +ws => +u => same(d, n, k, i, ws, u)))
    case Sh.Code.switch{+e, +cs, +d}:
      same.bind(U32, Me.Exp.eval(e, n, vs, v), vs, x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, v), ws => u => Me.Code.run(d, n, k, i, ws, u)),
        +x => same.then(Me.Code.run(cs, n, x, 0, vs, v), vs, ws => u => Me.Code.run(d, n, k, i, ws, u), same(cs, n, x, 0, vs, v), +ws => +u => same(d, n, k, i, ws, u)))
    case Sh.Code.case{+a, +rest}:
      same.pick(U32.is_eq(i, k), vs, Me.Code.run(a, n, k, i, vs, v), Me.Code.run(rest, n, k, U32.inc(i), vs, v), same(a, n, k, i, vs, v), same(rest, n, k, U32.inc(i), vs, v))

# after a run all variables are there still
def room.run(+c: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, h: J.Runs(c, vs, v, ws, u), l: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}) -> Le.Room(ws):
  room(ws, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), (%h : Same(vs, _); same(c, 0, 0, 0, vs, v)), l))

# What the variables hold
# -----------------------

def D(+vs: List<&2, U32>, +i: U32) -> U32:
  Maybe.default(&2, U32, Me.At(U32, vs, i, 0), 0)

def held.of(a: Maybe<&2, U32>, h: Le.Yes(Maybe.is_some(&2, U32, a))) -> {a == Some{Maybe.default(&2, U32, a, 0)} : Maybe<&2, U32>}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      K.ff({None{} == Some{0} : Maybe<&2, U32>}, h)

def held(+vs: List<&2, U32>, +i: U32, r: Le.Room(vs), ok: Le.Yes(Le.Ok(i))) -> S.Vars.has(vs, i, D(vs, i)):
  held.of(Me.At(U32, vs, i, 0), Le.there(vs, i, r, ok))

# Words of 7 bits
# ---------------

def shr7.is(x: U32) -> {O.Right(x, 7n) == U32.shrn(x, 7n) : U32}:
  match x:
    case U32{+w}:
      {==}

def shr7(+x: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, 7) == Some{U32.shrn(x, 7n)} : Maybe<&2, U32>}:
  %shr7.is(x) : {Me.Bin.eval(Sh.Bin.shr{}, x, 7) == Some{_} : Maybe<&2, U32>}
  Wo.shr(x, 7)

def puts.len(us: Le.Sets(), +vs: List<&2, U32>) -> {List.length(&2, U32, Le.Puts(us, vs)) == List.length(&2, U32, vs) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{Le.Known{+i, +x}, +rest}:
      Equal.trans(Nat, List.length(&2, U32, Me.With(U32, Le.Puts(rest, vs), i, 0, x)), List.length(&2, U32, Le.Puts(rest, vs)), List.length(&2, U32, vs), with.len(Le.Puts(rest, vs), i, 0, x), puts.len(rest, vs))
