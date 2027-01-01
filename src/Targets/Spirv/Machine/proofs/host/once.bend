import Base
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nat.bend as Na
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Shared/proofs/u32.bend as U
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/exp.bend as X
import ../../../Shader/proofs/lane.bend as L
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/code.bend as C
import ../../../Shader/proofs/loop.bend as Lo
import ../../../Shader/proofs/shader.bend as S
import ../../impl.bend as Ma
import ./model.bend as M
import ./may.bend as Hm
import ./turns.bend as Tu
import ../checks.bend as Ck
import ./serve.bend as Sr
import ./slice.bend as Sl

# One dispatch of the machine, when it is known to end
# ====================================================
#
# ./run.bend goes from the steps to the shader. Here it is the other way: the shader ends, and so the steps come to the host.

def EndOf() -> Data:
  Maybe<&2, Me.St>

def Vars() -> Data:
  List<&2, U32>

# More turns change nothing after the end
# ---------------------------------------

def pick.more(b: Bool, +a: EndOf(), +c: EndOf(), +e: EndOf(), +s: Me.St, h: {Bool.pick(EndOf(), b, a, e) == Some{s} : EndOf()}, f: {a == Some{s} : EndOf()} -> {c == Some{s} : EndOf()}) -> {Bool.pick(EndOf(), b, c, e) == Some{s} : EndOf()}:
  match b:
    case True{}:
      f(h)
    case False{}:
      h

def Later(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vars(), +m: Mm.Buffers) -> EndOf():
  Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, n, ws, ds))

def Stop(+vs: Vars(), +m: Mm.Buffers) -> EndOf():
  Some{Me.St{vs, m}}

def none(-G: Type, +s: Me.St, h: {None{} == Some{s} : EndOf()}) -> G:
  K.none.some(Me.St, G, s, h)

def first(d: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +h: {Lo.Loop.run(0n, t, b, n, vs, m) == Some{s} : EndOf()}) -> {Lo.Loop.run(d, t, b, n, vs, m) == Some{s} : EndOf()}:
  match d:
    case 0n:
      h
    case 1n++p:
      X.given(U32, Me.St, {Lo.Loop.run(1n+p, t, b, n, vs, m) == Some{s} : EndOf()}, Me.Exp.eval(t, n, vs, m), x => Bool.pick(EndOf(), U32.is_ne(x, 0), None{}, Stop(vs, m)), s, h, x => q => r =>
        (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, m), Some{x}, q) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(EndOf(), U32.is_ne(x, 0), Later(p, t, b, n, vs, m), Stop(vs, m))) == Some{s} : EndOf()};
          pick.more(U32.is_ne(x, 0), None{}, Later(p, t, b, n, vs, m), Stop(vs, m), s, r, e => none({Later(p, t, b, n, vs, m) == Some{s} : EndOf()}, s, e))))

def loop(j: Nat, +d: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +h: {Lo.Loop.run(j, t, b, n, vs, m) == Some{s} : EndOf()}) -> {Lo.Loop.run(Nat.add(j, d), t, b, n, vs, m) == Some{s} : EndOf()}:
  match j:
    case 0n:
      first(d, t, b, n, vs, m, s, h)
    case 1n++p:
      X.given(U32, Me.St, {Lo.Loop.run(1n+Nat.add(p, d), t, b, n, vs, m) == Some{s} : EndOf()}, Me.Exp.eval(t, n, vs, m), x => Bool.pick(EndOf(), U32.is_ne(x, 0), Later(p, t, b, n, vs, m), Stop(vs, m)), s, h, x => q => r =>
        (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, m), Some{x}, q) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(EndOf(), U32.is_ne(x, 0), Later(Nat.add(p, d), t, b, n, vs, m), Stop(vs, m))) == Some{s} : EndOf()};
          pick.more(U32.is_ne(x, 0), Later(p, t, b, n, vs, m), Later(Nat.add(p, d), t, b, n, vs, m), Stop(vs, m), s, r, e =>
            C.ran({Later(Nat.add(p, d), t, b, n, vs, m) == Some{s} : EndOf()}, Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds), s, e, ws => ds => a => c =>
              (%Equal.sym(EndOf(), Me.Code.run(b, n, 0, 0, vs, m), Some{Me.St{ws, ds}}, a) : {Me.St.then(_, us => es => Lo.Loop.run(Nat.add(p, d), t, b, n, us, es)) == Some{s} : EndOf()};
                loop(p, d, t, b, n, ws, ds, s, c))))))

def more.of(+v: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +j: Nat, +d: Nat, +n: U32, +m: Mm.Buffers, +s: Me.St, +h: {S.Shader.run(Sh.Shader{v, a, t, b, c}, j, n, m) == Some{s} : EndOf()}) -> {S.Shader.run(Sh.Shader{v, a, t, b, c}, Nat.add(j, d), n, m) == Some{s} : EndOf()}:
  +z = S.Zeros(U32.to_nat(v))
  C.ran({S.Shader.run(Sh.Shader{v, a, t, b, c}, Nat.add(j, d), n, m) == Some{s} : EndOf()}, Me.St.then(Me.Code.run(a, n, 0, 0, z, m), vs => bs => Lo.Loop.run(j, t, b, n, vs, bs)), vs => bs => Me.Code.run(c, n, 0, 0, vs, bs), s, h, us => u => +q => +r =>
    C.ran({S.Shader.run(Sh.Shader{v, a, t, b, c}, Nat.add(j, d), n, m) == Some{s} : EndOf()}, Me.Code.run(a, n, 0, 0, z, m), vs => bs => Lo.Loop.run(j, t, b, n, vs, bs), Me.St{us, u}, q, xs => y => +e => +g =>
      (%Equal.sym(EndOf(), Me.Code.run(a, n, 0, 0, z, m), Some{Me.St{xs, y}}, e) : {Me.St.then(Me.St.then(_, vs => bs => Lo.Loop.run(Nat.add(j, d), t, b, n, vs, bs)), vs => bs => Me.Code.run(c, n, 0, 0, vs, bs)) == Some{s} : EndOf()};
       %Equal.sym(EndOf(), Lo.Loop.run(Nat.add(j, d), t, b, n, xs, y), Some{Me.St{us, u}}, loop(j, d, t, b, n, xs, y, Me.St{us, u}, g)) : {Me.St.then(_, vs => bs => Me.Code.run(c, n, 0, 0, vs, bs)) == Some{s} : EndOf()};
       r)))

# LEMMA
def more(w: Sh.Shader, +j: Nat, +d: Nat, +n: U32, +m: Mm.Buffers, +s: Me.St, +h: {S.Shader.run(w, j, n, m) == Some{s} : EndOf()}) -> {S.Shader.run(w, Nat.add(j, d), n, m) == Some{s} : EndOf()}:
  match w h:
    case Sh.Shader{+v, +a, +t, +b, +c} +h:
      more.of(v, a, t, b, c, j, d, n, m, s, h)

# The turns of a dispatch
# -----------------------
#
# The host is free here: what the steps do does not depend on its later rounds, so the same holds for each choice.

def After(s: EndOf(), f: Vars() -> Mm.Buffers -> Nat) -> Nat:
  match s:
    case Some{Me.St{ws, ds}}:
      1n+f(ws)(ds)
    case None{}:
      0n

def Live(x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{+w}:
      U32.is_ne(w, 0)
    case None{}:
      False{}

# how many turns of k the machine takes
def Count(k: Nat, +vs: Vars(), +m: Mm.Buffers) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Bool.pick(Nat, Live(Me.At(U32, vs, 0, 0)), After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => Count(p, ws, ds)), 0n)

def count.le.of(s: EndOf(), +p: Nat, f: @+ws: Vars() -> @+ds: Mm.Buffers -> L.Le(Count(p, ws, ds), p)) -> L.Le(After(s, ws => ds => Count(p, ws, ds)), 1n+p):
  match s:
    case Some{Me.St{+ws, +ds}}:
      f(ws)(ds)
    case None{}:
      {==}

def pick.le(b: Bool, +a: Nat, +k: Nat, h: L.Le(a, k)) -> L.Le(Bool.pick(Nat, b, a, 0n), k):
  match b:
    case True{}:
      h
    case False{}:
      K.le.of_zero(k)

def count.le(k: Nat, +vs: Vars(), +m: Mm.Buffers) -> L.Le(Count(k, vs, m), k):
  match k:
    case 0n:
      {==}
    case 1n++p:
      pick.le(Live(Me.At(U32, vs, 0, 0)), After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => Count(p, ws, ds)), 1n+p, count.le.of(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), p, +ws => +ds => count.le(p, ws, ds)))

# a word that is not zero
def Goes.on(+x: U32, +vs: Vars(), +m: Mm.Buffers, +b: Nat, +r: M.Rest, +most: U32) -> Data:
  K.P2({M.Step.on(Some{x}, vs, m, b, r, most) == M.Turn(b, vs, m, r) : M.Cfg}, {U32.is_ne(x, 0) == True{} : Bool})

def Nul(x: U32) -> Bool:
  match x:
    case U32{w}:
      Sr.Zero(Nu.n32(), w)

def ne.if(b: Bool, +w: Word(Nu.n32()), +e: {Nul(U32{w}) == False{} : Bool}, h: {U32.is_eq(U32{w}, 0) == b : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({False{} == True{} : Bool}, (%U.u32.eq(U32{w}, 0, h) : {Nul(_) == False{} : Bool}; e))
    case False{}:
      {==}

def goes.on(+w: Word(Nu.n32()), +vs: Vars(), +m: Mm.Buffers, +b: Nat, +r: M.Rest, +most: U32, +e: {Sr.Zero(Nu.n32(), w) == False{} : Bool}) -> Goes.on(U32{w}, vs, m, b, r, most):
  (Tu.another(w, vs, m, b, r, most, e), ne.if(U32.is_eq(U32{w}, 0), w, e, {==}))

def Z() -> Sh.Code:
  Ck.Z(Ma.Machine.shader())

def Lasts(s: Me.St, +r: M.Rest, +most: U32) -> M.Cfg:
  match s:
    case Me.St{+ws, +u}:
      M.Over(Me.Code.run(Z(), 0, 0, 0, ws, u), r, most)

def Loops(+k: Nat, +vs: Vars(), +m: Mm.Buffers) -> EndOf():
  Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, m)

def Goal(+k: Nat, +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +r: M.Rest, +most: U32) -> Data:
  {M.Steps(1n+Count(k, vs, m), M.Cfg.on{vs, m, k, r}, most) == Lasts(s, r, most) : M.Cfg}

# the variables say that the loop ends
def last(+vs: Vars(), +m: Mm.Buffers, +k: Nat, +s: Me.St, +r: M.Rest, +most: U32, h: {Some{Me.St{vs, m}} == Some{s} : EndOf()}) -> {M.Over(Me.Code.run(Z(), 0, 0, 0, vs, m), r, most) == Lasts(s, r, most) : M.Cfg}:
  %K.some.inj(Me.St, Me.St{vs, m}, s, h) : {M.Over(Me.Code.run(Z(), 0, 0, 0, vs, m), r, most) == Lasts(_, r, most) : M.Cfg}
  {==}

def goal.zero(z: Bool, +w: Word(Nu.n32()), +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +r: M.Rest, +most: U32, +e: {Sr.Zero(Nu.n32(), w) == z : Bool}, +h: {Bool.pick(EndOf(), U32.is_ne(U32{w}, 0), None{}, Stop(vs, m)) == Some{s} : EndOf()}) -> {M.Step.on(Some{U32{w}}, vs, m, 0n, r, most) == Lasts(s, r, most) : M.Cfg}:
  match z:
    case True{}:
      +q = {Sr.zero.is(Nu.n32(), w, e) : {w == Word.zero(Nu.n32()) : Word(Nu.n32())}}
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), q) : {M.Step.on(Some{U32{_}}, vs, m, 0n, r, most) == Lasts(s, r, most) : M.Cfg}
      last(vs, m, 0n, s, r, most, (%q : {Bool.pick(EndOf(), U32.is_ne(U32{_}, 0), None{}, Stop(vs, m)) == Some{s} : EndOf()}; h))
    case False{}:
      none({M.Step.on(Some{U32{w}}, vs, m, 0n, r, most) == Lasts(s, r, most) : M.Cfg}, s,
        (%K.p2.snd({M.Step.on(Some{U32{w}}, vs, m, 0n, r, most) == M.Turn(0n, vs, m, r) : M.Cfg}, {U32.is_ne(U32{w}, 0) == True{} : Bool}, goes.on(w, vs, m, 0n, r, most, e)) : {Bool.pick(EndOf(), _, None{}, Stop(vs, m)) == Some{s} : EndOf()}; h))

def Next.at(+x: U32, +p: Nat, +vs: Vars(), +m: Mm.Buffers, +r: M.Rest, +most: U32) -> M.Cfg:
  M.Steps(Bool.pick(Nat, U32.is_ne(x, 0), After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => Count(p, ws, ds)), 0n), M.Step.on(Some{x}, vs, m, 1n+p, r, most), most)

def Loop.at(+x: U32, +p: Nat, +vs: Vars(), +m: Mm.Buffers) -> EndOf():
  Bool.pick(EndOf(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => Loops(p, ws, ds)), Stop(vs, m))

def goal.live(+p: Nat, +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +r: M.Rest, +most: U32, y: EndOf(), +e: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m) == y : EndOf()}, h: {Me.St.then(y, ws => ds => Loops(p, ws, ds)) == Some{s} : EndOf()}, go: @+ws: Vars() -> @+ds: Mm.Buffers -> {Loops(p, ws, ds) == Some{s} : EndOf()} -> Goal(p, ws, ds, s, r, most)) ->
  {M.Steps(After(y, ws => ds => Count(p, ws, ds)), M.On(y, p, r), most) == Lasts(s, r, most) : M.Cfg}:
  match y:
    case None{}:
      none({M.Steps(0n, M.Cfg.bad{}, most) == Lasts(s, r, most) : M.Cfg}, s, h)
    case Some{Me.St{+ws, +ds}}:
      go(ws)(ds)(h)

def goal.next(z: Bool, +w: Word(Nu.n32()), +p: Nat, +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +r: M.Rest, +most: U32, +e: {Sr.Zero(Nu.n32(), w) == z : Bool}, +h: {Loop.at(U32{w}, p, vs, m) == Some{s} : EndOf()}, go: @+ws: Vars() -> @+ds: Mm.Buffers -> {Loops(p, ws, ds) == Some{s} : EndOf()} -> Goal(p, ws, ds, s, r, most)) ->
  {Next.at(U32{w}, p, vs, m, r, most) == Lasts(s, r, most) : M.Cfg}:
  match z:
    case True{}:
      +q = {Sr.zero.is(Nu.n32(), w, e) : {w == Word.zero(Nu.n32()) : Word(Nu.n32())}}
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), q) : {Next.at(U32{_}, p, vs, m, r, most) == Lasts(s, r, most) : M.Cfg}
      last(vs, m, p, s, r, most, (%q : {Loop.at(U32{_}, p, vs, m) == Some{s} : EndOf()}; h))
    case False{}:
      +g = {goes.on(w, vs, m, 1n+p, r, most, e) : Goes.on(U32{w}, vs, m, 1n+p, r, most)}
      +g1 = {K.p2.fst({M.Step.on(Some{U32{w}}, vs, m, 1n+p, r, most) == M.Turn(1n+p, vs, m, r) : M.Cfg}, {U32.is_ne(U32{w}, 0) == True{} : Bool}, g) : {M.Step.on(Some{U32{w}}, vs, m, 1n+p, r, most) == M.Turn(1n+p, vs, m, r) : M.Cfg}}
      +g2 = {K.p2.snd({M.Step.on(Some{U32{w}}, vs, m, 1n+p, r, most) == M.Turn(1n+p, vs, m, r) : M.Cfg}, {U32.is_ne(U32{w}, 0) == True{} : Bool}, g) : {U32.is_ne(U32{w}, 0) == True{} : Bool}}
      %Equal.sym(M.Cfg, M.Step.on(Some{U32{w}}, vs, m, 1n+p, r, most), M.Turn(1n+p, vs, m, r), g1) : {M.Steps(Bool.pick(Nat, U32.is_ne(U32{w}, 0), After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => Count(p, ws, ds)), 0n), _, most) == Lasts(s, r, most) : M.Cfg}
      %Equal.sym(Bool, U32.is_ne(U32{w}, 0), True{}, g2) : {M.Steps(Bool.pick(Nat, _, After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => Count(p, ws, ds)), 0n), M.Turn(1n+p, vs, m, r), most) == Lasts(s, r, most) : M.Cfg}
      goal.live(p, vs, m, s, r, most, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), {==}, (%g2 : {Bool.pick(EndOf(), _, Me.St.then(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => Loops(p, ws, ds)), Stop(vs, m)) == Some{s} : EndOf()}; h), go)

def goal.word(x: U32, +p: Nat, +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +r: M.Rest, +most: U32, h: {Loop.at(x, p, vs, m) == Some{s} : EndOf()}, go: @+ws: Vars() -> @+ds: Mm.Buffers -> {Loops(p, ws, ds) == Some{s} : EndOf()} -> Goal(p, ws, ds, s, r, most)) ->
  {Next.at(x, p, vs, m, r, most) == Lasts(s, r, most) : M.Cfg}:
  match x h:
    case U32{+w} h0:
      goal.next(Sr.Zero(Nu.n32(), w), w, p, vs, m, s, r, most, {==}, h0, go)

def zero.word(x: U32, +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +r: M.Rest, +most: U32, h: {Bool.pick(EndOf(), U32.is_ne(x, 0), None{}, Stop(vs, m)) == Some{s} : EndOf()}) -> {M.Step.on(Some{x}, vs, m, 0n, r, most) == Lasts(s, r, most) : M.Cfg}:
  match x h:
    case U32{+w} h0:
      goal.zero(Sr.Zero(Nu.n32(), w), w, vs, m, s, r, most, {==}, h0)

# LEMMA: the steps of a loop that ends
def turns(k: Nat, +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +r: M.Rest, +most: U32, h: {Loops(k, vs, m) == Some{s} : EndOf()}) -> Goal(k, vs, m, s, r, most):
  match k h:
    case 0n h0:
      X.given(U32, Me.St, Goal(0n, vs, m, s, r, most), Me.At(U32, vs, 0, 0), x => Bool.pick(EndOf(), U32.is_ne(x, 0), None{}, Stop(vs, m)), s, h0, x => q => g =>
        (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, 0, 0), Some{x}, q) : {M.Step.on(_, vs, m, 0n, r, most) == Lasts(s, r, most) : M.Cfg}; zero.word(x, vs, m, s, r, most, g)))
    case 1n++p h0:
      X.given(U32, Me.St, Goal(1n+p, vs, m, s, r, most), Me.At(U32, vs, 0, 0), x => Loop.at(x, p, vs, m), s, h0, x => q => g =>
        (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, 0, 0), Some{x}, q) :
          {M.Steps(Bool.pick(Nat, Live(_), After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => Count(p, ws, ds)), 0n), M.Step.on(_, vs, m, 1n+p, r, most), most) == Lasts(s, r, most) : M.Cfg};
          goal.word(x, p, vs, m, s, r, most, g, +ws => +ds => e => turns(p, ws, ds, s, r, most, e))))

# The dispatch
# ------------

def Rounds() -> Data:
  List<&2, Sv.Spirv.Round>

# a next dispatch of 1 + t turns, and then ts
def Begin(+t: Nat, +ts: Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: M.Bytes(), +qs: M.Bytes()) -> M.Rest:
  M.Rest{Con{Sv.Spirv.Round{t, N.from(Nu.n16(), 0n), False{}}, ts}, gs, xs, qs}

def Served(+u: Mm.Buffers, +r: M.Rest, +most: U32) -> M.Cfg:
  M.Serve(Sv.Spirv.control(u, 0), u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), r, most)

def Long.of(s: EndOf(), +t: Nat) -> Nat:
  match s:
    case Some{Me.St{+vs, +m}}:
      Count(1n+t, vs, m)
    case None{}:
      0n

# the turns of the dispatch of m
def Long(+m: Mm.Buffers, +t: Nat) -> Nat:
  Long.of(M.Load(M.Ready(m, t)), t)

def next.is(+m: Mm.Buffers, +t: Nat, +ts: Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: M.Bytes(), +qs: M.Bytes(), +one: {Sv.Spirv.control(m, 1) == 0 : U32}) -> {M.Next(m, Begin(t, ts, gs, xs, qs)) == M.On(M.Load(M.Ready(m, t)), 1n+t, M.Rest{ts, gs, xs, qs}) : M.Cfg}:
  %Equal.sym(U32, Sv.Spirv.control(m, 1), 0, one) : {Bool.pick(M.Cfg, U32.is_eq(_, 0), M.On(M.Load(M.Ready(m, t)), 1n+t, M.Rest{ts, gs, xs, qs}), M.Cfg.bad{}) == M.On(M.Load(M.Ready(m, t)), 1n+t, M.Rest{ts, gs, xs, qs}) : M.Cfg}
  {==}

def EndsIn(+m: Mm.Buffers, +t: Nat, +ws: Vars(), +u: Mm.Buffers) -> Data:
  {S.Shader.run(Ma.Machine.shader(), 1n+t, 0, M.Ready(m, t)) == Some{Me.St{ws, u}} : EndOf()}

def on.run(s: EndOf(), +t: Nat, +r: M.Rest, +most: U32, +ws: Vars(), +u: Mm.Buffers, h: {Me.St.then(s, vs => m => Me.St.then(Loops(1n+t, vs, m), us => ds => Me.Code.run(Z(), 0, 0, 0, us, ds))) == Some{Me.St{ws, u}} : EndOf()}) -> {M.Steps(1n+Long.of(s, t), M.On(s, 1n+t, r), most) == Served(u, r, most) : M.Cfg}:
  match s h:
    case None{} h0:
      none({M.Steps(1n, M.Cfg.bad{}, most) == Served(u, r, most) : M.Cfg}, Me.St{ws, u}, h0)
    case Some{Me.St{+vs, +m}} h0:
      C.ran({M.Steps(1n+Count(1n+t, vs, m), M.Cfg.on{vs, m, 1n+t, r}, most) == Served(u, r, most) : M.Cfg}, Loops(1n+t, vs, m), us => ds => Me.Code.run(Z(), 0, 0, 0, us, ds), Me.St{ws, u}, h0, us => ds => a => b =>
        Equal.trans(M.Cfg, M.Steps(1n+Count(1n+t, vs, m), M.Cfg.on{vs, m, 1n+t, r}, most), M.Over(Me.Code.run(Z(), 0, 0, 0, us, ds), r, most), Served(u, r, most), turns(1n+t, vs, m, Me.St{us, ds}, r, most, a),
          Equal.cong(EndOf(), M.Cfg, y => M.Over(y, r, most), Me.Code.run(Z(), 0, 0, 0, us, ds), Some{Me.St{ws, u}}, b)))

def assoc.if(y: EndOf(), +k: Nat) -> {Me.St.then(Me.St.then(y, vs => u => Loops(k, vs, u)), vs => u => Me.Code.run(Z(), 0, 0, 0, vs, u)) == Me.St.then(y, us => cs => Me.St.then(Loops(k, us, cs), vs => u => Me.Code.run(Z(), 0, 0, 0, vs, u))) : EndOf()}:
  match y:
    case None{}:
      {==}
    case Some{Me.St{us, cs}}:
      {==}

def parts(+m: Mm.Buffers, +t: Nat, +ws: Vars(), +u: Mm.Buffers, h: EndsIn(m, t, ws, u)) -> {Me.St.then(M.Load(M.Ready(m, t)), vs => d => Me.St.then(Loops(1n+t, vs, d), us => ds => Me.Code.run(Z(), 0, 0, 0, us, ds))) == Some{Me.St{ws, u}} : EndOf()}:
  Equal.trans(EndOf(), Me.St.then(M.Load(M.Ready(m, t)), vs => d => Me.St.then(Loops(1n+t, vs, d), us => ds => Me.Code.run(Z(), 0, 0, 0, us, ds))), S.Shader.run(Ma.Machine.shader(), 1n+t, 0, M.Ready(m, t)), Some{Me.St{ws, u}},
    Equal.sym(EndOf(), S.Shader.run(Ma.Machine.shader(), 1n+t, 0, M.Ready(m, t)), Me.St.then(M.Load(M.Ready(m, t)), vs => d => Me.St.then(Loops(1n+t, vs, d), us => ds => Me.Code.run(Z(), 0, 0, 0, us, ds))), assoc.if(M.Load(M.Ready(m, t)), 1n+t)), h)

# LEMMA: the machine ends in the 1 + t turns of the dispatch. Then the host serves what it left, and its later rounds are all free
def once(+m: Mm.Buffers, +t: Nat, +ts: Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +ws: Vars(), +u: Mm.Buffers, +one: {Sv.Spirv.control(m, 1) == 0 : U32}, +run: EndsIn(m, t, ws, u)) ->
  {M.Steps(1n+Long(m, t), M.Next(m, Begin(t, ts, gs, xs, qs)), most) == Served(u, M.Rest{ts, gs, xs, qs}, most) : M.Cfg}:
  %Equal.sym(M.Cfg, M.Next(m, Begin(t, ts, gs, xs, qs)), M.On(M.Load(M.Ready(m, t)), 1n+t, M.Rest{ts, gs, xs, qs}), next.is(m, t, ts, gs, xs, qs, one)) : {M.Steps(1n+Long(m, t), _, most) == Served(u, M.Rest{ts, gs, xs, qs}, most) : M.Cfg}
  on.run(M.Load(M.Ready(m, t)), t, M.Rest{ts, gs, xs, qs}, most, ws, u, parts(m, t, ws, u, run))

# What was known of the whole rest holds of the rest after it
# -----------------------------------------------------------

# so many steps from the start are so many from u
def after(+j: Nat, +f: Nat, +x: M.Cfg, +y: M.Cfg, +most: U32, +e: {M.Steps(1n+j, x, most) == y : M.Cfg}) -> {M.Steps(Nat.add(1n+j, f), x, most) == M.Steps(f, y, most) : M.Cfg}:
  %e : {M.Steps(Nat.add(1n+j, f), x, most) == M.Steps(f, _, most) : M.Cfg}
  Sl.steps.add(1n+j, f, x, most)

def may(+j: Nat, +f: Nat, +x: M.Cfg, +y: M.Cfg, +most: U32, +e: {M.Steps(1n+j, x, most) == y : M.Cfg}, +h: {Hm.Steps.may(Nat.add(1n+j, f), x, most) == True{} : Bool}) -> {Hm.Steps.may(f, y, most) == True{} : Bool}:
  %e : {Hm.Steps.may(f, _, most) == True{} : Bool}
  Hm.later(1n+j, f, x, most, h)
