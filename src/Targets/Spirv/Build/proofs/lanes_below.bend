import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_beside.bend as Bs

# The walk of Beside down the stack
# =================================
#
# Below of ../../Machine/group.bend goes one frame down, and keeps the last one that it saw with the flag 2. Down says what the words of the frames are from the top one to the frame at the address stop, which is the one below the fork.
# LEMMA finds: the five steps give J.Finds of ./lanes_jumps.bend, with the deepest frame that has the flag, when at most 4 frames are above stop. Which frames have the flag is asked here (Down), not shown.


def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# a frame: its word with the flags, the halves of the pointer to the next one, and whether it has the flag 2
type Row is Data:
  Row{f: U32, l: U32, k: U32, b: Bool}

def Rows() -> Data:
  List<&2, Row>

def Spot(+cl: U32, +i: U32) -> U32:
  U32.add(U32.shrn(cl, 2n), i)

def Reads(+cl: U32, +v: Mm.Buffers, r: Row) -> Data:
  match r:
    case Row{+f, +l, +k, +b}:
      Gc.And(Gc.And({Me.Read(v, 1, Spot(cl, 1)) == Some{f} : Maybe<&2, U32>}, {U32.and(f, 2) == Bool.pick(U32, b, 2, 0) : U32}),
        Gc.And({Me.Read(v, 1, Spot(cl, 2)) == Some{l} : Maybe<&2, U32>}, Gc.And({Me.Read(v, 1, U32.add(Spot(cl, 2), 1)) == Some{k} : Maybe<&2, U32>}, {Me.Bin.eval(Sh.Bin.shr{}, k, 7) == Some{12} : Maybe<&2, U32>})))

def Down(rs: Rows(), +cl: U32, +stop: U32, +v: Mm.Buffers) -> Data:
  match rs:
    case Nil{}:
      Yes(U32.is_eq(cl, stop))
    case Con{Row{+f, +l, +k, +b}, rest}:
      Gc.And({U32.is_eq(cl, stop) == False{} : Bool}, Gc.And(Reads(cl, v, Row{f, l, k, b}), Down(rest, l, stop, v)))

# the last frame with the flag, or g when there is none
def Low(rs: Rows(), +cl: U32, +g: U32) -> U32:
  match rs:
    case Nil{}:
      g
    case Con{Row{_, +l, _, b}, rest}:
      Low(rest, l, Bool.pick(U32, b, cl, g))

def High(rs: Rows(), +ch: U32, +g: U32) -> U32:
  match rs:
    case Nil{}:
      g
    case Con{Row{_, _, +k, b}, rest}:
      High(rest, k, Bool.pick(U32, b, ch, g))

# What is known in the walk
# -------------------------

def Is(+us: Le.Sets(), +vs: Vs(), +i: U32, +x: U32) -> Data:
  {Le.Look(us, vs, i) == Some{x} : Maybe<&2, U32>}

def Ks() -> Vs():
  [G.T(), G.T2(), G.CL(), G.CH(), G.GL(), G.GH(), G.Came()]

def Fine(+us: Le.Sets()) -> Data:
  Gc.And(Yes(Le.Sets.ok(us)), Yes(Le.Sets.of(us, Ks())))

def Marks(+us: Le.Sets(), +vs: Vs(), +gl: U32, +gh: U32) -> Data:
  Gc.And(Is(us, vs, G.GL(), gl), Is(us, vs, G.GH(), gh))

# on the way: at the frame cl, ch
def Goes(+us: Le.Sets(), +vs: Vs(), +cl: U32, +ch: U32, +stop: U32, +gl: U32, +gh: U32) -> Data:
  Gc.And(Fine(us), Gc.And(Gc.And(Is(us, vs, G.T(), 1), Gc.And(Is(us, vs, G.CL(), cl), Gc.And(Is(us, vs, G.CH(), ch), Is(us, vs, G.Stop(), stop)))), Marks(us, vs, gl, gh)))

# at its end
def Done(+us: Le.Sets(), +vs: Vs(), +gl: U32, +gh: U32) -> Data:
  Gc.And(Fine(us), Gc.And(Gc.And(Is(us, vs, G.T(), 0), Is(us, vs, G.Came(), 1)), Marks(us, vs, gl, gh)))

def Runs(+c: Sh.Code, +us: Le.Sets(), +ws: Le.Sets(), +vs: Vs(), +v: Mm.Buffers) -> Data:
  {Me.Code.run(c, 0, 0, 0, Le.Puts(us, vs), v) == Some{Me.St{Le.Puts(ws, vs), v}} : R.End()}

def more(+i: U32, +us: Le.Sets(), o: Yes(Le.Ok(i)), h: Yes(Le.Sets.ok(us))) -> Yes(Bool.and(Le.Ok(i), Le.Sets.ok(us))):
  K.and.i(Le.Ok(i), Le.Sets.ok(us), o, h)

# One step
# --------

def Flag() -> Sh.Exp:
  Ma.And(G.Flags(G.V(G.CL())), G.K(2))

def Keeps() -> Sh.Code:
  Ma.Let(G.GL(), G.V(G.CL()), Ma.Let(G.GH(), G.V(G.CH()), Ma.End()))

def Next() -> Sh.Code:
  Ma.Let(G.T2(), Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(2)), Ma.Let(G.CL(), Sh.Exp.at{1, G.V(G.T2())}, Ma.Let(G.CH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, Ma.Let(G.T(), G.IsFrame(G.V(G.CH())), Ma.End()))))

def Stops() -> Sh.Code:
  Ma.Let(G.T(), G.K(0), Ma.Let(G.Came(), G.K(1), Ma.End()))

def Passes() -> Sh.Code:
  G.Seq(G.When(Flag(), Keeps()), Next())

def At() -> Sh.Exp:
  Ma.Eq(G.V(G.CL()), G.V(G.Stop()))

def below() -> {G.Below() == G.When(G.V(G.T()), Sh.Code.if{At(), Stops(), Passes(), Ma.End()}) : Sh.Code}:
  {==}

def place(+us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +cl: U32, +i: U32, h: Is(us, vs, G.CL(), cl)) -> T.Ev(Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(i)), us, vs, Nil{}, v, Spot(cl, i)):
  T.ev.op(Sh.Bin.add{}, Ma.Shr(G.V(G.CL()), 2), G.K(i), us, vs, Nil{}, v, U32.shrn(cl, 2n), i, Spot(cl, i),
    T.ev.op(Sh.Bin.shr{}, G.V(G.CL()), G.K(2), us, vs, Nil{}, v, cl, 2, U32.shrn(cl, 2n), h, {==}, T.shr(cl)), {==}, {==})

def flag(+us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +cl: U32, +f: U32, +x: U32, h: Is(us, vs, G.CL(), cl), r: {Me.Read(v, 1, Spot(cl, 1)) == Some{f} : Maybe<&2, U32>}, e: {U32.and(f, 2) == x : U32}) -> T.Ev(Flag(), us, vs, Nil{}, v, x):
  T.ev.op(Sh.Bin.and{}, G.Flags(G.V(G.CL())), G.K(2), us, vs, Nil{}, v, f, 2, x, T.ev.at(1, Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(1)), us, vs, Nil{}, v, Spot(cl, 1), f, place(us, vs, v, cl, 1, h), r), {==}, Equal.cong(U32, Maybe<&2, U32>, y => Some{y}, U32.and(f, 2), x, e))

def Nexts(+us: Le.Sets(), +cl: U32, +l: U32, +k: U32) -> Le.Sets():
  Con{Le.Known{G.T(), 1}, Con{Le.Known{G.CH(), k}, Con{Le.Known{G.CL(), l}, Con{Le.Known{G.T2(), Spot(cl, 2)}, us}}}}

def next(+us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +cl: U32, +l: U32, +k: U32, +r: Le.Room(vs), +g: Yes(Le.Sets.ok(us)), h: Is(us, vs, G.CL(), cl), rl: {Me.Read(v, 1, Spot(cl, 2)) == Some{l} : Maybe<&2, U32>},
  rk: {Me.Read(v, 1, U32.add(Spot(cl, 2), 1)) == Some{k} : Maybe<&2, U32>}, hk: {Me.Bin.eval(Sh.Bin.shr{}, k, 7) == Some{12} : Maybe<&2, U32>}) -> Runs(Next(), us, Nexts(us, cl, l, k), vs, v):
  +u1 = {Con{Le.Known{G.T2(), Spot(cl, 2)}, us} : Le.Sets()}
  +u2 = {Con{Le.Known{G.CL(), l}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.CH(), k}, u2} : Le.Sets()}
  +e = {Some{Me.St{Le.Puts(Nexts(us, cl, l, k), vs), v}} : R.End()}
  +g1 = {more(G.T2(), us, {==}, g) : Yes(Le.Sets.ok(u1))}
  +g2 = {more(G.CL(), u1, {==}, g1) : Yes(Le.Sets.ok(u2))}
  +g3 = {more(G.CH(), u2, {==}, g2) : Yes(Le.Sets.ok(u3))}
  T.go.set(G.T2(), Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(2)), Ma.Let(G.CL(), Sh.Exp.at{1, G.V(G.T2())}, Ma.Let(G.CH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, Ma.Let(G.T(), G.IsFrame(G.V(G.CH())), Ma.End()))), us, vs, Nil{}, v, Spot(cl, 2), e, r, g, Unit{}, place(us, vs, v, cl, 2, h),
    T.go.set(G.CL(), Sh.Exp.at{1, G.V(G.T2())}, Ma.Let(G.CH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, Ma.Let(G.T(), G.IsFrame(G.V(G.CH())), Ma.End())), u1, vs, Nil{}, v, l, e, r, g1, Unit{}, T.ev.at(1, G.V(G.T2()), u1, vs, Nil{}, v, Spot(cl, 2), l, {==}, rl),
      T.go.set(G.CH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, Ma.Let(G.T(), G.IsFrame(G.V(G.CH())), Ma.End()), u2, vs, Nil{}, v, k, e, r, g2, Unit{}, T.ev.at(1, Ma.Add(G.V(G.T2()), G.K(1)), u2, vs, Nil{}, v, U32.add(Spot(cl, 2), 1), k, {==}, rk),
        T.go.set(G.T(), G.IsFrame(G.V(G.CH())), Ma.End(), u3, vs, Nil{}, v, 1, e, r, g3, Unit{}, T.ev.op(Sh.Bin.eq{}, Ma.Shr(G.V(G.CH()), 7), G.K(12), u3, vs, Nil{}, v, 12, 12, 1, T.ev.op(Sh.Bin.shr{}, G.V(G.CH()), G.K(7), u3, vs, Nil{}, v, k, 7, 12, {==}, {==}, hk), {==}, {==}), {==}))))

# the sets behind the question of the flag
def Kept(b: Bool, +us: Le.Sets(), +cl: U32, +ch: U32) -> Le.Sets():
  match b:
    case True{}:
      Con{Le.Known{G.GH(), ch}, Con{Le.Known{G.GL(), cl}, us}}
    case False{}:
      us

def keeps(b: Bool, +us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +cl: U32, +ch: U32, +f: U32, +r: Le.Room(vs), +g: Yes(Le.Sets.ok(us)), +h: Is(us, vs, G.CL(), cl), +hh: Is(us, vs, G.CH(), ch), rf: {Me.Read(v, 1, Spot(cl, 1)) == Some{f} : Maybe<&2, U32>}, e: {U32.and(f, 2) == Bool.pick(U32, b, 2, 0) : U32}) ->
  Runs(G.When(Flag(), Keeps()), us, Kept(b, us, cl, ch), vs, v):
  match b:
    case True{}:
      +u1 = {Con{Le.Known{G.GL(), cl}, us} : Le.Sets()}
      +z = {Some{Me.St{Le.Puts(Kept(True{}, us, cl, ch), vs), v}} : R.End()}
      T.go.yes(Flag(), Keeps(), us, vs, Nil{}, v, 2, z, r, g, Unit{}, flag(us, vs, v, cl, f, 2, h, rf, e), {==},
        T.go.set(G.GL(), G.V(G.CL()), Ma.Let(G.GH(), G.V(G.CH()), Ma.End()), us, vs, Nil{}, v, cl, z, r, g, Unit{}, h, T.go.set(G.GH(), G.V(G.CH()), Ma.End(), u1, vs, Nil{}, v, ch, z, r, more(G.GL(), us, {==}, g), Unit{}, hh, {==})))
    case False{}:
      T.go.no(Flag(), Keeps(), us, vs, Nil{}, v, 0, r, g, Unit{}, flag(us, vs, v, cl, f, 0, h, rf, e), {==})

def at.stop(+us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +cl: U32, +stop: U32, +b: Bool, h: Is(us, vs, G.CL(), cl), s: Is(us, vs, G.Stop(), stop), e: {U32.is_eq(cl, stop) == b : Bool}) -> T.Ev(At(), us, vs, Nil{}, v, Me.Bit(b)):
  T.ev.op(Sh.Bin.eq{}, G.V(G.CL()), G.V(G.Stop()), us, vs, Nil{}, v, cl, stop, Me.Bit(b), h, s, Equal.cong(Bool, Maybe<&2, U32>, y => Some{Me.Bit(y)}, U32.is_eq(cl, stop), b, e))

# the walk has come
def Stopped(+us: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.Came(), 1}, Con{Le.Known{G.T(), 0}, us}}

def stops(+us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +cl: U32, +ch: U32, +stop: U32, +gl: U32, +gh: U32, +r: Le.Room(vs), h: Goes(us, vs, cl, ch, stop, gl, gh), e: Yes(U32.is_eq(cl, stop))) -> Gc.And(Runs(G.Below(), us, Stopped(us), vs, v), Done(Stopped(us), vs, gl, gh)):
  ((+g, +o), ((+ht, (+hl, (_, +hs))), (+m1, +m2))) = h
  +z = {Some{Me.St{Le.Puts(Stopped(us), vs), v}} : R.End()}
  (T.go.yes(G.V(G.T()), Sh.Code.if{At(), Stops(), Passes(), Ma.End()}, us, vs, Nil{}, v, 1, z, r, g, Unit{}, ht, {==},
    Bs.if.yes(At(), Stops(), Passes(), us, vs, Nil{}, v, 1, z, r, g, Unit{}, at.stop(us, vs, v, cl, stop, True{}, hl, hs, e), {==}, {==})), ((g, o), (({==}, {==}), (m1, m2))))

# one frame down
def Passed(+b: Bool, +us: Le.Sets(), +cl: U32, +ch: U32, +l: U32, +k: U32) -> Le.Sets():
  Nexts(Kept(b, us, cl, ch), cl, l, k)

def passed.fine(b: Bool, +us: Le.Sets(), +vs: Vs(), +cl: U32, +ch: U32, +stop: U32, +gl: U32, +gh: U32, +l: U32, +k: U32, h: Goes(us, vs, cl, ch, stop, gl, gh)) -> Goes(Passed(b, us, cl, ch, l, k), vs, l, k, stop, Bool.pick(U32, b, cl, gl), Bool.pick(U32, b, ch, gh)):
  match b:
    case True{}:
      ((g, o), ((_, (_, (_, hs))), _)) = h
      ((g, o), (({==}, ({==}, ({==}, hs))), ({==}, {==})))
    case False{}:
      ((g, o), ((_, (_, (_, hs))), (m1, m2))) = h
      ((g, o), (({==}, ({==}, ({==}, hs))), (m1, m2)))

def kept.ok(b: Bool, +us: Le.Sets(), +cl: U32, +ch: U32, g: Yes(Le.Sets.ok(us))) -> Yes(Le.Sets.ok(Kept(b, us, cl, ch))):
  match b:
    case True{}:
      g
    case False{}:
      g

def kept.at(b: Bool, +us: Le.Sets(), +vs: Vs(), +cl: U32, +ch: U32, h: Is(us, vs, G.CL(), cl)) -> Is(Kept(b, us, cl, ch), vs, G.CL(), cl):
  match b:
    case True{}:
      h
    case False{}:
      h

def passes(+b: Bool, +us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +cl: U32, +ch: U32, +stop: U32, +gl: U32, +gh: U32, +f: U32, +l: U32, +k: U32, +r: Le.Room(vs), h: Goes(us, vs, cl, ch, stop, gl, gh), e: {U32.is_eq(cl, stop) == False{} : Bool}, w: Reads(cl, v, Row{f, l, k, b})) -> Runs(G.Below(), us, Passed(b, us, cl, ch, l, k), vs, v):
  ((+g, +o), ((+ht, (+hl, (+hh, +hs))), _)) = h
  ((+rf, +ef), (+rl, (+rk, +hk))) = w
  +u1 = {Kept(b, us, cl, ch) : Le.Sets()}
  +z = {Some{Me.St{Le.Puts(Passed(b, us, cl, ch, l, k), vs), v}} : R.End()}
  T.go.yes(G.V(G.T()), Sh.Code.if{At(), Stops(), Passes(), Ma.End()}, us, vs, Nil{}, v, 1, z, r, g, Unit{}, ht, {==},
    Bs.if.no(At(), Stops(), Passes(), us, vs, Nil{}, v, 0, z, r, g, Unit{}, at.stop(us, vs, v, cl, stop, False{}, hl, hs, e), {==},
      Equal.trans(R.End(), Me.Code.run(Passes(), 0, 0, 0, Le.Puts(us, vs), v), Me.Code.run(Next(), 0, 0, 0, Le.Puts(u1, vs), v), z,
        Le.seq(G.When(Flag(), Keeps()), Next(), 0, Le.Puts(us, vs), v, Le.Puts(u1, vs), v, keeps(b, us, vs, v, cl, ch, f, r, g, hl, hh, rf, ef)),
        next(u1, vs, v, cl, l, k, r, kept.ok(b, us, cl, ch, g), kept.at(b, us, vs, cl, ch, hl), rl, rk, hk))))

# All steps
# ---------

def then(+a: Sh.Code, +d: Sh.Code, +us: Le.Sets(), +ms: Le.Sets(), +ws: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, h: Runs(a, us, ms, vs, v), g: Runs(d, ms, ws, vs, v)) -> Runs(G.Seq(a, d), us, ws, vs, v):
  Equal.trans(R.End(), Me.Code.run(G.Seq(a, d), 0, 0, 0, Le.Puts(us, vs), v), Me.Code.run(d, 0, 0, 0, Le.Puts(ms, vs), v), Some{Me.St{Le.Puts(ws, vs), v}}, Le.seq(a, d, 0, Le.Puts(us, vs), v, Le.Puts(ms, vs), v, h), g)

def rest.one(+us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +r: Le.Room(vs), +g: Yes(Le.Sets.ok(us)), h: Is(us, vs, G.T(), 0)) -> Runs(G.Below(), us, us, vs, v):
  T.go.no(G.V(G.T()), Sh.Code.if{At(), Stops(), Passes(), Ma.End()}, us, vs, Nil{}, v, 0, r, g, Unit{}, h, {==})

# the steps that are left do nothing
def rest(n: Nat, +us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +r: Le.Room(vs), +g: Yes(Le.Sets.ok(us)), +h: Is(us, vs, G.T(), 0)) -> Runs(Bs.Falls(n), us, us, vs, v):
  match n:
    case 0n:
      rest.one(us, vs, v, r, g, h)
    case 1n+(+p):
      then(G.Below(), Bs.Falls(p), us, us, us, vs, v, rest.one(us, vs, v, r, g, h), rest(p, us, vs, v, r, g, h))

def Ends(+n: Nat, +us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +gl: U32, +gh: U32) -> Data:
  Hp.Ex(Le.Sets(), ws => Gc.And(Runs(Bs.Falls(n), us, ws, vs, v), Done(ws, vs, gl, gh)))

def last(n: Nat, +us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +gl: U32, +gh: U32, +r: Le.Room(vs), h: Gc.And(Runs(G.Below(), us, Stopped(us), vs, v), Done(Stopped(us), vs, gl, gh))) -> Ends(n, us, vs, v, gl, gh):
  match n:
    case 0n:
      (a, d) = h
      (Stopped(us), (a, d))
    case 1n+(+p):
      (a, +d) = h
      ((+g, _), _) = d
      (Stopped(us), (then(G.Below(), Bs.Falls(p), us, Stopped(us), Stopped(us), vs, v, a, rest(p, Stopped(us), vs, v, r, g, {==})), d))

def up(+p: Nat, +us: Le.Sets(), +ms: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +gl: U32, +gh: U32, a: Runs(G.Below(), us, ms, vs, v), h: Ends(p, ms, vs, v, gl, gh)) -> Ends(1n+p, us, vs, v, gl, gh):
  (+ws, (b, d)) = h
  (ws, (then(G.Below(), Bs.Falls(p), us, ms, ws, vs, v, a, b), d))

# LEMMA: n + 1 steps are enough for n frames
def walk(rs: Rows(), n: Nat, +us: Le.Sets(), +vs: Vs(), +v: Mm.Buffers, +cl: U32, +ch: U32, +stop: U32, +gl: U32, +gh: U32, +r: Le.Room(vs), +le: Gc.Le(List.length(&2, Row, rs), n), +h: Goes(us, vs, cl, ch, stop, gl, gh), d: Down(rs, cl, stop, v)) -> Ends(n, us, vs, v, Low(rs, cl, gl), High(rs, ch, gh)):
  match rs n:
    case Nil{} +m:
      last(m, us, vs, v, gl, gh, r, stops(us, vs, v, cl, ch, stop, gl, gh, r, h, d))
    case Con{Row{+f, +l, +k, +b}, +rest} 0n:
      K.ff(Ends(0n, us, vs, v, Low(Con{Row{f, l, k, b}, rest}, cl, gl), High(Con{Row{f, l, k, b}, rest}, ch, gh)), le)
    case Con{Row{+f, +l, +k, +b}, +rest} 1n+(+p):
      (e, (w, d2)) = d
      up(p, us, Passed(b, us, cl, ch, l, k), vs, v, Low(rest, l, Bool.pick(U32, b, cl, gl)), High(rest, k, Bool.pick(U32, b, ch, gh)), passes(b, us, vs, v, cl, ch, stop, gl, gh, f, l, k, r, h, e, w),
        walk(rest, p, Passed(b, us, cl, ch, l, k), vs, v, l, k, stop, Bool.pick(U32, b, cl, gl), Bool.pick(U32, b, ch, gh), r, le, passed.fine(b, us, vs, cl, ch, stop, gl, gh, l, k, h), d2))

# The start of Beside
# -------------------

def found(+ws: Le.Sets(), +xs: Vs(), +i: U32, +x: U32, +r: Le.Room(xs), +g: Yes(Le.Sets.ok(ws)), h: Is(ws, xs, i, x)) -> S.Vars.has(Le.Puts(ws, xs), i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Le.Puts(ws, xs), i, 0), Le.Look(ws, xs, i), Some{x}, Le.look(ws, xs, i, r, g), h)

def finds.of(+rs: Rows(), +xs: Vs(), +v: Mm.Buffers, +l: U32, +h: U32, +r: Le.Room(xs), nz: {U32.is_eq(Low(rs, l, 0), 0) == False{} : Bool}, e: Ends(4n, Nil{}, xs, v, Low(rs, l, 0), High(rs, h, 0))) -> J.Finds(v, xs, Low(rs, l, 0), High(rs, h, 0)):
  (+ws, (a, ((+g, +o), ((_, c), (m1, m2))))) = e
  (Le.Puts(ws, xs), (a, (found(ws, xs, G.Came(), 1, r, g, c), (found(ws, xs, G.GL(), Low(rs, l, 0), r, g, m1), (found(ws, xs, G.GH(), High(rs, h, 0), r, g, m2), (nz, (ws, ({==}, (g, o)))))))))

# LEMMA
def finds(+rs: Rows(), +xs: Vs(), +v: Mm.Buffers, +l: U32, +h: U32, +stop: U32, +r: Le.Room(xs), +le: Gc.Le(List.length(&2, Row, rs), 4n), +t: S.Vars.has(xs, G.T(), 1), +vl: S.Vars.has(xs, G.CL(), l), +vh: S.Vars.has(xs, G.CH(), h), +vs: S.Vars.has(xs, G.Stop(), stop), +vg: S.Vars.has(xs, G.GL(), 0), +vk: S.Vars.has(xs, G.GH(), 0),
  d: Down(rs, l, stop, v), nz: {U32.is_eq(Low(rs, l, 0), 0) == False{} : Bool}) -> J.Finds(v, xs, Low(rs, l, 0), High(rs, h, 0)):
  finds.of(rs, xs, v, l, h, r, nz, walk(rs, 4n, Nil{}, xs, v, l, h, stop, 0, 0, r, le, (({==}, {==}), ((t, (vl, (vh, vs))), (vg, vk))), d))
