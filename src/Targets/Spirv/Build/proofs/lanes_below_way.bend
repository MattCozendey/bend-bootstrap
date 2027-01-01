import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../group.bend as Gb
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_beside.bend as Bs
import ./lanes_stack.bend as Sa
import ./lanes_walk.bend as Wk
import ./lanes_marks.bend as Mk
import ./lanes_below.bend as Be
import ./lanes_below_chain.bend as Bc

# Where the walk of Beside ends
# =============================
#
# LEMMA decide: from the top of a chain (./lanes_below_chain.bend) the five steps of Below come to the frame at the address stop, and Way says through which frames, or Came stays 0. LEMMA low: when the flag 2 is on the frames that the
# block ws marks (Flagged, asked here), the frame that the walk keeps is the one of Walk.last of ./lanes_walk.bend.


def Env.buffer(e: Bc.Env) -> Mm.Buffers:
  match e:
    case Bc.Env{_, _, _, _, _, _, v}:
      v

def On.top(as: S.Frames(), +bs: S.Frames()) -> S.Frames():
  List.append(&2, Fl.Frame, as, bs)

# the frames tops, down to the address stop, and the chain of the frames below from there on. rs: what the buffer has for tops
def Way(tops: S.Frames(), rs: Be.Rows(), +below: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32) -> Data:
  match tops rs:
    case Nil{} Nil{}:
      Gc.And(Be.Yes(U32.is_eq(l, stop)), Bc.Chain(below, e, w, l, h))
    case Con{+g, +more} Con{Be.Row{+f, +l1, +k1, +b}, +rest}:
      Gc.And(Gc.And({U32.is_eq(l, stop) == False{} : Bool}, Gc.And(Hp.Ex(U32, lo => Bc.Is(e, Bc.Head(g), lo, f)), Be.Reads(l, Env.buffer(e), Be.Row{f, l1, k1, b}))),
        Gc.And(Gc.And(Bc.Held(e, Con{g, On.top(more, below)}, w), Bc.Is(e, w, l, h)), Hp.Ex(Nat, a => Way(more, rest, below, e, Bc.Word.of(e, 1n+a), l1, k1, stop))))
    case _ _:
      Empty

def Hit(+n: Nat, +fs: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32) -> Data:
  Hp.Ex(S.Frames(), tops => Hp.Ex(Be.Rows(), rs => Hp.Ex(S.Frames(), below => Gc.And({fs == On.top(tops, below) : S.Frames()}, Gc.And(Gc.Le(List.length(&2, Be.Row, rs), n), Way(tops, rs, below, e, w, l, h, stop))))))

# LEMMA
def down(tops: S.Frames(), rs: Be.Rows(), +below: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, y: Way(tops, rs, below, e, w, l, h, stop)) -> Be.Down(rs, l, stop, Env.buffer(e)):
  match tops rs y:
    case Nil{} Nil{} Tuple{q, _}:
      q
    case Con{+g, +more} Con{Be.Row{+f, +l1, +k1, +b}, +rest} Tuple{Tuple{no, Tuple{_, rd}}, Tuple{_, Tuple{+a, z}}}:
      (no, (rd, down(more, rest, below, e, Bc.Word.of(e, 1n+a), l1, k1, stop, z)))
    case Nil{} Con{_, _} z:
      Empty.absurd(Be.Down(rs, l, stop, Env.buffer(e)), z)
    case Con{_, _} Nil{} z:
      Empty.absurd(Be.Down(rs, l, stop, Env.buffer(e)), z)

# The frame that the walk keeps
# -----------------------------

# the flags are the marks of ws
def Flagged(tops: S.Frames(), rs: Be.Rows(), +ws: List<&2, Nc.Rejoin>) -> Data:
  match tops rs:
    case Con{+g, more} Con{Be.Row{_, _, _, b}, rest}:
      Gc.And({b == Gb.Rejoins.has(ws, Wk.Frame.fn(g)) : Bool}, Flagged(more, rest, ws))
    case _ _:
      Unit

# the word l, h points to the frames gs
def Points(+gs: S.Frames(), +e: Bc.Env, +l: U32, +h: U32) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And(Bc.Is(e, w, l, h), Bc.Held(e, gs, w)))

# what is kept: m is the last marked frame of tops, or gl, gh as before
def Kept(m: Maybe<&2, S.Frames()>, +below: S.Frames(), +e: Bc.Env, +l: U32, +h: U32, +gl: U32, +gh: U32) -> Data:
  match m:
    case Some{+gs}:
      Points(On.top(gs, below), e, l, h)
    case None{}:
      Gc.And({l == gl : U32}, {h == gh : U32})

def kept.up(m: Maybe<&2, S.Frames()>, b: Bool, +g: Fl.Frame, +more: S.Frames(), +below: S.Frames(), +e: Bc.Env, +l: U32, +h: U32, +gl: U32, +gh: U32, +x: U32, +y: U32, p: Points(Con{g, On.top(more, below)}, e, l, h), k: Kept(m, below, e, x, y, Bool.pick(U32, b, l, gl), Bool.pick(U32, b, h, gh))) ->
  Kept(Wk.last.or(m, b, Con{g, more}), below, e, x, y, gl, gh):
  match m b k:
    case Some{+gs} _ k0:
      k0
    case None{} True{} Tuple{ex, ey}:
      %Equal.sym(U32, x, l, ex) : Points(Con{g, On.top(more, below)}, e, _, y)
      %Equal.sym(U32, y, h, ey) : Points(Con{g, On.top(more, below)}, e, l, _)
      p
    case None{} False{} k0:
      k0

# LEMMA
def low(tops: S.Frames(), rs: Be.Rows(), +below: S.Frames(), +ws: List<&2, Nc.Rejoin>, +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +gl: U32, +gh: U32, y: Way(tops, rs, below, e, w, l, h, stop), q: Flagged(tops, rs, ws)) -> Kept(Wk.Walk.last(tops, ws), below, e, Be.Low(rs, l, gl), Be.High(rs, h, gh), gl, gh):
  match tops rs y q:
    case Nil{} Nil{} _ _:
      ({==}, {==})
    case Con{+g, +more} Con{Be.Row{+f, +l1, +k1, +b}, +rest} Tuple{_, Tuple{Tuple{hd, ii}, Tuple{+a, z}}} Tuple{+eb, qs}:
      (%eb : Kept(Wk.last.or(Wk.Walk.last(more, ws), _, Con{g, more}), below, e, Be.Low(rest, l1, Bool.pick(U32, b, l, gl)), Be.High(rest, k1, Bool.pick(U32, b, h, gh)), gl, gh);
        kept.up(Wk.Walk.last(more, ws), b, g, more, below, e, l, h, gl, gh, Be.Low(rest, l1, Bool.pick(U32, b, l, gl)), Be.High(rest, k1, Bool.pick(U32, b, h, gh)), (w, (ii, hd)),
          low(more, rest, below, ws, e, Bc.Word.of(e, 1n+a), l1, k1, stop, Bool.pick(U32, b, l, gl), Bool.pick(U32, b, h, gh), z, qs)))
    case Nil{} Con{_, _} z _:
      Empty.absurd(Kept(Wk.Walk.last(tops, ws), below, e, Be.Low(rs, l, gl), Be.High(rs, h, gh), gl, gh), z)
    case Con{_, _} Nil{} z _:
      Empty.absurd(Kept(Wk.Walk.last(tops, ws), below, e, Be.Low(rs, l, gl), Be.High(rs, h, gh), gl, gh), z)

# The walk comes, or not
# ----------------------

def bit(x: U32) -> Hp.Ex(Bool, b => {U32.and(x, 2) == Bool.pick(U32, b, 2, 0) : U32}):
  match x:
    case U32{WCon{+a, WCon{+b, +w}}}:
      (b, Mk.ask.two(a, b, w))

# the words of the bottom frame: no frame is below it
def Bottom(+v: Mm.Buffers) -> Data:
  Hp.Ex(U32, f => Hp.Ex(U32, l => Hp.Ex(U32, k => Gc.And({Me.Read(v, 1, Be.Spot(16, 1)) == Some{f} : Maybe<&2, U32>}, Gc.And({Me.Read(v, 1, Be.Spot(16, 2)) == Some{l} : Maybe<&2, U32>}, Gc.And({Me.Read(v, 1, U32.add(Be.Spot(16, 2), 1)) == Some{k} : Maybe<&2, U32>},
    Hp.Ex(U32, y => Gc.And({Me.Bin.eval(Sh.Bin.shr{}, k, 7) == Some{y} : Maybe<&2, U32>}, {U32.is_eq(y, 12) == False{} : Bool}))))))))

# the walk has not come
def Miss(+n: Nat, +us: Le.Sets(), +vs: Be.Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Le.Sets(), ws => Gc.And(Be.Runs(Bs.Falls(n), us, ws, vs, v), Gc.And(Be.Yes(Le.Sets.ok(ws)), Be.Is(ws, vs, G.Came(), 0))))

def miss.up(+p: Nat, +us: Le.Sets(), +ms: Le.Sets(), +vs: Be.Vs(), +v: Mm.Buffers, a: Be.Runs(G.Below(), us, ms, vs, v), h: Miss(p, ms, vs, v)) -> Miss(1n+p, us, vs, v):
  (+ws, (b, d)) = h
  (ws, (Be.then(G.Below(), Bs.Falls(p), us, ms, ws, vs, v, a, b), d))

def came(b: Bool, +us: Le.Sets(), +vs: Be.Vs(), +cl: U32, +ch: U32, +l: U32, +k: U32, h: Be.Is(us, vs, G.Came(), 0)) -> Be.Is(Be.Passed(b, us, cl, ch, l, k), vs, G.Came(), 0):
  match b:
    case True{}:
      h
    case False{}:
      h

# one step that ends the walk below the last frame
def Lasts(+us: Le.Sets(), +cl: U32, +l: U32, +k: U32) -> Le.Sets():
  Con{Le.Known{G.T(), 0}, Con{Le.Known{G.CH(), k}, Con{Le.Known{G.CL(), l}, Con{Le.Known{G.T2(), Be.Spot(cl, 2)}, us}}}}

def lasts(+us: Le.Sets(), +vs: Be.Vs(), +v: Mm.Buffers, +cl: U32, +l: U32, +k: U32, +y: U32, +r: Le.Room(vs), +g: Be.Yes(Le.Sets.ok(us)), h: Be.Is(us, vs, G.CL(), cl), rl: {Me.Read(v, 1, Be.Spot(cl, 2)) == Some{l} : Maybe<&2, U32>},
  rk: {Me.Read(v, 1, U32.add(Be.Spot(cl, 2), 1)) == Some{k} : Maybe<&2, U32>}, hk: {Me.Bin.eval(Sh.Bin.shr{}, k, 7) == Some{y} : Maybe<&2, U32>}, ny: {U32.is_eq(y, 12) == False{} : Bool}) -> Be.Runs(Be.Next(), us, Lasts(us, cl, l, k), vs, v):
  +u1 = {Con{Le.Known{G.T2(), Be.Spot(cl, 2)}, us} : Le.Sets()}
  +u2 = {Con{Le.Known{G.CL(), l}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.CH(), k}, u2} : Le.Sets()}
  +e = {Some{Me.St{Le.Puts(Lasts(us, cl, l, k), vs), v}} : R.End()}
  +g1 = {Be.more(G.T2(), us, {==}, g) : Be.Yes(Le.Sets.ok(u1))}
  +g2 = {Be.more(G.CL(), u1, {==}, g1) : Be.Yes(Le.Sets.ok(u2))}
  +g3 = {Be.more(G.CH(), u2, {==}, g2) : Be.Yes(Le.Sets.ok(u3))}
  T.go.set(G.T2(), Ma.Add(Ma.Shr(G.V(G.CL()), 2), G.K(2)), Ma.Let(G.CL(), Sh.Exp.at{1, G.V(G.T2())}, Ma.Let(G.CH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, Ma.Let(G.T(), G.IsFrame(G.V(G.CH())), Ma.End()))), us, vs, Nil{}, v, Be.Spot(cl, 2), e, r, g, Unit{}, Be.place(us, vs, v, cl, 2, h),
    T.go.set(G.CL(), Sh.Exp.at{1, G.V(G.T2())}, Ma.Let(G.CH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, Ma.Let(G.T(), G.IsFrame(G.V(G.CH())), Ma.End())), u1, vs, Nil{}, v, l, e, r, g1, Unit{}, T.ev.at(1, G.V(G.T2()), u1, vs, Nil{}, v, Be.Spot(cl, 2), l, {==}, rl),
      T.go.set(G.CH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, Ma.Let(G.T(), G.IsFrame(G.V(G.CH())), Ma.End()), u2, vs, Nil{}, v, k, e, r, g2, Unit{}, T.ev.at(1, Ma.Add(G.V(G.T2()), G.K(1)), u2, vs, Nil{}, v, U32.add(Be.Spot(cl, 2), 1), k, {==}, rk),
        T.go.set(G.T(), G.IsFrame(G.V(G.CH())), Ma.End(), u3, vs, Nil{}, v, 0, e, r, g3, Unit{}, T.ev.op(Sh.Bin.eq{}, Ma.Shr(G.V(G.CH()), 7), G.K(12), u3, vs, Nil{}, v, y, 12, 0, T.ev.op(Sh.Bin.shr{}, G.V(G.CH()), G.K(7), u3, vs, Nil{}, v, k, 7, y, {==}, {==}, hk), {==}, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Me.Bit(z)}, U32.is_eq(y, 12), False{}, ny)), {==}))))

def miss.now(n: Nat, +us: Le.Sets(), +ms: Le.Sets(), +vs: Be.Vs(), +v: Mm.Buffers, +r: Le.Room(vs), +g: Be.Yes(Le.Sets.ok(ms)), +t: Be.Is(ms, vs, G.T(), 0), c: Be.Is(ms, vs, G.Came(), 0), a: Be.Runs(G.Below(), us, ms, vs, v)) -> Miss(n, us, vs, v):
  match n:
    case 0n:
      (ms, (a, (g, c)))
    case 1n+(+p):
      (ms, (Be.then(G.Below(), Bs.Falls(p), us, ms, ms, vs, v, a, Be.rest(p, ms, vs, v, r, g, t)), (g, c)))

def came.kept(b: Bool, +us: Le.Sets(), +vs: Be.Vs(), +cl: U32, +ch: U32, h: Be.Is(us, vs, G.Came(), 0)) -> Be.Is(Be.Kept(b, us, cl, ch), vs, G.Came(), 0):
  match b:
    case True{}:
      h
    case False{}:
      h

# the bottom frame, which is not at stop
def bottom(+n: Nat, +b: Bool, +us: Le.Sets(), +vs: Be.Vs(), +v: Mm.Buffers, +cl: U32, +ch: U32, +stop: U32, +gl: U32, +gh: U32, +f: U32, +l: U32, +k: U32, +y: U32, +r: Le.Room(vs), h: Be.Goes(us, vs, cl, ch, stop, gl, gh), c: Be.Is(us, vs, G.Came(), 0), e: {U32.is_eq(cl, stop) == False{} : Bool}, +rf: {Me.Read(v, 1, Be.Spot(cl, 1)) == Some{f} : Maybe<&2, U32>}, +ef: {U32.and(f, 2) == Bool.pick(U32, b, 2, 0) : U32},
  +rl: {Me.Read(v, 1, Be.Spot(cl, 2)) == Some{l} : Maybe<&2, U32>}, +rk: {Me.Read(v, 1, U32.add(Be.Spot(cl, 2), 1)) == Some{k} : Maybe<&2, U32>}, +hk: {Me.Bin.eval(Sh.Bin.shr{}, k, 7) == Some{y} : Maybe<&2, U32>}, +ny: {U32.is_eq(y, 12) == False{} : Bool}) -> Miss(n, us, vs, v):
  ((+g, _), ((+ht, (+hl, (+hh, +hs))), _)) = h
  +u1 = {Be.Kept(b, us, cl, ch) : Le.Sets()}
  +g1 = {Be.kept.ok(b, us, cl, ch, g) : Be.Yes(Le.Sets.ok(u1))}
  +ms = {Lasts(u1, cl, l, k) : Le.Sets()}
  +z = {Some{Me.St{Le.Puts(ms, vs), v}} : R.End()}
  miss.now(n, us, ms, vs, v, r, g1, {==}, came.kept(b, us, vs, cl, ch, c),
    T.go.yes(G.V(G.T()), Sh.Code.if{Be.At(), Be.Stops(), Be.Passes(), Ma.End()}, us, vs, Nil{}, v, 1, z, r, g, Unit{}, ht, {==},
      Bs.if.no(Be.At(), Be.Stops(), Be.Passes(), us, vs, Nil{}, v, 0, z, r, g, Unit{}, Be.at.stop(us, vs, v, cl, stop, False{}, hl, hs, e), {==},
        Equal.trans(R.End(), Me.Code.run(Be.Passes(), 0, 0, 0, Le.Puts(us, vs), v), Me.Code.run(Be.Next(), 0, 0, 0, Le.Puts(u1, vs), v), z,
          Le.seq(G.When(Be.Flag(), Be.Keeps()), Be.Next(), 0, Le.Puts(us, vs), v, Le.Puts(u1, vs), v, Be.keeps(b, us, vs, v, cl, ch, f, r, g, hl, hh, rf, ef)),
          lasts(u1, vs, v, cl, l, k, y, r, g1, Be.kept.at(b, us, vs, cl, ch, hl), rl, rk, hk, ny)))))

def Ends(+n: Nat, +fs: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +us: Le.Sets(), +vs: Be.Vs()) -> Data:
  Gc.Alt(Hit(n, fs, e, w, l, h, stop), Miss(n, us, vs, Env.buffer(e)))

def one.miss(+us: Le.Sets(), +ms: Le.Sets(), +vs: Be.Vs(), +v: Mm.Buffers, a: Be.Runs(G.Below(), us, ms, vs, v), g: Be.Yes(Le.Sets.ok(ms)), c: Be.Is(ms, vs, G.Came(), 0)) -> Miss(0n, us, vs, v):
  (ms, (a, (g, c)))

def hit.up(+n: Nat, +g: Fl.Frame, +rest: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +a: Nat, +f: U32, +l1: U32, +k1: U32, +b: Bool, no: {U32.is_eq(l, stop) == False{} : Bool}, hd: Hp.Ex(U32, lo => Bc.Is(e, Bc.Head(g), lo, f)), rd: Be.Reads(l, Env.buffer(e), Be.Row{f, l1, k1, b}),
  ho: Bc.Held(e, Con{g, rest}, w), ii: Bc.Is(e, w, l, h), t: Hit(n, rest, e, Bc.Word.of(e, 1n+a), l1, k1, stop)) -> Hit(1n+n, Con{g, rest}, e, w, l, h, stop):
  (+tops, (+rs, (+below, (+q, (le, y))))) = t
  (Con{g, tops}, (Con{Be.Row{f, l1, k1, b}, rs}, (below, (Equal.cong(S.Frames(), S.Frames(), x => Con{g, x}, rest, On.top(tops, below), q), (le, ((no, (hd, rd)), (((%q : Bc.Held(e, Con{g, _}, w); ho), ii), (a, y))))))))

def up.with(+p: Nat, +g: Fl.Frame, +rest: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +a: Nat, +f: U32, +l1: U32, +k1: U32, +b: Bool, +us: Le.Sets(), +vs: Be.Vs(), no: {U32.is_eq(l, stop) == False{} : Bool}, hd: Hp.Ex(U32, lo => Bc.Is(e, Bc.Head(g), lo, f)), rd: Be.Reads(l, Env.buffer(e), Be.Row{f, l1, k1, b}),
  ho: Bc.Held(e, Con{g, rest}, w), ii: Bc.Is(e, w, l, h), s: Be.Runs(G.Below(), us, Be.Passed(b, us, l, h, l1, k1), vs, Env.buffer(e)), t: Ends(p, rest, e, Bc.Word.of(e, 1n+a), l1, k1, stop, Be.Passed(b, us, l, h, l1, k1), vs)) -> Ends(1n+p, Con{g, rest}, e, w, l, h, stop, us, vs):
  match t:
    case Inl{x}:
      Inl{hit.up(p, g, rest, e, w, l, h, stop, a, f, l1, k1, b, no, hd, rd, ho, ii, x)}
    case Inr{x}:
      Inr{miss.up(p, us, Be.Passed(b, us, l, h, l1, k1), vs, Env.buffer(e), s, x)}

# the walk from here, in a state where it has not come yet
def From(+n: Nat, +fs: S.Frames(), +e: Bc.Env, +stop: U32, +vs: Be.Vs()) -> Type:
  @+us: Le.Sets() -> @+w: Nt.Wd -> @+l: U32 -> @+h: U32 -> @+gl: U32 -> @+gh: U32 -> Be.Goes(us, vs, l, h, stop, gl, gh) -> Be.Is(us, vs, G.Came(), 0) -> Bc.Chain(fs, e, w, l, h) -> Ends(n, fs, e, w, l, h, stop, us, vs)

def hit.here(+n: Nat, +fs: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, q: Be.Yes(U32.is_eq(l, stop)), c: Bc.Chain(fs, e, w, l, h)) -> Hit(n, fs, e, w, l, h, stop):
  (Nil{}, (Nil{}, (fs, ({==}, (K.le.of_zero(n), (q, c))))))

def read.v(e: Bc.Env, +i: U32, +x: U32, h: Bc.Read(e, i, x)) -> {Me.Read(Env.buffer(e), 1, i) == Some{x} : Maybe<&2, U32>}:
  match e:
    case Bc.Env{_, _, _, _, _, _, _}:
      h

def low.at(+n: Nat, +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +us: Le.Sets(), +vs: Be.Vs(), +gl: U32, +gh: U32, +f: U32, +l1: U32, +k1: U32, +y: U32, +r: Le.Room(vs), g: Be.Goes(us, vs, l, h, stop, gl, gh), c: Be.Is(us, vs, G.Came(), 0), no: {U32.is_eq(l, stop) == False{} : Bool}, +el: {l == 16 : U32},
  b: Hp.Ex(Bool, x => {U32.and(f, 2) == Bool.pick(U32, x, 2, 0) : U32}), +rf: {Me.Read(Env.buffer(e), 1, Be.Spot(16, 1)) == Some{f} : Maybe<&2, U32>}, +rl: {Me.Read(Env.buffer(e), 1, Be.Spot(16, 2)) == Some{l1} : Maybe<&2, U32>}, +rk: {Me.Read(Env.buffer(e), 1, U32.add(Be.Spot(16, 2), 1)) == Some{k1} : Maybe<&2, U32>},
  +hk: {Me.Bin.eval(Sh.Bin.shr{}, k1, 7) == Some{y} : Maybe<&2, U32>}, +ny: {U32.is_eq(y, 12) == False{} : Bool}) -> Miss(n, us, vs, Env.buffer(e)):
  (+x, +ef) = b
  +se = {Equal.sym(U32, l, 16, el) : {16 == l : U32}}
  bottom(n, x, us, vs, Env.buffer(e), l, h, stop, gl, gh, f, l1, k1, y, r, g, c, no, (%se : {Me.Read(Env.buffer(e), 1, Be.Spot(_, 1)) == Some{f} : Maybe<&2, U32>}; rf), ef, (%se : {Me.Read(Env.buffer(e), 1, Be.Spot(_, 2)) == Some{l1} : Maybe<&2, U32>}; rl),
    (%se : {Me.Read(Env.buffer(e), 1, U32.add(Be.Spot(_, 2), 1)) == Some{k1} : Maybe<&2, U32>}; rk), hk, ny)

def low.of(+n: Nat, +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +us: Le.Sets(), +vs: Be.Vs(), +gl: U32, +gh: U32, +r: Le.Room(vs), g: Be.Goes(us, vs, l, h, stop, gl, gh), c: Be.Is(us, vs, G.Came(), 0), no: {U32.is_eq(l, stop) == False{} : Bool}, el: {l == 16 : U32}, o: Bottom(Env.buffer(e))) -> Miss(n, us, vs, Env.buffer(e)):
  (+f, (+l1, (+k1, (rf, (rl, (rk, (+y, (hk, ny)))))))) = o
  low.at(n, e, w, l, h, stop, us, vs, gl, gh, f, l1, k1, y, r, g, c, no, el, bit(f), rf, rl, rk, hk, ny)

def nil.if(q: Bool, +n: Nat, +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +us: Le.Sets(), +vs: Be.Vs(), +gl: U32, +gh: U32, +r: Le.Room(vs), g: Be.Goes(us, vs, l, h, stop, gl, gh), c: Be.Is(us, vs, G.Came(), 0), o: Bottom(Env.buffer(e)), +k: Bc.Chain(Nil{}, e, w, l, h), i: {U32.is_eq(l, stop) == q : Bool}) -> Ends(n, Nil{}, e, w, l, h, stop, us, vs):
  match q:
    case True{}:
      Inl{hit.here(n, Nil{}, e, w, l, h, stop, i, k)}
    case False{}:
      (_, el) = k
      Inr{low.of(n, e, w, l, h, stop, us, vs, gl, gh, r, g, c, i, el, o)}

def goes.ok(+us: Le.Sets(), +vs: Be.Vs(), +l: U32, +h: U32, +stop: U32, +gl: U32, +gh: U32, g: Be.Goes(us, vs, l, h, stop, gl, gh)) -> Be.Yes(Le.Sets.ok(us)):
  ((o, _), _) = g
  o

def step.by(n: Nat, +b: Bool, +g: Fl.Frame, +rest: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +us: Le.Sets(), +vs: Be.Vs(), +gl: U32, +gh: U32, +a: Nat, +f: U32, +l1: U32, +k1: U32, +r: Le.Room(vs), +go: Be.Goes(us, vs, l, h, stop, gl, gh), +c: Be.Is(us, vs, G.Came(), 0), +no: {U32.is_eq(l, stop) == False{} : Bool},
  +s: Be.Runs(G.Below(), us, Be.Passed(b, us, l, h, l1, k1), vs, Env.buffer(e)), +n1: Be.Goes(Be.Passed(b, us, l, h, l1, k1), vs, l1, k1, stop, Bool.pick(U32, b, l, gl), Bool.pick(U32, b, h, gh)), hd: Hp.Ex(U32, lo => Bc.Is(e, Bc.Head(g), lo, f)), +rd: Be.Reads(l, Env.buffer(e), Be.Row{f, l1, k1, b}), ho: Bc.Held(e, Con{g, rest}, w), ii: Bc.Is(e, w, l, h), z: Bc.Chain(rest, e, Bc.Word.of(e, 1n+a), l1, k1), ih: @+p: Nat -> From(p, rest, e, stop, vs)) -> Ends(n, Con{g, rest}, e, w, l, h, stop, us, vs):
  match n:
    case 0n:
      Inr{one.miss(us, Be.Passed(b, us, l, h, l1, k1), vs, Env.buffer(e), s, goes.ok(Be.Passed(b, us, l, h, l1, k1), vs, l1, k1, stop, Bool.pick(U32, b, l, gl), Bool.pick(U32, b, h, gh), n1), came(b, us, vs, l, h, l1, k1, c))}
    case 1n+(+p):
      up.with(p, g, rest, e, w, l, h, stop, a, f, l1, k1, b, us, vs, no, hd, rd, ho, ii, s, ih(p)(Be.Passed(b, us, l, h, l1, k1))(Bc.Word.of(e, 1n+a))(l1)(k1)(Bool.pick(U32, b, l, gl))(Bool.pick(U32, b, h, gh))(n1)(came(b, us, vs, l, h, l1, k1, c))(z))

def step.at(+n: Nat, +b: Bool, +g: Fl.Frame, +rest: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +us: Le.Sets(), +vs: Be.Vs(), +gl: U32, +gh: U32, +a: Nat, +f: U32, +l1: U32, +k1: U32, +r: Le.Room(vs), +go: Be.Goes(us, vs, l, h, stop, gl, gh), +c: Be.Is(us, vs, G.Came(), 0), +no: {U32.is_eq(l, stop) == False{} : Bool},
  hd: Hp.Ex(U32, lo => Bc.Is(e, Bc.Head(g), lo, f)), +rd: Be.Reads(l, Env.buffer(e), Be.Row{f, l1, k1, b}), ho: Bc.Held(e, Con{g, rest}, w), ii: Bc.Is(e, w, l, h), z: Bc.Chain(rest, e, Bc.Word.of(e, 1n+a), l1, k1), ih: @+p: Nat -> From(p, rest, e, stop, vs)) -> Ends(n, Con{g, rest}, e, w, l, h, stop, us, vs):
  step.by(n, b, g, rest, e, w, l, h, stop, us, vs, gl, gh, a, f, l1, k1, r, go, c, no, Be.passes(b, us, vs, Env.buffer(e), l, h, stop, gl, gh, f, l1, k1, r, go, no, rd), Be.passed.fine(b, us, vs, l, h, stop, gl, gh, l1, k1, go), hd, rd, ho, ii, z, ih)

def step.bit(+n: Nat, +g: Fl.Frame, +rest: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +us: Le.Sets(), +vs: Be.Vs(), +gl: U32, +gh: U32, +r: Le.Room(vs), +go: Be.Goes(us, vs, l, h, stop, gl, gh), +c: Be.Is(us, vs, G.Came(), 0), +no: {U32.is_eq(l, stop) == False{} : Bool}, +a: Nat, +f: U32, +l1: U32, +k1: U32,
  hd: Hp.Ex(U32, lo => Bc.Is(e, Bc.Head(g), lo, f)), rf: Bc.Read(e, Be.Spot(l, 1), f), rl: Bc.Read(e, Be.Spot(l, 2), l1), rk: Bc.Read(e, U32.add(Be.Spot(l, 2), 1), k1), pt: Sa.Points(k1), ho: Bc.Held(e, Con{g, rest}, w), ii: Bc.Is(e, w, l, h), z: Bc.Chain(rest, e, Bc.Word.of(e, 1n+a), l1, k1), ih: @+p: Nat -> From(p, rest, e, stop, vs), b: Hp.Ex(Bool, x => {U32.and(f, 2) == Bool.pick(U32, x, 2, 0) : U32})) -> Ends(n, Con{g, rest}, e, w, l, h, stop, us, vs):
  (+x, eb) = b
  step.at(n, x, g, rest, e, w, l, h, stop, us, vs, gl, gh, a, f, l1, k1, r, go, c, no, hd, ((read.v(e, Be.Spot(l, 1), f, rf), eb), (read.v(e, Be.Spot(l, 2), l1, rl), (read.v(e, U32.add(Be.Spot(l, 2), 1), k1, rk), pt))), ho, ii, z, ih)

def step.of(+n: Nat, +g: Fl.Frame, +rest: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +us: Le.Sets(), +vs: Be.Vs(), +gl: U32, +gh: U32, +r: Le.Room(vs), +go: Be.Goes(us, vs, l, h, stop, gl, gh), +c: Be.Is(us, vs, G.Came(), 0), +no: {U32.is_eq(l, stop) == False{} : Bool}, k: Bc.Chain(Con{g, rest}, e, w, l, h), ih: @+p: Nat -> From(p, rest, e, stop, vs)) -> Ends(n, Con{g, rest}, e, w, l, h, stop, us, vs):
  ((ii, (ho, _)), (+a, (+f, (+l1, (+k1, ((hd, (rf, (rl, (rk, pt)))), z)))))) = k
  step.bit(n, g, rest, e, w, l, h, stop, us, vs, gl, gh, r, go, c, no, a, f, l1, k1, hd, rf, rl, rk, pt, ho, ii, z, ih, bit(f))

def con.if(q: Bool, +n: Nat, +g: Fl.Frame, +rest: S.Frames(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +us: Le.Sets(), +vs: Be.Vs(), +gl: U32, +gh: U32, +r: Le.Room(vs), +go: Be.Goes(us, vs, l, h, stop, gl, gh), +c: Be.Is(us, vs, G.Came(), 0), k: Bc.Chain(Con{g, rest}, e, w, l, h), ih: @+p: Nat -> From(p, rest, e, stop, vs), +i: {U32.is_eq(l, stop) == q : Bool}) ->
  Ends(n, Con{g, rest}, e, w, l, h, stop, us, vs):
  match q:
    case True{}:
      Inl{hit.here(n, Con{g, rest}, e, w, l, h, stop, i, k)}
    case False{}:
      step.of(n, g, rest, e, w, l, h, stop, us, vs, gl, gh, r, go, c, i, k, ih)

# LEMMA
def decide(fs: S.Frames(), +e: Bc.Env, +stop: U32, +vs: Be.Vs(), +r: Le.Room(vs), +o: Bottom(Env.buffer(e)), +n: Nat, +us: Le.Sets(), +w: Nt.Wd, +l: U32, +h: U32, +gl: U32, +gh: U32, +go: Be.Goes(us, vs, l, h, stop, gl, gh), +c: Be.Is(us, vs, G.Came(), 0), k: Bc.Chain(fs, e, w, l, h)) -> Ends(n, fs, e, w, l, h, stop, us, vs):
  match fs k:
    case Nil{} +k0:
      nil.if(U32.is_eq(l, stop), n, e, w, l, h, stop, us, vs, gl, gh, r, go, c, o, k0, {==})
    case Con{+g, +rest} k0:
      con.if(U32.is_eq(l, stop), n, g, rest, e, w, l, h, stop, us, vs, gl, gh, r, go, c, k0, +p => +u2 => +w2 => +l2 => +h2 => +gl2 => +gh2 => +go2 => +c2 => k2 => decide(rest, e, stop, vs, r, o, p, u2, w2, l2, h2, gl2, gh2, go2, c2, k2), {==})
