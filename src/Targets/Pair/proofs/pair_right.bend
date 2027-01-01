# The law of a pair
# =================
#
# LAWS wasm, spirv: T.Right for the pairs of ../right.bend, for the ordinary module that our builder makes of the book. PREMISES (Base), in the words of
# their owners: both roles are right (Role.is_right, which roles_right.bend gives), the coordinator does what the pair of nest.bend does
# (Coordinator.is_exact of top_exact.bend), and this pair is a right main (Pair.is_role of ../nest.bend).
#
# A function can be used once, so Base comes n times for each n (Many). It goes away when the premises are proven.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Flow/spec.bend as Fs
import ../../shared/target.bend as T
import ../../shared/reach.bend as R0
import ../../Wasm/spec.bend as Ws
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../../Spirv/spec.bend as Ss
import ../../Spirv/Model/impl.bend as S
import ../../Spirv/Model/host.bend as Sh
import ../../Spirv/proofs/role_goes.bend as Sg
import ../Model/raw.bend as Raw
import ../Model/proofs/pack.bend as Pk
import ../Model/impl.bend as F
import ../instances.bend as I
import ../steps.bend as St
import ../role.bend as Ro
import ../nest.bend as N
import ../names.bend as Na
import ../right.bend as R
import ./right_facts.bend as Rf
import ./right_loop.bend as L
import ./right_top.bend as To
import ./top_text.bend as Tt
import ./top_exact.bend as Te
import ./loop_join.bend as J

# The helper on WASM
# ----------------------

def Wasm.main(+a: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Ro.Role.is_right(~W.Wasm.Engine, ~Word(64n), ~Wh.Wasm.Resident, ~Ws.Engine.pages, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~Na.Prog.names, True{}, a, q, p)

def Wasm.helper(+b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Ro.Role.is_right(~W.Wasm.Engine, ~Word(64n), ~Wh.Wasm.Resident, ~Ws.Engine.pages, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~Na.Prog.names, False{}, b, q, p)

def Wasm.into.main() -> Tt.Into(~Wh.Wasm.Resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~(f => x => I.X.wasm{f, x})):
  (+f => +x => +a => +n => {==}, +l => +m => +f => +x => +bs => {==})

def Wasm.into.helper() -> Tt.Into(~Wh.Wasm.Resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~(f => x => I.X.wasm{f, x})):
  (+f => +x => +a => +n => {==}, +l => +m => +f => +x => +bs => {==})

def Wasm.exact() -> Type:
  Te.Coordinator.is_exact(~W.Wasm.Engine, ~W.Wasm.Engine, ~Word(64n), ~Word(64n), ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Ws.Engine.pages, ~Ws.Engine.pages, ~Wh.Wasm.resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Wh.Wasm.drive, ~Na.Prog.names, ~(f => x => I.X.wasm{f, x}), ~(f => x => I.X.wasm{f, x}), ~Wasm.into.main(), ~Wasm.into.helper())

def Wasm.pair() -> Type:
  N.Pair.is_role(~W.Wasm.Engine, ~W.Wasm.Engine, ~Word(64n), ~Word(64n), ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Ws.Engine.pages, ~Ws.Engine.pages, ~Wh.Wasm.resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Wh.Wasm.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~Na.Prog.names)

def Wasm.Base(+a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Wasm.main(a, q, p) & Wasm.helper(b, q, p) & Wasm.exact() & Wasm.pair()

def Wasm.Many(+a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Wasm.Base(a, b, q, p) & Wasm.Many(a, b, q, p, m)

def wasm.start(+a: T.Bytes(), +b: T.Bytes(), +m: W.Wasm.Engine, +h: W.Wasm.Engine, +cs: List<&2, N.Choice>) -> {N.Both.start(~W.Wasm.Engine, ~W.Wasm.Engine, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.resident)(N.Both.program(True{}, a, b), N.Driver{m, h, cs, St.cap(), St.slots()}) == N.Both.new(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, Wh.Wasm.resident(a, m), Wh.Wasm.resident(b, h), True{}, cs, St.cap(), St.slots()) : N.Both<Wh.Wasm.Resident, Wh.Wasm.Resident>}:
  %Equal.sym(Maybe<&2, F.Modules>, F.Bytes.unpack(F.Bytes.pack(a, b)), Some{F.Modules{a, b}}, Pk.unpack_after_pack(a, b)) :
    {N.Both.start.of(~W.Wasm.Engine, ~W.Wasm.Engine, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.resident, _, True{}, N.Driver{m, h, cs, St.cap(), St.slots()}) == N.Both.new(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, Wh.Wasm.resident(a, m), Wh.Wasm.resident(b, h), True{}, cs, St.cap(), St.slots()) : N.Both<Wh.Wasm.Resident, Wh.Wasm.Resident>}
  {==}

def wasm.link.at(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +o: W.Wasm.Engine, +m: W.Wasm.Engine, +h: W.Wasm.Engine, +vs: List<&2, Raw.Raw.Seen>, +z: Nat, +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(),
  x: Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n => J.Le(J.Many(cs), Te.Most(J.Seens(vs), Rf.Len(rs))) & Te.Run.is(Te.session(~N.Both<Wh.Wasm.Resident, Wh.Wasm.Resident>, ~N.Both.read(~Wh.Wasm.Resident, ~Wh.Wasm.Resident), ~N.Both.drive(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Wh.Wasm.read, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Wh.Wasm.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), n, f, N.Both.new(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, Wh.Wasm.resident(a, m), Wh.Wasm.resident(b, h), True{}, cs, St.cap(), St.slots()), [Ro.Say.begin{i}], rs, Nil{}), L.Loop(~W.Wasm.Engine, ~R.Wasm.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), L.Sent(~W.Wasm.Engine, ~R.Wasm.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), g, n, L.Ordinary(f, w, o), i, rs)>>) ->
  Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n => J.Le(J.Many(cs), Te.Most(J.Seens(vs), Rf.Len(rs))) & Te.Run.is(Te.session(~N.Both<Wh.Wasm.Resident, Wh.Wasm.Resident>, ~N.Both.read(~Wh.Wasm.Resident, ~Wh.Wasm.Resident), ~N.Both.drive(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Wh.Wasm.read, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Wh.Wasm.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), n, f, N.Both.start(~W.Wasm.Engine, ~W.Wasm.Engine, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.resident)(N.Both.program(True{}, a, b), N.Driver{m, h, cs, St.cap(), St.slots()}), [Ro.Say.begin{i}], rs, Nil{}), L.Loop(~W.Wasm.Engine, ~R.Wasm.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), L.Sent(~W.Wasm.Engine, ~R.Wasm.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), g, n, L.Ordinary(f, w, o), i, rs)>>:
  (+cs, x1) = x
  (+n, x2) = x1
  (l, y) = x2
  (cs, (n, (l, (%Equal.sym(N.Both<Wh.Wasm.Resident, Wh.Wasm.Resident>, N.Both.start(~W.Wasm.Engine, ~W.Wasm.Engine, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.resident)(N.Both.program(True{}, a, b), N.Driver{m, h, cs, St.cap(), St.slots()}), N.Both.new(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, Wh.Wasm.resident(a, m), Wh.Wasm.resident(b, h), True{}, cs, St.cap(), St.slots()), wasm.start(a, b, m, h, cs)) : Te.Run.is(Te.session(~N.Both<Wh.Wasm.Resident, Wh.Wasm.Resident>, ~N.Both.read(~Wh.Wasm.Resident, ~Wh.Wasm.Resident), ~N.Both.drive(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Wh.Wasm.read, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Wh.Wasm.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), n, f, _, [Ro.Say.begin{i}], rs, Nil{}), L.Loop(~W.Wasm.Engine, ~R.Wasm.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), L.Sent(~W.Wasm.Engine, ~R.Wasm.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), g, n, L.Ordinary(f, w, o), i, rs); y))))

def wasm.link.of(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), x: Wasm.main(a, q, p), y: Wasm.helper(b, q, p), e: Wasm.exact(), +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), d: R.Driver<W.Wasm.Engine>) ->
  Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n => J.Le(J.Many(cs), Te.Most(J.Seens(R.Driver.seen(~W.Wasm.Engine, d)), Rf.Len(rs))) & Te.Run.is(J.Of(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, a, b, i, rs, n, f, d, cs), L.Loop(~W.Wasm.Engine, ~R.Wasm.machine, w, a, b, f, g, i, rs, d), L.Sent(~W.Wasm.Engine, ~R.Wasm.machine, w, a, b, f, g, i, rs, d), g, n, L.Ordinary(f, w, L.Engine.of(~W.Wasm.Engine, d)), i, rs)>>:
  match d:
    case R.Driver{+o, +m, +h, +vs, +z}: wasm.link.at(w, a, b, q, p, o, m, h, vs, z, f, g, i, rs, e(q)(p)(a)(b)(x)(y)(m)(h)(f)(L.Ordinary(f, w, o))(i)(rs)(vs)(g))

def wasm.link(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), h: Wasm.Base(a, b, q, p)) -> J.Link(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, w, a, b):
  (x, h1) = h
  (y, h2) = h1
  (e, _) = h2
  +f => +g => +i => +rs => +d => wasm.link.of(w, a, b, q, p, x, y, e, f, g, i, rs, d)

def wasm.whole(+a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), h: Wasm.Base(a, b, q, p)) -> J.Whole(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, a, b, q, p):
  (x, h1) = h
  (y, h2) = h1
  (_, r) = h2
  r(True{})(q)(p)(a)(b)(x)(y)

def wasm.copies(+a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), n: Nat, h: Wasm.Many(a, b, q, p, n)) -> J.Copies(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, a, b, q, p, n):
  match n h:
    case 0n _: Unit{}
    case 1n+(+m) Tuple{x, y}: (wasm.whole(a, b, q, p, x), wasm.copies(a, b, q, p, m, y))

def wasm.facts.of(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: Wasm.Many(a, b, q, p, 5n), k: @+n: Nat -> Wasm.Many(a, b, q, p, n), wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) -> To.Wasm.facts(w, p, a, b):
  (x1, h1) = h
  (x2, h2) = h1
  (x3, h3) = h2
  (x4, h4) = h3
  (x5, _) = h4
  (J.right(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, w, a, b, q, p, wasm.link(w, a, b, q, p, x1), wasm.whole(a, b, q, p, x2)),
    (J.asks(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, w, a, b, q, p, wasm.link(w, a, b, q, p, x3), wasm.whole(a, b, q, p, x4), ds, known, wr, wr2),
      J.ends(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, w, a, b, q, p, wasm.link(w, a, b, q, p, x5), +n => wasm.copies(a, b, q, p, n, k(n)))))

# what the three facts take: Base five times, and as often as needed
def Wasm.Need(+a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Wasm.Many(a, b, q, p, 5n) & (@+n: Nat -> Wasm.Many(a, b, q, p, n))

def wasm.facts(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: Wasm.Need(a, b, q, p), wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) -> To.Wasm.facts(w, p, a, b):
  (x, k) = h
  wasm.facts.of(w, a, b, q, p, ds, known, x, k, wr, wr2)

# w is right for p 18 times: twice for each of the four laws in the facts of the loop, and ten times in right_top.bend
def wasm.any.of(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: Wasm.Need(a, b, q, p), h2: Wasm.Need(a, b, q, p), h3: Wasm.Need(a, b, q, p), h4: Wasm.Need(a, b, q, p), rs: R.Rights(w, p, 18n)) ->
  R.Right(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, R.Pair.pack(w, a, b), p):
  (r1, k1) = rs
  (r2, k2) = k1
  (r3, k3) = k2
  (r4, k4) = k3
  (r5, k5) = k4
  (r6, k6) = k5
  (r7, k7) = k6
  (r8, k8) = k7
  To.wasm.right(w, ds, p, known, a, b, wasm.facts(w, a, b, q, p, ds, known, h, To.right.wrong(w, p, r1), To.right.wrong(w, p, r2)), wasm.facts(w, a, b, q, p, ds, known, h2, To.right.wrong(w, p, r3), To.right.wrong(w, p, r4)), wasm.facts(w, a, b, q, p, ds, known, h3, To.right.wrong(w, p, r5), To.right.wrong(w, p, r6)), wasm.facts(w, a, b, q, p, ds, known, h4, To.right.wrong(w, p, r7), To.right.wrong(w, p, r8)), k8)

# LAW, for each ordinary module w that is right for p
def wasm.any(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: Wasm.Need(a, b, q, p), h2: Wasm.Need(a, b, q, p), h3: Wasm.Need(a, b, q, p), h4: Wasm.Need(a, b, q, p), rs: @+k: Nat -> R.Rights(w, p, k)) ->
  R.Right(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, R.Pair.pack(w, a, b), p):
  wasm.any.of(w, a, b, q, p, ds, known, h, h2, h3, h4, rs(18n))

# LAW, for the module of our own builder
def wasm(+m: Nat, +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: Wasm.Need(a, b, q, p), h2: Wasm.Need(a, b, q, p), h3: Wasm.Need(a, b, q, p), h4: Wasm.Need(a, b, q, p)) ->
  R.Right(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, R.Pair.pack(To.Module(m, p), a, b), p):
  wasm.any(To.Module(m, p), a, b, q, p, ds, known, h, h2, h3, h4, +k => To.built(m, p, k))

# The helper on SPIRV
# ----------------------

def Spirv.main(+a: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Ro.Role.is_right(~W.Wasm.Engine, ~Word(64n), ~Wh.Wasm.Resident, ~Ws.Engine.pages, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~Na.Prog.names, True{}, a, q, p)

def Spirv.helper(+b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Ro.Role.is_right(~S.Spirv.Driver, ~Ss.Size, ~Sh.Spirv.Resident, ~Ss.Size.of, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Sg.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~Na.Prog.names, False{}, b, q, p)

def Spirv.into.main() -> Tt.Into(~Wh.Wasm.Resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~(f => x => I.X.wasm{f, x})):
  (+f => +x => +a => +n => {==}, +l => +m => +f => +x => +bs => {==})

def Spirv.into.helper() -> Tt.Into(~Sh.Spirv.Resident, ~Sh.Spirv.read, ~Sg.drive, ~(f => x => I.X.spirv{f, x})):
  (+f => +x => +a => +n => {==}, +l => +m => +f => +x => +bs => {==})

def Spirv.exact() -> Type:
  Te.Coordinator.is_exact(~W.Wasm.Engine, ~S.Spirv.Driver, ~Word(64n), ~Ss.Size, ~Wh.Wasm.Resident, ~Sh.Spirv.Resident, ~Ws.Engine.pages, ~Ss.Size.of, ~Wh.Wasm.resident, ~Sh.Spirv.resident, ~Wh.Wasm.read, ~Sh.Spirv.read, ~Wh.Wasm.drive, ~Sg.drive, ~Na.Prog.names, ~(f => x => I.X.wasm{f, x}), ~(f => x => I.X.spirv{f, x}), ~Spirv.into.main(), ~Spirv.into.helper())

def Spirv.pair() -> Type:
  N.Pair.is_role(~W.Wasm.Engine, ~S.Spirv.Driver, ~Word(64n), ~Ss.Size, ~Wh.Wasm.Resident, ~Sh.Spirv.Resident, ~Ws.Engine.pages, ~Ss.Size.of, ~Wh.Wasm.resident, ~Sh.Spirv.resident, ~Wh.Wasm.read, ~Sh.Spirv.read, ~Wh.Wasm.drive, ~Sg.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~Na.Prog.names)

def Spirv.Base(+a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Spirv.main(a, q, p) & Spirv.helper(b, q, p) & Spirv.exact() & Spirv.pair()

def Spirv.Many(+a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Spirv.Base(a, b, q, p) & Spirv.Many(a, b, q, p, m)

def spirv.start(+a: T.Bytes(), +b: T.Bytes(), +m: W.Wasm.Engine, +h: S.Spirv.Driver, +cs: List<&2, N.Choice>) -> {N.Both.start(~W.Wasm.Engine, ~S.Spirv.Driver, ~Wh.Wasm.Resident, ~Sh.Spirv.Resident, ~Wh.Wasm.resident, ~Sh.Spirv.resident)(N.Both.program(True{}, a, b), N.Driver{m, h, cs, St.cap(), St.slots()}) == N.Both.new(~Wh.Wasm.Resident, ~Sh.Spirv.Resident, Wh.Wasm.resident(a, m), Sh.Spirv.resident(b, h), True{}, cs, St.cap(), St.slots()) : N.Both<Wh.Wasm.Resident, Sh.Spirv.Resident>}:
  %Equal.sym(Maybe<&2, F.Modules>, F.Bytes.unpack(F.Bytes.pack(a, b)), Some{F.Modules{a, b}}, Pk.unpack_after_pack(a, b)) :
    {N.Both.start.of(~W.Wasm.Engine, ~S.Spirv.Driver, ~Wh.Wasm.Resident, ~Sh.Spirv.Resident, ~Wh.Wasm.resident, ~Sh.Spirv.resident, _, True{}, N.Driver{m, h, cs, St.cap(), St.slots()}) == N.Both.new(~Wh.Wasm.Resident, ~Sh.Spirv.Resident, Wh.Wasm.resident(a, m), Sh.Spirv.resident(b, h), True{}, cs, St.cap(), St.slots()) : N.Both<Wh.Wasm.Resident, Sh.Spirv.Resident>}
  {==}

def spirv.link.at(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +o: W.Wasm.Engine, +m: W.Wasm.Engine, +h: S.Spirv.Driver, +vs: List<&2, Raw.Raw.Seen>, +z: Nat, +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(),
  x: Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n => J.Le(J.Many(cs), Te.Most(J.Seens(vs), Rf.Len(rs))) & Te.Run.is(Te.session(~N.Both<Wh.Wasm.Resident, Sh.Spirv.Resident>, ~N.Both.read(~Wh.Wasm.Resident, ~Sh.Spirv.Resident), ~N.Both.drive(~Wh.Wasm.Resident, ~Sh.Spirv.Resident, ~Wh.Wasm.read, ~Sh.Spirv.read, ~Wh.Wasm.drive, ~Sg.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), n, f, N.Both.new(~Wh.Wasm.Resident, ~Sh.Spirv.Resident, Wh.Wasm.resident(a, m), Sh.Spirv.resident(b, h), True{}, cs, St.cap(), St.slots()), [Ro.Say.begin{i}], rs, Nil{}), L.Loop(~S.Spirv.Driver, ~R.Spirv.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), L.Sent(~S.Spirv.Driver, ~R.Spirv.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), g, n, L.Ordinary(f, w, o), i, rs)>>) ->
  Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n => J.Le(J.Many(cs), Te.Most(J.Seens(vs), Rf.Len(rs))) & Te.Run.is(Te.session(~N.Both<Wh.Wasm.Resident, Sh.Spirv.Resident>, ~N.Both.read(~Wh.Wasm.Resident, ~Sh.Spirv.Resident), ~N.Both.drive(~Wh.Wasm.Resident, ~Sh.Spirv.Resident, ~Wh.Wasm.read, ~Sh.Spirv.read, ~Wh.Wasm.drive, ~Sg.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), n, f, N.Both.start(~W.Wasm.Engine, ~S.Spirv.Driver, ~Wh.Wasm.Resident, ~Sh.Spirv.Resident, ~Wh.Wasm.resident, ~Sh.Spirv.resident)(N.Both.program(True{}, a, b), N.Driver{m, h, cs, St.cap(), St.slots()}), [Ro.Say.begin{i}], rs, Nil{}), L.Loop(~S.Spirv.Driver, ~R.Spirv.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), L.Sent(~S.Spirv.Driver, ~R.Spirv.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), g, n, L.Ordinary(f, w, o), i, rs)>>:
  (+cs, x1) = x
  (+n, x2) = x1
  (l, y) = x2
  (cs, (n, (l, (%Equal.sym(N.Both<Wh.Wasm.Resident, Sh.Spirv.Resident>, N.Both.start(~W.Wasm.Engine, ~S.Spirv.Driver, ~Wh.Wasm.Resident, ~Sh.Spirv.Resident, ~Wh.Wasm.resident, ~Sh.Spirv.resident)(N.Both.program(True{}, a, b), N.Driver{m, h, cs, St.cap(), St.slots()}), N.Both.new(~Wh.Wasm.Resident, ~Sh.Spirv.Resident, Wh.Wasm.resident(a, m), Sh.Spirv.resident(b, h), True{}, cs, St.cap(), St.slots()), spirv.start(a, b, m, h, cs)) : Te.Run.is(Te.session(~N.Both<Wh.Wasm.Resident, Sh.Spirv.Resident>, ~N.Both.read(~Wh.Wasm.Resident, ~Sh.Spirv.Resident), ~N.Both.drive(~Wh.Wasm.Resident, ~Sh.Spirv.Resident, ~Wh.Wasm.read, ~Sh.Spirv.read, ~Wh.Wasm.drive, ~Sg.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), n, f, _, [Ro.Say.begin{i}], rs, Nil{}), L.Loop(~S.Spirv.Driver, ~R.Spirv.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), L.Sent(~S.Spirv.Driver, ~R.Spirv.machine, w, a, b, f, g, i, rs, R.Driver{o, m, h, vs, z}), g, n, L.Ordinary(f, w, o), i, rs); y))))

def spirv.link.of(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), x: Spirv.main(a, q, p), y: Spirv.helper(b, q, p), e: Spirv.exact(), +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), d: R.Driver<S.Spirv.Driver>) ->
  Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n => J.Le(J.Many(cs), Te.Most(J.Seens(R.Driver.seen(~S.Spirv.Driver, d)), Rf.Len(rs))) & Te.Run.is(J.Of(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, ~Sh.Spirv.Resident, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Sg.drive, ~Na.Prog.names, a, b, i, rs, n, f, d, cs), L.Loop(~S.Spirv.Driver, ~R.Spirv.machine, w, a, b, f, g, i, rs, d), L.Sent(~S.Spirv.Driver, ~R.Spirv.machine, w, a, b, f, g, i, rs, d), g, n, L.Ordinary(f, w, L.Engine.of(~S.Spirv.Driver, d)), i, rs)>>:
  match d:
    case R.Driver{+o, +m, +h, +vs, +z}: spirv.link.at(w, a, b, q, p, o, m, h, vs, z, f, g, i, rs, e(q)(p)(a)(b)(x)(y)(m)(h)(f)(L.Ordinary(f, w, o))(i)(rs)(vs)(g))

def spirv.link(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), h: Spirv.Base(a, b, q, p)) -> J.Link(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, ~Sh.Spirv.Resident, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Sg.drive, ~Na.Prog.names, w, a, b):
  (x, h1) = h
  (y, h2) = h1
  (e, _) = h2
  +f => +g => +i => +rs => +d => spirv.link.of(w, a, b, q, p, x, y, e, f, g, i, rs, d)

def spirv.whole(+a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), h: Spirv.Base(a, b, q, p)) -> J.Whole(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, ~Sh.Spirv.Resident, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Sg.drive, ~Na.Prog.names, a, b, q, p):
  (x, h1) = h
  (y, h2) = h1
  (_, r) = h2
  r(True{})(q)(p)(a)(b)(x)(y)

def spirv.copies(+a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), n: Nat, h: Spirv.Many(a, b, q, p, n)) -> J.Copies(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, ~Sh.Spirv.Resident, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Sg.drive, ~Na.Prog.names, a, b, q, p, n):
  match n h:
    case 0n _: Unit{}
    case 1n+(+m) Tuple{x, y}: (spirv.whole(a, b, q, p, x), spirv.copies(a, b, q, p, m, y))

def spirv.facts.of(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: Spirv.Many(a, b, q, p, 5n), k: @+n: Nat -> Spirv.Many(a, b, q, p, n), wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) -> To.Spirv.facts(w, p, a, b):
  (x1, h1) = h
  (x2, h2) = h1
  (x3, h3) = h2
  (x4, h4) = h3
  (x5, _) = h4
  (J.right(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, ~Sh.Spirv.Resident, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Sg.drive, ~Na.Prog.names, w, a, b, q, p, spirv.link(w, a, b, q, p, x1), spirv.whole(a, b, q, p, x2)),
    (J.asks(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, ~Sh.Spirv.Resident, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Sg.drive, ~Na.Prog.names, w, a, b, q, p, spirv.link(w, a, b, q, p, x3), spirv.whole(a, b, q, p, x4), ds, known, wr, wr2),
      J.ends(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, ~Sh.Spirv.Resident, ~Sh.Spirv.resident, ~Sh.Spirv.read, ~Sg.drive, ~Na.Prog.names, w, a, b, q, p, spirv.link(w, a, b, q, p, x5), +n => spirv.copies(a, b, q, p, n, k(n)))))

# what the three facts take: Base five times, and as often as needed
def Spirv.Need(+a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Spirv.Many(a, b, q, p, 5n) & (@+n: Nat -> Spirv.Many(a, b, q, p, n))

def spirv.facts(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: Spirv.Need(a, b, q, p), wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) -> To.Spirv.facts(w, p, a, b):
  (x, k) = h
  spirv.facts.of(w, a, b, q, p, ds, known, x, k, wr, wr2)

# w is right for p 18 times: twice for each of the four laws in the facts of the loop, and ten times in right_top.bend
def spirv.any.of(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: Spirv.Need(a, b, q, p), h2: Spirv.Need(a, b, q, p), h3: Spirv.Need(a, b, q, p), h4: Spirv.Need(a, b, q, p), rs: R.Rights(w, p, 18n)) ->
  R.Right(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, R.Pair.pack(w, a, b), p):
  (r1, k1) = rs
  (r2, k2) = k1
  (r3, k3) = k2
  (r4, k4) = k3
  (r5, k5) = k4
  (r6, k6) = k5
  (r7, k7) = k6
  (r8, k8) = k7
  To.spirv.right(w, ds, p, known, a, b, spirv.facts(w, a, b, q, p, ds, known, h, To.right.wrong(w, p, r1), To.right.wrong(w, p, r2)), spirv.facts(w, a, b, q, p, ds, known, h2, To.right.wrong(w, p, r3), To.right.wrong(w, p, r4)), spirv.facts(w, a, b, q, p, ds, known, h3, To.right.wrong(w, p, r5), To.right.wrong(w, p, r6)), spirv.facts(w, a, b, q, p, ds, known, h4, To.right.wrong(w, p, r7), To.right.wrong(w, p, r8)), k8)

# LAW, for each ordinary module w that is right for p
def spirv.any(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: Spirv.Need(a, b, q, p), h2: Spirv.Need(a, b, q, p), h3: Spirv.Need(a, b, q, p), h4: Spirv.Need(a, b, q, p), rs: @+k: Nat -> R.Rights(w, p, k)) ->
  R.Right(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, R.Pair.pack(w, a, b), p):
  spirv.any.of(w, a, b, q, p, ds, known, h, h2, h3, h4, rs(18n))

# LAW, for the module of our own builder
def spirv(+m: Nat, +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, h: Spirv.Need(a, b, q, p), h2: Spirv.Need(a, b, q, p), h3: Spirv.Need(a, b, q, p), h4: Spirv.Need(a, b, q, p)) ->
  R.Right(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, R.Pair.pack(To.Module(m, p), a, b), p):
  spirv.any(To.Module(m, p), a, b, q, p, ds, known, h, h2, h3, h4, +k => To.built(m, p, k))
