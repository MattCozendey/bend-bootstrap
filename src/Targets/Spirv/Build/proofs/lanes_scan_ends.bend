# When a scan is at work, the machine is at its instruction
# =========================================================
#
# The words At.follow and At.copy behind the machine say what is left of a scan. LEMMA scan: after a turn at the marked instruction of Rt.scan the machine is at the same instruction, or both words are 0. LEMMA slide, LEMMA
# early: the two other marked turns leave them as they are. So at an instruction without the mark of Rt.scan, as the one that asks the host, no scan is at work, when each other turn leaves these words alone. It needs
# nothing of the memory: all of it is in the code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_law.bend as Kl
import ../../Machine/proofs/known_apart.bend as Ka
import ../../Machine/proofs/known_paths.bend as Kp
import ../../Machine/proofs/bulk_touched.bend as Bt
import ../../Machine/proofs/scan_ends.bend as Se
import ../../Link/proofs/turn_mem.bend as Tm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bulk.bend as Bk
import ./lanes_bulk_touches.bend as To

# x is the word that is not 0, a and b are those of the scan
def Words(+pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32) -> List<&2, U32>:
  [0, pc, To.Frame(g), Gr.U(To.First(g)), Gr.U(Sl.Slice.links(two)), x, a, b]

def Whole(+two: Nat) -> Data:
  Pc.Fits(Sl.Slice.size(two))

def links.fit(+two: Nat, f: Whole(two)) -> Pc.Fits(Nat.add(Sl.Slice.links(two), 128n)):
  +l = Sl.Slice.links(two)
  Nm.fits.le(Nu.n32(), Nat.add(l, 128n), Sl.Slice.size(two), Li.le([l], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.k{128n}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==}), f)

def fars(+pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32, +r: To.Room(g, two), +f: Whole(two)) -> Kn.Fars.hold(Se.Fars(), Words(pc, g, two, x, a, b)):
  +l = Sl.Slice.links(two)
  +q = Nat.sub(l, 16n)
  (Ka.apart(64n, 128n, 0n, l, Li.le([Nat.mul(32n, two)], Nil{}, Li.E.k{64n}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==}), links.fit(two, f)),
    (Ka.apart(8n, 128n, To.First(g), l, Li.le([g, q], [Li.Two{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.k{16n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.k{8n}}, Li.E.a{Li.E.k{16n}, Li.E.v{1n}}, (r, Unit{}), {==}), links.fit(two, f)), Unit{}))

# not 0, with the sums of known.bend
def not.zero(+x: U32, h: {U32.is_ne(x, 0) == True{} : Bool}) -> Kn.Yes(U32.is_ne(U32.add(U32.add(x, 0), 0), 0)):
  %To.zeros(x) : Kn.Yes(U32.is_ne(_, 0))
  h

def side.of(+w: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +k: U32, +x: U32, +a: U32, +b: U32, h: {U32.is_ne(x, 0) == True{} : Bool}, s: Kn.Side.holds(Bt.Side(k), w, To.Words(pc, g, two))) -> Kn.Side.holds(Se.Side(k), w, Words(pc, g, two, x, a, b)):
  match s:
    case Tuple{_, r}:
      ((not.zero(x, h), Unit{}), r)

def side(+w: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +k: U32, +x: U32, +a: U32, +b: U32, +h: {U32.is_ne(x, 0) == True{} : Bool}, c: To.Code(w, pc, k)) -> Kn.Side.holds(Se.Side(k), w, Words(pc, g, two, x, a, b)):
  side.of(w, pc, g, two, k, x, a, b, h, To.side(w, pc, g, two, k, c))

def vars(+zs: Gt.Vars(), +pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32, +f: La.Fits(zs), +h: To.Has(zs, pc, g, two), +on: La.V(zs, G.On(), 1)) -> Kn.Vars.hold(Se.Vars(), zs, Words(pc, g, two, x, a, b)):
  (To.some(zs, Ma.Next(), f, {==}), ((1, (on, Inl{{==}})), To.vars(zs, pc, g, two, f, h)))

# the word i behind the machine
def link(+w: Mm.Buffers, +two: Nat, +i: U32, +x: U32, h: S.Link.is(w, two, i, x)) -> {Me.Read(w, 0, U32.add(U32.add(Gr.U(Sl.Slice.links(two)), 0), i)) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), 0), Gr.U(Sl.Slice.links(two)), Gr.zero(Gr.U(Sl.Slice.links(two)))) : {Me.Read(w, 0, U32.add(_, i)) == Some{x} : Maybe<&2, U32>}
  h

def back(+w: Mm.Buffers, +two: Nat, +i: U32, +x: U32, h: {Me.Read(w, 0, U32.add(U32.add(Gr.U(Sl.Slice.links(two)), 0), i)) == Some{x} : Maybe<&2, U32>}) -> S.Link.is(w, two, i, x):
  %Gr.zero(Gr.U(Sl.Slice.links(two))) : {Me.Read(w, 0, U32.add(_, i)) == Some{x} : Maybe<&2, U32>}
  h

def cells(+w: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32, +fa: Kn.Fact, +fb: Kn.Fact, +ha: S.Link.is(w, two, G.At.follow(), a), +hb: S.Link.is(w, two, G.At.copy(), b), ia: Kn.Is(fa, a, Words(pc, g, two, x, a, b)), ib: Kn.Is(fb, b, Words(pc, g, two, x, a, b))) ->
  Kn.Cells.hold(Se.Cells(fa, fb), w, Words(pc, g, two, x, a, b)):
  ((a, (link(w, two, G.At.follow(), a, ha), ia)), ((b, (link(w, two, G.At.copy(), b, hb), ib)), Unit{}))

# a word of one known value
def got(+w: Mm.Buffers, +two: Nat, +i: U32, +x: U32, h: Sigma<&2, &2, U32, y => K.P2({Me.Read(w, 0, U32.add(U32.add(Gr.U(Sl.Slice.links(two)), 0), i)) == Some{y} : Maybe<&2, U32>}, Either<&2, &2, {y == x : U32}, Empty>)>) -> S.Link.is(w, two, i, x):
  match h:
    case Tuple{+y, Tuple{e, Inl{q}}}:
      %q : S.Link.is(w, two, i, _)
      back(w, two, i, y, e)
    case Tuple{+y, Tuple{_, Inr{z}}}:
      Empty.absurd(S.Link.is(w, two, i, x), z)

# What the turn does
# ------------------

def Runs(+zs: Gt.Vars(), +w: Mm.Buffers, +ws: Gt.Vars(), +w2: Mm.Buffers) -> Data:
  Gt.Runs(G.Group.turn(), 0, 0, zs, w, ws, w2)

# both words are 0, or the machine is at the scan
def Rests(+two: Nat, +pc: U32, +ws: Gt.Vars(), +w2: Mm.Buffers) -> Data:
  Either<&2, &2, La.V(ws, Ma.Pc(), pc), N.Scan.none(w2, two)>

def pc.of(+y: U32, +pc: U32, h: Either<&2, &2, {y == U32.add(U32.add(pc, 0), 0) : U32}, Empty>) -> {y == pc : U32}:
  match h:
    case Inl{e}:
      Equal.trans(U32, y, U32.add(U32.add(pc, 0), 0), pc, e, Equal.sym(U32, pc, U32.add(U32.add(pc, 0), 0), To.zeros(pc)))
    case Inr{z}:
      Empty.absurd({y == pc : U32}, z)

def at.pc(f: Kn.Fact, +pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32, +y: U32, h: Kn.Yes(Kp.Fact.same(f, Bt.Sym(1))), i: Kn.Is(f, y, Words(pc, g, two, x, a, b))) -> {y == pc : U32}:
  pc.of(y, pc, (%Kp.fact.same(f, Bt.Sym(1), h) : Kn.Is(_, y, Words(pc, g, two, x, a, b)); i))

def none.of(+w2: Mm.Buffers, +two: Nat, +pc: U32, +g: Nat, +x: U32, +a: U32, +b: U32, h: Kn.Cells.hold(Se.Cells(Bt.Num(0), Bt.Num(0)), w2, Words(pc, g, two, x, a, b))) -> N.Scan.none(w2, two):
  match h:
    case Tuple{c, Tuple{d, _}}:
      (got(w2, two, G.At.follow(), 0, c), got(w2, two, G.At.copy(), 0, d))

def both.zero(c: List<&2, Kn.Cell>, +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32, h: Kn.Yes(Kp.Cells.same(c, Se.Cells(Bt.Num(0), Bt.Num(0)))), i: Kn.Cells.hold(c, w2, Words(pc, g, two, x, a, b))) -> N.Scan.none(w2, two):
  none.of(w2, two, pc, g, x, a, b, (%Kp.cells.same(c, Se.Cells(Bt.Num(0), Bt.Num(0)), h) : Kn.Cells.hold(_, w2, Words(pc, g, two, x, a, b)); i))

def end.if(q: Bool, +v: Kl.Vars(), +c: Kl.Cells(), +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32, +e: {Kp.Fact.same(Kn.Vars.get(v, Ma.Pc()), Bt.Sym(1)) == q : Bool}, h: Kn.Yes(Bool.or(q, Kp.Cells.same(c, Se.Cells(Bt.Num(0), Bt.Num(0))))),
  s: Sigma<&2, &2, U32, y => {Me.At(U32, ws, Ma.Pc(), 0) == Some{y} : Maybe<&2, U32>}>, hv: Kn.Vars.hold(v, ws, Words(pc, g, two, x, a, b)), hc: Kn.Cells.hold(c, w2, Words(pc, g, two, x, a, b))) -> Rests(two, pc, ws, w2):
  match q s:
    case True{} Tuple{+y, +p}:
      Inl{(%at.pc(Kn.Vars.get(v, Ma.Pc()), pc, g, two, x, a, b, y, e, Kl.var.get(v, Ma.Pc(), ws, Words(pc, g, two, x, a, b), y, p, hv)) : La.V(ws, Ma.Pc(), _); p)}
    case False{} _:
      Inr{both.zero(c, w2, pc, g, two, x, a, b, h, hc)}

def end(p: Kn.Env, +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32, +h: Kn.Yes(Se.Env.ends(p)), s: Sigma<&2, &2, U32, y => {Me.At(U32, ws, Ma.Pc(), 0) == Some{y} : Maybe<&2, U32>}>, i: Kn.Env.holds(p, ws, w2, Words(pc, g, two, x, a, b))) -> Rests(two, pc, ws, w2):
  match p i:
    case Kn.Env{+v, +c} Tuple{hv, hc}:
      end.if(Kp.Fact.same(Kn.Vars.get(v, Ma.Pc()), Bt.Sym(1)), v, c, ws, w2, pc, g, two, x, a, b, {==}, h, s, hv, hc)

def ends(ps: Kp.Envs(), +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32, +h: Kn.Yes(Se.All.end(ps)), s: Sigma<&2, &2, U32, y => {Me.At(U32, ws, Ma.Pc(), 0) == Some{y} : Maybe<&2, U32>}>, i: Kp.Any(ps, ws, w2, Words(pc, g, two, x, a, b))) -> Rests(two, pc, ws, w2):
  match ps i:
    case Nil{} z:
      Empty.absurd(Rests(two, pc, ws, w2), z)
    case Con{+p, +rest} Inl{j}:
      end(p, ws, w2, pc, g, two, x, a, b, K.and.l(Se.Env.ends(p), Se.All.end(rest), h), s, j)
    case Con{+p, +rest} Inr{j}:
      ends(rest, ws, w2, pc, g, two, x, a, b, K.and.r(Se.Env.ends(p), Se.All.end(rest), h), s, j)

def Both(+w: Mm.Buffers, +two: Nat, +a: U32, +b: U32) -> Data:
  K.P2(S.Link.is(w, two, G.At.follow(), a), S.Link.is(w, two, G.At.copy(), b))

def sym(+w: Mm.Buffers, +two: Nat, +i: U32, +x: U32, h: Sigma<&2, &2, U32, y => K.P2({Me.Read(w, 0, U32.add(U32.add(Gr.U(Sl.Slice.links(two)), 0), i)) == Some{y} : Maybe<&2, U32>}, Either<&2, &2, {y == U32.add(U32.add(x, 0), 0) : U32}, Empty>)>) -> S.Link.is(w, two, i, x):
  match h:
    case Tuple{+y, Tuple{e, i2}}:
      %pc.of(y, x, i2) : S.Link.is(w, two, i, _)
      back(w, two, i, y, e)

def stay.of(+w2: Mm.Buffers, +two: Nat, +pc: U32, +g: Nat, +x: U32, +a: U32, +b: U32, h: Kn.Cells.hold(Se.Cells(Bt.Sym(6), Bt.Sym(7)), w2, Words(pc, g, two, x, a, b))) -> Both(w2, two, a, b):
  match h:
    case Tuple{c, Tuple{d, _}}:
      (sym(w2, two, G.At.follow(), a, c), sym(w2, two, G.At.copy(), b, d))

def stay(ps: Kp.Envs(), +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32, +h: Kn.Yes(Se.Cells.stay(ps)), i: Kp.Any(ps, ws, w2, Words(pc, g, two, x, a, b))) -> Both(w2, two, a, b):
  match ps i:
    case Nil{} z:
      Empty.absurd(Both(w2, two, a, b), z)
    case Con{Kn.Env{+v, +c}, +rest} Inl{Tuple{_, j}}:
      stay.of(w2, two, pc, g, x, a, b, (%Kp.cells.same(c, Se.Cells(Bt.Sym(6), Bt.Sym(7)), K.and.l(Kp.Cells.same(c, Se.Cells(Bt.Sym(6), Bt.Sym(7))), Se.Cells.stay(rest), h)) : Kn.Cells.hold(_, w2, Words(pc, g, two, x, a, b)); j))
    case Con{Kn.Env{+v, +c}, +rest} Inr{j}:
      stay(rest, ws, w2, pc, g, two, x, a, b, K.and.r(Kp.Cells.same(c, Se.Cells(Bt.Sym(6), Bt.Sym(7))), Se.Cells.stay(rest), h), j)

# the premises of a marked turn. k: 1 Slide, 2 Scan, 3 Go.early
def Starts(+zs: Gt.Vars(), +w: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +k: U32) -> Data:
  K.P2(K.P2(Bk.Sized(zs), To.Has(zs, pc, g, two)), K.P2(K.P2(La.V(zs, G.On(), 1), To.Code(w, pc, k)), K.P2(To.Room(g, two), Whole(two))))

def ran(+zs: Gt.Vars(), +w: Mm.Buffers, +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +k: U32, +x: U32, +a: U32, +b: U32, +fa: Kn.Fact, +fb: Kn.Fact, +qs: Kp.Envs(), p: Starts(zs, w, pc, g, two, k), +nx: {U32.is_ne(x, 0) == True{} : Bool}, +ha: S.Link.is(w, two, G.At.follow(), a), +hb: S.Link.is(w, two, G.At.copy(), b),
  +ia: Kn.Is(fa, a, Words(pc, g, two, x, a, b)), +ib: Kn.Is(fb, b, Words(pc, g, two, x, a, b)), +q: {Se.Ends(k, fa, fb) == Some{qs} : Kp.Ends()}, +run: Runs(zs, w, ws, w2)) -> Kp.Any(qs, ws, w2, Words(pc, g, two, x, a, b)):
  match p:
    case Tuple{Tuple{+z, +h}, Tuple{Tuple{+on, +c}, Tuple{+r, +f}}}:
      K.p2.fst(Kp.Any(qs, ws, w2, Words(pc, g, two, x, a, b)), Tm.Same(w, w2, 3),
        Kp.code(G.Group.turn(), 0, 0, [Kn.Env{Se.Vars(), Se.Cells(fa, fb)}], Se.Fars(), Se.Side(k), [Ma.Next(), Ma.Pc()], 61, zs, w, Words(pc, g, two, x, a, b), Me.St{ws, w2}, qs, run, q,
          Inl{(vars(zs, pc, g, two, x, a, b, Bk.fits(zs, z), h, on), cells(w, pc, g, two, x, a, b, fa, fb, ha, hb, ia, ib))}, fars(pc, g, two, x, a, b, r, f), side(w, pc, g, two, k, x, a, b, nx, c)))

def pc.some(+zs: Gt.Vars(), +w: Mm.Buffers, +ws: Gt.Vars(), +w2: Mm.Buffers, +z: Bk.Sized(zs), +run: Runs(zs, w, ws, w2)) -> Sigma<&2, &2, U32, y => {Me.At(U32, ws, Ma.Pc(), 0) == Some{y} : Maybe<&2, U32>}>:
  Ts.some(ws, Ma.Pc(), 0, La.fits.has(ws, Ma.Pc(), Bk.fits(ws, Bk.sized.run(zs, w, ws, w2, z, run)), {==}))

def by(m: Kp.Ends(), +k: U32, +fa: Kn.Fact, +fb: Kn.Fact, +zs: Gt.Vars(), +w: Mm.Buffers, +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +x: U32, +a: U32, +b: U32, +e: {Se.Ends(k, fa, fb) == m : Kp.Ends()}, +o: Kn.Yes(Se.End(m)), +p: Starts(zs, w, pc, g, two, k), +nx: {U32.is_ne(x, 0) == True{} : Bool},
  +ha: S.Link.is(w, two, G.At.follow(), a), +hb: S.Link.is(w, two, G.At.copy(), b), +ia: Kn.Is(fa, a, Words(pc, g, two, x, a, b)), +ib: Kn.Is(fb, b, Words(pc, g, two, x, a, b)), +run: Runs(zs, w, ws, w2)) -> Rests(two, pc, ws, w2):
  match m:
    case None{}:
      K.ff(Rests(two, pc, ws, w2), o)
    case Some{+qs}:
      ends(qs, ws, w2, pc, g, two, x, a, b, o, pc.some(zs, w, ws, w2, K.p2.fst(Bk.Sized(zs), To.Has(zs, pc, g, two), K.p2.fst(K.P2(Bk.Sized(zs), To.Has(zs, pc, g, two)), K.P2(K.P2(La.V(zs, G.On(), 1), To.Code(w, pc, k)), K.P2(To.Room(g, two), Whole(two))), p)), run),
        ran(zs, w, ws, w2, pc, g, two, k, x, a, b, fa, fb, qs, p, nx, ha, hb, ia, ib, e, run))

def by.stay(m: Kp.Ends(), +k: U32, +zs: Gt.Vars(), +w: Mm.Buffers, +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +a: U32, +b: U32, +e: {Se.Ends(k, Bt.Sym(6), Bt.Sym(7)) == m : Kp.Ends()}, +o: Kn.Yes(Se.Stay(m)), +p: Starts(zs, w, pc, g, two, k), h: Both(w, two, a, b), +run: Runs(zs, w, ws, w2)) -> Both(w2, two, a, b):
  match m h:
    case None{} _:
      K.ff(Both(w2, two, a, b), o)
    case Some{+qs} Tuple{+ha, +hb}:
      stay(qs, ws, w2, pc, g, two, 1, a, b, o, ran(zs, w, ws, w2, pc, g, two, k, 1, a, b, Bt.Sym(6), Bt.Sym(7), qs, p, {==}, ha, hb, Inl{To.zeros(a)}, Inl{To.zeros(b)}, e, run))

def ne.if(q: Bool, +a: U32, +e: {U32.is_eq(a, 0) == q : Bool}, h: {Bool.not(q) == False{} : Bool}) -> {a == 0 : U32}:
  match q:
    case True{}:
      No.eq.of(a, 0, e)
    case False{}:
      K.ft({a == 0 : U32}, h)

def is.zero(+a: U32, h: {U32.is_ne(a, 0) == False{} : Bool}) -> {a == 0 : U32}:
  ne.if(U32.is_eq(a, 0), a, {==}, h)

def follow.if(q: Bool, +zs: Gt.Vars(), +w: Mm.Buffers, +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +a: U32, +b: U32, +e: {U32.is_ne(a, 0) == q : Bool}, +zb: {b == 0 : U32}, +p: Starts(zs, w, pc, g, two, 2), +ha: S.Link.is(w, two, G.At.follow(), a), +hb: S.Link.is(w, two, G.At.copy(), b), +run: Runs(zs, w, ws, w2)) -> Rests(two, pc, ws, w2):
  match q:
    case True{}:
      by(Se.Ends(2, Bt.Sym(5), Bt.Num(0)), 2, Bt.Sym(5), Bt.Num(0), zs, w, ws, w2, pc, g, two, a, a, b, {==}, Se.follows(), p, e, ha, hb, Inl{To.zeros(a)}, Inl{zb}, run)
    case False{}:
      by(Se.Ends(2, Bt.Num(0), Bt.Num(0)), 2, Bt.Num(0), Bt.Num(0), zs, w, ws, w2, pc, g, two, 1, a, b, {==}, Se.looks(), p, {==}, ha, hb, Inl{is.zero(a, e)}, Inl{zb}, run)

def copy.if(q: Bool, +zs: Gt.Vars(), +w: Mm.Buffers, +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +a: U32, +b: U32, +e: {U32.is_ne(b, 0) == q : Bool}, +p: Starts(zs, w, pc, g, two, 2), +ha: S.Link.is(w, two, G.At.follow(), a), +hb: S.Link.is(w, two, G.At.copy(), b), +run: Runs(zs, w, ws, w2)) -> Rests(two, pc, ws, w2):
  match q:
    case True{}:
      by(Se.Ends(2, Kn.Fact.none{}, Bt.Sym(5)), 2, Kn.Fact.none{}, Bt.Sym(5), zs, w, ws, w2, pc, g, two, b, a, b, {==}, Se.copies(), p, e, ha, hb, Unit{}, Inl{To.zeros(b)}, run)
    case False{}:
      follow.if(U32.is_ne(a, 0), zs, w, ws, w2, pc, g, two, a, b, {==}, is.zero(b, e), p, ha, hb, run)

# LEMMA. a and b: what the words are before the turn
def scan(+zs: Gt.Vars(), +w: Mm.Buffers, +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +a: U32, +b: U32, +p: Starts(zs, w, pc, g, two, 2), h: Both(w, two, a, b), +run: Runs(zs, w, ws, w2)) -> Rests(two, pc, ws, w2):
  match h:
    case Tuple{+ha, +hb}:
      copy.if(U32.is_ne(b, 0), zs, w, ws, w2, pc, g, two, a, b, {==}, p, ha, hb, run)

# LEMMA
def slide(+zs: Gt.Vars(), +w: Mm.Buffers, +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +a: U32, +b: U32, +p: Starts(zs, w, pc, g, two, 1), +h: Both(w, two, a, b), +run: Runs(zs, w, ws, w2)) -> Both(w2, two, a, b):
  by.stay(Se.Ends(1, Bt.Sym(6), Bt.Sym(7)), 1, zs, w, ws, w2, pc, g, two, a, b, {==}, Se.slides(), p, h, run)

# LEMMA
def early(+zs: Gt.Vars(), +w: Mm.Buffers, +ws: Gt.Vars(), +w2: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +a: U32, +b: U32, +p: Starts(zs, w, pc, g, two, 3), +h: Both(w, two, a, b), +run: Runs(zs, w, ws, w2)) -> Both(w2, two, a, b):
  by.stay(Se.Ends(3, Bt.Sym(6), Bt.Sym(7)), 3, zs, w, ws, w2, pc, g, two, a, b, {==}, Se.starts(), p, h, run)
