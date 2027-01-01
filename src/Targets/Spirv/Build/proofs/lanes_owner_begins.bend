import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/echo.bend as Ec
import ../../Machine/proofs/echo_text.bend as E
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lane_opens.bend as Op
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/width_text.bend as W
import ../../Machine/proofs/writes.bend as Wr
import ./lanes_first.bend as Fi
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_lane.bend as Lo2
import ./lanes_idle_law.bend as Il
import ./lanes_idle_ready.bend as Rd
import ./lanes_idle_slice.bend as Is
import ./lanes_idle_words.bend as Wd
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M

# The first lane writes its clock and says its word again
# =======================================================
#
# What ./lanes_lane_first.bend asks of the memory, from Fits of ./lanes_main.bend: the clock can be written, and Echo of ../../Machine/group.bend runs, with no other word than its own two and the half of the record.

def Xs() -> Data:
  List<&2, U32>

# The host
# --------

def fit(+two: Nat, +w: Nat, +n: Nat, +size: U32, +k: Nat, +bs: Mm.Buffers, h: M.Fits(M.Disp{n, size, k}, two, w, bs)) -> Rd.Fit(bs, two, size):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{+sz, +fz}, Tuple{+room, _}}}}:
      +a = Nat.mul(64n, Sl.Slice.size(two))
      +le = K.le.trans(a, Nat.add(a, 64n), U32.to_nat(size), K.le.add(a, 64n), room)
      ((sz, (le, Nu.fits.le(Nm.n30(), a, U32.to_nat(size), le, fz))), (room, fz))

# The clock
# ---------

def Clocked(+n: Nat, +two: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Hp.Ex(Mm.Buffers, cs => Gc.And(Bt.Slot.is(bs, two, 0n, 23n, x), {Bt.Hold.go(bs, two, 0n, 23n, Op.Clock(W.Wide(n), 0n, x)) == Some{cs} : Maybe<&2, Mm.Buffers>})))

def clocked.can(+n: Nat, +two: Nat, +bs: Mm.Buffers, +x: U32, +hx: Bt.Slot.is(bs, two, 0n, 23n, x), c: Wr.Can(bs, 0, Gr.U(Ck.Clock(two, 0n)), Op.Clock(W.Wide(n), 0n, x))) -> Clocked(n, two, bs):
  match c:
    case Tuple{+cs, +go}:
      (x, (cs, (hx, go)))

def clocked.at(+n: Nat, +two: Nat, +bs: Mm.Buffers, +size: U32, +f: Fi.Fine(bs, two, size), +hc: Gc.Le(1n+Ck.Clock(two, 0n), Nat.mul(64n, Sl.Slice.size(two))), h: Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, 0n, 23n, x)>) -> Clocked(n, two, bs):
  match h:
    case Tuple{+x, +hx}:
      clocked.can(n, two, bs, x, hx, Wr.can(bs, 0, Gr.U(Ck.Clock(two, 0n)), Op.Clock(W.Wide(n), 0n, x), Lo2.there(bs, two, size, Ck.Clock(two, 0n), f, hc)))

# LEMMA
def clocked(+n: Nat, +two: Nat, +bs: Mm.Buffers, +size: U32, +f: Rd.Fit(bs, two, size)) -> Clocked(n, two, bs):
  +g = Rd.fit.fine(bs, two, size, f)
  +hc = Is.inside(0n, two, Nat.add(Sl.Slice.links(two), 23n), {==}, Wd.links.in(two, 23n, {==}))
  clocked.at(n, two, bs, size, g, hc, Fi.read(bs, two, size, Ck.Clock(two, 0n), g, hc))

# The echo
# --------

def Rs(+two: Nat, +id: Nat) -> Ar.Areas():
  E.Areas(Ln.Halves(two), id)

# what the lane finds: nothing to say, or the word of the bank c of the record id
def Asks(+two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Hp.Ex(U32, y => V.All(E.Silent.words(y), E.Silent.areas(Ln.Halves(two)), 0, bs)),
    Hp.Ex(Nat, id => Hp.Ex(Bool, c => Hp.Ex(U32, x => Hp.Ex(U32, u0 => Hp.Ex(U32, u1 => Gc.And(Ar.Areas.fine(Rs(two, id)), V.All(E.Words(E.Owes(Some{c}), x, u0, u1), Rs(two, id), 0, bs))))))))

# what it must know
def Knows(+vs: Xs(), +two: Nat, +b: Bool) -> Data:
  Gc.And(L.Room(vs), Gc.And(Bt.Vars.has(vs, G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two)))), Gc.And(Bt.Vars.has(vs, G.Base(), 0), Bt.Vars.has(vs, G.Bank(), Me.Bit(b)))))

def Run(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  {Me.Code.run(G.Group.slice(G.Echo()), 0, 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}

# the word j of the buffer i is none of its two words of control
def Aside(+two: Nat, +i: U32, +j: U32) -> Data:
  Gc.And({Wr.Apart(0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, 104), i, j) == True{} : Bool}, {Wr.Apart(0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, 105), i, j) == True{} : Bool})

def Ends(+vs: Xs(), +bs: Mm.Buffers, +i: U32, +j: U32) -> Data:
  Hp.Ex(Mm.Buffers, cs => Gc.And(Run(vs, bs, cs), Ce.Kept(bs, cs, i, j)))

def ended(+m: Maybe<&2, Me.St>, +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: Ar.Areas(), +i: U32, +j: U32, h: R.Ends(m, R.State{Nil{}, ps}, vs, fs, bs, rs, 0, i, j)) -> Hp.Ex(Mm.Buffers, cs => Gc.And({m == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, Ce.Kept(bs, cs, i, j))):
  match h:
    case Tuple{+cs, Tuple{+run, Tuple{_, Tuple{_, +k}}}}:
      (cs, (run, k))

def after(c: Bool, b: Bool, +m: Maybe<&2, Me.St>, +vs: Xs(), +fs: V.Facts(), +x: U32, +u0: U32, +u1: U32, +bs: Mm.Buffers, +rs: Ar.Areas(), +i: U32, +j: U32, h: R.Ends(m, E.After(Some{c}, b, x, u0, u1), vs, fs, bs, rs, 0, i, j)) -> Hp.Ex(Mm.Buffers, cs => Gc.And({m == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, Ce.Kept(bs, cs, i, j))):
  match c b:
    case True{} True{}:
      ended(m, vs, fs, E.Words(E.Owes(Some{True{}}), x, u0, u1), bs, rs, i, j, h)
    case True{} False{}:
      ended(m, vs, fs, E.Words(Ar.Num{0}, x, u0, x), bs, rs, i, j, h)
    case False{} True{}:
      ended(m, vs, fs, E.Words(Ar.Num{0}, x, x, u1), bs, rs, i, j, h)
    case False{} False{}:
      ended(m, vs, fs, E.Words(E.Owes(Some{False{}}), x, u0, u1), bs, rs, i, j, h)

def either(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {a || b == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ft({b == True{} : Bool}, Equal.sym(Bool, False{}, True{}, h))

# LEMMA. Echo comes to its end, and leaves the word j of the buffer i, which is not the one of the records
def ends(+vs: Xs(), +two: Nat, +b: Bool, +bs: Mm.Buffers, +i: U32, +j: U32, k: Knows(vs, two, b), +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), n: Aside(two, i, j), +ni: {U32.is_eq(i, 1) == False{} : Bool}, h: Asks(two, bs)) -> Ends(vs, bs, i, j):
  match k n h:
    case Tuple{+ro, Tuple{+h1, Tuple{+h2, +h3}}} Tuple{+n1, +n2} Inl{Tuple{+y, +al}}:
      ended(Me.Code.run(G.Group.slice(G.Echo()), 0, 0, 0, vs, bs), vs, E.Facts(0, b), E.Silent.words(y), bs, E.Silent.areas(Ln.Halves(two)), i, j,
        Ec.silent()(vs)(bs)(Ln.Halves(two))(0)(0)(b)(y)(i)(j)(fi)(ro)((h1, (h2, (h3, Unit{}))))(al)((n1, (n2, Unit{}))))
    case Tuple{+ro, Tuple{+h1, Tuple{+h2, +h3}}} Tuple{+n1, +n2} Inr{Tuple{+id, Tuple{+c, Tuple{+x, Tuple{+u0, Tuple{+u1, Tuple{+f3, +al}}}}}}}:
      +no = {(%Equal.sym(Bool, U32.is_eq(i, 1), False{}, ni) : {Bool.not(_) == True{} : Bool}; {==}) : {Bool.not(U32.is_eq(i, 1)) == True{} : Bool}}
      after(c, b, Me.Code.run(G.Group.slice(G.Echo()), 0, 0, 0, vs, bs), vs, E.Facts(0, b), x, u0, u1, bs, Rs(two, id), i, j,
        Ec.proven()(vs)(bs)(Ln.Halves(two))(id)(0)(0)(b)(Some{c})(x)(u0)(u1)(i)(j)(f3)(ro)((h1, (h2, (h3, Unit{}))))(al)((n1, (n2, (either(Bool.not(U32.is_eq(i, 1)), Bool.not(U32.is_eq(j, Ar.Addr(Rs(two, id), 0, 2n, 2))), no), (either(Bool.not(U32.is_eq(i, 1)), Bool.not(U32.is_eq(j, Ar.Addr(Rs(two, id), 0, 2n, 3))), no), Unit{}))))))
