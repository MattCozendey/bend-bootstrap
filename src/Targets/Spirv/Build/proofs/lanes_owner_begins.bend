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
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/width_text.bend as W
import ../../Machine/proofs/writes.bend as Wr
import ./lanes_first.bend as Fi
import ./lanes_first_writes.bend as Fw
import ./lanes_idle_apart.bend as Ap
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_lane.bend as Lo2
import ./lanes_idle_law.bend as Il
import ./lanes_idle_ready.bend as Rd
import ./lanes_idle_slice.bend as Is
import ./lanes_idle_words.bend as Wd
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_make_words.bend as Mw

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

def echoed.of(+vs: Xs(), +bs: Mm.Buffers, +i: U32, +j: U32, h: Ends(vs, bs, i, j)) -> Hp.Ex(Mm.Buffers, cs => Run(vs, bs, cs)):
  match h:
    case Tuple{+cs, Tuple{+run, _}}:
      (cs, run)

# LEMMA
def echoed(+vs: Xs(), +two: Nat, +b: Bool, +bs: Mm.Buffers, k: Knows(vs, two, b), +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), h: Asks(two, bs)) -> Hp.Ex(Mm.Buffers, cs => Run(vs, bs, cs)):
  echoed.of(vs, bs, 3, 4, ends(vs, two, b, bs, 3, 4, k, fi, ({==}, {==}), {==}, h))

# Both
# ----

# from bs, the clock gives cs, and the echo ds
def Began(+two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Gc.And(Ck.Put(bs, cs, two, 0n), Gc.And(Run(vs, cs, ds), Gc.And(Knows(vs, two, b), Asks(two, cs))))

# the three words of control that they write
def Three() -> V.Cells():
  [V.Cell{1n, 23, Ar.Num{0}}, V.Cell{1n, 104, Ar.Num{0}}, V.Cell{1n, 105, Ar.Num{0}}]

def kept.run(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +j: U32, +run: Run(vs, bs, cs), h: Ends(vs, bs, i, j)) -> Ce.Kept(bs, cs, i, j):
  match h:
    case Tuple{+ds, Tuple{+go, +k}}:
      %Pu.bufs(vs, ds, vs, cs, K.some.inj(Me.St, Me.St{vs, ds}, Me.St{vs, cs}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{vs, ds}}, Me.Code.run(G.Group.slice(G.Echo()), 0, 0, 0, vs, bs), Some{Me.St{vs, cs}}, Equal.sym(Maybe<&2, Me.St>, Me.Code.run(G.Group.slice(G.Echo()), 0, 0, 0, vs, bs), Some{Me.St{vs, ds}}, go), run))) : Ce.Kept(bs, _, i, j)
      k

def then(+bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +i: U32, +j: U32, a: Ce.Kept(bs, cs, i, j), b: Ce.Kept(cs, ds, i, j)) -> Ce.Kept(bs, ds, i, j):
  match a b:
    case Tuple{+a1, +a2} Tuple{+b1, +b2}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(ds, i, j), Me.Read(cs, i, j), Me.Read(bs, i, j), b1, a1), Equal.trans(Maybe<&2, U32>, Wr.Size(ds, i), Wr.Size(cs, i), Wr.Size(bs, i), b2, a2))

def clock.kept(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +j: U32, +h: {Wr.Apart(0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, 23), i, j) == True{} : Bool}, p: Ck.Put(bs, cs, two, 0n)) -> Ce.Kept(bs, cs, i, j):
  match p:
    case Tuple{+y, +w}:
      +g = {(%Ln.place(two, 0n, Ln.Halves(two), 23n, Ln.halves(two)) : {Wr.Apart(0, _, i, j) == True{} : Bool}; h) : {Wr.Apart(0, Gr.U(Ck.Clock(two, 0n)), i, j) == True{} : Bool}}
      (Wr.other(bs, 0, Gr.U(Ck.Clock(two, 0n)), y, cs, i, j, w, g), Wr.size(bs, 0, Gr.U(Ck.Clock(two, 0n)), y, cs, i, w))

# LEMMA. Each other word, but those of the records, is as before
def kept(+two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +i: U32, +j: U32, +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), m: R.Miss(Three(), Ln.Areas(Ln.Halves(two)), 0, i, j), +ni: {U32.is_eq(i, 1) == False{} : Bool}, h: Began(two, b, vs, bs, cs, ds)) -> Ce.Kept(bs, ds, i, j):
  match m h:
    case Tuple{+m0, Tuple{+m1, Tuple{+m2, _}}} Tuple{+p, Tuple{+run, Tuple{+k, +a}}}:
      then(bs, cs, ds, i, j, clock.kept(two, bs, cs, i, j, m0, p), kept.run(vs, cs, ds, i, j, run, ends(vs, two, b, cs, i, j, k, fi, (m1, m2), ni, a)))

def same(+bs: Mm.Buffers, +ds: Mm.Buffers, +i: U32, +j: U32, h: Ce.Kept(bs, ds, i, j)) -> {Me.Read(ds, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}:
  match h:
    case Tuple{+e, _}:
      e

# a word that stays has the value that it had
def still(+bs: Mm.Buffers, +ds: Mm.Buffers, +i: U32, +j: U32, +x: U32, k: Ce.Kept(bs, ds, i, j), h: {Me.Read(bs, i, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(ds, i, j) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(ds, i, j), Me.Read(bs, i, j), Some{x}, same(bs, ds, i, j, k), h)

# Words of the first slice
# ------------------------

def Others(ps: V.Cells(), +rs: Ar.Areas()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{+r, +q, _}, rest}:
      (Nat.is_lt(r, 2n) && Ar.Has(rs, r, q)) && (Mw.Free(Three(), r, q, rs) && Others(rest, rs))

def cell(+two: Nat, +r: Nat, +q: U32, +x: U32, +bs: Mm.Buffers, +ds: Mm.Buffers, +hr: {Nat.is_lt(r, 2n) == True{} : Bool}, k: Ce.Kept(bs, ds, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, q)), h: V.Holds(r, q, x, Ln.Areas(Ln.Halves(two)), 0, bs)) -> V.Holds(r, q, x, Ln.Areas(Ln.Halves(two)), 0, ds):
  match k h:
    case Tuple{+k1, _} Tuple{+e, +g}:
      +rs = Ln.Areas(Ln.Halves(two))
      (Equal.trans(Maybe<&2, U32>, Me.Read(ds, Ar.Buf(rs, r), Ar.Addr(rs, 0, r, q)), Me.Read(bs, Ar.Buf(rs, r), Ar.Addr(rs, 0, r, q)), Some{x},
        (%Equal.sym(U32, Ar.Buf(rs, r), 0, Ap.buf(two, r, hr)) : {Me.Read(ds, _, Ar.Addr(rs, 0, r, q)) == Me.Read(bs, _, Ar.Addr(rs, 0, r, q)) : Maybe<&2, U32>}; k1), e), g)

# LEMMA
def cells(ps: V.Cells(), +two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), +o: {Others(ps, Ln.Areas(Ln.Halves(two))) == True{} : Bool}, +m: Began(two, b, vs, bs, cs, ds), h: V.All(ps, Ln.Areas(Ln.Halves(two)), 0, bs)) -> V.All(ps, Ln.Areas(Ln.Halves(two)), 0, ds):
  match ps o h:
    case Nil{} _ _:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest} +o Tuple{+a, more}:
      +rs = Ln.Areas(Ln.Halves(two))
      +o1 = K.and.l(Nat.is_lt(r, 2n) && Ar.Has(rs, r, q), Mw.Free(Three(), r, q, rs) && Others(rest, rs), o)
      +o2 = K.and.r(Nat.is_lt(r, 2n) && Ar.Has(rs, r, q), Mw.Free(Three(), r, q, rs) && Others(rest, rs), o)
      +hr = K.and.l(Nat.is_lt(r, 2n), Ar.Has(rs, r, q), o1)
      (cell(two, r, q, Ar.Real(v, rs), bs, ds, hr, kept(two, b, vs, bs, cs, ds, 0, Ar.Addr(rs, 0, r, q), fi, Mw.misses(Three(), r, q, rs, fi, K.and.r(Nat.is_lt(r, 2n), Ar.Has(rs, r, q), o1), Ap.buf(two, r, hr), K.and.l(Mw.Free(Three(), r, q, rs), Others(rest, rs), o2)), {==}, m), a),
        cells(rest, two, b, vs, bs, cs, ds, fi, K.and.r(Mw.Free(Three(), r, q, rs), Others(rest, rs), o2), m, more))

# The boards of all lanes
# -----------------------

# LEMMA
def slot(l: Nat, +two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +x: U32, +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), +f: Fw.Fit(two), +h6: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n), +g: {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, Gr.U(i)) == True{} : Bool}, +fr: {Mw.Free(Three(), 1n, Gr.U(i), Ln.Areas(Ln.Halves(two))) == True{} : Bool}, +m: Began(two, b, vs, bs, cs, ds), h: Bt.Slot.is(bs, two, l, i, x)) -> Bt.Slot.is(ds, two, l, i, x):
  match l:
    case 0n:
      +rs = Ln.Areas(Ln.Halves(two))
      +a = Ar.Addr(rs, 0, 1n, Gr.U(i))
      +y = Gr.U(Nat.add(Sl.Slice.links(two), i))
      still(bs, ds, 0, y, x, (%Equal.sym(U32, y, a, Fw.link.at(two, i)) : Ce.Kept(bs, ds, 0, _); kept(two, b, vs, bs, cs, ds, 0, a, fi, Mw.misses(Three(), 1n, Gr.U(i), rs, fi, g, {==}, fr), {==}, m)), h)
    case 1n+(+p):
      +j = Nat.add(Sl.Slice.links(two), i)
      still(bs, ds, 0, Fw.At(two, 1n+p, j), x, kept(two, b, vs, bs, cs, ds, 0, Fw.At(two, 1n+p, j), fi, Fw.miss(Three(), two, 1n+p, j, f, K.le.of_zero(p), h6, Sl.link.word(two, i, hi), {==}), {==}, m), h)

# LEMMA
def shown(xs: Xs(), +l: Nat, +two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +c: Bool, +e: U32, +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), +f: Fw.Fit(two), +h6: Li.Le(Nat.add(List.length(&2, U32, xs), l), 64n), +hi: Li.Le(1n+Bt.Place(c, 0n), 128n), +g: {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, Gr.U(Bt.Place(c, 0n))) == True{} : Bool}, +fr: {Mw.Free(Three(), 1n, Gr.U(Bt.Place(c, 0n)), Ln.Areas(Ln.Halves(two))) == True{} : Bool}, +m: Began(two, b, vs, bs, cs, ds), h: Bt.Shown(xs, l, bs, two, c, e)) -> Bt.Shown(xs, l, ds, two, c, e):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{(+w, (+a, +z)), t}:
      +n = List.length(&2, U32, rest)
      ((w, (slot(l, two, b, vs, bs, cs, ds, Bt.Place(c, 0n), w, fi, f, K.le.trans(1n+l, 1n+Nat.add(n, l), 64n, K.le.right(n, l), h6), hi, g, fr, m, a), z)),
        shown(rest, 1n+l, two, b, vs, bs, cs, ds, c, e, fi, f, (%Li.lineq([n, l], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}) : Li.Le(_, 64n); h6), hi, g, fr, m, t))
