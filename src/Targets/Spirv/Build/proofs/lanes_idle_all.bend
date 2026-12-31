import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/frames.bend as Fr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_pass.bend as Ip
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/idle_start.bend as Is
import ../../Machine/proofs/idle_begin.bend as Ib
import ../../Machine/proofs/epoch.bend as Ep
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/park_pass.bend as Pp
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_idle_board.bend as Rb
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_apart.bend as Ap
import ./lanes_idle_words.bend as Wd
import ./lanes_first.bend as Fi
import ./lanes_idle_new.bend as Nw
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_shows.bend as Sh2
import ./lanes_idle_ready.bend as Rd
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_lane.bend as Lo2
import ../../Machine/proofs/only_control.bend as Oc
import ../../Machine/proofs/group_control.bend as Gc2
import ./lanes_idle_prelude.bend as Pe
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_run.bend as Bu

# A lane without work in the memory with control and the code of the program alone
# ===============================================================================
#
# What the state says of the lane is of these two buffers. So the lane comes to its end there, and with all buffers it does the same and leaves the others the very same (../../Machine/proofs/group_control.bend).

def Xs() -> Data:
  List<&2, U32>

# cs has the control and the code of bs
def Like(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  K.P2({Mm.Buffers.at(cs, 0) == Mm.Buffers.at(bs, 0) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>})

def like.back(+bs: Mm.Buffers, +cs: Mm.Buffers, h: Like(bs, cs)) -> Like(cs, bs):
  match h:
    case Tuple{+a, +b}:
      (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 0), Mm.Buffers.at(bs, 0), a), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), b))

def only(+m: Mm.Buffers) -> Like(m, Oc.Only(m)):
  (Oc.two.first(Mm.Buffers.at(m, 0), Mm.Buffers.at(m, 3)), Oc.two.last(Mm.Buffers.at(m, 0), Mm.Buffers.at(m, 3)))

def word(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, e: {Mm.Buffers.at(cs, b) == Mm.Buffers.at(bs, b) : Maybe<&2, Mm.Buffer>}) -> {Me.Read(cs, b, j) == Me.Read(bs, b, j) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, j)), Mm.Buffers.at(cs, b), Mm.Buffers.at(bs, b), e)

def size(+bs: Mm.Buffers, +cs: Mm.Buffers, p: Like(bs, cs)) -> {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}:
  match p:
    case Tuple{+a, _}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Wr.Size.of(m), Mm.Buffers.at(cs, 0), Mm.Buffers.at(bs, 0), a)

def kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +p: Like(bs, cs)) -> Ce.Kept(bs, cs, 0, j):
  (word(bs, cs, 0, j, K.p2.fst({Mm.Buffers.at(cs, 0) == Mm.Buffers.at(bs, 0) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, p)), size(bs, cs, p))

def slot(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +p: Like(bs, cs), +q: Nat, +i: Nat, +x: U32, h: Bt.Slot.is(bs, two, q, i, x)) -> Bt.Slot.is(cs, two, q, i, x):
  +j = Gr.U(Nat.add(Nat.mul(q, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)))
  Nw.read.kept(bs, cs, j, j, x, {==}, kept(bs, cs, j, p), h)

def get(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +p: Like(bs, cs), +r: Nat, +i: U32) -> {Ls.Get(cs, two, l, r, i) == Ls.Get(bs, two, l, r, i) : U32}:
  +a = Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), r, i)
  Ck.same.get(bs, cs, a, a, {==}, kept(bs, cs, a, p))

def code(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +x: U32, p: Like(bs, cs), h: {Me.Read(bs, 3, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, 3, i) == Some{x} : Maybe<&2, U32>}:
  match p:
    case Tuple{_, +e}:
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 3, i), Me.Read(bs, 3, i), Some{x}, word(bs, cs, 3, i, e), h)

def control(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +x: U32, +p: Like(bs, cs), h: {Me.Read(bs, 0, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, 0, i) == Some{x} : Maybe<&2, U32>}:
  Nw.read.kept(bs, cs, i, i, x, {==}, kept(bs, cs, i, p), h)

def host(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Like(bs, cs), h: Lo2.Host(n, size, two, bs)) -> Lo2.Host(n, size, two, cs):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+c, +d}}}:
      (a, (b, (c, code(bs, cs, 4, Gr.U(two), p, d))))

def fit(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +z: U32, +p: Like(bs, cs), h: Rd.Fit(bs, two, z)) -> Rd.Fit(cs, two, z):
  Ck.fit(bs, cs, two, z, size(bs, cs, p), h)

def bank(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +p: Like(bs, cs), +b: Bool, h: Bn.Bank.of(bs, two, b, l)) -> Bn.Bank.of(cs, two, b, l):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{+sx, Tuple{+sy, +e}}}}:
      (x, (y, (slot(bs, cs, two, l, p, l, 48n, x, sx), (slot(bs, cs, two, l, p, 0n, Nat.add(90n, Bn.Class(l)), y, sy), e))))

def told(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +p: Like(bs, cs), +b: Bool, +e: U32, +u: Nat, h: Rd.Told(bs, two, b, e, u)) -> Rd.Told(cs, two, b, e, u):
  match h:
    case Tuple{+t1, Tuple{+t2, +t3}}:
      (slot(bs, cs, two, l, p, 0n, Nat.add(50n, A.One(b)), e, t1), (slot(bs, cs, two, l, p, 0n, Nat.add(52n, A.One(b)), 0, t2), slot(bs, cs, two, l, p, 0n, Nat.add(82n, A.One(b)), Gr.U(u), t3)))

def shown(xs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +p: Like(bs, cs), +q: Nat, +b: Bool, +e: U32, h: Bt.Shown(xs, q, bs, two, b, e)) -> Bt.Shown(xs, q, cs, two, b, e):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{(+y, Tuple{+hy, ex}), more}:
      ((y, (slot(bs, cs, two, l, p, q, Bt.Place(b, 0n), y, hy), ex)), shown(rest, bs, cs, two, l, p, 1n+q, b, e, more))

def boards(+xs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +p: Like(bs, cs), +b: Bool, +e: U32, +u: Nat, +wn: Nat, h: Rd.Boards(xs, bs, two, b, e, u, wn)) -> Rd.Boards(xs, cs, two, b, e, u, wn):
  match h:
    case Tuple{+ln, Tuple{+ca, +sh}}:
      (ln, (ca, shown(xs, bs, cs, two, l, p, 0n, b, e, sh)))

def ages(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +p: Like(bs, cs), +e: U32, h: Rd.Ages(bs, two, l, e)) -> Rd.Ages(cs, two, l, e):
  match h:
    case Inl{+ne}:
      Inl{(%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 47), Ls.Get(bs, two, l, 1n, 47), get(bs, cs, two, l, p, 1n, 47)) : {U32.is_ne(e, _) == True{} : Bool}; ne)}
    case Inr{Tuple{+ee, Tuple{+z45, Tuple{+z44, Tuple{+z17, Tuple{+z104, Inl{+hf}}}}}}}:
      Inr{((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 47), Ls.Get(bs, two, l, 1n, 47), get(bs, cs, two, l, p, 1n, 47)) : {e == _ : U32}; ee), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 45), Ls.Get(bs, two, l, 1n, 45), get(bs, cs, two, l, p, 1n, 45)) : {_ == 0 : U32}; z45), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 44), Ls.Get(bs, two, l, 1n, 44), get(bs, cs, two, l, p, 1n, 44)) : {_ == 0 : U32}; z44), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 17), Ls.Get(bs, two, l, 1n, 17), get(bs, cs, two, l, p, 1n, 17)) : {_ == 0 : U32}; z17), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 104), get(bs, cs, two, l, p, 1n, 104)) : {_ == 0 : U32}; z104), Inl{(%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 87), get(bs, cs, two, l, p, 1n, 87)) : {_ == 0 : U32}; hf)})))))}
    case Inr{Tuple{+ee, Tuple{+z45, Tuple{+z44, Tuple{+z17, Tuple{+z104, Inr{+hf}}}}}}}:
      Inr{((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 47), Ls.Get(bs, two, l, 1n, 47), get(bs, cs, two, l, p, 1n, 47)) : {e == _ : U32}; ee), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 45), Ls.Get(bs, two, l, 1n, 45), get(bs, cs, two, l, p, 1n, 45)) : {_ == 0 : U32}; z45), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 44), Ls.Get(bs, two, l, 1n, 44), get(bs, cs, two, l, p, 1n, 44)) : {_ == 0 : U32}; z44), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 17), Ls.Get(bs, two, l, 1n, 17), get(bs, cs, two, l, p, 1n, 17)) : {_ == 0 : U32}; z17), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 104), get(bs, cs, two, l, p, 1n, 104)) : {_ == 0 : U32}; z104), Inr{(%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 87), get(bs, cs, two, l, p, 1n, 87)) : {_ == 1 : U32}; hf)})))))}

def rests(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +p: Like(bs, cs), +e: U32, h: Rd.Rests(bs, two, l, e)) -> Rd.Rests(cs, two, l, e):
  match h:
    case Tuple{+hy, Tuple{+hq, +a}}:
      ((%Equal.sym(U32, Ls.Get(cs, two, l, 0n, 0), Ls.Get(bs, two, l, 0n, 0), get(bs, cs, two, l, p, 0n, 0)) : {U32.is_eq(_, 6) == False{} : Bool}; hy), ((%Equal.sym(U32, Ls.Get(cs, two, l, 1n, 86), Ls.Get(bs, two, l, 1n, 86), get(bs, cs, two, l, p, 1n, 86)) : {U32.is_eq(_, U32.add(e, 1)) == False{} : Bool}; hq), ages(bs, cs, two, l, p, e, a)))


def asleep(+xs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +p: Like(bs, cs), +b: Bool, +e: U32, +u: Nat, +wn: Nat, +z: U32, h: Lo2.Asleep(xs, bs, two, l, b, e, u, wn, z)) -> Lo2.Asleep(xs, cs, two, l, b, e, u, wn, z):
  match h:
    case Tuple{+a, Tuple{+g, Tuple{+bk, Tuple{+to, Tuple{+bo, +re}}}}}:
      (fit(bs, cs, two, z, p, a), (code(bs, cs, 4, Gr.U(two), p, g), (bank(bs, cs, two, l, p, b, bk), (told(bs, cs, two, l, p, b, e, u, to), (boards(xs, bs, cs, two, l, p, b, e, u, wn, bo), rests(bs, cs, two, l, p, e, re))))))

def holds(+r: Nat, +q: U32, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +s: U32, +p: Like(bs, cs), +e: {Me.Read(bs, Ar.Buf(Ln.Areas(Ln.Halves(two)), r), Ar.Addr(Ln.Areas(Ln.Halves(two)), s, r, q)) == Some{x} : Maybe<&2, U32>}, +g: {Ar.Has(Ln.Areas(Ln.Halves(two)), r, q) == True{} : Bool}) -> {Me.Read(cs, Ar.Buf(Ln.Areas(Ln.Halves(two)), r), Ar.Addr(Ln.Areas(Ln.Halves(two)), s, r, q)) == Some{x} : Maybe<&2, U32>}:
  +z = Ap.buf(two, r, K.and.l(Nat.is_lt(r, 2n), U32.is_lt(q, Ar.Area.n(Ar.Nth(Ln.Areas(Ln.Halves(two)), r))), g))
  %Equal.sym(U32, Ar.Buf(Ln.Areas(Ln.Halves(two)), r), 0, z) : {Me.Read(cs, _, Ar.Addr(Ln.Areas(Ln.Halves(two)), s, r, q)) == Some{x} : Maybe<&2, U32>}
  control(bs, cs, Ar.Addr(Ln.Areas(Ln.Halves(two)), s, r, q), x, p, (%z : {Me.Read(bs, _, Ar.Addr(Ln.Areas(Ln.Halves(two)), s, r, q)) == Some{x} : Maybe<&2, U32>}; e))

# the words of a list are of control
def all(ps: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +s: U32, +p: Like(bs, cs), h: V.All(ps, Ln.Areas(Ln.Halves(two)), s, bs)) -> V.All(ps, Ln.Areas(Ln.Halves(two)), s, cs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{Tuple{+e, +g}, +more}:
      ((holds(r, q, Ar.Real(v, Ln.Areas(Ln.Halves(two))), bs, cs, two, s, p, e, g), g), all(rest, bs, cs, two, s, p, more))

# How it ends
# -----------

# br: its board for the next dispatch. The memory, the arrays and the code of the program are the very same
def Slept(+m: Maybe<&2, Me.St>, +two: Nat, +l: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +j: U32) -> Data:
  Sigma<&2, &2, U32, br => Sigma<&2, &2, U32, fg => Sigma<&2, &2, Xs(), ws => Sigma<&2, &2, Mm.Buffers, ds => K.P2(Sh2.Shut(br, fg, e), K.P2({m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, K.P2(V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), K.P2(Ce.Kept(bs, ds, 0, j), Oc.Stay(bs, ds)))))>>>>

def stays.of(+bs: Mm.Buffers, +ds: Mm.Buffers, +j: U32, +a: {Me.Read(Oc.Only(ds), 0, j) == Me.Read(Oc.Only(bs), 0, j) : Maybe<&2, U32>}, +c: {Wr.Size(Oc.Only(ds), 0) == Wr.Size(Oc.Only(bs), 0) : Maybe<&2, U32>}, h: Ce.Kept(bs, Oc.Only(bs), 0, j), g: Ce.Kept(ds, Oc.Only(ds), 0, j)) -> Ce.Kept(bs, ds, 0, j):
  match h g:
    case Tuple{+h1, +h2} Tuple{+g1, +g2}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, j), Me.Read(Oc.Only(ds), 0, j), Me.Read(bs, 0, j), Equal.sym(Maybe<&2, U32>, Me.Read(Oc.Only(ds), 0, j), Me.Read(ds, 0, j), g1), Equal.trans(Maybe<&2, U32>, Me.Read(Oc.Only(ds), 0, j), Me.Read(Oc.Only(bs), 0, j), Me.Read(bs, 0, j), a, h1)),
        Equal.trans(Maybe<&2, U32>, Wr.Size(ds, 0), Wr.Size(Oc.Only(ds), 0), Wr.Size(bs, 0), Equal.sym(Maybe<&2, U32>, Wr.Size(Oc.Only(ds), 0), Wr.Size(ds, 0), g2), Equal.trans(Maybe<&2, U32>, Wr.Size(Oc.Only(ds), 0), Wr.Size(Oc.Only(bs), 0), Wr.Size(bs, 0), c, h2)))

# the word j, from the two buffers to all
def stays(+bs: Mm.Buffers, +ds: Mm.Buffers, +j: U32, k: Ce.Kept(Oc.Only(bs), Oc.Only(ds), 0, j)) -> Ce.Kept(bs, ds, 0, j):
  match k:
    case Tuple{+a, +c}:
      stays.of(bs, ds, j, a, c, kept(bs, Oc.Only(bs), j, only(bs)), kept(ds, Oc.Only(ds), j, only(ds)))

def all.buffers(+m: Maybe<&2, Me.St>, +ws: Xs(), +es: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +j: U32, +br: U32, +fg: U32, +qt: Sh2.Shut(br, fg, e), +al: V.All(Wd.Left(b, e, Ls.Get(Oc.Only(bs), two, l, 1n, 86), Ls.Get(Oc.Only(bs), two, l, 0n, 0), U32.xor(Ls.Get(Oc.Only(bs), two, l, 1n, 48), 1), br, Ls.Get(Oc.Only(bs), two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), es), +k: Ce.Kept(Oc.Only(bs), es, 0, j), g: Oc.Gives(m, Me.St{ws, es}, bs)) -> Slept(m, two, l, b, e, bs, j):
  match g:
    case Tuple{+ds, Tuple{+run, Tuple{+eo, +st}}}:
      (br, (fg, (ws, (ds, (qt, (run, ((%get(bs, Oc.Only(bs), two, l, only(bs), 1n, Rt.Board(Bool.not(b))) : V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, _, fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds); (%get(bs, Oc.Only(bs), two, l, only(bs), 1n, 48) : V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(_, 1), br, Ls.Get(Oc.Only(bs), two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds); (%get(bs, Oc.Only(bs), two, l, only(bs), 0n, 0) : V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), _, U32.xor(Ls.Get(Oc.Only(bs), two, l, 1n, 48), 1), br, Ls.Get(Oc.Only(bs), two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds); (%get(bs, Oc.Only(bs), two, l, only(bs), 1n, 86) : V.All(Wd.Left(b, e, _, Ls.Get(Oc.Only(bs), two, l, 0n, 0), U32.xor(Ls.Get(Oc.Only(bs), two, l, 1n, 48), 1), br, Ls.Get(Oc.Only(bs), two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds); all(Wd.Left(b, e, Ls.Get(Oc.Only(bs), two, l, 1n, 86), Ls.Get(Oc.Only(bs), two, l, 0n, 0), U32.xor(Ls.Get(Oc.Only(bs), two, l, 1n, 48), 1), br, Ls.Get(Oc.Only(bs), two, l, 1n, Rt.Board(Bool.not(b))), fg), Oc.Only(ds), ds, two, Gr.U(Nat.mul(l, Sl.Slice.size(two))), like.back(ds, Oc.Only(ds), only(ds)), (%eo : V.All(Wd.Left(b, e, Ls.Get(Oc.Only(bs), two, l, 1n, 86), Ls.Get(Oc.Only(bs), two, l, 0n, 0), U32.xor(Ls.Get(Oc.Only(bs), two, l, 1n, 48), 1), br, Ls.Get(Oc.Only(bs), two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), _); al)))))), (stays(bs, ds, j, (%eo : Ce.Kept(Oc.Only(bs), _, 0, j); k)), st))))))))

def alone(+k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +jn: Nat, h: Rd.Ends(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), Oc.Only(bs)), two, l, b, e, Oc.Only(bs), Gr.U(jn))) -> Slept(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), two, l, b, e, bs, Gr.U(jn)):
  match h:
    case Tuple{+br, Tuple{+fg, Tuple{+qt, Tuple{+ws, Tuple{+es, Tuple{+run, Tuple{+al, +k}}}}}}}:
      all.buffers(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), ws, es, bs, two, l, b, e, Gr.U(jn), br, fg, qt, al, k, Gc2.lane(Wt.Vars(n, size), 9n+k0, Gr.U(l), bs, Me.St{ws, es}, run))

# LEMMA. A lane without work, with all buffers
def lane(+k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +jn: Nat, +fn: Lo2.Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Lo2.Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two)))) -> Slept(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), two, l, b, e, bs, Gr.U(jn)):
  +bs2 = Oc.Only(bs)
  +p = only(bs)
  alone(k0, n, size, two, l, u, xs, b, e, tn, bs, jn, Lo2.lane(k0, n, size, two, l, u, xs, b, e, tn, bs2, jn, host(n, size, two, bs, bs2, p, fn), hw, hl, control(bs, bs2, 2, tn, p, ht), asleep(xs, bs, bs2, two, l, p, b, e, u, Wt.Wide(n), size, hs), u64, l1, o, hj))
