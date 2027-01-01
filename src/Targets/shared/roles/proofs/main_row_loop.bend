# roles: the loop over the row of a main
# ======================================
#
# Loop: from each state where all holds, the commands of a right row come to Fun.act.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../../../Pair/role.bend as Ro
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../pays.bend as Py
import ../cut.bend as Cu
import ./state.bend as Sa
import ../../../Pair/partner.bend as Pa
import ../main.bend as Ma
import ./names_spec.bend as Ns
import ./field_spec.bend as S
import ./row_bytes.bend as Rb
import ./says_row.bend as Sr
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./commands_evict.bend as Ev
import ./read_words.bend as Rw
import ./read_held.bend as Rh
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as C
import ./commands_state.bend as V
import ./commands_read.bend as Rd
import ./commands_handle_spec.bend as Hs
import ./commands_handle.bend as Ha
import ./main_row_spec.bend as Ms
import ./main_talk.bend as Mt
import ./main_row_state.bend as St
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tt
import ../../../../Compiler/Select/proofs/turn_input.bend as Ti
import ../../../../Compiler/Select/proofs/turn_begin.bend as Be
import ../../../../Compiler/Select/proofs/turn_free.bend as Fr
import ./read_state.bend as Rs
import ./main_row_cmd.bend as Mc
import ./main_row_input.bend as Mi
import ./main_row_begin.bend as Mb
import ../../target.bend as T8
import ./main_row_rows.bend as Mr
import ../../../../Compiler/Runtime/proofs/gc_layout.bend as La
import ./main_row_step.bend as Mx
import ./main_row_say.bend as My

def Rec(+c: Mx.Cx, +sy: Sr.Says(), +u: Nat) -> Type:
  Mx.Goal(c, sy, u)

def Right(+c: Mx.Cx, +z: Mx.Sx) -> Type:
  H.Mines.right(Mx.Cx.run(c), Mx.X.ms(z))

def Res(+c: Mx.Cx, +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +ut: Ro.Talk) -> Type:
  Mx.Ends(c, ut, 1n+My.Length(sy), 1n+u, My.Run1(c, u, z))

def Later(+c: Mx.Cx, +sy: Sr.Says(), +ds: Mr.Cl(), +t: Ro.Talk, +ut: Ro.Talk) -> Type:
  Mr.After(Mx.Cx.run(c), ds, Ro.Says.hear(sy, True{}, Mx.Cx.names(c), t), ut)

# A hint, and cells that go
# -------------------------

def welcome.step(+b: Bool, +c: Mx.Cx, +k: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, Rb.Name(Bool.pick(U32, b, 11, 12), Sr.Says.row(sy)), Ms.Says.input(sy), 1n+u, z), +ut: Ro.Talk, rec: Rec(c, sy, u), right: Right(c, z), a: Later(c, sy, Nil{}, Mx.X.talk(z), ut)) -> Res(c, sy, u, z, ut):
  match a:
    case Tuple{+es, Tuple{+hear, Tuple{_, hold}}}:
      +tail = Sr.Says.row(sy)
      +cs = Rb.Name(Bool.pick(U32, b, 11, 12), tail)
      +more = Ms.Says.input(sy)
      +q = {1n+u : Nat}
      +i = Mx.name.len(Bool.pick(U32, b, 11, 12), tail)
      My.comes.step(c, sy, u, z, Mx.X.got(z), Mx.X.open(z), Mx.X.rs(z), Mx.X.h(z), ut, es, My.fits.none(c, sy, cs, more, u, z, t, i), My.ms.few(c, cs, more, q, z, t), My.ms.below(c, cs, more, q, z, t), Mx.holds.speaks(c, cs, more, q, z, t), Mx.holds.stands(c, cs, more, q, z, t),
        Mx.holds.same(c, cs, more, q, z, t), Mx.holds.mem(c, cs, more, q, z, t), Mx.holds.input(c, cs, more, q, z, t), hear, rec, hold, right,
        Mc.hint.run(b, Mx.Cx.p(c), Mx.Cx.v(c), Mx.right.ok(c, k), Mx.right.lo(c, k), Mx.right.fd(c, k), u, Mx.X.ms(z), Mx.X.open(z), Mx.X.got(z), Mx.X.h(z), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.X.ss(z), Mx.X.xs(z), Mx.holds.fits(c, k, cs, more, q, z, t), Mx.holds.core(c, cs, more, q, z, t), Mx.X.bs(z), tail,
          Mx.holds.cuts(c, cs, more, q, z, t), My.steps.five(c, cs, more, u, z, t, 0n, K.le.of_zero(Mx.Len(cs))), My.ms.seen(c, cs, more, q, z, t)))

def list.fits(+n: Nat, +l: Nat, +x: Nat, +r: Nat, +a: Gc.Le(1n+Nat.add(n, l), x), +b: Gc.Le(1n+x, r)) -> Gc.And(Gc.Le(1n+l, r), Gc.Le(1n+n, r)):
  +fs = {[L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}] : List<&2, L.F>}
  (L.lin([n, l, x, r], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, fs, (a, (b, Unit{})), {==}), L.lin([n, l, x, r], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, fs, (a, (b, Unit{})), {==}))

def row.end(+c: Mx.Cx, +k: Mx.Right(c), +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Mx.Sx, +t: Mx.Holds(c, cs, more, q, z)) -> Gc.Le(Mx.Len(cs), V.E.end(Mx.Cx.v(c))):
  +r = Mx.Len(cs)
  +h = Mx.X.h(z)
  +a = {K.le.trans(r, Nat.add(Nat.add(r, r), h), Mx.Cx.lim(c), K.le.trans(r, Nat.add(r, r), Nat.add(Nat.add(r, r), h), K.le.add(r, r), K.le.add(Nat.add(r, r), h)), L.fst(Gc.Le(Nat.add(Nat.add(r, r), h), Mx.Cx.lim(c)), Gc.Le(3n+h, Mx.Cx.lim(c)), Mx.holds.room(c, cs, more, q, z, t))) : Gc.Le(r, Mx.Cx.lim(c))}
  K.le.trans(r, V.E.most(Mx.Cx.v(c)), V.E.end(Mx.Cx.v(c)), Mx.lim.most(c, r, a), V.ok.most(Mx.Cx.v(c), Mx.right.ok(c, k)))

def evict.step(+cells: Rb.Us(), +c: Mx.Cx, +k: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, Rb.Name(9, Sr.List.row(cells, Sr.Says.row(sy))), Ms.Says.input(sy), 1n+u, z), +ut: Ro.Talk, rec: Rec(c, sy, u), right: Right(c, z), a: Later(c, sy, Nil{}, My.Talk2(z, Ro.Table.cut(~B.Item, cells, Mx.X.got(z)), Mx.X.open(z)), ut)) -> Res(c, sy, u, z, ut):
  match a:
    case Tuple{+es, Tuple{+hear, Tuple{_, hold}}}:
      +tail = Sr.Says.row(sy)
      +cs = Rb.Name(9, Sr.List.row(cells, tail))
      +more = Ms.Says.input(sy)
      +q = {1n+u : Nat}
      +n = List.length(&2, U32, cells)
      +r = Mx.Len(cs)
      +i = {list.fits(n, Mx.Len(tail), Mx.Len(Sr.List.row(cells, tail)), r, Mx.list.len(cells, tail), Mx.name.len(9, Sr.List.row(cells, tail))) : Gc.And(Gc.Le(1n+Mx.Len(tail), r), Gc.Le(1n+n, r))}
      +i1 = {L.fst(Gc.Le(1n+Mx.Len(tail), r), Gc.Le(1n+n, r), i) : Gc.Le(1n+Mx.Len(tail), r)}
      +i2 = {L.snd(Gc.Le(1n+Mx.Len(tail), r), Gc.Le(1n+n, r), i) : Gc.Le(1n+n, r)}
      My.comes.step(c, sy, u, z, Ro.Table.cut(~B.Item, cells, Mx.X.got(z)), Mx.X.open(z), Mx.X.rs(z), Mx.X.h(z), ut, es, My.fits.none(c, sy, cs, more, u, z, t, i1), My.ms.few(c, cs, more, q, z, t), My.ms.below(c, cs, more, q, z, t), Mx.holds.speaks(c, cs, more, q, z, t), Mx.holds.stands(c, cs, more, q, z, t),
        Mx.holds.same(c, cs, more, q, z, t), Mx.holds.mem(c, cs, more, q, z, t), Mx.holds.input(c, cs, more, q, z, t), hear, rec, hold, right,
        Mc.evict.run(Mx.Cx.p(c), Mx.Cx.v(c), Mx.right.ok(c, k), Mx.right.lo(c, k), Mx.right.fd(c, k), u, Mx.X.ms(z), Mx.X.open(z), Mx.X.got(z), Mx.X.h(z), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.X.ss(z), Mx.X.xs(z), Mx.holds.fits(c, k, cs, more, q, z, t), Mx.holds.core(c, cs, more, q, z, t), Mx.X.bs(z), cells, tail,
          Mx.holds.cuts(c, cs, more, q, z, t), K.le.trans(1n+n, r, V.E.end(Mx.Cx.v(c)), i2, row.end(c, k, cs, more, q, z, t)), My.steps.of(c, cs, more, u, z, t, n, K.le.trans(n, 1n+n, r, L.le.up(1n, n), i2)), My.ms.seen(c, cs, more, q, z, t)))

# An answer
# ---------

# FACT: a command that gives the offer k the answer x
def answer.step(+k: U32, +x: H.Now, +c: Mx.Cx, +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +cs: S.Bytes(), +t: Mx.Holds(c, cs, Ms.Says.input(sy), 1n+u, z), +got: Ro.Blocks(), +top: Nat, +ut: Ro.Talk, +es: Mr.Cl(), +ft: My.Fits(c, Mx.Len(Sr.Says.row(sy)), top, u), +hear: My.Hears(c, sy, My.Talk2(z, got, Mt.Del(Mx.X.open(z), k)), ut, es),
  rec: Rec(c, sy, u), hold: Ro.Claims.hold(Mx.Cx.run(c), es), right: H.Mines.right(Mx.Cx.run(c), Mt.Mines.now(Mx.X.ms(z), U32.to_nat(k), x)), g: Mc.Goes(Mx.Cx.p(c), Mx.Cx.v(c), u, got, Mt.Mines.now(Mx.X.ms(z), U32.to_nat(k), x), Mt.Del(Mx.X.open(z), k), Sr.Says.row(sy), Mx.X.h(z), top, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), My.Run1(c, u, z))) -> Res(c, sy, u, z, ut):
  +more = Ms.Says.input(sy)
  +q = {1n+u : Nat}
  +n = U32.to_nat(k)
  +rs = Mx.X.rs(z)
  +rs2 = {Mt.Rows.now(rs, n, x) : Mt.Rows()}
  +open2 = {Mt.Del(Mx.X.open(z), k) : Mt.Opens()}
  +ms2 = {Mt.Mines.now(Mx.X.ms(z), n, x) : Mt.Mines()}
  +em = {Mt.rows.mines(rs, n, x) : {Sa.Rows.mines(rs2) == ms2 : Mt.Mines()}}
  +el = {Equal.sym(Nat, Mt.Len(Sa.Rows.mines(rs2)), Mt.Len(Mx.X.ms(z)), Mr.now.len(rs, n, x)) : {Mt.Len(Mx.X.ms(z)) == Mt.Len(Sa.Rows.mines(rs2)) : Nat}}
  My.goes.step(c, sy, u, z, got, open2, rs2, top, ut, es, ft, (%el : Gc.Le(_, Ma.Open.most()); My.ms.few(c, cs, more, q, z, t)), (%el : H.Opens.below(open2, _); Mt.below.del(Mx.X.open(z), k, Mt.Len(Mx.X.ms(z)), My.ms.below(c, cs, more, q, z, t))),
    (%el : Mr.Speaks(My.Talk2(z, got, open2), Mx.Cx.s(c), _, Mx.X.acc(z), Mx.Cx.pl(c)); Mx.holds.speaks(c, cs, more, q, z, t)), Mr.stands.now(Mx.Cx.s(c), Mx.Cx.b(c), Mx.Cx.cuts(c), Mx.Cx.run(c), Mx.Cx.pl(c), rs, n, x, Mx.holds.stands(c, cs, more, q, z, t)),
    Mt.same.trans(Mx.Cx.rs0(c), rs, rs2, Mx.holds.same(c, cs, more, q, z, t), Mt.same.now(rs, n, x)), Mx.mem.rows(c, Mx.X.acc(z), rs, n, x, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.holds.mem(c, cs, more, q, z, t)), Mx.holds.input(c, cs, more, q, z, t), hear, rec, hold,
    (%Equal.sym(Mt.Mines(), Sa.Rows.mines(rs2), ms2, em) : H.Mines.right(Mx.Cx.run(c), _); right), (%Equal.sym(Mt.Mines(), Sa.Rows.mines(rs2), ms2, em) : Mc.Goes(Mx.Cx.p(c), Mx.Cx.v(c), u, got, _, open2, Sr.Says.row(sy), Mx.X.h(z), top, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), My.Run1(c, u, z)); g))

def two.fits(+l: Nat, +x: Nat, +r: Nat, +a: Gc.Le(1n+l, x), +b: Gc.Le(1n+x, r)) -> Gc.Le(1n+l, r):
  L.lin([l, x, r], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], (a, (b, Unit{})), {==})

def LocalRow(+k: U32, +sy: Sr.Says()) -> S.Bytes():
  Rb.Name(6, Rb.Name(k, Sr.Says.row(sy)))

def local.by(+k: U32, +c: Mx.Cx, +kr: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, LocalRow(k, sy), Ms.Says.input(sy), 1n+u, z), +ut: Ro.Talk, +ta: Ro.Talk, +ds: Mr.Cl(), +es: Mr.Cl(), +hear: My.Hears(c, sy, ta, ut, es), rec: Rec(c, sy, u), right: Right(c, z), hold: Ro.Claims.hold(Mx.Cx.run(c), es),
  w: Mr.Ended(Mt.Get(Mx.X.open(z), k), My.Talk2(z, Mx.X.got(z), Mt.Del(Mx.X.open(z), k)), ta, ds)) -> Res(c, sy, u, z, ut):
  match w:
    case Tuple{+o, Tuple{+hit, Tuple{+et, _}}}:
      +cs = LocalRow(k, sy)
      +tail = Sr.Says.row(sy)
      +more = Ms.Says.input(sy)
      +q = {1n+u : Nat}
      +i = {two.fits(Mx.Len(tail), Mx.Len(Rb.Name(k, tail)), Mx.Len(cs), Mx.name.len(k, tail), Mx.name.len(6, Rb.Name(k, tail))) : Gc.Le(1n+Mx.Len(tail), Mx.Len(cs))}
      +t2 = {My.Talk2(z, Mx.X.got(z), Mt.Del(Mx.X.open(z), k)) : Ro.Talk}
      answer.step(k, H.Now.local{}, c, sy, u, z, cs, t, Mx.X.got(z), Mx.X.h(z), ut, es, My.fits.none(c, sy, cs, more, u, z, t, i), (%Equal.sym(Ro.Talk, t2, ta, et) : My.Hears(c, sy, _, ut, es); hear), rec, hold, Mt.right.local(Mx.X.ms(z), Mx.Cx.run(c), U32.to_nat(k), right),
        Mc.local.run(Mx.Cx.p(c), Mx.Cx.v(c), Mx.right.ok(c, kr), Mx.right.lo(c, kr), Mx.right.fd(c, kr), u, Mx.X.ms(z), Mx.X.open(z), Mx.X.got(z), Mx.X.h(z), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.X.ss(z), Mx.X.xs(z), Mx.holds.fits(c, kr, cs, more, q, z, t), Mx.holds.core(c, cs, more, q, z, t), Mx.X.bs(z), k, tail,
          Mx.holds.cuts(c, cs, more, q, z, t), Mc.open.room(Mx.X.open(z), k, Mt.Len(Mx.X.ms(z)), o, hit, My.ms.few(c, cs, more, q, z, t), My.ms.below(c, cs, more, q, z, t)), My.ms.few(c, cs, more, q, z, t), My.steps.eight(c, cs, more, u, z, t), My.ms.seen(c, cs, more, q, z, t)))

# what a right row says of its first command s
def First(+c: Mx.Cx, +s: Ro.Say<T8.Bytes()>, +sy: Sr.Says(), +z: Mx.Sx, +ut: Ro.Talk) -> Type:
  Sigma<Ro.Talk, t => Sigma<Mr.Cl(), ds => {Ro.Say.hear(s, True{}, Mx.Cx.names(c), Mx.X.talk(z)) == Some{Ro.Heard{t, ds}} : Mr.Hr()} & Later(c, sy, ds, t, ut)>>

def local.step(+k: U32, +c: Mx.Cx, +kr: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, LocalRow(k, sy), Ms.Says.input(sy), 1n+u, z), +ut: Ro.Talk, rec: Rec(c, sy, u), right: Right(c, z), a: First(c, Ro.Say.local{k}, sy, z, ut)) -> Res(c, sy, u, z, ut):
  match a:
    case Tuple{+ta, Tuple{+ds, Tuple{+e, Tuple{+es, Tuple{+hear, Tuple{_, hold}}}}}}:
      local.by(k, c, kr, sy, u, z, t, ut, ta, ds, es, hear, rec, right, hold, Mr.hear.local(k, Mx.Cx.names(c), Mx.X.got(z), Mx.X.sent(z), Mx.X.lent(z), Mx.X.wait(z), Mx.X.open(z), Mx.X.work(z), Mx.X.rest(z), Mx.X.asked(z), ta, ds, e))

# A value
# -------

def ValueRow(+k: U32, +root: U32, +sl: Sr.Slices(), +sy: Sr.Says()) -> S.Bytes():
  Rb.Name(7, Rb.Name(k, Sr.Handle.row(Ro.Handle{root, sl}, Sr.Says.row(sy))))

# s: the bytes of the slices and what follows
def value.row(+k: U32, +root: U32, +sl: Sr.Slices(), +sy: Sr.Says()) -> Gc.Le(4n+Mx.Len(Sr.Slices.row(sl, Sr.Says.row(sy))), Mx.Len(ValueRow(k, root, sl, sy))):
  +x0 = Sr.Slices.row(sl, Sr.Says.row(sy))
  +w = Sr.Count(List.length(&2, Ro.Slice<S.Bytes()>, sl))
  +x1 = Rb.Name(w, x0)
  +x2 = Rb.Name(root, x1)
  +x3 = Rb.Name(k, x2)
  L.lin([Mx.Len(x0), Mx.Len(x1), Mx.Len(x2), Mx.Len(x3), Mx.Len(ValueRow(k, root, sl, sy))], L.P{L.C{4n}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{4n}}],
    (Mx.name.len(w, x0), (Mx.name.len(root, x1), (Mx.name.len(k, x2), (Mx.name.len(7, x3), Unit{})))), {==})

def value.fits(+n: Nat, +l: Nat, +s: Nat, +r: Nat, +d: Nat, +a: Gc.Le(4n+s, r), +b: Gc.Le(Nat.add(n, l), s), +e: Gc.Le(Nat.add(d, Nat.add(l, l)), Nat.add(s, s))) -> Gc.And(Gc.Le(1n+l, r), Gc.Le(2n+Nat.add(Nat.add(l, l), d), Nat.add(r, r))):
  +fa = {L.F{L.P{L.C{4n}, L.V{2n}}, L.V{3n}} : L.F}
  (L.lin([n, l, s, r, d], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [fa, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (a, (b, Unit{})), {==}),
    L.lin([n, l, s, r, d], L.P{L.C{2n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.V{4n}}}, L.P{L.V{3n}, L.V{3n}}, [fa, fa, L.F{L.P{L.V{4n}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.V{2n}, L.V{2n}}}], (a, (a, (e, Unit{}))), {==}))

def value.steps(+x: Nat, +s: Nat, +r: Nat, +c: Nat, +u: Nat, +a: Gc.Le(4n+s, r), +b: Gc.Le(x, Nat.add(Mx.W(s), 40n+c)), +d: Gc.Le(Nat.add(Mx.W(r), 48n+c), 1n+u)) -> Gc.Le(x, u):
  L.lin([x, Mx.W(s), Mx.W(r), c, u], L.V{0n}, L.V{4n}, [L.F{L.V{0n}, L.P{L.V{1n}, L.P{L.C{40n}, L.V{3n}}}}, L.F{L.P{L.C{64n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.C{48n}, L.V{3n}}}, L.P{L.C{1n}, L.V{4n}}}], (b, (L.le.mul(4n+s, r, 16n, a), (d, Unit{}))), {==})

def fits.top(+c: Mx.Cx, +l: Nat, +top: Nat, +u: Nat, +ft: My.Fits(c, l, top, u)) -> Gc.Le(top, V.E.most(Mx.Cx.v(c))):
  match ft:
    case Tuple{_, Tuple{+b, _}}: Mx.lim.most(c, top, K.le.trans(top, 2n+Nat.add(Nat.add(l, l), top), Mx.Cx.lim(c), L.le.up(2n+Nat.add(l, l), top), b))

def gives.at(run: Ro.Run, +o: Pa.Offer, +y: Fl.Val, h: Ro.Claim.holds(run, Ro.Claim.gives{o, y})) -> Ro.Offer.gives(run, o, y):
  match run h:
    case Ro.Run{+q, +p, +i, +rs} h: h

# the claim that the value is what the offer gives
def gives.one(+run: Ro.Run, +o: Pa.Offer, +y: Fl.Val, h: Ro.Claims.hold(run, [Ro.Claim.gives{o, y}])) -> Ro.Offer.gives(run, o, y):
  match h:
    case Tuple{g, _}: gives.at(run, o, y, g)

def gives.of(+run: Ro.Run, +o: Ro.Open, +y: Fl.Val, +ds: Mr.Cl(), +e: {[Ro.Claim.gives{Ro.Open.offer(o), y}] == ds : Mr.Cl()}, h: Ro.Claims.hold(run, ds)) -> Ro.Offer.gives(run, Ro.Open.offer(o), y):
  gives.one(run, Ro.Open.offer(o), y, (%Equal.sym(Mr.Cl(), [Ro.Claim.gives{Ro.Open.offer(o), y}], ds, e) : Ro.Claims.hold(run, _); h))

def value.by(+k: U32, +root: U32, +sl: Sr.Slices(), +c: Mx.Cx, +kr: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, ValueRow(k, root, sl, sy), Ms.Says.input(sy), 1n+u, z), +ut: Ro.Talk, +ta: Ro.Talk, +ds: Mr.Cl(), +es: Mr.Cl(), +hear: My.Hears(c, sy, ta, ut, es), rec: Rec(c, sy, u), right: Right(c, z), hold: Ro.Claims.hold(Mx.Cx.run(c), es), claim: Ro.Claims.hold(Mx.Cx.run(c), ds),
  w: Mr.Brought(Ro.Slices.read(sl, Mx.Cx.names(c), Some{Mx.X.got(z)}), k, root, Mx.X.sent(z), Mx.X.lent(z), Mx.X.wait(z), Mx.X.open(z), Mx.X.work(z), Mx.X.rest(z), Mx.X.asked(z), ta, ds)) -> Res(c, sy, u, z, ut):
  match w:
    case Tuple{+got2, Tuple{+means, Tuple{+o, Tuple{+y, Tuple{+hit, Tuple{+ey, Tuple{+et, +ed}}}}}}}:
      +cs = ValueRow(k, root, sl, sy)
      +tail = Sr.Says.row(sy)
      +more = Ms.Says.input(sy)
      +q = {1n+u : Nat}
      +n = List.length(&2, Ro.Slice<S.Bytes()>, sl)
      +l = Mx.Len(tail)
      +s = Mx.Len(Sr.Slices.row(sl, tail))
      +r = Mx.Len(cs)
      +d = Hs.Need(sl)
      +kc = V.E.c(Mx.Cx.v(c))
      +a = {value.row(k, root, sl, sy) : Gc.Le(4n+s, r)}
      +i = {value.fits(n, l, s, r, d, a, Sr.slices.le(sl, tail), Mx.need.le(sl, tail)) : Gc.And(Gc.Le(1n+l, r), Gc.Le(2n+Nat.add(Nat.add(l, l), d), Nat.add(r, r)))}
      +ft = {My.fits.take(c, sy, cs, more, u, z, t, d, L.fst(Gc.Le(1n+l, r), Gc.Le(2n+Nat.add(Nat.add(l, l), d), Nat.add(r, r)), i), L.snd(Gc.Le(1n+l, r), Gc.Le(2n+Nat.add(Nat.add(l, l), d), Nat.add(r, r)), i)) : My.Fits(c, l, Nat.add(d, Mx.X.h(z)), u)}
      +t2 = {My.Talk2(z, got2, Mt.Del(Mx.X.open(z), k)) : Ro.Talk}
      answer.step(k, H.Now.value{y}, c, sy, u, z, cs, t, got2, Nat.add(d, Mx.X.h(z)), ut, es, ft, (%Equal.sym(Ro.Talk, t2, ta, et) : My.Hears(c, sy, _, ut, es); hear), rec, hold,
        Mt.right.value(Mx.X.ms(z), Mx.Cx.run(c), Mx.X.open(z), Mx.X.ss(z), k, o, y, hit, My.ms.seen(c, cs, more, q, z, t), right, gives.of(Mx.Cx.run(c), o, y, ds, ed, claim)),
        Mc.value.run(Mx.Cx.p(c), Mx.Cx.v(c), Mx.right.ok(c, kr), Mx.right.lo(c, kr), Mx.right.fd(c, kr), u, Mx.X.ms(z), Mx.X.open(z), Mx.X.got(z), got2, Mx.X.h(z), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.X.ss(z), Mx.X.xs(z), Mx.holds.fits(c, kr, cs, more, q, z, t), Mx.holds.core(c, cs, more, q, z, t), Mx.X.bs(z), k, root, sl, tail,
          Mx.holds.cuts(c, cs, more, q, z, t), means, y, ey, Mc.open.room(Mx.X.open(z), k, Mt.Len(Mx.X.ms(z)), o, hit, My.ms.few(c, cs, more, q, z, t), My.ms.below(c, cs, more, q, z, t)), My.ms.few(c, cs, more, q, z, t), fits.top(c, l, Nat.add(d, Mx.X.h(z)), u, ft),
          value.steps(Hs.Steps(sl, kc), s, r, kc, u, a, Mx.steps.le(sl, kc, tail), Mx.holds.steps(c, cs, more, q, z, t)), My.steps.eight(c, cs, more, u, z, t), My.ms.seen(c, cs, more, q, z, t)))

def value.step(+k: U32, +root: U32, +sl: Sr.Slices(), +c: Mx.Cx, +kr: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, ValueRow(k, root, sl, sy), Ms.Says.input(sy), 1n+u, z), +ut: Ro.Talk, rec: Rec(c, sy, u), right: Right(c, z), a: First(c, Ro.Say.value{k, Ro.Handle{root, sl}}, sy, z, ut)) -> Res(c, sy, u, z, ut):
  match a:
    case Tuple{+ta, Tuple{+ds, Tuple{+e, Tuple{+es, Tuple{+hear, Tuple{claim, hold}}}}}}:
      value.by(k, root, sl, c, kr, sy, u, z, t, ut, ta, ds, es, hear, rec, right, hold, claim, Mr.hear.value(k, root, sl, Mx.Cx.names(c), Mx.X.got(z), Mx.X.sent(z), Mx.X.lent(z), Mx.X.wait(z), Mx.X.open(z), Mx.X.work(z), Mx.X.rest(z), Mx.X.asked(z), ta, ds, e))

# The input
# ---------

def Wait.kind(w: Ro.Wait) -> Nat:
  match w:
    case Ro.Wait.none{}: 0n
    case Ro.Wait.begin{}: 1n
    case Ro.Wait.response{}: 2n
    case Ro.Wait.any{_}: 3n

def wait.ne(+a: Ro.Wait, +b: Ro.Wait, -G: Type, +e: {a == b : Ro.Wait}, +ne: {Nat.is_eq(Wait.kind(a), Wait.kind(b)) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_eq(Wait.kind(a), Wait.kind(b)), True{}, Equal.sym(Bool, Nat.is_eq(Wait.kind(a), Wait.kind(b)), False{}, ne), (%e : {Nat.is_eq(Wait.kind(a), Wait.kind(_)) == True{} : Bool}; K.eq.refl(Wait.kind(a)))))

def Fresh(+acc: Maybe<&2, T8.Bytes()>, +s: Sa.Rest) -> Data:
  Gc.And({acc == None{} : Maybe<&2, T8.Bytes()>}, {s == Sa.Rest.new{} : Sa.Rest})

def fresh.of(acc: Maybe<&2, T8.Bytes()>, s: Sa.Rest, +n: Nat, +e: {Mr.Waits(s, n, acc) == Ro.Wait.begin{} : Ro.Wait}) -> Fresh(acc, s):
  match acc s:
    case None{} Sa.Rest.new{}: ({==}, {==})
    case None{} Sa.Rest.asked{+k}: wait.ne(Ro.Wait.response{}, Ro.Wait.begin{}, Fresh(None{}, Sa.Rest.asked{k}), e, {==})
    case None{} Sa.Rest.offered{+k}: wait.ne(Ro.Wait.none{}, Ro.Wait.begin{}, Fresh(None{}, Sa.Rest.offered{k}), e, {==})
    case None{} Sa.Rest.waits{+k}: wait.ne(Ro.Wait.any{[U32.from_nat(n)]}, Ro.Wait.begin{}, Fresh(None{}, Sa.Rest.waits{k}), e, {==})
    case Some{+j} +s: wait.ne(Ro.Wait.none{}, Ro.Wait.begin{}, Fresh(Some{j}, s), e, {==})

def Asks(+acc: Maybe<&2, T8.Bytes()>, +s: Sa.Rest) -> Data:
  Gc.And({acc == None{} : Maybe<&2, T8.Bytes()>}, Hp.Ex(Fl.Val, k => {s == Sa.Rest.asked{k} : Sa.Rest}))

def asks.of(acc: Maybe<&2, T8.Bytes()>, s: Sa.Rest, +n: Nat, +e: {Mr.Waits(s, n, acc) == Ro.Wait.response{} : Ro.Wait}) -> Asks(acc, s):
  match acc s:
    case None{} Sa.Rest.asked{+k}: ({==}, (k, {==}))
    case None{} Sa.Rest.new{}: wait.ne(Ro.Wait.begin{}, Ro.Wait.response{}, Asks(None{}, Sa.Rest.new{}), e, {==})
    case None{} Sa.Rest.offered{+k}: wait.ne(Ro.Wait.none{}, Ro.Wait.response{}, Asks(None{}, Sa.Rest.offered{k}), e, {==})
    case None{} Sa.Rest.waits{+k}: wait.ne(Ro.Wait.any{[U32.from_nat(n)]}, Ro.Wait.response{}, Asks(None{}, Sa.Rest.waits{k}), e, {==})
    case Some{+j} +s: wait.ne(Ro.Wait.none{}, Ro.Wait.response{}, Asks(Some{j}, s), e, {==})

# the parts of Speaks
def Said(+c: Mx.Cx, +z: Mx.Sx) -> Data:
  Gc.And({Mx.X.asked(z) == Mr.Place.asked(Mx.Cx.pl(c)) : Mr.Bl()}, Gc.And({Mx.X.wait(z) == Mr.Waits(Mx.Cx.s(c), Mt.Len(Mx.X.ms(z)), Mx.X.acc(z)) : Ro.Wait}, Gc.And(Mr.Took(Mx.X.acc(z), Mx.Cx.s(c), Mx.Cx.pl(c), Mx.X.rest(z)), {Mx.X.work(z) == Nil{} : Ro.Table(Pa.Offer)})))

def Place.input(p: Sa.Place) -> T8.Bytes():
  match p:
    case Sa.Place{_, _, _, j, _, _}: j

def took.begin(p: Sa.Place, run: Ro.Run, +rs: Mt.Rows(), +rest: Mr.Bl(), +j: T8.Bytes(), at: Sa.Rest.is_at(Sa.Rest.new{}, run, p, rs), h: Mr.Took(None{}, Sa.Rest.new{}, p, rest), cl: Ro.Claim.holds(run, Ro.Claim.input{j})) -> Mr.Took(Some{j}, Sa.Rest.new{}, p, rest):
  match p run at h cl:
    case Sa.Place{+t, +m, +k, +i, +vs, +asked} Ro.Run{+q, +y, +i0, +us} Tuple{_, +e} h cl:
      (Equal.trans(T8.Bytes(), j, i0, i, cl, Equal.sym(T8.Bytes(), i, i0, Equal.cong(Sa.Place, T8.Bytes(), x => Place.input(x), Sa.Place{t, m, k, i, vs, asked}, Sa.Place{0n, 0n, None{}, i0, us, Nil{}}, e))), h)

def took.asked(p: Sa.Place, run: Ro.Run, +f: Fl.Val, +rest: Mr.Bl(), +more: Mr.Bl(), +j: T8.Bytes(), +a: T8.Bytes(), +er: {rest == Con{a, more} : Mr.Bl()}, h: Mr.Took(None{}, Sa.Rest.asked{f}, p, rest), cl: Ro.Claim.holds(run, Ro.Claim.same{j, a})) -> Mr.Took(Some{j}, Sa.Rest.asked{f}, p, more):
  match p run h cl:
    case Sa.Place{+t, +m, +k, +i, +vs, +asked} Ro.Run{+q, +y, +i0, +us} h cl:
      Equal.trans(Mr.Bl(), vs, rest, Con{j, more}, h, Equal.trans(Mr.Bl(), rest, Con{a, more}, Con{j, more}, er, Equal.sym(Mr.Bl(), Con{j, more}, Con{a, more}, Equal.cong(T8.Bytes(), Mr.Bl(), x => Con{x, more}, j, a, cl))))

def rows.nil(p: Sa.Place, run: Ro.Run, +rs: Mt.Rows(), at: Sa.Rest.is_at(Sa.Rest.new{}, run, p, rs)) -> {rs == Nil{} : Mt.Rows()}:
  match p run at:
    case Sa.Place{+t, +m, +k, +i, +vs, +asked} Ro.Run{+q, +y, +i0, +us} Tuple{e, _}: e

def bytes.fits(+j: Nat, +l: Nat, +r: Nat, +a: Gc.Le(2n+Nat.add(j, l), r)) -> Gc.And(Gc.Le(1n+l, r), Gc.And(Gc.Le(2n+Nat.add(Nat.add(l, l), Nat.add(j, j)), Nat.add(r, r)), Gc.Le(j, r))):
  +f = {L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}} : L.F}
  (L.lin([j, l, r], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [f], (a, Unit{}), {==}), (L.lin([j, l, r], L.P{L.C{2n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{0n}}}}, L.P{L.V{2n}, L.V{2n}}, [f, f], (a, (a, Unit{})), {==}), L.lin([j, l, r], L.V{0n}, L.V{2n}, [f], (a, Unit{}), {==})))

def BytesRow(+w: U32, +j: T8.Bytes(), +sy: Sr.Says()) -> S.Bytes():
  Rb.Name(w, Sr.Bytes.row(j, Sr.Says.row(sy)))

def Doubled(+j: T8.Bytes()) -> Nat:
  Nat.add(Mx.Len(j), Mx.Len(j))

def Input.fits(+w: U32, +j: T8.Bytes(), +c: Mx.Cx, +sy: Sr.Says(), +u: Nat, +z: Mx.Sx) -> Data:
  Gc.And(My.Fits(c, Mx.Len(Sr.Says.row(sy)), Nat.add(Doubled(j), Mx.X.h(z)), u), Gc.Le(5n+Mx.Len(j), u))

def input.fits.by(+w: U32, +j: T8.Bytes(), +c: Mx.Cx, +sy: Sr.Says(), +more: Maybe<&2, T8.Bytes()>, +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, BytesRow(w, j, sy), more, 1n+u, z), +l: Nat, +r: Nat, +el: {l == Mx.Len(Sr.Says.row(sy)) : Nat}, +er: {r == Mx.Len(BytesRow(w, j, sy)) : Nat}, g: Gc.And(Gc.Le(1n+l, r), Gc.And(Gc.Le(2n+Nat.add(Nat.add(l, l), Nat.add(Mx.Len(j), Mx.Len(j))), Nat.add(r, r)), Gc.Le(Mx.Len(j), r)))) -> Input.fits(w, j, c, sy, u, z):
  match g:
    case Tuple{+a, Tuple{+b, +d}}:
      +a2 = {(%er : Gc.Le(1n+Mx.Len(Sr.Says.row(sy)), _); (%el : Gc.Le(1n+_, r); a)) : Gc.Le(1n+Mx.Len(Sr.Says.row(sy)), Mx.Len(BytesRow(w, j, sy)))}
      +b2 = {(%er : Gc.Le(2n+Nat.add(Nat.add(Mx.Len(Sr.Says.row(sy)), Mx.Len(Sr.Says.row(sy))), Doubled(j)), Nat.add(_, _)); (%el : Gc.Le(2n+Nat.add(Nat.add(_, _), Doubled(j)), Nat.add(r, r)); b)) : Gc.Le(2n+Nat.add(Nat.add(Mx.Len(Sr.Says.row(sy)), Mx.Len(Sr.Says.row(sy))), Doubled(j)), Nat.add(Mx.Len(BytesRow(w, j, sy)), Mx.Len(BytesRow(w, j, sy))))}
      (My.fits.take(c, sy, BytesRow(w, j, sy), more, u, z, t, Doubled(j), a2, b2), My.steps.five(c, BytesRow(w, j, sy), more, u, z, t, Mx.Len(j), (%er : Gc.Le(Mx.Len(j), _); d)))

def input.fits(+w: U32, +j: T8.Bytes(), +c: Mx.Cx, +sy: Sr.Says(), +more: Maybe<&2, T8.Bytes()>, +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, BytesRow(w, j, sy), more, 1n+u, z)) -> Input.fits(w, j, c, sy, u, z):
  +l = Mx.Len(Sr.Says.row(sy))
  +r = Mx.Len(BytesRow(w, j, sy))
  input.fits.by(w, j, c, sy, more, u, z, t, l, r, {==}, {==}, bytes.fits(Mx.Len(j), l, r, Mx.bytes.len(w, j, Sr.Says.row(sy))))

# the parts of Mem
def mem.flat(+c: Mx.Cx, +acc: Maybe<&2, T8.Bytes()>, +rs: Mt.Rows(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), h: Mx.Mem(c, acc, rs, m, new, old)) -> {Nt.Mem.get(m, 1n) == Nt.Mem.get(Mx.Cx.m0(c), 1n) : Nt.Wd}:
  (x, _) = h
  x

def mem.next(+c: Mx.Cx, +acc: Maybe<&2, T8.Bytes()>, +rs: Mt.Rows(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), h: Mx.Mem(c, acc, rs, m, new, old)) -> Mx.Next(c, rs, m, new, old):
  (_, (x, _)) = h
  x

def mem.opened(+c: Mx.Cx, +acc: Maybe<&2, T8.Bytes()>, +rs: Mt.Rows(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), h: Mx.Mem(c, acc, rs, m, new, old)) -> Mx.Opened(Mx.Cx.s(c), acc, c, Mt.Len(Sa.Rows.mines(rs)), m, new, old):
  (_, (_, (x, _))) = h
  x

def mem.in(+c: Mx.Cx, +acc: Maybe<&2, T8.Bytes()>, +rs: Mt.Rows(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), h: Mx.Mem(c, acc, rs, m, new, old)) -> Mx.In(acc, m, new, old):
  (_, (_, (_, x))) = h
  x

def opened.asked(+f: Fl.Val, acc: Maybe<&2, T8.Bytes()>, +c: Mx.Cx, +n: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), h: Mx.Opened(Sa.Rest.asked{f}, acc, c, n, m, new, old)) -> Mx.Lows(c, n, m, new, old):
  h

# the talk after the input
def Talk3(+z: Mx.Sx, +more: Mr.Bl()) -> Ro.Talk:
  Mr.Talk1(Mx.X.got(z), Mx.X.sent(z), Mx.X.lent(z), Ro.Wait.none{}, Mx.X.open(z), Mx.X.work(z), more, Mx.X.asked(z))

# FACT: the low words of a new main
def lows.new(+c: Mx.Cx, +rs: Mt.Rows(), +o: T.Mem(), +new: C.Spots(), +old: C.Spots(), +es: {Mx.Cx.s(c) == Sa.Rest.new{} : Sa.Rest}, +er: {rs == Nil{} : Mt.Rows()}, +d: {Nt.Mem.get(o, 25n) == Nt.Wd.num{Py.Pays.work(Mc.P.pays(Mx.Cx.p(c)))} : Nt.Wd}, +l: {Nt.Mem.get(o, 38n) == Nt.Wd.num{Py.Pays.least(Mc.P.pays(Mx.Cx.p(c)))} : Nt.Wd}, +tk: {Nt.Mem.get(o, 26n) == Nt.Wd.num{1n} : Nt.Wd},
  +rn: {Nt.Mem.get(o, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +fr: Ah.Holds(Re.Frames.tree(Nil{}), o, new, old, Tt.Turn.frame())) -> Mx.Lows(c, Mt.Len(Sa.Rows.mines(rs)), o, new, old):
  +e2 = {Equal.sym(Sa.Rest, Mx.Cx.s(c), Sa.Rest.new{}, es) : {Sa.Rest.new{} == Mx.Cx.s(c) : Sa.Rest}}
  ((%Equal.sym(Mt.Rows(), rs, Nil{}, er) : {Nt.Mem.get(o, 26n) == Nt.Wd.num{1n+Mt.Len(Sa.Rows.mines(_))} : Nt.Wd}; tk), ((%e2 : {Nt.Mem.get(o, 30n) == Nt.Wd.num{Sa.Rest.number(_)} : Nt.Wd}; rn), ((%e2 : Mx.Steer(_, Mc.P.pays(Mx.Cx.p(c)), Mx.Cx.m0(c), o); (d, l)), fr)))

def stands.at(+c: Mx.Cx, +rs: Mt.Rows(), +h: My.Stands(c, rs)) -> Sa.Rest.is_at(Mx.Cx.s(c), Mx.Cx.run(c), Mx.Cx.pl(c), rs):
  (x, _) = h
  x

def begin.by(+j: T8.Bytes(), +c: Mx.Cx, +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, BytesRow(1, j, sy), Some{j}, 1n+u, z), +ut: Ro.Talk, +es: Mr.Cl(), +ea: {Mx.X.acc(z) == None{} : Maybe<&2, T8.Bytes()>}, +en: {Mx.Cx.s(c) == Sa.Rest.new{} : Sa.Rest}, +said: Said(c, z), +ft: My.Fits(c, Mx.Len(Sr.Says.row(sy)), Nat.add(Doubled(j), Mx.X.h(z)), u), +hear: My.Hears(c, sy, Talk3(z, Mx.X.rest(z)), ut, es),
  rec: Rec(c, sy, u), hold: Ro.Claims.hold(Mx.Cx.run(c), es), right: Right(c, z), cl: Ro.Claim.holds(Mx.Cx.run(c), Ro.Claim.input{j}),
  g: Mb.Starts(Mx.Cx.p(c), Mx.Cx.v(c), u, Mx.X.got(z), Mx.X.ms(z), Mx.X.open(z), j, Sr.Says.row(sy), Mx.X.h(z), Nat.add(Doubled(j), Mx.X.h(z)), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Gc.Regs.next(V.E.r(Mx.Cx.v(c))), My.Run1(c, u, z))) -> Res(c, sy, u, z, ut):
  match said g:
    case Tuple{+as, Tuple{_, Tuple{+tk, +wk}}} Tuple{+o, Tuple{Tuple{Tuple{+f, Tuple{+d, Tuple{+l, Tuple{+tick, +rn}}}}, Tuple{+fr, +hn}}, +br}}:
      +cs = BytesRow(1, j, sy)
      +more = {Some{j} : Maybe<&2, T8.Bytes()>}
      +q = {1n+u : Nat}
      +rs = Mx.X.rs(z)
      +p = Mx.Cx.pl(c)
      +rest = Mx.X.rest(z)
      +e2 = {Equal.sym(Sa.Rest, Mx.Cx.s(c), Sa.Rest.new{}, en) : {Sa.Rest.new{} == Mx.Cx.s(c) : Sa.Rest}}
      +at = {(%en : Sa.Rest.is_at(_, Mx.Cx.run(c), p, rs); stands.at(c, rs, Mx.holds.stands(c, cs, more, q, z, t))) : Sa.Rest.is_at(Sa.Rest.new{}, Mx.Cx.run(c), p, rs)}
      +er = {rows.nil(p, Mx.Cx.run(c), rs, at) : {rs == Nil{} : Mt.Rows()}}
      +mm = {Mx.holds.mem(c, cs, more, q, z, t) : Mx.Mem(c, Mx.X.acc(z), rs, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z))}
      +tk1 = {(%en : Mr.Took(None{}, _, p, rest); (%ea : Mr.Took(_, Mx.Cx.s(c), p, rest); tk)) : Mr.Took(None{}, Sa.Rest.new{}, p, rest)}
      My.brings.step(c, sy, u, z, j, rest, Nat.add(Doubled(j), Mx.X.h(z)), ut, es, o, ft, My.ms.few(c, cs, more, q, z, t), My.ms.below(c, cs, more, q, z, t),
        (as, ({==}, ((%e2 : Mr.Took(Some{j}, _, p, rest); took.begin(p, Mx.Cx.run(c), rs, rest, j, at, tk1, cl)), wk))), Mx.holds.stands(c, cs, more, q, z, t), Mx.holds.same(c, cs, more, q, z, t),
        (Equal.trans(Nt.Wd, Nt.Mem.get(o, 1n), Nt.Mem.get(Mx.X.m(z), 1n), Nt.Mem.get(Mx.Cx.m0(c), 1n), f, mem.flat(c, Mx.X.acc(z), rs, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), mm)), ((%e2 : Ah.Holds(Sa.Rest.tree(Mx.Cx.b(c), _, rs), o, Mx.X.new(z), Mx.X.old(z), Gc.Regs.next(V.E.r(Mx.Cx.v(c)))); hn),
          lows.new(c, rs, o, Mx.X.new(z), Mx.X.old(z), en, er, d, l, tick, rn, fr))),
        (%ea : {Mx.Join(_, Some{j}) == Mx.Cx.i(c) : Maybe<&2, T8.Bytes()>}; Mx.holds.input(c, cs, more, q, z, t)), hear, rec, hold, right, br)

def begin.at(+j: T8.Bytes(), +c: Mx.Cx, +k: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, BytesRow(1, j, sy), Some{j}, 1n+u, z), +ut: Ro.Talk, +ta: Ro.Talk, +ds: Mr.Cl(), +es: Mr.Cl(), +said: Said(c, z), +hear: My.Hears(c, sy, ta, ut, es), +fr: Fresh(Mx.X.acc(z), Mx.Cx.s(c)), +et: {Talk3(z, Mx.X.rest(z)) == ta : Ro.Talk}, +ft: Input.fits(1, j, c, sy, u, z),
  rec: Rec(c, sy, u), hold: Ro.Claims.hold(Mx.Cx.run(c), es), right: Right(c, z), claim: Ro.Claims.hold(Mx.Cx.run(c), [Ro.Claim.input{j}])) -> Res(c, sy, u, z, ut):
  match fr ft claim:
    case Tuple{+ea, +en} Tuple{+f1, +f2} Tuple{cl, _}:
      +cs = BytesRow(1, j, sy)
      +more = {Some{j} : Maybe<&2, T8.Bytes()>}
      +q = {1n+u : Nat}
      +nw = Gc.Regs.next(V.E.r(Mx.Cx.v(c)))
      begin.by(j, c, sy, u, z, t, ut, es, ea, en, said, f1, (%Equal.sym(Ro.Talk, Talk3(z, Mx.X.rest(z)), ta, et) : My.Hears(c, sy, _, ut, es); hear), rec, hold, right, cl,
        Mb.begin.run(Mx.Cx.p(c), Mx.Cx.v(c), Mx.right.ok(c, k), Mx.right.lo(c, k), Mx.right.fd(c, k), u, Mx.X.got(z), Mx.X.ms(z), Mx.X.open(z), j, Sr.Says.row(sy), Mx.X.h(z), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.X.ss(z), Mx.X.xs(z), Mx.holds.fits(c, k, cs, more, q, z, t), Mx.holds.core(c, cs, more, q, z, t), Mx.X.bs(z),
          Mx.holds.cuts(c, cs, more, q, z, t), fits.top(c, Mx.Len(Sr.Says.row(sy)), Nat.add(Doubled(j), Mx.X.h(z)), u, f1), f2, My.ms.seen(c, cs, more, q, z, t), nw,
          (%en : Ah.Holds(Sa.Rest.tree(Mx.Cx.b(c), _, Mx.X.rs(z)), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), nw); mem.next(c, Mx.X.acc(z), Mx.X.rs(z), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.holds.mem(c, cs, more, q, z, t)))))

def said.wait(+c: Mx.Cx, +z: Mx.Sx, h: Said(c, z)) -> {Mr.Waits(Mx.Cx.s(c), Mt.Len(Mx.X.ms(z)), Mx.X.acc(z)) == Mx.X.wait(z) : Ro.Wait}:
  match h:
    case Tuple{_, Tuple{+w, _}}: Equal.sym(Ro.Wait, Mx.X.wait(z), Mr.Waits(Mx.Cx.s(c), Mt.Len(Mx.X.ms(z)), Mx.X.acc(z)), w)

def begin.step(+j: T8.Bytes(), +c: Mx.Cx, +k: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, BytesRow(1, j, sy), Some{j}, 1n+u, z), +ut: Ro.Talk, rec: Rec(c, sy, u), right: Right(c, z), a: First(c, Ro.Say.begin{j}, sy, z, ut)) -> Res(c, sy, u, z, ut):
  match a:
    case Tuple{+ta, Tuple{+ds, Tuple{+e, Tuple{+es, Tuple{+hear, Tuple{claim, hold}}}}}}:
      +w = Mx.X.wait(z)
      +t3 = {Talk3(z, Mx.X.rest(z)) : Ro.Talk}
      +g = {Mr.hear.begin(w, j, Mx.Cx.names(c), Mx.X.got(z), Mx.X.sent(z), Mx.X.lent(z), Mx.X.open(z), Mx.X.work(z), Mx.X.rest(z), Mx.X.asked(z), ta, ds, e) : Gc.And({w == Ro.Wait.begin{} : Ro.Wait}, Mr.Is(t3, [Ro.Claim.input{j}], ta, ds))}
      +g2 = {L.snd({w == Ro.Wait.begin{} : Ro.Wait}, Mr.Is(t3, [Ro.Claim.input{j}], ta, ds), g) : Mr.Is(t3, [Ro.Claim.input{j}], ta, ds)}
      +said = {Mx.holds.speaks(c, BytesRow(1, j, sy), Some{j}, 1n+u, z, t) : Said(c, z)}
      begin.at(j, c, k, sy, u, z, t, ut, ta, ds, es, said, hear,
        fresh.of(Mx.X.acc(z), Mx.Cx.s(c), Mt.Len(Mx.X.ms(z)), Equal.trans(Ro.Wait, Mr.Waits(Mx.Cx.s(c), Mt.Len(Mx.X.ms(z)), Mx.X.acc(z)), w, Ro.Wait.begin{}, said.wait(c, z, said), L.fst({w == Ro.Wait.begin{} : Ro.Wait}, Mr.Is(t3, [Ro.Claim.input{j}], ta, ds), g))),
        L.fst({t3 == ta : Ro.Talk}, {[Ro.Claim.input{j}] == ds : Mr.Cl()}, g2), input.fits(1, j, c, sy, Some{j}, u, z, t), rec, hold, right, (%Equal.sym(Mr.Cl(), [Ro.Claim.input{j}], ds, L.snd({t3 == ta : Ro.Talk}, {[Ro.Claim.input{j}] == ds : Mr.Cl()}, g2)) : Ro.Claims.hold(Mx.Cx.run(c), _); claim))

# FACT: a response goes to the program that asked for it
def response.by(+j: T8.Bytes(), +c: Mx.Cx, +k: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, BytesRow(2, j, sy), Some{j}, 1n+u, z), +ut: Ro.Talk, +es: Mr.Cl(), +a: T8.Bytes(), +rest: Mr.Bl(), +er: {Mx.X.rest(z) == Con{a, rest} : Mr.Bl()}, +said: Said(c, z), +hear: My.Hears(c, sy, Talk3(z, rest), ut, es), +as: Asks(Mx.X.acc(z), Mx.Cx.s(c)), +ft: Input.fits(2, j, c, sy, u, z),
  rec: Rec(c, sy, u), hold: Ro.Claims.hold(Mx.Cx.run(c), es), right: Right(c, z), claim: Ro.Claims.hold(Mx.Cx.run(c), [Ro.Claim.same{j, a}])) -> Res(c, sy, u, z, ut):
  match said as ft claim:
    case Tuple{+ak, Tuple{_, Tuple{+tk, +wk}}} Tuple{+ea, Tuple{+f, +en}} Tuple{+f1, +f2} Tuple{cl, _}:
      +cs = BytesRow(2, j, sy)
      +more = {Some{j} : Maybe<&2, T8.Bytes()>}
      +q = {1n+u : Nat}
      +rs = Mx.X.rs(z)
      +p = Mx.Cx.pl(c)
      +r0 = Mx.X.rest(z)
      +m = Mx.X.m(z)
      +new = Mx.X.new(z)
      +old = Mx.X.old(z)
      +sa = {Sa.Rest.asked{f} : Sa.Rest}
      +e2 = {Equal.sym(Sa.Rest, Mx.Cx.s(c), sa, en) : {sa == Mx.Cx.s(c) : Sa.Rest}}
      +mm = {Mx.holds.mem(c, cs, more, q, z, t) : Mx.Mem(c, Mx.X.acc(z), rs, m, new, old)}
      +tk1 = {(%en : Mr.Took(None{}, _, p, r0); (%ea : Mr.Took(_, Mx.Cx.s(c), p, r0); tk)) : Mr.Took(None{}, sa, p, r0)}
      +k2 = Mt.Len(Sa.Rows.mines(rs))
      My.brings.step(c, sy, u, z, j, rest, Nat.add(Doubled(j), Mx.X.h(z)), ut, es, m, f1, My.ms.few(c, cs, more, q, z, t), My.ms.below(c, cs, more, q, z, t),
        (ak, ({==}, ((%e2 : Mr.Took(Some{j}, _, p, rest); took.asked(p, Mx.Cx.run(c), f, r0, rest, j, a, er, tk1, cl)), wk))), Mx.holds.stands(c, cs, more, q, z, t), Mx.holds.same(c, cs, more, q, z, t),
        (mem.flat(c, Mx.X.acc(z), rs, m, new, old, mm), (mem.next(c, Mx.X.acc(z), rs, m, new, old, mm), opened.asked(f, Mx.X.acc(z), c, k2, m, new, old, (%en : Mx.Opened(_, Mx.X.acc(z), c, k2, m, new, old); mem.opened(c, Mx.X.acc(z), rs, m, new, old, mm))))),
        (%ea : {Mx.Join(_, Some{j}) == Mx.Cx.i(c) : Maybe<&2, T8.Bytes()>}; Mx.holds.input(c, cs, more, q, z, t)), hear, rec, hold, right,
        Mi.response.run(Mx.Cx.p(c), Mx.Cx.v(c), Mx.right.ok(c, k), Mx.right.lo(c, k), Mx.right.fd(c, k), u, Mx.X.got(z), Mx.X.ms(z), Mx.X.open(z), j, Sr.Says.row(sy), Mx.X.h(z), m, new, old, Mx.X.ss(z), Mx.X.xs(z), Mx.holds.fits(c, k, cs, more, q, z, t), Mx.holds.core(c, cs, more, q, z, t), Mx.X.bs(z),
          Mx.holds.cuts(c, cs, more, q, z, t), fits.top(c, Mx.Len(Sr.Says.row(sy)), Nat.add(Doubled(j), Mx.X.h(z)), u, f1), f2, My.ms.seen(c, cs, more, q, z, t)))

def response.at(+j: T8.Bytes(), +c: Mx.Cx, +k: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, BytesRow(2, j, sy), Some{j}, 1n+u, z), +ut: Ro.Talk, +ta: Ro.Talk, +ds: Mr.Cl(), +es: Mr.Cl(), +hear: My.Hears(c, sy, ta, ut, es), rec: Rec(c, sy, u), hold: Ro.Claims.hold(Mx.Cx.run(c), es), right: Right(c, z), claim: Ro.Claims.hold(Mx.Cx.run(c), ds),
  w: Mr.Answered(Mx.X.wait(z), j, Mx.X.got(z), Mx.X.sent(z), Mx.X.lent(z), Mx.X.open(z), Mx.X.work(z), Mx.X.rest(z), Mx.X.asked(z), ta, ds)) -> Res(c, sy, u, z, ut):
  match w:
    case Tuple{+ew, Tuple{+a, Tuple{+rest, Tuple{+er, Tuple{+et, +ed}}}}}:
      +said = {Mx.holds.speaks(c, BytesRow(2, j, sy), Some{j}, 1n+u, z, t) : Said(c, z)}
      response.by(j, c, k, sy, u, z, t, ut, es, a, rest, er, said, (%Equal.sym(Ro.Talk, Talk3(z, rest), ta, et) : My.Hears(c, sy, _, ut, es); hear),
        asks.of(Mx.X.acc(z), Mx.Cx.s(c), Mt.Len(Mx.X.ms(z)), Equal.trans(Ro.Wait, Mr.Waits(Mx.Cx.s(c), Mt.Len(Mx.X.ms(z)), Mx.X.acc(z)), Mx.X.wait(z), Ro.Wait.response{}, said.wait(c, z, said), ew)),
        input.fits(2, j, c, sy, Some{j}, u, z, t), rec, hold, right, (%Equal.sym(Mr.Cl(), [Ro.Claim.same{j, a}], ds, ed) : Ro.Claims.hold(Mx.Cx.run(c), _); claim))

def response.step(+j: T8.Bytes(), +c: Mx.Cx, +k: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, BytesRow(2, j, sy), Some{j}, 1n+u, z), +ut: Ro.Talk, rec: Rec(c, sy, u), right: Right(c, z), a: First(c, Ro.Say.response{j}, sy, z, ut)) -> Res(c, sy, u, z, ut):
  match a:
    case Tuple{+ta, Tuple{+ds, Tuple{+e, Tuple{+es, Tuple{+hear, Tuple{claim, hold}}}}}}:
      response.at(j, c, k, sy, u, z, t, ut, ta, ds, es, hear, rec, hold, right, claim, Mr.hear.response(Mx.X.wait(z), Mx.X.rest(z), j, Mx.Cx.names(c), Mx.X.got(z), Mx.X.sent(z), Mx.X.lent(z), Mx.X.open(z), Mx.X.work(z), Mx.X.asked(z), ta, ds, e))

# The end of the row
# ------------------

def talk.over(p: Sa.Place, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +open: Mt.Opens(), +work: Ro.Table(Pa.Offer), +rest: Mr.Bl(), +asked: Mr.Bl(), +e: {asked == Mr.Place.asked(p) : Mr.Bl()}) -> Ms.Talk.over(Mr.Talk1(got, sent, lent, Ro.Wait.none{}, open, work, rest, asked), p):
  match p:
    case Sa.Place{_, _, _, _, _, _}: ({==}, e)

def opened.end(s: Sa.Rest, acc: Maybe<&2, T8.Bytes()>, +open: Mt.Opens(), +c: Mx.Cx, +n: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +over: {Ro.Wait.is_over(Mr.Waits(s, n, acc), open) == True{} : Bool}, h: Mx.Opened(s, acc, c, n, m, new, old)) -> Mx.Lows(c, n, m, new, old):
  match s acc h:
    case Sa.Rest.new{} None{} _: K.ff(Mx.Lows(c, n, m, new, old), over)
    case Sa.Rest.new{} Some{_} h: h
    case Sa.Rest.offered{_} _ h: h
    case Sa.Rest.waits{_} _ h: h
    case Sa.Rest.asked{_} _ h: h

def join.none(acc: Maybe<&2, T8.Bytes()>) -> {acc == Mx.Join(acc, None{}) : Maybe<&2, T8.Bytes()>}:
  match acc:
    case None{}: {==}
    case Some{_}: {==}

def EndRow() -> S.Bytes():
  Rb.Name(0, Nil{})

def end.run(+c: Mx.Cx, +k: Mx.Right(c), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, EndRow(), None{}, 1n+u, z)) -> {My.Run1(c, u, z) == Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.act(Mx.Cx.b(c))}, Nil{}, Hs.At(Mx.Cx.v(c), Mx.X.h(z), Ev.Read.mem(0, Mx.X.bs(z), Mx.X.m(z))), Mc.P.fs(Mx.Cx.p(c))) : Nt.Res}:
  +v = Mx.Cx.v(c)
  +q = {1n+u : Nat}
  +n = {Ev.Read.mem(0, Mx.X.bs(z), Mx.X.m(z)) : T.Mem()}
  +v1 = {St.En(v, 0n, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.X.ss(z)) : V.Env}
  +t1 = {St.core.to(v, 0n, Mx.X.got(z), Mx.X.h(z), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.X.ss(z), Mx.X.xs(z), Mx.holds.core(c, EndRow(), None{}, q, z, t)) : V.Held(v1, Mx.X.got(z), Mx.X.h(z), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.X.ss(z), Mx.X.xs(z))}
  Mc.tag.run(Mx.Cx.p(c), v1, Mx.right.ok(c, k), Mx.right.fd(c, k), u, Mx.X.got(z), Mx.X.h(z), Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Mx.X.ss(z), Mx.X.xs(z), Mx.holds.fits(c, k, EndRow(), None{}, q, z, t), t1, Mx.X.bs(z), 0, Nil{}, Mx.holds.cuts(c, EndRow(), None{}, q, z, t),
    My.steps.five(c, EndRow(), None{}, u, z, t, 0n, K.le.of_zero(Mx.Len(EndRow()))), Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.act(Mx.Cx.b(c))}, Nil{}, Hs.At(v, Mx.X.h(z), n), Mc.P.fs(Mx.Cx.p(c))), Inl{({==}, (Nil{}, ({==}, {==})))})

def end.fin(+c: Mx.Cx, +k: Mx.Right(c), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, EndRow(), None{}, 1n+u, z), +over: {Ro.Wait.is_over(Mx.X.wait(z), Mx.X.open(z)) == True{} : Bool}, +said: Said(c, z), +stands: My.Stands(c, Mx.X.rs(z))) -> Mx.Fin(c, Talk3(z, Mx.X.rest(z)), Mx.X.rs(z), Mx.X.h(z), Ev.Read.mem(0, Mx.X.bs(z), Mx.X.m(z)), Mx.X.new(z), Mx.X.old(z)):
  match said stands:
    case Tuple{+ak, Tuple{+ew, Tuple{+tk, +wk}}} Tuple{+at, Tuple{+fine, +rf}}:
      +v = Mx.Cx.v(c)
      +q = {1n+u : Nat}
      +cs = EndRow()
      +more = {None{} : Maybe<&2, T8.Bytes()>}
      +acc = Mx.X.acc(z)
      +rs = Mx.X.rs(z)
      +h = Mx.X.h(z)
      +m = Mx.X.m(z)
      +new = Mx.X.new(z)
      +old = Mx.X.old(z)
      +ss = Mx.X.ss(z)
      +xs = Mx.X.xs(z)
      +k2 = Mt.Len(Mx.X.ms(z))
      +n = {Ev.Read.mem(0, Mx.X.bs(z), m) : T.Mem()}
      +v1 = {St.En(v, 0n, m, new, old, ss) : V.Env}
      +t1 = {Ha.held.field(v1, Mx.right.ok(c, k), Mx.X.got(z), h, m, new, old, ss, xs, St.core.to(v, 0n, Mx.X.got(z), h, m, new, old, ss, xs, Mx.holds.core(c, cs, more, q, z, t)), Mx.X.bs(z), 0) : V.Held(v1, Mx.X.got(z), h, n, new, old, ss, xs)}
      +mm = {Mx.mem.near(c, acc, rs, m, new, old, n, new, old, Mc.near.held(v, Mx.right.lo(c, k), 0n, m, new, old, ss, Mx.X.got(z), h, n, new, old, ss, xs, t1), Mx.holds.mem(c, cs, more, q, z, t)) : Mx.Mem(c, acc, rs, n, new, old)}
      +ov = {(%ew : {Ro.Wait.is_over(_, Mx.X.open(z)) == True{} : Bool}; over) : {Ro.Wait.is_over(Mr.Waits(Mx.Cx.s(c), k2, acc), Mx.X.open(z)) == True{} : Bool}}
      +ei = {Equal.trans(Maybe<&2, T8.Bytes()>, acc, Mx.Join(acc, None{}), Mx.Cx.i(c), join.none(acc), Mx.holds.input(c, cs, more, q, z, t)) : {acc == Mx.Cx.i(c) : Maybe<&2, T8.Bytes()>}}
      (Mx.holds.same(c, cs, more, q, z, t), ((talk.over(Mx.Cx.pl(c), Mx.X.got(z), Mx.X.sent(z), Mx.X.lent(z), Mx.X.open(z), Mx.X.work(z), Mx.X.rest(z), Mx.X.asked(z), ak),
        ((%ei : Ms.Rest.takes(Mx.Cx.s(c), _, Mx.Cx.pl(c), Mx.X.rest(z)); Mr.took.end(acc, Mx.Cx.s(c), Mx.Cx.pl(c), k2, Mx.X.open(z), Mx.X.rest(z), ov, tk)), Mr.rest.end(Mx.Cx.s(c), acc, Mx.Cx.pl(c), Mx.Cx.b(c), rs, Mx.X.open(z), ss, Mx.X.rest(z), ov, tk, fine, My.ms.seen(c, cs, more, q, z, t)))),
        ((at, (fine, rf)), ((ss, (xs, (St.core.of(v, 0n, m, new, old, ss, Mx.X.got(z), h, n, new, old, ss, xs, t1), (Mx.holds.offers(c, cs, more, q, z, t), wk)))),
          (L.snd(Gc.Le(Nat.add(Nat.add(Mx.Len(cs), Mx.Len(cs)), h), Mx.Cx.lim(c)), Gc.Le(3n+h, Mx.Cx.lim(c)), Mx.holds.room(c, cs, more, q, z, t)), (mem.flat(c, acc, rs, n, new, old, mm), (mem.next(c, acc, rs, n, new, old, mm),
            (opened.end(Mx.Cx.s(c), acc, Mx.X.open(z), c, k2, n, new, old, ov, mem.opened(c, acc, rs, n, new, old, mm)), (%ei : Mx.In(_, n, new, old); mem.in(c, acc, rs, n, new, old, mm))))))))))

def end.by(+c: Mx.Cx, +k: Mx.Right(c), +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, EndRow(), None{}, 1n+u, z), +ut: Ro.Talk, right: Right(c, z), g: Gc.And({Ro.Wait.is_over(Mx.X.wait(z), Mx.X.open(z)) == True{} : Bool}, {Talk3(z, Mx.X.rest(z)) == ut : Ro.Talk})) -> Mx.Ends(c, ut, 0n, 1n+u, My.Run1(c, u, z)):
  match g:
    case Tuple{+over, +eu}:
      +n = {Ev.Read.mem(0, Mx.X.bs(z), Mx.X.m(z)) : T.Mem()}
      Inr{(Mx.X.rs(z), ((Mx.X.h(z), (n, (Mx.X.new(z), (Mx.X.old(z), (u, ({==}, (end.run(c, k, u, z, t),
        (%eu : Mx.Fin(c, _, Mx.X.rs(z), Mx.X.h(z), n, Mx.X.new(z), Mx.X.old(z)); end.fin(c, k, u, z, t, over, Mx.holds.speaks(c, EndRow(), None{}, 1n+u, z, t), Mx.holds.stands(c, EndRow(), None{}, 1n+u, z, t)))))))))), right))}

# The loop
# --------

def no.steps(+n: Nat, +k: Nat, -G: Type, +h: Gc.Le(Nat.add(n, 48n+k), 0n)) -> G:
  K.ff(G, K.le.trans(48n+k, Nat.add(n, 48n+k), 0n, L.le.up(n, 48n+k), h))

def say.step(s: Ro.Say<T8.Bytes()>, +c: Mx.Cx, +k: Mx.Right(c), +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +t: My.Before(c, s, sy, u, z), +ut: Ro.Talk, +cl: Mr.Cl(), +e: {Ro.Says.hear(Con{s, sy}, True{}, Mx.Cx.names(c), Mx.X.talk(z)) == Some{Ro.Heard{ut, cl}} : Mr.Hr()}, rec: Rec(c, sy, u), right: Right(c, z), hold: Ro.Claims.hold(Mx.Cx.run(c), cl)) -> Res(c, sy, u, z, ut):
  match s:
    case Ro.Say.begin{+j}: begin.step(j, c, k, sy, u, z, t, ut, rec, right, Mr.next.split(Ro.Say.hear(Ro.Say.begin{j}, True{}, Mx.Cx.names(c), Mx.X.talk(z)), Mx.Cx.run(c), sy, Mx.Cx.names(c), ut, cl, e, hold))
    case Ro.Say.response{+j}: response.step(j, c, k, sy, u, z, t, ut, rec, right, Mr.next.split(Ro.Say.hear(Ro.Say.response{j}, True{}, Mx.Cx.names(c), Mx.X.talk(z)), Mx.Cx.run(c), sy, Mx.Cx.names(c), ut, cl, e, hold))
    case Ro.Say.submit{+w, +h}: K.none.some(Ro.Heard, Res(c, sy, u, z, ut), Ro.Heard{ut, cl}, e)
    case Ro.Say.cancel{+w}: K.none.some(Ro.Heard, Res(c, sy, u, z, ut), Ro.Heard{ut, cl}, e)
    case Ro.Say.local{+w}: local.step(w, c, k, sy, u, z, t, ut, rec, right, Mr.next.split(Ro.Say.hear(Ro.Say.local{w}, True{}, Mx.Cx.names(c), Mx.X.talk(z)), Mx.Cx.run(c), sy, Mx.Cx.names(c), ut, cl, e, hold))
    case Ro.Say.value{+w, Ro.Handle{+root, +sl}}: value.step(w, root, sl, c, k, sy, u, z, t, ut, rec, right, Mr.next.split(Ro.Say.hear(Ro.Say.value{w, Ro.Handle{root, sl}}, True{}, Mx.Cx.names(c), Mx.X.talk(z)), Mx.Cx.run(c), sy, Mx.Cx.names(c), ut, cl, e, hold))
    case Ro.Say.evict{+cells}: evict.step(cells, c, k, sy, u, z, t, ut, rec, right, Mr.also.split(Ro.Says.hear(sy, True{}, Mx.Cx.names(c), My.Talk2(z, Ro.Table.cut(~B.Item, cells, Mx.X.got(z)), Mx.X.open(z))), Mx.Cx.run(c), Nil{}, ut, cl, e, hold))
    case Ro.Say.welcome{True{}}: welcome.step(True{}, c, k, sy, u, z, t, ut, rec, right, Mr.also.split(Ro.Says.hear(sy, True{}, Mx.Cx.names(c), Mx.X.talk(z)), Mx.Cx.run(c), Nil{}, ut, cl, e, hold))
    case Ro.Say.welcome{False{}}: welcome.step(False{}, c, k, sy, u, z, t, ut, rec, right, Mr.also.split(Ro.Says.hear(sy, True{}, Mx.Cx.names(c), Mx.X.talk(z)), Mx.Cx.run(c), Nil{}, ut, cl, e, hold))

def loop(sy: Sr.Says(), q: Nat, +c: Mx.Cx, +k: Mx.Right(c)) -> Mx.Goal(c, sy, q):
  match sy q:
    case +sy 0n: +z => +t => right => +ut => +cl => +hear => hold => no.steps(Mx.W(Mx.Len(Sr.Says.row(sy))), V.E.c(Mx.Cx.v(c)), Mx.Ends(c, ut, My.Length(sy), 0n, Mx.X.run(c, 0n, z)), Mx.holds.steps(c, Sr.Says.row(sy), Ms.Says.input(sy), 0n, z, t))
    case Nil{} 1n+(+u): +z => +t => right => +ut => +cl => +hear => hold =>
      end.by(c, k, u, z, t, ut, right, Mr.ready.of(Ro.Wait.is_over(Mx.X.wait(z), Mx.X.open(z)), Talk3(z, Mx.X.rest(z)), ut, cl, hear))
    case Con{+s, +rest} 1n+(+u): +z => +t => right => +ut => +cl => +hear => hold => say.step(s, c, k, rest, u, z, t, ut, cl, hear, loop(rest, u, c, k), right, hold)
