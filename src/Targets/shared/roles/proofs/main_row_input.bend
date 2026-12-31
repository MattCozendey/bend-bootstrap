# roles: the input that a row brings to a main
# ============================================
#
# The run of Fun.input, which makes the list of the bytes from the last one to the first one, and of the two commands with an input:
# "response" and "begin". The latter writes the low words of a new main and its bottom frame, too.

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
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../pays.bend as Py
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

# A new cell of the list
# ----------------------

def Bs() -> Data:
  List<&2, Word(8n)>

# the new cell for the byte x in front of the list w of xs is at p, and then the registers are r
def Made(+v: V.Env, +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +x: Word(8n), +xs: Bs(), +w: Nt.Wd, +s: Bool, +p: Nat, +r: Gc.Regs) -> Data:
  +ws = Ti.Byte.wds(x, w)
  +n = {Nt.Mem.put(ws, m, p) : T.Mem()}
  +new2 = {Hp.New.add(s, Gc.Spot{p, 2n}, new) : C.Spots()}
  +old2 = {Hp.Old.add(s, Gc.Spot{p, 2n}, old) : C.Spots()}
  +d = Nt.Cell.is_data(Ti.Byte.cell(), ws)
  Gc.And({Nt.State.cell(Hs.At(v, h, m), Ti.Byte.cell(), ws) == Nt.Made{Nt.Wd.ptr{Ti.Byte.cell(), d, p, True{}}, R.St(n, r, V.E.g(v))} : Nt.Made},
    Gc.And(Hp.Live(V.E.y(v), V.E.q(v), V.E.max(v), r, V.E.g(v), new2, old2), Gc.And(Ah.Keeps(m, new, old, n, new2, old2), Ah.Holds(Gc.Tree.cell{Ti.Byte.cell(), d, Ti.Byte.trees(x, xs)}, n, new2, old2, Nt.Wd.ptr{Ti.Byte.cell(), d, p, True{}}))))

def made(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +ys: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, ys), +x: Word(8n), +xs: Bs(), +w: Nt.Wd, +hw: Ah.Holds(Re.Tree.of(Fs.Bytes.val(xs)), m, new, old, w), +room: Gc.Le(2n+h, V.E.most(v))) ->
  Made(v, h, m, new, old, x, xs, w, Hp.Regs.is_small(V.E.y(v), V.E.at(v, h)), h, V.E.at(v, 2n+h)):
  +s = Hp.Regs.is_small(V.E.y(v), V.E.at(v, h))
  +r = {V.E.at(v, h) : Gc.Regs}
  +eh = {Rs.at.hp(V.E.r(v), h) : {Gc.Regs.hp(r) == h : Nat}}
  %Rs.at.at(V.E.r(v), h, 2n+h) : Made(v, h, m, new, old, x, xs, w, s, h, _)
  %eh : Made(v, h, m, new, old, x, xs, w, s, _, Hp.Regs.at(r, 2n+_))
  Ah.cell(V.E.y(v), V.ok.fine(v, ok), V.E.q(v), V.E.max(v), m, r, V.E.g(v), new, old, V.held.live(v, got, h, m, new, old, ss, ys, t), Ti.Byte.cell(), Ti.Byte.wds(x, w), Ti.Byte.trees(x, xs), (Inl{({==}, {==})}, (hw, Unit{})), ({==}, ({==}, {==})),
    (%Equal.sym(Nat, Gc.Regs.hp(r), h, eh) : Gc.Le(2n+_, Hp.Regs.most(V.E.y(v), r)); %Equal.sym(Nat, Hp.Regs.most(V.E.y(v), r), V.E.most(v), Rs.at.most(V.E.r(v), V.E.y(v), h)) : Gc.Le(2n+h, _); room))

def first.put(+k: Nat, +h: Nat, +m: T.Mem(), +ws: T.Mem(), +le: Gc.Le(k, h)) -> C.First(k, m, Nt.Mem.put(ws, m, h)):
  Me.put.low(ws, k, m, h, 0n, (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Gc.Le(_, h); le))

# the run after the cell
def Listed(+v: V.Env, +got: Pr.Blocks(), +xs: Bs(), +h: Nat, +top: Nat, +ss: H.Seens(), +ys: T.Slots(), +z: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(T.Mem(), o => Hp.Ex(Nat, i => Hp.Ex(C.Spots(), new => Hp.Ex(C.Spots(), old =>
    Gc.And({z == Nt.Res.ret{w, Hs.At(v, i, o)} : Nt.Res}, Gc.And(Gc.And(Gc.Le(h, i), Gc.Le(i, top)), Gc.And(V.Held(v, got, i, o, new, old, ss, ys), Ah.Holds(Re.Tree.of(Fs.Bytes.val(xs)), o, new, old, w)))))))))

def listed.from(+v: V.Env, +got: Pr.Blocks(), +xs: Bs(), +h: Nat, +i: Nat, +top: Nat, +ss: H.Seens(), +ys: T.Slots(), +y: Nt.Res, +z: Nt.Res, +e: {y == z : Nt.Res}, +lo: Gc.Le(h, i), g: Listed(v, got, xs, i, top, ss, ys, z)) -> Listed(v, got, xs, h, top, ss, ys, y):
  match g:
    case Tuple{+w, Tuple{+o, Tuple{+j, Tuple{+new, Tuple{+old, Tuple{+ez, Tuple{Tuple{+a, +b}, r}}}}}}}: (w, (o, (j, (new, (old, (Equal.trans(Nt.Res, y, z, Nt.Res.ret{w, Hs.At(v, j, o)}, e, ez), ((K.le.trans(h, i, j, lo, a), b), r)))))))

# The bytes
# ---------

def Glue(qs: Bs(), ps: Bs()) -> Bs():
  match qs:
    case Nil{}: ps
    case Con{x, rest}: Con{x, Glue(rest, ps)}

def Args(+v: V.Env, +x: Nat, +e: Nat, +w: Nt.Wd) -> T.Mem():
  [Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{x}, Nt.Wd.num{e}, w]

def app.len(qs: Bs(), +ps: Bs()) -> {By.len(Glue(qs, ps)) == Nat.add(By.len(qs), By.len(ps)) : Nat}:
  match qs:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, n => 1n+n, By.len(Glue(rest, ps)), Nat.add(By.len(rest), By.len(ps)), app.len(rest, ps))

def app.back(qs: Bs(), +ps: Bs(), +ys: Bs()) -> {By.Back(Glue(qs, ps), ys) == By.Back(ps, By.Back(qs, ys)) : Bs()}:
  match qs:
    case Nil{}: {==}
    case Con{+x, +rest}: app.back(rest, ps, Con{x, ys})

def num.ne(b: Bool, +a: Nat, +k: Nat, +e: {Nat.is_eq(a, 1n+Nat.add(k, a)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: K.ff({True{} == False{} : Bool}, L.lin([a, k], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, L.V{0n}}], (L.le.eq(1n+Nat.add(k, a), a, Equal.sym(Nat, a, 1n+Nat.add(k, a), K.eq.nat(a, 1n+Nat.add(k, a), e))), Unit{}), {==}))

# a number that is not longer than the row
def fits.of(+v: V.Env, +ok: V.Ok(v), +h: Nat, +f: Ha.Fits(v, h), +k: Nat, +le: Gc.Le(k, By.len(V.E.all(v)))) -> {Nt.Nat.fits(k) == True{} : Bool}:
  +s = {Sr.room.short(V.E.all(v), V.E.e(v), V.E.end(v), V.E.g(v), Ha.ok.room(v, ok, Ha.ok.last(v, ok, h, f))) : Sr.Short(V.E.all(v))}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, U.to.from(k, Sr.short.le(k, V.E.all(v), le, s))) : {Nat.is_eq(_, k) == True{} : Bool}
  K.eq.refl(k)

def Again(+b: Nat) -> Nt.Ins:
  Rt.Go(Ma.Code.input(b), [Rt.L(0n), Rt.L(1n), Rt.L(4n), Rt.L(5n)])

# one round. k: how many bytes come before x
def round.does(+b: Nat, +v: V.Env, +fs: R.Funs(), +u: Nat, +h: Nat, +m: T.Mem(), +a: Nat, +k: Nat, +w: Nt.Wd, +x: Word(8n), +w2: Nt.Wd, +n: T.Mem(), +i: Nat, +ne: {Nat.is_eq(a, 1n+k) == False{} : Bool}, +fits: {Nt.Nat.fits(k) == True{} : Bool}, +byte: {Nt.Mem.byte(m, Hp.Eng.pages(V.E.g(v)), Nt.Place.of(k, V.E.e(v))) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>},
  +cell: {Nt.State.cell(Hs.At(v, h, m), Ti.Byte.cell(), Ti.Byte.wds(x, w)) == Nt.Made{w2, Hs.At(v, i, n)} : Nt.Made}, +z: Nt.Res, +run: {Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.input(b)}, Args(v, a, k, w2), Hs.At(v, i, n), fs) == z : Nt.Res}) ->
  Do.Does(Do.Fun.body(Ma.Fun.input(b)), u, Args(v, a, 1n+k, w), Hs.At(v, h, m), fs, z):
  Inr{(Equal.cong(Bool, Maybe<&2, Bool>, t => Some{t}, Nat.is_eq(a, 1n+k), False{}, ne), (Nt.Wd.num{k}, (Ti.one.less(k, fits), (Ti.Byte.wds(x, w), (w2, (Hs.At(v, i, n),
    ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.byte(m, Hp.Eng.pages(V.E.g(v)), Nt.Place.of(k, V.E.e(v))), Some{Nt.Wd.word{8n, x}}, byte) : {Nt.Wds.cons(_, Some{[w]}) == Some{Ti.Byte.wds(x, w)} : Maybe<&2, T.Mem()>}; {==}), (cell, (Args(v, a, k, w2), ({==}, run))))))))))}

def input.found(+p: Mc.Prog, +v: V.Env, +fd: Mc.Linked(p, v)) -> {Nt.Fun.find(Mc.P.fs(p), Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}) == Some{Ma.Fun.input(Mc.P.b(p))} : Maybe<&2, Nt.Fun>}:
  Mc.linked.input(p, v, fd)

# what the loop has. qs: the bytes that are left, the last one first; ps: those of the row before them
def Room(+v: V.Env, +qs: Bs(), +h: Nat) -> Data:
  Gc.Le(Nat.add(Nat.add(By.len(qs), By.len(qs)), h), V.E.most(v))

def room.next(+n: Nat, +h: Nat, +most: Nat, +r: Gc.Le(Nat.add(Nat.add(1n+n, 1n+n), h), most)) -> Gc.And(Gc.Le(2n+h, most), Gc.Le(Nat.add(Nat.add(n, n), 2n+h), most)):
  +a = {L.F{L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}, L.V{2n}} : L.F}
  (L.lin([n, h, most], L.P{L.C{2n}, L.V{1n}}, L.V{2n}, [a], (r, Unit{}), {==}), L.lin([n, h, most], L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}, [a], (r, Unit{}), {==}))

def top.next(+n: Nat, +h: Nat) -> Gc.Le(Nat.add(Nat.add(n, n), 2n+h), Nat.add(Nat.add(1n+n, 1n+n), h)):
  L.lin([n, h], L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}, [], Unit{}, {==})

def listed.top(+v: V.Env, +got: Pr.Blocks(), +xs: Bs(), +h: Nat, +top: Nat, +top2: Nat, +ss: H.Seens(), +ys: T.Slots(), +z: Nt.Res, +le: Gc.Le(top, top2), g: Listed(v, got, xs, h, top, ss, ys, z)) -> Listed(v, got, xs, h, top2, ss, ys, z):
  match g:
    case Tuple{+w, Tuple{+o, Tuple{+j, Tuple{+new, Tuple{+old, Tuple{+ez, Tuple{Tuple{+a, +b}, r}}}}}}}: (w, (o, (j, (new, (old, (ez, ((a, K.le.trans(j, top, top2, b, le)), r)))))))

# the memory after a round
def held.round(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +ys: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, ys), +ws: T.Mem(), +i: Nat, +le: Gc.Le(h, i), +new2: C.Spots(), +old2: C.Spots(), +live: Hp.Live(V.E.y(v), V.E.q(v), V.E.max(v), V.E.at(v, i), V.E.g(v), new2, old2), +keeps: Ah.Keeps(m, new, old, Nt.Mem.put(ws, m, h), new2, old2)) ->
  V.Held(v, got, i, Nt.Mem.put(ws, m, h), new2, old2, ss, ys):
  +n = {Nt.Mem.put(ws, m, h) : T.Mem()}
  +past = {V.held.past(v, ok, got, h, m, new, old, ss, ys, t) : Gc.Le(V.E.last(v), h)}
  V.held.read(v, ok, got, h, m, new, old, ss, ys, V.E.top(v), i, n, new2, old2, K.le.trans(Gc.Regs.hp(V.E.r(v)), h, i, V.held.up(v, got, h, m, new, old, ss, ys, t), le), K.le.refl(V.E.top(v)), live, keeps, first.put(V.E.top(v), h, m, ws, V.held.top(v, ok, got, h, m, new, old, ss, ys, t)),
    Equal.trans(T.Mem(), Hp.Mem.words(V.E.words(v), n, V.E.e(v)), Hp.Mem.words(V.E.words(v), m, V.E.e(v)), Nt.Bytes.words(V.E.all(v)), Me.put.low(ws, V.E.words(v), m, h, V.E.e(v), past), V.held.words(v, got, h, m, new, old, ss, ys, t)), t)

def loop.round(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +fd: Mc.Linked(p, v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +ys: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, ys), +x: Word(8n), +xs: Bs(), +w: Nt.Wd, +dw: {Nt.Wd.is_data(w) == True{} : Bool}, +rest: Bs(), +u: Nat, +ps: Bs(), +cs: S.Bytes(),
  +e: {By.Back(Glue(Con{x, rest}, ps), S.Plus(xs, cs)) == V.E.all(v) : Bs()}, +r1: Gc.Le(2n+h, V.E.most(v)), +s: Bool, d: Made(v, h, m, new, old, x, xs, w, s, h, V.E.at(v, 2n+h)),
  g: @+t2: V.Held(v, got, 2n+h, Nt.Mem.put(Ti.Byte.wds(x, w), m, h), Hp.New.add(s, Gc.Spot{h, 2n}, new), Hp.Old.add(s, Gc.Spot{h, 2n}, old), ss, ys) ->
    @+hw2: Ah.Holds(Re.Tree.of(Fs.Bytes.val(Con{x, xs})), Nt.Mem.put(Ti.Byte.wds(x, w), m, h), Hp.New.add(s, Gc.Spot{h, 2n}, new), Hp.Old.add(s, Gc.Spot{h, 2n}, old), Nt.Wd.ptr{Ti.Byte.cell(), Nt.Cell.is_data(Ti.Byte.cell(), Ti.Byte.wds(x, w)), h, True{}}) ->
    Listed(v, got, By.Back(rest, Con{x, xs}), 2n+h, Nat.add(Nat.add(By.len(rest), By.len(rest)), 2n+h), ss, ys,
      Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, By.len(ps), By.len(Glue(rest, ps)), Nt.Wd.ptr{Ti.Byte.cell(), Nt.Cell.is_data(Ti.Byte.cell(), Ti.Byte.wds(x, w)), h, True{}}), Hs.At(v, 2n+h, Nt.Mem.put(Ti.Byte.wds(x, w), m, h)), Mc.P.fs(p)))) ->
  Listed(v, got, By.Back(rest, Con{x, xs}), h, Nat.add(Nat.add(1n+By.len(rest), 1n+By.len(rest)), h), ss, ys, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, By.len(ps), 1n+By.len(Glue(rest, ps)), w), Hs.At(v, h, m), Mc.P.fs(p))):
  match d:
    case Tuple{+cell, Tuple{+live, Tuple{+keeps, +holds}}}:
      +n = By.len(rest)
      +rs = {Glue(rest, ps) : Bs()}
      +k = By.len(rs)
      +a = By.len(ps)
      +ws = {Ti.Byte.wds(x, w) : T.Mem()}
      +m2 = {Nt.Mem.put(ws, m, h) : T.Mem()}
      +new2 = {Hp.New.add(s, Gc.Spot{h, 2n}, new) : C.Spots()}
      +old2 = {Hp.Old.add(s, Gc.Spot{h, 2n}, old) : C.Spots()}
      +w2 = {Nt.Wd.ptr{Ti.Byte.cell(), Nt.Cell.is_data(Ti.Byte.cell(), ws), h, True{}} : Nt.Wd}
      +b = Mc.P.b(p)
      +fs = Mc.P.fs(p)
      +y = {Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.input(b)}, Args(v, a, k, w2), Hs.At(v, 2n+h, m2), fs) : Nt.Res}
      +up = {L.le.up(2n, h) : Gc.Le(h, 2n+h)}
      +f = {(V.held.past(v, ok, got, h, m, new, old, ss, ys, t), K.le.trans(h, 2n+h, V.E.most(v), up, r1)) : Ha.Fits(v, h)}
      +el = {(%e : {By.len(_) == Nat.add(1n+k, By.len(S.Plus(xs, cs))) : Nat}; By.back.len(Con{x, rs}, S.Plus(xs, cs))) : {By.len(V.E.all(v)) == Nat.add(1n+k, By.len(S.Plus(xs, cs))) : Nat}}
      +lk = {(%Equal.sym(Nat, By.len(V.E.all(v)), Nat.add(1n+k, By.len(S.Plus(xs, cs))), el) : Gc.Le(k, _); K.le.trans(k, 1n+k, Nat.add(1n+k, By.len(S.Plus(xs, cs))), L.le.up(1n, k), K.le.add(1n+k, By.len(S.Plus(xs, cs))))) : Gc.Le(k, By.len(V.E.all(v)))}
      +byte = {By.byte.at(k, V.E.all(v), x, m, Hp.Eng.pages(V.E.g(v)), V.E.end(v), V.E.e(v), Ha.ok.end(v, ok), Ha.ok.last(v, ok, h, f), (%e : {By.at(_, k) == Some{x} : Maybe<&2, Word(8n)>}; By.back.next(rs, x, S.Plus(xs, cs))), V.held.words(v, got, h, m, new, old, ss, ys, t)) : {Nt.Mem.byte(m, Hp.Eng.pages(V.E.g(v)), Nt.Place.of(k, V.E.e(v))) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}}
      +ne = {(%Equal.sym(Nat, k, Nat.add(n, a), app.len(rest, ps)) : {Nat.is_eq(a, 1n+_) == False{} : Bool}; num.ne(Nat.is_eq(a, 1n+Nat.add(n, a)), a, n, {==})) : {Nat.is_eq(a, 1n+k) == False{} : Bool}}
      +run = {Do.fun.run(Ma.Fun.input(b), u, Args(v, a, 1n+k, w), Hs.At(v, h, m), fs, y, input.found(p, v, fd), {==}, round.does(b, v, fs, u, h, m, a, k, w, x, w2, m2, 2n+h, ne, fits.of(v, ok, h, f, k, lk), byte, cell, y, {==})) :
        {Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.input(b)}, Args(v, a, 1n+k, w), Hs.At(v, h, m), fs) == y : Nt.Res}}
      listed.top(v, got, By.Back(rest, Con{x, xs}), h, Nat.add(Nat.add(n, n), 2n+h), Nat.add(Nat.add(1n+n, 1n+n), h), ss, ys, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.input(b)}, Args(v, a, 1n+k, w), Hs.At(v, h, m), fs), top.next(n, h),
        listed.from(v, got, By.Back(rest, Con{x, xs}), h, 2n+h, Nat.add(Nat.add(n, n), 2n+h), ss, ys, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.input(b)}, Args(v, a, 1n+k, w), Hs.At(v, h, m), fs), y, run, up,
          g(held.round(v, ok, got, h, m, new, old, ss, ys, t, ws, 2n+h, up, new2, old2, live, keeps), (%Ti.tree.con(x, xs, w, dw) : Ah.Holds(_, m2, new2, old2, w2); holds))))

def loop(qs: Bs(), q: Nat, +p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +fd: Mc.Linked(p, v), +ps: Bs(), +xs: Bs(), +cs: S.Bytes(), +e: {By.Back(Glue(qs, ps), S.Plus(xs, cs)) == V.E.all(v) : Bs()}, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +ys: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, ys),
  +w: Nt.Wd, +hw: Ah.Holds(Re.Tree.of(Fs.Bytes.val(xs)), m, new, old, w), +dw: {Nt.Wd.is_data(w) == True{} : Bool}, +room: Room(v, qs, h), +steps: Gc.Le(1n+By.len(qs), q)) ->
  Listed(v, got, By.Back(qs, xs), h, Nat.add(Nat.add(By.len(qs), By.len(qs)), h), ss, ys, Gc.Fn.run(q, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, By.len(ps), By.len(Glue(qs, ps)), w), Hs.At(v, h, m), Mc.P.fs(p))):
  match qs q:
    case +qs 0n: K.ff(Listed(v, got, By.Back(qs, xs), h, Nat.add(Nat.add(By.len(qs), By.len(qs)), h), ss, ys, Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, By.len(ps), By.len(Glue(qs, ps)), w), Hs.At(v, h, m), Mc.P.fs(p))), steps)
    case Nil{} 1n+(+u):
      +ls = {Args(v, By.len(ps), By.len(ps), w) : T.Mem()}
      (w, (m, (h, (new, (old, (Do.fun.run(Ma.Fun.input(Mc.P.b(p)), u, ls, Hs.At(v, h, m), Mc.P.fs(p), Nt.Res.ret{w, Hs.At(v, h, m)}, input.found(p, v, fd), {==}, Inl{(Equal.cong(Bool, Maybe<&2, Bool>, t => Some{t}, Nat.is_eq(By.len(ps), By.len(ps)), True{}, K.eq.refl(By.len(ps))), (w, ({==}, {==})))}),
        ((K.le.refl(h), K.le.refl(h)), (t, hw))))))))
    case Con{+x, +rest} 1n+(+u):
      +n = By.len(rest)
      +rs = {Glue(rest, ps) : Bs()}
      +k = By.len(rs)
      +a = By.len(ps)
      +s = Hp.Regs.is_small(V.E.y(v), V.E.at(v, h))
      +ws = {Ti.Byte.wds(x, w) : T.Mem()}
      +m2 = {Nt.Mem.put(ws, m, h) : T.Mem()}
      +new2 = {Hp.New.add(s, Gc.Spot{h, 2n}, new) : C.Spots()}
      +old2 = {Hp.Old.add(s, Gc.Spot{h, 2n}, old) : C.Spots()}
      +w2 = {Nt.Wd.ptr{Ti.Byte.cell(), Nt.Cell.is_data(Ti.Byte.cell(), ws), h, True{}} : Nt.Wd}
      +rn = {room.next(n, h, V.E.most(v), room) : Gc.And(Gc.Le(2n+h, V.E.most(v)), Gc.Le(Nat.add(Nat.add(n, n), 2n+h), V.E.most(v)))}
      +r1 = {L.fst(Gc.Le(2n+h, V.E.most(v)), Gc.Le(Nat.add(Nat.add(n, n), 2n+h), V.E.most(v)), rn) : Gc.Le(2n+h, V.E.most(v))}
      +r2 = {L.snd(Gc.Le(2n+h, V.E.most(v)), Gc.Le(Nat.add(Nat.add(n, n), 2n+h), V.E.most(v)), rn) : Gc.Le(Nat.add(Nat.add(n, n), 2n+h), V.E.most(v))}
      loop.round(p, v, ok, fd, got, h, m, new, old, ss, ys, t, x, xs, w, dw, rest, u, ps, cs, e, r1, s,
        made(v, ok, got, h, m, new, old, ss, ys, t, x, xs, w, hw, r1),
        +t2 => +hw2 => loop(rest, u, p, v, ok, fd, ps, Con{x, xs}, cs, e, got, 2n+h, m2, new2, old2, ss, ys, t2, w2, hw2, Ti.data.word(x, w, dw), r2, steps))

# The words of the command
# ------------------------

def last.back(+qs: Bs(), +ps: Bs(), +bs: Bs(), +j: Bs(), +cs: Bs(), +eq: {qs == By.Back(j, Nil{}) : Bs()}, +ep: {ps == By.Back(bs, Nil{}) : Bs()}) -> {By.Back(Glue(qs, ps), cs) == S.Plus(bs, S.Plus(j, cs)) : Bs()}:
  %Equal.sym(Bs(), qs, By.Back(j, Nil{}), eq) : {By.Back(Glue(_, ps), cs) == S.Plus(bs, S.Plus(j, cs)) : Bs()}
  %Equal.sym(Bs(), ps, By.Back(bs, Nil{}), ep) : {By.Back(Glue(By.Back(j, Nil{}), _), cs) == S.Plus(bs, S.Plus(j, cs)) : Bs()}
  Equal.trans(Bs(), By.Back(Glue(By.Back(j, Nil{}), By.Back(bs, Nil{})), cs), By.Back(By.Back(bs, Nil{}), By.Back(By.Back(j, Nil{}), cs)), S.Plus(bs, S.Plus(j, cs)), app.back(By.Back(j, Nil{}), By.Back(bs, Nil{}), cs),
    (%Equal.sym(Bs(), By.Back(By.Back(j, Nil{}), cs), S.Plus(j, cs), By.back.back(j, Nil{}, cs)) : {By.Back(By.Back(bs, Nil{}), _) == S.Plus(bs, S.Plus(j, cs)) : Bs()}; By.back.back(bs, Nil{}, S.Plus(j, cs))))

def back.own(+j: Bs()) -> {By.len(By.Back(j, Nil{})) == By.len(j) : Nat}:
  Equal.trans(Nat, By.len(By.Back(j, Nil{})), Nat.add(By.len(j), 0n), By.len(j), By.back.len(j, Nil{}), K.add.zero(By.len(j)))

def app.own(+j: Bs(), +bs: Bs()) -> {By.len(Glue(By.Back(j, Nil{}), By.Back(bs, Nil{}))) == By.len(S.Plus(bs, j)) : Nat}:
  Equal.trans(Nat, By.len(Glue(By.Back(j, Nil{}), By.Back(bs, Nil{}))), Nat.add(By.len(j), By.len(bs)), By.len(S.Plus(bs, j)),
    (%back.own(j) : {By.len(Glue(By.Back(j, Nil{}), By.Back(bs, Nil{}))) == Nat.add(_, By.len(bs)) : Nat}; %back.own(bs) : {By.len(Glue(By.Back(j, Nil{}), By.Back(bs, Nil{}))) == Nat.add(By.len(By.Back(j, Nil{})), _) : Nat}; app.len(By.Back(j, Nil{}), By.Back(bs, Nil{}))),
    Equal.trans(Nat, Nat.add(By.len(j), By.len(bs)), Nat.add(By.len(bs), By.len(j)), By.len(S.Plus(bs, j)), K.add.comm(By.len(j), By.len(bs)), Equal.sym(Nat, By.len(S.Plus(bs, j)), Nat.add(By.len(bs), By.len(j)), K.len.app(Word(8n), bs, j))))

def Nil.word() -> Nt.Wd:
  Nt.Wd.ctor{Pg.Program.name.nil()}

# FACT: the list of the bytes j, which come after bs
def input.run(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +fd: Mc.Linked(p, v), +u: Nat, +bs: Bs(), +j: Bs(), +cs: Bs(), +e: Ha.Cuts(v, bs, S.Plus(j, cs)), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +ys: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, ys), +room: Room(v, j, h), +steps: Gc.Le(1n+By.len(j), u)) ->
  Listed(v, got, j, h, Nat.add(Nat.add(By.len(j), By.len(j)), h), ss, ys, Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, By.len(bs), By.len(S.Plus(bs, j)), Nil.word()), Hs.At(v, h, m), Mc.P.fs(p))):
  +qs = {By.Back(j, Nil{}) : Bs()}
  +ps = {By.Back(bs, Nil{}) : Bs()}
  +top = Nat.add(Nat.add(By.len(j), By.len(j)), h)
  %back.own(bs) : Listed(v, got, j, h, top, ss, ys, Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, _, By.len(S.Plus(bs, j)), Nil.word()), Hs.At(v, h, m), Mc.P.fs(p)))
  %app.own(j, bs) : Listed(v, got, j, h, top, ss, ys, Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, By.len(ps), _, Nil.word()), Hs.At(v, h, m), Mc.P.fs(p)))
  %By.back.twice(j) : Listed(v, got, _, h, top, ss, ys, Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, By.len(ps), By.len(Glue(qs, ps)), Nil.word()), Hs.At(v, h, m), Mc.P.fs(p)))
  %back.own(j) : Listed(v, got, By.Back(qs, Nil{}), h, Nat.add(Nat.add(_, _), h), ss, ys, Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, By.len(ps), By.len(Glue(qs, ps)), Nil.word()), Hs.At(v, h, m), Mc.P.fs(p)))
  loop(qs, u, p, v, ok, fd, ps, Nil{}, cs, Equal.trans(Bs(), By.Back(Glue(qs, ps), cs), S.Plus(bs, S.Plus(j, cs)), V.E.all(v), last.back(qs, ps, bs, j, cs, {==}, {==}), e), got, h, m, new, old, ss, ys, t, Nil.word(), Inl{({==}, {==})}, {==},
    (%Equal.sym(Nat, By.len(qs), By.len(j), back.own(j)) : Gc.Le(Nat.add(Nat.add(_, _), h), V.E.most(v)); room), (%Equal.sym(Nat, By.len(qs), By.len(j), back.own(j)) : Gc.Le(1n+_, u); steps))

# the run z is that of the commands cs, with the bytes j in the low word of the input
def Brings(+p: Mc.Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +z: Nt.Res) -> Data:
  Hp.Ex(S.Bytes(), bs => Hp.Ex(Nat, i => Hp.Ex(T.Mem(), n => Hp.Ex(C.Spots(), new2 => Hp.Ex(C.Spots(), old2 => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs =>
    Gc.And({z == Mc.Run(p, v, u, By.len(bs), i, n) : Nt.Res}, Gc.And(Gc.And(Gc.And(Gc.Le(h, i), Gc.Le(i, top)), Ha.Cuts(v, bs, cs)), Gc.And(St.Core(v, got, i, n, new2, old2, ss, xs),
      Gc.And(Gc.And(St.Moves(m, new, old, n, new2, old2), Ah.Holds(Re.Tree.of(Fs.Bytes.val(j)), n, new2, old2, Nt.Mem.get(n, 27n))), H.Mines.seen(ms, open, ss))))))))))))

def Part(+c: Nt.Ins, +ls: T.Mem(), +i: Nat, +n: T.Mem(), +p: Mc.Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots()) -> Data:
  Hp.Ex(Nt.Res, z => Gc.And(Do.Does(c, u, ls, Hs.At(v, i, n), Mc.P.fs(p), z), Brings(p, v, u, got, ms, open, j, cs, h, top, m, new, old, z)))

def End(+b: Nat) -> Nt.Ins:
  Ma.Low.put(Ma.Word.at(), Rt.L(7n), Ma.Go.commands(b, Rt.L(6n)))

# the list goes to the low word
def end.part(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +bs: S.Bytes(), +e: Ha.Cuts(v, bs, cs), +i: Nat, +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +ys: T.Slots(), +w: Nt.Wd, +f: Ha.Fits(v, i),
  +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +hi: Gc.And(Gc.Le(h, i), Gc.Le(i, top)), +t: V.Held(St.En(v, 0n, m, new, old, ss), got, i, n, new2, old2, ss, ys), +hw: Ah.Holds(Re.Tree.of(Fs.Bytes.val(j)), n, new2, old2, w), +g: H.Mines.seen(ms, open, ss)) ->
  Part(End(Mc.P.b(p)), [Nt.Wd.adr{V.E.e(v)}, w1, w2, w3, w4, w5, Nt.Wd.num{By.len(bs)}, w], i, n, p, v, u, got, ms, open, j, cs, h, top, m, new, old):
  +o = {Nt.Wds.set(n, 27n, w) : T.Mem()}
  +z = {Mc.Run(p, v, u, By.len(bs), i, o) : Nt.Res}
  +tc = {St.core.of(v, 0n, m, new, old, ss, got, i, n, new2, old2, ss, ys, t) : St.Core(v, got, i, n, new2, old2, ss, ys)}
  +ci = {St.core.input(v, ok, got, i, n, new2, old2, ss, ys, w, tc) : Gc.And(St.Core(v, got, i, o, new2, old2, ss, ys), St.Moves(n, new2, old2, o, new2, old2))}
  +c2 = {L.fst(St.Core(v, got, i, o, new2, old2, ss, ys), St.Moves(n, new2, old2, o, new2, old2), ci) : St.Core(v, got, i, o, new2, old2, ss, ys)}
  +mv = {L.snd(St.Core(v, got, i, o, new2, old2, ss, ys), St.Moves(n, new2, old2, o, new2, old2), ci) : St.Moves(n, new2, old2, o, new2, old2)}
  +low = {Ha.ok.low(v, ok, i, f) : Gc.Le(32n, V.E.end(v))}
  (z, ((27n, (w, (Hs.At(v, i, o), ({==}, ({==}, (O.store(n, V.E.at(v, i), V.E.g(v), V.E.end(v), 27n, w, Ha.ok.end(v, ok), K.le.trans(28n, 32n, V.E.end(v), {==}, low), {==}), (Mc.Hint.args(v, bs), ({==}, {==})))))))),
    (bs, (i, (o, (new2, (old2, (ss, (ys, ({==}, ((hi, e), (c2, ((Mc.moves.trans(m, new, old, n, new2, old2, o, new2, old2, St.held.moves(v, lo, 0n, m, new, old, ss, got, i, n, new2, old2, ss, ys, t), mv),
      (%Equal.sym(Nt.Wd, Nt.Mem.get(o, 27n), w, Me.get.same(n, 27n, w)) : Ah.Holds(Re.Tree.of(Fs.Bytes.val(j)), o, new2, old2, _); Ah.keep(Re.Tree.of(Fs.Bytes.val(j)), n, new2, old2, o, new2, old2, L.fst(Ah.Keeps(n, new2, old2, o, new2, old2), St.Same(n, o), mv), w, hw))), g)))))))))))))

# The commands with an input
# --------------------------

def Loop(+b: Nat) -> Nt.Ins:
  Nt.Ins.call{Ma.Code.input(b), [Rt.L(0n), Rt.L(5n), Rt.L(6n), Rt.W(Nil.word())], End(b)}

def Rest(+b: Nat) -> Nt.Ins:
  Nt.Ins.let{Ma.Exp.next(), Nt.Ins.let{Nt.Exp.op{Nt.Op.add{}, Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(4n))}, Loop(b)}}

# the words before the call of the loop. bs2: up to the bytes, d: how many there are
def Before(+v: V.Env, +bs: S.Bytes(), +w: U32, +x: U32, +bs2: S.Bytes(), +ds: S.Bytes()) -> T.Mem():
  [Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(w), Nt.Wd.num{By.len(S.Plus(bs, S.Field(w)))}, S.Wd.u32(x), Nt.Wd.num{By.len(bs2)}, Nt.Wd.num{By.len(ds)}]

# the run of the loop gave the word r
def loop.end(+p: Mc.Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +m: T.Mem(), +bs: S.Bytes(), +w: U32, +x: U32, +bs2: S.Bytes(), +ds: S.Bytes(), +r: Nt.Wd, +i: Nat, +n: T.Mem(),
  +run: {Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, By.len(bs2), By.len(ds), Nil.word()), Hs.At(v, h, m), Mc.P.fs(p)) == Nt.Res.ret{r, Hs.At(v, i, n)} : Nt.Res}, g: Part(End(Mc.P.b(p)), Nt.Wds.snoc(Before(v, bs, w, x, bs2, ds), r), i, n, p, v, u, got, ms, open, j, cs, h, top, m0, new0, old0)) ->
  Part(Loop(Mc.P.b(p)), Before(v, bs, w, x, bs2, ds), h, m, p, v, u, got, ms, open, j, cs, h, top, m0, new0, old0):
  match g:
    case Tuple{+z, Tuple{d, y}}: (z, ((Args(v, By.len(bs2), By.len(ds), Nil.word()), (r, (Hs.At(v, i, n), ({==}, (run, d))))), y))

def loop.part(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +m: T.Mem(), +ss: H.Seens(), +ys: T.Slots(), +bs: S.Bytes(), +w: U32, +x: U32, +bs2: S.Bytes(), +ds: S.Bytes(), +e: Ha.Cuts(v, ds, cs), +past: Gc.Le(V.E.last(v), h), +most: Gc.Le(top, V.E.most(v)), +g: H.Mines.seen(ms, open, ss),
  l: Listed(St.En(v, 0n, m0, new0, old0, ss), got, j, h, top, ss, ys, Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.input(Mc.P.b(p))}, Args(v, By.len(bs2), By.len(ds), Nil.word()), Hs.At(v, h, m), Mc.P.fs(p)))) ->
  Part(Loop(Mc.P.b(p)), Before(v, bs, w, x, bs2, ds), h, m, p, v, u, got, ms, open, j, cs, h, top, m0, new0, old0):
  match l:
    case Tuple{+r, Tuple{+n, Tuple{+i, Tuple{+new, Tuple{+old, Tuple{+run, Tuple{Tuple{+a, +b}, Tuple{+t, +hw}}}}}}}}:
      loop.end(p, v, u, got, ms, open, j, cs, h, top, m0, new0, old0, m, bs, w, x, bs2, ds, r, i, n, run,
        end.part(p, v, ok, lo, u, got, ms, open, j, cs, h, top, m0, new0, old0, ss, ds, e, i, n, new, old, ys, r, (K.le.trans(V.E.last(v), h, i, past, a), K.le.trans(i, top, V.E.most(v), b, most)),
          Nt.Wd.num{By.len(bs)}, S.Wd.u32(w), Nt.Wd.num{By.len(S.Plus(bs, S.Field(w)))}, S.Wd.u32(x), Nt.Wd.num{By.len(bs2)}, (a, b), t, hw, g))

# the sum of the place and the length
def end.exp(+v: V.Env, +ok: V.Ok(v), +h: Nat, +f: Ha.Fits(v, h), +m: T.Mem(), +bs: S.Bytes(), +w: U32, +x: U32, +bs2: S.Bytes(), +j: Bs(), +cs: S.Bytes(), +e: Ha.Cuts(v, S.Plus(bs2, j), cs), +ex: {U32.to_nat(x) == By.len(j) : Nat}) ->
  {Nt.State.exp(Hs.At(v, h, m), Nt.Exp.op{Nt.Op.add{}, Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(4n))}, Nt.Wds.snoc(Nt.Wds.snoc(Mc.Tagged(v, bs, w), S.Wd.u32(x)), Nt.Wd.num{By.len(bs2)})) == Some{Nt.Wd.num{By.len(S.Plus(bs2, j))}} : Maybe<&2, Nt.Wd>}:
  +ls = {Nt.Wds.snoc(Nt.Wds.snoc(Mc.Tagged(v, bs, w), S.Wd.u32(x)), Nt.Wd.num{By.len(bs2)}) : T.Mem()}
  +el = {Equal.trans(Nat, By.len(S.Plus(bs2, j)), Nat.add(By.len(bs2), By.len(j)), Nat.add(By.len(j), By.len(bs2)), K.len.app(Word(8n), bs2, j), K.add.comm(By.len(bs2), By.len(j))) : {By.len(S.Plus(bs2, j)) == Nat.add(By.len(j), By.len(bs2)) : Nat}}
  +fit = {fits.of(v, ok, h, f, By.len(S.Plus(bs2, j)), Ha.cuts.pre(v, S.Plus(bs2, j), cs, e)) : {Nt.Nat.fits(By.len(S.Plus(bs2, j))) == True{} : Bool}}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hs.At(v, h, m), Rt.Op1(Nt.Op.num{}, Rt.L(4n)), ls), Some{Nt.Wd.num{U32.to_nat(x)}}, Nu.num.exp(m, V.E.at(v, h), V.E.g(v), ls, Rt.L(4n), x, {==})) :
    {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{By.len(bs2)}}, _) == Some{Nt.Wd.num{By.len(S.Plus(bs2, j))}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Nat, U32.to_nat(x), By.len(j), ex) : {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{By.len(bs2)}, Nt.Wd.num{_}) == Some{Nt.Wd.num{By.len(S.Plus(bs2, j))}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Nat, By.len(S.Plus(bs2, j)), Nat.add(By.len(j), By.len(bs2)), el) : {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{By.len(bs2)}, Nt.Wd.num{By.len(j)}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.add(By.len(bs2), By.len(j), (%el : {Nt.Nat.fits(_) == True{} : Bool}; fit))

def rest.part(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +f: Ha.Fits(v, h), +m: T.Mem(), +bs: S.Bytes(), +w: U32, +x: U32, +ex: {U32.to_nat(x) == By.len(j) : Nat}, +e: Ha.Cuts(v, S.Plus(S.Plus(S.Plus(bs, S.Field(w)), S.Field(x)), j), cs),
  g: Part(Loop(Mc.P.b(p)), Before(v, bs, w, x, S.Plus(S.Plus(bs, S.Field(w)), S.Field(x)), S.Plus(S.Plus(S.Plus(bs, S.Field(w)), S.Field(x)), j)), h, Ev.Read.mem(x, S.Plus(bs, S.Field(w)), m), p, v, u, got, ms, open, j, cs, h, top, m0, new0, old0)) ->
  Part(Rest(Mc.P.b(p)), Nt.Wds.snoc(Mc.Tagged(v, bs, w), S.Wd.u32(x)), h, Ev.Read.mem(x, S.Plus(bs, S.Field(w)), m), p, v, u, got, ms, open, j, cs, h, top, m0, new0, old0):
  match g:
    case Tuple{+z, Tuple{+d, r}}:
      +bs1 = S.Plus(bs, S.Field(w))
      +bs2 = S.Plus(bs1, S.Field(x))
      (z, ((Nt.Wd.num{By.len(bs2)}, (Mc.next.is(v, ok, h, f, bs1, x, m, Nt.Wds.snoc(Mc.Tagged(v, bs, w), S.Wd.u32(x))), (Nt.Wd.num{By.len(S.Plus(bs2, j))}, (end.exp(v, ok, h, f, Ev.Read.mem(x, bs1, m), bs, w, x, bs2, j, cs, e, ex), d)))), r))

def bytes.get(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +fd: Mc.Linked(p, v), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: V.Held(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +w: U32, +x: U32, +ds: S.Bytes(), +e: Ha.Cuts(v, S.Plus(bs, S.Field(w)), Rb.Name(x, ds)), +steps: Gc.Le(5n, u),
  g: Part(Rest(Mc.P.b(p)), Nt.Wds.snoc(Mc.Tagged(v, bs, w), S.Wd.u32(x)), h, Ev.Read.mem(x, S.Plus(bs, S.Field(w)), m), p, v, u, got, ms, open, j, cs, h, top, m0, new0, old0)) -> Part(Mc.Bytes(Mc.P.b(p)), Mc.Tagged(v, bs, w), h, m, p, v, u, got, ms, open, j, cs, h, top, m0, new0, old0):
  match g:
    case Tuple{+z, Tuple{+d, r}}: (z, (Mc.field.next(p, v, ok, fd, u, Rest(Mc.P.b(p)), got, h, m, new, old, ss, xs, f, t, bs, w, x, ds, e, steps, z, d), r))

# FACT: after the tag w comes the input j
def bytes.part(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Mc.Linked(p, v), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: V.Held(St.En(v, 0n, m0, new0, old0, ss), got, h, m, new, old, ss, xs), +bs: S.Bytes(), +w: U32,
  +e: Ha.Cuts(v, S.Plus(bs, S.Field(w)), Sr.Bytes.row(j, cs)), +room: Room(v, j, h), +steps: Gc.Le(5n+By.len(j), u), +g: H.Mines.seen(ms, open, ss)) ->
  Part(Mc.Bytes(Mc.P.b(p)), Mc.Tagged(v, bs, w), h, m, p, v, u, got, ms, open, j, cs, h, Nat.add(Nat.add(By.len(j), By.len(j)), h), m0, new0, old0):
  +n = By.len(j)
  +x = Sr.Count(n)
  +top = Nat.add(Nat.add(n, n), h)
  +v1 = {St.En(v, 0n, m0, new0, old0, ss) : V.Env}
  +bs1 = S.Plus(bs, S.Field(w))
  +bs2 = S.Plus(bs1, S.Field(x))
  +m1 = {Ev.Read.mem(x, bs1, m) : T.Mem()}
  +e2 = {Ha.cuts.name(v, bs1, x, S.Plus(j, cs), e) : Ha.Cuts(v, bs2, S.Plus(j, cs))}
  +e3 = {Ha.cuts.body(v, bs2, j, cs, e2) : Ha.Cuts(v, S.Plus(bs2, j), cs)}
  +t1 = {Ha.held.field(v1, ok, got, h, m, new, old, ss, xs, t, bs1, x) : V.Held(v1, got, h, m1, new, old, ss, xs)}
  +le = {(%Equal.sym(Nat, By.len(S.Plus(j, cs)), Nat.add(n, By.len(cs)), K.len.app(Word(8n), j, cs)) : Gc.Le(n, _); K.le.add(n, By.len(cs))) : Gc.Le(n, By.len(S.Plus(j, cs)))}
  +ex = {Ha.count.is(v, ok, h, f, n, bs2, S.Plus(j, cs), e2, le) : {U32.to_nat(x) == n : Nat}}
  bytes.get(p, v1, ok, fd, u, got, ms, open, j, cs, h, top, m0, new0, old0, m, new, old, ss, xs, f, t, bs, w, x, S.Plus(j, cs), e, K.le.trans(5n, 5n+n, u, K.le.of_zero(n), steps),
    rest.part(p, v, ok, u, got, ms, open, j, cs, h, top, m0, new0, old0, f, m, bs, w, x, ex, e3,
      loop.part(p, v, ok, lo, u, got, ms, open, j, cs, h, top, m0, new0, old0, m1, ss, xs, bs, w, x, bs2, S.Plus(bs2, j), e3, L.fst(Gc.Le(V.E.last(v), h), Gc.Le(h, V.E.most(v)), f), room, g,
        input.run(p, v1, ok, fd, u, bs2, j, cs, e2, got, h, m1, new, old, ss, xs, t1, room, K.le.trans(1n+n, 5n+n, u, L.le.up(4n, 1n+n), steps)))))

def brings.eq(+p: Mc.Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +y: Nt.Res, +z: Nt.Res, +e: {y == z : Nt.Res}, g: Brings(p, v, u, got, ms, open, j, cs, h, top, m, new, old, z)) -> Brings(p, v, u, got, ms, open, j, cs, h, top, m, new, old, y):
  %Equal.sym(Nt.Res, y, z, e) : Brings(p, v, u, got, ms, open, j, cs, h, top, m, new, old, _)
  g

def response.of(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +fd: Mc.Linked(p, v), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: St.Core(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +e: Ha.Cuts(v, bs, Rb.Name(2, Sr.Bytes.row(j, cs))), +steps: Gc.Le(5n, u),
  g: Part(Mc.Bytes(Mc.P.b(p)), Mc.Tagged(v, bs, 2), h, Ev.Read.mem(2, bs, m), p, v, u, got, ms, open, j, cs, h, top, m, new, old)) -> Brings(p, v, u, got, ms, open, j, cs, h, top, m, new, old, Mc.Run(p, v, 1n+u, By.len(bs), h, m)):
  match g:
    case Tuple{+z, Tuple{+d, r}}: brings.eq(p, v, u, got, ms, open, j, cs, h, top, m, new, old, Mc.Run(p, v, 1n+u, By.len(bs), h, m), z,
      Mc.tag.run(p, St.En(v, 0n, m, new, old, ss), ok, fd, u, got, h, m, new, old, ss, xs, f, t, bs, 2, Sr.Bytes.row(j, cs), e, steps, z, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, d)})})})})})})}), r)

# FACT: the input of a response
def response.run(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Mc.Linked(p, v), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +j: Bs(), +cs: S.Bytes(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: St.Core(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(),
  +e: Ha.Cuts(v, bs, Rb.Name(2, Sr.Bytes.row(j, cs))), +room: Room(v, j, h), +steps: Gc.Le(5n+By.len(j), u), +g: H.Mines.seen(ms, open, ss)) ->
  Brings(p, v, u, got, ms, open, j, cs, h, Nat.add(Nat.add(By.len(j), By.len(j)), h), m, new, old, Mc.Run(p, v, 1n+u, By.len(bs), h, m)):
  +v1 = {St.En(v, 0n, m, new, old, ss) : V.Env}
  +m1 = {Ev.Read.mem(2, bs, m) : T.Mem()}
  +e1 = {Ha.cuts.name(v, bs, 2, Sr.Bytes.row(j, cs), e) : Ha.Cuts(v, S.Plus(bs, S.Field(2)), Sr.Bytes.row(j, cs))}
  +t1 = {Ha.held.field(v1, ok, got, h, m, new, old, ss, xs, t, bs, 2) : V.Held(v1, got, h, m1, new, old, ss, xs)}
  response.of(p, v, ok, fd, u, got, ms, open, j, cs, h, Nat.add(Nat.add(By.len(j), By.len(j)), h), m, new, old, ss, xs, f, t, bs, e, K.le.trans(5n, 5n+By.len(j), u, K.le.of_zero(By.len(j)), steps), bytes.part(p, v, ok, lo, fd, u, got, ms, open, j, cs, h, m, new, old, m1, new, old, ss, xs, f, t1, bs, 2, e1, room, steps, g))
