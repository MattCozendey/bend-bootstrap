# A turn of the line
# ==================
#
# LAW line: each step of the start is a turn from its place to the next one.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/tests.bend as Mt
import ../../Machine/proofs/starts.bend as Be
import ../../Machine/proofs/answers.bend as An
import ../../Machine/proofs/host/low.bend as Lo
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/may_slots.bend as Ms
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/state.bend as St
import ./lanes_boot.bend as Lb
import ./lanes_boot_goes.bend as Go
import ./lanes_boot_keep.bend as Ke
import ./lanes_boot_laws.bend as Bw
import ./lanes_boot_marks.bend as Mk
import ./lanes_boot_puts.bend as Pu
import ./lanes_boot_runs.bend as Ru
import ./lanes_boot_short.bend as Sh
import ./lanes_boot_steps.bend as Bs
import ./lanes_boot_turn.bend as Tu
import ./lanes_boots.bend as B
import ./lanes_solo.bend as So
import ./lanes_state.bend as S
import ./lanes_x2.bend as X

def Cp(+z: X.Fixed, +pc: U32) -> S.Cpu:
  S.Cpu{pc, 64, U32.from_nat(Fr.Alt(0n, Bs.Top(z), False{})), 0, 4294967295}

def Rest(+z: X.Fixed, +rest: List<&2, Cd.Instr>, +u: Mm.Buffers, +pc: U32) -> Data:
  Hp.Ex(U32, kc => Bl.Block(rest, Bs.Nums(z), u, U32.add(pc, 4), kc))

def rest.of(+z: X.Fixed, +i: Cd.Instr, +rest: List<&2, Cd.Instr>, +u: Mm.Buffers, +pc: U32, +kc: U32, b: Bl.Block(Con{i, rest}, Bs.Nums(z), u, pc, kc)) -> Rest(z, rest, u, pc):
  Bt.block.step.cps(Rest(z, rest, u, pc), i, rest, Bs.Nums(z), u, pc, kc, b, +kc2 => h => (kc2, h))

def rest.at(+z: X.Fixed, +rest: List<&2, Cd.Instr>, +u: Mm.Buffers, +w: Mm.Buffers, +pc: U32, +same: Bl.Same3(u, w), h: Rest(z, rest, u, pc)) -> Bs.At(z, rest, Cp(z, U32.add(pc, 4)), w):
  (+kc, b) = h
  (U32.add(pc, 4), (kc, ({==}, Bl.block.same3(rest, Bs.Nums(z), u, w, U32.add(pc, 4), kc, same, b))))

def narrow.any(ds: Bs.Dos(), +v: Mm.Buffers, n: Bs.Narrow(v)) -> Bs.Line.narrow(ds, v):
  match ds:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      n

def common.zero(+z: X.Fixed, +u: Mm.Buffers, h: Bs.Common(z, 0, u)) -> S.Control.is(u, 0, 0):
  ((a, _), _) = h
  a

def common.five(+z: X.Fixed, +u: Mm.Buffers, h: Bs.Common(z, 0, u)) -> S.Control.is(u, 5, 0):
  ((_, (_, a)), _) = h
  a

def common.blanks(+z: X.Fixed, +u: Mm.Buffers, h: Bs.Common(z, 0, u)) -> Gc.And(Bs.Blank(u, 1), Bs.Blank(u, 2)):
  (_, ((_, a), _)) = h
  a

# A question
# ----------

def ask.to(+z: X.Fixed, +b: Ln.Buf, +req: U32, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), +co: Bs.Common(z, 0, u), +nw: Bs.Narrow(u), +me: Bs.Means(s, u), +re: Bs.Reached(z, Con{Ln.Do.ask{b, req}, ds}, s), +more: Bs.Is.more(ds), +r: Rest(z, Ln.Lines(ds), u, pc),
  h: Sh.Hosted(Bs.Two(z), vs, i, 4, Ln.Buf.number(b), req, Cp(z, U32.add(pc, 4)), u)) -> Bw.Turned(z, Bs.Asked{b, req, ds, s}, vs, i, u):
  (+w, (ran, ((+p, +lw), (+st, (w3, w4))))) = h
  +ws = Sh.Ws(4, Ln.Buf.number(b), req)
  Sh.turned(z, 0, Bs.Asked{b, req, ds, s}, Sh.Js(), vs, i, u, Cp(z, U32.add(pc, 4)), w, fine, co, p, {==}, {==}, st, Sh.count(Sh.Js(), u, w, p, {==}, {==}, Sh.common.count(z, 0, u, co)), {==},
    (rest.at(z, Ln.Lines(ds), u, w, pc, Bl.same3.low(ws, u, w, lw), r), ((Ke.says(Sh.Js(), u, w, G.Wait.wide(), 0, {==}, p, nw), more), (((w3, w4), Mk.means.low(s, ws, u, w, lw, me)), re))), ran)

def ask(+z: X.Fixed, +b: Ln.Buf, +req: U32, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +kc: U32, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), +co: Bs.Common(z, 0, u), +nw: Bs.Narrow(u), +me: Bs.Means(s, u), +re: Bs.Reached(z, Con{Ln.Do.ask{b, req}, ds}, s), +more: Bs.Is.more(ds),
  +bl: Bl.Block(Ln.Lines(Con{Ln.Do.ask{b, req}, ds}), Bs.Nums(z), u, pc, kc), rn: B.Runs(vs, Bs.Two(z), Cp(z, pc), i)) -> Bw.Turned(z, Bs.Asked{b, req, ds, s}, vs, i, u):
  +two = Bs.Two(z)
  ask.to(z, b, req, ds, s, pc, u, i, vs, fine, co, nw, me, re, more, rest.of(z, Ln.Ins(Ln.Do.ask{b, req}, U32.from_nat(2n+Ln.Len(ds))), Ln.Lines(ds), u, pc, kc, bl),
    Sh.hosted(two, vs, i, 4, Ln.Buf.number(b), 0, req, 0, pc, 64, U32.from_nat(Fr.Alt(0n, Bs.Top(z), False{})), 0, 4294967295, u, Sh.common.big(z, 0, u, co), Bt.host.const.ins(Gr.U(two), Ln.Buf.number(b), req, Ln.Lines(ds), Bs.Nums(z), u, pc, kc, 64, bl), rn))

# A test
# ------

def Less.next(b: Bool, on: Bool, +ds: Bs.Dos(), +s: Ln.State) -> Bs.Place:
  Bool.pick(Bs.Place, b, Bool.pick(Bs.Place, on, Bs.Line{Nil{}, s}, Bs.Short{}), Bs.Line{ds, s})

def less.free(+z: X.Fixed, h: Gc.Alt({True{} == False{} : Bool}, Gc.Alt({False{} == True{} : Bool}, {Bs.Free(z) == False{} : Bool}))) -> {Bs.Free(z) == False{} : Bool}:
  match h:
    case Inl{e}:
      K.ft({Bs.Free(z) == False{} : Bool}, e)
    case Inr{Inl{e}}:
      K.ff({Bs.Free(z) == False{} : Bool}, e)
    case Inr{Inr{e}}:
      e

def drop.at(+z: X.Fixed, +k: Nat, +ds: Bs.Dos(), +u: Mm.Buffers, +pc: U32, +kc: U32, +to: U32, +xs: List<&2, Cd.Instr>, +e: {to == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)) : U32}, +d: {List.drop(&2, Cd.Instr, Ln.Lines(ds), k) == xs : List<&2, Cd.Instr>}, b: Bl.Block(Ln.Lines(ds), Bs.Nums(z), u, U32.add(pc, 4), kc)) -> Bs.At(z, xs, Cp(z, to), u):
  Bt.block.drop.cps(Bs.At(z, xs, Cp(z, to), u), k, Ln.Lines(ds), Bs.Nums(z), u, U32.add(pc, 4), kc, b, +kc2 => c =>
    (to, (kc2, ({==}, (%d : Bl.Block(_, Bs.Nums(z), u, to, kc2); %Equal.sym(U32, to, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)), e) : Bl.Block(List.drop(&2, Cd.Instr, Ln.Lines(ds), k), Bs.Nums(z), u, _, kc2); c)))))

def less.spot(b: Bool, on: Bool, +z: X.Fixed, +k: U32, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +kc: U32, +u: Mm.Buffers, +e: {U32.is_lt(Ln.State.ans(s), k) == b : Bool}, +nw: Bs.Narrow(u), +me: Gc.And(S.Control.is(u, 4, Ln.State.ans(s)), Bs.Means(s, u)), +re: Bs.Reached(z, Con{Ln.Do.less{k, on}, ds}, s),
  fit: Gc.Alt({b == False{} : Bool}, Gc.Alt({on == True{} : Bool}, {Bs.Free(z) == False{} : Bool})), +bl: Bl.Block(Ln.Lines(ds), Bs.Nums(z), u, U32.add(pc, 4), kc)) -> Bs.Spot(z, Less.next(b, on, ds, s), Cp(z, Mt.Next(True{}, b, pc, Ln.Skip(on, Ln.Len(ds)))), u):
  match b on e re fit:
    case True{} True{} e re _:
      (drop.at(z, Ln.Len(ds), ds, u, pc, kc, U32.add(pc, Ln.Skip(True{}, Ln.Len(ds))), Ln.Lines(Nil{}), Ln.skip.on(pc, Ln.Len(ds)), Ln.lines.jump(ds), bl), (Unit{}, (me, Go.less.stop(z, k, ds, s, e, re))))
    case True{} False{} _ _ f:
      (drop.at(z, 1n+Ln.Len(ds), ds, u, pc, kc, U32.add(pc, Ln.Skip(False{}, Ln.Len(ds))), [Bt.Stop5Instr()], Ln.skip.off(pc, Ln.Len(ds)), Ln.lines.stop(ds), bl), (nw, less.free(z, f)))
    case False{} _ e re _:
      ((U32.add(pc, 4), (kc, ({==}, bl))), (narrow.any(ds, u, nw), (me, Go.less.goes(z, k, on, ds, s, e, re))))

def less.status(b: Bool, on: Bool, +ds: Bs.Dos(), +s: Ln.State) -> {0 == Bs.Place.status(Less.next(b, on, ds, s)) : U32}:
  match b on:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def less.to(+b: Bool, +on: Bool, +z: X.Fixed, +k: U32, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), +co: Bs.Common(z, 0, u), +e: {U32.is_lt(Ln.State.ans(s), k) == b : Bool}, +nw: Bs.Narrow(u), +me: Gc.And(S.Control.is(u, 4, Ln.State.ans(s)), Bs.Means(s, u)), +re: Bs.Reached(z, Con{Ln.Do.less{k, on}, ds}, s),
  +fit: Gc.Alt({b == False{} : Bool}, Gc.Alt({on == True{} : Bool}, {Bs.Free(z) == False{} : Bool})), r: Rest(z, Ln.Lines(ds), u, pc), ran: Tu.Ran(Bs.Two(z), vs, i, u, Cp(z, Mt.Next(True{}, b, pc, Ln.Skip(on, Ln.Len(ds)))), u, 0)) -> Bw.Turned(z, Less.next(b, on, ds, s), vs, i, u):
  (+kc, +bl) = r
  +pl = Less.next(b, on, ds, s)
  +y = Cp(z, Mt.Next(True{}, b, pc, Ln.Skip(on, Ln.Len(ds))))
  Sh.turned(z, 0, pl, Nil{}, vs, i, u, y, u, fine, co, {==}, {==}, {==}, (%less.status(b, on, ds, s) : S.Control.is(u, 0, _); common.zero(z, u, co)), Sh.common.count(z, 0, u, co), {==},
    less.spot(b, on, z, k, ds, s, pc, kc, u, e, nw, me, re, fit, bl), (%less.status(b, on, ds, s) : Tu.Ran(Bs.Two(z), vs, i, u, y, u, _); ran))

def less(+z: X.Fixed, +k: U32, +on: Bool, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +kc: U32, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), +co: Bs.Common(z, 0, u), +nw: Bs.Narrow(u), +r4: S.Control.is(u, 4, Ln.State.ans(s)), +me: Bs.Means(s, u), +re: Bs.Reached(z, Con{Ln.Do.less{k, on}, ds}, s), +fit: Ru.Fit(Ln.Do.less{k, on}, ds, z, s),
  +bl: Bl.Block(Ln.Lines(Con{Ln.Do.less{k, on}, ds}), Bs.Nums(z), u, pc, kc), rn: B.Runs(vs, Bs.Two(z), Cp(z, pc), i)) -> Bw.Turned(z, Less.next(U32.is_lt(Ln.State.ans(s), k), on, ds, s), vs, i, u):
  +two = Gr.U(Bs.Two(z))
  +alt = U32.from_nat(Fr.Alt(0n, Bs.Top(z), False{}))
  +a = Ln.State.ans(s)
  +d = Ln.Skip(on, Ln.Len(ds))
  +b = U32.is_lt(a, k)
  less.to(b, on, z, k, ds, s, pc, u, i, vs, fine, co, {==}, nw, (r4, me), re, fit, rest.of(z, Ln.Ins(Ln.Do.less{k, on}, U32.from_nat(2n+Ln.Len(ds))), Ln.Lines(ds), u, pc, kc, bl),
    Tu.turn(Bs.Two(z), vs, i, 0, pc, 64, alt, 0, 4294967295, u, False{}, Mt.Next(True{}, b, pc, d), 64, alt, 0, 4294967295, u,
      Tu.reads(two, pc, 64, alt, 0, 4294967295, u, False{}, Mt.Next(True{}, b, pc, d), 64, alt, 0, 4294967295, u,
        An.tests_turn(1, True{}, b, a, 0, k, 0, u, two, pc, 64, alt, 0, 4294967295, 0, d, Bt.test.ans.ins(two, k, d, Ln.Lines(ds), Bs.Nums(z), u, pc, kc, 64, a, r4, common.five(z, u, co), bl), Mt.lt(a, 0, k, 0, u, True{}, two, pc, 64, alt, 0, 4294967295, 0, d), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), {==}, rn))

# A register
# ----------

def ans.put(s: Ln.State, +i: Nat, +lo: U32, +hi: U32) -> {Ln.State.ans(s) == Ln.State.ans(Ln.State.put(s, i, lo, hi)) : U32}:
  match s:
    case Ln.State{_, _, _, _, _}:
      {==}

def Reg.says(r: Ln.Reg, +m: Mm.Buffers) -> Data:
  match r:
    case Ln.Reg{+i, +lo, +hi}:
      Mk.Says(Bs.Is.loose(i), m, i, lo, hi)

def reg.says(+r: Ln.Reg, +q: Ln.Reg, +m: Mm.Buffers, e: {r == q : Ln.Reg}, h: Reg.says(r, m)) -> Reg.says(q, m):
  %e : Reg.says(_, m)
  h

def find.pick(b: Bool, +j: Nat, +lo: U32, +hi: U32, +rest: Maybe<&2, Ln.Reg>, +i: Nat, +l: U32, +h: U32, +m: Mm.Buffers, +q: {Nat.is_eq(j, i) == b : Bool}, x: Mk.Says(Bs.Is.loose(j), m, j, lo, hi), t: {rest == Some{Ln.Reg{i, l, h}} : Maybe<&2, Ln.Reg>} -> Mk.Says(Bs.Is.loose(i), m, i, l, h), e: {Bool.pick(Maybe<&2, Ln.Reg>, b, Some{Ln.Reg{j, lo, hi}}, rest) == Some{Ln.Reg{i, l, h}} : Maybe<&2, Ln.Reg>}) -> Mk.Says(Bs.Is.loose(i), m, i, l, h):
  match b e:
    case True{} f:
      reg.says(Ln.Reg{j, lo, hi}, Ln.Reg{i, l, h}, m, K.some.inj(Ln.Reg, Ln.Reg{j, lo, hi}, Ln.Reg{i, l, h}, f), x)
    case False{} f:
      t(f)

def find(rs: Mk.Rg(), +i: Nat, +l: U32, +h: U32, +m: Mm.Buffers, r: Bs.Regs(rs, m), e: Lb.Has(rs, i, Ln.Reg{i, l, h})) -> Mk.Says(Bs.Is.loose(i), m, i, l, h):
  match rs r:
    case Nil{} _:
      K.none.some(Ln.Reg, Mk.Says(Bs.Is.loose(i), m, i, l, h), Ln.Reg{i, l, h}, e)
    case Con{Ln.Reg{+j, +lo, +hi}, +rest} Tuple{Tuple{_, Tuple{_, x}}, t}:
      find.pick(Nat.is_eq(j, i), j, lo, hi, Lb.Find(rest, i), i, l, h, m, {==}, x, f => find(rest, i, l, h, m, t, f), e)

# a word of a buffer with a page that nobody has written
def blank.pick(b: Bool, +p: Nat, +i: Nat, +v: Mm.Buffers, +b2: U32, +e: {Nat.is_eq(i, p) == b : Bool}, +l: Gc.Le(1n+i, 1n+p), x: {Me.Read(v, b2, U32.from_nat(p)) == Some{0} : Maybe<&2, U32>}, t: Gc.Le(1n+i, p) -> {Me.Read(v, b2, U32.from_nat(i)) == Some{0} : Maybe<&2, U32>}) -> {Me.Read(v, b2, U32.from_nat(i)) == Some{0} : Maybe<&2, U32>}:
  match b:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : {Me.Read(v, b2, U32.from_nat(_)) == Some{0} : Maybe<&2, U32>}
      x
    case False{}:
      t(K.lt.le(i, p, K.lt.before(i, p, K.le.lt(i, 1n+p, l), e)))

def blank.read(n: Nat, +i: Nat, +v: Mm.Buffers, +b: U32, +l: Gc.Le(1n+i, n), h: Bs.Blank.words(n, v, b)) -> {Me.Read(v, b, U32.from_nat(i)) == Some{0} : Maybe<&2, U32>}:
  match n l h:
    case 0n l _:
      K.lt.zero({Me.Read(v, b, U32.from_nat(i)) == Some{0} : Maybe<&2, U32>}, i, K.le.lt(i, 0n, l))
    case 1n++p +l Tuple{x, t}:
      blank.pick(Nat.is_eq(i, p), p, i, v, b, {==}, l, x, m => blank.read(p, i, v, b, m, t))

def page.read(+v: Mm.Buffers, +b: U32, +q: U32, +i: Nat, +one: S.Yes(U32.is_le(1, q)), +li: Gc.Le(1n+i, 129n), h: Bs.Blank(v, b), z: Ln.Pages(v, b, q)) -> {Me.Read(v, b, U32.from_nat(i)) == Some{0} : Maybe<&2, U32>}:
  (_, (+n, (e, r))) = h
  (+sz, +lt) = z
  +en = K.some.inj(U32, U32.mul(q, 16384), n, (%sz : {_ == Some{n} : Maybe<&2, U32>}; e))
  blank.read(U32.to_nat(n), i, v, b, (%en : Gc.Le(1n+i, U32.to_nat(_)); K.le.trans(1n+i, 129n, U32.to_nat(U32.mul(q, 16384)), li, K.le.trans(129n, U32.to_nat(16384), U32.to_nat(U32.mul(q, 16384)), {==}, Q.le.nat(16384, U32.mul(q, 16384), Bt.u32.mul.page.le(1, q, one, lt))))), r)

def RegFit(+i: Nat, +lo: U32, s: Ln.State) -> Data:
  match s:
    case Ln.State{+q0, +q1, +q2, _, +rs}:
      Gc.Alt(Gc.And(Ru.Far(i, G.Reg.start()), Ru.Far(i, G.Reg.base())), Gc.Alt(Gc.And(Ru.Far(i, G.Reg.base()), Lb.Has(rs, 27n, Ln.Reg{27n, 0, 0})),
        Gc.And(Gc.And({i == 27n : Nat}, {lo == G.Start.bytes() : U32}), Gc.And(S.Yes(U32.is_le(1, q1)), S.Yes(U32.is_le(1, q2))))))

def base.zero(+m: Mm.Buffers, h: W.Holds(m, 0, St.At(27n), 0, 0)) -> S.Control.is(m, G.Reg.base(), 0):
  (a, _) = h
  a

def base.now(+i: Nat, +lo: U32, +hi: U32, +w: Mm.Buffers, e: {i == 27n : Nat}, l: {lo == G.Start.bytes() : U32}, h: W.Holds(w, 0, St.At(i), lo, hi)) -> S.Control.is(w, G.Reg.base(), G.Start.bytes()):
  (a, _) = h
  %l : S.Control.is(w, G.Reg.base(), _)
  %e : S.Control.is(w, St.At(_), lo)
  a

def count(s: Ln.State, +i: Nat, +lo: U32, +hi: U32, +u: Mm.Buffers, +w: Mm.Buffers, +p: Pu.Puts(Ru.Js(i), u, w), +there: W.Holds(w, 0, St.At(i), lo, hi), me: Bs.Means(s, u), +b1: Bs.Blank(u, 1), +b2: Bs.Blank(u, 2), c: So.Early.count(u), f: RegFit(i, lo, s)) -> So.Early.count(w):
  match s me f:
    case Ln.State{_, _, _, _, _} _ Inl{Tuple{+a, +b}}:
      Sh.count(Ru.Js(i), u, w, p, a, b, c)
    case Ln.State{_, _, _, _, +rs} Tuple{_, r} Inr{Inl{Tuple{+b, e}}}:
      Inl{Ke.says(Ru.Js(i), u, w, G.Reg.base(), 0, b, p, base.zero(u, find(rs, 27n, 0, 0, u, r, e)))}
    case Ln.State{_, +q1, +q2, _, _} Tuple{Tuple{_, Tuple{z1, z2}}, _} Inr{Inr{Tuple{Tuple{e, l}, Tuple{+o1, +o2}}}}:
      Inr{Inr{(base.now(i, lo, hi, w, e, l, there), ((%Ke.read.of(u, w, 1, 128, Pu.beside(Ru.Js(i), u, w, 1, {==}, p)) : {_ == Some{0} : Maybe<&2, U32>}; page.read(u, 1, q1, 128n, o1, {==}, b1, z1)),
        (0, (%Ke.read.of(u, w, 2, 0, Pu.beside(Ru.Js(i), u, w, 2, {==}, p)) : {_ == Some{0} : Maybe<&2, U32>}; page.read(u, 2, q2, 0n, o2, {==}, b2, z2)))))}}

def narrow.reg(ds: Bs.Dos(), +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +p: Pu.Puts(Ru.Js(i), u, w), +n: Bs.Narrow(u), h: Gc.Alt(Ru.Far(i, G.Wait.wide()), Ru.Ends(ds))) -> Bs.Line.narrow(ds, w):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{_, _} Inl{+a}:
      Ke.says(Ru.Js(i), u, w, G.Wait.wide(), 0, a, p, n)
    case Con{_, _} Inr{e}:
      Empty.absurd(Bs.Narrow(w), e)

def puts.of(+i: Nat, +lo: U32, +hi: U32, +u: Mm.Buffers, +w: Mm.Buffers, +l0: {U32.is_lt(St.At(i), 127) == True{} : Bool}, +l1: {U32.is_lt(U32.add(St.At(i), 1), 127) == True{} : Bool}, h: W.First(u, 0, St.At(i), lo, hi, w)) -> Pu.Puts(Ru.Js(i), u, w):
  (+c, (a, b)) = h
  (lo, (c, (l0, (a, (hi, (w, (l1, (b, {==}))))))))

def reg.of(+i: Nat, +lo: U32, +ds: Bs.Dos(), s: Ln.State, h: Ru.Fit.reg(i, lo, ds, s)) -> Gc.And(Gc.And(Gc.And(Gc.Le(6n, i), Gc.And(Gc.And(Ru.Far(i, 0), Ru.Far(i, 1)), Gc.And(Ru.Far(i, 4), Ru.Far(i, 5)))), Gc.Alt(Ru.Far(i, G.Wait.wide()), Ru.Ends(ds))), RegFit(i, lo, s)):
  match s h:
    case Ln.State{_, _, _, _, _} Tuple{a, Tuple{b, c}}:
      ((a, b), c)

# what a write needs of the place
def Was(+z: X.Fixed, +s: Ln.State, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Bs.Common(z, 0, u), Bs.Narrow(u)), Gc.And(S.Control.is(u, 4, Ln.State.ans(s)), Bs.Means(s, u)))

def means.reg(+s: Ln.State, +i: Nat, +lo: U32, +hi: U32, +u: Mm.Buffers, +w: Mm.Buffers, +p: Pu.Puts(Ru.Js(i), u, w), +fi: {Nm.fits(Nu.n31(), i) == True{} : Bool}, +gi: Gc.Le(6n, i), +a4: Ru.Far(i, 4), +hp: W.Put(u, 0, St.At(i), lo, hi, w), h: Gc.And(S.Control.is(u, 4, Ln.State.ans(s)), Bs.Means(s, u))) -> Gc.And(S.Control.is(w, 4, Ln.State.ans(Ln.State.put(s, i, lo, hi))), Bs.Means(Ln.State.put(s, i, lo, hi), w)):
  (r4, me) = h
  ((%ans.put(s, i, lo, hi) : S.Control.is(w, 4, _); Ke.says(Ru.Js(i), u, w, 4, Ln.State.ans(s), a4, p, r4)), Mk.means.put(s, i, lo, hi, u, w, fi, gi, hp, me))

def count.reg(+z: X.Fixed, +s: Ln.State, +i: Nat, +lo: U32, +hi: U32, +u: Mm.Buffers, +w: Mm.Buffers, +p: Pu.Puts(Ru.Js(i), u, w), +there: W.Holds(w, 0, St.At(i), lo, hi), +co: Bs.Common(z, 0, u), +me: Bs.Means(s, u), b: Gc.And(Bs.Blank(u, 1), Bs.Blank(u, 2)), f: RegFit(i, lo, s)) -> So.Early.count(w):
  (b1, b2) = b
  count(s, i, lo, hi, u, w, p, there, me, b1, b2, Sh.common.count(z, 0, u, co), f)

def reg.end(+z: X.Fixed, +i: Nat, +lo: U32, +hi: U32, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +u: Mm.Buffers, +w: Mm.Buffers, +n: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), was: Was(z, s, u), +re: Bs.Reached(z, ds, Ln.State.put(s, i, lo, hi)), +fi: {Nm.fits(Nu.n31(), i) == True{} : Bool}, +hp: W.Put(u, 0, St.At(i), lo, hi, w), +p: Pu.Puts(Ru.Js(i), u, w), +r: Rest(z, Ln.Lines(ds), u, pc),
  f: Gc.And(Gc.And(Gc.And(Gc.Le(6n, i), Gc.And(Gc.And(Ru.Far(i, 0), Ru.Far(i, 1)), Gc.And(Ru.Far(i, 4), Ru.Far(i, 5)))), Gc.Alt(Ru.Far(i, G.Wait.wide()), Ru.Ends(ds))), RegFit(i, lo, s)), ran: Tu.Ran(Bs.Two(z), vs, n, u, Cp(z, U32.add(pc, 4)), w, 0)) -> Bw.Turned(z, Bs.Line{ds, Ln.State.put(s, i, lo, hi)}, vs, n, u):
  ((+co, +nw), (+r4, +me)) = was
  (((+gi, ((+a0, +a1), (+a4, +a5))), nar), rf) = f
  Sh.turned(z, 0, Bs.Line{ds, Ln.State.put(s, i, lo, hi)}, Ru.Js(i), vs, n, u, Cp(z, U32.add(pc, 4)), w, fine, co, p, a1, a5, Ke.says(Ru.Js(i), u, w, 0, 0, a0, p, common.zero(z, u, co)),
    count.reg(z, s, i, lo, hi, u, w, p, W.puts.there(u, 0, St.At(i), lo, hi, w, St.at.ne.next(i, fi), hp), co, me, common.blanks(z, u, co), rf), {==},
    (rest.at(z, Ln.Lines(ds), u, w, pc, Bl.same3.put(u, 0, St.At(i), lo, hi, w, hp, {==}), r), (narrow.reg(ds, i, u, w, p, nw, nar), (means.reg(s, i, lo, hi, u, w, p, fi, gi, a4, hp, (r4, me)), re))), ran)

def reg.to(+z: X.Fixed, +i: Nat, +lo: U32, +hi: U32, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +u: Mm.Buffers, +w: Mm.Buffers, +n: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), was: Was(z, s, u), +re: Bs.Reached(z, ds, Ln.State.put(s, i, lo, hi)), +fi: {Nm.fits(Nu.n31(), i) == True{} : Bool},
  +l0: {U32.is_lt(St.At(i), 127) == True{} : Bool}, +l1: {U32.is_lt(U32.add(St.At(i), 1), 127) == True{} : Bool}, f: Ru.Fit.reg(i, lo, ds, s), +hp: W.Put(u, 0, St.At(i), lo, hi, w), +r: Rest(z, Ln.Lines(ds), u, pc), ran: Tu.Ran(Bs.Two(z), vs, n, u, Cp(z, U32.add(pc, 4)), w, 0)) -> Bw.Turned(z, Bs.Line{ds, Ln.State.put(s, i, lo, hi)}, vs, n, u):
  reg.end(z, i, lo, hi, ds, s, pc, u, w, n, vs, fine, was, re, fi, hp, puts.of(i, lo, hi, u, w, l0, l1, W.first(u, 0, St.At(i), lo, hi, w, hp)), r, reg.of(i, lo, ds, s, f), ran)

def set.can(+z: X.Fixed, +i: Nat, +lo: Cd.Word32, +hi: Cd.Word32, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +kc: U32, +u: Mm.Buffers, +n: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), was: Was(z, s, u), +re: Bs.Reached(z, Con{Ln.Do.set{i, Cd.Ref.const{lo, hi}}, ds}, s), good: Bt.Slot.free(Gr.U(Bs.Two(z)), i), f: Ru.Fit.reg(i, Re.Number(Bs.Nums(z), lo), ds, s),
  +bl: Bl.Block(Ln.Lines(Con{Ln.Do.set{i, Cd.Ref.const{lo, hi}}, ds}), Bs.Nums(z), u, pc, kc), rn: B.Runs(vs, Bs.Two(z), Cp(z, pc), n), can: W.Can.two(u, 0, St.At(i), Re.Number(Bs.Nums(z), lo), Re.Hi.of(Bs.Nums(z), lo, hi))) -> Bw.Turned(z, Bs.Line{ds, Ln.State.put(s, i, Re.Number(Bs.Nums(z), lo), Re.Hi.of(Bs.Nums(z), lo, hi))}, vs, n, u):
  (+fi, (+gp, (+l0, +l1))) = good
  (+w, +hp) = can
  +two = Gr.U(Bs.Two(z))
  +alt = U32.from_nat(Fr.Alt(0n, Bs.Top(z), False{}))
  +a = Re.Number(Bs.Nums(z), lo)
  +b = Re.Hi.of(Bs.Nums(z), lo, hi)
  +x = {Cd.Ref.const{lo, hi} : Cd.Ref}
  +y1 = De.Pack(Ma.Op.number(Ma.Op.set{}), 1, 1, 0)
  +y2 = U32.sub(kc, pc)
  reg.to(z, i, a, b, ds, s, pc, u, w, n, vs, fine, was, Go.set(z, i, x, ds, s, re), fi, l0, l1, f, hp, rest.of(z, Ln.Ins(Ln.Do.set{i, x}, U32.from_nat(2n+Ln.Len(ds))), Ln.Lines(ds), u, pc, kc, bl),
    Tu.turn(Bs.Two(z), vs, n, 0, pc, 64, alt, 0, 4294967295, u, False{}, U32.add(pc, 4), 64, alt, 0, 4294967295, w,
      Tu.sets(two, pc, 64, alt, 0, 4294967295, u, False{}, U32.add(pc, 4), 64, alt, 0, 4294967295, w,
        Be.does_none(58, two, pc, 64, alt, 0, 4294967295, 0, U32.from_nat(i), a, b, y1, y2, u, False{}, U32.add(pc, 4), 64, alt, 0, 4294967295, U32.from_nat(i), a, b, 64, w,
          Ms.ins.start(two, u, pc, 64, 58, 0, U32.from_nat(i), a, b, y1, y2, Bt.reg.const.ins(two, U32.from_nat(i), lo, hi, Ln.Lines(ds), Bs.Nums(z), u, pc, kc, 64, bl)), Be.changes_set(two, pc, 64, alt, 0, 4294967295, 0, U32.from_nat(i), a, b, y1, y2, u, w, hp, gp), ({==}, {==}))), {==}, rn))

def was.can(+z: X.Fixed, +s: Ln.State, +u: Mm.Buffers, +two: U32, +i: Nat, +a: U32, +b: U32, l: K.P2({U32.is_lt(St.At(i), 127) == True{} : Bool}, {U32.is_lt(U32.add(St.At(i), 1), 127) == True{} : Bool}), h: Was(z, s, u)) -> W.Can.two(u, 0, St.At(i), a, b):
  (l0, l1) = l
  ((co, _), _) = h
  Bt.can.ctl.slot(u, i, a, b, Sh.common.big(z, 0, u, co), l1, l0)

def free.low(+two: U32, +i: Nat, h: Bt.Slot.free(two, i)) -> K.P2({U32.is_lt(St.At(i), 127) == True{} : Bool}, {U32.is_lt(U32.add(St.At(i), 1), 127) == True{} : Bool}):
  (_, (_, l)) = h
  l

def good.low(+two: U32, +i: Nat, h: Bt.Slot.good(two, i)) -> K.P2({U32.is_lt(St.At(i), 127) == True{} : Bool}, {U32.is_lt(U32.add(St.At(i), 1), 127) == True{} : Bool}):
  (_, (_, l)) = h
  l

def set(x: Cd.Ref, +z: X.Fixed, +i: Nat, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +kc: U32, +u: Mm.Buffers, +n: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), +was: Was(z, s, u), +re: Bs.Reached(z, Con{Ln.Do.set{i, x}, ds}, s), fit: Ru.Fit(Ln.Do.set{i, x}, ds, z, s),
  +bl: Bl.Block(Ln.Lines(Con{Ln.Do.set{i, x}, ds}), Bs.Nums(z), u, pc, kc), rn: B.Runs(vs, Bs.Two(z), Cp(z, pc), n)) -> Bw.Turned(z, Bs.Line{ds, Ln.State.put(s, i, Re.Lo(Bs.Nums(z), x), Re.Hi(Bs.Nums(z), x))}, vs, n, u):
  match x re fit bl:
    case Cd.Ref.const{+lo, +hi} +re Tuple{+g, Tuple{_, f}} +bl:
      set.can(z, i, lo, hi, ds, s, pc, kc, u, n, vs, fine, was, re, g, f, bl, rn, was.can(z, s, u, Gr.U(Bs.Two(z)), i, Re.Number(Bs.Nums(z), lo), Re.Hi.of(Bs.Nums(z), lo, hi), free.low(Gr.U(Bs.Two(z)), i, g), was))
    case Cd.Ref.local{_} _ Tuple{_, Tuple{e, _}} _:
      Empty.absurd(Bw.Turned(z, Bs.Line{ds, Ln.State.put(s, i, 0, 0)}, vs, n, u), e)
    case Cd.Ref.cell{_, _} _ Tuple{_, Tuple{e, _}} _:
      Empty.absurd(Bw.Turned(z, Bs.Line{ds, Ln.State.put(s, i, 0, 0)}, vs, n, u), e)
    case Cd.Ref.reg{_} _ Tuple{_, Tuple{e, _}} _:
      Empty.absurd(Bw.Turned(z, Bs.Line{ds, Ln.State.put(s, i, 0, 0)}, vs, n, u), e)
    case Cd.Ref.any{} _ Tuple{_, Tuple{e, _}} _:
      Empty.absurd(Bw.Turned(z, Bs.Line{ds, Ln.State.put(s, i, 0, 0)}, vs, n, u), e)

def said.can(+z: X.Fixed, +i: Nat, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +kc: U32, +u: Mm.Buffers, +n: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), +was: Was(z, s, u), +re: Bs.Reached(z, Con{Ln.Do.said{i}, ds}, s), good: Bt.Slot.good(Gr.U(Bs.Two(z)), i), f: Ru.Fit.reg(i, Ln.State.ans(s), ds, s), +r4: S.Control.is(u, 4, Ln.State.ans(s)), +r5: S.Control.is(u, 5, 0),
  +bl: Bl.Block(Ln.Lines(Con{Ln.Do.said{i}, ds}), Bs.Nums(z), u, pc, kc), rn: B.Runs(vs, Bs.Two(z), Cp(z, pc), n), can: W.Can.two(u, 0, St.At(i), Ln.State.ans(s), 0)) -> Bw.Turned(z, Bs.Line{ds, Ln.State.put(s, i, Ln.State.ans(s), 0)}, vs, n, u):
  (+fi, (+gp, (+l0, +l1))) = good
  (+w, +hp) = can
  +two = Gr.U(Bs.Two(z))
  +alt = U32.from_nat(Fr.Alt(0n, Bs.Top(z), False{}))
  +a = Ln.State.ans(s)
  +y1 = De.Pack(Ma.Op.number(Ma.Op.set{}), 3, 1, 0)
  reg.to(z, i, a, 0, ds, s, pc, u, w, n, vs, fine, was, Go.said(z, i, ds, s, re), fi, l0, l1, f, hp, rest.of(z, Ln.Ins(Ln.Do.said{i}, U32.from_nat(2n+Ln.Len(ds))), Ln.Lines(ds), u, pc, kc, bl),
    Tu.turn(Bs.Two(z), vs, n, 0, pc, 64, alt, 0, 4294967295, u, False{}, U32.add(pc, 4), 64, alt, 0, 4294967295, w,
      Tu.reads(two, pc, 64, alt, 0, 4294967295, u, False{}, U32.add(pc, 4), 64, alt, 0, 4294967295, w,
        An.does_none(58, two, pc, 64, alt, 0, 4294967295, 0, U32.from_nat(i), a, 0, y1, 2, u, False{}, U32.add(pc, 4), 64, alt, 0, 4294967295, U32.from_nat(i), a, 0, 64, w,
          Bt.reg.ans.ins(two, U32.from_nat(i), Ln.Lines(ds), Bs.Nums(z), u, pc, kc, 64, a, r4, r5, bl), An.changes_set(two, pc, 64, alt, 0, 4294967295, 0, U32.from_nat(i), a, 0, y1, 2, u, w, hp, gp), ({==}, {==}))), {==}, rn))

def said(+z: X.Fixed, +i: Nat, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +kc: U32, +u: Mm.Buffers, +n: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), +co: Bs.Common(z, 0, u), +nw: Bs.Narrow(u), +r4: S.Control.is(u, 4, Ln.State.ans(s)), +me: Bs.Means(s, u), +re: Bs.Reached(z, Con{Ln.Do.said{i}, ds}, s), fit: Ru.Fit(Ln.Do.said{i}, ds, z, s),
  +bl: Bl.Block(Ln.Lines(Con{Ln.Do.said{i}, ds}), Bs.Nums(z), u, pc, kc), rn: B.Runs(vs, Bs.Two(z), Cp(z, pc), n)) -> Bw.Turned(z, Bs.Line{ds, Ln.State.put(s, i, Ln.State.ans(s), 0)}, vs, n, u):
  (+g, f) = fit
  +was = {((co, nw), (r4, me)) : Was(z, s, u)}
  said.can(z, i, ds, s, pc, kc, u, n, vs, fine, was, re, g, f, r4, common.five(z, u, co), bl, rn, was.can(z, s, u, Gr.U(Bs.Two(z)), i, Ln.State.ans(s), 0, good.low(Gr.U(Bs.Two(z)), i, g), was))

# The line
# --------

def one(d: Ln.Do, +z: X.Fixed, +ds: Bs.Dos(), +s: Ln.State, +pc: U32, +kc: U32, +u: Mm.Buffers, +n: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), +co: Bs.Common(z, 0, u), +nw: Bs.Narrow(u), +r4: S.Control.is(u, 4, Ln.State.ans(s)), +me: Bs.Means(s, u), +re: Bs.Reached(z, Con{d, ds}, s), +fit: Ru.Fit(d, ds, z, s),
  +bl: Bl.Block(Ln.Lines(Con{d, ds}), Bs.Nums(z), u, pc, kc), rn: B.Runs(vs, Bs.Two(z), Cp(z, pc), n)) -> Bw.Turned(z, Bs.Line.next(z, Con{d, ds}, s), vs, n, u):
  match d re fit bl:
    case Ln.Do.ask{+b, +req} +re fit0 +bl:
      (+more, _) = fit0
      ask(z, b, req, ds, s, pc, kc, u, n, vs, fine, co, nw, me, re, more, bl, rn)
    case Ln.Do.less{+k, +on} +re +fit +bl:
      less(z, k, on, ds, s, pc, kc, u, n, vs, fine, co, nw, r4, me, re, fit, bl, rn)
    case Ln.Do.set{+i, +x} +re +fit +bl:
      set(x, z, i, ds, s, pc, kc, u, n, vs, fine, ((co, nw), (r4, me)), re, fit, bl, rn)
    case Ln.Do.said{+i} +re +fit +bl:
      said(z, i, ds, s, pc, kc, u, n, vs, fine, co, nw, r4, me, re, fit, bl, rn)

def at(+z: X.Fixed, +rich: Ru.Rich(z), +d: Ln.Do, +ds: Bs.Dos(), +s: Ln.State, +fine: X.Fixed.fine(z), +zc: S.Cpu, +u: Mm.Buffers, +n: U32, +vs: B.Vars(), +hm: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, h: Bs.Here(z, Bs.Line{Con{d, ds}, s}, zc, u), rn: B.Runs(vs, Bs.Two(z), zc, n)) -> Bw.Turned(z, Bs.Line.next(z, Con{d, ds}, s), vs, n, u):
  ((co, _), ((+pc, (+kc, (+e, bl))), (nw, ((r4, me), +re)))) = h
  one(d, z, ds, s, pc, kc, u, n, vs, fine, co, nw, r4, me, re, Ru.fit.of(d, ds, z, s, Ru.known(z, Con{d, ds}, s, hm, rich, re)), bl, (%e : B.Runs(vs, Bs.Two(z), _, n); rn))

def fine.most(+z: X.Fixed, h: X.Fixed.fine(z)) -> {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}:
  (_, (a, _)) = h
  a

def Riches() -> Type:
  @+z: X.Fixed -> X.Fixed.fine(z) -> Ru.Rich(z)

# LAW
def line(rich: Riches()) -> Bw.Line.law():
  +z => +d => +ds => +s => +fine => +zc => +u => h => +i => +vs => rn => at(z, rich(z)(fine), d, ds, s, fine, zc, u, i, vs, fine.most(z, fine), h, rn)
