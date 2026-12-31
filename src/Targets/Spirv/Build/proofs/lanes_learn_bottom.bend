# The first lane begins to look at a jump to the bottom frame
# ============================================================
#
# The first jump of the lane may go on with the bottom frame. When it is the end of a turn of the program, that is Bottom.learns.law of lanes_bottom.bend. It may also be a jump to another function, with this frame: then the
# lane asks for the word of the frame, and nothing more. LEMMA before: both ways the walk begins as at any other jump. LEMMA turn: the same for the whole turn, as `turn` of lanes_learn_turn.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_note_run.bend as Nr
import ./lanes_before.bend as Be
import ./lanes_bottom.bend as Bm
import ./lanes_learn_begins.bend as Lb
import ./lanes_learn_turn.bend as Lt
import ./lanes_last_jump.bend as Lj

def Vals() -> Data:
  List<&2, U32>

# Another function, with the bottom frame
# ---------------------------------------

def Us4(+vs: Vals(), +xl: U32, +xh: U32, +yh: U32, +d: U32, +k: U32) -> Le.Sets():
  Be.Us4(vs, J.Goto(), xl, xh, G.Bottom.bytes(), yh, d, 2, k)

# the word of the frame is another one: nothing is done, whether the lanes work together or not
def ends(b: Bool, +vs: Vals(), +v: Mm.Buffers, +xl: U32, +xh: U32, +yh: U32, +d: U32, +k: U32, +g: U32, +r: Le.Room(vs), +rd: {Me.Read(v, 1, Bm.Bottom.word()) == Some{g} : Maybe<&2, U32>}, +ne: {U32.is_eq(g, xl) == False{} : Bool}, +e: {U32.is_ne(U32.and(1, U32.and(T.D(vs, G.On()), 1)), 0) == b : Bool}) ->
  J.Runs(Be.Ends(), Le.Puts(Us4(vs, xl, xh, yh, d, k), vs), v, Le.Puts(Us4(vs, xl, xh, yh, d, k), vs), v):
  match b:
    case True{}:
      +us = {Us4(vs, xl, xh, yh, d, k) : Le.Sets()}
      +x = U32.and(1, U32.and(T.D(vs, G.On()), 1))
      T.go.yes(Ma.And(Be.To(), Ma.And(G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())))), G.When(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), Bm.Inner()), us, vs, Nil{}, v, x, Some{Me.St{Le.Puts(us, vs), v}}, r, {==}, Unit{}, {==}, e,
        T.go.no(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), Bm.Inner(), us, vs, Nil{}, v, Me.Bit(U32.is_eq(g, xl)), r, {==}, Unit{},
          T.ev.op(Sh.Bin.eq{}, Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X(), us, vs, Nil{}, v, g, xl, Me.Bit(U32.is_eq(g, xl)), T.ev.at(1, G.K(U32.shrn(G.Bottom.bytes(), 2n)), us, vs, Nil{}, v, Bm.Bottom.word(), g, {==}, rd), {==}, {==}), Wo.bit.no(U32.is_eq(g, xl), ne)))
    case False{}:
      +us = {Us4(vs, xl, xh, yh, d, k) : Le.Sets()}
      T.go.no(Ma.And(Be.To(), Ma.And(G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())))), G.When(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), Bm.Inner()), us, vs, Nil{}, v, U32.and(1, U32.and(T.D(vs, G.On()), 1)), r, {==}, Unit{}, {==}, e)

def Zs(+xl: U32, +xh: U32, +yh: U32, +d: U32, +p: U32) -> Le.Sets():
  Be.Zs(G.Bottom.bytes(), yh, p, J.Goto(), xl, xh, G.Bottom.bytes(), yh, d)

def whole(+vs: Vals(), +v: Mm.Buffers, +xl: U32, +xh: U32, +yh: U32, +d: U32, +k: U32, +ds: Vals(), +r: Le.Room(vs), +h1: {U32.is_eq(xh, 1920) == False{} : Bool}, +en: J.Runs(Be.Ends(), Le.Puts(Us4(vs, xl, xh, yh, d, k), vs), v, Le.Puts(Us4(vs, xl, xh, yh, d, k), vs), v),
  +mid: J.Runs(Be.Goes(), Le.Puts(Us4(vs, xl, xh, yh, d, k), vs), v, ds, v), +tail: J.Runs(G.When(Be.Lates(), G.Late()), ds, v, ds, v)) -> J.Runs(G.Before(), Le.Puts(Be.Us0(vs, J.Goto(), xl, xh, G.Bottom.bytes(), yh, d, 2, k), vs), v, ds, v):
  +fin = {Some{Me.St{ds, v}} : R.End()}
  +u0 = {Be.Us0(vs, J.Goto(), xl, xh, G.Bottom.bytes(), yh, d, 2, k) : Le.Sets()}
  +u1 = {Con{Le.Known{G.KL(), G.Bottom.bytes()}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{G.KH(), yh}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.KF(), xl}, u2} : Le.Sets()}
  +u4 = {Us4(vs, xl, xh, yh, d, k) : Le.Sets()}
  +ws = {Le.Puts(u4, vs) : Vals()}
  +c5 = {Sh.Code.if{Be.First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Be.Rest(), Ma.End()} : Sh.Code}
  +c4 = {Ma.Let(G.Goes(), Ma.Join(Be.To(), Ma.Shr(G.V(Ma.Code()), 7)), c5) : Sh.Code}
  +c3 = {Ma.Let(G.KF(), G.Pick(Be.To(), Ma.X(), G.V(Ma.PD())), c4) : Sh.Code}
  +c2 = {Ma.Let(G.KH(), G.Pick(Be.One(), Ma.XH(), Ma.YH()), c3) : Sh.Code}
  +x = Me.Bit(U32.is_eq(xh, 1920))
  T.go.set(G.KL(), G.Pick(Be.One(), Ma.X(), Ma.Y()), c2, u0, vs, Nil{}, v, G.Bottom.bytes(), fin, r, {==}, Unit{}, Be.picked(False{}, xl, G.Bottom.bytes()),
  T.go.set(G.KH(), G.Pick(Be.One(), Ma.XH(), Ma.YH()), c3, u1, vs, Nil{}, v, yh, fin, r, {==}, Unit{}, Be.picked(False{}, xh, yh),
  T.go.set(G.KF(), G.Pick(Be.To(), Ma.X(), G.V(Ma.PD())), c4, u2, vs, Nil{}, v, xl, fin, r, {==}, Unit{}, Be.picked(True{}, xl, d),
  T.go.set(G.Goes(), Ma.Join(Be.To(), Ma.Shr(G.V(Ma.Code()), 7)), c5, u3, vs, Nil{}, v, 1, fin, r, {==}, Unit{}, {==},
  R.if.no(o => {o == fin : R.End()}, Be.First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Be.Rest(), Ma.End(), 0, 0, ws, v, x,
    T.ev.is(Be.First(), u4, vs, Nil{}, v, x, r, {==}, Unit{}, T.ev.op(Sh.Bin.and{}, Be.To(), Ma.Eq(Ma.XH(), G.K(1920)), u4, vs, Nil{}, v, 1, x, x, {==}, {==}, Nr.both(True{}, U32.is_eq(xh, 1920)))), Wo.bit.no(U32.is_eq(xh, 1920), h1),
  Equal.trans(R.End(), R.Then(Me.Code.run(Be.Rest(), 0, 0, 0, ws, v), Ma.End(), 0, 0), Me.Code.run(Be.Rest(), 0, 0, 0, ws, v), fin, Jp.nothing(Me.Code.run(Be.Rest(), 0, 0, 0, ws, v), 0, 0),
  Equal.trans(R.End(), Me.Code.run(Be.Rest(), 0, 0, 0, ws, v), Me.Code.run(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), 0, 0, 0, ws, v), fin,
    Le.seq(Be.Ends(), G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), 0, ws, v, ws, v, en),
  Equal.trans(R.End(), Me.Code.run(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), 0, 0, 0, ws, v), Me.Code.run(G.When(Be.Lates(), G.Late()), 0, 0, 0, ds, v), fin,
    Le.seq(Be.Goes(), G.When(Be.Lates(), G.Late()), 0, ws, v, ds, v, mid), tail))))))))

def Begun(+vs: Vals(), +v: Mm.Buffers, +yh: U32, +p: U32) -> Type:
  Sigma<Vals(), ws => J.Runs(G.Before(), vs, v, ws, v) & J.Sets(vs, ws, J.Learn.vars()) & J.Learn.begins(ws, G.Bottom.bytes(), yh, p)>

def other(+vs: Vals(), +v: Mm.Buffers, +xl: U32, +xh: U32, +yh: U32, +d: U32, +k: U32, +p: U32, +g: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hc: S.Vars.has(vs, Ma.Code(), J.Goto()), +hx: S.Vars.has(vs, Ma.XL(), xl), +hxh: S.Vars.has(vs, Ma.XHi(), xh), +hy: S.Vars.has(vs, Ma.YL(), G.Bottom.bytes()), +hyh: S.Vars.has(vs, Ma.YHi(), yh), +hd: S.Vars.has(vs, Ma.PD(), d), +hq: S.Vars.has(vs, G.Late.var(), 2), +hk: S.Vars.has(vs, Ma.Left(), k), +hp: S.Vars.has(vs, Ma.Pc(), p),
  +h1: {U32.is_eq(xh, 1920) == False{} : Bool}, +ef: {J.Jump.is_frame(yh) == True{} : Bool}, +ek: {U32.is_ne(k, 0) == True{} : Bool}, +rd: {Me.Read(v, 1, Bm.Bottom.word()) == Some{g} : Maybe<&2, U32>}, +ne: {U32.is_eq(g, xl) == False{} : Bool}) -> Begun(vs, v, yh, p):
  +r = {T.room(vs, long) : Le.Room(vs)}
  +l = G.Bottom.bytes()
  +us = {Be.Us0(vs, J.Goto(), xl, xh, l, yh, d, 2, k) : Le.Sets()}
  +self = {Le.selfs(us, vs, (hc, (hx, (hxh, (hy, (hyh, (hd, (T.held(vs, G.On(), r, {==}), (hq, (hk, Unit{})))))))))) : {Le.Puts(us, vs) == vs : Vals()}}
  +Z = {Zs(xl, xh, yh, d, p) : Le.Sets()}
  +ws = {Le.Puts(Z, vs) : Vals()}
  +run = {Be.begins(vs, v, J.Goto(), xl, xh, l, yh, d, k, p, l, yh, r, {==}, {==}, hp, ef, ek) : J.Runs(Be.Goes(), Le.Puts(Us4(vs, xl, xh, yh, d, k), vs), v, Le.Puts(Z, Le.Puts(us, vs)), v)}
  (ws, ((%self : J.Runs(G.Before(), _, v, ws, v);
      whole(vs, v, xl, xh, yh, d, k, ws, r, h1, ends(U32.is_ne(U32.and(1, U32.and(T.D(vs, G.On()), 1)), 0), vs, v, xl, xh, yh, d, k, g, r, rd, ne, {==}), (%self : J.Runs(Be.Goes(), Le.Puts(Us4(vs, xl, xh, yh, d, k), vs), v, Le.Puts(Z, _), v); run), Be.late(ws, v, Le.room.puts(Z, vs, r), 0, Le.knows(Z, vs, G.Late.var(), 0, r, {==}, {==}), {==}))),
    ((Z, ({==}, ({==}, {==}))), (Le.knows(Z, vs, G.KL(), l, r, {==}, {==}), (Le.knows(Z, vs, G.KH(), yh, r, {==}, {==}), (Le.knows(Z, vs, G.CL(), l, r, {==}, {==}), (Le.knows(Z, vs, G.CH(), yh, r, {==}, {==}), (Le.knows(Z, vs, G.KF(), 0, r, {==}, {==}), (Le.knows(Z, vs, G.J(), 0, r, {==}, {==}), (Le.knows(Z, vs, G.Ent(), 0, r, {==}, {==}),
      (Le.knows(Z, vs, G.Late.var(), 0, r, {==}, {==}), (Le.knows(Z, vs, G.Stage(), 12, r, {==}, {==}), (Le.knows(Z, vs, Ma.Next(), p, r, {==}, {==}), (Le.knows(Z, vs, Ma.Many.var(), 0, r, {==}, {==}), Le.knows(Z, vs, G.Taken(), 1, r, {==}, {==})))))))))))))))

# LEMMA before. g: the word of the bottom frame
def before(b: Bool, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +d: U32, +k: U32, +p: U32, +g: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hc: S.Vars.has(vs, Ma.Code(), J.Goto()), +hx: S.Vars.has(vs, Ma.XL(), xl), +hxh: S.Vars.has(vs, Ma.XHi(), xh), +hy: S.Vars.has(vs, Ma.YL(), G.Bottom.bytes()), +hyh: S.Vars.has(vs, Ma.YHi(), yh), +hd: S.Vars.has(vs, Ma.PD(), d), +hq: S.Vars.has(vs, G.Late.var(), 2), +hk: S.Vars.has(vs, Ma.Left(), k), +hp: S.Vars.has(vs, Ma.Pc(), p),
  +ho: S.Vars.has(vs, G.On(), 1), +hm: S.Vars.has(vs, G.Mode(), m), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +hj: S.Vars.has(vs, G.Join(), 0), +h1: {U32.is_eq(xh, 1920) == False{} : Bool}, +ef: {J.Jump.is_frame(yh) == True{} : Bool}, +ek: {U32.is_ne(k, 0) == True{} : Bool}, +nm: {U32.is_eq(m, G.Mode.off()) == False{} : Bool},
  +rd: {Me.Read(v, 1, Bm.Bottom.word()) == Some{g} : Maybe<&2, U32>}, +no: S.Link.is(v, two, G.At.ground(), 0), +lm: S.Link.is(v, two, G.At.mode(), m), +e: {U32.is_eq(g, xl) == b : Bool}) -> Begun(vs, v, yh, p):
  match b:
    case True{}:
      Bm.bottom.learns()(vs)(v)(two)(xl)(xh)(yh)(m)(k)(p)(long)(hc)(hx)(hxh)(hy)(hyh)(ho)(hm)(hr)(hj)(hq)(hk)(hp)(h1)(ef)(ek)(nm)((%Q.eq.of(g, xl, e) : {Me.Read(v, 1, Bm.Bottom.word()) == Some{_} : Maybe<&2, U32>}; rd))(no)(lm)
    case False{}:
      other(vs, v, xl, xh, yh, d, k, p, g, long, hc, hx, hxh, hy, hyh, hd, hq, hk, hp, h1, ef, ek, rd, e)

# The whole turn
# --------------

# what the lane has there too, behind the head of the turn
def Alone(+xs: Vals(), +v: Mm.Buffers, +two: Nat, +m: U32) -> Data:
  K.P2(K.P2(S.Vars.has(xs, G.On(), 1), K.P2(S.Vars.has(xs, G.Mode(), m), K.P2(S.Vars.has(xs, G.Rel(), Gr.U(Sl.Slice.links(two))), S.Vars.has(xs, G.Join(), 0)))),
    K.P2({U32.is_eq(m, G.Mode.off()) == False{} : Bool}, K.P2(S.Link.is(v, two, G.At.ground(), 0), S.Link.is(v, two, G.At.mode(), m))))

def turned(+vs: Vals(), +v: Mm.Buffers, +xs: Vals(), +two: Nat, +m: U32, +xl: U32, +xh: U32, +yh: U32, +d: U32, +k: U32, +p: U32, +a: U32, +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), f: Lt.Fetched(xs, J.Goto(), Lt.Way.goto{}, xl, xh, G.Bottom.bytes(), yh, d, k, p), o: Alone(xs, v, two, m),
  +h1: {U32.is_eq(xh, 1920) == False{} : Bool}, +ef: {J.Jump.is_frame(yh) == True{} : Bool}, +ek: {U32.is_ne(k, 0) == True{} : Bool}, +rd: {Me.Read(v, 1, Bm.Bottom.word()) == Some{a} : Maybe<&2, U32>}, mk: Lt.Marked(Lt.Way.goto{}, xs, v)) -> Lt.Turned(vs, v, xs, v, G.Bottom.bytes(), yh, p, k):
  (((+hc, +ea), (+hx, (+hxh, (+hy, +hyh)))), ((+hd, (+hq, (+hk, +hp))), (+ha, (+hs, +hf)))) = f
  ((+ho, (+hm, (+hr, +hj))), (+nm, (+no, +lm))) = o
  (+g, (+run, +nz)) = mk
  +ys = {Me.With(U32, xs, G.Goes(), 0, g) : Vals()}
  +r = {T.room(xs, long) : Le.Room(xs)}
  +s = {Lt.goes(xs, g) : J.Sets(xs, ys, [G.Goes()])}
  +ly = {Jo.long.sets(xs, ys, [G.Goes()], long, s) : {List.length(&2, U32, ys) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
  +zs = {Lj.Start(ys) : Vals()}
  +js = {List.append(&2, U32, [G.Goes()], [G.Taken(), G.Goes()]) : Vals()}
  +t = {T.sets.then(xs, ys, zs, [G.Goes()], [G.Taken(), G.Goes()], s, Lb.start(ys)) : J.Sets(xs, zs, js)}
  Lt.turned.of(Lt.Way.goto{}, vs, v, xs, v, g, J.Goto(), G.Bottom.bytes(), yh, p, k, head, hc, ea, run,
    Lb.begins.in(ys, v, J.Goto(), Lt.Num(Lt.Way.goto{}), g, k, p, G.Bottom.bytes(), yh, ly, {==}, {==}, T.sets.stay(xs, ys, [G.Goes()], Ma.Code(), J.Goto(), r, {==}, s, hc), ea, T.sets.stay(xs, ys, [G.Goes()], Ma.Left(), k, r, {==}, s, hk),
      Le.with.same(xs, G.Goes(), 0, g, Le.there(xs, G.Goes(), r, {==})), (%Equal.sym(Bool, U32.is_eq(g, 0), False{}, nz) : {Bool.not(_) == True{} : Bool}; {==}), T.sets.stay(xs, ys, [G.Goes()], G.Again(), 0, r, {==}, s, ha), T.sets.stay(xs, ys, [G.Goes()], Ma.Sp(), 1, r, {==}, s, hs), T.sets.stay(xs, ys, [G.Goes()], G.Fail(), 0, r, {==}, s, hf), ek,
      before(U32.is_eq(a, xl), zs, v, two, xl, xh, yh, m, d, k, p, a, Jo.long.sets(xs, zs, js, long, t), T.sets.stay(xs, zs, js, Ma.Code(), J.Goto(), r, {==}, t, hc), T.sets.stay(xs, zs, js, Ma.XL(), xl, r, {==}, t, hx), T.sets.stay(xs, zs, js, Ma.XHi(), xh, r, {==}, t, hxh), T.sets.stay(xs, zs, js, Ma.YL(), G.Bottom.bytes(), r, {==}, t, hy), T.sets.stay(xs, zs, js, Ma.YHi(), yh, r, {==}, t, hyh),
        T.sets.stay(xs, zs, js, Ma.PD(), d, r, {==}, t, hd), T.sets.stay(xs, zs, js, G.Late.var(), 2, r, {==}, t, hq), T.sets.stay(xs, zs, js, Ma.Left(), k, r, {==}, t, hk), T.sets.stay(xs, zs, js, Ma.Pc(), p, r, {==}, t, hp), T.sets.stay(xs, zs, js, G.On(), 1, r, {==}, t, ho), T.sets.stay(xs, zs, js, G.Mode(), m, r, {==}, t, hm),
        T.sets.stay(xs, zs, js, G.Rel(), Gr.U(Sl.Slice.links(two)), r, {==}, t, hr), T.sets.stay(xs, zs, js, G.Join(), 0, r, {==}, t, hj), h1, ef, ek, nm, rd, no, lm, {==})))
