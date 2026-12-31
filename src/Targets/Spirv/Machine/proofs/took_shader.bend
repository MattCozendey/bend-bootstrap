import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/alone.bend as Al
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ./together.bend as T
import ./together_order.bend as Or
import ./together_exp.bend as Xt
import ./together_jump.bend as Jt
import ./together_code.bend as Ct
import ../../Shader/proofs/whole.bend as W
import ./together_shader.bend as Ss
import ./together_start.bend as Sa
import ./took_code.bend as Tc
import ./took.bend as Tk

# The laws of ./together_shader.bend and ./together_start.bend for the count of ./took.bend
# ==========================================================================================

# LAW: from a jump to the loop, the lane does its turns, and goes on after it
def loop(+ts: T.Touches(), k: Nat, +f: F.Fix, +t: Sh.Exp, +b: Sh.Code, +h: U32, +rest: List<&2, Sx.Block>, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +r: Nat, +vo: Lo.Yes(C.Vars.ok(f)),
  +ok: Lo.Yes(Lo.Loop.ok(t, b, f, h)), g: {Lo.Loop.run(k, t, b, F.Fix.lane(f), vs, m) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Loop.touches(k, t, b, F.Fix.lane(f), vs, m), ts), +bs: C.Placed(Lo.Loop.blocks(t, b, F.Fix.ids(f), h, rest), f),
  next: Jt.Jump(ts, f, U32.add(h, 3), C.St.vs(s), C.St.bs(s), r)) -> Jt.Jump(ts, f, h, vs, m, Tk.Loop.took(k, t, b, F.Fix.lane(f), vs, m, r)):
  match k:
    case 0n:
      +ids = F.Fix.ids(f)
      +n = U32.add(h, 4)
      +y = Tt.Exp.next(t, n)
      +nb = U32.inc(y)
      +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h)), rest}
      +r2 = Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3)
      +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 1), tb), r2}
      +b1 = C.placed.next(f, Tt.Tail.block(h, Lo.Head(t, ids, h)), r1, bs)
      +b2 = C.placed.next(f, Tt.Tail.block(U32.add(h, 1), tb), r2, b1)
      +at = C.placed.head(f, h, Lo.Head(t, ids, h), r1, bs)
      X.given(U32, Me.St, Jt.Jump(ts, f, h, vs, m, Tk.On.word(Me.Exp.eval(t, F.Fix.lane(f), vs, m), +x => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), 0n, r)))), Me.Exp.eval(t, F.Fix.lane(f), vs, m),
        x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), s, g,
        +x => +p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, F.Fix.lane(f), vs, m), Some{x}, p) : Jt.Jump(ts, f, h, vs, m, Tk.On.word(_, +x => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), 0n, r))));
          Jt.jump(ts, f, h, Lo.Head(t, ids, h), vs, m, X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), 0n, r)), at, Ss.head(ts, f, t, b, h, vs, m, Bool.pick(Nat, U32.is_ne(x, 0), 0n, r), x, ok, p, tc,
          Tc.either2(ts, U32.is_ne(x, 0), Jt.Jump(ts, f, U32.add(h, 3), C.St.vs(s), C.St.bs(s), r), f, U32.add(h, 1), U32.add(h, 3), vs, m, 0n, r, None{}, Some{Me.St{vs, m}}, s, Nil{}, Nil{}, Ss.subs.nil(U32.is_ne(x, 0), ts), q,
            e => tg => z => Tp.none.some(Jt.Jump(ts, f, U32.add(h, 1), vs, m, 0n), Me.St, s, e), e => tg => z => Ct.St.at(ts, f, U32.add(h, 3), r, vs, m, s, e, z), next)))))
    case 1n++p:
      +ids = F.Fix.ids(f)
      +n = U32.add(h, 4)
      +y = Tt.Exp.next(t, n)
      +nb = U32.inc(y)
      +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h)), rest}
      +r2 = Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3)
      +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 1), tb), r2}
      +b1 = C.placed.next(f, Tt.Tail.block(h, Lo.Head(t, ids, h)), r1, bs)
      +b2 = C.placed.next(f, Tt.Tail.block(U32.add(h, 1), tb), r2, b1)
      +at = C.placed.head(f, h, Lo.Head(t, ids, h), r1, bs)
      X.given(U32, Me.St, Jt.Jump(ts, f, h, vs, m, Tk.On.word(Me.Exp.eval(t, F.Fix.lane(f), vs, m), +x => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(b, F.Fix.lane(f), 0, 0, vs, m, 2n+Tk.On.state(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), +ws => +ds => Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r))), r)))), Me.Exp.eval(t, F.Fix.lane(f), vs, m),
        x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, F.Fix.lane(f), ws, ds)), Some{Me.St{vs, m}}), s, g,
        +x => +e => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, F.Fix.lane(f), vs, m), Some{x}, e) : Jt.Jump(ts, f, h, vs, m, Tk.On.word(_, +x => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(b, F.Fix.lane(f), 0, 0, vs, m, 2n+Tk.On.state(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), +ws => +ds => Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r))), r))));
          Jt.jump(ts, f, h, Lo.Head(t, ids, h), vs, m, X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(b, F.Fix.lane(f), 0, 0, vs, m, 2n+Tk.On.state(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), +ws => +ds => Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r))), r)), at, Ss.head(ts, f, t, b, h, vs, m, Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(b, F.Fix.lane(f), 0, 0, vs, m, 2n+Tk.On.state(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), +ws => +ds => Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r))), r), x, ok, e, Xt.subs.l(T.Exp.touches(t, F.Fix.lane(f), vs, m), T.Next(Me.Exp.eval(t, F.Fix.lane(f), vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds))), Nil{})), ts, tc),
          Tc.either2(ts, U32.is_ne(x, 0), Jt.Jump(ts, f, U32.add(h, 3), C.St.vs(s), C.St.bs(s), r), f, U32.add(h, 1), U32.add(h, 3), vs, m, Tk.Code.took(b, F.Fix.lane(f), 0, 0, vs, m, 2n+Tk.On.state(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), +ws => +ds => Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r))), r,
            Me.St.then(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, F.Fix.lane(f), ws, ds)), Some{Me.St{vs, m}}, s, T.Both(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds))), Nil{},
            Xt.subs.next(Me.Exp.eval(t, F.Fix.lane(f), vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds))), Nil{}), x, ts, Xt.subs.r(T.Exp.touches(t, F.Fix.lane(f), vs, m), T.Next(Me.Exp.eval(t, F.Fix.lane(f), vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds))), Nil{})), ts, tc), e), q,
            e2 => tg => z => C.ran(Jt.Jump(ts, f, U32.add(h, 1), vs, m, Tk.Code.took(b, F.Fix.lane(f), 0, 0, vs, m, 2n+Tk.On.state(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), +ws => +ds => Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r)))), Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, F.Fix.lane(f), ws, ds), s, e2,
              +ws => +ds => +e3 => e4 => (%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), Some{Me.St{ws, ds}}, e3) : Jt.Jump(ts, f, U32.add(h, 1), vs, m, Tk.Code.took(b, F.Fix.lane(f), 0, 0, vs, m, 2n+Tk.On.state(_, +ws => +ds => Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r))));
                Jt.jump(ts, f, U32.add(h, 1), tb, vs, m, Tk.Code.took(b, F.Fix.lane(f), 0, 0, vs, m, 2n+Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r)), C.placed.head(f, U32.add(h, 1), tb, r2, b1),
                Tc.code(ts, b, False{}, f, nb, 0, 0, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3, vs, m, Me.St{ws, ds}, 2n+Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r), vo,
                  Al.and.r(E.Const.ok(f, 0), C.Code.ok(b, False{}, f, nb), Al.and.r(F.New(y, F.Fix.n0(f), [Tt.Exp.id(t, ids, n)]), E.Const.ok(f, 0) && C.Code.ok(b, False{}, f, nb),
                    Al.and.r(X.Exp.ok(t, f, n, Nil{}), F.New(y, F.Fix.n0(f), [Tt.Exp.id(t, ids, n)]) && (E.Const.ok(f, 0) && C.Code.ok(b, False{}, f, nb)), ok))), e3, Xt.subs.l(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds)), ts, tg), b2,
                  Jt.goto(ts, f, U32.add(h, 2), ws, ds, 1n+Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r), Jt.jump(ts, f, U32.add(h, 2), Tt.Tail.goto(h), ws, ds, 1n+Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r),
                    C.placed.head(f, U32.add(h, 2), Tt.Tail.goto(h), rest, C.placed.rest(b, f, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3, b2)),
                    Jt.goto(ts, f, h, ws, ds, Tk.Loop.took(p, t, b, F.Fix.lane(f), ws, ds, r), loop(ts, p, f, t, b, h, rest, ws, ds, s, r, vo, ok, e4, Ct.subs.after(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds), ws, ds, ts, Xt.subs.r(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds)), ts, tg), e3), bs, z)))))))),
            e2 => tg => z => Ct.St.at(ts, f, U32.add(h, 3), r, vs, m, s, e2, z), next)))))

# from the first instruction of the code a on
def body(+ts: T.Touches(), +f: F.Fix, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +l: U32, +k: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +ok: S.Yes(S.Shader.ok(a, t, b, c, f, l)),
  +bs: C.Placed(S.Shader.rest(a, t, b, c, F.Fix.ids(f), l), f),
  h: {Me.St.then(Me.St.then(Me.Code.run(a, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, F.Fix.lane(f), ws, ds)), ws => ds => Me.Code.run(c, F.Fix.lane(f), 0, 0, ws, ds))
    == Some{s} : Maybe<&2, Me.St>}, +e: {C.St.bs(s) == F.Fix.t(f) : Mm.Buffers},
  +tch: Xt.Subs(Ss.Touched(a, t, b, c, k, F.Fix.lane(f), vs, m), ts)) -> Jt.Then(ts, f, S.Shader.first(a, F.Fix.ids(f), l), vs, m, Tk.Shader.took(a, t, b, c, k, F.Fix.lane(f), vs, m)):
  +ids = F.Fix.ids(f)
  +n = F.Fix.lane(f)
  +na = U32.inc(l)
  +h0 = Tt.Code.next(a, na)
  +nb = U32.inc(Tt.Exp.next(t, U32.add(h0, 4)))
  +nc = Tt.Code.next(b, nb)
  +tc = Tt.Code.body(c, ids, nc, Tt.Tail.leave())
  +r5 = Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})
  +r4 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 3), tc), r5}
  +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), r4}
  +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h0, 2)))
  +r2 = Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h0, 2)), r3)
  +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 1), tb), r2}
  +b1 = C.placed.rest(a, f, na, 0, 0, Tt.Tail.goto(h0), Lo.Loop.blocks(t, b, ids, h0, r4), bs)
  +b3 = C.placed.rest(b, f, nb, 0, 0, Tt.Tail.goto(U32.add(h0, 2)), r3,
    C.placed.next(f, Tt.Tail.block(U32.add(h0, 1), tb), r2, C.placed.next(f, Tt.Tail.block(h0, Lo.Head(t, ids, h0)), r1, b1)))
  +b4 = C.placed.next(f, Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), r4, b3)
  +c1 = C.Vars.ok(f)
  +c2 = C.Code.ok(a, False{}, f, na)
  +c3 = Lo.Loop.ok(t, b, f, h0)
  +c4 = C.Code.ok(c, False{}, f, nc)
  +vo = Al.and.l(c1, c2 && (c3 && c4), ok)
  +k2 = Al.and.r(c1, c2 && (c3 && c4), ok)
  +k3 = Al.and.r(c2, c3 && c4, k2)
  C.ran(Jt.Then(ts, f, S.Shader.first(a, ids, l), vs, m, Tk.Shader.took(a, t, b, c, k, n, vs, m)), Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, n, ws, ds)),
    ws => ds => Me.Code.run(c, n, 0, 0, ws, ds), s, h,
    +ws => +ds => +p => q => C.ran(Jt.Then(ts, f, S.Shader.first(a, ids, l), vs, m, Tk.Shader.took(a, t, b, c, k, n, vs, m)), Me.Code.run(a, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, n, ws, ds), Me.St{ws, ds}, p,
      +us => +cs => +p2 => +q2 => (%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(a, n, 0, 0, vs, m), Some{Me.St{us, cs}}, p2) : Jt.Then(ts, f, S.Shader.first(a, ids, l), vs, m, Tk.Code.took(a, n, 0, 0, vs, m, 1n+Tk.On.state(_, +us => +cs => Tk.Loop.took(k, t, b, n, us, cs, Tk.On.state(Lo.Loop.run(k, t, b, n, us, cs), +ws => +ds => Tk.Code.took(c, n, 0, 0, ws, ds, 1n))))));
        %Equal.sym(Maybe<&2, Me.St>, Lo.Loop.run(k, t, b, n, us, cs), Some{Me.St{ws, ds}}, q2) : Jt.Then(ts, f, S.Shader.first(a, ids, l), vs, m, Tk.Code.took(a, n, 0, 0, vs, m, 1n+Tk.Loop.took(k, t, b, n, us, cs, Tk.On.state(_, +ws => +ds => Tk.Code.took(c, n, 0, 0, ws, ds, 1n)))));
        Tc.code(ts, a, False{}, f, na, 0, 0, 0, 0, Tt.Tail.goto(h0), Lo.Loop.blocks(t, b, ids, h0, r4), vs, m, Me.St{us, cs}, 1n+Tk.Loop.took(k, t, b, n, us, cs, Tk.Code.took(c, n, 0, 0, ws, ds, 1n)), vo,
        Al.and.l(c2, c3 && c4, k2), p2, Xt.subs.l(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds))), ts, tch), bs,
        Jt.goto(ts, f, h0, us, cs, Tk.Loop.took(k, t, b, n, us, cs, Tk.Code.took(c, n, 0, 0, ws, ds, 1n)), loop(ts, k, f, t, b, h0, r4, us, cs, Me.St{ws, ds}, Tk.Code.took(c, n, 0, 0, ws, ds, 1n), vo, Al.and.l(c3, c4, k3), q2,
          Ct.subs.after(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs), us, cs, ts, Xt.subs.l(T.After(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds)), ts, Xt.subs.r(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds))), ts, tch)), p2), b1,
          Jt.jump(ts, f, U32.add(h0, 3), tc, ws, ds, Tk.Code.took(c, n, 0, 0, ws, ds, 1n), C.placed.head(f, U32.add(h0, 3), tc, r5, b4),
            Tc.code(ts, c, False{}, f, nc, 0, 0, 0, 0, Tt.Tail.leave(), Nil{}, ws, ds, s, 1n, vo, Al.and.r(c3, c4, k3), q,
              Ct.subs.after(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds), ws, ds, ts, Xt.subs.r(T.After(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds)), ts, Xt.subs.r(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds))), ts, tch)), p), C.placed.next(f, Tt.Tail.block(U32.add(h0, 3), tc), r5, b4),
              Ss.leave(ts, f, C.St.vs(s), C.St.bs(s), e)))))))))

# LAW: as dispatch of ./together_start.bend
def dispatch(+ts: T.Touches(), +vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +vs: List<&2, U32>, +n: Nat, +f: F.Fix, +l: U32, +id: U32, +zero: U32, +g: U32, +g2: U32, +nx: U32, +vt: F.Vals(),
  +s: U32, +u: U32, +z: U32, +w: U32, +more: List<&2, Sx.Val>, +o1: Sx.Val, +o2: Sx.Val, +k: Nat, +m: Mm.Buffers, +y: Me.St, +left: Nat, +bs: Mm.Buffers,
  +ok: Sa.Yes(S.Shader.ok(a, t, b, c, f, Sa.Last(l))), +placed: C.Placed(S.Shader.rest(a, t, b, c, F.Fix.ids(f), Sa.Last(l)), f), +next: {S.Made.nx(2n+n, nx) == F.Fix.nx(f) : U32},
  +ready: S.Ready(S.Made.ss(n, nx), id, f, Sa.Made(n, id, nx), Sa.Blank(n, nx, vt)), +zeros: F.Has(f, Sa.Made(n, id, nx), zero, Sp.Lit(0)),
  +h1: F.Has(f, Sa.Made(n, id, nx), 14, Sp.Buf(0)), +e: {Ln.Pointer.length(Sa.Control(), bs) == Some{z} : Maybe<&2, U32>},
  +h2: F.Has(f, Tr.Tree.set(Sx.Val, Sa.Made(n, id, nx), U32.inc(l), Sp.Lit(z)), Sh.Ids.var(F.Fix.ids(f), U32.inc(vars)), Sp.Var(s, Tt.Ty.word())), +d2: Sa.Slot(Sa.Clear(n, nx, vt), s, o1),
  +h3: F.Has(f, Tr.Tree.set(Sx.Val, Sa.Made(n, id, nx), U32.inc(l), Sp.Lit(z)), g, Sp.Var(g2, Tt.Ty.three())),
  +d3: Sa.Slot(Tr.Tree.set(Sx.Val, Sa.Clear(n, nx, vt), s, Sp.Lit(z)), g2, Sx.Val.parts{Con{Sp.Lit(w), more}}),
  +h5: F.Has(f, Sa.Vals(l, z, w, more, Sa.Made(n, id, nx)), Sh.Ids.var(F.Fix.ids(f), vars), Sp.Var(u, Tt.Ty.word())), +d5: Sa.Slot(Tr.Tree.set(Sx.Val, Sa.Clear(n, nx, vt), s, Sp.Lit(z)), u, o2),
  +globals: F.Globals(f, Sa.Vals(l, z, w, more, Sa.Made(n, id, nx))), +seen: X.Seen(f, vs, Sa.Slots(s, u, z, w, Sa.Clear(n, nx, vt))),
  h: {Me.St.then(Me.St.then(Me.Code.run(a, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, F.Fix.lane(f), ws, ds)), ws => ds => Me.Code.run(c, F.Fix.lane(f), 0, 0, ws, ds))
    == Some{y} : Maybe<&2, Me.St>}, +end: {C.St.bs(y) == F.Fix.t(f) : Mm.Buffers}, +mem: E.Mem(F.Fix.a(f), bs, m), +le: L.Le(Tk.Shader.took(a, t, b, c, k, F.Fix.lane(f), vs, m), left),
  +tc: Xt.Subs(Ss.Touched(a, t, b, c, k, F.Fix.lane(f), vs, m), ts)) ->
  Or.Goes(Nat.add(2n+n, Nat.add(n, 5n+Tk.Shader.took(a, t, b, c, k, F.Fix.lane(f), vs, m))), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), Sa.Start(f, n, vars, a, l, id, zero, g, nx, vt, left), bs):
  +ids = F.Fix.ids(f)
  +first = S.Shader.first(a, ids, Sa.Last(l))
  +code = Tt.Tail.code(first)
  +tail = Tt.Tail.end(first)
  +r = Tk.Shader.took(a, t, b, c, k, F.Fix.lane(f), vs, m)
  +vals = Sa.Made(n, id, nx)
  +hd = Sa.Head(vars, ids, g, l, code)
  Ss.make(ts, 2n+n, F.Fix.me(f), F.Fix.c(f), F.Fix.t(f), id, nx, Tr.Tree.none{}, vt, l, Tt.Vars.clear(n, id, zero, hd), tail, Nat.add(n, 5n+r), Nat.add(n, 5n+left), bs,
    (%Equal.sym(U32, S.Made.nx(2n+n, nx), F.Fix.nx(f), next) :
      Or.Goes(Nat.add(n, 5n+r), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), Ln.Lane{F.Fix.me(f), vals, Ln.Vars{Sa.Blank(n, nx, vt), _}, Nil{}, l, Tt.Vars.clear(n, id, zero, hd), tail, None{}, Nat.add(n, 5n+left)}, bs);
      (%W.count(n, nx) :
        Or.Goes(Nat.add(_, 5n+r), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, vals, Sa.Blank(n, nx, vt), l, Tt.Vars.clear(_, id, zero, hd), tail, Nat.add(_, 5n+left)), bs);
        Ss.clear(ts, S.Made.ss(n, nx), f, id, zero, vals, Sa.Blank(n, nx, vt), l, hd, tail, 5n+r, 5n+left, bs, zeros, ready,
          Sa.head(ts, f, vars, g, l, l, code, tail, vals, Sa.Clear(n, nx, vt), s, u, g2, z, w, more, o1, o2, r, left, bs, h1, e, h2, d2, h3, d3, h5, d5,
            body(ts, f, a, t, b, c, Sa.Last(l), k, vs, m, y, ok, placed, h, end, tc)(Sa.Slots(s, u, z, w, Sa.Clear(n, nx, vt)))(l)(Sa.Vals(l, z, w, more, vals))(bs)(left)((((globals, Unit{}), seen), mem))(le))))))
