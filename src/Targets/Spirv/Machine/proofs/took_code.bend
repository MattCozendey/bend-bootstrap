import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/num/int.bend as I
import ../../../../Shared/proofs/kit.bend as K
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
import ../../Shader/proofs/slots.bend as S
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/jump.bend as J
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/spot.bend as Spo
import ./together.bend as T
import ./together_step.bend as Ste
import ./together_order.bend as Or
import ./together_exp.bend as Xt
import ./together_jump.bend as Jt
import ./together_code.bend as Ct
import ./took.bend as Tk

# The law of ./together_code.bend for that count
# ==============================================

# one of two jumps
def either2(+ts: T.Touches(), b: Bool, -N: Type, +f: F.Fix, +yes: U32, +no: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r1: Nat, +r2: Nat, -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -s: Me.St, -TA: T.Touches(), -TB: T.Touches(), +tc: Xt.Subs(Bool.pick(T.Touches(), b, TA, TB), ts),
  h: {Bool.pick(Maybe<&2, Me.St>, b, A, B) == Some{s} : Maybe<&2, Me.St>}, x: @+p: {A == Some{s} : Maybe<&2, Me.St>} -> @+g: Xt.Subs(TA, ts) -> @z: N -> Jt.Jump(ts, f, yes, vs, m, r1),
  y: @+p: {B == Some{s} : Maybe<&2, Me.St>} -> @+g: Xt.Subs(TB, ts) -> @z: N -> Jt.Jump(ts, f, no, vs, m, r2), z: N) -> Jt.Jump(ts, f, Bool.pick(U32, b, yes, no), vs, m, Bool.pick(Nat, b, r1, r2)):
  match b:
    case True{}: x(h)(tc)(z)
    case False{}: y(h)(tc)(z)

# LAW: the blocks of c do what c means, in as many steps as it takes
def code(+ts: T.Touches(), c: Sh.Code, is_cases: Bool, +f: F.Fix, +n: U32, +i: U32, +k: U32, +g: U32, +j: U32, +t: Tt.Tail, +rest: List<&2, Sx.Block>, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +r: Nat,
  +vo: C.Yes(C.Vars.ok(f)), +ok: C.Yes(C.Code.ok(c, is_cases, f, n)), h: {Me.Code.run(c, F.Fix.lane(f), k, i, vs, m) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Code.touches(c, F.Fix.lane(f), k, i, vs, m), ts), +bs: C.Placed(Tt.Code.blocks(c, F.Fix.ids(f), n, g, j, t, rest), f), next: Ct.Done(ts, is_cases, f, g, t, s, r)) -> Ct.Runs(ts, is_cases, c, f, n, i, k, g, j, t, vs, m, Tk.Code.took(c, F.Fix.lane(f), k, i, vs, m, r)):
  match c is_cases:
    case Sh.Code.end{} False{}:
      Ct.St.is(ts, f, t, r, vs, m, s, h, next)
    case Sh.Code.end{} True{}:
      Ct.St.at(ts, f, g, r, vs, m, s, h, next)
    case Sh.Code.set{+v, +e, +d} False{}:
      +n2 = Tt.Exp.next(e, n)
      +a = Tt.Exp.id(e, F.Fix.ids(f), n)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = S.Var.ok(F.Fix.ss(f), 0, v)
      +c3 = C.Code.ok(d, False{}, f, n2)
      +k2 = Al.and.r(c1, c2 && c3, ok)
      X.given(U32, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.set{v, e, d}, F.Fix.ids(f), n, t), vs, m, Tk.Code.took(Sh.Code.set{v, e, d}, F.Fix.lane(f), k, i, vs, m, r)), C.Eval(e, f, vs, m),
        x => Me.Code.run(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        +x => +p => q => (%Equal.sym(Maybe<&2, U32>, C.Eval(e, f, vs, m), Some{x}, p) : Jt.Then(ts, f, Tt.Code.body(Sh.Code.set{v, e, d}, F.Fix.ids(f), n, t), vs, m, Tk.On.word(_, +x => X.Exp.cost(e, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m, r))));
          Ct.exp(ts, e, f, n, Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), v), a, False{}}, Tt.Code.body(d, F.Fix.ids(f), n2, t)), Nil{}, Nil{}, vs, m, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m, r), x,
          Al.and.l(c1, c2 && c3, ok), p, Xt.subs.l(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), x => T.Code.touches(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m)), ts, tc), Ct.set(ts, Tt.Code.body(d, F.Fix.ids(f), n2, t), f, a, v, vs, m, Tk.Code.took(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m, r), x, vo, Al.and.l(c2, c3, k2),
            code(ts, d, False{}, f, n2, i, k, g, j, t, rest, Me.With(U32, vs, v, 0, x), m, s, r, vo, Al.and.r(c2, c3, k2), q, Xt.subs.next(C.Eval(e, f, vs, m), x => T.Code.touches(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m), x, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), x => T.Code.touches(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m)), ts, tc), p), bs, next)))))
    case Sh.Code.put{+b, +y, +e, +d} False{}:
      +ids = F.Fix.ids(f)
      +n2 = Tt.Exp.next(y, n)
      +p0 = Tt.Exp.next(e, n2)
      +a = Tt.Exp.id(y, ids, n)
      +a2 = Tt.Exp.id(e, ids, n2)
      +c1 = X.Exp.ok(y, f, n, Nil{})
      +c2 = X.Exp.ok(e, f, n2, [a])
      +c3 = F.New(p0, F.Fix.n0(f), [a2, a])
      +c4 = E.Buf.ok(4n, 0, b)
      +c5 = E.Const.ok(f, 0)
      +c6 = C.Code.ok(d, False{}, f, U32.inc(p0))
      +k2 = Al.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), ok)
      +k3 = Al.and.r(c2, c3 && (c4 && (c5 && c6)), k2)
      +k4 = Al.and.r(c3, c4 && (c5 && c6), k3)
      +k5 = Al.and.r(c4, c5 && c6, k4)
      +after = Tt.Code.body(d, ids, U32.inc(p0), t)
      +tail = Tt.Tail.con(Tt.Place.ins(b, a, ids, p0), Tt.Tail.con(Sx.Ins.store{p0, a2, True{}}, after))
      X.given(U32, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, Tk.Code.took(Sh.Code.put{b, y, e, d}, F.Fix.lane(f), k, i, vs, m, r)), C.Eval(y, f, vs, m),
        +v => Maybe.bind(&2, U32, Me.St, C.Eval(e, f, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, F.Fix.lane(f), k, i, vs, z))), s, h,
        +v => +p => q => X.given(U32, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, Tk.Code.took(Sh.Code.put{b, y, e, d}, F.Fix.lane(f), k, i, vs, m, r)), C.Eval(e, f, vs, m),
          x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, F.Fix.lane(f), k, i, vs, z)), s, q,
          +x => +p2 => q2 => X.given(Mm.Buffers, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, Tk.Code.took(Sh.Code.put{b, y, e, d}, F.Fix.lane(f), k, i, vs, m, r)), Me.Write(m, b, v, x),
            z => Me.Code.run(d, F.Fix.lane(f), k, i, vs, z), s, q2,
            +z => +p3 => q3 => (%Equal.sym(Maybe<&2, U32>, C.Eval(y, f, vs, m), Some{v}, p) : Jt.Then(ts, f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, Tk.On.word(_, +v => Tk.On.word(C.Eval(e, f, vs, m), +x => Tk.On.mem(Me.Write(m, b, v, x), +z => X.Exp.cost(y, X.Exp.cost(e, 2n+Tk.Code.took(d, F.Fix.lane(f), k, i, vs, z, r)))))));
              %Equal.sym(Maybe<&2, U32>, C.Eval(e, f, vs, m), Some{x}, p2) : Jt.Then(ts, f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, Tk.On.word(_, +x => Tk.On.mem(Me.Write(m, b, v, x), +z => X.Exp.cost(y, X.Exp.cost(e, 2n+Tk.Code.took(d, F.Fix.lane(f), k, i, vs, z, r))))));
              %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, b, v, x), Some{z}, p3) : Jt.Then(ts, f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, Tk.On.mem(_, +z => X.Exp.cost(y, X.Exp.cost(e, 2n+Tk.Code.took(d, F.Fix.lane(f), k, i, vs, z, r)))));
              Ct.exp(ts, y, f, n, Tt.Tail.exp(e, ids, n2, tail), Nil{}, Nil{}, vs, m, X.Exp.cost(e, 2n+Tk.Code.took(d, F.Fix.lane(f), k, i, vs, z, r)), v, Al.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), ok), p,
              Xt.subs.l(T.Exp.touches(y, F.Fix.lane(f), vs, m), T.Both(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))})), ts, tc),
              Ct.exp(ts, e, f, n2, tail, [a], [Sp.Lit(v)], vs, m, 2n+Tk.Code.took(d, F.Fix.lane(f), k, i, vs, z, r), x, Al.and.l(c2, c3 && (c4 && (c5 && c6)), k2), p2,
                Xt.subs.l(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, F.Fix.lane(f), vs, m), T.Both(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))})), ts, tc)),
                Ct.put(ts, after, f, p0, a, a2, b, v, x, vs, m, z, Tk.Code.took(d, F.Fix.lane(f), k, i, vs, z, r), Al.and.l(c3, c4 && (c5 && c6), k3), Al.and.l(c4, c5 && c6, k4), Al.and.l(c5, c6, k5), p3,
                  K.p2.fst(Ste.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), ts), Xt.subs.next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))}, v, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, F.Fix.lane(f), vs, m), T.Both(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))})), ts, tc)), p)),
                  code(ts, d, False{}, f, U32.inc(p0), i, k, g, j, t, rest, vs, z, s, r, vo, Al.and.r(c5, c6, k5), q3,
                    Ct.subs.write(Me.Write(m, b, v, x), vs, ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2), z, ts, Xt.subs.next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)), x, ts, K.p2.snd(Ste.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), ts), Xt.subs.next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))}, v, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, F.Fix.lane(f), vs, m), T.Both(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))})), ts, tc)), p)), p2), p3), bs, next))))))))
    case Sh.Code.if{+e, +a, +b, +d} False{}:
      +ids = F.Fix.ids(f)
      +w = Tt.Exp.id(e, ids, n)
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = F.New(U32.add(l, 3), F.Fix.n0(f), [w])
      +c3 = E.Const.ok(f, 0)
      +c4 = C.Code.ok(a, False{}, f, na)
      +c5 = C.Code.ok(b, False{}, f, nb)
      +c6 = C.Code.ok(d, False{}, f, nd)
      +k2 = Al.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), ok)
      +k3 = Al.and.r(c2, c3 && (c4 && (c5 && c6)), k2)
      +k4 = Al.and.r(c3, c4 && (c5 && c6), k3)
      +k5 = Al.and.r(c4, c5 && c6, k4)
      +ta = Tt.Code.body(a, ids, na, Tt.Tail.goto(l))
      +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(l))
      +td = Tt.Code.body(d, ids, nd, t)
      +r4 = Tt.Code.blocks(d, ids, nd, g, j, t, rest)
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(l, td), r4}
      +r2 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(l, 2), tb), Tt.Code.blocks(b, ids, nb, g, j, Tt.Tail.goto(l), r3)}
      +ba = C.placed.next(f, Tt.Tail.block(U32.add(l, 1), ta), Tt.Code.blocks(a, ids, na, g, j, Tt.Tail.goto(l), r2), bs)
      +b2 = C.placed.rest(a, f, na, g, j, Tt.Tail.goto(l), r2, ba)
      +bb = C.placed.next(f, Tt.Tail.block(U32.add(l, 2), tb), Tt.Code.blocks(b, ids, nb, g, j, Tt.Tail.goto(l), r3), b2)
      +b3 = C.placed.rest(b, f, nb, g, j, Tt.Tail.goto(l), r3, bb)
      X.given(U32, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.if{e, a, b, d}, ids, n, t), vs, m, Tk.Code.took(Sh.Code.if{e, a, b, d}, F.Fix.lane(f), k, i, vs, m, r)), C.Eval(e, f, vs, m),
        x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)),
          ws => cs => Me.Code.run(d, F.Fix.lane(f), k, i, ws, cs)), s, h,
        +x => +p => q => C.ran(Jt.Then(ts, f, Tt.Code.body(Sh.Code.if{e, a, b, d}, ids, n, t), vs, m, Tk.Code.took(Sh.Code.if{e, a, b, d}, F.Fix.lane(f), k, i, vs, m, r)),
          Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)),
          ws => cs => Me.Code.run(d, F.Fix.lane(f), k, i, ws, cs), s, q,
          +ws => +cs => +p2 => q2 => (%Equal.sym(Maybe<&2, U32>, C.Eval(e, f, vs, m), Some{x}, p) : Jt.Then(ts, f, Tt.Code.body(Sh.Code.if{e, a, b, d}, ids, n, t), vs, m, Tk.On.word(_, +x => X.Exp.cost(e, 2n+Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(a, F.Fix.lane(f), k, i, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), +ws => +cs => Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r))), Tk.Code.took(b, F.Fix.lane(f), k, i, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), +ws => +cs => Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r)))))));
            %Equal.sym(Maybe<&2, Me.St>, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), Some{Me.St{ws, cs}}, p2) : Jt.Then(ts, f, Tt.Code.body(Sh.Code.if{e, a, b, d}, ids, n, t), vs, m, X.Exp.cost(e, 2n+Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(a, F.Fix.lane(f), k, i, vs, m, 1n+Tk.On.state(_, +ws => +cs => Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r))), Tk.Code.took(b, F.Fix.lane(f), k, i, vs, m, 1n+Tk.On.state(_, +ws => +cs => Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r))))));
            Ct.exp(ts, e, f, n, Tt.Tail{[Tt.Test.ins(w, ids, U32.add(l, 3))], Sx.Merge.selection{l}, Sx.Term.cond{U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)}}, Nil{}, Nil{}, vs, m,
            2n+Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(a, F.Fix.lane(f), k, i, vs, m, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r)), Tk.Code.took(b, F.Fix.lane(f), k, i, vs, m, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r))), x, Al.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), ok), p,
            Xt.subs.l(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc),
            Ct.test(ts, f, w, U32.add(l, 3), U32.add(l, 1), U32.add(l, 2), Sx.Merge.selection{l}, x, vs, m, Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(a, F.Fix.lane(f), k, i, vs, m, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r)), Tk.Code.took(b, F.Fix.lane(f), k, i, vs, m, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r))), Al.and.l(c2, c3 && (c4 && (c5 && c6)), k2),
              Al.and.l(c3, c4 && (c5 && c6), k3),
              either2(ts, U32.is_ne(x, 0), Jt.Jump(ts, f, l, ws, cs, Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r)), f, U32.add(l, 1), U32.add(l, 2), vs, m, Tk.Code.took(a, F.Fix.lane(f), k, i, vs, m, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r)), Tk.Code.took(b, F.Fix.lane(f), k, i, vs, m, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r)), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m),
                Me.Code.run(b, F.Fix.lane(f), k, i, vs, m), Me.St{ws, cs},
                T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m),
                Xt.subs.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)), ts, Xt.subs.next(C.Eval(e, f, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc), p)), p2,
                p3 => tg => y => Jt.jump(ts, f, U32.add(l, 1), ta, vs, m, Tk.Code.took(a, F.Fix.lane(f), k, i, vs, m, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r)), C.placed.head(f, U32.add(l, 1), ta, Tt.Code.blocks(a, ids, na, g, j, Tt.Tail.goto(l), r2), bs),
                  code(ts, a, False{}, f, na, i, k, g, j, Tt.Tail.goto(l), r2, vs, m, Me.St{ws, cs}, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r), vo, Al.and.l(c4, c5 && c6, k4), p3, tg, ba, Jt.goto(ts, f, l, ws, cs, Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r), y))),
                p3 => tg => y => Jt.jump(ts, f, U32.add(l, 2), tb, vs, m, Tk.Code.took(b, F.Fix.lane(f), k, i, vs, m, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r)), C.placed.head(f, U32.add(l, 2), tb, Tt.Code.blocks(b, ids, nb, g, j, Tt.Tail.goto(l), r3), b2),
                  code(ts, b, False{}, f, nb, i, k, g, j, Tt.Tail.goto(l), r3, vs, m, Me.St{ws, cs}, 1n+Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r), vo, Al.and.l(c5, c6, k5), p3, tg, bb, Jt.goto(ts, f, l, ws, cs, Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r), y))),
                Jt.jump(ts, f, l, td, ws, cs, Tk.Code.took(d, F.Fix.lane(f), k, i, ws, cs, r), C.placed.head(f, l, td, r4, b3),
                  code(ts, d, False{}, f, nd, i, k, g, j, t, rest, ws, cs, s, r, vo, Al.and.r(c5, c6, k5), q2,
                    Ct.subs.after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2), ws, cs, ts, Xt.subs.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)), ts, Xt.subs.next(C.Eval(e, f, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc), p)), p2), C.placed.next(f, Tt.Tail.block(l, td), r4, b3), next))))))))
    case Sh.Code.switch{+e, +cs, +d} False{}:
      +ids = F.Fix.ids(f)
      +w = Tt.Exp.id(e, ids, n)
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = C.Code.ok(cs, True{}, f, na)
      +c3 = C.Code.ok(d, False{}, f, nd)
      +k2 = Al.and.r(c1, c2 && c3, ok)
      +td = Tt.Code.body(d, ids, nd, t)
      +r4 = Tt.Code.blocks(d, ids, nd, g, j, t, rest)
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(l, td), r4}
      +b3 = C.placed.rest(cs, f, na, l, l, t, r3, bs)
      X.given(U32, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.switch{e, cs, d}, ids, n, t), vs, m, Tk.Code.took(Sh.Code.switch{e, cs, d}, F.Fix.lane(f), k, i, vs, m, r)), C.Eval(e, f, vs, m),
        x => Me.St.then(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => ds => Me.Code.run(d, F.Fix.lane(f), k, i, ws, ds)), s, h,
        +x => +p => q => C.ran(Jt.Then(ts, f, Tt.Code.body(Sh.Code.switch{e, cs, d}, ids, n, t), vs, m, Tk.Code.took(Sh.Code.switch{e, cs, d}, F.Fix.lane(f), k, i, vs, m, r)),
          Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => ds => Me.Code.run(d, F.Fix.lane(f), k, i, ws, ds), s, q,
          +ws => +ds => +p2 => q2 => (%Equal.sym(Maybe<&2, U32>, C.Eval(e, f, vs, m), Some{x}, p) : Jt.Then(ts, f, Tt.Code.body(Sh.Code.switch{e, cs, d}, ids, n, t), vs, m, Tk.On.word(_, +x => X.Exp.cost(e, 1n+Tk.Code.took(cs, F.Fix.lane(f), x, 0, vs, m, Tk.On.state(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), +ws => +ds => Tk.Code.took(d, F.Fix.lane(f), k, i, ws, ds, r))))));
            %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), Some{Me.St{ws, ds}}, p2) : Jt.Then(ts, f, Tt.Code.body(Sh.Code.switch{e, cs, d}, ids, n, t), vs, m, X.Exp.cost(e, 1n+Tk.Code.took(cs, F.Fix.lane(f), x, 0, vs, m, Tk.On.state(_, +ws => +ds => Tk.Code.took(d, F.Fix.lane(f), k, i, ws, ds, r)))));
            Ct.exp(ts, e, f, n, Tt.Tail{Nil{}, Sx.Merge.selection{l}, Sx.Term.switch{w, l, Tt.Cases.list(cs, 0, l)}}, Nil{}, Nil{}, vs, m, 1n+Tk.Code.took(cs, F.Fix.lane(f), x, 0, vs, m, Tk.Code.took(d, F.Fix.lane(f), k, i, ws, ds, r)), x,
            Al.and.l(c1, c2 && c3, ok), p,
            Xt.subs.l(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc),
            Ct.switch(ts, f, w, l, Tt.Cases.list(cs, 0, l), Sx.Merge.selection{l}, x, vs, m, Tk.Code.took(cs, F.Fix.lane(f), x, 0, vs, m, Tk.Code.took(d, F.Fix.lane(f), k, i, ws, ds, r)),
              code(ts, cs, True{}, f, na, 0, x, l, l, t, r3, vs, m, Me.St{ws, ds}, Tk.Code.took(d, F.Fix.lane(f), k, i, ws, ds, r), vo, Al.and.l(c2, c3, k2), p2, Xt.subs.l(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)), ts, Xt.subs.next(C.Eval(e, f, vs, m), +x => T.Both(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc), p)), bs,
                Jt.jump(ts, f, l, td, ws, ds, Tk.Code.took(d, F.Fix.lane(f), k, i, ws, ds, r), C.placed.head(f, l, td, r4, b3),
                  code(ts, d, False{}, f, nd, i, k, g, j, t, rest, ws, ds, s, r, vo, Al.and.r(c2, c3, k2), q2,
                    Ct.subs.after(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2), ws, ds, ts, Xt.subs.r(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)), ts, Xt.subs.next(C.Eval(e, f, vs, m), +x => T.Both(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc), p)), p2), C.placed.next(f, Tt.Tail.block(l, td), r4, b3), next))))))))
    case Sh.Code.case{+a, +cs} True{}:
      +ids = F.Fix.ids(f)
      +nc = Tt.Code.next(a, n)
      +c1 = C.Code.ok(a, False{}, f, n)
      +c2 = C.Code.ok(cs, True{}, f, nc)
      +ta = Tt.Code.body(a, ids, n, Tt.Tail.goto(g))
      +r2 = Tt.Code.blocks(cs, ids, nc, g, U32.inc(j), t, rest)
      +ba = C.placed.next(f, Tt.Tail.block(U32.inc(j), ta), Tt.Code.blocks(a, ids, n, g, j, Tt.Tail.goto(g), r2), bs)
      %Equal.sym(U32, C.To(Sh.Code.case{a, cs}, i, k, g, j), Bool.pick(U32, U32.is_eq(i, k), U32.inc(j), C.To(cs, U32.inc(i), k, g, U32.inc(j))), C.to.case(a, cs, i, k, g, j)) :
        Jt.Jump(ts, f, _, vs, m, Bool.pick(Nat, U32.is_eq(i, k), Tk.Code.took(a, F.Fix.lane(f), k, i, vs, m, 1n+r), Tk.Code.took(cs, F.Fix.lane(f), k, U32.inc(i), vs, m, r)))
      either2(ts, U32.is_eq(i, k), Jt.Jump(ts, f, g, C.St.vs(s), C.St.bs(s), r), f, U32.inc(j), C.To(cs, U32.inc(i), k, g, U32.inc(j)), vs, m, Tk.Code.took(a, F.Fix.lane(f), k, i, vs, m, 1n+r), Tk.Code.took(cs, F.Fix.lane(f), k, U32.inc(i), vs, m, r),
        Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(cs, F.Fix.lane(f), k, U32.inc(i), vs, m), s, T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(cs, F.Fix.lane(f), k, U32.inc(i), vs, m), tc, h,
        p => tg => y => Jt.jump(ts, f, U32.inc(j), ta, vs, m, Tk.Code.took(a, F.Fix.lane(f), k, i, vs, m, 1n+r), C.placed.head(f, U32.inc(j), ta, Tt.Code.blocks(a, ids, n, g, j, Tt.Tail.goto(g), r2), bs),
          code(ts, a, False{}, f, n, i, k, g, j, Tt.Tail.goto(g), r2, vs, m, s, 1n+r, vo, Al.and.l(c1, c2, ok), p, tg, ba, Jt.goto(ts, f, g, C.St.vs(s), C.St.bs(s), r, y))),
        p => tg => y => code(ts, cs, True{}, f, nc, U32.inc(i), k, g, U32.inc(j), t, rest, vs, m, s, r, vo, Al.and.r(c1, c2, ok), p, tg, C.placed.rest(a, f, n, g, j, Tt.Tail.goto(g), r2, ba), y), next)
    case Sh.Code.set{+v, +e, +d} True{}:
      Tp.clash(Ct.Runs(ts, True{}, Sh.Code.set{v, e, d}, f, n, i, k, g, j, t, vs, m, Tk.Code.took(Sh.Code.set{v, e, d}, F.Fix.lane(f), k, i, vs, m, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.put{+v, +y, +e, +d} True{}:
      Tp.clash(Ct.Runs(ts, True{}, Sh.Code.put{v, y, e, d}, f, n, i, k, g, j, t, vs, m, Tk.Code.took(Sh.Code.put{v, y, e, d}, F.Fix.lane(f), k, i, vs, m, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.if{+e, +a, +b, +d} True{}:
      Tp.clash(Ct.Runs(ts, True{}, Sh.Code.if{e, a, b, d}, f, n, i, k, g, j, t, vs, m, Tk.Code.took(Sh.Code.if{e, a, b, d}, F.Fix.lane(f), k, i, vs, m, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.switch{+e, +cs, +d} True{}:
      Tp.clash(Ct.Runs(ts, True{}, Sh.Code.switch{e, cs, d}, f, n, i, k, g, j, t, vs, m, Tk.Code.took(Sh.Code.switch{e, cs, d}, F.Fix.lane(f), k, i, vs, m, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.case{+a, +cs} False{}:
      Tp.clash(Ct.Runs(ts, False{}, Sh.Code.case{a, cs}, f, n, i, k, g, j, t, vs, m, Tk.Code.took(Sh.Code.case{a, cs}, F.Fix.lane(f), k, i, vs, m, r)), Equal.sym(Bool, False{}, True{}, ok))
