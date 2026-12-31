import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/value.bend as Vl
import ../../Model/shared/lane.bend as Ln
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/ops.bend as O
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ../../Shader/proofs/whole.bend as W
import ./together.bend as T
import ./together_order.bend as Or
import ./together_exp.bend as Xt
import ./together_code.bend as Ct
import ./together_shader.bend as Ss

# The first steps of a lane in a module of Dispatch.put (../../Shader/impl.bend)
# =============================================================================
#
# It makes the variables of the shader and two more, puts 0 in those of the shader, and then in the two others how many lanes the dispatch has, and
# how many words control has. After that it is a lane of the shader, whose variables have these values.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# control, the first buffer, and the array in it
def Control() -> Ln.Pointer:
  Ln.Pointer{Sx.Place.buffer{0, 0}, Tt.Ty.words()}

# n: how many variables the shader has. g: the variable with the number of groups. l: the label of the block; the next three ids are for the values
def Head(+n: U32, +ids: Sh.Ids, +g: U32, +l: U32, rest: List<&2, Sx.Ins>) -> List<&2, Sx.Ins>:
  +i = U32.inc(l)
  +j = U32.inc(i)
  +k = U32.inc(j)
  Con{Sx.Ins.length{i, Tt.Ty.word(), 14, 0}, Con{Sx.Ins.store{Sh.Ids.var(ids, U32.inc(n)), i, False{}}, Con{Sx.Ins.load{j, Tt.Ty.three(), g, False{}},
    Con{Sx.Ins.pure{k, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [j], [0]}, Con{Sx.Ins.store{Sh.Ids.var(ids, n), k, False{}}, rest}}}}}

# the size of control goes to the temporary r
def long(+r: U32, +z: U32, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, h: Sp.Holds(l, c, 14, Sp.Buf(0)), e: {Ln.Pointer.length(Control(), bs) == Some{z} : Maybe<&2, U32>}) ->
  Sp.Does(Sx.Ins.length{r, Tt.Ty.word(), 14, 0}, l, c, bs, Ln.Lane.with(l, r, Sp.Lit(z)), bs):
  match z:
    case U32{+w}:
      %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, 14), Some{Sp.Buf(0)}, h) :
        {Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Maybe.bind(&2, Sx.Val, Ln.Pointer, _, v => Ln.Val.pointer(v)), q => Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Ln.Pointer.part(q, 0),
          x => Maybe.map(&2, U32, Ln.Stepped, n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, bs}, Ln.Pointer.length(x, bs))))
          == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{w})}, bs}} : Maybe<&2, Ln.Stepped>}
      %Equal.sym(Maybe<&2, U32>, Ln.Pointer.length(Control(), bs), Some{U32{w}}, e) :
        {Maybe.map(&2, U32, Ln.Stepped, n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, bs}, _) == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{w})}, bs}} : Maybe<&2, Ln.Stepped>}
      {==}

# what the temporaries and the variables are after these steps. s and u: the variables with the size and with the number of lanes
def Vals(+l: U32, +z: U32, +w: U32, +more: List<&2, Sx.Val>, vals: F.Vals()) -> F.Vals():
  +i = U32.inc(l)
  +j = U32.inc(i)
  Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals, i, Sp.Lit(z)), j, Sx.Val.parts{Con{Sp.Lit(w), more}}), U32.inc(j), Sp.Lit(w))

def Slots(s: U32, u: U32, z: U32, w: U32, vt: F.Vals()) -> F.Vals():
  Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(z)), u, Sp.Lit(w))

def Slot(vt: F.Vals(), s: U32, v: Sx.Val) -> Data:
  {Tr.Tree.get(Sx.Val, vt, s) == Some{v} : Maybe<&2, Sx.Val>}

# LAW: the five steps
def head(+ts: T.Touches(), +f: F.Fix, +n: U32, +g: U32, +l: U32, +b: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +vals: F.Vals(), +vt: F.Vals(), +s: U32, +u: U32, +g2: U32, +z: U32, +w: U32, +more: List<&2, Sx.Val>,
  +o1: Sx.Val, +o2: Sx.Val, +r: Nat, +left: Nat, +bs: Mm.Buffers,
  +h1: F.Has(f, vals, 14, Sp.Buf(0)), +e: {Ln.Pointer.length(Control(), bs) == Some{z} : Maybe<&2, U32>},
  +h2: F.Has(f, Tr.Tree.set(Sx.Val, vals, U32.inc(l), Sp.Lit(z)), Sh.Ids.var(F.Fix.ids(f), U32.inc(n)), Sp.Var(s, Tt.Ty.word())), +d2: Slot(vt, s, o1),
  +h3: F.Has(f, Tr.Tree.set(Sx.Val, vals, U32.inc(l), Sp.Lit(z)), g, Sp.Var(g2, Tt.Ty.three())), +d3: Slot(Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(z)), g2, Sx.Val.parts{Con{Sp.Lit(w), more}}),
  +h5: F.Has(f, Vals(l, z, w, more, vals), Sh.Ids.var(F.Fix.ids(f), n), Sp.Var(u, Tt.Ty.word())), +d5: Slot(Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(z)), u, o2),
  next: Or.Goes(r, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, Vals(l, z, w, more, vals), Slots(s, u, z, w, vt), b, code, end, left), bs)) ->
  Or.Goes(5n+r, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, vals, vt, b, Head(n, F.Fix.ids(f), g, l, code), end, 5n+left), bs):
  +ids = F.Fix.ids(f)
  +i = U32.inc(l)
  +j = U32.inc(i)
  +k = U32.inc(j)
  +c = F.Fix.c(f)
  +three : Sx.Val = Sx.Val.parts{Con{Sp.Lit(w), more}}
  +v1 = Tr.Tree.set(Sx.Val, vals, i, Sp.Lit(z))
  +v2 = Tr.Tree.set(Sx.Val, v1, j, three)
  +v3 = Tr.Tree.set(Sx.Val, v2, k, Sp.Lit(w))
  +t1 = Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(z))
  +t2 = Tr.Tree.set(Sx.Val, t1, u, Sp.Lit(w))
  +i5 : Sx.Ins = Sx.Ins.store{Sh.Ids.var(ids, n), k, False{}}
  +i4 : Sx.Ins = Sx.Ins.pure{k, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [j], [0]}
  +i3 : Sx.Ins = Sx.Ins.load{j, Tt.Ty.three(), g, False{}}
  +i2 : Sx.Ins = Sx.Ins.store{Sh.Ids.var(ids, U32.inc(n)), i, False{}}
  +c5 : List<&2, Sx.Ins> = Con{i5, code}
  +c4 : List<&2, Sx.Ins> = Con{i4, c5}
  +c3 : List<&2, Sx.Ins> = Con{i3, c4}
  +c2 : List<&2, Sx.Ins> = Con{i2, c3}
  Xt.goes.step(4n+r, c, F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, vals, vt, b, Con{Sx.Ins.length{i, Tt.Ty.word(), 14, 0}, c2}, end, 5n+left), bs, F.Lane.at(f, v1, vt, b, c2, end, 4n+left), bs,
    ({==}, Unit{}), long(i, z, F.Lane.at(f, vals, vt, b, c2, end, 4n+left), c, bs, h1, e),
    Xt.goes.step(3n+r, c, F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, v1, vt, b, c2, end, 4n+left), bs, F.Lane.at(f, v1, t1, b, c3, end, 3n+left), bs,
      ({==}, (Xt.near.var(F.Lane.at(f, v1, vt, b, c3, end, 3n+left), c, Sh.Ids.var(ids, U32.inc(n)), s, Tt.Ty.word(), True{}, False{}, ts, bs, h2),
        Ct.whole.var(F.Lane.at(f, v1, vt, b, c3, end, 3n+left), c, Sh.Ids.var(ids, U32.inc(n)), s, Tt.Ty.word(), Ln.Lane.val(F.Lane.at(f, v1, vt, b, c3, end, 3n+left), c, i), h2))),
      Sp.store.var(Sh.Ids.var(ids, U32.inc(n)), i, s, Tt.Ty.word(), o1, Sp.Lit(z), F.Lane.at(f, v1, vt, b, c3, end, 3n+left), c, bs, h2, F.has.new(f, vals, i, Sp.Lit(z)), d2),
      Xt.goes.step(2n+r, c, F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, v1, t1, b, c3, end, 3n+left), bs, F.Lane.at(f, v2, t1, b, c4, end, 2n+left), bs,
        ({==}, Xt.near.var(F.Lane.at(f, v1, t1, b, c4, end, 2n+left), c, g, g2, Tt.Ty.three(), False{}, False{}, ts, bs, h3)),
        Sp.load.var(j, Tt.Ty.three(), g, g2, Tt.Ty.three(), three, F.Lane.at(f, v1, t1, b, c4, end, 2n+left), c, bs, h3, d3),
        Xt.goes.step(1n+r, c, F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, v2, t1, b, c4, end, 2n+left), bs, F.Lane.at(f, v3, t1, b, c5, end, 1n+left), bs,
          ({==}, Unit{}),
          Sp.pure(k, Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [j], [0], F.Lane.at(f, v2, t1, b, c5, end, 1n+left), c, bs, [three], Sp.Lit(w),
            Sp.values.one(F.Lane.at(f, v2, t1, b, c5, end, 1n+left), c, j, three, F.has.new(f, v1, j, three)), O.extract(Sp.Lit(w), more, Tt.Ty.word(), Ln.Code.exact(c))),
          Xt.goes.step(r, c, F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, v3, t1, b, c5, end, 1n+left), bs, F.Lane.at(f, v3, t2, b, code, end, left), bs,
            ({==}, (Xt.near.var(F.Lane.at(f, v3, t1, b, code, end, left), c, Sh.Ids.var(ids, n), u, Tt.Ty.word(), True{}, False{}, ts, bs, h5),
              Ct.whole.var(F.Lane.at(f, v3, t1, b, code, end, left), c, Sh.Ids.var(ids, n), u, Tt.Ty.word(), Ln.Lane.val(F.Lane.at(f, v3, t1, b, code, end, left), c, k), h5))),
            Sp.store.var(Sh.Ids.var(ids, n), k, u, Tt.Ty.word(), o2, Sp.Lit(w), F.Lane.at(f, v3, t1, b, code, end, left), c, bs, h5, F.has.new(f, v2, k, Sp.Lit(w)), d5), next)))))

# The whole lane
# --------------

# the values after the variables are made, n of the shader and two more, from the id `id` and the number nx on; and what is in them when those of the
# shader are cleared
def Made(+n: Nat, +id: U32, +nx: U32) -> F.Vals():
  W.Vals(2n+n, id, nx)

def Blank(+n: Nat, +nx: U32, vt: F.Vals()) -> F.Vals():
  S.Made.vt(2n+n, nx, vt)

def Clear(+n: Nat, +nx: U32, vt: F.Vals()) -> F.Vals():
  S.Cleared(S.Made.ss(n, nx), Blank(n, nx, vt))

# the label before the ids that the code of the shader begins with
def Last(l: U32) -> U32:
  U32.inc(U32.inc(U32.inc(l)))

# before the first step
def Start(+f: F.Fix, +n: Nat, +vars: U32, +a: Sh.Code, +l: U32, +id: U32, +zero: U32, +g: U32, nx: U32, vt: F.Vals(), left: Nat) -> Ln.Lane:
  +first = S.Shader.first(a, F.Fix.ids(f), Last(l))
  Ln.Lane{F.Fix.me(f), Tr.Tree.none{}, Ln.Vars{vt, nx}, Nil{}, l, Tt.Vars.make(2n+n, id, Tt.Vars.clear(n, id, zero, Head(vars, F.Fix.ids(f), g, l, Tt.Tail.code(first)))), Tt.Tail.end(first), None{},
    Nat.add(2n+n, Nat.add(n, 5n+left))}

# LAW: as whole of ./together_whole.bend. The variables of the shader begin as vs, which is what is in them after the five steps: 0 in each of the shader's own, then w, the number of
# lanes, and z, the size of control
def dispatch(+ts: T.Touches(), +vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +vs: List<&2, U32>, +n: Nat, +f: F.Fix, +l: U32, +id: U32, +zero: U32, +g: U32, +g2: U32, +nx: U32, +vt: F.Vals(),
  +s: U32, +u: U32, +z: U32, +w: U32, +more: List<&2, Sx.Val>, +o1: Sx.Val, +o2: Sx.Val, +k: Nat, +m: Mm.Buffers, +y: Me.St, +left: Nat, +bs: Mm.Buffers,
  +ok: Yes(S.Shader.ok(a, t, b, c, f, Last(l))), +placed: C.Placed(S.Shader.rest(a, t, b, c, F.Fix.ids(f), Last(l)), f), +next: {S.Made.nx(2n+n, nx) == F.Fix.nx(f) : U32},
  +ready: S.Ready(S.Made.ss(n, nx), id, f, Made(n, id, nx), Blank(n, nx, vt)), +zeros: F.Has(f, Made(n, id, nx), zero, Sp.Lit(0)),
  +h1: F.Has(f, Made(n, id, nx), 14, Sp.Buf(0)), +e: {Ln.Pointer.length(Control(), bs) == Some{z} : Maybe<&2, U32>},
  +h2: F.Has(f, Tr.Tree.set(Sx.Val, Made(n, id, nx), U32.inc(l), Sp.Lit(z)), Sh.Ids.var(F.Fix.ids(f), U32.inc(vars)), Sp.Var(s, Tt.Ty.word())), +d2: Slot(Clear(n, nx, vt), s, o1),
  +h3: F.Has(f, Tr.Tree.set(Sx.Val, Made(n, id, nx), U32.inc(l), Sp.Lit(z)), g, Sp.Var(g2, Tt.Ty.three())),
  +d3: Slot(Tr.Tree.set(Sx.Val, Clear(n, nx, vt), s, Sp.Lit(z)), g2, Sx.Val.parts{Con{Sp.Lit(w), more}}),
  +h5: F.Has(f, Vals(l, z, w, more, Made(n, id, nx)), Sh.Ids.var(F.Fix.ids(f), vars), Sp.Var(u, Tt.Ty.word())), +d5: Slot(Tr.Tree.set(Sx.Val, Clear(n, nx, vt), s, Sp.Lit(z)), u, o2),
  +globals: F.Globals(f, Vals(l, z, w, more, Made(n, id, nx))), +seen: X.Seen(f, vs, Slots(s, u, z, w, Clear(n, nx, vt))),
  h: {Me.St.then(Me.St.then(Me.Code.run(a, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, F.Fix.lane(f), ws, ds)), ws => ds => Me.Code.run(c, F.Fix.lane(f), 0, 0, ws, ds))
    == Some{y} : Maybe<&2, Me.St>}, +end: {C.St.bs(y) == F.Fix.t(f) : Mm.Buffers}, +mem: E.Mem(F.Fix.a(f), bs, m), +le: L.Le(S.Shader.cost(a, t, b, c, k), left),
  +tc: Xt.Subs(Ss.Touched(a, t, b, c, k, F.Fix.lane(f), vs, m), ts)) ->
  Or.Goes(Nat.add(2n+n, Nat.add(n, 5n+S.Shader.cost(a, t, b, c, k))), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), Start(f, n, vars, a, l, id, zero, g, nx, vt, left), bs):
  +ids = F.Fix.ids(f)
  +first = S.Shader.first(a, ids, Last(l))
  +code = Tt.Tail.code(first)
  +tail = Tt.Tail.end(first)
  +r = S.Shader.cost(a, t, b, c, k)
  +vals = Made(n, id, nx)
  +hd = Head(vars, ids, g, l, code)
  Ss.make(ts, 2n+n, F.Fix.me(f), F.Fix.c(f), F.Fix.t(f), id, nx, Tr.Tree.none{}, vt, l, Tt.Vars.clear(n, id, zero, hd), tail, Nat.add(n, 5n+r), Nat.add(n, 5n+left), bs,
    (%Equal.sym(U32, S.Made.nx(2n+n, nx), F.Fix.nx(f), next) :
      Or.Goes(Nat.add(n, 5n+r), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), Ln.Lane{F.Fix.me(f), vals, Ln.Vars{Blank(n, nx, vt), _}, Nil{}, l, Tt.Vars.clear(n, id, zero, hd), tail, None{}, Nat.add(n, 5n+left)}, bs);
      (%W.count(n, nx) :
        Or.Goes(Nat.add(_, 5n+r), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, vals, Blank(n, nx, vt), l, Tt.Vars.clear(_, id, zero, hd), tail, Nat.add(_, 5n+left)), bs);
        Ss.clear(ts, S.Made.ss(n, nx), f, id, zero, vals, Blank(n, nx, vt), l, hd, tail, 5n+r, 5n+left, bs, zeros, ready,
          head(ts, f, vars, g, l, l, code, tail, vals, Clear(n, nx, vt), s, u, g2, z, w, more, o1, o2, r, left, bs, h1, e, h2, d2, h3, d3, h5, d5,
            Ss.body(ts, f, a, t, b, c, Last(l), k, vs, m, y, ok, placed, h, end, tc)(Slots(s, u, z, w, Clear(n, nx, vt)))(l)(Vals(l, z, w, more, vals))(bs)(left)((((globals, Unit{}), seen), mem))(le))))))
