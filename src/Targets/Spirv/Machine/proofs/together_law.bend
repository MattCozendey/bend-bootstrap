import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/alone.bend as Al
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ./host/settle.bend as Se
import ./together.bend as T
import ./together_goal.bend as G
import ./together_writes.bend as Wr
import ./together_marks.bend as Ma
import ./together_step.bend as St
import ./together_order.bend as Or
import ./together_exp.bend as Xt
import ./together_shader.bend as Ss
import ./together_same.bend as Sm

# The lanes of a dispatch do what they do one after the other
# ===========================================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Buffers without marks
# ---------------------

def sizes.go(t: Tr.Tree<Mm.Buffer>) -> {Ma.Sizes.go(Mm.Buffers.settle.go(t)) == Ma.Sizes.go(t) : Tr.Tree<U32>}:
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.leaf{Mm.Buffer{_, _, _}}:
      {==}
    case Tr.Tree.node{+a, +b}:
      K.cong2(Tr.Tree<U32>, Tr.Tree<U32>, Tr.Tree<U32>, x => y => Tr.Tree.node{x, y}, Ma.Sizes.go(Mm.Buffers.settle.go(a)), Ma.Sizes.go(a), Ma.Sizes.go(Mm.Buffers.settle.go(b)), Ma.Sizes.go(b), sizes.go(a), sizes.go(b))

def sizes(bs: Mm.Buffers) -> {Ma.Sizes(Mm.Buffers.settle(bs)) == Ma.Sizes(bs) : Tr.Tree<U32>}:
  match bs:
    case Mm.Buffers{t}:
      sizes.go(t)

def read.of(q: Maybe<&2, Mm.Buffer>, +i: U32) -> {Ma.Reads(Al.Settled(q), i) == Ma.Reads(q, i) : Maybe<&2, U32>}:
  match q:
    case None{}:
      {==}
    case Some{Mm.Buffer{_, _, _}}:
      {==}

def read(+bs: Mm.Buffers, +b: U32, +i: U32) -> {Me.Read(Mm.Buffers.settle(bs), b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(Mm.Buffers.settle(bs), b, i), Ma.Reads(Al.Settled(Mm.Buffers.at(bs, b)), i), Me.Read(bs, b, i),
    Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => Ma.Reads(z, i), Mm.Buffers.at(Mm.Buffers.settle(bs), b), Al.Settled(Mm.Buffers.at(bs, b)), Al.settle.at(bs, b)), read.of(Mm.Buffers.at(bs, b), i))

def mark.of(q: Maybe<&2, Mm.Buffer>, +a: U32, +w: Bool, +i: U32) -> Ma.Mark(a, w, i, Al.Settled(q)):
  match q:
    case None{}:
      Unit{}
    case Some{Mm.Buffer{_, _, _}}:
      %Equal.sym(Maybe<&2, Mm.Cell>, Tr.Tree.get(Mm.Cell, Tr.Tree.none{}, i), None{}, Tp.none(Mm.Cell, i)) : Yes(Ma.Cell.fine(a, w, Maybe.default(&2, Mm.Cell, _, Mm.Cell.new())))
      Ma.fine.new(a, w)

def mark(+bs: Mm.Buffers, +a: U32, +w: Bool, +b: U32, +i: U32) -> Ma.Mark(a, w, i, Mm.Buffers.at(Mm.Buffers.settle(bs), b)):
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(bs), b), Al.Settled(Mm.Buffers.at(bs, b)), Al.settle.at(bs, b)) : Ma.Mark(a, w, i, _)
  mark.of(Mm.Buffers.at(bs, b), a, w, i)

# each lane sees what is there before the first step
def all.start(ts: T.Touches(), +a: U32, +m: Mm.Buffers) -> Ma.All(ts, a, Mm.Buffers.settle(m), Mm.Buffers.settle(m)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{+w, +b, +i}, rest}:
      (({==}, mark(m, a, w, b, i)), all.start(rest, a, m))

def start(+ts: T.Touches(), +a: U32, +m: Mm.Buffers) -> Ma.View(ts, a, Mm.Buffers.settle(m), Mm.Buffers.settle(m)):
  ({==}, all.start(ts, a, m))

def all.settle(ts: T.Touches(), +a: U32, +bs: Mm.Buffers, +rs: Mm.Buffers, h: Ma.All(ts, a, bs, rs)) -> Ma.All(ts, a, bs, Mm.Buffers.settle(rs)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+w, +b, +i}, rest} Tuple{(x, _), r}:
      ((Equal.trans(Maybe<&2, U32>, Me.Read(bs, b, i), Me.Read(rs, b, i), Me.Read(Mm.Buffers.settle(rs), b, i), x, Equal.sym(Maybe<&2, U32>, Me.Read(Mm.Buffers.settle(rs), b, i), Me.Read(rs, b, i), read(rs, b, i))),
        mark(rs, a, w, b, i)), all.settle(rest, a, bs, rs, r))

def view.settle(+ts: T.Touches(), +a: U32, +bs: Mm.Buffers, +rs: Mm.Buffers, h: Ma.View(ts, a, bs, rs)) -> Ma.View(ts, a, bs, Mm.Buffers.settle(rs)):
  match h:
    case (s, x):
      (Equal.trans(Tr.Tree<U32>, Ma.Sizes(bs), Ma.Sizes(rs), Ma.Sizes(Mm.Buffers.settle(rs)), s, Equal.sym(Tr.Tree<U32>, Ma.Sizes(Mm.Buffers.settle(rs)), Ma.Sizes(rs), sizes(rs))), all.settle(ts, a, bs, rs, x))

def put.settle(q: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +i: U32, +x: Word(32n)) -> {Mm.Buffers.settle(Wr.Put.at(q, m, b, i, x)) == Wr.Put.at(Al.Settled(q), Mm.Buffers.settle(m), b, i, x) : Mm.Buffers}:
  match q:
    case None{}:
      {==}
    case Some{+d}:
      Equal.trans(Mm.Buffers, Mm.Buffers.settle(Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, x))), Mm.Buffers.with(Mm.Buffers.settle(m), b, Mm.Buffer.settle(Mm.Buffer.with_word(d, i, x))),
        Mm.Buffers.with(Mm.Buffers.settle(m), b, Mm.Buffer.with_word(Mm.Buffer.settle(d), i, x)), Al.settle.with(m, b, Mm.Buffer.with_word(d, i, x)),
        Equal.cong(Mm.Buffer, Mm.Buffers, z => Mm.Buffers.with(Mm.Buffers.settle(m), b, z), Mm.Buffer.settle(Mm.Buffer.with_word(d, i, x)), Mm.Buffer.with_word(Mm.Buffer.settle(d), i, x), Al.settle.word(d, i, x)))

def do.settle(e: Wr.Ev, +m: Mm.Buffers) -> {Mm.Buffers.settle(Wr.Do(e, m)) == Wr.Do(e, Mm.Buffers.settle(m)) : Mm.Buffers}:
  match e:
    case Wr.Ev.none{}:
      {==}
    case Wr.Ev.read{_, _}:
      {==}
    case Wr.Ev.write{+b, +i, +x}:
      Equal.trans(Mm.Buffers, Mm.Buffers.settle(Wr.Put(m, b, i, x)), Wr.Put.at(Al.Settled(Mm.Buffers.at(m, b)), Mm.Buffers.settle(m), b, i, x), Wr.Put(Mm.Buffers.settle(m), b, i, x),
        put.settle(Mm.Buffers.at(m, b), m, b, i, x),
        Equal.cong(Maybe<&2, Mm.Buffer>, Mm.Buffers, q => Wr.Put.at(q, Mm.Buffers.settle(m), b, i, x), Al.Settled(Mm.Buffers.at(m, b)), Mm.Buffers.at(Mm.Buffers.settle(m), b),
          Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(m), b), Al.Settled(Mm.Buffers.at(m, b)), Al.settle.at(m, b))))

def Clean(u: Mm.Buffers) -> Data:
  {Mm.Buffers.settle(u) == u : Mm.Buffers}

def clean.do(+e: Wr.Ev, +u: Mm.Buffers, h: Clean(u)) -> Clean(Wr.Do(e, u)):
  Equal.trans(Mm.Buffers, Mm.Buffers.settle(Wr.Do(e, u)), Wr.Do(e, Mm.Buffers.settle(u)), Wr.Do(e, u), do.settle(e, u),
    Equal.cong(Mm.Buffers, Mm.Buffers, z => Wr.Do(e, z), Mm.Buffers.settle(u), u, h))

def clean.dos(es: Or.Evs(), +u: Mm.Buffers, +h: Clean(u)) -> Clean(Wr.Dos(es, u)):
  match es:
    case Nil{}:
      h
    case Con{+e, rest}:
      clean.dos(rest, Wr.Do(e, u), clean.do(e, u, h))

# After a lane, the next ones still see what was there at the start
# -----------------------------------------------------------------

def Who(+n: U32) -> Mm.Self:
  Mm.Self{n, 0n, Mm.Clock.new()}

def view.do(+ts: T.Touches(), +a: U32, +bs: Mm.Buffers, +u: Mm.Buffers, +e: Wr.Ev, h: Ma.View(ts, a, bs, u), g: Ma.Aparts(ts, e), +c: Clean(u)) -> Ma.View(ts, a, bs, Wr.Do(e, u)):
  %Equal.trans(Mm.Buffers, Mm.Buffers.settle(Wr.Act(e, Who(a), u)), Wr.Do(e, Mm.Buffers.settle(u)), Wr.Do(e, u), Wr.settled(e, Who(a), u), Equal.cong(Mm.Buffers, Mm.Buffers, z => Wr.Do(e, z), Mm.Buffers.settle(u), u, c)) :
    Ma.View(ts, a, bs, _)
  view.settle(ts, a, bs, Wr.Act(e, Who(a), u), Ma.view.other(ts, a, Who(a), e, bs, u, h, g))

def view.dos(es: Or.Evs(), +xs: T.Touches(), +ts: T.Touches(), +a: U32, +bs: Mm.Buffers, +u: Mm.Buffers, i: Or.Evs.in(es, xs), +g: T.Touches.apart(xs, ts), h: Ma.View(ts, a, bs, u), +c: Clean(u)) -> Ma.View(ts, a, bs, Wr.Dos(es, u)):
  match es i:
    case Nil{} _:
      h
    case Con{+e, rest} Tuple{x, y}:
      view.dos(rest, xs, ts, a, bs, Wr.Do(e, u), y, g, view.do(ts, a, bs, u, e, h, Or.back.of(Wr.Ev.touch(e), xs, ts, e, {==}, g, x), c), clean.do(e, u, c))

# A lane alone, on other buffers
# ------------------------------

def solo.go(s: Maybe<&2, Ln.Stepped>, +j: Nat, +c: Ln.Code, +me: Mm.Self, +ts: T.Touches(), +t: Mm.Buffers, +bs: Mm.Buffers, +rs: Mm.Buffers, +e: Wr.Ev, a: L.After(s, m => ds => Or.Goes(j, c, me, ts, t, m, ds), t),
  q: {s == St.Turn(s, Wr.Act(e, me, bs)) : Maybe<&2, Ln.Stepped>}, +self: Ma.View(ts, Mm.Self.lane(me), bs, bs), +view: Ma.View(ts, Mm.Self.lane(me), bs, rs),
  go: @+m: Ln.Lane -> @+ds: Mm.Buffers -> @+x: Or.Goes(j, c, me, ts, t, m, ds) -> @+v: Ma.View(ts, Mm.Self.lane(me), ds, ds) -> @+w: Ma.View(ts, Mm.Self.lane(me), ds, Wr.Act(e, me, rs)) ->
    L.Goes(j, c, Wr.Dos(Or.Log(j, c, m, ds), Mm.Buffers.settle(Wr.Act(e, me, rs))), m, Wr.Act(e, me, rs))) ->
  L.After(St.Turn(s, Wr.Act(e, me, rs)), m => ds => L.Goes(j, c, Wr.Dos(Con{e, Or.Log.after(s, m => ds => Or.Log(j, c, m, ds))}, Mm.Buffers.settle(rs)), m, ds), Wr.Dos(Con{e, Or.Log.after(s, m => ds => Or.Log(j, c, m, ds))}, Mm.Buffers.settle(rs))):
  match s:
    case None{}:
      a
    case Some{Ln.Stepped{None{}, +ds}}:
      Wr.settled(e, me, rs)
    case Some{Ln.Stepped{Some{+m}, +ds}}:
      +d2 = Equal.sym(Mm.Buffers, ds, Wr.Act(e, me, bs), Equal.cong(Maybe<&2, Ln.Stepped>, Mm.Buffers, x => Or.Buffers.of(x, bs), Some{Ln.Stepped{Some{m}, ds}}, Some{Ln.Stepped{Some{m}, Wr.Act(e, me, bs)}}, q))
      %Wr.settled(e, me, rs) : L.Goes(j, c, Wr.Dos(Or.Log(j, c, m, ds), _), m, Wr.Act(e, me, rs))
      go(m)(ds)(a)((%d2 : Ma.View(ts, Mm.Self.lane(me), _, _); Ma.view.own(ts, Mm.Self.lane(me), me, e, bs, bs, self, {==})))(
        (%d2 : Ma.View(ts, Mm.Self.lane(me), _, Wr.Act(e, me, rs)); Ma.view.own(ts, Mm.Self.lane(me), me, e, bs, rs, view, {==})))

# LAW: the lane alone with rs does the same steps
def solo(k: Nat, +c: Ln.Code, +me: Mm.Self, +ts: T.Touches(), +t: Mm.Buffers, +l: Ln.Lane, +bs: Mm.Buffers, +rs: Mm.Buffers, h: Or.Goes(k, c, me, ts, t, l, bs), +self: Ma.View(ts, Mm.Self.lane(me), bs, bs),
  +view: Ma.View(ts, Mm.Self.lane(me), bs, rs)) -> L.Goes(k, c, Wr.Dos(Or.Log(k, c, l, bs), Mm.Buffers.settle(rs)), l, rs):
  match k h:
    case 0n z:
      z
    case 1n++j Tuple{+f, a}:
      %Equal.sym(Maybe<&2, Ln.Stepped>, Ln.Lane.step(l, c, rs), St.Turn(Ln.Lane.step(l, c, bs), Wr.Act(St.Ev(l, c), me, rs)), St.step(l, ts, Mm.Self.lane(me), me, c, bs, rs, {==}, self, view, f)) :
        L.After(_, m => ds => L.Goes(j, c, Wr.Dos(Or.Log(1n+j, c, l, bs), Mm.Buffers.settle(rs)), m, ds), Wr.Dos(Or.Log(1n+j, c, l, bs), Mm.Buffers.settle(rs)))
      solo.go(Ln.Lane.step(l, c, bs), j, c, me, ts, t, bs, rs, St.Ev(l, c), a, St.step(l, ts, Mm.Self.lane(me), me, c, bs, bs, {==}, self, self, f), self, view,
        m => ds => x => v => w => solo(j, c, me, ts, t, m, ds, Wr.Act(St.Ev(l, c), me, rs), x, v, w))

# and it can end in one way only
def one.end(s: Maybe<&2, Ln.Stepped>, -f: Ln.Lane -> Mm.Buffers -> Data, -g: Ln.Lane -> Mm.Buffers -> Data, +t1: Mm.Buffers, +t2: Mm.Buffers, h: L.After(s, f, t1), i: L.After(s, g, t2),
  k: @+l: Ln.Lane -> @+bs: Mm.Buffers -> @x: f(l)(bs) -> @y: g(l)(bs) -> {t1 == t2 : Mm.Buffers}) -> {t1 == t2 : Mm.Buffers}:
  match s:
    case None{}:
      Empty.absurd({t1 == t2 : Mm.Buffers}, h)
    case Some{Ln.Stepped{None{}, +ds}}:
      Equal.trans(Mm.Buffers, t1, Mm.Buffers.settle(ds), t2, Equal.sym(Mm.Buffers, Mm.Buffers.settle(ds), t1, h), i)
    case Some{Ln.Stepped{Some{+l}, +ds}}:
      k(l)(ds)(h)(i)

def same.end(a: Nat, b: Nat, +c: Ln.Code, +t1: Mm.Buffers, +t2: Mm.Buffers, +l: Ln.Lane, +bs: Mm.Buffers, h: L.Goes(a, c, t1, l, bs), i: L.Goes(b, c, t2, l, bs)) -> {t1 == t2 : Mm.Buffers}:
  match a b h i:
    case 0n _ z _:
      Empty.absurd({t1 == t2 : Mm.Buffers}, z)
    case 1n+_ 0n _ z:
      Empty.absurd({t1 == t2 : Mm.Buffers}, z)
    case 1n++p 1n++q x y:
      one.end(Ln.Lane.step(l, c, bs), m => ds => L.Goes(p, c, t1, m, ds), m => ds => L.Goes(q, c, t2, m, ds), t1, t2, x, y, m => ds => x => y => same.end(p, q, c, t1, t2, m, ds, x, y))

# The lanes of a dispatch
# -----------------------

def Alone.gives(x: Maybe<&2, Me.St>, m: Mm.Buffers) -> Mm.Buffers:
  match x:
    case None{}:
      m
    case Some{Me.St{_, bs}}:
      bs

# the lane n of the model, that is x, in a dispatch that starts with m
def Part.of(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +r: Nat, +n: U32, x: Ln.Lane, +m: Mm.Buffers) -> Or.Part:
  Or.Part{r, x, m, Who(n), T.Touched(s, vs, k, n, m), Alone.gives(T.Run(s, vs, k, n, m), m)}

def Parts.of(w: Nat, +l: Nat, ls: Od.Lanes(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +r: Nat, +m: Mm.Buffers) -> Or.Parts():
  match w ls:
    case 1n++p Con{x, rest}:
      Con{Part.of(s, vs, k, r, Gr.U(l), x, m), Parts.of(p, 1n+l, rest, s, vs, k, r, m)}
    case _ _:
      Nil{}

# what the lanes from l on touch, w of them
def Touches.of(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +m: Mm.Buffers) -> List<&2, T.Touches()>:
  match w:
    case 0n:
      Nil{}
    case 1n++p:
      Con{T.Touched(s, vs, k, Gr.U(l), m), Touches.of(p, 1n+l, s, vs, k, m)}

# the shader means something on the lane n, and the lane x of the model ends within r steps, of which none touches more than Touched says
def Stands(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +n: U32, +x: Ln.Lane, +m: Mm.Buffers) -> Data:
  K.P2(Yes(Maybe.is_some(&2, Me.St, T.Run(s, vs, k, n, m))), Or.Goes(r, c, Who(n), T.Touched(s, vs, k, n, m), Alone.gives(T.Run(s, vs, k, n, m), m), x, m))

def All.stand(w: Nat, +l: Nat, ls: Od.Lanes(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +m: Mm.Buffers) -> Data:
  match w ls:
    case 0n Nil{}:
      Unit
    case 1n++p Con{+x, +rest}:
      K.P2(Stands(s, vs, k, c, r, Gr.U(l), x, m), All.stand(p, 1n+l, rest, s, vs, k, c, r, m))
    case _ _:
      Empty

def Alones(w: Nat, +l: Nat, ls: Od.Lanes(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +m: Mm.Buffers) -> Type:
  match w ls:
    case 1n++p Con{+x, +rest}:
      Od.And(G.Alone(s, vs, k, c, r, Gr.U(l), x, m), Alones(p, 1n+l, rest, s, vs, k, c, r, m))
    case _ _:
      Unit

def lanes.of(w: Nat, +l: Nat, ls: Od.Lanes(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +m: Mm.Buffers, h: All.stand(w, l, ls, s, vs, k, c, r, m)) ->
  {Or.Lanes(Parts.of(w, l, ls, s, vs, k, r, m)) == ls : Od.Lanes()}:
  match w ls h:
    case 0n Nil{} _:
      {==}
    case 0n Con{+x, +rest} z:
      Empty.absurd({Nil{} == Con{x, rest} : Od.Lanes()}, z)
    case 1n++p Nil{} z:
      {==}
    case 1n++p Con{+x, +rest} Tuple{_, i}:
      Equal.cong(Od.Lanes(), Od.Lanes(), y => Con{x, y}, Or.Lanes(Parts.of(p, 1n+l, rest, s, vs, k, r, m)), rest, lanes.of(p, 1n+l, rest, s, vs, k, c, r, m, i))

def sum.of(w: Nat, +l: Nat, ls: Od.Lanes(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +m: Mm.Buffers, h: All.stand(w, l, ls, s, vs, k, c, r, m)) ->
  {Or.Sum(Parts.of(w, l, ls, s, vs, k, r, m)) == Nat.mul(w, r) : Nat}:
  match w ls h:
    case 0n Nil{} _:
      {==}
    case 0n Con{+x, +rest} _:
      {==}
    case 1n++p Nil{} z:
      Empty.absurd({0n == Nat.mul(1n+p, r) : Nat}, z)
    case 1n++p Con{+x, +rest} Tuple{_, i}:
      Equal.cong(Nat, Nat, y => Nat.add(r, y), Or.Sum(Parts.of(p, 1n+l, rest, s, vs, k, r, m)), Nat.mul(p, r), sum.of(p, 1n+l, rest, s, vs, k, c, r, m, i))

def words.of(w: Nat, +l: Nat, ls: Od.Lanes(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +m: Mm.Buffers, h: All.stand(w, l, ls, s, vs, k, c, r, m)) ->
  {Touches.of(w, l, s, vs, k, m) == Or.Words(Parts.of(w, l, ls, s, vs, k, r, m)) : List<&2, T.Touches()>}:
  match w ls h:
    case 0n Nil{} _:
      {==}
    case 0n Con{+x, +rest} _:
      {==}
    case 1n++p Nil{} z:
      Empty.absurd({Touches.of(1n+p, l, s, vs, k, m) == Nil{} : List<&2, T.Touches()>}, z)
    case 1n++p Con{+x, +rest} Tuple{_, i}:
      Equal.cong(List<&2, T.Touches()>, List<&2, T.Touches()>, y => Con{T.Touched(s, vs, k, Gr.U(l), m), y}, Touches.of(p, 1n+l, s, vs, k, m), Or.Words(Parts.of(p, 1n+l, rest, s, vs, k, r, m)),
        words.of(p, 1n+l, rest, s, vs, k, c, r, m, i))

def helds.of(w: Nat, +l: Nat, ls: Od.Lanes(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +m: Mm.Buffers, +e: Clean(m), h: All.stand(w, l, ls, s, vs, k, c, r, m)) ->
  Or.Helds(Parts.of(w, l, ls, s, vs, k, r, m), c, m):
  match w ls h:
    case 0n Nil{} _:
      Unit{}
    case 0n Con{_, _} _:
      Unit{}
    case 1n+_ Nil{} _:
      Unit{}
    case 1n++p Con{+x, +rest} Tuple{(_, g), i}:
      +v : Ma.View(T.Touched(s, vs, k, Gr.U(l), m), Gr.U(l), m, m) = (%e : Ma.View(T.Touched(s, vs, k, Gr.U(l), m), Gr.U(l), _, _); start(T.Touched(s, vs, k, Gr.U(l), m), Gr.U(l), m))
      ((g, (v, v)), helds.of(p, 1n+l, rest, s, vs, k, c, r, m, e, i))

# One after the other
# -------------------

# each lane sees in u what is in m
def Sees(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match w:
    case 0n:
      Unit
    case 1n++p:
      K.P2(Ma.View(T.Touched(s, vs, k, Gr.U(l), m), Gr.U(l), m, u), Sees(p, 1n+l, s, vs, k, m, u))

def sees.start(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +m: Mm.Buffers, +e: Clean(m)) -> Sees(w, l, s, vs, k, m, m):
  match w:
    case 0n:
      Unit{}
    case 1n++p:
      ((%e : Ma.View(T.Touched(s, vs, k, Gr.U(l), m), Gr.U(l), _, _); start(T.Touched(s, vs, k, Gr.U(l), m), Gr.U(l), m)), sees.start(p, 1n+l, s, vs, k, m, e))

def sees.dos(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +es: Or.Evs(), +xs: T.Touches(), +i: Or.Evs.in(es, xs), g: Or.From(xs, Touches.of(w, l, s, vs, k, m)),
  h: Sees(w, l, s, vs, k, m, u), +c: Clean(u)) -> Sees(w, l, s, vs, k, m, Wr.Dos(es, u)):
  match w g h:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{a, b} Tuple{v, r}:
      (view.dos(es, xs, T.Touched(s, vs, k, Gr.U(l), m), Gr.U(l), m, u, i, a, v, c), sees.dos(p, 1n+l, s, vs, k, m, u, es, xs, i, b, r, c))

def agree(ts: T.Touches(), -a: U32, +bs: Mm.Buffers, +rs: Mm.Buffers, h: Ma.All(ts, a, bs, rs)) -> Sm.Agree(ts, bs, rs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+w, +b, +i}, rest} Tuple{(x, _), r}:
      (x, agree(rest, a, bs, rs, r))

def subs.more(xs: T.Touches(), +y: T.Touch, +ts: T.Touches(), h: Xt.Subs(xs, ts)) -> Xt.Subs(xs, Con{y, ts}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{a, b}:
      (Inr{a}, subs.more(rest, y, ts, b))

def subs.all(xs: T.Touches()) -> Xt.Subs(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (Inl{{==}}, subs.more(rest, x, rest, subs.all(rest)))

def run.some(m: Maybe<&2, Me.St>, h: Yes(Maybe.is_some(&2, Me.St, m))) -> Sigma<&2, &2, Me.St, x => {m == Some{x} : Maybe<&2, Me.St>}>:
  match m:
    case None{}:
      K.ff(Sigma<&2, &2, Me.St, x => {None{} == Some{x} : Maybe<&2, Me.St>}>, h)
    case Some{+x}:
      (x, {==})

def run.other.of(-r: Maybe<&2, Me.St>, +x: Me.St, -ts: T.Touches(), h: Sm.Res(ts, r, x)) -> Sigma<&2, &2, Me.St, y => {r == Some{y} : Maybe<&2, Me.St>}>:
  match h:
    case (+u2, (e, _)):
      (Me.St{C.St.vs(x), u2}, e)

def run.other.go(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers, +u: Mm.Buffers,
  h: Sigma<&2, &2, Me.St, x => {Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)) == Some{x} : Maybe<&2, Me.St>}>, +g: Sm.Agree(Ss.Touched(a, t, b, c, k, n, vs, m), m, u)) ->
  Sigma<&2, &2, Me.St, x => {Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, u), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)) == Some{x} : Maybe<&2, Me.St>}>:
  match h:
    case (+x, e):
      run.other.of(Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, u), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)), x, Ss.Touched(a, t, b, c, k, n, vs, m), Sm.shader(a, t, b, c, k, n, vs, Ss.Touched(a, t, b, c, k, n, vs, m), m, u, x, e, subs.all(Ss.Touched(a, t, b, c, k, n, vs, m)), g))

# the shader on u, when it means something on m
def run.other(s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers, +u: Mm.Buffers, h: Yes(Maybe.is_some(&2, Me.St, T.Run(s, vs, k, n, m))), v: Ma.View(T.Touched(s, vs, k, n, m), n, m, u)) ->
  Sigma<&2, &2, Me.St, x => {T.Run(s, vs, k, n, u) == Some{x} : Maybe<&2, Me.St>}>:
  match s h v:
    case Sh.Shader{_, +a, +t, +b, +c} h Tuple{_, v}:
      run.other.go(a, t, b, c, vs, k, n, m, u, run.some(Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)), h),
        agree(Ss.Touched(a, t, b, c, k, n, vs, m), n, m, u, v))

def bind.some(-m: Maybe<&2, Me.St>, +x: Me.St, -f: Me.St -> Maybe<&2, Mm.Buffers>, -y: Maybe<&2, Mm.Buffers>, e: {m == Some{x} : Maybe<&2, Me.St>}, h: {f(x) == y : Maybe<&2, Mm.Buffers>}) ->
  {Maybe.bind(&2, Me.St, Mm.Buffers, m, f) == y : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(Maybe<&2, Me.St>, m, Some{x}, e) : {Maybe.bind(&2, Me.St, Mm.Buffers, _, f) == y : Maybe<&2, Mm.Buffers>}
  h

# what the lane n does to u is what it does to m
def ran(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +n: U32, +x: Ln.Lane, +m: Mm.Buffers, +u: Mm.Buffers, +y: Me.St, +em: Clean(m), +eu: Clean(u),
  +e: {T.Run(s, vs, k, n, u) == Some{y} : Maybe<&2, Me.St>}, +g: Or.Goes(r, c, Who(n), T.Touched(s, vs, k, n, m), Alone.gives(T.Run(s, vs, k, n, m), m), x, m),
  +v: Ma.View(T.Touched(s, vs, k, n, m), n, m, u), +some: Yes(Maybe.is_some(&2, Me.St, T.Run(s, vs, k, n, m))), alone: G.Alone(s, vs, k, c, r, n, x, m)) -> {T.St.buffers(y) == Wr.Dos(Or.Log(r, c, x, m), u) : Mm.Buffers}:
  same.end(r, r, c, T.St.buffers(y), Wr.Dos(Or.Log(r, c, x, m), u), x, u,
    (%eu : L.Goes(r, c, T.St.buffers(y), x, _);
      alone(u)(v)(some)(y)((%Equal.sym(Mm.Buffers, Mm.Buffers.settle(u), u, eu) : {T.Run(s, vs, k, n, _) == Some{y} : Maybe<&2, Me.St>}; e))),
    (%eu : L.Goes(r, c, Wr.Dos(Or.Log(r, c, x, m), _), x, u);
      solo(r, c, Who(n), T.Touched(s, vs, k, n, m), Alone.gives(T.Run(s, vs, k, n, m), m), x, m, u, g,
        (%em : Ma.View(T.Touched(s, vs, k, n, m), n, _, _); start(T.Touched(s, vs, k, n, m), n, m)), v)))

def Runs.are(w: Nat, l: Nat, ls: Od.Lanes(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, c: Ln.Code, +r: Nat, m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {T.Runs(w, l, s, vs, k, u) == Some{Wr.Dos(Or.Left(Parts.of(w, l, ls, s, vs, k, r, m), c), u)} : Maybe<&2, Mm.Buffers>}

def runs.go(+p: Nat, +l: Nat, +x: Ln.Lane, +rest: Od.Lanes(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +em: Clean(m), +eu: Clean(u),
  y: Sigma<&2, &2, Me.St, y => {T.Run(s, vs, k, Gr.U(l), u) == Some{y} : Maybe<&2, Me.St>}>,
  +g: Or.Goes(r, c, Who(Gr.U(l)), T.Touched(s, vs, k, Gr.U(l), m), Alone.gives(T.Run(s, vs, k, Gr.U(l), m), m), x, m),
  +v: Ma.View(T.Touched(s, vs, k, Gr.U(l), m), Gr.U(l), m, u), +some: Yes(Maybe.is_some(&2, Me.St, T.Run(s, vs, k, Gr.U(l), m))), alone: G.Alone(s, vs, k, c, r, Gr.U(l), x, m),
  next: Runs.are(p, 1n+l, rest, s, vs, k, c, r, m, Wr.Dos(Or.Log(r, c, x, m), u))) -> Runs.are(1n+p, l, Con{x, rest}, s, vs, k, c, r, m, u):
  match y:
    case (+y, +e):
      +es = Or.Log(r, c, x, m)
      +more = Or.Left(Parts.of(p, 1n+l, rest, s, vs, k, r, m), c)
      bind.some(T.Run(s, vs, k, Gr.U(l), u), y, z => T.Runs(p, 1n+l, s, vs, k, T.St.buffers(z)), Some{Wr.Dos(List.append(&2, Wr.Ev, es, more), u)}, e,
        (%Equal.sym(Mm.Buffers, T.St.buffers(y), Wr.Dos(es, u), ran(s, vs, k, c, r, Gr.U(l), x, m, u, y, em, eu, e, g, v, some, alone)) :
          {T.Runs(p, 1n+l, s, vs, k, _) == Some{Wr.Dos(List.append(&2, Wr.Ev, es, more), u)} : Maybe<&2, Mm.Buffers>};
          Equal.trans(Maybe<&2, Mm.Buffers>, T.Runs(p, 1n+l, s, vs, k, Wr.Dos(es, u)), Some{Wr.Dos(more, Wr.Dos(es, u))}, Some{Wr.Dos(List.append(&2, Wr.Ev, es, more), u)}, next,
            Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffers>, z => Some{z}, Wr.Dos(more, Wr.Dos(es, u)), Wr.Dos(List.append(&2, Wr.Ev, es, more), u),
              Equal.sym(Mm.Buffers, Wr.Dos(List.append(&2, Wr.Ev, es, more), u), Wr.Dos(more, Wr.Dos(es, u)), Or.dos.append(es, more, u))))))

# LAW: the lanes one after the other write what each of them writes from m on
def runs(w: Nat, +l: Nat, ls: Od.Lanes(), +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +em: Clean(m), +eu: Clean(u), h: All.stand(w, l, ls, s, vs, k, c, r, m),
  alone: Alones(w, l, ls, s, vs, k, c, r, m), g: Or.Apart(Touches.of(w, l, s, vs, k, m)), v: Sees(w, l, s, vs, k, m, u)) -> Runs.are(w, l, ls, s, vs, k, c, r, m, u):
  match w ls h alone g v:
    case 0n Nil{} _ _ _ _:
      {==}
    case 0n Con{_, _} _ _ _ _:
      {==}
    case 1n++p Nil{} z _ _ _:
      Empty.absurd(Runs.are(1n+p, l, Nil{}, s, vs, k, c, r, m, u), z)
    case 1n++p Con{+x, +rest} Tuple{(+a, +b), h2} Tuple{one, more} Tuple{+g1, +g2} Tuple{+v1, +v2}:
      +i = Or.log.in(r, c, Who(Gr.U(l)), T.Touched(s, vs, k, Gr.U(l), m), Alone.gives(T.Run(s, vs, k, Gr.U(l), m), m), x, m, b)
      runs.go(p, l, x, rest, s, vs, k, c, r, m, u, em, eu, run.other(s, vs, k, Gr.U(l), m, u, a, v1), b, v1, a, one,
        runs(p, 1n+l, rest, s, vs, k, c, r, m, Wr.Dos(Or.Log(r, c, x, m), u), em, clean.dos(Or.Log(r, c, x, m), u, eu), h2, more, g2,
          sees.dos(p, 1n+l, s, vs, k, m, u, Or.Log(r, c, x, m), T.Touched(s, vs, k, Gr.U(l), m), i, g1, v2, eu)))

def goal(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +w: Nat, +ls: Od.Lanes(), +m: Mm.Buffers, +order: List<&2, Nat>, +em: Clean(m), +h: All.stand(w, 0n, ls, s, vs, k, c, r, m),
  alone: Alones(w, 0n, ls, s, vs, k, c, r, m), +g: Or.Apart(Touches.of(w, 0n, s, vs, k, m))) ->
  Sigma<&2, &1, Mm.Buffers, t => Od.And({T.Runs(w, 0n, s, vs, k, m) == Some{t} : Maybe<&2, Mm.Buffers>}, Od.Done(Nat.mul(w, r), c, t, Ds.Run.on{ls, m}, order))>:
  +ps = Parts.of(w, 0n, ls, s, vs, k, r, m)
  (Wr.Dos(Or.Left(ps, c), m), (runs(w, 0n, ls, s, vs, k, c, r, m, m, em, em, h, alone, g, sees.start(w, 0n, s, vs, k, m, em)),
    (%sum.of(w, 0n, ls, s, vs, k, c, r, m, h) : Od.Done(_, c, Wr.Dos(Or.Left(ps, c), m), Ds.Run.on{ls, m}, order);
      (%lanes.of(w, 0n, ls, s, vs, k, c, r, m, h) : Od.Done(Or.Sum(ps), c, Wr.Dos(Or.Left(ps, c), m), Ds.Run.on{_, m}, order);
        (%em : Od.Done(Or.Sum(ps), c, Wr.Dos(Or.Left(ps, c), _), Ds.Run.on{Or.Lanes(ps), m}, order);
          Or.any_order(ps, c, m, order, helds.of(w, 0n, ls, s, vs, k, c, r, m, em, h),
            (%words.of(w, 0n, ls, s, vs, k, c, r, m, h) : Or.Apart(_); g)))))))

# LAW (M1): lanes of a shader that touch no word of each other, but to read, end in each order, within r steps each, and leave what the lanes one after the other leave.
# m: what is in the buffers before the dispatch. Stands is what no lane does more than its own: Or.Goes says it of each step
def any_order(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +w: Nat, +ls: Od.Lanes(), +m: Mm.Buffers, +order: List<&2, Nat>, +h: All.stand(w, 0n, ls, s, vs, k, c, r, Mm.Buffers.settle(m)),
  alone: Alones(w, 0n, ls, s, vs, k, c, r, Mm.Buffers.settle(m)), +g: Or.Apart(Touches.of(w, 0n, s, vs, k, Mm.Buffers.settle(m)))) -> G.Goal(s, vs, k, c, r, w, ls, m, order):
  goal(s, vs, k, c, r, w, ls, Mm.Buffers.settle(m), order, Se.twice(m), h, alone, g)
