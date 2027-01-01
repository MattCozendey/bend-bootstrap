# The last code of a lane whose work has no result
# ================================================
#
# Group.end of ../group.bend takes the entries away when the work of a lane failed (Dropped): then it is the same as the code without that test (Short), whatever Fc was. So what that code reads is in the words that the lane may read (read.short).

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Ma
import ../group.bend as G
import ./first_known.bend as Fk
import ./known.bend as Kn
import ./known_mine.bend as Km
import ./lane_union.bend as Lu
import ./together.bend as T
import ./turn_walks.bend as Tw
import ./turn_zones.bend as Tz

def Us() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Arm(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case _:
      Ma.End()

def Next(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, _, d}:
      d
    case _:
      Ma.End()

# whether the lane takes its entries away
def Drops() -> Sh.Exp:
  Ma.And(G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0)))

def All() -> Sh.Code:
  G.Group.slice(G.Group.end())

def First() -> Sh.Code:
  G.Group.slice(G.Wrong())

def Gone() -> Sh.Code:
  Arm(Arm(Next(All())))

def Last() -> Sh.Code:
  Next(Next(All()))

def all.is() -> {All() == G.Seq(First(), G.Seq(G.When(Drops(), Gone()), Last())) : Sh.Code}:
  {==}

def Short() -> Sh.Code:
  G.Seq(First(), G.Seq(Gone(), Last()))

def Test() -> Sh.Exp:
  Ma.Lt(Sh.Exp.lane{}, G.Width())

def read.short(b: Bool) -> Tw.Reads.any(G.When(Test(), Short()), Tw.Vars(b, Tz.No(), Tz.No()), Tz.Side(Nil{}, Nil{}), Tw.Look()):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Two codes that do the same
# --------------------------

def Run(+c: Sh.Code, +vs: Us(), +v: Mm.Buffers) -> End():
  Me.Code.run(c, 0, 0, 0, vs, v)

def Of(+c: Sh.Code, +vs: Us(), +v: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, 0, 0, 0, vs, v)

def Like(+c: Sh.Code, +d: Sh.Code, +vs: Us(), +v: Mm.Buffers) -> Data:
  K.P2({Run(c, vs, v) == Run(d, vs, v) : End()}, {Of(c, vs, v) == Of(d, vs, v) : T.Touches()})

def thens(m: End(), +r: Sh.Code) -> {Me.St.then(Me.St.then(m, ws => cs => Some{Me.St{ws, cs}}), ws => cs => Run(r, ws, cs)) == Me.St.then(m, ws => cs => Run(r, ws, cs)) : End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{ws, cs}}:
      {==}

def after(m: End(), +r: Sh.Code) -> {T.After(Me.St.then(m, ws => cs => Some{Me.St{ws, cs}}), ws => cs => Of(r, ws, cs)) == T.After(m, ws => cs => Of(r, ws, cs)) : T.Touches()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{ws, cs}}:
      {==}

def none(m: End()) -> {T.After(m, ws => cs => Nil{}) == Nil{} : T.Touches()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{ws, cs}}:
      {==}

def all(ts: T.Touches()) -> {T.Both(ts, Nil{}) == ts : T.Touches()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      Equal.cong(T.Touches(), T.Touches(), z => Con{t, z}, T.Both(rest, Nil{}), rest, all(rest))

# the test q says yes
def yes.run(+q: Sh.Exp, +d: Sh.Code, +r: Sh.Code, +vs: Us(), +v: Mm.Buffers, +a: U32, +e: {Me.Exp.eval(q, 0, vs, v) == Some{a} : Maybe<&2, U32>}, +ne: {U32.is_ne(a, 0) == True{} : Bool}) -> {Run(G.Seq(G.When(q, d), r), vs, v) == Run(G.Seq(d, r), vs, v) : End()}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(q, 0, vs, v), Some{a}, e) : {Me.St.then(Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Run(d, vs, v), Some{Me.St{vs, v}}), ws => cs => Some{Me.St{ws, cs}})), ws => cs => Run(r, ws, cs)) == Run(G.Seq(d, r), vs, v) : End()}
  %Equal.sym(Bool, U32.is_ne(a, 0), True{}, ne) : {Me.St.then(Me.St.then(Bool.pick(End(), _, Run(d, vs, v), Some{Me.St{vs, v}}), ws => cs => Some{Me.St{ws, cs}}), ws => cs => Run(r, ws, cs)) == Run(G.Seq(d, r), vs, v) : End()}
  thens(Run(d, vs, v), r)

def yes.touches(+q: Sh.Exp, +d: Sh.Code, +r: Sh.Code, +vs: Us(), +v: Mm.Buffers, +a: U32, +e: {Me.Exp.eval(q, 0, vs, v) == Some{a} : Maybe<&2, U32>}, +ne: {U32.is_ne(a, 0) == True{} : Bool}, +t: {T.Exp.touches(q, 0, vs, v) == Nil{} : T.Touches()}) -> {Of(G.Seq(G.When(q, d), r), vs, v) == Of(G.Seq(d, r), vs, v) : T.Touches()}:
  %Equal.sym(T.Touches(), T.Exp.touches(q, 0, vs, v), Nil{}, t) : {T.Both(T.Both(_, T.Next(Me.Exp.eval(q, 0, vs, v), x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(d, vs, v), Nil{}), T.After(Bool.pick(End(), U32.is_ne(x, 0), Run(d, vs, v), Some{Me.St{vs, v}}), ws => cs => Nil{})))),
      T.After(Maybe.bind(&2, U32, Me.St, Me.Exp.eval(q, 0, vs, v), x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Run(d, vs, v), Some{Me.St{vs, v}}), ws => cs => Some{Me.St{ws, cs}})), ws => cs => Of(r, ws, cs))) == Of(G.Seq(d, r), vs, v) : T.Touches()}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(q, 0, vs, v), Some{a}, e) : {T.Both(T.Next(_, x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(d, vs, v), Nil{}), T.After(Bool.pick(End(), U32.is_ne(x, 0), Run(d, vs, v), Some{Me.St{vs, v}}), ws => cs => Nil{}))),
      T.After(Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Run(d, vs, v), Some{Me.St{vs, v}}), ws => cs => Some{Me.St{ws, cs}})), ws => cs => Of(r, ws, cs))) == Of(G.Seq(d, r), vs, v) : T.Touches()}
  %Equal.sym(Bool, U32.is_ne(a, 0), True{}, ne) : {T.Both(T.Both(Bool.pick(T.Touches(), _, Of(d, vs, v), Nil{}), T.After(Bool.pick(End(), _, Run(d, vs, v), Some{Me.St{vs, v}}), ws => cs => Nil{})),
      T.After(Me.St.then(Bool.pick(End(), _, Run(d, vs, v), Some{Me.St{vs, v}}), ws => cs => Some{Me.St{ws, cs}}), ws => cs => Of(r, ws, cs))) == Of(G.Seq(d, r), vs, v) : T.Touches()}
  %Equal.sym(T.Touches(), T.After(Run(d, vs, v), ws => cs => Nil{}), Nil{}, none(Run(d, vs, v))) : {T.Both(T.Both(Of(d, vs, v), _), T.After(Me.St.then(Run(d, vs, v), ws => cs => Some{Me.St{ws, cs}}), ws => cs => Of(r, ws, cs))) == Of(G.Seq(d, r), vs, v) : T.Touches()}
  %Equal.sym(T.Touches(), T.Both(Of(d, vs, v), Nil{}), Of(d, vs, v), all(Of(d, vs, v))) : {T.Both(_, T.After(Me.St.then(Run(d, vs, v), ws => cs => Some{Me.St{ws, cs}}), ws => cs => Of(r, ws, cs))) == Of(G.Seq(d, r), vs, v) : T.Touches()}
  Equal.cong(T.Touches(), T.Touches(), z => T.Both(Of(d, vs, v), z), T.After(Me.St.then(Run(d, vs, v), ws => cs => Some{Me.St{ws, cs}}), ws => cs => Of(r, ws, cs)), T.After(Run(d, vs, v), ws => cs => Of(r, ws, cs)), after(Run(d, vs, v), r))

# behind the same code
def behind(+w: Sh.Code, +c: Sh.Code, +d: Sh.Code, +vs: Us(), +v: Mm.Buffers, +us: Us(), +u: Mm.Buffers, +e: {Run(w, vs, v) == Some{Me.St{us, u}} : End()}, h: Like(c, d, us, u)) -> Like(G.Seq(w, c), G.Seq(w, d), vs, v):
  match h:
    case Tuple{+a, +b}:
      ((%Equal.sym(End(), Run(w, vs, v), Some{Me.St{us, u}}, e) : {Me.St.then(_, ws => cs => Run(c, ws, cs)) == Me.St.then(_, ws => cs => Run(d, ws, cs)) : End()}; a),
        (%Equal.sym(End(), Run(w, vs, v), Some{Me.St{us, u}}, e) : {T.Both(Of(w, vs, v), T.After(_, ws => cs => Of(c, ws, cs))) == T.Both(Of(w, vs, v), T.After(_, ws => cs => Of(d, ws, cs))) : T.Touches()};
          Equal.cong(T.Touches(), T.Touches(), z => T.Both(Of(w, vs, v), z), Of(c, us, u), Of(d, us, u), b)))

# behind the same test
def tested(+q: Sh.Exp, +c: Sh.Code, +d: Sh.Code, +vs: Us(), +v: Mm.Buffers, h: Like(c, d, vs, v)) -> Like(G.When(q, c), G.When(q, d), vs, v):
  match h:
    case Tuple{+a, +b}:
      ((%a : {Run(G.When(q, c), vs, v) == Maybe.bind(&2, U32, Me.St, Me.Exp.eval(q, 0, vs, v), x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), _, Some{Me.St{vs, v}}), ws => cs => Some{Me.St{ws, cs}})) : End()}; {==}),
        (%a : {Of(G.When(q, c), vs, v) == T.Both(T.Exp.touches(q, 0, vs, v), T.Next(Me.Exp.eval(q, 0, vs, v), x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(d, vs, v), Nil{}), T.After(Bool.pick(End(), U32.is_ne(x, 0), _, Some{Me.St{vs, v}}), ws => cs => Nil{})))) : T.Touches()};
          %b : {Of(G.When(q, c), vs, v) == T.Both(T.Exp.touches(q, 0, vs, v), T.Next(Me.Exp.eval(q, 0, vs, v), x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), _, Nil{}), T.After(Bool.pick(End(), U32.is_ne(x, 0), Run(c, vs, v), Some{Me.St{vs, v}}), ws => cs => Nil{})))) : T.Touches()};
          {==}))

# THE WORK OF THE LANE FAILED, or the program has an error, and the lane is not at its place: the last code takes its entries away
def Dropped(+vs: Us(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Us(), us => Sigma<&2, &2, Mm.Buffers, u => Sigma<&2, &2, U32, a => K.P2({Run(First(), vs, v) == Some{Me.St{us, u}} : End()}, K.P2({Me.Exp.eval(Drops(), 0, us, u) == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool}))>>>

# LEMMA
def dropped(+vs: Us(), +v: Mm.Buffers, h: Dropped(vs, v)) -> Like(Lu.End(), G.When(Test(), Short()), vs, v):
  match h:
    case Tuple{+us, Tuple{+u, Tuple{+a, Tuple{+r, Tuple{+e, +ne}}}}}:
      tested(Test(), All(), Short(), vs, v, behind(First(), G.Seq(G.When(Drops(), Gone()), Last()), G.Seq(Gone(), Last()), vs, v, us, u, r, (yes.run(Drops(), Gone(), Last(), us, u, a, e, ne), yes.touches(Drops(), Gone(), Last(), us, u, a, e, ne, {==}))))
