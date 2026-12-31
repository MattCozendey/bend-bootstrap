import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./still.bend as St
import ./question_no.bend as Qn
import ./work_over_text.bend as X

# The last part of Work.start is a computation, up to its questions
# ===================================================================

def There() -> Sh.Exp:
  G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(9), G.V(G.Bank())))

def Gone() -> Sh.Code:
  G.Hold(G.K(17), G.K(5), Ma.Let(G.Fail(), G.K(1), Ma.End()))

def split() -> {X.Part() == T.Then(X.Runs(), G.When(X.Test(), G.Park.look())) : Sh.Code}:
  {==}

def Mid(over: Bool) -> V.Facts():
  match over:
    case True{}:
      [V.Fact{G.Fail(), A.Num{1}}]
    case False{}:
      Nil{}

def there(b: Bool, +s: U32, +links: Nat, +rec: Nat, +x: U32, +aside: U32, +fail: U32, +wish: U32) -> {V.Sx(There(), Nil{}, X.Facts(s, b, aside, fail, wish), X.Words(b, x, 1), X.Areas(links, rec)) == Some{A.Num{x}} : Maybe<&2, A.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def arm(q: Bool, +b: Bool, +s: U32, +links: Nat, +rec: Nat, +x: U32, +aside: U32, +fail: U32, +wish: U32) -> {R.Go(Bool.pick(Sh.Code, q, Gone(), Ma.End()), Nil{}, X.Facts(s, b, aside, fail, wish), X.Words(b, x, 1), X.Areas(links, rec)) == Some{R.State{Mid(q), X.Words(b, x, Bool.pick(U32, q, 5, 1))}} : Maybe<&2, R.State>}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def rest(q: Bool, +b: Bool, +s: U32, +links: Nat, +rec: Nat, +x: U32, +aside: U32, +fail: U32, +wish: U32) -> {R.Go(Ma.Let(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), Ma.End()), Mid(q), X.Facts(s, b, aside, fail, wish), X.Words(b, x, Bool.pick(U32, q, 5, 1)), X.Areas(links, rec)) == Some{X.After(b, x, q)} : Maybe<&2, R.State>}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def test(q: Bool, +b: Bool, +s: U32, +links: Nat, +rec: Nat, +x: U32, +aside: U32, +fail: U32, +wish: U32) -> {V.Sx(X.Test(), X.Sets(q), X.Facts(s, b, aside, fail, wish), X.Words(b, x, Bool.pick(U32, q, 5, 1)), X.Areas(links, rec)) == Some{A.Num{X.Look.after(q, aside, fail, wish)}} : Maybe<&2, A.Val>}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def goes(+b: Bool, +s: U32, +links: Nat, +rec: Nat, +x: U32, +aside: U32, +fail: U32, +wish: U32) -> {R.Go(X.Runs(), Nil{}, X.Facts(s, b, aside, fail, wish), X.Words(b, x, 1), X.Areas(links, rec)) == Some{X.After(b, x, U32.is_ne(x, 0))} : Maybe<&2, R.State>}:
  +q = U32.is_ne(x, 0)
  +fs = X.Facts(s, b, aside, fail, wish)
  +ps = X.Words(b, x, 1)
  +rs = X.Areas(links, rec)
  +m = {R.State{Mid(q), X.Words(b, x, Bool.pick(U32, q, 5, 1))} : R.State}
  +in = {T.go.if(q, There(), Gone(), Ma.End(), Ma.End(), Nil{}, fs, ps, rs, A.Num{x}, m, m, there(b, s, links, rec, x, aside, fail, wish), {==}, arm(q, b, s, links, rec, x, aside, fail, wish), {==}) : {R.Go(G.When(There(), Gone()), Nil{}, fs, ps, rs) == Some{m} : Maybe<&2, R.State>}}
  +ov = {T.go.if(True{}, Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(There(), Gone()), Ma.End(), Ma.End(), Nil{}, fs, ps, rs, A.Num{1}, m, m, {==}, {==}, in, {==}) : {R.Go(X.Over(), Nil{}, fs, ps, rs) == Some{m} : Maybe<&2, R.State>}}
  T.go.if(True{}, G.K(1), X.Over(), Ma.End(), Ma.Let(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), Ma.End()), Nil{}, fs, ps, rs, A.Num{1}, m, X.After(b, x, q), {==}, {==}, ov, rest(q, b, s, links, rec, x, aside, fail, wish))

# up to the last question. The memory cs is the same one for each word i, j
def runs(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +x: U32, +aside: U32, +fail: U32, +wish: U32, +i: U32, +j: U32, +fi: A.Areas.fine(X.Areas(links, rec)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X.Facts(s, b, aside, fail, wish), X.Areas(links, rec)), vs), +al: V.All(X.Words(b, x, 1), X.Areas(links, rec), s, bs), +mi: R.Miss(X.Words(b, x, 1), X.Areas(links, rec), s, i, j)) ->
    R.Ends(R.Run(X.Runs(), n, Nil{}, vs, bs, X.Areas(links, rec)), X.After(b, x, U32.is_ne(x, 0)), vs, X.Facts(s, b, aside, fail, wish), bs, X.Areas(links, rec), s, i, j):
  +fs = X.Facts(s, b, aside, fail, wish)
  +ps = X.Words(b, x, 1)
  +rs = X.Areas(links, rec)
  R.go(X.Runs(), n, Nil{}, vs, fs, ps, bs, X.After(b, x, U32.is_ne(x, 0)), rs, s, i, j, r, fi, (ha, ({==}, (V.known(fs, vs, G.Base(), A.Num{s}, rs, ha, {==}), al))), mi, goes(b, s, links, rec, x, aside, fail, wish))

# the last question
def next(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +x: U32, +aside: U32, +fail: U32, +wish: U32, +fi: A.Areas.fine(X.Areas(links, rec)), +r: L.Room(vs), +e: {R.Run(X.Runs(), n, Nil{}, vs, bs, X.Areas(links, rec)) == Some{Me.St{L.Puts(V.Un(X.Sets(U32.is_ne(x, 0)), X.Areas(links, rec)), vs), cs}} : Maybe<&2, Me.St>},
    +su: R.Sure(X.Sets(U32.is_ne(x, 0)), vs, X.Facts(s, b, aside, fail, wish), X.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), cs, X.Areas(links, rec), s)) ->
      {Me.Code.run(G.Group.slice(X.Part()), n, 0, 0, vs, bs) == T.Code(X.Next(X.Look.after(U32.is_ne(x, 0), aside, fail, wish)), n, L.Puts(V.Un(X.Sets(U32.is_ne(x, 0)), X.Areas(links, rec)), vs), cs) : Maybe<&2, Me.St>}:
  +q = U32.is_ne(x, 0)
  +rs = X.Areas(links, rec)
  +us = X.Sets(q)
  +ws = L.Puts(V.Un(us, rs), vs)
  +d = G.When(X.Test(), G.Park.look())
  +m = R.Run(X.Runs(), n, Nil{}, vs, bs, rs)
  +end = T.Code(X.Next(X.Look.after(q, aside, fail, wish)), n, ws, cs)
  Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(X.Runs(), d), n, vs, bs), T.Goes(m, d, n), end, T.then(X.Runs(), d, n, vs, bs, {==}),
    (%Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, cs}}, e) : {T.Goes(_, d, n) == end : Maybe<&2, Me.St>};
      T.ask(X.Test(), G.Park.look(), Ma.End(), n, us, vs, X.Facts(s, b, aside, fail, wish), X.Words(b, x, Bool.pick(U32, q, 5, 1)), cs, rs, s, A.Num{X.Look.after(q, aside, fail, wish)}, r, fi, su, test(q, b, s, links, rec, x, aside, fail, wish))))

def works() -> X.Works():
  +vs => +bs => +links => +rec => +s => +n => +b => +x => +aside => +fail => +wish => +i => +j => +fi => +r => +ha => +al => +mi =>
    +q = U32.is_ne(x, 0)
    +fs = X.Facts(s, b, aside, fail, wish)
    +rs = X.Areas(links, rec)
    T.after(X.After(b, x, q), X.Runs(), X.Test(), G.Park.look(), Ma.End(), n, Nil{}, vs, fs, bs, rs, s, i, j, A.Num{X.Look.after(q, aside, fail, wish)}, r, fi, {==}, test(q, b, s, links, rec, x, aside, fail, wish), runs(vs, bs, links, rec, s, n, b, x, aside, fail, wish, i, j, fi, r, ha, al, mi))

# Without work
# ------------

def idles() -> X.Idles():
  +vs => +bs => +links => +s => +n => +b => +does => +aside => +fail => +wish => +no => +fi => +r => +ha => +al =>
    +fs = X.Facts(s, b, aside, fail, wish)
    +ps = X.Few(does)
    +rs = X.Areas.few(links)
    +c = Ma.Eq(G.M(G.K(17)), G.K(1))
    +d = Ma.Let(Ma.Run(), c, G.When(X.Test(), G.Park.look()))
    +us = {[V.Fact{Ma.Run(), A.Num{0}}] : V.Facts()}
    +hb = V.known(fs, vs, G.Base(), A.Num{s}, rs, ha, {==})
    +su = {(ha, ({==}, (hb, al))) : R.Sure(Nil{}, vs, fs, ps, bs, rs, s)}
    +t = {A.Num{Me.Bit(U32.is_eq(does, 1))} : A.Val}
    +hq = {(%Equal.sym(Bool, U32.is_eq(does, 1), False{}, no) : {U32.is_ne(Me.Bit(_), 0) == False{} : Bool}; {==}) : {U32.is_ne(Me.Bit(U32.is_eq(does, 1)), 0) == False{} : Bool}}
    Equal.trans(Maybe<&2, Me.St>, R.Run(X.Part(), n, Nil{}, vs, bs, rs), R.Run(d, n, Nil{}, vs, bs, rs), T.Code(X.Next(X.Look(aside, fail, 0, wish)), n, Me.With(U32, vs, Ma.Run(), 0, 0), bs), Qn.step(c, G.When(There(), Gone()), d, n, Nil{}, vs, fs, ps, bs, rs, s, t, r, fi, su, {==}, hq),
      Equal.trans(Maybe<&2, Me.St>, R.Run(d, n, Nil{}, vs, bs, rs), R.Run(G.When(X.Test(), G.Park.look()), n, us, vs, bs, rs), T.Code(X.Next(X.Look(aside, fail, 0, wish)), n, Me.With(U32, vs, Ma.Run(), 0, 0), bs),
        St.set.by(Ma.Run(), c, G.When(X.Test(), G.Park.look()), n, Nil{}, vs, bs, rs, A.Num{0}, (%no : {R.Num(c, n, Nil{}, vs, bs, rs) == Some{Me.Bit(_)} : Maybe<&2, U32>}; R.value(c, n, Nil{}, vs, fs, ps, bs, rs, s, t, r, fi, su, {==}))),
        T.ask(X.Test(), G.Park.look(), Ma.End(), n, us, vs, fs, ps, bs, rs, s, A.Num{X.Look(aside, fail, 0, wish)}, r, fi, (ha, ({==}, (hb, al))), {==})))
