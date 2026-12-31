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
import ./park_look_text.bend as X

# Park.look is a computation, up to its question
# ================================================

def There() -> Sh.Exp:
  G.Rec(G.M(G.K(G.At.wait())), Ma.Add(G.K(2), G.V(G.Bank())))

def Test() -> Sh.Exp:
  Ma.Join(There(), G.V(G.T()))

def Goes.back() -> Sh.Code:
  G.Hold(G.K(G.At.solo()), Ma.And(Ma.Eq(There(), G.K(0)), Ma.Ne(G.V(G.T()), G.K(0))), Ma.Let(G.Stage(), G.K(11), Ma.Let(G.CH(), G.K(0), Ma.Let(Ma.Run(), G.K(1), Ma.End()))))

def Mid(+b: Bool, +x: U32, +t: U32, +idle: U32, +solo: U32, +parked: U32, +q: Bool) -> R.State:
  R.State{X.Sets(q, t), X.Words(b, x, idle, Bool.pick(U32, q, X.Alone(x, t), solo), parked)}

def arm(q: Bool, b: Bool, +s: U32, +links: Nat, +rec: Nat, +x: U32, +wish: U32, +t: U32, +idle: U32, +solo: U32, +parked: U32) -> {R.Go(Bool.pick(Sh.Code, q, Goes.back(), Ma.End()), [V.Fact{G.T(), A.Num{t}}], X.Facts(s, b, wish), X.Words(b, x, idle, solo, parked), X.Areas(links, rec)) == Some{Mid(b, x, t, idle, solo, parked, q)} : Maybe<&2, R.State>}:
  match q b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def test(b: Bool, +s: U32, +links: Nat, +rec: Nat, +x: U32, +wish: U32, +t: U32, +idle: U32, +solo: U32, +parked: U32) -> {V.Sx(Test(), [V.Fact{G.T(), A.Num{t}}], X.Facts(s, b, wish), X.Words(b, x, idle, solo, parked), X.Areas(links, rec)) == Some{A.Num{U32.or(x, t)}} : Maybe<&2, A.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def goes(+b: Bool, +s: U32, +links: Nat, +rec: Nat, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32) -> {R.Go(G.Park.look(), Nil{}, X.Facts(s, b, wish), X.Words(b, x, idle, solo, parked), X.Areas(links, rec)) == Some{X.After(b, x, wish, U32.add(idle, 1), solo, parked)} : Maybe<&2, R.State>}:
  +m = U32.add(idle, 1)
  +t = X.Tired(wish, m)
  +q = X.Is.back(x, t)
  +z = Mid(b, x, t, m, solo, parked, q)
  T.go.if(q, Test(), Goes.back(), Ma.End(), Ma.End(), [V.Fact{G.T(), A.Num{t}}], X.Facts(s, b, wish), X.Words(b, x, m, solo, parked), X.Areas(links, rec), A.Num{U32.or(x, t)}, z, z, test(b, s, links, rec, x, wish, t, m, solo, parked), {==}, arm(q, b, s, links, rec, x, wish, t, m, solo, parked), {==})

def proven() -> X.Looks():
  +vs => +bs => +links => +rec => +s => +n => +b => +x => +wish => +idle => +solo => +parked => +i => +j => +fi => +r => +ha => +al => +mi =>
    R.go(G.Park.look(), n, Nil{}, vs, X.Facts(s, b, wish), X.Words(b, x, idle, solo, parked), bs, X.After(b, x, wish, U32.add(idle, 1), solo, parked), X.Areas(links, rec), s, i, j, r, fi, (ha, ({==}, (V.known(X.Facts(s, b, wish), vs, G.Base(), A.Num{s}, X.Areas(links, rec), ha, {==}), al))), mi, goes(b, s, links, rec, x, wish, idle, solo, parked))
