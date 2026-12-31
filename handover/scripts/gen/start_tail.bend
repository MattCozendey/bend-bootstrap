# All of it
# ---------

# between two steps
def base(+f: R.Fix) -> St.Mid:
  St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}

def spots.over(over: Bool, +l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +row: I.Row, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, Some{row}}}, y))) -> W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, w), I.Due{None{}, Some{row}}}, y)):
  match over:
    case True{}:
      To.to_over(l, d, g, w, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, I.Due{None{}, Some{row}}, old)
    case False{}:
      old

def aside.hush(+l: L.Link, +m: L.Link, +w: L.Who, e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}) -> {R.aside(Tc.calm(m), w) == R.aside(Tc.calm(l), w) : Tc.Calm}:
  %hush.aside(m, w) : {_ == R.aside(Tc.calm(l), w) : Tc.Calm}
  %hush.aside(l, w) : {of.hush(Rn.hush(m), w) == _ : Tc.Calm}
  Equal.cong(Rn.Hush, Tc.Calm, z => of.hush(z, w), Rn.hush(m), Rn.hush(l), e)

def side.gone(l: L.Link, -ns: L.Us(), w: L.Who) -> {L.Link.side(L.Link.gone_too(l, ns), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def side.set(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.side(L.Link.set(l, w, s), w) == s : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def started.side(+l: L.Link, +w: L.Who) -> {L.Link.side(started(l, w), w) == L.Side.unheard(L.Link.side(l, w)) : L.Side}:
  Equal.trans(L.Side, L.Link.side(started(l, w), w), L.Link.side(Un.unheard.s1(l, w), w), L.Side.unheard(L.Link.side(l, w)), side.gone(Un.unheard.s1(l, w), I.user.body(L.Side.user(L.Link.side(l, w))), w), side.set(l, w, L.Side.unheard(L.Link.side(l, w))))

def idle.unheard(s: L.Side) -> {L.Side.is_idle(L.Side.unheard(s)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}

def awake(+l: L.Link, +w: L.Who, h: R.Awake(l, w)) -> R.Awake(started(l, w), w):
  %Equal.sym(L.Side, L.Link.side(started(l, w), w), L.Side.unheard(L.Link.side(l, w)), started.side(l, w)) : {L.Side.is_idle(_) == True{} : Bool}
  %Equal.sym(Bool, L.Side.is_idle(L.Side.unheard(L.Link.side(l, w))), L.Side.is_idle(L.Link.side(l, w)), idle.unheard(L.Link.side(l, w))) : {_ == True{} : Bool}
  h

def quiet.hush(+l: L.Link, +m: L.Link, +w: L.Who, +e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}) -> R.Quiet(l, m, w):
  Tuple{aside.hush(l, m, w, e), R.older.calls(l, m, Rn.calls.eq(l, m, e))}

def shapes.bones(+l: L.Link, +w: L.Who) -> {Tc.bones(L.Link.shapes(started(l, w))) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}:
  Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(started(l, w)), L.Link.shapes(l), Equal.trans(L.Dict(L.Shape), L.Link.shapes(started(l, w)), L.Link.shapes(Un.unheard.s1(l, w)), L.Link.shapes(l),
    gone.shapes(Un.unheard.s1(l, w), I.user.body(L.Side.user(L.Link.side(l, w)))), At.set.shapes(l, w, L.Side.unheard(L.Link.side(l, w)))))

# LAW: the link when the row begins
def keeps(+f: R.Fix, +l: L.Link, +over: Bool, +fl: St.Fine(l, base(f), Nil{}, 0n, 0n), hb: Bl.Blocks(l, R.mean(f)), ha: R.Awake(l, R.Fix.w(f)), hu: Said(l, R.Fix.w(f)), +e0: {R.Fix.l0(f) == l : L.Link}) -> R.Keeps(f, started(l, R.Fix.w(f)), over, row0(l, R.Fix.w(f))):
  +w = {R.Fix.w(f) : L.Who}
  +d = {R.Fix.d(f) : I.Items()}
  +m1 = {Un.unheard.s1(l, w) : L.Link}
  +m = {started(l, w) : L.Link}
  +e = {gone.hush(m1, I.user.body(L.Side.user(L.Link.side(l, w)))) : {Rn.hush(m) == Rn.hush(m1) : Rn.Hush}}
  Tuple{Tuple{spots.over(over, m, w, d, R.Fix.g(f), row0(l, w), spots.gone(m1, I.user.body(L.Side.user(L.Link.side(l, w))), d, R.Fix.g(f), row0(l, w), None{}, spots(l, w, d, R.Fix.g(f), Fr.fine.spots(l, base(f), Nil{}, 0n, 0n, fl)))),
      rest(l, w, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, hu, Fr.fine.rest(l, base(f), Nil{}, 0n, 0n, fl))},
    (%Equal.sym(L.Link, R.Fix.l0(f), l, e0) : K.P2(Ta.Others(d, _, m, w), K.P2(Bl.Blocks(m, R.mean(f)), K.P2(R.Quiet(_, m, w), R.Awake(m, w))));
      Tuple{Ts.others.then(d, l, m1, m, w, Ts.others.set(d, l, w, L.Side.unheard(L.Link.side(l, w))), Ts.others.hush(d, m1, m, w, e)), Tuple{Bl.fewer(l, m, R.mean(f), R.fewer.bones(l, m, shapes.bones(l, w)), hb),
        Tuple{R.quiet.then(l, m1, m, w, R.quiet.set(l, w, L.Side.unheard(L.Link.side(l, w))), quiet.hush(m1, m, w, e)), awake(l, w, ha)}}})}

# Only main hears the user
# ------------------------

def user.none(m: Maybe<&2, Ro.Say<L.Body>>, b: Bool, h: So(Tt.so(Maybe.is_some(&2, Ro.Say<L.Body>, m) || b, False{}))) -> {m == None{} : Maybe<&2, Ro.Say<L.Body>>}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      K.ff({Some{x} == None{} : Maybe<&2, Ro.Say<L.Body>>}, h)

def and.no(a: Bool) -> {a && False{} == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def heard.main(+l: L.Link, w: L.Who, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y))) -> Said(l, w):
  match w:
    case L.Who.one{}:
      Unit{}
    case L.Who.two{}:
      user.none(L.Side.user(L.Link.side(l, L.Who.two{})), I.s.waits_user(l, L.Who.two{}) && Bool.not(I.s.runs(l, L.Who.two{})), (%and.no(L.Link.main(l)) : So(Tt.so(I.s.word(l, L.Who.two{}) || (I.s.waits_user(l, L.Who.two{}) && Bool.not(I.s.runs(l, L.Who.two{}))), _)); Ge.word(l, d, g, x, old, L.Who.two{}, 0, 0, 0)))
    case L.Who.out{}:
      user.none(L.Side.user(L.Link.side(l, L.Who.out{})), I.s.waits_user(l, L.Who.out{}) && Bool.not(I.s.runs(l, L.Who.out{})), (%and.no(L.Link.main(l)) : So(Tt.so(I.s.word(l, L.Who.out{}) || (I.s.waits_user(l, L.Who.out{}) && Bool.not(I.s.runs(l, L.Who.out{}))), _)); Ge.word(l, d, g, x, old, L.Who.out{}, 0, 0, 0)))
