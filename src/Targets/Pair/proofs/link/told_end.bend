# A call of a helper ends
# =======================
#
# The helper w gives the value of the call c, or says that it has none. With the call ends all that w offered for it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./over.bend as Ov
import ./ended.bend as En
import ./sees.bend as Se0
import ./needs.bend as Nd
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./rows.bend as R
import ./line.bend as Ln
import ./row_shut.bend as Rh
import ./row_cancel.bend as Rc
import ./told_sees.bend as Se
import ./told_over.bend as To
import ./told_state.bend as S
import ./told_word.bend as Wo

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The new value
# -------------

def lift.calls(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {L.Link.calls(L.Link.use.of(m, l, n)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match m l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def answered.calls(+l: L.Link, +c: U32, +x: L.Call, +n: U32) -> {L.Link.calls(L.Link.answer.if(True{}, l, c, x, L.Answer.value{n})) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, L.Call.with_answer(x, L.Answer.value{n})) : L.Dict(L.Call)}:
  +p = {L.Link.put(l, c, L.Call.with_answer(x, L.Answer.value{n})) : L.Link}
  +u = {L.Link.use(p, n) : L.Link}
  +m = {L.Link.far(u, L.Call.from(x), c) : L.Link}
  +f = {L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c) : Bool}
  Equal.trans(L.Dict(L.Call), L.Link.calls(L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c)), L.Link.calls(p), Tr.Tree.add(~L.Call, L.Link.calls(l), c, L.Call.with_answer(x, L.Answer.value{n})),
    Equal.trans(L.Dict(L.Call), L.Link.calls(L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c)), L.Link.calls(u), L.Link.calls(p),
    Equal.trans(L.Dict(L.Call), L.Link.calls(L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c)), L.Link.calls(m), L.Link.calls(u), At.push.calls(m, L.Call.from(x), f, L.What.answer{}, c), At.set.calls(u, L.Call.from(x), L.Side.with_near(L.Link.side(u, L.Call.from(x)), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(u, L.Call.from(x))), c)))),
    lift.calls(I.shape(p, n), p, n)),
    At.put.calls(l, c, L.Call.with_answer(x, L.Answer.value{n})))

def Opn.node(o: Tc.Opn) -> U32:
  match o:
    case Tc.Opn{n, _, _, _, _}:
      n

def value.set(+k: L.Link, +c: U32, +nd: U32, +v: L.Who, +t: U32, +u: Maybe<&2, U32>, +r: Maybe<&2, U32>, +rs: L.Runs, +ps: L.Marks(), +ay: L.Marks(), +node: U32, +n: U32, +e: {nd == node : U32}) -> Tc.Few(Tc.Val, Tc.val(L.Link.answer.if(True{}, k, c, L.Call{nd, v, t, u, r, True{}, rs, L.Answer.none{}, ps, ay}, L.Answer.value{n}), c), Some{Tc.Val{node, n}}):
  +x = {L.Call{nd, v, t, u, r, True{}, rs, L.Answer.none{}, ps, ay} : L.Call}
  +z = {L.Call{nd, v, t, u, r, True{}, rs, L.Answer.value{n}, ps, ay} : L.Call}
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.answer.if(True{}, k, c, x, L.Answer.value{n})), Tr.Tree.add(~L.Call, L.Link.calls(k), c, z), answered.calls(k, c, x, n)) : Tc.Few(Tc.Val, I.by(L.Call, Tc.Val, Tr.Tree.get(~L.Call, _, c), Tc.Call.val), Some{Tc.Val{node, n}})
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(k), c, z), c), Some{z}, Tp.get.same(~L.Call, L.Link.calls(k), c, z)) : Tc.Few(Tc.Val, I.by(L.Call, Tc.Val, _, Tc.Call.val), Some{Tc.Val{node, n}})
  %e : {Some{Tc.Val{_, n}} == Some{Tc.Val{nd, n}} : Maybe<&2, Tc.Val>}
  {==}

def none.few(-A: Data, m: Maybe<&2, A>, -a: Maybe<&2, A>, h: Tc.Few(A, m, None{})) -> Tc.Few(A, m, a):
  match m:
    case Some{x}:
      K.none.some(A, {a == Some{x} : Maybe<&2, A>}, x, h)
    case None{}:
      Unit{}

# o: the call before
def value.at(m: Maybe<&2, L.Call>, +k: L.Link, +c: U32, +o: Tc.Opn, +n: U32, +hm: {I.call(k, c) == m : Maybe<&2, L.Call>}, ho: Tc.Few(Tc.Opn, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), Some{o}), hv: Tc.Few(Tc.Val, I.by(L.Call, Tc.Val, m, Tc.Call.val), None{})) ->
  Tc.Few(Tc.Val, Tc.val(L.Link.answer.if(L.Call.is_open(St.read(m)) && L.Answer.is_none(L.Call.answer(St.read(m))), k, c, St.read(m), L.Answer.value{n}), c), Some{Tc.Val{Opn.node(o), n}}):
  match m:
    case None{}:
      %Equal.sym(Maybe<&2, L.Call>, I.call(k, c), None{}, hm) : Tc.Few(Tc.Val, I.by(L.Call, Tc.Val, _, Tc.Call.val), Some{Tc.Val{Opn.node(o), n}})
      Unit{}
    case Some{L.Call{+nd, +v, +t, +u, +r, False{}, +rs, +an, +ps, +ay}}:
      %Equal.sym(Maybe<&2, L.Call>, I.call(k, c), Some{L.Call{nd, v, t, u, r, False{}, rs, an, ps, ay}}, hm) : Tc.Few(Tc.Val, I.by(L.Call, Tc.Val, _, Tc.Call.val), Some{Tc.Val{Opn.node(o), n}})
      Unit{}
    case Some{L.Call{+nd, +v, +t, +u, +r, True{}, +rs, L.Answer.local{}, +ps, +ay}}:
      %Equal.sym(Maybe<&2, L.Call>, I.call(k, c), Some{L.Call{nd, v, t, u, r, True{}, rs, L.Answer.local{}, ps, ay}}, hm) : Tc.Few(Tc.Val, I.by(L.Call, Tc.Val, _, Tc.Call.val), Some{Tc.Val{Opn.node(o), n}})
      Unit{}
    case Some{L.Call{+nd, +v, +t, +u, +r, True{}, +rs, L.Answer.value{+a}, +ps, +ay}}:
      K.none.some(Tc.Val, Tc.Few(Tc.Val, Tc.val(k, c), Some{Tc.Val{Opn.node(o), n}}), Tc.Val{nd, a}, hv)
    case Some{L.Call{+nd, +v, +t, +u, +r, True{}, +rs, L.Answer.none{}, +ps, +ay}}:
      value.set(k, c, nd, v, t, u, r, rs, ps, ay, Opn.node(o), n, Equal.sym(U32, Opn.node(o), nd, Equal.cong(Maybe<&2, Tc.Opn>, U32, z => Opn.node(Maybe.default(&2, Tc.Opn, z, o)), Some{o}, Some{Tc.Opn{nd, v, t, u, r}}, ho)))

def tidy.few(b: Bool, +k: L.Link, +c: U32, +x: L.Call) -> Tc.Few(Tc.Val, Tc.val(L.Link.tidy.if(b, k, c, x), c), Tc.val(k, c)):
  match b:
    case True{}:
      Tc.out.few(Tc.Val, k, c, x, c, Tc.Call.val)
    case False{}:
      Tc.few.same(Tc.Val, Tc.val(k, c))

def value.new(+k: L.Link, +c: U32, +o: Tc.Opn, +n: U32, ho: Tc.Few(Tc.Opn, Tc.opn(k, c), Some{o}), hv: Tc.Few(Tc.Val, Tc.val(k, c), None{})) -> Tc.Few(Tc.Val, Tc.val(L.Link.tidy(L.Link.answer(k, c, L.Answer.value{n}), c), c), Some{Tc.Val{Opn.node(o), n}}):
  +a = {L.Link.answer(k, c, L.Answer.value{n}) : L.Link}
  Tc.few.then(Tc.Val, Tc.val(L.Link.tidy(a, c), c), Tc.val(a, c), Some{Tc.Val{Opn.node(o), n}}, tidy.few(L.Dict.has(~L.Call, L.Link.calls(a), c) && Bool.not(L.Call.is_open(L.Link.call(a, c))) && L.Runs.is_none(L.Call.runs(L.Link.call(a, c))), a, c, L.Link.call(a, c)), value.at(I.call(k, c), k, c, o, n, {==}, ho, hv))

# The tokens
# ----------

type Six is Data:
  Six{l: L.Link, m: L.Link, cut: L.Us(), c: U32}

def ok.know(q: Six) -> Data:
  match q:
    case Six{l, m, cut, c}:
      Se.Turns(l, m, cut, [c])

def ok.goal(q: Six, +k: U32) -> Data:
  match q:
    case Six{l, m, _, +c}:
      Tk.Ok.at(I.has([c], k), False{}, l, m, k)

def ok.at(b: Bool, -l: L.Link, -m: L.Link, -k: U32, h: Tc.Gone(Tc.Has, b, Tc.new(m, k), Tc.new(l, k)), g: Tc.Less(Tc.Val, b, Tc.val(m, k), Tc.val(l, k))) -> Tk.Ok.at(b, False{}, l, m, k):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Tuple{h, g}

def ok.of(+l: L.Link, +m: L.Link, -cut: L.Us(), +c: U32, +k: U32, h: Tc.Turn.on(True{}, l, m, cut, [c], k)) -> Tk.Ok.at(I.has([c], k), False{}, l, m, k):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, b}}}:
      ok.at(I.has([c], k), l, m, k, a, b)

def ok.each(+q: Six, +h: ok.know(q), +k: U32) -> ok.goal(q, k):
  match q:
    case Six{+l, +m, +cut, +c}:
      ok.of(l, m, cut, c, k, Ev.out(j => Tc.Turn.on(True{}, l, m, cut, [c], j), h, k))

def new.this(b: Bool, -l: L.Link, -m: L.Link, -c: U32, e: So(b), a: Tc.Gone(Tc.Has, b || False{}, Tc.new(m, c), Tc.new(l, c))) -> {Tc.new(m, c) == None{} : Maybe<&2, Tc.Has>}:
  match b:
    case True{}:
      a
    case False{}:
      K.ff({Tc.new(m, c) == None{} : Maybe<&2, Tc.Has>}, e)

def new.none(+l: L.Link, +m: L.Link, +cut: L.Us(), +c: U32, h: Tc.Turn.on(True{}, l, m, cut, [c], c)) -> {Tc.new(m, c) == None{} : Maybe<&2, Tc.Has>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      new.this(U32.is_eq(c, c), l, m, c, At.eq.refl(c), a)

def pay(+r: Ro.Run, +l: L.Link, +m: L.Link, +d: I.Items(), +cut: L.Us(), +c: U32, +node: U32, +n: U32, +t: Se.Turns(l, m, cut, [c]), v: Tc.Few(Tc.Val, Tc.val(m, c), Some{Tc.Val{node, n}}), g: Tk.Gives(r, Ro.Item.offer(I.item(d, node)), Ro.Item.value(I.item(d, n))), tk: Tk.Tokens(r, l, d)) -> Tk.Tokens(r, m, d):
  Tk.add(r, l, m, d, c, Ev.in(~Six, ~ok.know, ~ok.goal, ~ok.each, Six{l, m, cut, c}, t),
    Tuple{(%Equal.sym(Maybe<&2, Tc.Has>, Tc.new(m, c), None{}, new.none(l, m, cut, c, Ev.out(j => Tc.Turn.on(True{}, l, m, cut, [c], j), t, c))) : Tk.New(r, d, _); Unit{}), Tk.val.few(Tc.val(m, c), Some{Tc.Val{node, n}}, r, d, v, g)}, tk)

# What the talk sees
# ------------------

type Pn is Data:
  Pn{y: R.Fix, m: L.Link, c: U32, node: U32, root: Maybe<&2, U32>, cut: L.Us()}

def X(+y: R.Fix) -> I.X:
  St.Mid.x(S.mid(y), Nil{})

def talk.know(q: Pn) -> Data:
  match q:
    case Pn{+y, +m, +c, +node, +root, +cut}:
      K.P2(St.Spots(R.Fix.l0(y), S.mid(y), Nil{}), K.P2(St.Spots(m, S.mid(y), Nil{}), K.P2(Se.Parts(R.Fix.l0(y), cut, c), Tc.Turns(True{}, R.Fix.l0(y), m, cut, [c]))))

def talk.goal(q: Pn, +k: U32) -> Data:
  match q:
    case Pn{+y, +m, +c, _, _, _}:
      {Ta.role4(R.Fix.d(y), m, R.Fix.w(y), k) == Rt.stopped4(Ta.role4(R.Fix.d(y), R.Fix.l0(y), R.Fix.w(y), k), c, U32.is_eq(c, k)) : Ta.Four}

def talk.each(+q: Pn, +h: talk.know(q), +k: U32) -> talk.goal(q, k):
  match q h:
    case Pn{+y, +m, +c, +node, +root, +cut} Tuple{+hl, Tuple{+hm, Tuple{+hp, +t}}}:
      %Rc.or.no(U32.is_eq(c, k)) : {Ta.role4(R.Fix.d(y), m, R.Fix.w(y), k) == Rt.stopped4(Ta.role4(R.Fix.d(y), R.Fix.l0(y), R.Fix.w(y), k), c, _) : Ta.Four}
      To.own.over(R.Fix.d(y), R.Fix.l0(y), m, R.Fix.g(y), X(y), X(y), cut, c, node, R.Fix.w(y), root, k, hl, hm, hp, t)

type Pp is Data:
  Pp{l: L.Link, cut: L.Us(), c: U32}

def parts.know(q: Pp) -> Data:
  match q:
    case Pp{l, cut, c}:
      Se0.Parts(l, cut, c)

def parts.goal(q: Pp, +k: U32) -> Data:
  match q:
    case Pp{+l, cut, c}:
      {I.has(cut, k) == Se.is_part(Tc.opn(l, k), c) : Bool}

def part.same(o: Maybe<&2, Tc.Opn>, -c: U32) -> {Se0.is_part(o, c) == Se.is_part(o, c) : Bool}:
  match o:
    case Some{Tc.Opn{_, _, _, _, _}}:
      {==}
    case None{}:
      {==}

def parts.each(+q: Pp, +h: parts.know(q), +k: U32) -> parts.goal(q, k):
  match q:
    case Pp{+l, +cut, +c}:
      Equal.trans(Bool, I.has(cut, k), Se0.is_part(Tc.opn(l, k), c), Se.is_part(Tc.opn(l, k), c), Ev.out(j => {I.has(cut, j) == Se0.is_part(Tc.opn(l, j), c) : Bool}, h, k), part.same(Tc.opn(l, k), c))

# The end of the call
# -------------------

def Ended(+y: R.Fix, +m: L.Link, +c: U32) -> Type:
  Tk.Tokens(R.Fix.r(y), m, R.Fix.d(y)) & Wo.Done(y, m, Sa.stopped(R.Fix.t(y), c))

def cuts(+ps: L.Marks()) -> L.Us():
  List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, ps)), Nil{})

# the call as the helper has it
def held(+node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +rs: L.Runs, +ans: L.Answer, +ps: L.Marks(), +ay: L.Marks()) -> L.Call:
  L.Call{node, w1, j, under, root, is_open, rs, ans, ps, ay}

def turns.up(b: Bool, +l: L.Link, +m: L.Link, +cut: L.Us(), +c: U32, t: Tc.Turns(b, l, m, cut, [c])) -> Tc.Turns(True{}, l, m, cut, [c]):
  match b:
    case True{}:
      t
    case False{}:
      Tc.turn.weak(True{}, l, m, cut, [c], t)

def fits(+y: R.Fix, +c: U32, +x: L.Call, +hx: {I.call(R.Fix.l0(y), c) == Some{x} : Maybe<&2, L.Call>}, n: S.Now(y)) -> Ks.Fit(Unit, L.Call.parts(x)):
  Wo.fst(Ks.Fit(Unit, L.Call.parts(x)), Ks.Fit(Unit, L.Call.away(x)), Rs.fits.of(R.Fix.l0(y), Re.Held{R.Fix.h(y), Nil{}}, 0n, 0n, c, x, hx, Fr.fine.rest(R.Fix.l0(y), S.mid(y), Nil{}, 0n, 0n, Wo.now.fine(y, n))))

# LAW: the state after it
def state(+y: R.Fix, +m: L.Link, +c: U32, +x: L.Call, +node: U32, +root: Maybe<&2, U32>, +hx: {I.call(R.Fix.l0(y), c) == Some{x} : Maybe<&2, L.Call>}, +hs: {Tc.Call.has(x) == Some{Tc.Has{node, R.Fix.w(y), root}} : Maybe<&2, Tc.Has>}, +n: S.Now(y), +fm: St.Fine(m, S.mid(y), Nil{}, 0n, 0n), +t: Tc.Turns(True{}, R.Fix.l0(y), m, cuts(L.Call.parts(x)), [c])) -> Wo.Done(y, m, Sa.stopped(R.Fix.t(y), c)):
  +l = {R.Fix.l0(y) : L.Link}
  +w = {R.Fix.w(y) : L.Who}
  +d = {R.Fix.d(y) : I.Items()}
  +cut = {cuts(L.Call.parts(x)) : L.Us()}
  +old = {Wo.now.spots(y, n) : St.Spots(l, S.mid(y), Nil{})}
  +hm = {Fr.fine.spots(m, S.mid(y), Nil{}, 0n, 0n, fm) : St.Spots(m, S.mid(y), Nil{})}
  +hc = {Equal.trans(Maybe<&2, Tc.Has>, Tc.has(l, c), Tc.Call.has(x), Some{Tc.Has{node, w, root}}, Tc.ask.at(Tc.Has, l, c, x, Tc.Call.has, hx), hs) : {Tc.has(l, c) == Some{Tc.Has{node, w, root}} : Maybe<&2, Tc.Has>}}
  +hp0 = {Ev.in(~Rc.Pt, ~Rc.part.know, ~Rc.part.goal, ~Rc.part.each, Rc.Pt{y, l, S.row(w), c, x}, Tuple{old, Tuple{hx, fits(y, c, x, hx, n)}}) : Se0.Parts(l, cut, c)}
  +hp = {Ev.in(~Pp, ~parts.know, ~parts.goal, ~parts.each, Pp{l, cut, c}, hp0) : Se.Parts(l, cut, c)}
  Wo.done(y, m, Sa.stopped(R.Fix.t(y), c), n, fm, R.turn.calm(True{}, l, m, cut, [c], t), To.others.over(d, l, m, R.Fix.g(y), X(y), X(y), cut, c, node, w, root, Tuple{old, Tuple{hm, Tuple{hp, Tuple{hc, t}}}}), R.older.turn(True{}, l, m, cut, [c], t),
    Rt.stopped(d, l, m, w, R.Fix.t(y), c, Wo.now.talks(y, n), Ev.in(~Pn, ~talk.know, ~talk.goal, ~talk.each, Pn{y, m, c, node, root, cut}, Tuple{old, Tuple{hm, Tuple{hp, t}}})), Wo.stopped.kin(R.Fix.t(y), c))

# o: the call. A value is right for it
def Pay(+r: Ro.Run, +d: I.Items(), +o: Pa.Offer, a: L.Answer) -> Type:
  match a:
    case L.Answer.value{n}:
      Tk.Gives(r, Some{o}, Ro.Item.value(I.item(d, n)))
    case L.Answer.local{}:
      Unit
    case L.Answer.none{}:
      Unit

def or.no(b: Bool, h: So(b || False{})) -> So(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def and.r2(a: Bool, +b: Bool, h: So((a && b) || False{})) -> K.P2(So(a), So(b)):
  match a:
    case True{}:
      Tuple{{==}, or.no(b, h)}
    case False{}:
      K.ff(K.P2(So(False{}), So(b)), h)

# w still runs the call
# ---------------------

# only a call that somebody waits for goes on
def asked(+y: R.Fix, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +ps: L.Marks(), +ay: L.Marks(), +hx: {I.call(R.Fix.l0(y), c) == Some{held(node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(y)}, ans, ps, ay)} : Maybe<&2, L.Call>}, n: S.Now(y)) -> K.P2(So(is_open), So(L.Answer.is_none(ans))):
  +l = {R.Fix.l0(y) : L.Link}
  +x = {held(node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(y)}, ans, ps, ay) : L.Call}
  and.r2(is_open, L.Answer.is_none(ans), Tt.so.get(I.c.goes(l, c), (is_open && L.Answer.is_none(ans)) || False{}, Fr.at.is(l, c, x, z => I.Runs.goes(L.Call.runs(z)), True{}, hx, {==}),
    (%Fr.at.is(l, c, x, z => L.Call.is_open(z), is_open, hx, {==}) : So(Tt.so(I.c.goes(l, c), (_ && L.Answer.is_none(ans)) || False{}));
      %Fr.at.is(l, c, x, z => L.Answer.is_none(L.Call.answer(z)), L.Answer.is_none(ans), hx, {==}) : So(Tt.so(I.c.goes(l, c), (I.c.open(l, c) && _) || False{}));
      Ge.silent(l, R.Fix.d(y), R.Fix.g(y), X(y), Wo.now.spots(y, n), L.Who.one{}, c, 0, 0))))

def none.is(a: L.Answer, h: So(L.Answer.is_none(a))) -> {a == L.Answer.none{} : L.Answer}:
  match a:
    case L.Answer.none{}:
      {==}
    case L.Answer.local{}:
      K.ff({L.Answer.local{} == L.Answer.none{} : L.Answer}, h)
    case L.Answer.value{+n}:
      K.ff({L.Answer.value{n} == L.Answer.none{} : L.Answer}, h)

def pick.few(-A: Data, b: Bool, +a: Maybe<&2, A>, -o: A, g: {a == Some{o} : Maybe<&2, A>}) -> Tc.Few(A, Tb.pick(A, b, None{}, a), Some{o}):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Tc.few.eq(A, a, Some{o}, g)

def few.pick(-A: Data, +b: Bool, -m: Maybe<&2, A>, +a: Maybe<&2, A>, -o: A, e: {m == Tb.pick(A, b, None{}, a) : Maybe<&2, A>}, g: {a == Some{o} : Maybe<&2, A>}) -> Tc.Few(A, m, Some{o}):
  %Equal.sym(Maybe<&2, A>, m, Tb.pick(A, b, None{}, a), e) : Tc.Few(A, _, Some{o})
  pick.few(A, b, a, o, g)

def no.few(-A: Data, m: Maybe<&2, A>, -a: Maybe<&2, A>, f: Tc.Few(A, m, a), e: {a == None{} : Maybe<&2, A>}) -> Tc.Few(A, m, None{}):
  %e : Tc.Few(A, m, _)
  f

def on.val(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), -k: U32, h: Tc.Turn.on(False{}, l, m, cut, done, k)) -> Tc.Few(Tc.Val, Tc.val(m, k), Tc.val(l, k)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, v}}}:
      v

def over.hn(+y: R.Fix) -> So(I.s.runs(R.Fix.l0(y), R.Fix.w(y)) || (I.x.over(X(y), R.Fix.w(y)) || Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(R.Fix.l0(y), R.Fix.w(y)))))))):
  Rc.or.mid(I.s.runs(R.Fix.l0(y), R.Fix.w(y)), I.x.over(X(y), R.Fix.w(y)), Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(R.Fix.l0(y), R.Fix.w(y)))))), At.who.refl(R.Fix.w(y)))

def over.link(+l: L.Link, +c: U32) -> L.Link:
  L.Link.over(l, c)

# all that w offered for it is closed, and nobody runs it
def over.turn(+y: R.Fix, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +ps: L.Marks(), +ay: L.Marks(), +hx: {I.call(R.Fix.l0(y), c) == Some{held(node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(y)}, ans, ps, ay)} : Maybe<&2, L.Call>}, n: S.Now(y)) -> Tc.Turn(R.Fix.l0(y), over.link(R.Fix.l0(y), c), cuts(ps), [c]):
  +l = {R.Fix.l0(y) : L.Link}
  +w = {R.Fix.w(y) : L.Who}
  +x = {held(node, w1, j, under, root, is_open, L.Runs.at{w}, ans, ps, ay) : L.Call}
  +q = {Fr.with(Ov.barred(S.mid(y), c), [c], Nil{}, Nil{}, Nil{}) : St.Mid}
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{x}, hx) : Tc.Turn(l, Ov.over.of(St.read(_), l, c), cuts(ps), [c])
  Fr.then.turn(l, Ov.over.of(x, l, c), q, Nil{}, 0n, 0n, cuts(ps), [c], Ov.over.is(l, Ov.over.of(x, l, c), q, 0n, cuts(ps), c, Ov.over.at(l, S.mid(y), c, Nil{}, node, w1, j, under, root, is_open, w, ans, ps, ay, 0n, hx, over.hn(y), Wo.now.fine(y, n))))

# the value comes
def at.value(+y: R.Fix, +c: U32, +n1: U32, +o: Pa.Offer, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +ps: L.Marks(), +ay: L.Marks(), +hx: {I.call(R.Fix.l0(y), c) == Some{held(node, w1, j, under, root, True{}, L.Runs.at{R.Fix.w(y)}, L.Answer.none{}, ps, ay)} : Maybe<&2, L.Call>},
  +ho: {Ro.Item.offer(I.item(R.Fix.d(y), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +n: S.Now(y), +g: En.Good(L.Answer.value{n1}, R.Fix.d(y), R.Fix.l0(y)), pa: Pay(R.Fix.r(y), R.Fix.d(y), o, L.Answer.value{n1}), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y))) -> Ended(y, L.Link.ended(R.Fix.l0(y), c, L.Answer.value{n1}), c):
  +l = {R.Fix.l0(y) : L.Link}
  +w = {R.Fix.w(y) : L.Who}
  +x = {held(node, w1, j, under, root, True{}, L.Runs.at{w}, L.Answer.none{}, ps, ay) : L.Call}
  +m = {L.Link.ended(l, c, L.Answer.value{n1}) : L.Link}
  +cut = {cuts(ps) : L.Us()}
  +fl = {Wo.now.fine(y, n) : S.Fine(y)}
  +r = {En.ended.at(l, S.mid(y), c, Nil{}, node, w1, j, under, root, True{}, w, L.Answer.none{}, ps, ay, L.Answer.value{n1}, 0n, hx, over.hn(y), g, fl) : Fr.Thens(True{}, l, m, S.mid(y), Nil{}, 0n, 0n, cut, [c])}
  +t = {Fr.thens.turn(True{}, l, m, S.mid(y), Nil{}, 0n, 0n, cut, [c], r) : Tc.Turns(True{}, l, m, cut, [c])}
  +v = {over.link(l, c) : L.Link}
  +u = {over.turn(y, c, node, w1, j, under, root, True{}, L.Answer.none{}, ps, ay, hx, n) : Tc.Turn(l, v, cut, [c])}
  +k = {To.every(l, v, cut, [c], Tc.turn.weak(True{}, l, v, cut, [c], u)) : Se.Turns(l, v, cut, [c])}
  Tuple{pay(R.Fix.r(y), l, m, R.Fix.d(y), cut, c, node, n1, To.every(l, m, cut, [c], t),
      value.new(v, c, Tc.Opn{node, w1, j, under, root}, n1, few.pick(Tc.Opn, I.has(cut, c), Tc.opn(v, c), Tc.opn(l, c), Tc.Opn{node, w1, j, under, root}, Se.turn.opn(l, v, cut, [c], k, c), Tc.ask.at(Tc.Opn, l, c, x, Tc.Call.opn, hx)),
        no.few(Tc.Val, Tc.val(v, c), Tc.val(l, c), on.val(l, v, cut, [c], c, Ev.out(i => Tc.Turn.at(l, v, cut, [c], i), Ov.turn.every(l, v, cut, [c], u), c)), Tc.ask.at(Tc.Val, l, c, x, Tc.Call.val, hx))),
      (%Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(I.item(R.Fix.d(y), node)), Some{o}, ho) : Tk.Gives(R.Fix.r(y), _, Ro.Item.value(I.item(R.Fix.d(y), n1))); pa), tk),
    state(y, m, c, x, node, root, hx, {==}, n, Fr.thens.fine(True{}, l, m, S.mid(y), Nil{}, 0n, 0n, cut, [c], r), t)}

# there is no value
def at.local(+y: R.Fix, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +ps: L.Marks(), +ay: L.Marks(), +hx: {I.call(R.Fix.l0(y), c) == Some{held(node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(y)}, ans, ps, ay)} : Maybe<&2, L.Call>},
  +n: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y))) -> Ended(y, L.Link.ended(R.Fix.l0(y), c, L.Answer.local{}), c):
  +l = {R.Fix.l0(y) : L.Link}
  +w = {R.Fix.w(y) : L.Who}
  +x = {held(node, w1, j, under, root, is_open, L.Runs.at{w}, ans, ps, ay) : L.Call}
  +m = {L.Link.ended(l, c, L.Answer.local{}) : L.Link}
  +cut = {cuts(ps) : L.Us()}
  +r = {En.ended.at(l, S.mid(y), c, Nil{}, node, w1, j, under, root, is_open, w, ans, ps, ay, L.Answer.local{}, 0n, hx, over.hn(y), Unit{}, Wo.now.fine(y, n)) : Fr.Then(l, m, S.mid(y), Nil{}, 0n, 0n, cut, [c])}
  +t = {Fr.then.turn(l, m, S.mid(y), Nil{}, 0n, 0n, cut, [c], r) : Tc.Turn(l, m, cut, [c])}
  Tuple{Tk.turn(R.Fix.r(y), l, m, R.Fix.d(y), cut, [c], t, tk), state(y, m, c, x, node, root, hx, {==}, n, Fr.then.fine(l, m, S.mid(y), Nil{}, 0n, 0n, cut, [c], r), Tc.turn.weak(True{}, l, m, cut, [c], t))}

# Nobody needs the call any longer
# --------------------------------

def answer.no(b: Bool, -l: L.Link, -c: U32, -x: L.Call, -a: L.Answer, h: {b == False{} : Bool}) -> {L.Link.answer.if(b, l, c, x, a) == l : L.Link}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({L.Link.answer.if(True{}, l, c, x, a) == l : L.Link}, h)

def answer.none(+l: L.Link, +c: U32, +a: L.Answer, h: Nd.No(l, c)) -> {L.Link.answer(l, c, a) == l : L.Link}:
  answer.no(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c), a, (%Nd.wants.of(L.Link.call(l, c)) : {_ == False{} : Bool}; Nd.read(l, c, h)))

def stop.any(+y: R.Fix, +c: U32, +a: L.Answer, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +ps: L.Marks(), +ay: L.Marks(), +hx: {I.call(R.Fix.l0(y), c) == Some{held(node, w1, j, under, root, is_open, L.Runs.stop{R.Fix.w(y)}, ans, ps, ay)} : Maybe<&2, L.Call>},
  +n: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y))) -> Ended(y, L.Link.ended(R.Fix.l0(y), c, a), c):
  +l = {R.Fix.l0(y) : L.Link}
  +w = {R.Fix.w(y) : L.Who}
  +x = {held(node, w1, j, under, root, is_open, L.Runs.stop{w}, ans, ps, ay) : L.Call}
  +m = {L.Link.ended(l, c, L.Answer.local{}) : L.Link}
  +cut = {cuts(ps) : L.Us()}
  +no = {Nd.over(l, c, c, Rc.quiet(y, l, S.row(w), c, node, w1, j, under, root, is_open, ans, ps, ay, hx, Wo.now.spots(y, n))) : Nd.No(L.Link.over(l, c), c)}
  +r = {En.ended.stop(l, S.mid(y), c, Nil{}, node, w1, j, under, root, is_open, w, ans, ps, ay, L.Answer.local{}, 0n, hx, over.hn(y), Unit{}, Wo.now.fine(y, n)) : Fr.Then(l, m, S.mid(y), Nil{}, 0n, 0n, cut, [c])}
  +t = {Fr.then.turn(l, m, S.mid(y), Nil{}, 0n, 0n, cut, [c], r) : Tc.Turn(l, m, cut, [c])}
  %Equal.cong(L.Link, L.Link, z => L.Link.tidy(z, c), L.Link.answer(L.Link.over(l, c), c, L.Answer.local{}), L.Link.answer(L.Link.over(l, c), c, a),
    Equal.trans(L.Link, L.Link.answer(L.Link.over(l, c), c, L.Answer.local{}), L.Link.over(l, c), L.Link.answer(L.Link.over(l, c), c, a), answer.none(L.Link.over(l, c), c, L.Answer.local{}, no), Equal.sym(L.Link, L.Link.answer(L.Link.over(l, c), c, a), L.Link.over(l, c), answer.none(L.Link.over(l, c), c, a, no)))) : Ended(y, _, c)
  Tuple{Tk.turn(R.Fix.r(y), l, m, R.Fix.d(y), cut, [c], t, tk), state(y, m, c, x, node, root, hx, {==}, n, Fr.then.fine(l, m, S.mid(y), Nil{}, 0n, 0n, cut, [c], r), Tc.turn.weak(True{}, l, m, cut, [c], t))}

# All cases
# ---------

def at.any(a: L.Answer, +y: R.Fix, +c: U32, +o: Pa.Offer, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +ps: L.Marks(), +ay: L.Marks(), +hx: {I.call(R.Fix.l0(y), c) == Some{held(node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(y)}, ans, ps, ay)} : Maybe<&2, L.Call>},
  +ho: {Ro.Item.offer(I.item(R.Fix.d(y), node)) == Some{o} : Maybe<&2, Pa.Offer>}, +n: S.Now(y), +g: En.Good(a, R.Fix.d(y), R.Fix.l0(y)), pa: Pay(R.Fix.r(y), R.Fix.d(y), o, a), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y))) -> Ended(y, L.Link.ended(R.Fix.l0(y), c, a), c):
  match a:
    case L.Answer.none{}:
      Empty.absurd(Ended(y, L.Link.ended(R.Fix.l0(y), c, L.Answer.none{}), c), g)
    case L.Answer.local{}:
      at.local(y, c, node, w1, j, under, root, is_open, ans, ps, ay, hx, n, tk)
    case L.Answer.value{+n1}:
      +e = {asked(y, c, node, w1, j, under, root, is_open, ans, ps, ay, hx, n) : K.P2(So(is_open), So(L.Answer.is_none(ans)))}
      +ea = {none.is(ans, Wo.snd(So(is_open), So(L.Answer.is_none(ans)), e)) : {ans == L.Answer.none{} : L.Answer}}
      at.value(y, c, n1, o, node, w1, j, under, root, ps, ay, (%Wo.fst(So(is_open), So(L.Answer.is_none(ans)), e) : {I.call(R.Fix.l0(y), c) == Some{held(node, w1, j, under, root, _, L.Runs.at{R.Fix.w(y)}, L.Answer.none{}, ps, ay)} : Maybe<&2, L.Call>}; %ea : {I.call(R.Fix.l0(y), c) == Some{held(node, w1, j, under, root, is_open, L.Runs.at{R.Fix.w(y)}, _, ps, ay)} : Maybe<&2, L.Call>}; hx), ho, n, g, pa, tk)

def Mine(b: Bool, -o: Pa.Offer, -m: Maybe<&2, Pa.Offer>) -> Data:
  {Bool.pick(Maybe<&2, Pa.Offer>, b, m, None{}) == Some{o} : Maybe<&2, Pa.Offer>}

def mine(b: Bool, -o: Pa.Offer, -m: Maybe<&2, Pa.Offer>, h: Mine(b, o, m)) -> K.P2(So(b), {m == Some{o} : Maybe<&2, Pa.Offer>}):
  match b:
    case True{}:
      Tuple{{==}, h}
    case False{}:
      K.none.some(Pa.Offer, K.P2(So(False{}), {m == Some{o} : Maybe<&2, Pa.Offer>}), o, h)

def call(m: Maybe<&2, L.Call>, +y: R.Fix, +c: U32, +a: L.Answer, +o: Pa.Offer, +hx: {I.call(R.Fix.l0(y), c) == m : Maybe<&2, L.Call>}, +hm: {I.by(L.Call, Pa.Offer, m, (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), R.Fix.w(y)), I.offer(R.Fix.d(y), x), None{})) == Some{o} : Maybe<&2, Pa.Offer>},
  +n: S.Now(y), +g: En.Good(a, R.Fix.d(y), R.Fix.l0(y)), pa: Pay(R.Fix.r(y), R.Fix.d(y), o, a), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y))) -> Ended(y, L.Link.ended(R.Fix.l0(y), c, a), c):
  match m:
    case None{}:
      K.none.some(Pa.Offer, Ended(y, L.Link.ended(R.Fix.l0(y), c, a), c), o, hm)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.none{}, +ans, +ps, +ay}}:
      K.none.some(Pa.Offer, Ended(y, L.Link.ended(R.Fix.l0(y), c, a), c), o, hm)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.new{+v}, +ans, +ps, +ay}}:
      K.none.some(Pa.Offer, Ended(y, L.Link.ended(R.Fix.l0(y), c, a), c), o, hm)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.at{+v}, +ans, +ps, +ay}}:
      +e = {mine(L.Who.is_same(v, R.Fix.w(y)), o, Ro.Item.offer(I.item(R.Fix.d(y), node)), hm) : K.P2(So(L.Who.is_same(v, R.Fix.w(y))), {Ro.Item.offer(I.item(R.Fix.d(y), node)) == Some{o} : Maybe<&2, Pa.Offer>})}
      +ev = {Se0.who.is(v, R.Fix.w(y), Wo.fst(So(L.Who.is_same(v, R.Fix.w(y))), {Ro.Item.offer(I.item(R.Fix.d(y), node)) == Some{o} : Maybe<&2, Pa.Offer>}, e)) : {v == R.Fix.w(y) : L.Who}}
      at.any(a, y, c, o, node, w1, j, under, root, is_open, ans, ps, ay, (%ev : {I.call(R.Fix.l0(y), c) == Some{held(node, w1, j, under, root, is_open, L.Runs.at{_}, ans, ps, ay)} : Maybe<&2, L.Call>}; hx), Wo.snd(So(L.Who.is_same(v, R.Fix.w(y))), {Ro.Item.offer(I.item(R.Fix.d(y), node)) == Some{o} : Maybe<&2, Pa.Offer>}, e), n, g, pa, tk)
    case Some{L.Call{+node, +w1, +j, +under, +root, +is_open, L.Runs.stop{+v}, +ans, +ps, +ay}}:
      +e = {mine(L.Who.is_same(v, R.Fix.w(y)), o, Ro.Item.offer(I.item(R.Fix.d(y), node)), hm) : K.P2(So(L.Who.is_same(v, R.Fix.w(y))), {Ro.Item.offer(I.item(R.Fix.d(y), node)) == Some{o} : Maybe<&2, Pa.Offer>})}
      +ev = {Se0.who.is(v, R.Fix.w(y), Wo.fst(So(L.Who.is_same(v, R.Fix.w(y))), {Ro.Item.offer(I.item(R.Fix.d(y), node)) == Some{o} : Maybe<&2, Pa.Offer>}, e)) : {v == R.Fix.w(y) : L.Who}}
      stop.any(y, c, a, node, w1, j, under, root, is_open, ans, ps, ay, (%ev : {I.call(R.Fix.l0(y), c) == Some{held(node, w1, j, under, root, is_open, L.Runs.stop{_}, ans, ps, ay)} : Maybe<&2, L.Call>}; hx), n, tk)

# LAW: the call c of w ends
def ended(+y: R.Fix, +c: U32, +a: L.Answer, +o: Pa.Offer, +hc: {Ro.Table.get(~Pa.Offer, W.work(R.Fix.t(y)), c) == Some{o} : Maybe<&2, Pa.Offer>}, +n: S.Now(y), +g: En.Good(a, R.Fix.d(y), R.Fix.l0(y)), pa: Pay(R.Fix.r(y), R.Fix.d(y), o, a), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y))) -> Ended(y, L.Link.ended(R.Fix.l0(y), c, a), c):
  call(I.call(R.Fix.l0(y), c), y, c, a, o, {==}, (%Rh.work.at(R.Fix.l0(y), R.Fix.d(y), R.Fix.w(y), R.Fix.t(y), Wo.now.talks(y, n), c) : {_ == Some{o} : Maybe<&2, Pa.Offer>}; hc), n, g, pa, tk)
