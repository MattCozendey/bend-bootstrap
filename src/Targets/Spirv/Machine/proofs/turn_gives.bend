# Where the turn of the machine puts a value
# ==========================================
#
# For the operations of ./turn_zones.bend that give a value: the turn of ../impl.bend puts it in the two words, or four, of its place, so it may write them (./turn_must.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./first_known.bend as Fk
import ./idle_known.bend as Ik
import ./idle_loops.bend as Ip
import ./idle_symbols.bend as Is
import ./known.bend as Kn
import ./known_control.bend as Kc
import ./known_facts.bend as Kf
import ./known_mine.bend as Km
import ./known_paths.bend as Kp
import ./known_roads.bend as Kr
import ./ks.bend as Ks
import ./lets.bend as L
import ./may_loose.bend as Ls
import ./together.bend as T
import ./width.bend as Wd
import ./touches_seq.bend as Sq
import ./turn_must.bend as Mu
import ./turn_ops.bend as To
import ./turn_state.bend as St
import ./turn_zones.bend as Tz

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Mo() -> Data:
  Maybe<&2, Ma.Op>

def Of.op(+os: List<&2, Ma.Op>, +k: U32, +i: U32, +o: Ma.Op, +xs: Vs(), +u: Mm.Buffers) -> Data:
  K.P2({Sq.Of(Ma.Ops.cases(os), k, i, xs, u) == Sq.Of(Ma.Op.code(o), k, k, xs, u) : T.Touches()}, {Me.Code.run(Ma.Ops.cases(os), 0, k, i, xs, u) == Me.Code.run(Ma.Op.code(o), 0, k, k, xs, u) : End()})

def at.if(b: Bool, +a: Ma.Op, +rest: List<&2, Ma.Op>, +k: U32, +i: U32, +o: Ma.Op, +xs: Vs(), +u: Mm.Buffers, +e: {U32.is_eq(i, k) == b : Bool}, h: {Bool.pick(Mo(), b, Some{a}, To.Found(rest, U32.inc(i), k)) == Some{o} : Mo()}, f: @+g: {To.Found(rest, U32.inc(i), k) == Some{o} : Mo()} -> Of.op(rest, k, U32.inc(i), o, xs, u)) ->
  K.P2({Bool.pick(T.Touches(), b, Sq.Of(Ma.Op.code(a), k, i, xs, u), Sq.Of(Ma.Ops.cases(rest), k, U32.inc(i), xs, u)) == Sq.Of(Ma.Op.code(o), k, k, xs, u) : T.Touches()}, {Bool.pick(End(), b, Me.Code.run(Ma.Op.code(a), 0, k, i, xs, u), Me.Code.run(Ma.Ops.cases(rest), 0, k, U32.inc(i), xs, u)) == Me.Code.run(Ma.Op.code(o), 0, k, k, xs, u) : End()}):
  match b:
    case True{}:
      %K.some.inj(Ma.Op, a, o, h) : K.P2({Sq.Of(Ma.Op.code(a), k, i, xs, u) == Sq.Of(Ma.Op.code(_), k, k, xs, u) : T.Touches()}, {Me.Code.run(Ma.Op.code(a), 0, k, i, xs, u) == Me.Code.run(Ma.Op.code(_), 0, k, k, xs, u) : End()})
      %Q.eq.of(i, k, e) : K.P2({Sq.Of(Ma.Op.code(a), k, i, xs, u) == Sq.Of(Ma.Op.code(a), k, _, xs, u) : T.Touches()}, {Me.Code.run(Ma.Op.code(a), 0, k, i, xs, u) == Me.Code.run(Ma.Op.code(a), 0, k, _, xs, u) : End()})
      ({==}, {==})
    case False{}:
      f(h)

def at(os: List<&2, Ma.Op>, +k: U32, +i: U32, +o: Ma.Op, +xs: Vs(), +u: Mm.Buffers, h: {To.Found(os, i, k) == Some{o} : Mo()}) -> Of.op(os, k, i, o, xs, u):
  match os:
    case Nil{}:
      K.none.some(Ma.Op, Of.op(Nil{}, k, i, o, xs, u), o, h)
    case Con{+a, +rest}:
      at.if(U32.is_eq(i, k), a, rest, k, i, o, xs, u, {==}, h, +g => at(rest, k, U32.inc(i), o, xs, u, g))

def Cases() -> Sh.Code:
  Ma.Ops.cases(Ma.Ops.all())

def Plain(+c: Sh.Code, +n: U32, +xs: Vs(), +u: Mm.Buffers) -> T.Touches():
  T.Both(Sq.Of(c, n, n, xs, u), T.After(Me.Code.run(c, 0, n, n, xs, u), ws => w => Sq.Of(To.Tested(), 0, 0, ws, w)))

def Same.t(+n: U32, +o: Ma.Op, +xs: Vs(), +u: Mm.Buffers) -> Data:
  {Sq.Of(Cases(), n, 0, xs, u) == Sq.Of(Ma.Op.code(o), n, n, xs, u) : T.Touches()}

def Same.r(+n: U32, +o: Ma.Op, +xs: Vs(), +u: Mm.Buffers) -> Data:
  {Me.Code.run(Cases(), 0, n, 0, xs, u) == Me.Code.run(Ma.Op.code(o), 0, n, n, xs, u) : End()}

def turn.of(+xs: Vs(), +u: Mm.Buffers, +n: U32, +o: Ma.Op, h: K.P2(Same.t(n, o, xs, u), Same.r(n, o, xs, u))) -> {T.Both(Sq.Of(Cases(), n, 0, xs, u), T.After(Me.Code.run(Cases(), 0, n, 0, xs, u), ws => w => Sq.Of(To.Tested(), 0, 0, ws, w))) == Plain(Ma.Op.code(o), n, xs, u) : T.Touches()}:
  match h:
    case Tuple{+a, +b}:
      %Equal.sym(T.Touches(), Sq.Of(Cases(), n, 0, xs, u), Sq.Of(Ma.Op.code(o), n, n, xs, u), a) : {T.Both(_, T.After(Me.Code.run(Cases(), 0, n, 0, xs, u), ws => w => Sq.Of(To.Tested(), 0, 0, ws, w))) == Plain(Ma.Op.code(o), n, xs, u) : T.Touches()}
      %Equal.sym(End(), Me.Code.run(Cases(), 0, n, 0, xs, u), Me.Code.run(Ma.Op.code(o), 0, n, n, xs, u), b) : {T.Both(Sq.Of(Ma.Op.code(o), n, n, xs, u), T.After(_, ws => w => Sq.Of(To.Tested(), 0, 0, ws, w))) == Plain(Ma.Op.code(o), n, xs, u) : T.Touches()}
      {==}

# the turn behind the head is its operation and the tail
def turn(+xs: Vs(), +u: Mm.Buffers, +n: U32, +o: Ma.Op, +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{n} : Maybe<&2, U32>}, +q: {To.Found(Ma.Ops.all(), 0, n) == Some{o} : Mo()}) -> {Sq.Of(Ks.Turn.sw(), 0, 0, xs, u) == Plain(Ma.Op.code(o), n, xs, u) : T.Touches()}:
  Equal.trans(T.Touches(), Sq.Of(Ks.Turn.sw(), 0, 0, xs, u), T.Both(Sq.Of(Cases(), n, 0, xs, u), T.After(Me.Code.run(Cases(), 0, n, 0, xs, u), ws => w => Sq.Of(To.Tested(), 0, 0, ws, w))), Plain(Ma.Op.code(o), n, xs, u), To.choice(Cases(), To.Tested(), xs, u, n, e),
    turn.of(xs, u, n, o, at(Ma.Ops.all(), n, 0, o, xs, u, q)))

def ran(+xs: Vs(), +u: Mm.Buffers, +n: U32, +o: Ma.Op, +s: Me.St, +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{n} : Maybe<&2, U32>}, +q: {To.Found(Ma.Ops.all(), 0, n) == Some{o} : Mo()}, +r: {Me.Code.run(Ks.Turn.sw(), 0, 0, 0, xs, u) == Some{s} : End()}) ->
  {Me.St.then(Me.Code.run(Ma.Op.code(o), 0, n, n, xs, u), ws => w => Me.Code.run(To.Tested(), 0, 0, 0, ws, w)) == Some{s} : End()}:
  %K.p2.snd(Same.t(n, o, xs, u), Same.r(n, o, xs, u), at(Ma.Ops.all(), n, 0, o, xs, u, q)) : {Me.St.then(_, ws => w => Me.Code.run(To.Tested(), 0, 0, 0, ws, w)) == Some{s} : End()}
  %e : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Me.Code.run(Cases(), 0, x, 0, xs, u), ws => w => Me.Code.run(To.Tested(), 0, 0, 0, ws, w))) == Some{s} : End()}
  r

# what the operation leaves, and the tail behind it
def Cut(+c: Sh.Code, +n: U32, +xs: Vs(), +u: Mm.Buffers, +t: U32) -> Data:
  Sigma<&2, &2, Vs(), us => Sigma<&2, &2, Mm.Buffers, w => Sigma<&2, &2, Me.St, s => K.P2({Me.Code.run(c, 0, n, n, xs, u) == Some{Me.St{us, w}} : End()}, Mu.Next(To.Tested(), t, us, w, s))>>>

def cut(+xs: Vs(), +u: Mm.Buffers, +n: U32, +o: Ma.Op, +s: Me.St, +t: U32, +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{n} : Maybe<&2, U32>}, +q: {To.Found(Ma.Ops.all(), 0, n) == Some{o} : Mo()}, h: Mu.Next(Ks.Turn.sw(), t, xs, u, s)) -> Cut(Ma.Op.code(o), n, xs, u, t):
  match h:
    case Tuple{+r, +m}:
      C.ran(Cut(Ma.Op.code(o), n, xs, u, t), Me.Code.run(Ma.Op.code(o), 0, n, n, xs, u), ws => w => Me.Code.run(To.Tested(), 0, 0, 0, ws, w), s, ran(xs, u, n, o, s, e, q, r),
        +us => +w => +r1 => +r2 => (us, (w, (s, (r1, (r2, Mu.may.after(Me.Code.run(Ma.Op.code(o), 0, n, n, xs, u), ws => v => Sq.Of(To.Tested(), 0, 0, ws, v), t, us, w, r1,
          Mu.may.r(Sq.Of(Ma.Op.code(o), n, n, xs, u), T.After(Me.Code.run(Ma.Op.code(o), 0, n, n, xs, u), ws => v => Sq.Of(To.Tested(), 0, 0, ws, v)), t, (%turn(xs, u, n, o, e, q) : Mu.May(t, _); m)))))))))

# What the operation leaves in the variables
# ------------------------------------------

def Fact.same(f: Kn.Fact, g: Kn.Fact) -> Bool:
  match f g:
    case Kn.Fact.one{ks, ds} Kn.Fact.one{js, es}:
      Kn.Equals(ks, js) && Kn.Equals(ds, es)
    case Kn.Fact.none{} Kn.Fact.none{}:
      True{}
    case _ _:
      False{}

def Says(xs: List<&2, Kn.Var>, +i: U32, +f: Kn.Fact) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Kn.Var{j, g}, rest}:
      Bool.pick(Bool, U32.is_eq(j, i), Fact.same(g, f), Says(rest, i, f))

def fact.same(f: Kn.Fact, g: Kn.Fact, h: Yes(Fact.same(f, g))) -> {f == g : Kn.Fact}:
  match f g:
    case Kn.Fact.none{} Kn.Fact.none{}:
      {==}
    case Kn.Fact.none{} Kn.Fact.one{+js, +es}:
      K.ff({Kn.Fact.none{} == Kn.Fact.one{js, es} : Kn.Fact}, h)
    case Kn.Fact.one{+ks, +ds} Kn.Fact.none{}:
      K.ff({Kn.Fact.one{ks, ds} == Kn.Fact.none{} : Kn.Fact}, h)
    case Kn.Fact.one{+ks, +ds} Kn.Fact.one{+js, +es}:
      +h0 = h
      %Kf.equals(ks, js, K.and.l(Kn.Equals(ks, js), Kn.Equals(ds, es), h0)) : {Kn.Fact.one{ks, ds} == Kn.Fact.one{_, es} : Kn.Fact}
      %Kf.equals(ds, es, K.and.r(Kn.Equals(ks, js), Kn.Equals(ds, es), h0)) : {Kn.Fact.one{ks, ds} == Kn.Fact.one{ks, _} : Kn.Fact}
      {==}

def says.if(b: Bool, +j: U32, +g: Kn.Fact, +rest: List<&2, Kn.Var>, +i: U32, +f: Kn.Fact, +us: Vs(), +ss: Vs(), +e: {U32.is_eq(j, i) == b : Bool}, q: Yes(Bool.pick(Bool, b, Fact.same(g, f), Says(rest, i, f))), +a: Ip.At(us, ss, j, g), k: @+q: Yes(Says(rest, i, f)) -> Ip.At(us, ss, i, f)) -> Ip.At(us, ss, i, f):
  match b:
    case True{}:
      %fact.same(g, f, q) : Ip.At(us, ss, i, _)
      %Q.eq.of(j, i, e) : Ip.At(us, ss, _, g)
      a
    case False{}:
      k(q)

def says(xs: List<&2, Kn.Var>, +i: U32, +f: Kn.Fact, +us: Vs(), +ss: Vs(), q: Yes(Says(xs, i, f)), h: Kn.Vars.hold(xs, us, ss)) -> Ip.At(us, ss, i, f):
  match xs h:
    case Nil{} _:
      K.ff(Ip.At(us, ss, i, f), q)
    case Con{Kn.Var{+j, +g}, +rest} Tuple{+a, +more}:
      says.if(U32.is_eq(j, i), j, g, rest, i, f, us, ss, {==}, q, a, +p => says(rest, i, f, us, ss, p, more))

def Tells(p: Kn.Env, +code: U32, +tk: U32, +pk: U32, +many: U32) -> Bool:
  match p:
    case Kn.Env{+v, _}:
      Says(v, Ma.To(), Ik.Sym(tk)) && (Says(v, Ma.PD(), Ik.Sym(pk)) && (Says(v, Ma.Many.var(), Ik.Num(many)) && (Says(v, Ma.Code(), Ik.Num(code)) && Says(v, Ma.U(), Kn.Fact.none{}))))

def All.tell(ps: Kp.Envs(), +code: U32, +tk: U32, +pk: U32, +many: U32) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{p, rest}:
      Tells(p, code, tk, pk, many) && All.tell(rest, code, tk, pk, many)

def Ends.tell(m: Kp.Ends(), +code: U32, +tk: U32, +pk: U32, +many: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{qs}:
      All.tell(qs, code, tk, pk, many)

def Roads(+c: Sh.Code, +n: U32, +b: Bool, +code: U32) -> Kp.Ends():
  Kr.Code.roads(c, n, n, [Tz.Env(b, code, Kn.Fact.none{})], Fk.Fars(), Tz.Plain.side(), Tz.Keeps(), 0, Tz.Zones(b, Nil{}))

def Told(+c: Sh.Code, +n: U32, +b: Bool, +code: U32, +tk: U32, +pk: U32, +many: U32) -> Bool:
  Ends.tell(Roads(c, n, b, code), code, tk, pk, many)

def At5(+us: Vs(), +ss: Vs(), +code: U32, +tk: U32, +pk: U32, +many: U32) -> Data:
  K.P2(Ip.At(us, ss, Ma.To(), Ik.Sym(tk)), K.P2(Ip.At(us, ss, Ma.PD(), Ik.Sym(pk)), K.P2(Ip.At(us, ss, Ma.Many.var(), Ik.Num(many)), K.P2(Ip.At(us, ss, Ma.Code(), Ik.Num(code)), Ip.At(us, ss, Ma.U(), Kn.Fact.none{})))))

def tells(p: Kn.Env, +code: U32, +tk: U32, +pk: U32, +many: U32, +us: Vs(), +w: Mm.Buffers, +ss: Vs(), +q: Yes(Tells(p, code, tk, pk, many)), h: Kn.Env.holds(p, us, w, ss)) -> At5(us, ss, code, tk, pk, many):
  match p h:
    case Kn.Env{+v, _} Tuple{+h, _}:
      +A = Says(v, Ma.To(), Ik.Sym(tk))
      +B = Says(v, Ma.PD(), Ik.Sym(pk))
      +D = Says(v, Ma.Many.var(), Ik.Num(many))
      +E = Says(v, Ma.Code(), Ik.Num(code))
      +F = Says(v, Ma.U(), Kn.Fact.none{})
      +q1 = K.and.r(A, B && (D && (E && F)), q)
      +q2 = K.and.r(B, D && (E && F), q1)
      +q3 = K.and.r(D, E && F, q2)
      (says(v, Ma.To(), Ik.Sym(tk), us, ss, K.and.l(A, B && (D && (E && F)), q), h), (says(v, Ma.PD(), Ik.Sym(pk), us, ss, K.and.l(B, D && (E && F), q1), h), (says(v, Ma.Many.var(), Ik.Num(many), us, ss, K.and.l(D, E && F, q2), h),
        (says(v, Ma.Code(), Ik.Num(code), us, ss, K.and.l(E, F, q3), h), says(v, Ma.U(), Kn.Fact.none{}, us, ss, K.and.r(E, F, q3), h)))))

def all.tell(ps: Kp.Envs(), +code: U32, +tk: U32, +pk: U32, +many: U32, +us: Vs(), +w: Mm.Buffers, +ss: Vs(), +q: Yes(All.tell(ps, code, tk, pk, many)), h: Kp.Any(ps, us, w, ss)) -> At5(us, ss, code, tk, pk, many):
  match ps h:
    case Nil{} no:
      Empty.absurd(At5(us, ss, code, tk, pk, many), no)
    case Con{+p, +rest} Inl{+a}:
      tells(p, code, tk, pk, many, us, w, ss, K.and.l(Tells(p, code, tk, pk, many), All.tell(rest, code, tk, pk, many), q), a)
    case Con{+p, +rest} Inr{a}:
      all.tell(rest, code, tk, pk, many, us, w, ss, K.and.r(Tells(p, code, tk, pk, many), All.tell(rest, code, tk, pk, many), q), a)

def after(+qs: Kp.Envs(), +code: U32, +tk: U32, +pk: U32, +many: U32, +us: Vs(), +m: Mm.Buffers, +w: Mm.Buffers, +ss: Vs(), +q: Yes(All.tell(qs, code, tk, pk, many)), h: Kp.After(qs, m, Me.St{us, w}, ss)) -> At5(us, ss, code, tk, pk, many):
  match h:
    case Tuple{+a, _}:
      all.tell(qs, code, tk, pk, many, us, w, ss, q, a)

def ends(m: Kp.Ends(), +c: Sh.Code, +n: U32, +b: Bool, +code: U32, +tk: U32, +pk: U32, +many: U32, +xs: Vs(), +u: Mm.Buffers, +us: Vs(), +w: Mm.Buffers, +ss: Vs(), +e: {Roads(c, n, b, code) == m : Kp.Ends()}, +q: Yes(Ends.tell(m, code, tk, pk, many)), +r: {Me.Code.run(c, 0, n, n, xs, u) == Some{Me.St{us, w}} : End()}, +h: Kn.Env.holds(Tz.Env(b, code, Kn.Fact.none{}), xs, u, ss), +o: Kn.Fars.hold(Fk.Fars(), ss), +z: Kn.Side.holds(Tz.Plain.side(), u, ss)) -> At5(us, ss, code, tk, pk, many):
  match m:
    case None{}:
      K.ff(At5(us, ss, code, tk, pk, many), q)
    case Some{+qs}:
      after(qs, code, tk, pk, many, us, u, w, ss, q, K.p2.snd(Kc.All(Sq.Of(c, n, n, xs, u), Tz.Zones(b, Nil{}), ss), Kp.After(qs, u, Me.St{us, w}, ss), Kr.code(c, n, n, [Tz.Env(b, code, Kn.Fact.none{})], Fk.Fars(), Tz.Plain.side(), Tz.Keeps(), 0, Tz.Zones(b, Nil{}), xs, u, ss, Me.St{us, w}, qs, r, e, Inl{h}, o, z)))

def was.sym(+us: Vs(), +ss: Vs(), +i: U32, +k: U32, +x: U32, +e: {Kn.Sum([k], ss) == U32.add(x, 0) : U32}, h: Ip.At(us, ss, i, Ik.Sym(k))) -> Mu.Var(us, i, x):
  match h:
    case Tuple{+y, Tuple{+a, Inl{+p}}}:
      %(Equal.trans(U32, U32.add(Kn.Sum([k], ss), 0), U32.add(U32.add(x, 0), 0), x, Equal.cong(U32, U32, z => U32.add(z, 0), Kn.Sum([k], ss), U32.add(x, 0), e), Equal.sym(U32, x, U32.add(U32.add(x, 0), 0), Is.sym(x)))) : Mu.Var(us, i, _)
      %p : Mu.Var(us, i, _)
      a
    case Tuple{+y, Tuple{_, Inr{no}}}:
      Empty.absurd(Mu.Var(us, i, x), no)

def last(+t: U32, +c: U32, +tk: U32, +pk: U32, +many: U32, +to: U32, +d: U32, +us: Vs(), +w: Mm.Buffers, +s: Me.St, +ss: Vs(), +e1: {Kn.Sum([tk], ss) == U32.add(to, 0) : U32}, +e2: {Kn.Sum([pk], ss) == U32.add(d, 0) : U32}, +q: Yes(U32.is_ne(many, 0)), +o: Yes(Mu.Is.op(c)), h: At5(us, ss, c, tk, pk, many), +n: Mu.Next(To.Tested(), t, us, w, s)) -> Mu.Gives(t, Mu.Spot(to, d), many):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+m, Tuple{+k, Tuple{+x, Tuple{+hx, _}}}}}}:
      Mu.tested(t, us, w, s, to, d, many, x, c, was.sym(us, ss, Ma.To(), tk, to, e1, a), was.sym(us, ss, Ma.PD(), pk, d, e2, b), Ip.was.num(us, ss, Ma.Many.var(), many, m), hx, Ip.was.num(us, ss, Ma.Code(), c, k), q, o, n)

def gives(+c: Sh.Code, +n: U32, +b: Bool, +m: Bool, +o: Ma.Op, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s0: Me.St, +tk: U32, +pk: U32, +many: U32, +to: U32, +d: U32, +e1: {Kn.Sum([tk], St.Syms(two, fp, alt, pd, pe, 0, 0)) == U32.add(to, 0) : U32}, +e2: {Kn.Sum([pk], St.Syms(two, fp, alt, pd, pe, 0, 0)) == U32.add(d, 0) : U32}, +q: Yes(U32.is_ne(many, 0)), +k: Yes(Mu.Is.op(Tz.Code.of(m, o))), +y: Yes(Told(c, n, b, Tz.Code.of(m, o), tk, pk, many)),
  +r: L.Room(xs), +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, o), xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +f: Kn.Fars.hold(Fk.Fars(), St.Syms(two, fp, alt, pd, pe, 0, 0)), h: Cut(c, n, xs, u, Gr.U(two))) -> Mu.Gives(Gr.U(two), Mu.Spot(to, d), many):
  match h:
    case Tuple{+us, Tuple{+w, Tuple{+s, Tuple{+r1, +nx}}}}:
      +ss = {St.Syms(two, fp, alt, pd, pe, 0, 0) : Vs()}
      last(Gr.U(two), Tz.Code.of(m, o), tk, pk, many, to, d, us, w, s, ss, e1, e2, q, k,
        ends(Roads(c, n, b, Tz.Code.of(m, o)), c, n, b, Tz.Code.of(m, o), tk, pk, many, xs, u, us, w, ss, {==}, y, r1, (St.vars(b, two, fp, alt, pd, pe, Tz.Code.of(m, o), 0, 0, Kn.Fact.none{}, xs, r, st, Ip.free(xs, ss, Ma.XL(), r, {==})), Unit{}), f, St.plain.side(two, fp, alt, pd, pe, 0, 0, u, g)), nx)

# Each operation
# --------------

# a goto to a function that takes what it gets
def Jumping() -> Sh.Code:
  Ma.Let(Ma.RL(), Ma.Y(), Ma.Let(Ma.RH(), Ma.YH(), Ma.Jump(Ma.X(), Ma.K(1))))

def is.new(b: Bool, m: Bool) -> Yes(Told(Ma.Op.code(Ma.Op.new{}), Ma.Op.number(Ma.Op.new{}), b, Tz.Code.of(m, Ma.Op.new{}), 9, 11, 1)):
  match b m:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def is.flat_get(b: Bool, m: Bool) -> Yes(Told(Ma.Op.code(Ma.Op.flat_get{}), Ma.Op.number(Ma.Op.flat_get{}), b, Tz.Code.of(m, Ma.Op.flat_get{}), 9, 11, 1)):
  match b m:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def is.jump_one(b: Bool, m: Bool) -> Yes(Told(Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.number(Ma.Op.jump_one{}), b, Tz.Code.of(m, Ma.Op.jump_one{}), 10, 12, 1)):
  match b m:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def is.jump_two(b: Bool, m: Bool) -> Yes(Told(Ma.Op.code(Ma.Op.jump_two{}), Ma.Op.number(Ma.Op.jump_two{}), b, Tz.Code.of(m, Ma.Op.jump_two{}), 10, 12, 2)):
  match b m:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def is.goto_one(b: Bool, m: Bool) -> Yes(Told(Jumping(), Ma.Op.number(Ma.Op.goto_one{}), b, Tz.Code.of(m, Ma.Op.goto_one{}), 10, 12, 1)):
  match b m:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def is.op.new(m: Bool) -> Yes(Mu.Is.op(Tz.Code.of(m, Ma.Op.new{}))):
  match m:
    case True{}:
      {==}
    case False{}:
      {==}

def is.op.flat_get(m: Bool) -> Yes(Mu.Is.op(Tz.Code.of(m, Ma.Op.flat_get{}))):
  match m:
    case True{}:
      {==}
    case False{}:
      {==}

def is.op.jump_one(m: Bool) -> Yes(Mu.Is.op(Tz.Code.of(m, Ma.Op.jump_one{}))):
  match m:
    case True{}:
      {==}
    case False{}:
      {==}

def is.op.jump_two(m: Bool) -> Yes(Mu.Is.op(Tz.Code.of(m, Ma.Op.jump_two{}))):
  match m:
    case True{}:
      {==}
    case False{}:
      {==}

def is.op.goto_one(m: Bool) -> Yes(Mu.Is.op(Tz.Code.of(m, Ma.Op.goto_one{}))):
  match m:
    case True{}:
      {==}
    case False{}:
      {==}

# LEMMA
def new(+b: Bool, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +r: L.Room(xs), +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.new{}), xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +f: Kn.Fars.hold(Fk.Fars(), St.Syms(two, fp, alt, pd, pe, 0, 0)), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.new{})} : Maybe<&2, U32>}, h: Mu.Next(Ks.Turn.sw(), Gr.U(two), xs, u, s)) -> Mu.Gives(Gr.U(two), Mu.Spot(fp, pd), 1):
  gives(Ma.Op.code(Ma.Op.new{}), Ma.Op.number(Ma.Op.new{}), b, m, Ma.Op.new{}, two, fp, alt, pd, pe, xs, u, s, 9, 11, 1, fp, pd, {==}, {==}, {==}, is.op.new(m), is.new(b, m), r, st, g, f, cut(xs, u, Ma.Op.number(Ma.Op.new{}), Ma.Op.new{}, s, Gr.U(two), e, {==}, h))

# LEMMA
def flat_get(+b: Bool, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +r: L.Room(xs), +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.flat_get{}), xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +f: Kn.Fars.hold(Fk.Fars(), St.Syms(two, fp, alt, pd, pe, 0, 0)), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.flat_get{})} : Maybe<&2, U32>}, h: Mu.Next(Ks.Turn.sw(), Gr.U(two), xs, u, s)) -> Mu.Gives(Gr.U(two), Mu.Spot(fp, pd), 1):
  gives(Ma.Op.code(Ma.Op.flat_get{}), Ma.Op.number(Ma.Op.flat_get{}), b, m, Ma.Op.flat_get{}, two, fp, alt, pd, pe, xs, u, s, 9, 11, 1, fp, pd, {==}, {==}, {==}, is.op.flat_get(m), is.flat_get(b, m), r, st, g, f, cut(xs, u, Ma.Op.number(Ma.Op.flat_get{}), Ma.Op.flat_get{}, s, Gr.U(two), e, {==}, h))

# LEMMA
def jump_one(+b: Bool, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +r: L.Room(xs), +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.jump_one{}), xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +f: Kn.Fars.hold(Fk.Fars(), St.Syms(two, fp, alt, pd, pe, 0, 0)), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.jump_one{})} : Maybe<&2, U32>}, h: Mu.Next(Ks.Turn.sw(), Gr.U(two), xs, u, s)) -> Mu.Gives(Gr.U(two), Mu.Spot(alt, pe), 1):
  gives(Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.number(Ma.Op.jump_one{}), b, m, Ma.Op.jump_one{}, two, fp, alt, pd, pe, xs, u, s, 10, 12, 1, alt, pe, {==}, {==}, {==}, is.op.jump_one(m), is.jump_one(b, m), r, st, g, f, cut(xs, u, Ma.Op.number(Ma.Op.jump_one{}), Ma.Op.jump_one{}, s, Gr.U(two), e, {==}, h))

# LEMMA
def jump_two(+b: Bool, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +r: L.Room(xs), +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.jump_two{}), xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +f: Kn.Fars.hold(Fk.Fars(), St.Syms(two, fp, alt, pd, pe, 0, 0)), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.jump_two{})} : Maybe<&2, U32>}, h: Mu.Next(Ks.Turn.sw(), Gr.U(two), xs, u, s)) -> Mu.Gives(Gr.U(two), Mu.Spot(alt, pe), 2):
  gives(Ma.Op.code(Ma.Op.jump_two{}), Ma.Op.number(Ma.Op.jump_two{}), b, m, Ma.Op.jump_two{}, two, fp, alt, pd, pe, xs, u, s, 10, 12, 2, alt, pe, {==}, {==}, {==}, is.op.jump_two(m), is.jump_two(b, m), r, st, g, f, cut(xs, u, Ma.Op.number(Ma.Op.jump_two{}), Ma.Op.jump_two{}, s, Gr.U(two), e, {==}, h))

def Test() -> Sh.Exp:
  Ma.Eq(Sh.Exp.at{3, Ma.X()}, Ma.V(Ma.PD()))

def jumping(+n: U32, +xs: Vs(), +u: Mm.Buffers, +us: Vs(), +w: Mm.Buffers, +e: {Me.Exp.eval(Test(), 0, xs, u) == Some{1} : Maybe<&2, U32>}, +r: {Me.Code.run(Ma.Op.code(Ma.Op.goto_one{}), 0, n, n, xs, u) == Some{Me.St{us, w}} : End()}) -> {Me.Code.run(Jumping(), 0, n, n, xs, u) == Some{Me.St{us, w}} : End()}:
  %Wd.end(Me.Code.run(Jumping(), 0, n, n, xs, u)) : {_ == Some{Me.St{us, w}} : End()}
  %e : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(End(), U32.is_ne(y, 0), Me.Code.run(Jumping(), 0, n, n, xs, u), Me.Code.run(Ma.Stop(Ma.K(6)), 0, n, n, xs, u)), ws => cs => Some{Me.St{ws, cs}})) == Some{Me.St{us, w}} : End()}
  r

def cut.jump(+n: U32, +xs: Vs(), +u: Mm.Buffers, +t: U32, +e: {Me.Exp.eval(Test(), 0, xs, u) == Some{1} : Maybe<&2, U32>}, h: Cut(Ma.Op.code(Ma.Op.goto_one{}), n, xs, u, t)) -> Cut(Jumping(), n, xs, u, t):
  match h:
    case Tuple{+us, Tuple{+w, Tuple{+s, Tuple{+r1, +nx}}}}:
      (us, (w, (s, (jumping(n, xs, u, us, w, e, r1), nx))))

# LEMMA
def goto_one(+b: Bool, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +r: L.Room(xs), +st: St.Stands(b, two, fp, alt, pd, pe, Tz.Code.of(m, Ma.Op.goto_one{}), xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +f: Kn.Fars.hold(Fk.Fars(), St.Syms(two, fp, alt, pd, pe, 0, 0)), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{Ma.Op.number(Ma.Op.goto_one{})} : Maybe<&2, U32>}, +y: {Me.Exp.eval(Test(), 0, xs, u) == Some{1} : Maybe<&2, U32>}, h: Mu.Next(Ks.Turn.sw(), Gr.U(two), xs, u, s)) -> Mu.Gives(Gr.U(two), Mu.Spot(alt, pe), 1):
  gives(Jumping(), Ma.Op.number(Ma.Op.goto_one{}), b, m, Ma.Op.goto_one{}, two, fp, alt, pd, pe, xs, u, s, 10, 12, 1, alt, pe, {==}, {==}, {==}, is.op.goto_one(m), is.goto_one(b, m), r, st, g, f, cut.jump(Ma.Op.number(Ma.Op.goto_one{}), xs, u, Gr.U(two), y, cut(xs, u, Ma.Op.number(Ma.Op.goto_one{}), Ma.Op.goto_one{}, s, Gr.U(two), e, {==}, h)))
