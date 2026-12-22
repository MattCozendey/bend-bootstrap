# Naive: what the code of a leaf and of a variable's argument does
# ================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./vals.bend as V
import ./ops.bend as O
import ./pick.bend as P
import ./nodes.bend as N

# The pending list with no pair
# -----------------------------

# p2 is the pending list p of ds, with no pair in one entry
def ArgsOk(ds: List<&2, Nv.Pend>, -p: Cd.Val, -p2: Cd.Val) -> Data:
  match ds:
    case Nil{}:
      {p == p2 : Cd.Val}
    case Con{Nv.Pend.two{_}, _}:
      Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Cd.Val, a => Sigma<&2, &2, Cd.Val, b => Sigma<&2, &2, Cd.Val, r =>
        K.P2({Cd.Val.con{Cd.Val.tup{q, a, b}, r} == p : Cd.Val}, {N.ar(Cd.Quan.is_dead(q), a, N.ar(False{}, b, r)) == p2 : Cd.Val})>>>>
    case Con{Nv.Pend.arg{_}, _}:
      {p == p2 : Cd.Val}
    case Con{Nv.Pend.field{_}, _}:
      {p == p2 : Cd.Val}
    case Con{Nv.Pend.fields{_, _}, _}:
      {p == p2 : Cd.Val}

def tr.none(-kd: List<&2, Cd.Def>, -X0: Cd.Val, +X: Cd.Val, -ops: List<&2, Nv.Op>, -p: Cd.Atom, -v: Cd.Val, -w: Cd.Val, -n: Nat,
  he: O.Ex(ops, kd, X0, X), hn: {V.len(X) == n : Nat}, hp: {Cd.Atom.val(kd, X, p) == Some{v} : Maybe<&2, Cd.Val>}, e: {v == w : Cd.Val}) ->
  O.Tr(kd, X0, X, Nv.Ops{ops, p, n}, w):
  %e : O.Tr(kd, X0, X, Nv.Ops{ops, p, n}, _)
  (X, he, V.ext.refl(X), hp, hn)

def lget(W: List<&2, Cd.Val>, i: Nat) -> Maybe<&2, Cd.Val>:
  match W i:
    case Nil{} _:
      None{}
    case Con{w, _} 0n:
      Some{w}
    case Con{_, ws} 1n+j:
      lget(ws, j)

# the values W come after the n values of X
def win(W: List<&2, Cd.Val>, i: Nat, +X: Cd.Val, +n: Nat, -v: Cd.Val, +hn: {V.len(X) == n : Nat}, h: {lget(W, i) == Some{v} : Maybe<&2, Cd.Val>}) ->
  {Cd.Val.at(V.snocs(W, X), Nat.add(i, n)) == Some{v} : Maybe<&2, Cd.Val>}:
  match W i:
    case Nil{} j:
      V.some.no({Cd.Val.at(X, Nat.add(j, n)) == Some{v} : Maybe<&2, Cd.Val>}, v, h)
    case Con{+w, +ws} 0n:
      V.atom.snocs(ws, Nil{}, Cd.Val.snoc(X, w), Cd.Atom.loc{n}, v,
        (%h : {Cd.Val.at(Cd.Val.snoc(X, w), n) == _ : Maybe<&2, Cd.Val>}; V.at.new2(X, w, n, hn) : {Cd.Val.at(Cd.Val.snoc(X, w), n) == Some{v} : Maybe<&2, Cd.Val>}))
    case Con{+w, +ws} 1n++j:
      %K.add_succ(j, n) : {Cd.Val.at(V.snocs(ws, Cd.Val.snoc(X, w)), _) == Some{v} : Maybe<&2, Cd.Val>}
      win(ws, j, Cd.Val.snoc(X, w), 1n+n, v, V.len.snoc2(X, w, n, hn), h)

def len.win(W: List<&2, Cd.Val>, +X: Cd.Val, +n: Nat, hn: {V.len(X) == n : Nat}) -> {V.len(V.snocs(W, X)) == Nat.add(List.length(&2, Cd.Val, W), n) : Nat}:
  match W:
    case Nil{}:
      hn
    case Con{+w, +ws}:
      %K.add_succ(List.length(&2, Cd.Val, ws), n) : {V.len(V.snocs(ws, Cd.Val.snoc(X, w))) == _ : Nat}
      len.win(ws, Cd.Val.snoc(X, w), 1n+n, V.len.snoc2(X, w, n, hn))

# the pending list of the arguments, from the atom p
def tr.two(+t: Bool, +rest: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +X0: Cd.Val, +X: Cd.Val, +p: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>,
  +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +r: Cd.Val,
  he: O.Ex(ops, kd, X0, X), +hn: {V.len(X) == n : Nat}, hp: {Cd.Atom.val(kd, X, p) == Some{Cd.Val.con{Cd.Val.tup{q, a, b}, r}} : Maybe<&2, Cd.Val>}) ->
  O.Tr(kd, X0, X, Nv.Pend.args.ops(Con{Nv.Pend.two{t}, rest}, p, n, ops), N.ar(Cd.Quan.is_dead(q), a, N.ar(False{}, b, r))):
  +f = N.fl(Cd.Quan.is_dead(q))
  +pr = {Cd.Val.tup{q, a, b} : Cd.Val}
  +c5 = {Cd.Val.con{b, r} : Cd.Val}
  +c6 = {Cd.Val.con{N.fl(False{}), c5} : Cd.Val}
  +c7 = {Cd.Val.con{a, c6} : Cd.Val}
  +c8 = {Cd.Val.con{f, c7} : Cd.Val}
  (V.snocs([pr, r, f, a, b, c5, c6, c7, c8], X),
    (V.snocs([pr, r, f, a, b, c5, c6, c7], X),
      (V.snocs([pr, r, f, a, b, c5, c6], X),
        (V.snocs([pr, r, f, a, b, c5], X),
          (V.snocs([pr, r, f, a, b], X),
            (V.snocs([pr, r], X),
              (X, he, (pr, r, hp, {==})),
              (q, a, b, win([pr, r], 0n, X, n, pr, hn, {==}), {==})),
            (b, r, win([pr, r, f, a, b], 4n, X, n, b, hn, {==}), win([pr, r, f, a, b], 1n, X, n, r, hn, {==}), {==})),
          (N.fl(False{}), c5, {==}, win([pr, r, f, a, b, c5], 5n, X, n, c5, hn, {==}), {==})),
        (a, c6, win([pr, r, f, a, b, c5, c6], 3n, X, n, a, hn, {==}), win([pr, r, f, a, b, c5, c6], 6n, X, n, c6, hn, {==}), {==})),
      (f, c7, win([pr, r, f, a, b, c5, c6, c7], 2n, X, n, f, hn, {==}), win([pr, r, f, a, b, c5, c6, c7], 7n, X, n, c7, hn, {==}), {==})),
    ([pr, r, f, a, b, c5, c6, c7, c8], {==}),
    win([pr, r, f, a, b, c5, c6, c7, c8], 8n, X, n, c8, hn, {==}),
    len.win([pr, r, f, a, b, c5, c6, c7, c8], X, n, hn))

def tr.args(ds: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +X0: Cd.Val, +X: Cd.Val, +p: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, -v: Cd.Val, -w: Cd.Val,
  he: O.Ex(ops, kd, X0, X), +hn: {V.len(X) == n : Nat}, hp: {Cd.Atom.val(kd, X, p) == Some{v} : Maybe<&2, Cd.Val>}, h: ArgsOk(ds, v, w)) ->
  O.Tr(kd, X0, X, Nv.Pend.args.ops(ds, p, n, ops), w):
  match ds:
    case Nil{}:
      tr.none(kd, X0, X, ops, p, v, w, n, he, hn, hp, h)
    case Con{Nv.Pend.two{+t}, +rest}:
      (+q, +a, +b, +r, e, g) = h
      %g : O.Tr(kd, X0, X, Nv.Pend.args.ops(Con{Nv.Pend.two{t}, rest}, p, n, ops), _)
      tr.two(t, rest, kd, X0, X, p, n, ops, q, a, b, r, he, hn,
        Equal.trans(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, p), Some{v}, Some{Cd.Val.con{Cd.Val.tup{q, a, b}, r}}, hp,
          (%e : {Some{_} == Some{Cd.Val.con{Cd.Val.tup{q, a, b}, r}} : Maybe<&2, Cd.Val>}; {==} : {Some{v} == Some{Cd.Val.con{Cd.Val.tup{q, a, b}, r}} : Maybe<&2, Cd.Val>})))
    case Con{Nv.Pend.arg{_}, _}:
      tr.none(kd, X0, X, ops, p, v, w, n, he, hn, hp, h)
    case Con{Nv.Pend.field{_}, _}:
      tr.none(kd, X0, X, ops, p, v, w, n, he, hn, hp, h)
    case Con{Nv.Pend.fields{_, _}, _}:
      tr.none(kd, X0, X, ops, p, v, w, n, he, hn, hp, h)

# Leaves
# ------

def leaf.tr(+Z: Cd.Val, o: Nv.Ops, +t: Bool, +c: Cd.Code, +kd: List<&2, Cd.Def>, +E: Cd.Val, +p: Cd.Val, +w: Cd.Val, +fs: List<&2, Cd.Frame>,
  h: O.Tr(kd, N.en2(Z, E, p), N.en2(Z, E, p), o, w)) ->
  K.KR1(kd, N.St(Nv.Pend.leaf.of(o, t, c), N.en2(Z, E, p), fs), N.St(c, P.en1(E), Con{Cd.Frame{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(w)}, fs})):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      (+Y, he, +hx, ha, hn) = h
      +X = N.en2(Z, E, p)
      +f = {Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}} : Cd.Code}
      +c2 = {Cd.Code.cut{[Nv.Atom.e()], c} : Cd.Code}
      +fs2 = {Con{Cd.Frame{f, P.en1(w)}, fs} : List<&2, Cd.Frame>}
      K.kr.trans2(kd, N.St(Nv.Ops.code(ops, Cd.Code.push{f, [x], c2}), X, fs), N.St(Cd.Code.push{f, [x], c2}, Y, fs), N.St(c, P.en1(E), fs2),
        O.ex.run(ops, kd, X, Y, Cd.Code.push{f, [x], c2}, fs, he),
        K.kr.trans1(kd, N.St(Cd.Code.push{f, [x], c2}, Y, fs), N.St(c2, Y, fs2), N.St(c, P.en1(E), fs2),
          (0n, P.push.run(f, x, c2, kd, Y, w, fs, ha)),
          (1n, P.enter.run(Nil{}, None{}, Cd.Val.nil{}, kd, Y, Nv.Atom.e(), Nv.Atom.p(), c, E, Cd.Val.nil{}, fs2, V.atom.ext(kd, X, Y, Nv.Atom.e(), E, hx, {==}), {==}))))

# a term that takes no argument apart, with the pending list p
def leaf.run(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +d: Nv.Pend, +rest: List<&2, Nv.Pend>, o: Nv.Out, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +p: Cd.Val, +w: Cd.Val, +fs: List<&2, Cd.Frame>,
  h: ArgsOk(Con{d, rest}, p, w)) ->
  K.KR1(kd, N.St(Nv.Out.code(Nv.Out.leaf(Con{d, rest}, me, o)), N.en2(Z, P.pick(N.ms(Nv.Out.leaf(Con{d, rest}, me, o)), vs), p), fs),
    N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), Con{Cd.Frame{Cd.Code.apply{Nv.Pend.is_raw(Con{d, rest}), Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(w)}, fs})):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      +E = P.pick(s, vs)
      leaf.tr(Z, Nv.Pend.args.ops(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}), Nv.Pend.is_raw(Con{d, rest}), c, kd, E, p, w, fs,
        tr.args(Con{d, rest}, kd, N.en2(Z, E, p), N.en2(Z, E, p), Nv.Atom.p(), 3n, Nil{}, p, w, {==}, {==}, {==}, h))

# the same in a def's case tree, when no argument is left
def leaf.tree(+k: List<&2, Word(8n)>, +Z: Cd.Val, o: Nv.Out, +kd: List<&2, Cd.Def>, +vs: Cd.Val, +p: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, N.St(Nv.Out.code(Nv.Out.leaf(Nil{}, Some{k}, o)), N.en2(Z, P.pick(N.ms(Nv.Out.leaf(Nil{}, Some{k}, o)), vs), p), fs), N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), vs)), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (0n, {==})

# A variable as an argument
# -------------------------

def enter.arg(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +x: Cd.Atom, +ds: List<&2, Nv.Pend>, +c: Cd.Code,
  +kd: List<&2, Cd.Def>, +X0: Cd.Val, +X1: Cd.Val, +xv: Cd.Val, +w: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  h: O.Tr(kd, X0, X1, o, w), hx: {Cd.Atom.val(kd, X1, x) == Some{xv} : Maybe<&2, Cd.Val>},
  hE: {Cd.Atom.val(kd, X1, Nv.Atom.e()) == Some{P.pick(Nv.Mask.or(s, v), vs)} : Maybe<&2, Cd.Val>}, hz: {Cd.Atom.val(kd, X1, Nv.Atom.all()) == Some{Z} : Maybe<&2, Cd.Val>}) ->
  K.KR1(kd, N.St(Nv.Call.arg.enter(me, o, dead, s, v, x, ds, c), X0, fs), N.St(c, P.env2(ds, me, Z, P.pick(s, vs), N.ar(dead, xv, w)), fs)):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      (+Y, he, +hy, hp, hn0) = h
      +hn = {hn0 : {V.len(Y) == n : Nat}}
      +l1 = {Cd.Val.con{xv, w} : Cd.Val}
      +l2 = {Cd.Val.con{N.fl(dead), l1} : Cd.Val}
      +Y1 = Cd.Val.snoc(Y, l1)
      +Y2 = Cd.Val.snoc(Y1, l2)
      +ops2 = {Con{Nv.Op.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}}, Con{Nv.Op.con{x, p}, ops}} : List<&2, Nv.Op>}
      +c2 = Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c)
      +hn1 = V.len.snoc2(Y, l1, n, hn)
      +hE1 = V.atom.old(kd, Y, Nv.Atom.e(), l1, P.pick(Nv.Mask.or(s, v), vs), V.atom.ext(kd, X1, Y, Nv.Atom.e(), P.pick(Nv.Mask.or(s, v), vs), hy, hE))
      +hz1 = V.atom.old(kd, Y, Nv.Atom.all(), l1, Z, V.atom.ext(kd, X1, Y, Nv.Atom.all(), Z, hy, hz))
      +go = O.ex.run(ops, kd, X0, Y, Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}}, fs, he)
      K.kr.trans2(kd, N.St(Nv.Ops.code(ops, Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}}), X0, fs),
        N.St(Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}}, Y, fs), N.St(c, P.env2(ds, me, Z, P.pick(s, vs), l2), fs), go,
        K.kr.trans1(kd, N.St(Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}}, Y, fs), N.St(Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}, Y1, fs),
          N.St(c, P.env2(ds, me, Z, P.pick(s, vs), l2), fs),
          (0n, O.op.run(kd, Nv.Op.con{x, p}, Y, Y1, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}, fs, (xv, w, V.atom.ext(kd, X1, Y, x, xv, hy, hx), hp, {==}))),
          K.kr.trans(kd, N.St(Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}, Y1, fs), N.St(c2, Y2, fs), N.St(c, P.env2(ds, me, Z, P.pick(s, vs), l2), fs),
            (1n, O.op.run(kd, Nv.Op.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}}, Y1, Y2, c2, fs, (N.fl(dead), l1, {==}, V.at.new2(Y, l1, n, hn), {==}))),
            P.trim.run(me, Z, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c, kd, Y2, vs, l2, fs, V.len.snoc2(Y1, l2, 1n+n, hn1),
              V.atom.old(kd, Y1, Nv.Atom.e(), l2, P.pick(Nv.Mask.or(s, v), vs), hE1), N.pv.mk(ds, me, Z, kd, Y2, Cd.Atom.loc{1n+n}, l2, (V.at.new2(Y1, l2, 1n+n, hn1), V.atom.old(kd, Y1, Nv.Atom.all(), l2, Z, hz1)))))))

def found.arg(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, +c: Cd.Code,
  +kd: List<&2, Cd.Def>, +X0: Cd.Val, +xv: Cd.Val, +p: Cd.Val, +w: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>,
  h: O.Tr(kd, X0, X0, o, xv), +hE: {Cd.Atom.val(kd, X0, Nv.Atom.e()) == Some{P.pick(Nv.Mask.or(s, v), vs)} : Maybe<&2, Cd.Val>},
  hp: {Cd.Atom.val(kd, X0, Nv.Atom.p()) == Some{p} : Maybe<&2, Cd.Val>}, hz: {Cd.Atom.val(kd, X0, Nv.Atom.all()) == Some{Z} : Maybe<&2, Cd.Val>}, ha: ArgsOk(ds, p, w)) ->
  K.KR1(kd, N.St(Nv.Call.arg.found(me, o, dead, s, v, t, ds, c), X0, fs), N.St(c, N.en2(Z, P.pick(s, vs), N.ar(dead, xv, w)), fs)):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      (+X, he, +hx, hv, hn) = h
      enter.arg(me, Z, Nv.Pend.args.ops(ds, Nv.Atom.p(), n, ops), dead, s, v, x, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, c, kd, X0, X, xv, w, vs, fs,
        tr.args(ds, kd, X0, X, Nv.Atom.p(), n, ops, p, w, he, hn, V.atom.ext(kd, X0, X, Nv.Atom.p(), p, hx, hp), ha), hv,
        V.atom.ext(kd, X0, X, Nv.Atom.e(), P.pick(Nv.Mask.or(s, v), vs), hx, hE), V.atom.ext(kd, X0, X, Nv.Atom.all(), Z, hx, hz))

# the value of a variable, when it has a binder
def argv(v: Maybe<&2, Nat>, vs: Cd.Val) -> Cd.Val:
  match v:
    case Some{i}:
      P.nthv(i, vs)
    case None{}:
      Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}

def or_nil(s: List<&2, Bool>) -> {Nv.Mask.or(s, Nil{}) == s : List<&2, Bool>}:
  match s:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# App q f x, when f takes the variable x: the code of f, with x in front of
# the pending list
def arg.run(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, v: Maybe<&2, Nat>, +dead: Bool, +s: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, +c: Cd.Code,
  +kd: List<&2, Cd.Def>, +vs: Cd.Val, +p: Cd.Val, +w: Cd.Val, +fs: List<&2, Cd.Frame>, ha: ArgsOk(ds, p, w)) ->
  K.KR1(kd, N.St(Nv.Call.arg.code(me, v, dead, s, t, ds, c), N.en2(Z, P.pick(Nv.Call.arg.needs(v, s), vs), p), fs),
    N.St(c, N.en2(Z, P.pick(s, vs), N.ar(dead, argv(v, vs), w)), fs)):
  match v:
    case Some{+i}:
      +one = Nv.Mask.one(i)
      +l = P.pick(Nv.Mask.or(s, one), vs)
      +X0 = N.en2(Z, l, p)
      found.arg(me, Z, Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), dead, s, one, t, ds, c, kd, X0, P.nthv(i, vs), p, w, vs, fs,
        P.tr.entry(Nv.Mask.rank(s, i), kd, X0, X0, Nv.Atom.e(), l, P.nthv(i, vs), 3n, Nil{}, {==}, {==}, {==}, P.nth.pick(s, i, vs)),
        {==}, {==}, {==}, ha)
    case None{}:
      +l = P.pick(s, vs)
      +X0 = N.en2(Z, l, p)
      found.arg(me, Z, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, s, Nil{}, t, ds, c, kd, X0, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, p, w, vs, fs,
        (X0, {==}, V.ext.refl(X0), {==}, {==}),
        (%Equal.sym(List<&2, Bool>, Nv.Mask.or(s, Nil{}), s, or_nil(s)) : {Cd.Atom.val(kd, X0, Nv.Atom.e()) == Some{P.pick(_, vs)} : Maybe<&2, Cd.Val>};
          {==} : {Cd.Atom.val(kd, X0, Nv.Atom.e()) == Some{P.pick(Nv.Mask.or(s, Nil{}), vs)} : Maybe<&2, Cd.Val>}),
        {==}, {==}, ha)

# Closures
# --------

# the value of a function whose code with one argument is o
def clov(+dead: Bool, +o: Nv.Out, vs: Cd.Val) -> Cd.Val:
  Cd.Val.fun{dead, Nv.Fun.code(dead, Nv.Out.code(o)), P.en1(P.pick(N.ms(o), vs))}

def arg0() -> List<&2, Nv.Pend>:
  [Nv.Pend.arg{False{}}]

def clo.lam(+q: Bk.Quan, o: Nv.Out, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, N.St(Nv.Out.code(Nv.Lam.out(None{}, Nil{}, q, o)), P.en1(P.pick(N.ms(Nv.Lam.out(None{}, Nil{}, q, o)), vs)), fs),
    Cd.Step.ret(clov(Cd.Quan.is_dead(q), Nv.Lam.out(None{}, arg0(), q, o), vs), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (1n, {==})

def clo.prj(o: Nv.Out, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, N.St(Nv.Out.code(Nv.Prj.out(None{}, Nil{}, o)), P.en1(P.pick(N.ms(Nv.Prj.out(None{}, Nil{}, o)), vs)), fs),
    Cd.Step.ret(clov(False{}, Nv.Prj.out(None{}, arg0(), o), vs), fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (1n, {==})

def clo.mat(+m: Nv.Mode, +k: List<&2, Word(8n)>, h: Nv.Out, d: Nv.Out, -kd: List<&2, Cd.Def>, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, N.St(Nv.Out.code(Nv.Mat.out(None{}, Nil{}, m, k, h, d)), P.en1(P.pick(N.ms(Nv.Mat.out(None{}, Nil{}, m, k, h, d)), vs)), fs),
    Cd.Step.ret(clov(False{}, Nv.Mat.out(None{}, arg0(), m, k, h, d), vs), fs)):
  match h d:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (1n, {==})

def bool.eq.t(a: Bool, b: Bool, h: {Cd.Bool.is_eq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def call.go(-kd: List<&2, Cd.Def>, dead: Bool, +c: Cd.Code, +E: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, Cd.Step.app(kd, dead, Cd.Val.fun{dead, Nv.Fun.code(dead, c), P.en1(E)}, x, fs), N.St(c, N.en2(Cd.Val.nil{}, E, N.ar(dead, x, Cd.Val.nil{})), fs)):
  match dead:
    case True{}:
      (2n, {==})
    case False{}:
      (2n, {==})

# a call of a function
def call.run(-kd: List<&2, Cd.Def>, +d: Bool, +dead: Bool, +o: Nv.Out, +vs: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>, h: {Cd.Bool.is_eq(d, dead) == True{} : Bool}) ->
  K.KR1(kd, Cd.Step.app(kd, d, clov(dead, o, vs), x, fs), N.St(Nv.Out.code(o), N.en2(Cd.Val.nil{}, P.pick(N.ms(o), vs), N.ar(d, x, Cd.Val.nil{})), fs)):
  %bool.eq.t(d, dead, h) : K.KR1(kd, Cd.Step.app(kd, d, clov(_, o, vs), x, fs), N.St(Nv.Out.code(o), N.en2(Cd.Val.nil{}, P.pick(N.ms(o), vs), N.ar(d, x, Cd.Val.nil{})), fs))
  call.go(kd, d, Nv.Out.code(o), P.pick(N.ms(o), vs), x, fs)

def call.bad(-kd: List<&2, Cd.Def>, d: Bool, dead: Bool, -f: Cd.Code, -vs: Cd.Val, -x: Cd.Val, -fs: List<&2, Cd.Frame>, h: {Cd.Bool.is_eq(d, dead) == False{} : Bool}) ->
  {Cd.Step.app(kd, d, Cd.Val.fun{dead, f, vs}, x, fs) == Cd.Step.stuck{} : Cd.Step}:
  %Equal.sym(Bool, Cd.Bool.is_eq(d, dead), False{}, h) : {Cd.Step.if(_, Cd.State{f, Cd.Val.snoc(vs, x), fs}) == Cd.Step.stuck{} : Cd.Step}
  {==}

# Partial applications
# --------------------

# a node of the case tree of k that finds no argument ends with the def k on the
# arguments Z
def wait.run(+k: List<&2, Word(8n)>, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, -kd: List<&2, Cd.Def>, +E: Cd.Val, +Z: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, N.St(Nv.Out.code(Nv.Fun.out(Nil{}, Some{k}, dead, s, c)), N.en2(Z, E, Cd.Val.nil{}), fs), Cd.Step.ret(Cd.Val.pap{k, dead, Z}, fs)):
  (2n, {==})

# and it goes on when there is one
def more.run(+k: List<&2, Word(8n)>, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, -kd: List<&2, Cd.Def>, +E: Cd.Val, +a: Cd.Val, +b: Cd.Val, +Z: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  K.KR1(kd, N.St(Nv.Out.code(Nv.Fun.out(Nil{}, Some{k}, dead, s, c)), N.en2(Z, E, Cd.Val.con{a, b}), fs), N.St(c, N.en2(Z, E, Cd.Val.con{a, b}), fs)):
  (0n, {==})
