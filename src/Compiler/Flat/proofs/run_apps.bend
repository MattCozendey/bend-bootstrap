# flat: the shapes in App
# =======================

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Drive/proofs/tab_kit.bend as B
import ./specs.bend as Ps
import ../../Drive/impl.bend as Dr
import ./run_kind.bend as K
import ./run_less.bend as L
import ./run_mono.bend as Mo
import ./run_mask.bend as M
import ./run_ops.bend as O
import ./run_codes.bend as C
import ./run_outs.bend as Ou
import ./run_nodes.bend as N

# A variable that is an argument
# ------------------------------

# a value in front of the arguments ps
def arg.size(ps: List<&2, Nv.Pend>, -t: Bool, -x: K.Sh, -p: K.Sh, -d: List<&2, Word(8n)>, hx: K.True(K.Sh.is_term(Some{x})), hp: L.Le(K.Sh.list{C.cnt(ps)}, p)) ->
  L.Le(K.Sh.list{C.cnt(Con{Nv.Pend.arg{t}, ps})}, K.Sh.con{K.Sh.lab{d}, K.Sh.con{x, p}}):
  match ps:
    case Nil{}:
      ({==}, (hx, hp))
    case Con{_, _}:
      ({==}, (hx, hp))

def ops.noret(ops: List<&2, Nv.Op>, +c: Cd.Code, h: C.NoRet(c)) -> C.NoRet(Nv.Ops.code(ops, c)):
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, +rest}:
      ops.noret(rest, Cd.Code.open{a, c}, Unit{})
    case Con{Nv.Op.con{+a, +b}, +rest}:
      ops.noret(rest, Cd.Code.con{a, b, c}, Unit{})
    case Con{Nv.Op.unpair{+a}, +rest}:
      ops.noret(rest, Cd.Code.unpair{a, c}, Unit{})

def trim.of.noret(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +ps: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code) -> C.NoRet(Nv.Ops.enter(me, o, ps, p, c)):
  match o:
    case Nv.Ops{+ops, +a, _}:
      ops.noret(ops, Nv.Code.enter(ps, me, a, p, c), C.enter.noret(ps, me, a, p, c))

def trim.noret(+me: Maybe<&2, List<&2, Word(8n)>>, +a: List<&2, Bool>, +b: List<&2, Bool>, +n: Nat, +ps: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code) -> C.NoRet(Nv.Code.trim(me, a, b, Nv.Atom.e(), n, ps, p, c)):
  trim.of.noret(me, Nv.Ops.trim(a, b, Nv.Atom.e(), n, Nil{}), ps, p, c)

# x: the variable's value, in front of the pending list that o makes
def arg.enter(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +x: Cd.Atom, +t: Bool, +ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X0: List<&2, K.Sh>, +X1: List<&2, K.Sh>, +sx: K.Sh,
  h: O.Tr(kd, X0, X1, o, K.Sh.list{C.cnt(ps)}), +tx: K.True(K.Sh.is_term(Some{sx})), +hx: O.As(x, kd, X1, sx), +he: O.As(Nv.Atom.e(), kd, X1, M.Wk(Nv.Mask.or(s, v))), +hz: O.As(Nv.Atom.all(), kd, X1, K.Sh.list{C.all(me)}),
  k: Ou.Fits(c, kd, C.Env(s, Con{Nv.Pend.arg{t}, ps}, me))) -> Ou.Fits(Nv.Call.arg.enter(me, o, dead, s, v, x, Con{Nv.Pend.arg{t}, ps}, c), kd, X0):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      (+X, (hi, (+y, ((+sp, (+hp, +lp)), +hn)))) = h
      (gc, kc) = k
      +qs = {Con{Nv.Pend.arg{t}, ps} : List<&2, Nv.Pend>}
      +A = {K.Sh.con{sx, sp} : K.Sh}
      +D = {K.Sh.con{K.Sh.lab{Cd.Name.quan(dead)}, A} : K.Sh}
      +Y1 = K.Shs.append(X, [A])
      +Y2 = K.Shs.append(Y1, [D])
      +n1 = O.len.app(X, [A], n, hn)
      +c2 = Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, qs, Cd.Atom.loc{1n+n}, c)
      +d = {Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}} : Cd.Code}
      +w = M.Wk(Nv.Mask.or(s, v))
      +lz = {K.Sh.list{C.all(me)} : K.Sh}
      +gd = {Equal.trans(Bool, Ps.Code.gives(c2), Ps.Code.gives(c), False{}, C.gives.trim(me, s, v, Nv.Atom.e(), 2n+n, qs, Cd.Atom.loc{1n+n}, c), gc) : {Ps.Code.gives(c2) == False{} : Bool}}
      (Equal.trans(Bool, Ps.Code.gives(Nv.Ops.code(ops, d)), Ps.Code.gives(c2), False{},
          Equal.trans(Bool, Ps.Code.gives(Nv.Ops.code(ops, d)), Ps.Code.gives(d), Ps.Code.gives(c2), C.gives.ops(ops, d, Unit{}), C.gives.con(Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2, trim.noret(me, s, v, 2n+n, qs, Cd.Atom.loc{1n+n}, c))), gd),
        O.ex.kd(ops, kd, X0, X, d, False{}, hi,
          O.con.kd(x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}, kd, X, Y1, False{}, sx, sp, O.as.ext(x, kd, X1, X, sx, y, hx), tx, hp, L.list.le(Some{K.Sh.list{C.cnt(ps)}}, Some{sp}, lp, {==}), {==},
            O.con.kd(Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2, kd, Y1, Y2, False{}, K.Sh.lab{Cd.Name.quan(dead)}, A, {==}, {==}, O.at.new(X, [A], 0n, n, A, hn, {==}), {==}, {==},
              C.trim.kd(qs, me, s, v, Nv.Atom.e(), 2n+n, Cd.Atom.loc{1n+n}, c, kd, Y2, False{},
                O.as.app(Nv.Atom.e(), kd, Y1, [D], w, O.as.app(Nv.Atom.e(), kd, X, [A], w, O.as.ext(Nv.Atom.e(), kd, X1, X, w, y, he))), O.len.app(Y1, [D], 1n+n, n1),
                ((D, (O.at.new(Y1, [D], 0n, 1n+n, D, n1, {==}), arg.size(ps, t, sx, sp, Cd.Name.quan(dead), tx, lp))),
                  N.see(Nv.Atom.all(), kd, Y2, lz, O.as.app(Nv.Atom.all(), kd, Y1, [D], lz, O.as.app(Nv.Atom.all(), kd, X, [A], lz, O.as.ext(Nv.Atom.all(), kd, X1, X, lz, y, hz))))), kc)))))

def arg.found(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +t: Bool, +ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>,
  h: O.Tr(kd, C.E3(Nv.Mask.or(s, v), ps, me), C.E3(Nv.Mask.or(s, v), ps, me), o, K.Sh.term{}), k: Ou.Fits(c, kd, C.Env(s, Con{Nv.Pend.arg{t}, Nv.Pend.args(ps)}, me))) ->
  Ou.Fits(Nv.Call.arg.found(me, o, dead, s, v, t, ps, c), kd, C.E3(Nv.Mask.or(s, v), ps, me)):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      (+X, (hi, (+y, ((+sx, (hx, lx)), hn)))) = h
      +X0 = C.E3(Nv.Mask.or(s, v), ps, me)
      +L1 = {K.Sh.list{C.cnt(ps)} : K.Sh}
      arg.enter(me, Nv.Pend.args.ops(ps, Nv.Atom.p(), n, ops), dead, s, v, x, t, Nv.Pend.args(ps), c, kd, X0, X, sx,
        Ou.tr.args(ps, kd, Nv.Atom.p(), n, ops, X0, X, hi, hn, O.as.ext(Nv.Atom.p(), kd, X0, X, L1, y, {==})), L.term.le(Some{K.Sh.term{}}, Some{sx}, lx, {==}), hx,
        O.as.ext(Nv.Atom.e(), kd, X0, X, M.Wk(Nv.Mask.or(s, v)), y, {==}), O.as.ext(Nv.Atom.all(), kd, X0, X, K.Sh.list{C.all(me)}, y, {==}), k)

# the list of variables that has i is not the constant nil
def wk.var(s: List<&2, Bool>, i: Nat) -> {M.Wk(Nv.Mask.or(s, Nv.Mask.one(i))) == K.Sh.list{M.count(Nv.Mask.or(s, Nv.Mask.one(i)))} : K.Sh}:
  match s i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, _} 1n+_:
      {==}

def arg.code(+me: Maybe<&2, List<&2, Word(8n)>>, v: Maybe<&2, Nat>, +dead: Bool, +s: List<&2, Bool>, +t: Bool, +ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: Ou.Fits(c, kd, C.Env(s, Con{Nv.Pend.arg{t}, Nv.Pend.args(ps)}, me))) ->
  Ou.Fits(Nv.Call.arg.code(me, v, dead, s, t, ps, c), kd, C.E3(Nv.Call.arg.needs(v, s), ps, me)):
  match v:
    case Some{+i}:
      +m = Nv.Mask.or(s, Nv.Mask.one(i))
      +X = C.E3(m, ps, me)
      arg.found(me, Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), dead, s, Nv.Mask.one(i), t, ps, c, kd,
        O.tr.entry(Nv.Mask.rank(s, i), kd, Nv.Atom.e(), 3n, Nil{}, X, X, M.count(m), {==}, {==}, Equal.cong(K.Sh, Maybe<&2, K.Sh>, w => Some{w}, M.Wk(m), K.Sh.list{M.count(m)}, wk.var(s, i))), k)
    case None{}:
      %M.or.nil(s) : Ou.Fits(Nv.Call.arg.code(me, None{}, dead, s, t, ps, c), kd, C.E3(_, ps, me))
      +X = C.E3(Nv.Mask.or(s, Nil{}), ps, me)
      arg.found(me, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, s, Nil{}, t, ps, c, kd, (X, ({==}, (O.ext.refl(X), ((K.Sh.bad{}, ({==}, Unit{})), {==})))), k)

def needs.good(v: Maybe<&2, Nat>, +s: List<&2, Bool>, h: K.True(M.good(s))) -> K.True(M.good(Nv.Call.arg.needs(v, s))):
  match v:
    case Some{+i}:
      M.or.good(s, Nv.Mask.one(i), h, M.one.good(i))
    case None{}:
      h

def arg.out(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, g: K.True(M.good(s)), k: Ou.Fits(c, kd, C.E3(s, ps, me))) -> Ou.OutK(Nv.Call.arg.out(ps, me, s, c), kd, ps, me):
  match ps me:
    case Nil{} None{}:
      (gc, kc) = k
      Ou.run.k(s, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.nil{}, Cd.Atom.nil{}], c}, kd, g,
        (gc, Mo.mono(c, kd, C.E3(s, Nil{}, None{}), [M.Wk(s), K.Sh.nil{}, K.Sh.nil{}], False{}, (L.le.refl(M.Wk(s)), ({==}, ({==}, Unit{}))), kc)))
    case Nil{} Some{+n}:
      Ou.value.k(s, c, kd, Nil{}, Some{n}, g, k)
    case Con{+d, +rest} +m:
      Ou.value.k(s, c, kd, Con{d, rest}, m, g, k)

# Calls of a def
# --------------

def call.gives(ds: List<&2, Bool>, +l: Cd.Atom, +n: Nat, +k: List<&2, Word(8n)>, +as: List<&2, Cd.Atom>) -> K.False(Ps.Code.gives(Nv.Spine.call(ds, l, n, k, as))):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, rest}:
      call.gives(rest, Cd.Atom.loc{1n+n}, 2n+n, k, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}})

# the arguments of a call, from the list l of them, before the others that are there
def spine.call(ds: List<&2, Bool>, +l: Cd.Atom, +n: Nat, +k: List<&2, Word(8n)>, +a: Cd.Atom, +as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +m: Nat,
  hl: O.As(l, kd, X, K.Sh.list{m}), +hn: {K.Shs.length(X) == n : Nat}, +ha: K.True(K.Atoms.are_terms(Con{a, as}, kd, X))) -> K.Kd(Nv.Spine.call(ds, l, n, k, Con{a, as}), kd, X, False{}):
  match ds:
    case Nil{}:
      ({==}, ha)
    case Con{+d, rest}:
      +V = O.Xo(m)
      +Y = K.Shs.append(X, V)
      +bs = {Con{a, as} : List<&2, Cd.Atom>}
      O.open.kd(l, Nv.Spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, k, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, bs}}), kd, X, Y, False{}, m, hl, {==},
        spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, k, Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, bs}, kd, Y, Ps.Nat.less(m), O.at.new(X, V, 1n, n, K.Sh.list{Ps.Nat.less(m)}, hn, {==}), O.len.app(X, V, n, hn),
          B.and.i(K.Sh.is_term(K.Atom.sh(Cd.Atom.loc{n}, kd, Y)), K.Atoms.are_terms(bs, kd, Y), O.head.term(kd, X, n, m, hn), O.terms.app(bs, kd, X, V, ha))))

# x, then the frame f that waits for its value, with nothing else
def push.k(+f: Cd.Code, +x: Cd.Code, +kd: List<&2, Cd.Def>, +s: List<&2, Bool>, +g: Bool, +w: Bool, gf: {Ps.Code.gives(f) == g : Bool}, +gx: {Ps.Code.gives(x) == w : Bool}, lw: K.Waits(f, 0n, w), kf: K.Kd(f, kd, [K.Sh.first(w)], g), kx: K.Kd(x, kd, C.E1(s), w)) ->
  K.Kd(Cd.Code.push{f, Nil{}, x}, kd, C.E1(s), g):
  (Equal.trans(Bool, Dr.List.waits(f, 0n), w, Ps.Code.gives(x), lw, Equal.sym(Bool, Ps.Code.gives(x), w, gx)), (%Equal.sym(Bool, Ps.Code.gives(x), w, gx) : K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(x, kd, C.E1(s), _), K.Kd(f, kd, [K.Sh.first(_)], g));
    (gf, (kx, kf))))

def then.held(w: Bool) -> {K.Sh.held(Some{K.Sh.first(w)}) == Some{K.Sh.first(w)} : Maybe<&2, K.Sh>}:
  match w:
    case True{}:
      {==}
    case False{}:
      {==}

def then.of(+f: Cd.Code, +x: Cd.Code, +kd: List<&2, Cd.Def>, +s: List<&2, Bool>, +g: Bool, +w: Bool, gf: {Ps.Code.gives(f) == g : Bool}, +gx: {Ps.Code.gives(x) == False{} : Bool}, lw: K.Waits(f, 1n, False{}), kf: K.Kd(f, kd, [K.Sh.first(w), K.Sh.term{}], g),
  kx: K.Kd(Cd.Code.cut{[Nv.Atom.e()], x}, kd, [M.Wk(s), K.Sh.first(w)], False{})) -> K.Kd(Nv.Code.then(f, x), kd, [M.Wk(s), K.Sh.first(w)], g):
  +X = {[M.Wk(s), K.Sh.first(w)] : List<&2, K.Sh>}
  +c2 = {Cd.Code.cut{[Nv.Atom.e()], x} : Cd.Code}
  (Equal.trans(Bool, Dr.List.waits(f, 1n), False{}, Ps.Code.gives(x), lw, Equal.sym(Bool, Ps.Code.gives(x), False{}, gx)), (%Equal.sym(Bool, Ps.Code.gives(x), False{}, gx) : K.With(K.Atoms.held([Cd.Atom.loc{1n}], kd, X), vs => K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, kd, X, _), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(_)]), g)));
    C.one.held(Cd.Atom.loc{1n}, kd, X, K.Sh.first(w), K.Sh.first(w), vs => K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, kd, X, False{}), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.term{}]), g)), {==}, then.held(w), (gf, (kx, kf)))))

# the code of a frame that has an environment list and the value that it waited for: x, then
# f with both values
def then.k(+f: Cd.Code, +x: Cd.Code, +kd: List<&2, Cd.Def>, +s: List<&2, Bool>, +g: Bool, +w: Bool, gf: {Ps.Code.gives(f) == g : Bool}, lw: K.Waits(f, 1n, False{}), kf: K.Kd(f, kd, [K.Sh.first(w), K.Sh.term{}], g), kx: Ou.Fits(x, kd, C.E1(s))) ->
  K.Kd(Nv.Code.then(f, x), kd, [M.Wk(s), K.Sh.first(w)], g):
  (gc, kc) = kx
  then.of(f, x, kd, s, g, w, gf, gc, lw, kf, C.cut.one(Nv.Atom.e(), x, kd, [M.Wk(s), K.Sh.first(w)], M.Wk(s), False{}, (M.Wk(s), ({==}, L.le.refl(M.Wk(s)))), kc))

def any.none(a: Bool, -w: Bool, h: {a == w : Bool}) -> {Dr.Bool.any(a, u => False{}) == w : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      h

# this code waits at the level 1 for what f waits for at the level 0
def then.waits(+f: Cd.Code, +x: Cd.Code, +w: Bool, h: K.Waits(f, 0n, w)) -> K.Waits(Nv.Code.then(f, x), 1n, w):
  any.none(Dr.List.waits(f, 0n), w, h)

# LEMMA: the code c of a term, and then x and f. c needs the variables b, and x needs a
def two.k(+a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +x: Cd.Code, +c: Cd.Code, +kd: List<&2, Cd.Def>, ga: K.True(M.good(a)), +gf: K.False(Ps.Code.gives(f)), l0: K.Waits(f, 0n, False{}), l1: K.Waits(f, 1n, False{}), kf: K.Kd(f, kd, [K.Sh.term{}, K.Sh.term{}], False{}),
  kx: Ou.Fits(x, kd, C.E1(a)), kc: Ou.Fits(c, kd, C.E1(b))) -> Ou.Fits(Nv.Code.wait(a, b, Nv.Code.then(f, x), c), kd, C.E1(Nv.Mask.or(b, a))):
  (gc, kc2) = kc
  +g = Nv.Code.then(f, x)
  (Equal.trans(Bool, Ps.Code.gives(Nv.Code.wait(a, b, g, c)), Ps.Code.gives(g), False{}, C.gives.wait(a, b, g, c), gf), C.wait.kd2(a, b, g, c, kd, False{}, False{}, ga, gf, gc, then.waits(f, x, False{}, l0), then.k(f, x, kd, a, False{}, False{}, gf, l1, kf, kx), kc2))

# Calls of a def, and other calls
# -------------------------------

# the code of the arguments ds, and x, the code of one more
def spine.args(ds: List<&2, Bool>, +sf: List<&2, Bool>, +a: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -r: Nat, gx: K.True(M.good(sx)),
  ka: Ou.SpineK(Nv.Spine.of{k, ds, r}, a, sf, kd), kx: Ou.Fits(x, kd, C.E1(sx))) ->
  K.P2(K.True(Ps.Code.gives(Nv.Spine.args(ds, sf, a, sx, x))), K.Kd(Nv.Spine.args(ds, sf, a, sx, x), kd, C.E1(Nv.Mask.or(sf, sx)), True{})):
  match ds:
    case Nil{}:
      (gc, kc) = kx
      %Equal.sym(List<&2, Bool>, sf, Nil{}, ka) : K.P2(K.True(Ps.Code.gives(Nv.Spine.args(Nil{}, sf, a, sx, x))), K.Kd(Nv.Spine.args(Nil{}, sf, a, sx, x), kd, C.E1(Nv.Mask.or(_, sx)), True{}))
      ({==}, push.k(Nv.Spine.first(), x, kd, sx, True{}, False{}, {==}, gc, {==}, ({==}, ({==}, {==})), kc))
    case Con{_, _}:
      (ga, kc) = ka
      +g = Nv.Code.then(Nv.Spine.next(), x)
      (C.gives.wait(sx, sf, g, a), C.wait.kd2(sx, sf, g, a, kd, True{}, True{}, gx, {==}, ga, {==}, then.k(Nv.Spine.next(), x, kd, sx, True{}, True{}, {==}, {==}, ({==}, ({==}, {==})), kx), kc))

# the call with them
def spine.run(ds: List<&2, Bool>, +sf: List<&2, Bool>, +k: List<&2, Word(8n)>, +d: Bool, +a: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +kd: List<&2, Cd.Def>, hf: @e: {ds == Nil{} : List<&2, Bool>} -> {sf == Nil{} : List<&2, Bool>},
  ka: K.P2(K.True(Ps.Code.gives(a)), K.Kd(a, kd, C.E1(Nv.Mask.or(sf, sx)), True{})), kx: Ou.Fits(x, kd, C.E1(sx))) -> Ou.Fits(Nv.Spine.run(ds, k, d, a, x), kd, C.E1(Nv.Mask.or(sf, sx))):
  match ds:
    case Nil{}:
      (gc, kc) = kx
      %Equal.sym(List<&2, Bool>, sf, Nil{}, hf({==})) : Ou.Fits(Nv.Spine.run(Nil{}, k, d, a, x), kd, C.E1(Nv.Mask.or(_, sx)))
      ({==}, push.k(Cd.Code.call{k, [Nv.Atom.flag(d), Cd.Atom.loc{0n}]}, x, kd, sx, False{}, False{}, {==}, gc, {==}, ({==}, {==}), kc))
    case Con{+e, +rest}:
      (ga, kc) = ka
      +f = Nv.Spine.call(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{})
      +gf = {call.gives(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}) : K.False(Ps.Code.gives(f))}
      (gf, push.k(f, a, kd, Nv.Mask.or(sf, sx), False{}, True{}, gf, ga, {==},
        spine.call(Con{e, rest}, Cd.Atom.loc{2n}, 3n, k, Nv.Atom.flag(d), [Cd.Atom.loc{1n}], kd, [K.Sh.list{1n}, K.Sh.term{}, K.Sh.list{0n}], 0n, {==}, {==}, {==}), kc))

def is_nil(m: List<&2, Bool>) -> Bool:
  match m:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def con.nil(-G: Type, -d: Bool, -m: List<&2, Bool>, e: {Con{d, m} == Nil{} : List<&2, Bool>}) -> G:
  B.ff(G, Equal.cong(List<&2, Bool>, Bool, x => is_nil(x), Con{d, m}, Nil{}, e))

def spine.nil(-k: List<&2, Word(8n)>, ds: List<&2, Bool>, -r: Nat, -a: Cd.Code, -s: List<&2, Bool>, -kd: List<&2, Cd.Def>, h: Ou.SpineK(Nv.Spine.of{k, ds, r}, a, s, kd), e: {ds == Nil{} : List<&2, Bool>}) -> {s == Nil{} : List<&2, Bool>}:
  match ds:
    case Nil{}:
      h
    case Con{+d, +rest}:
      con.nil({s == Nil{} : List<&2, Bool>}, d, rest, e)

# App q f x when f and x run first
def call.none(+dead: Bool, +sf: List<&2, Bool>, +cf: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +kd: List<&2, Cd.Def>, gf: K.True(M.good(sf)), +gx: K.True(M.good(sx)), kf: Ou.Fits(cf, kd, C.E1(sf)), kx: Ou.Fits(x, kd, C.E1(sx))) ->
  Ou.OutK(Nv.Out.run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf)), kd, Nil{}, None{}):
  Ou.run.k(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf), kd, M.or.good(sf, sx, gf, gx),
    two.k(sx, sf, Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x, cf, kd, gx, {==}, {==}, {==}, ({==}, ({==}, {==})), kx, kf))

def call.run(+dead: Bool, p: Nv.Spine, +sf: List<&2, Bool>, +cf: Cd.Code, +af: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +kd: List<&2, Cd.Def>, +gf: K.True(M.good(sf)), +gx: K.True(M.good(sx)),
  kf: Ou.Fits(cf, kd, C.E1(sf)), +ka: Ou.SpineK(p, af, sf, kd), +kx: Ou.Fits(x, kd, C.E1(sx))) -> Ou.OutK(Nv.Call.run.out(dead, p, sf, cf, af, sx, x), kd, Nil{}, None{}):
  match p:
    case Nv.Spine.of{+k, +ds, 1n+(+r)}:
      +a = Nv.Spine.args(ds, sf, af, sx, x)
      +ks = {spine.args(ds, sf, af, sx, x, kd, k, 1n+r, gx, ka, kx) : K.P2(K.True(Ps.Code.gives(a)), K.Kd(a, kd, C.E1(Nv.Mask.or(sf, sx)), True{}))}
      Ou.call.k(Nv.Mask.or(sf, sx), Nv.Spine.run(ds, k, dead, a, x), a, Nv.Spine.of{k, Con{dead, ds}, r}, kd, M.or.good(sf, sx, gf, gx), spine.run(ds, sf, k, dead, a, sx, x, kd, spine.nil(k, ds, 1n+r, af, sf, kd, ka), ks, kx), ks)
    case Nv.Spine.of{_, _, 0n}:
      call.none(dead, sf, cf, sx, x, kd, gf, gx, kf, kx)
    case Nv.Spine.none{}:
      call.none(dead, sf, cf, sx, x, kd, gf, gx, kf, kx)

def pick.k(raw: Bool, -c: Cd.Code, -r: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, kc: Ou.Fits(c, kd, X), kr: Ou.Fits(r, kd, X)) -> Ou.Fits(Nv.Code.pick(raw, c, r), kd, X):
  match raw:
    case True{}:
      kr
    case False{}:
      kc

# LEMMA: an application, with the arguments ps
def app.k(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Call, +dead: Bool, +ps: List<&2, Nv.Pend>, f: Nv.Out, x: Nv.Out, +kd: List<&2, Cd.Def>, hp: Ou.Plain(ps),
  hf: Ou.OutK(f, kd, Nv.Call.args(o, ps), Nv.Call.in_tree(o, me)), hx: Ou.OutK(x, kd, Nil{}, None{})) -> Ou.OutK(Nv.App.out(me, o, dead, ps, f, x), kd, ps, me):
  match o:
    case Nv.Call.arg{+v, +t}:
      match f:
        case Nv.Out{+s, +c, _, _, _}:
          (g, (kc, _)) = hf
          arg.out(ps, me, Nv.Call.arg.needs(v, s), Nv.Call.arg.code(me, v, dead, s, t, ps, c), kd, needs.good(v, s, g), arg.code(me, v, dead, s, t, ps, c, kd, kc))
    case Nv.Call.run{}:
      match f x:
        case Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
          (gf, (kf, (_, ka))) = hf
          (gx, (kc, (kr, _))) = hx
          Ou.leaf.k(ps, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), kd, hp,
            call.run(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx), kd, gf, gx, kf, ka, pick.k(dead, cx, rx, kd, C.E1(sx), kc, kr)))
