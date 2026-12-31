# Drive: the operations of the block of an arithmetic def
# =======================================================
#
# On numbers, the code of Dr.Does.code computes the value that Nu.Does.val says, and ends
# with it.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./tab_nat.bend as W
import ./run.bend as N
import ./run_kit.bend as Rk
import ./code_kit.bend as Ki
import ./val_num.bend as Vn
import ./call_num.bend as Nu
import ./call_does.bend as Do
import ./step_words.bend as Sw
import ./val_kit.bend as Vk
import ./name_ops.bend as Os
import ../../../Shared/proofs/lin.bend as Li

# One operation
# -------------

# the operation o gives a value that stands for v; c: the code after it
def Gives(-o: Fl.Op, -c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -E: D.Env, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, u => R.P5({Fl.Op.run(o, env) == Some{u} : Maybe<&2, Fl.Val>}, R.True(Fl.Op.is_fine(o, env)), R.Is(D.Val.den(E, u), v), R.True(Ks.Val.is_term(v)),
    W.Le(Fs.State.words(Fl.State{Fl.Code.op{o, c}, env, fs}), Sp.Val.words(v, False{})))>

def num.term(+E: D.Env, +z: Nt.Number) -> R.True(Ks.Val.is_term(D.K.num(z))):
  match z:
    case Nt.Number.nat{n}:
      match n:
        case 0n:
          {==}
        case 1n+np:
          {==}
    case Nt.Number.u32{x}:
      match x:
        case U32{data}:
          {==}
    case Nt.Number.word{n1, w}:
      match n1:
        case 0n:
          {==}
        case 1n+n1p:
          match w:
            case WCon{head, tail}:
              {==}

def second.fine(two: Bool, +env: Fl.Val, +s: Fl.Atom, +b: Nt.Number, e: {Fl.Atom.val(env, s) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}) -> R.True(Fl.Second.is_fine(two, env, s)):
  match two:
    case True{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, s), Some{Fl.Number.val(b)}, e) : R.True(Maybe.is_some(&2, Nt.Number, Fl.Val.number(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))))
      %Equal.sym(Maybe<&2, Nt.Number>, Fl.Val.number(Fl.Number.val(b)), Some{b}, Vn.num.number(b)) : R.True(Maybe.is_some(&2, Nt.Number, _))
      {==}
    case False{}:
      {==}

def prim.run(+p: Nt.Prim, +env: Fl.Val, +s1: Fl.Atom, +s2: Fl.Atom, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number, e1: {Fl.Atom.val(env, s1) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, e2: {Fl.Atom.val(env, s2) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>},
  q: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}) -> {Fl.Op.run(Fl.Op.prim{p, s1, s2}, env) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, s1), Some{Fl.Number.val(a)}, e1) :
    {Maybe.bind(&2, Fl.Val, Fl.Val, _, x => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(env, s2), y => Fl.Prim.run(p, x, y))) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, s2), Some{Fl.Number.val(b)}, e2) : {Maybe.bind(&2, Fl.Val, Fl.Val, _, y => Fl.Prim.run(p, Fl.Number.val(a), y)) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}
  Vn.prim.gives(p, a, b, z, q)

def prim.does(+p: Nt.Prim, +env: Fl.Val, +s1: Fl.Atom, +s2: Fl.Atom, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number, +E: D.Env, -c: Fl.Code, -fs: List<&2, Fl.Frame>, +e1: {Fl.Atom.val(env, s1) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>},
  +e2: {Fl.Atom.val(env, s2) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, q: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}) -> Gives(Fl.Op.prim{p, s1, s2}, c, env, fs, E, D.K.num(z)):
  +r = prim.run(p, env, s1, s2, a, b, z, e1, e2, q)
  (Fl.Number.val(z), (r, (second.fine(Nt.Prim.is_two(p), env, s2, b, e2), (V.val.number(E, z), (num.term(E, z),
    Sw.atom.words(Fl.Op.run(Fl.Op.prim{p, s1, s2}, env), E, D.K.num(z), (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Op.run(Fl.Op.prim{p, s1, s2}, env), Some{Fl.Number.val(z)}, r) : R.Is(D.Vals.den(_, E), D.K.num(z)); V.val.number(E, z))))))))

# the first value or the second one
def pick(c: Bool, u: Fl.Val, w: Fl.Val) -> Fl.Val:
  match c:
    case True{}:
      u
    case False{}:
      w

def pick.atom(c: Bool, -env: Fl.Val, -x1: Fl.Atom, -x2: Fl.Atom, -u1: Fl.Val, -u2: Fl.Val, h1: {Fl.Atom.val(env, x1) == Some{u1} : Maybe<&2, Fl.Val>}, h2: {Fl.Atom.val(env, x2) == Some{u2} : Maybe<&2, Fl.Val>}) -> {Fl.Atom.val(env, Fl.Pick.atom(c, x1, x2)) == Some{pick(c, u1, u2)} : Maybe<&2, Fl.Val>}:
  match c:
    case False{}:
      h2
    case True{}:
      h1

def pick.den(c: Bool, +E: D.Env, +u1: Fl.Val, +u2: Fl.Val, +v1: Cd.Val, +v2: Cd.Val, d1: R.Is(D.Val.den(E, u1), v1), d2: R.Is(D.Val.den(E, u2), v2)) -> R.Is(D.Val.den(E, pick(c, u1, u2)), Do.choose(c, v1, v2)):
  match c:
    case False{}:
      d2
    case True{}:
      d1

def pick.run(+r: Nt.Rel, +env: Fl.Val, +s1: Fl.Atom, +s2: Fl.Atom, +x1: Fl.Atom, +x2: Fl.Atom, +a: Nt.Number, +b: Nt.Number, +u1: Fl.Val, +u2: Fl.Val, +c: Bool, e1: {Fl.Atom.val(env, s1) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>},
  e2: {Fl.Atom.val(env, s2) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, h1: {Fl.Atom.val(env, x1) == Some{u1} : Maybe<&2, Fl.Val>}, h2: {Fl.Atom.val(env, x2) == Some{u2} : Maybe<&2, Fl.Val>}, q: {Nt.Rel.run(r, a, b) == Some{c} : Maybe<&2, Bool>}) ->
  {Fl.Op.run(Fl.Op.pick{r, s1, s2, x1, x2}, env) == Some{pick(c, u1, u2)} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, s1), Some{Fl.Number.val(a)}, e1) :
    {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(r, _, Fl.Atom.val(env, s2)), c0 => Fl.Atom.val(env, Fl.Pick.atom(c0, x1, x2))) == Some{pick(c, u1, u2)} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, s2), Some{Fl.Number.val(b)}, e2) :
    {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(r, Some{Fl.Number.val(a)}, _), c0 => Fl.Atom.val(env, Fl.Pick.atom(c0, x1, x2))) == Some{pick(c, u1, u2)} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Bool>, Fl.Rel.run(r, Fl.Number.val(a), Fl.Number.val(b)), Some{c}, Equal.trans(Maybe<&2, Bool>, Fl.Rel.run(r, Fl.Number.val(a), Fl.Number.val(b)), Nt.Rel.run(r, a, b), Some{c}, Vn.rel.run(r, a, b), q)) :
    {Maybe.bind(&2, Bool, Fl.Val, _, c0 => Fl.Atom.val(env, Fl.Pick.atom(c0, x1, x2))) == Some{pick(c, u1, u2)} : Maybe<&2, Fl.Val>}
  pick.atom(c, env, x1, x2, u1, u2, h1, h2)

def pick.does(+r: Nt.Rel, +env: Fl.Val, +s1: Fl.Atom, +s2: Fl.Atom, +x1: Fl.Atom, +x2: Fl.Atom, +a: Nt.Number, +b: Nt.Number, +u1: Fl.Val, +u2: Fl.Val, +v1: Cd.Val, +v2: Cd.Val, +c: Bool, +E: D.Env, -c2: Fl.Code, -fs: List<&2, Fl.Frame>,
  +e1: {Fl.Atom.val(env, s1) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, +e2: {Fl.Atom.val(env, s2) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, h1: {Fl.Atom.val(env, x1) == Some{u1} : Maybe<&2, Fl.Val>}, h2: {Fl.Atom.val(env, x2) == Some{u2} : Maybe<&2, Fl.Val>},
  d1: R.Is(D.Val.den(E, u1), v1), d2: R.Is(D.Val.den(E, u2), v2), t1: R.True(Ks.Val.is_term(v1)), t2: R.True(Ks.Val.is_term(v2)), q: {Nt.Rel.run(r, a, b) == Some{c} : Maybe<&2, Bool>}) -> Gives(Fl.Op.pick{r, s1, s2, x1, x2}, c2, env, fs, E, Do.choose(c, v1, v2)):
  (pick(c, u1, u2), (pick.run(r, env, s1, s2, x1, x2, a, b, u1, u2, c, e1, e2, h1, h2, q), (second.fine(Nt.Rel.is_two(r), env, s2, b, e2), (pick.den(c, E, u1, u2, v1, v2, d1, d2),
    (Do.choose.all(z => Ks.Val.is_term(z), c, v1, v2, t1, t2), W.le.zero(Sp.Val.words(Do.choose(c, v1, v2), False{})))))))

# The run
# -------

def le.more.g1(
  +a: Nat,
  +b: Nat) ->
  Pair(W.Le(a, Nat.add(a, b)), {Cmp.is_le(Nu.rev(Nat.cmp(Nat.add(a, b), a))) == True{} : Bool}):
  match a:
    case 0n:
      Tuple{W.le.zero(Nat.add(0n, b)), (%Nu.nat.rev(b, 0n) : {Cmp.is_le(_) == True{} : Bool}; W.le.zero(Nat.add(0n, b)))}
    case 1n+ap:
      Tuple{Pair.fst(W.Le(ap, Nat.add(ap, b)), {Cmp.is_le(Nu.rev(Nat.cmp(Nat.add(ap, b), ap))) == True{} : Bool}, le.more.g1(ap, b)), Pair.snd(W.Le(ap, Nat.add(ap, b)), {Cmp.is_le(Nu.rev(Nat.cmp(Nat.add(ap, b), ap))) == True{} : Bool}, le.more.g1(ap, b))}

def le.more(a: Nat, +b: Nat) -> W.Le(a, Nat.add(a, b)):
  Pair.fst(W.Le(a, Nat.add(a, b)), {Cmp.is_le(Nu.rev(Nat.cmp(Nat.add(a, b), a))) == True{} : Bool}, le.more.g1(a, b))

# K gives v to the frames kf, after more than n steps
def Ends(-x: R.Cx, -n: Nat, -v: Cd.Val, -kf: List<&2, Cd.Frame>) -> Data:
  N.Gets(x, n, Cd.Step.ret(v, kf), 4n, R.Hands(v, kf))

def op.next(+p: Fs.Prog, +o: Fl.Op, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Fl.Val, r: {Fl.Op.run(o, env) == Some{u} : Maybe<&2, Fl.Val>}, f: R.True(Fl.Op.is_fine(o, env))) ->
  {Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.op{o, c}, env, fs}) == Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, u), fs}} : Fl.Step}:
  %Equal.sym(Bool, Fl.Op.is_fine(o, env), True{}, f) : {Fl.State.step.if(_, Fs.Prog.blocks(p), Fl.State{Fl.Code.op{o, c}, env, fs}) == Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, u), fs}} : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Op.run(o, env), Some{u}, r) : {Fl.Step.with(_, v => Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, v), fs}}) == Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, u), fs}} : Fl.Step}
  {==}

# the block ends with the value u at the atom a
def ret.runs(-p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Fl.Atom, +u: Fl.Val, +v: Cd.Val, e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(R.Cx.env(x), u), v), t: R.True(Ks.Val.is_term(v)),
  b: N.Below(R.Cx.env(x), False{}, fs, kf), k: Ends(x, n, v, kf)) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.ret{a}, env, fs}):
  Rk.end(p, x, n, q, Fl.State{Fl.Code.ret{a}, env, fs}, (u, (e, (True{}, (v, (kf, (False{}, (d, (t, (b, k))))))))))

# the last operation, then the end. new: the value that it binds is the last one
def one.runs(+o: Fl.Op, +n0: Nat, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +v: Cd.Val, g: Gives(o, Fl.Code.ret{Fl.Atom.loc{n0}}, env, fs, R.Cx.env(x), v),
  new: @+z: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(env, z), Fl.Atom.loc{n0}) == Some{z} : Maybe<&2, Fl.Val>}, b: N.Below(R.Cx.env(x), False{}, fs, kf), +k: Ends(x, n, v, kf)) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.op{o, Fl.Code.ret{Fl.Atom.loc{n0}}}, env, fs}):
  (+u, g1) = g
  (r, g2) = g1
  (f, g3) = g2
  (d, g4) = g3
  (t, l) = g4
  Rk.step(p, x, n, q, Fl.State{Fl.Code.op{o, Fl.Code.ret{Fl.Atom.loc{n0}}}, env, fs}, Fl.State{Fl.Code.ret{Fl.Atom.loc{n0}}, Fl.Val.snoc(env, u), fs}, op.next(p, o, Fl.Code.ret{Fl.Atom.loc{n0}}, env, fs, u, r, f), {==},
    Sw.gets.ever(x, n, Cd.Step.ret(v, kf), 4n, R.Hands(v, kf), Fs.State.words(Fl.State{Fl.Code.op{o, Fl.Code.ret{Fl.Atom.loc{n0}}}, env, fs}), {==},
      W.le.trans(Fs.State.words(Fl.State{Fl.Code.op{o, Fl.Code.ret{Fl.Atom.loc{n0}}}, env, fs}), Sp.Val.words(v, False{}), R.Hands(v, kf), l, le.more(Sp.Val.words(v, False{}), Sp.Frames.words(kf))), k),
    ret.runs(p, x, n, q, Fl.Val.snoc(env, u), fs, kf, Fl.Atom.loc{n0}, u, v, new(u), d, t, b, k))

# the values a and b are the first one and the last one of the n0 values env; and so they
# stay when an operation binds one more, which is at n0
def Sees(-env: Fl.Val, -n0: Nat, -a: Nt.Number, -b: Nt.Number) -> Data:
  R.P2({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>})

def bool.den(c: Bool, +E: D.Env) -> R.Is(D.Val.den(E, Fl.Val.bool(c)), D.K.bool(c)):
  {==}

def bool.term(c: Bool) -> R.True(Ks.Val.is_term(D.K.bool(c))):
  {==}

# the two operations of a comparison: c says whether the numbers are equal, c2 whether the
# first one is less
def cmp.runs(+c: Bool, +c2: Bool, +n0: Nat, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Nt.Number, +b: Nt.Number, q1: {Nt.Rel.run(Nt.Rel.eq{}, a, b) == Some{c} : Maybe<&2, Bool>},
  q2: {Nt.Rel.run(Nt.Rel.lt{}, a, b) == Some{c2} : Maybe<&2, Bool>}, +e1: {Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, +e2: {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>},
  +old: Sees(Fl.Val.snoc(env, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), n0, a, b), new: {Fl.Atom.val(Fl.Val.snoc(env, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), Fl.Atom.loc{n0}) == Some{pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))} : Maybe<&2, Fl.Val>},
  new2: @+w: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(Fl.Val.snoc(env, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), w), Fl.Atom.loc{1n+n0}) == Some{w} : Maybe<&2, Fl.Val>}, +be: N.Below(R.Cx.env(x), False{}, fs, kf),
  k: Ends(x, n, Do.choose(c2, Nu.Name.val(Nt.Name.lt()), Do.choose(c, Nu.Name.val(Nt.Name.eq()), Nu.Name.val(Nt.Name.gt()))), kf)) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(Fc.Does.cmp{}, n0), env, fs}):
  Rk.step(p, x, n, q, Fl.State{Fl.Code.op{Fl.Op.pick{Nt.Rel.eq{}, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.imm{Fl.Val.nullary(Nt.Name.eq())}, Fl.Atom.imm{Fl.Val.nullary(Nt.Name.gt())}}, Fl.Code.op{Fl.Op.pick{Nt.Rel.lt{}, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.imm{Fl.Val.nullary(Nt.Name.lt())}, Fl.Atom.loc{n0}}, Fl.Code.ret{Fl.Atom.loc{1n+n0}}}}, env, fs}, Fl.State{Fl.Code.op{Fl.Op.pick{Nt.Rel.lt{}, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.imm{Fl.Val.nullary(Nt.Name.lt())}, Fl.Atom.loc{n0}}, Fl.Code.ret{Fl.Atom.loc{1n+n0}}}, Fl.Val.snoc(env, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), fs},
    op.next(p, Fl.Op.pick{Nt.Rel.eq{}, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.imm{Fl.Val.nullary(Nt.Name.eq())}, Fl.Atom.imm{Fl.Val.nullary(Nt.Name.gt())}}, Fl.Code.op{Fl.Op.pick{Nt.Rel.lt{}, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.imm{Fl.Val.nullary(Nt.Name.lt())}, Fl.Atom.loc{n0}}, Fl.Code.ret{Fl.Atom.loc{1n+n0}}}, env, fs, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt())), pick.run(Nt.Rel.eq{}, env, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.imm{Fl.Val.nullary(Nt.Name.eq())}, Fl.Atom.imm{Fl.Val.nullary(Nt.Name.gt())}, a, b, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()), c, e1, e2, {==}, {==}, q1),
      second.fine(True{}, env, Dr.Last.atom(n0), b, e2)), {==}, Rk.ever.zero(x),
    one.runs(Fl.Op.pick{Nt.Rel.lt{}, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.imm{Fl.Val.nullary(Nt.Name.lt())}, Fl.Atom.loc{n0}}, 1n+n0, p, x, n, q, Fl.Val.snoc(env, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), fs, kf, Do.choose(c2, Nu.Name.val(Nt.Name.lt()), Do.choose(c, Nu.Name.val(Nt.Name.eq()), Nu.Name.val(Nt.Name.gt()))),
      pick.does(Nt.Rel.lt{}, Fl.Val.snoc(env, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.imm{Fl.Val.nullary(Nt.Name.lt())}, Fl.Atom.loc{n0}, a, b, Fl.Val.nullary(Nt.Name.lt()), pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt())), Nu.Name.val(Nt.Name.lt()), Do.choose(c, Nu.Name.val(Nt.Name.eq()), Nu.Name.val(Nt.Name.gt())), c2, R.Cx.env(x), Fl.Code.ret{Fl.Atom.loc{1n+n0}}, fs,
        Ki.fst({Fl.Atom.val(Fl.Val.snoc(env, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(Fl.Val.snoc(env, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, old), Ki.snd({Fl.Atom.val(Fl.Val.snoc(env, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(Fl.Val.snoc(env, pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, old), {==}, new, {==}, pick.den(c, R.Cx.env(x), Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()), Nu.Name.val(Nt.Name.eq()), Nu.Name.val(Nt.Name.gt()), {==}, {==}), {==},
        Do.choose.all(z => Ks.Val.is_term(z), c, Nu.Name.val(Nt.Name.eq()), Nu.Name.val(Nt.Name.gt()), {==}, {==}), q2), new2, be, k))

# A quotient with its remainder
# -----------------------------

# an operation, then the code c, which ends with v
def op.runs(+o: Fl.Op, +c: Fl.Code, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +u: Fl.Val, +v: Cd.Val, r: {Fl.Op.run(o, env) == Some{u} : Maybe<&2, Fl.Val>}, f: R.True(Fl.Op.is_fine(o, env)),
  l: W.Le(Fs.State.words(Fl.State{Fl.Code.op{o, c}, env, fs}), Sp.Val.words(v, False{})), k: Ends(x, n, v, kf), next: N.Runs(p, x, n, q, Fl.State{c, Fl.Val.snoc(env, u), fs})) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.op{o, c}, env, fs}):
  Rk.step(p, x, n, q, Fl.State{Fl.Code.op{o, c}, env, fs}, Fl.State{c, Fl.Val.snoc(env, u), fs}, op.next(p, o, c, env, fs, u, r, f), {==},
    Sw.gets.ever(x, n, Cd.Step.ret(v, kf), 4n, R.Hands(v, kf), Fs.State.words(Fl.State{Fl.Code.op{o, c}, env, fs}), {==},
      W.le.trans(Fs.State.words(Fl.State{Fl.Code.op{o, c}, env, fs}), Sp.Val.words(v, False{}), R.Hands(v, kf), l, le.more(Sp.Val.words(v, False{}), Sp.Frames.words(kf))), k), next)

# the parts of a pair have at most its words
def pair.fst(+u: Cd.Val, +w: Cd.Val) -> W.Le(Sp.Val.words(u, False{}), Sp.Val.words(Nu.Pair.of(u, w), False{})):
  Li.lin([Sp.Val.words(u, False{}), Sp.Val.words(w, False{})], [], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}}}, {==}, {==})

def pair.snd(+u: Cd.Val, +w: Cd.Val) -> W.Le(Sp.Val.words(w, False{}), Sp.Val.words(Nu.Pair.of(u, w), False{})):
  Li.lin([Sp.Val.words(u, False{}), Sp.Val.words(w, False{})], [], Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}}}, {==}, {==})

# one of the two results: v is the pair
def part.runs(+pr: Nt.Prim, +c: Fl.Code, +n0: Nat, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number, +v: Cd.Val, +qz: {Nt.Prim.run(pr, a, b) == Some{z} : Maybe<&2, Nt.Number>}, see: Sees(env, n0, a, b),
  l: W.Le(Sp.Val.words(D.K.num(z), False{}), Sp.Val.words(v, False{})), k: Ends(x, n, v, kf), next: N.Runs(p, x, n, q, Fl.State{c, Fl.Val.snoc(env, Fl.Number.val(z)), fs})) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.op{Fl.Op.prim{pr, Fl.Atom.loc{0n}, Dr.Last.atom(n0)}, c}, env, fs}):
  (+e1, +e2) = see
  +o = {Fl.Op.prim{pr, Fl.Atom.loc{0n}, Dr.Last.atom(n0)} : Fl.Op}
  +E = R.Cx.env(x)
  +r = {prim.run(pr, env, Fl.Atom.loc{0n}, Dr.Last.atom(n0), a, b, z, e1, e2, qz) : {Fl.Op.run(o, env) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}}
  op.runs(o, c, p, x, n, q, env, fs, kf, Fl.Number.val(z), v, r, second.fine(Nt.Prim.is_two(pr), env, Dr.Last.atom(n0), b, e2),
    W.le.trans(Fs.Maybe.words(Fl.Op.run(o, env), False{}), Sp.Val.words(D.K.num(z), False{}), Sp.Val.words(v, False{}),
      Sw.atom.words(Fl.Op.run(o, env), E, D.K.num(z), (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Op.run(o, env), Some{Fl.Number.val(z)}, r) : R.Is(D.Vals.den(_, E), D.K.num(z)); V.val.number(E, z))), l), k, next)

# the pair of the numbers i and j, which are at the places n0 and 1 + n0
def both.does(+n0: Nat, +env: Fl.Val, +i: Nt.Number, +j: Nt.Number, +E: D.Env, -c: Fl.Code, -fs: List<&2, Fl.Frame>, +e1: {Fl.Atom.val(env, Fl.Atom.loc{n0}) == Some{Fl.Number.val(i)} : Maybe<&2, Fl.Val>}, +e2: {Fl.Atom.val(env, Fl.Atom.loc{1n+n0}) == Some{Fl.Number.val(j)} : Maybe<&2, Fl.Val>}) ->
  Gives(Fl.Op.ctor{Nt.Name.tuple(), [Fl.Atom.loc{n0}, Fl.Atom.loc{1n+n0}]}, c, env, fs, E, Nu.Pair.of(D.K.num(i), D.K.num(j))):
  +as = {[Fl.Atom.loc{n0}, Fl.Atom.loc{1n+n0}] : List<&2, Fl.Atom>}
  +vs = {Fl.Val.con{Fl.Number.val(i), Fl.Val.con{Fl.Number.val(j), Fl.Val.nil{}}} : Fl.Val}
  +ys = {Cd.Val.con{D.K.num(i), Cd.Val.con{D.K.num(j), Cd.Val.nil{}}} : Cd.Val}
  +e = {(%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, Fl.Atom.loc{n0}), Some{Fl.Number.val(i)}, e1) : {Fl.Atom.vals.con(_, Fl.Atom.vals.con(Fl.Atom.val(env, Fl.Atom.loc{1n+n0}), Some{Fl.Val.nil{}})) == Some{vs} : Maybe<&2, Fl.Val>};
    %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, Fl.Atom.loc{1n+n0}), Some{Fl.Number.val(j)}, e2) : {Fl.Atom.vals.con(Some{Fl.Number.val(i)}, Fl.Atom.vals.con(_, Some{Fl.Val.nil{}})) == Some{vs} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}}
  +d = {Vk.con.mk(D.Val.den(E, Fl.Number.val(i)), D.Val.den(E, Fl.Val.con{Fl.Number.val(j), Fl.Val.nil{}}), D.K.num(i), Cd.Val.con{D.K.num(j), Cd.Val.nil{}}, V.val.number(E, i),
    Vk.con.mk(D.Val.den(E, Fl.Number.val(j)), D.Val.den(E, Fl.Val.nil{}), D.K.num(j), Cd.Val.nil{}, V.val.number(E, j), {==})) : R.Is(D.Val.den(E, vs), ys)}
  (Fl.Val.pack(Nt.Name.tuple(), vs), ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, e) : {Maybe.map(&2, Fl.Val, Fl.Val, us => Fl.Val.pack(Nt.Name.tuple(), us), _) == Some{Fl.Val.pack(Nt.Name.tuple(), vs)} : Maybe<&2, Fl.Val>}; {==}),
    (Os.atoms.terms(as, E, env, ys, (vs, (e, d)), Do.two.terms(i, j)), (V.val.pack(E, Nt.Name.tuple(), vs, ys, d, Do.two.terms(i, j)), ({==}, W.le.zero(Sp.Val.words(Nu.Pair.of(D.K.num(i), D.K.num(j)), False{})))))))

def divmod.runs(+n0: Nat, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Nt.Number, +b: Nt.Number, +i: Nt.Number, +j: Nt.Number, q1: {Nt.Prim.run(Nt.Prim.nat_div{}, a, b) == Some{i} : Maybe<&2, Nt.Number>},
  q2: {Nt.Prim.run(Nt.Prim.nat_mod{}, a, b) == Some{j} : Maybe<&2, Nt.Number>}, see: Sees(env, n0, a, b), old: Sees(Fl.Val.snoc(env, Fl.Number.val(i)), n0, a, b),
  +n1: {Fl.Atom.val(Fl.Val.snoc(Fl.Val.snoc(env, Fl.Number.val(i)), Fl.Number.val(j)), Fl.Atom.loc{n0}) == Some{Fl.Number.val(i)} : Maybe<&2, Fl.Val>}, +n2: {Fl.Atom.val(Fl.Val.snoc(Fl.Val.snoc(env, Fl.Number.val(i)), Fl.Number.val(j)), Fl.Atom.loc{1n+n0}) == Some{Fl.Number.val(j)} : Maybe<&2, Fl.Val>}, n3: @+t: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(env, Fl.Number.val(i)), Fl.Number.val(j)), t), Fl.Atom.loc{2n+n0}) == Some{t} : Maybe<&2, Fl.Val>},
  +be: N.Below(R.Cx.env(x), False{}, fs, kf), +k: Ends(x, n, Nu.Pair.of(D.K.num(i), D.K.num(j)), kf)) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(Fc.Does.divmod{}, n0), env, fs}):
  +v = Nu.Pair.of(D.K.num(i), D.K.num(j))
  +o3 = {Fl.Op.ctor{Nt.Name.tuple(), [Fl.Atom.loc{n0}, Fl.Atom.loc{1n+n0}]} : Fl.Op}
  +c2 = {Fl.Code.op{o3, Fl.Code.ret{Fl.Atom.loc{2n+n0}}} : Fl.Code}
  +c1 = {Fl.Code.op{Fl.Op.prim{Nt.Prim.nat_mod{}, Fl.Atom.loc{0n}, Dr.Last.atom(n0)}, c2} : Fl.Code}
  +s1 = Fl.Val.snoc(env, Fl.Number.val(i))
  part.runs(Nt.Prim.nat_div{}, c1, n0, p, x, n, q, env, fs, kf, a, b, i, v, q1, see, pair.fst(D.K.num(i), D.K.num(j)), k,
    part.runs(Nt.Prim.nat_mod{}, c2, n0, p, x, n, q, s1, fs, kf, a, b, j, v, q2, old, pair.snd(D.K.num(i), D.K.num(j)), k,
      one.runs(o3, 2n+n0, p, x, n, q, Fl.Val.snoc(s1, Fl.Number.val(j)), fs, kf, v, both.does(n0, Fl.Val.snoc(s1, Fl.Number.val(j)), i, j, R.Cx.env(x), Fl.Code.ret{Fl.Atom.loc{2n+n0}}, fs, n1, n2), n3, be, k)))

# LEMMA: the code of the operation d on the numbers a and b ends with their value v
def does.runs(d: Fc.Does, +n0: Nat, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Nt.Number, +b: Nt.Number, -v: Cd.Val, hv: {Nu.Does.val(d, a, b) == Some{v} : Maybe<&2, Cd.Val>}, +see: Sees(env, n0, a, b),
  old: @+z: Fl.Val -> Sees(Fl.Val.snoc(env, z), n0, a, b), new: @+z: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(env, z), Fl.Atom.loc{n0}) == Some{z} : Maybe<&2, Fl.Val>},
  new2: @+z: Fl.Val -> @+w: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(Fl.Val.snoc(env, z), w), Fl.Atom.loc{1n+n0}) == Some{w} : Maybe<&2, Fl.Val>},
  new3: @+z: Fl.Val -> @+w: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(Fl.Val.snoc(env, z), w), Fl.Atom.loc{n0}) == Some{z} : Maybe<&2, Fl.Val>},
  new4: @+z: Fl.Val -> @+w: Fl.Val -> @+t: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(env, z), w), t), Fl.Atom.loc{2n+n0}) == Some{t} : Maybe<&2, Fl.Val>}, +be: N.Below(R.Cx.env(x), False{}, fs, kf), k: Ends(x, n, v, kf)) ->
  N.Runs(p, x, n, q, Fl.State{Dr.Does.code(d, n0), env, fs}):
  match d:
    case Fc.Does.prim{+pr}:
      +e1 = Ki.fst({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      +e2 = Ki.snd({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      Do.num.use(Nt.Prim.run(pr, a, b), w => @+k: Ends(x, n, w, kf) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(Fc.Does.prim{pr}, n0), env, fs}), v, hv,
        z => qz => k => one.runs(Fl.Op.prim{pr, Fl.Atom.loc{0n}, Dr.Last.atom(n0)}, n0, p, x, n, q, env, fs, kf, D.K.num(z), prim.does(pr, env, Fl.Atom.loc{0n}, Dr.Last.atom(n0), a, b, z, R.Cx.env(x), Fl.Code.ret{Fl.Atom.loc{n0}}, fs, e1, e2, qz), new, be, k))(k)
    case Fc.Does.rel{+r, False{}, +neg}:
      +e1 = Ki.fst({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      +e2 = Ki.snd({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      Do.pick.use(Nt.Rel.run(r, a, b), D.K.bool(Bool.not(neg)), D.K.bool(neg), w => @+k: Ends(x, n, w, kf) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(Fc.Does.rel{r, False{}, neg}, n0), env, fs}), v, hv,
        c => qc => k => one.runs(Fl.Op.pick{r, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.imm{Fl.Val.bool(Bool.not(neg))}, Fl.Atom.imm{Fl.Val.bool(neg)}}, n0, p, x, n, q, env, fs, kf, Do.choose(c, D.K.bool(Bool.not(neg)), D.K.bool(neg)), pick.does(r, env, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.imm{Fl.Val.bool(Bool.not(neg))}, Fl.Atom.imm{Fl.Val.bool(neg)}, a, b, Fl.Val.bool(Bool.not(neg)), Fl.Val.bool(neg), D.K.bool(Bool.not(neg)), D.K.bool(neg), c, R.Cx.env(x), Fl.Code.ret{Fl.Atom.loc{n0}}, fs, e1, e2, {==}, {==}, bool.den(Bool.not(neg), R.Cx.env(x)), bool.den(neg, R.Cx.env(x)), bool.term(Bool.not(neg)), bool.term(neg), qc), new, be, k))(k)
    case Fc.Does.rel{+r, True{}, +neg}:
      +e1 = Ki.fst({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      +e2 = Ki.snd({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      Do.pick.use(Nt.Rel.run(r, b, a), D.K.bool(Bool.not(neg)), D.K.bool(neg), w => @+k: Ends(x, n, w, kf) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(Fc.Does.rel{r, True{}, neg}, n0), env, fs}), v, hv,
        c => qc => k => one.runs(Fl.Op.pick{r, Dr.Last.atom(n0), Fl.Atom.loc{0n}, Fl.Atom.imm{Fl.Val.bool(Bool.not(neg))}, Fl.Atom.imm{Fl.Val.bool(neg)}}, n0, p, x, n, q, env, fs, kf, Do.choose(c, D.K.bool(Bool.not(neg)), D.K.bool(neg)), pick.does(r, env, Dr.Last.atom(n0), Fl.Atom.loc{0n}, Fl.Atom.imm{Fl.Val.bool(Bool.not(neg))}, Fl.Atom.imm{Fl.Val.bool(neg)}, b, a, Fl.Val.bool(Bool.not(neg)), Fl.Val.bool(neg), D.K.bool(Bool.not(neg)), D.K.bool(neg), c, R.Cx.env(x), Fl.Code.ret{Fl.Atom.loc{n0}}, fs, e2, e1, {==}, {==}, bool.den(Bool.not(neg), R.Cx.env(x)), bool.den(neg, R.Cx.env(x)), bool.term(Bool.not(neg)), bool.term(neg), qc), new, be, k))(k)
    case Fc.Does.zero{}:
      +e1 = Ki.fst({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      Do.pick.use(Nt.Rel.run(Nt.Rel.eq{}, a, Nt.Number.u32{0}), D.K.bool(True{}), D.K.bool(False{}), w => @+k: Ends(x, n, w, kf) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(Fc.Does.zero{}, n0), env, fs}), v, hv,
        c => qc => k => one.runs(Fl.Op.pick{Nt.Rel.eq{}, Fl.Atom.loc{0n}, Fl.Atom.imm{Fl.Val.u32{0}}, Fl.Atom.imm{Fl.Val.bool(True{})}, Fl.Atom.imm{Fl.Val.bool(False{})}}, n0, p, x, n, q, env, fs, kf, Do.choose(c, D.K.bool(True{}), D.K.bool(False{})), pick.does(Nt.Rel.eq{}, env, Fl.Atom.loc{0n}, Fl.Atom.imm{Fl.Val.u32{0}}, Fl.Atom.imm{Fl.Val.bool(True{})}, Fl.Atom.imm{Fl.Val.bool(False{})}, a, Nt.Number.u32{0}, Fl.Val.bool(True{}), Fl.Val.bool(False{}), D.K.bool(True{}), D.K.bool(False{}), c, R.Cx.env(x), Fl.Code.ret{Fl.Atom.loc{n0}}, fs, e1, {==}, {==}, {==}, bool.den(True{}, R.Cx.env(x)), bool.den(False{}, R.Cx.env(x)), bool.term(True{}), bool.term(False{}), qc), new, be, k))(k)
    case Fc.Does.max{}:
      +e1 = Ki.fst({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      +e2 = Ki.snd({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      Do.pick.use(Nt.Rel.run(Nt.Rel.lt{}, a, b), D.K.num(b), D.K.num(a), w => @+k: Ends(x, n, w, kf) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(Fc.Does.max{}, n0), env, fs}), v, hv,
        c => qc => k => one.runs(Fl.Op.pick{Nt.Rel.lt{}, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Dr.Last.atom(n0), Fl.Atom.loc{0n}}, n0, p, x, n, q, env, fs, kf, Do.choose(c, D.K.num(b), D.K.num(a)), pick.does(Nt.Rel.lt{}, env, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Dr.Last.atom(n0), Fl.Atom.loc{0n}, a, b, Fl.Number.val(b), Fl.Number.val(a), D.K.num(b), D.K.num(a), c, R.Cx.env(x), Fl.Code.ret{Fl.Atom.loc{n0}}, fs, e1, e2, e2, e1, V.val.number(R.Cx.env(x), b), V.val.number(R.Cx.env(x), a), num.term(R.Cx.env(x), b), num.term(R.Cx.env(x), a), qc), new, be, k))(k)
    case Fc.Does.min{}:
      +e1 = Ki.fst({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      +e2 = Ki.snd({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      Do.pick.use(Nt.Rel.run(Nt.Rel.lt{}, a, b), D.K.num(a), D.K.num(b), w => @+k: Ends(x, n, w, kf) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(Fc.Does.min{}, n0), env, fs}), v, hv,
        c => qc => k => one.runs(Fl.Op.pick{Nt.Rel.lt{}, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.loc{0n}, Dr.Last.atom(n0)}, n0, p, x, n, q, env, fs, kf, Do.choose(c, D.K.num(a), D.K.num(b)), pick.does(Nt.Rel.lt{}, env, Fl.Atom.loc{0n}, Dr.Last.atom(n0), Fl.Atom.loc{0n}, Dr.Last.atom(n0), a, b, Fl.Number.val(a), Fl.Number.val(b), D.K.num(a), D.K.num(b), c, R.Cx.env(x), Fl.Code.ret{Fl.Atom.loc{n0}}, fs, e1, e2, e1, e2, V.val.number(R.Cx.env(x), a), V.val.number(R.Cx.env(x), b), num.term(R.Cx.env(x), a), num.term(R.Cx.env(x), b), qc), new, be, k))(k)
    case Fc.Does.cmp{}:
      +e1 = Ki.fst({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      +e2 = Ki.snd({Fl.Atom.val(env, Fl.Atom.loc{0n}) == Some{Fl.Number.val(a)} : Maybe<&2, Fl.Val>}, {Fl.Atom.val(env, Dr.Last.atom(n0)) == Some{Fl.Number.val(b)} : Maybe<&2, Fl.Val>}, see)
      Do.less.use(Nt.Rel.run(Nt.Rel.eq{}, a, b), Nt.Rel.run(Nt.Rel.lt{}, a, b), Nu.Name.val(Nt.Name.eq()), Nu.Name.val(Nt.Name.gt()), w => @+k: Ends(x, n, w, kf) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(Fc.Does.cmp{}, n0), env, fs}), v, hv,
        c => q1 => c2 => q2 => k => cmp.runs(c, c2, n0, p, x, n, q, env, fs, kf, a, b, q1, q2, e1, e2, old(pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))), new(pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt()))),
          z => new2(pick(c, Fl.Val.nullary(Nt.Name.eq()), Fl.Val.nullary(Nt.Name.gt())), z), be, k))(k)
    case Fc.Does.divmod{}:
      Do.pair.use(Nt.Prim.run(Nt.Prim.nat_div{}, a, b), Nt.Prim.run(Nt.Prim.nat_mod{}, a, b), w => @+k: Ends(x, n, w, kf) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(Fc.Does.divmod{}, n0), env, fs}), v, hv,
        i => j => q1 => q2 => k => divmod.runs(n0, p, x, n, q, env, fs, kf, a, b, i, j, q1, q2, see, old(Fl.Number.val(i)),
          new3(Fl.Number.val(i), Fl.Number.val(j)), new2(Fl.Number.val(i), Fl.Number.val(j)), t => new4(Fl.Number.val(i), Fl.Number.val(j), t), be, k))(k)
