# Wholes keep kinds: the whole of a program, a value or a step has the kinds it had
# ===============================================================================
#
# Cd.Code.whole and W.Val.all change only the quantities of pairs, and keep each name, so the
# kinds of kinds.bend hold of the whole book as they hold of the book.

import Base
import ../impl.bend as Cd
import ./kinds.bend as K
import ./whole.bend as W
import ../spec.bend as Ks
import ../../../Shared/shared.bend as Sd
import ../../Naive/proofs/kit.bend as Nk

# Names
# -----

def glo.if(+b: Bool, +d: Cd.Def, +w: Cd.Def, rest: Unit -> Maybe<&2, Cd.Def>, rest2: Unit -> Maybe<&2, Cd.Def>, eg: {K.Sort.glo(Some{w}) == K.Sort.glo(Some{d}) : Maybe<&2, K.Sort>},
  h: {K.Sort.glo(rest2(Unit{})) == K.Sort.glo(rest(Unit{})) : Maybe<&2, K.Sort>}) ->
  {K.Sort.glo(Cd.Def.find.if(b, w, rest2)) == K.Sort.glo(Cd.Def.find.if(b, d, rest)) : Maybe<&2, K.Sort>}:
  match b:
    case True{}:
      eg
    case False{}:
      h

# a whole def has the name and the sort of the def
def glo.whole(kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>) -> {K.Sort.glo(Cd.Def.find(W.Defs.whole(kd), k)) == K.Sort.glo(Cd.Def.find(kd, k)) : Maybe<&2, K.Sort>}:
  match kd:
    case Nil{}:
      {==}
    case Con{Cd.Def.fun{+n, +b, +c}, +rest}:
      glo.if(Sd.Name.is_eq(n, k), Cd.Def.fun{n, b, c}, Cd.Def.fun{n, b, Cd.Code.whole(c)}, u => Cd.Def.find(rest, k), u => Cd.Def.find(W.Defs.whole(rest), k), {==}, glo.whole(rest, k))
    case Con{Cd.Def.run{+n, +c}, +rest}:
      glo.if(Sd.Name.is_eq(n, k), Cd.Def.run{n, c}, Cd.Def.run{n, Cd.Code.whole(c)}, u => Cd.Def.find(rest, k), u => Cd.Def.find(W.Defs.whole(rest), k), {==}, glo.whole(rest, k))

def atom.whole(a: Cd.Atom, +kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>) -> {K.Atom.sort(a, W.Defs.whole(kd), ks) == K.Atom.sort(a, kd, ks) : Maybe<&2, K.Sort>}:
  match a:
    case Cd.Atom.glo{+k}:
      glo.whole(kd, k)
    case Cd.Atom.loc{_}:
      {==}
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.bad{}:
      {==}

def as.whole(+a: Cd.Atom, +kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, -k: K.Sort, h: K.As(a, kd, ks, k)) -> K.As(a, W.Defs.whole(kd), ks, k):
  Equal.trans(Maybe<&2, K.Sort>, K.Atom.sort(a, W.Defs.whole(kd), ks), K.Atom.sort(a, kd, ks), Some{k}, atom.whole(a, kd, ks), h)

def con.cong(+x1: Maybe<&2, K.Sort>, -x2: Maybe<&2, K.Sort>, +y1: Maybe<&2, List<&2, K.Sort>>, -y2: Maybe<&2, List<&2, K.Sort>>, e1: {x1 == x2 : Maybe<&2, K.Sort>}, e2: {y1 == y2 : Maybe<&2, List<&2, K.Sort>>}) ->
  {K.Atoms.sorts.con(x1, y1) == K.Atoms.sorts.con(x2, y2) : Maybe<&2, List<&2, K.Sort>>}:
  %e1 : {K.Atoms.sorts.con(x1, y1) == K.Atoms.sorts.con(_, y2) : Maybe<&2, List<&2, K.Sort>>}
  %e2 : {K.Atoms.sorts.con(x1, y1) == K.Atoms.sorts.con(x1, _) : Maybe<&2, List<&2, K.Sort>>}
  {==}

def atoms.whole(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>) -> {K.Atoms.sorts(as, W.Defs.whole(kd), ks) == K.Atoms.sorts(as, kd, ks) : Maybe<&2, List<&2, K.Sort>>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      con.cong(K.Atom.sort(a, W.Defs.whole(kd), ks), K.Atom.sort(a, kd, ks), K.Atoms.sorts(rest, W.Defs.whole(kd), ks), K.Atoms.sorts(rest, kd, ks), atom.whole(a, kd, ks), atoms.whole(rest, kd, ks))

def terms.whole(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, h: K.Terms(as, kd, ks)) -> K.Terms(as, W.Defs.whole(kd), ks):
  match as:
    case Nil{}:
      h
    case Con{+a, rest}:
      (+x, y) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), terms.whole(rest, kd, ks, y))

# Codes
# -----

def with.at(m: Maybe<&2, List<&2, K.Sort>>, -f: List<&2, K.Sort> -> Data, -g: List<&2, K.Sort> -> Data, h: K.With(m, f), k: @+ks: List<&2, K.Sort> -> @x: f(ks) -> g(ks)) -> K.With(m, g):
  match m:
    case Some{+ks}:
      k(ks, h)
    case None{}:
      h

def with.whole(+m: Maybe<&2, List<&2, K.Sort>>, -m2: Maybe<&2, List<&2, K.Sort>>, e: {m2 == m : Maybe<&2, List<&2, K.Sort>>}, -f: List<&2, K.Sort> -> Data, -g: List<&2, K.Sort> -> Data, h: K.With(m, f), k: @+ks: List<&2, K.Sort> -> @x: f(ks) -> g(ks)) -> K.With(m2, g):
  %Equal.sym(Maybe<&2, List<&2, K.Sort>>, m2, m, e) : K.With(_, g)
  with.at(m, f, g, h, k)

# a constant is whole when it is a constant
def const.whole(v: Cd.Val, +h: K.True(Ks.Val.is_const(v))) -> K.True(Ks.Val.is_const(Cd.Val.whole(v))):
  match v:
    case Cd.Val.lab{_}:
      h
    case Cd.Val.rfl{}:
      h
    case Cd.Val.tup{_, +a, +b}:
      +ca = const.whole(a, Nk.and.l(Ks.Val.is_const(a), Ks.Val.is_const(b), h))
      +cb = const.whole(b, Nk.and.r(Ks.Val.is_const(a), Ks.Val.is_const(b), h))
      %Equal.sym(Bool, Ks.Val.is_const(Cd.Val.whole(a)), True{}, ca) : K.True(Bool.and(_, Ks.Val.is_const(Cd.Val.whole(b))))
      %Equal.sym(Bool, Ks.Val.is_const(Cd.Val.whole(b)), True{}, cb) : K.True(Bool.and(True{}, _))
      {==}
    case Cd.Val.opq{}:
      h
    case Cd.Val.fun{_, _, _}:
      h
    case Cd.Val.exp{_, _}:
      h
    case Cd.Val.pap{_, _, _}:
      h
    case Cd.Val.nil{}:
      h
    case Cd.Val.con{_, _}:
      h
def push.whole(f: Cd.Code, c2: Cd.Code, +kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, +vs: List<&2, K.Sort>, -r: K.Sort,
  rc: @-k: K.Sort -> @h: K.Kd(c2, kd, ks, k) -> K.Kd(Cd.Code.whole(c2), W.Defs.whole(kd), ks, k),
  rf: @+k: K.Sort -> @h: K.Kd(f, kd, K.Sorts.snoc(vs, k), r) -> K.Kd(Cd.Code.whole(f), W.Defs.whole(kd), K.Sorts.snoc(vs, k), r),
  x: Sigma<&2, &2, K.Sort, k => K.P2(K.Kd(c2, kd, ks, k), K.Kd(f, kd, K.Sorts.snoc(vs, k), r))>) ->
  Sigma<&2, &2, K.Sort, k => K.P2(K.Kd(Cd.Code.whole(c2), W.Defs.whole(kd), ks, k), K.Kd(Cd.Code.whole(f), W.Defs.whole(kd), K.Sorts.snoc(vs, k), r))>:
  (+k, (a, b)) = x
  (k, (rc(k, a), rf(k, b)))

def kd.whole(c: Cd.Code, +kd: List<&2, Cd.Def>, +ks: List<&2, K.Sort>, -r: K.Sort, h: K.Kd(c, kd, ks, r)) -> K.Kd(Cd.Code.whole(c), W.Defs.whole(kd), ks, r):
  match c:
    case Cd.Code.ret{+a}:
      as.whole(a, kd, ks, r, h)
    case Cd.Code.lit{+v}:
      (+x, y) = h
      (const.whole(v, x), y)
    case Cd.Code.eval{+a}:
      (+x, y) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), y)
    case Cd.Code.app{_, +f, +x}:
      (+a, (+b, t)) = h
      (as.whole(f, kd, ks, K.Sort.term{}, a), (as.whole(x, kd, ks, K.Sort.term{}, b), t))
    case Cd.Code.apply{_, +f, +x}:
      (+a, (+b, t)) = h
      (as.whole(f, kd, ks, K.Sort.term{}, a), (as.whole(x, kd, ks, K.Sort.list{}, b), t))
    case Cd.Code.call{_, as}:
      (x, t) = h
      (terms.whole(as, kd, ks, x), t)
    case Cd.Code.jump{_}:
      h
    case Cd.Code.push{+f, +as, +c2}:
      with.whole(K.Atoms.sorts(as, kd, ks), K.Atoms.sorts(as, W.Defs.whole(kd), ks), atoms.whole(as, kd, ks),
        vs => Sigma<&2, &2, K.Sort, k => K.P2(K.Kd(c2, kd, ks, k), K.Kd(f, kd, K.Sorts.snoc(vs, k), r))>,
        vs => Sigma<&2, &2, K.Sort, k => K.P2(K.Kd(Cd.Code.whole(c2), W.Defs.whole(kd), ks, k), K.Kd(Cd.Code.whole(f), W.Defs.whole(kd), K.Sorts.snoc(vs, k), r))>,
        h, +vs => x => push.whole(f, c2, kd, ks, vs, r, k => a => kd.whole(c2, kd, ks, k, a), +k => b => kd.whole(f, kd, K.Sorts.snoc(vs, k), r, b), x))
    case Cd.Code.tup{_, +a, +b, c2}:
      (+x, (+y, z)) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), (as.whole(b, kd, ks, K.Sort.term{}, y), kd.whole(c2, kd, K.Sorts.snoc(ks, K.Sort.term{}), r, z)))
    case Cd.Code.con{+a, +b, c2}:
      (+x, (+y, z)) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), (as.whole(b, kd, ks, K.Sort.list{}, y), kd.whole(c2, kd, K.Sorts.snoc(ks, K.Sort.list{}), r, z)))
    case Cd.Code.clo{_, f, +as, c2}:
      (x, z) = h
      (with.whole(K.Atoms.sorts(as, kd, ks), K.Atoms.sorts(as, W.Defs.whole(kd), ks), atoms.whole(as, kd, ks),
        vs => K.Kd(f, kd, K.Sorts.snoc(vs, K.Sort.term{}), K.Sort.term{}), vs => K.Kd(Cd.Code.whole(f), W.Defs.whole(kd), K.Sorts.snoc(vs, K.Sort.term{}), K.Sort.term{}),
        x, +vs => y => kd.whole(f, kd, K.Sorts.snoc(vs, K.Sort.term{}), K.Sort.term{}, y)), kd.whole(c2, kd, K.Sorts.snoc(ks, K.Sort.term{}), r, z))
    case Cd.Code.exp{f, +as, c2}:
      (x, z) = h
      (with.whole(K.Atoms.sorts(as, kd, ks), K.Atoms.sorts(as, W.Defs.whole(kd), ks), atoms.whole(as, kd, ks),
        vs => K.Kd(f, kd, vs, K.Sort.term{}), vs => K.Kd(Cd.Code.whole(f), W.Defs.whole(kd), vs, K.Sort.term{}),
        x, +vs => y => kd.whole(f, kd, vs, K.Sort.term{}, y)), kd.whole(c2, kd, K.Sorts.snoc(ks, K.Sort.term{}), r, z))
    case Cd.Code.pap{_, _, +a, c2}:
      (+x, z) = h
      (as.whole(a, kd, ks, K.Sort.list{}, x), kd.whole(c2, kd, K.Sorts.snoc(ks, K.Sort.term{}), r, z))
    case Cd.Code.open{+a, c2}:
      (+x, z) = h
      (as.whole(a, kd, ks, K.Sort.list{}, x), kd.whole(c2, kd, K.Sorts.snoc(K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.list{}), r, z))
    case Cd.Code.split{_, +a, c2}:
      (+x, z) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), kd.whole(c2, kd, K.Sorts.snoc(K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.term{}), r, z))
    case Cd.Code.unpair{+a, c2}:
      (+x, z) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), kd.whole(c2, kd, K.Sorts.snoc(K.Sorts.snoc(K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.term{}), K.Sort.term{}), r, z))
    case Cd.Code.data{+a, c2}:
      (+x, z) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), kd.whole(c2, kd, ks, r, z))
    case Cd.Code.mat{+a, _, c1, c2}:
      (+x, (y, z)) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), (kd.whole(c1, kd, ks, r, y), kd.whole(c2, kd, ks, r, z)))
    case Cd.Code.case{+a, _, +n, c1, c2}:
      (+x, (y, z)) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), (kd.whole(c1, kd, K.Sorts.append(ks, K.Sorts.terms(n)), r, y), kd.whole(c2, kd, ks, r, z)))
    case Cd.Code.rfl{+a, c2}:
      (+x, z) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), kd.whole(c2, kd, ks, r, z))
    case Cd.Code.min{+a, +b}:
      (+x, (+y, t)) = h
      (as.whole(a, kd, ks, K.Sort.term{}, x), (as.whole(b, kd, ks, K.Sort.term{}, y), t))
    case Cd.Code.cut{+as, c2}:
      with.whole(K.Atoms.sorts(as, kd, ks), K.Atoms.sorts(as, W.Defs.whole(kd), ks), atoms.whole(as, kd, ks),
        vs => K.Kd(c2, kd, vs, r), vs => K.Kd(Cd.Code.whole(c2), W.Defs.whole(kd), vs, r),
        h, +vs => y => kd.whole(c2, kd, vs, r, y))
    case Cd.Code.more{+a, c1, c2}:
      (+x, (y, z)) = h
      (as.whole(a, kd, ks, K.Sort.list{}, x), (kd.whole(c1, kd, ks, r, y), kd.whole(c2, kd, ks, r, z)))
    case Cd.Code.stuck{}:
      h

# Values, states, programs
# ------------------------

# the whole of a value of the shape s, in the whole program
def wf.whole(+v: Cd.Val, +kd: List<&2, Cd.Def>, +s: K.Shape, w: K.Wf(v, kd, s)) -> K.Wf(W.Val.all(v), W.Defs.whole(kd), s):
  match v:
    case Cd.Val.lab{_}:
      match s:
        case K.Shape.one{k}:
          match k:
            case K.Sort.term{}:
              w
            case K.Sort.list{}:
              w
        case K.Shape.env{ks}:
          match ks:
            case Nil{}:
              w
            case Con{_, _}:
              w
    case Cd.Val.rfl{}:
      match s:
        case K.Shape.one{k}:
          match k:
            case K.Sort.term{}:
              w
            case K.Sort.list{}:
              w
        case K.Shape.env{ks}:
          match ks:
            case Nil{}:
              w
            case Con{_, _}:
              w
    case Cd.Val.opq{}:
      match s:
        case K.Shape.one{k}:
          match k:
            case K.Sort.term{}:
              w
            case K.Sort.list{}:
              w
        case K.Shape.env{ks}:
          match ks:
            case Nil{}:
              w
            case Con{_, _}:
              w
    case Cd.Val.tup{_, +a, +b}:
      match s:
        case K.Shape.one{k}:
          match k:
            case K.Sort.term{}:
              (x, y) = w
              (wf.whole(a, kd, K.Shape.one{K.Sort.term{}}, x), wf.whole(b, kd, K.Shape.one{K.Sort.term{}}, y))
            case K.Sort.list{}:
              w
        case K.Shape.env{ks}:
          match ks:
            case Nil{}:
              w
            case Con{_, _}:
              w
    case Cd.Val.fun{_, f, +vs}:
      match s:
        case K.Shape.one{k}:
          match k:
            case K.Sort.term{}:
              (+ks, (x, y)) = w
              (ks, (wf.whole(vs, kd, K.Shape.env{ks}, x), kd.whole(f, kd, K.Sorts.snoc(ks, K.Sort.term{}), K.Sort.term{}, y)))
            case K.Sort.list{}:
              w
        case K.Shape.env{ks}:
          match ks:
            case Nil{}:
              w
            case Con{_, _}:
              w
    case Cd.Val.exp{f, +vs}:
      match s:
        case K.Shape.one{k}:
          match k:
            case K.Sort.term{}:
              (+ks, (x, y)) = w
              (ks, (wf.whole(vs, kd, K.Shape.env{ks}, x), kd.whole(f, kd, ks, K.Sort.term{}, y)))
            case K.Sort.list{}:
              w
        case K.Shape.env{ks}:
          match ks:
            case Nil{}:
              w
            case Con{_, _}:
              w
    case Cd.Val.pap{_, _, +vs}:
      match s:
        case K.Shape.one{k}:
          match k:
            case K.Sort.term{}:
              wf.whole(vs, kd, K.Shape.one{K.Sort.list{}}, w)
            case K.Sort.list{}:
              w
        case K.Shape.env{ks}:
          match ks:
            case Nil{}:
              w
            case Con{_, _}:
              w
    case Cd.Val.nil{}:
      match s:
        case K.Shape.one{k}:
          match k:
            case K.Sort.term{}:
              w
            case K.Sort.list{}:
              w
        case K.Shape.env{ks}:
          match ks:
            case Nil{}:
              w
            case Con{+k, +ks2}:
              w
    case Cd.Val.con{+a, +b}:
      match s:
        case K.Shape.one{k}:
          match k:
            case K.Sort.term{}:
              w
            case K.Sort.list{}:
              (x, y) = w
              (wf.whole(a, kd, K.Shape.one{K.Sort.term{}}, x), wf.whole(b, kd, K.Shape.one{K.Sort.list{}}, y))
        case K.Shape.env{ks}:
          match ks:
            case Nil{}:
              w
            case Con{+k, +ks2}:
              (x, y) = w
              (wf.whole(a, kd, K.Shape.one{k}, x), wf.whole(b, kd, K.Shape.env{ks2}, y))


def fr.whole(fs: List<&2, Cd.Frame>, +kd: List<&2, Cd.Def>, +r: K.Sort, h: K.Fr(fs, kd, r)) -> K.Fr(W.Frames.whole(fs), W.Defs.whole(kd), r):
  match fs:
    case Nil{}:
      h
    case Con{Cd.Frame{f, +vs}, rest}:
      (+ks, (+k, (x, (y, z)))) = h
      (ks, (k, (wf.whole(vs, kd, K.Shape.env{ks}, x), (kd.whole(f, kd, K.Sorts.snoc(ks, r), k, y), fr.whole(rest, kd, k, z)))))

def ws.whole(t: Cd.State, +kd: List<&2, Cd.Def>, w: K.Ws(t, kd)) -> K.Ws(W.State.whole(t), W.Defs.whole(kd)):
  match t:
    case Cd.State{c, +e, fs}:
      (+ks, (+r, (x, (y, z)))) = w
      (ks, (r, (wf.whole(e, kd, K.Shape.env{ks}, x), (kd.whole(c, kd, ks, r, y), fr.whole(fs, kd, r, z)))))

def df.whole(d: Cd.Def, +kd: List<&2, Cd.Def>, h: K.Df(d, kd)) -> K.Df(Cd.Def.whole(d), W.Defs.whole(kd)):
  match d:
    case Cd.Def.fun{_, _, c}:
      kd.whole(c, kd, [K.Sort.list{}], K.Sort.term{}, h)
    case Cd.Def.run{_, c}:
      kd.whole(c, kd, [K.Sort.list{}], K.Sort.term{}, h)

def dfs.of(ds: List<&2, Cd.Def>, +kd: List<&2, Cd.Def>, h: K.Dfs(ds, kd)) -> K.Dfs(W.Defs.whole(ds), W.Defs.whole(kd)):
  match ds:
    case Nil{}:
      h
    case Con{d, rest}:
      (x, y) = h
      (df.whole(d, kd, x), dfs.of(rest, kd, y))

# The obligations
# ---------------

# the whole of a program whose defs have their kinds has them too
def dfs.whole(+kd: List<&2, Cd.Def>, p: K.Dfs(kd, kd)) -> K.Dfs(W.Defs.whole(kd), W.Defs.whole(kd)):
  dfs.of(kd, kd, p)

# the whole of a step whose kinds hold, in the whole program
def wp.whole(+s: Cd.Step, +kd: List<&2, Cd.Def>, w: K.Wp(s, kd)) -> K.Wp(W.Step.whole(s), W.Defs.whole(kd)):
  match s:
    case Cd.Step.next{t}:
      ws.whole(t, kd, w)
    case Cd.Step.done{+v}:
      wf.whole(v, kd, K.Shape.one{K.Sort.term{}}, w)
    case Cd.Step.stuck{}:
      w
    case Cd.Step.wrong{}:
      w
