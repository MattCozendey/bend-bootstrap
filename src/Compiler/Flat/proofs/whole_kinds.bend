# Wholes keep what the plain code knows: Kd of run_kind.bend holds of the whole code
# ================================================================================
#
# Cd.Code.whole changes only the quantities of pairs, which Kd does not look at, and
# W.Defs.whole keeps the name, the kind and the dead flag of each def.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/proofs/whole.bend as W
import ./specs.bend as Ps
import ./run_kind.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Code/proofs/whole_kinds.bend as Ck
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1

# Generic
# -------

def sh.whole2(a: Cd.Atom, kd: List<&2, Cd.Def>, ss: List<&2, K.Sh>) -> Maybe<&2, K.Sh>:
  K.Atom.sh(a, W.Defs.whole(kd), ss)

def tp(-P: Maybe<&2, K.Sh> -> Data, +x: Maybe<&2, K.Sh>, -y: Maybe<&2, K.Sh>, e: {y == x : Maybe<&2, K.Sh>}, h: P(x)) -> P(y):
  %Equal.sym(Maybe<&2, K.Sh>, y, x, e) : P(_)
  h

def tpb(-P: Bool -> Data, +x: Bool, -y: Bool, e: {y == x : Bool}, h: P(x)) -> P(y):
  %Equal.sym(Bool, y, x, e) : P(_)
  h

def p2.map(-A: Data, -B: Data, -A2: Data, -B2: Data, fa: A -> A2, fb: B -> B2, h: K1.P2(A, B)) -> K1.P2(A2, B2):
  (a, b) = h
  (fa(a), fb(b))

def p3.map(-A: Data, -B: Data, -C: Data, -A2: Data, -B2: Data, -C2: Data, fa: A -> A2, fb: B -> B2, fc: C -> C2, h: K1.P3(A, B, C)) -> K1.P3(A2, B2, C2):
  (a, (b, c)) = h
  (fa(a), (fb(b), fc(c)))

def p4.map(-A: Data, -B: Data, -C: Data, -E: Data, -A2: Data, -B2: Data, -C2: Data, -E2: Data, fa: A -> A2, fb: B -> B2, fc: C -> C2, fe: E -> E2, h: K1.P4(A, B, C, E)) -> K1.P4(A2, B2, C2, E2):
  (a, (b, (c, d))) = h
  (fa(a), (fb(b), (fc(c), fe(d))))

def with.at(m: Maybe<&2, List<&2, K.Sh>>, -f: List<&2, K.Sh> -> Data, -g: List<&2, K.Sh> -> Data, h: K.With(m, f), k: @+vs: List<&2, K.Sh> -> @x: f(vs) -> g(vs)) -> K.With(m, g):
  match m:
    case Some{+vs}:
      k(vs, h)
    case None{}:
      h

def with.whole(+m: Maybe<&2, List<&2, K.Sh>>, -m2: Maybe<&2, List<&2, K.Sh>>, e: {m2 == m : Maybe<&2, List<&2, K.Sh>>}, -f: List<&2, K.Sh> -> Data, -g: List<&2, K.Sh> -> Data, h: K.With(m, f), k: @+vs: List<&2, K.Sh> -> @x: f(vs) -> g(vs)) -> K.With(m2, g):
  %Equal.sym(Maybe<&2, List<&2, K.Sh>>, m2, m, e) : K.With(_, g)
  with.at(m, f, g, h, k)

def apart.map(s: Maybe<&2, K.Sh>, -A: Data, -B: Data, f: A -> B, h: K.Apart(s, A)) -> K.Apart(s, B):
  match s:
    case Some{x}:
      match x:
        case K.Sh.term{}:
          f(h)
        case K.Sh.lab{_}:
          f(h)
        case K.Sh.bad{}:
          h
        case K.Sh.nil{}:
          h
        case K.Sh.list{_}:
          h
        case K.Sh.con{_, _}:
          h
    case None{}:
      h

def mat.map(s: Maybe<&2, K.Sh>, +k: List<&2, Word(8n)>, -A: Data, -B: Data, -A2: Data, -B2: Data, fa: A -> A2, fb: B -> B2, h: K.Mat(s, k, A, B)) -> K.Mat(s, k, A2, B2):
  match s:
    case Some{x}:
      match x:
        case K.Sh.lab{+j}:
          By.bool(Sd.Name.is_eq(j, k), b => @h2: K1.Data.if(b, A, B) -> K1.Data.if(b, A2, B2), h2 => fa(h2), h2 => fb(h2))(h)
        case K.Sh.term{}:
          p2.map(A, B, A2, B2, fa, fb, h)
        case K.Sh.bad{}:
          h
        case K.Sh.nil{}:
          h
        case K.Sh.list{_}:
          h
        case K.Sh.con{_, _}:
          h
    case None{}:
      h

def more.map(s: Maybe<&2, K.Sh>, -A: Data, -B: Data, -A2: Data, -B2: Data, fa: A -> A2, fb: B -> B2, h: K.More(s, A, B)) -> K.More(s, A2, B2):
  match s:
    case Some{x}:
      match x:
        case K.Sh.nil{}:
          fb(h)
        case K.Sh.con{_, _}:
          fa(h)
        case K.Sh.list{_}:
          p2.map(A, B, A2, B2, fa, fb, h)
        case K.Sh.term{}:
          h
        case K.Sh.lab{_}:
          h
        case K.Sh.bad{}:
          h
    case None{}:
      h

def open.map(s: Maybe<&2, K.Sh>, -f: List<&2, K.Sh> -> Data, -g: List<&2, K.Sh> -> Data, k: @+vs: List<&2, K.Sh> -> @x: f(vs) -> g(vs), h: K.Open(s, f)) -> K.Open(s, g):
  match s:
    case Some{x}:
      match x:
        case K.Sh.con{+a, +b}:
          k([a, b], h)
        case K.Sh.list{+n}:
          k([K.Sh.term{}, K.Sh.list{K1.pred(n)}], h)
        case K.Sh.nil{}:
          k([K.Sh.term{}, K.Sh.list{0n}], h)
        case K.Sh.term{}:
          h
        case K.Sh.lab{_}:
          h
        case K.Sh.bad{}:
          h
    case None{}:
      h

def made.map(a: Maybe<&2, K.Sh>, b: Maybe<&2, K.Sh>, -f: K.Sh -> Data, -g: K.Sh -> Data, k: @+s: K.Sh -> @z: f(s) -> g(s), h: K.Made(a, b, f)) -> K.Made(a, b, g):
  match a:
    case Some{+x}:
      match b:
        case Some{+y}:
          (p, (q, r)) = h
          (p, (q, k(K.Sh.con{x, y}, r)))
        case None{}:
          h
    case None{}:
      h

# Names
# -----

def fun.if(+b: Bool, +d: Cd.Def, +w: Cd.Def, rest: Unit -> Maybe<&2, Cd.Def>, rest2: Unit -> Maybe<&2, Cd.Def>, eg: {K.Def.is_fun(Some{w}) == K.Def.is_fun(Some{d}) : Bool},
  h: {K.Def.is_fun(rest2(Unit{})) == K.Def.is_fun(rest(Unit{})) : Bool}) ->
  {K.Def.is_fun(Cd.Def.find.if(b, w, rest2)) == K.Def.is_fun(Cd.Def.find.if(b, d, rest)) : Bool}:
  match b:
    case True{}:
      eg
    case False{}:
      h

# a whole def has the name and the kind of the def
def fun.whole(kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>) -> {K.Def.is_fun(Cd.Def.find(W.Defs.whole(kd), k)) == K.Def.is_fun(Cd.Def.find(kd, k)) : Bool}:
  match kd:
    case Nil{}:
      {==}
    case Con{Cd.Def.fun{+n, +b, +c}, +rest}:
      fun.if(Sd.Name.is_eq(n, k), Cd.Def.fun{n, b, c}, Cd.Def.fun{n, b, Cd.Code.whole(c)}, u => Cd.Def.find(rest, k), u => Cd.Def.find(W.Defs.whole(rest), k), {==}, fun.whole(rest, k))
    case Con{Cd.Def.run{+n, +c}, +rest}:
      fun.if(Sd.Name.is_eq(n, k), Cd.Def.run{n, c}, Cd.Def.run{n, Cd.Code.whole(c)}, u => Cd.Def.find(rest, k), u => Cd.Def.find(W.Defs.whole(rest), k), {==}, fun.whole(rest, k))

def sh.whole(a: Cd.Atom, +kd: List<&2, Cd.Def>, +ss: List<&2, K.Sh>) -> {sh.whole2(a, kd, ss) == K.Atom.sh(a, kd, ss) : Maybe<&2, K.Sh>}:
  match a:
    case Cd.Atom.glo{+k}:
      %fun.whole(kd, k) : {K.Sh.when(K.Def.is_fun(Cd.Def.find(W.Defs.whole(kd), k))) == K.Sh.when(_) : Maybe<&2, K.Sh>}
      {==}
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

def tp.Yes(+a: Cd.Atom, +kd: List<&2, Cd.Def>, +ss: List<&2, K.Sh>, y: (s => K1.Yes(K.Sh.is_term(s)))(K.Atom.sh(a, kd, ss))) -> (s => K1.Yes(K.Sh.is_term(s)))(( sh.whole2(a, kd, ss))):
  tp(s => K1.Yes(K.Sh.is_term(s)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), y)


def con.cong(+x1: Maybe<&2, K.Sh>, -x2: Maybe<&2, K.Sh>, +y1: Maybe<&2, List<&2, K.Sh>>, -y2: Maybe<&2, List<&2, K.Sh>>, e1: {x1 == x2 : Maybe<&2, K.Sh>}, e2: {y1 == y2 : Maybe<&2, List<&2, K.Sh>>}) -> {K.Shs.con(x1, y1) == K.Shs.con(x2, y2) : Maybe<&2, List<&2, K.Sh>>}:
  %e1 : {K.Shs.con(x1, y1) == K.Shs.con(_, y2) : Maybe<&2, List<&2, K.Sh>>}
  %e2 : {K.Shs.con(x1, y1) == K.Shs.con(x1, _) : Maybe<&2, List<&2, K.Sh>>}
  {==}

def shs.whole(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ss: List<&2, K.Sh>) -> {K.Atoms.shs(as, W.Defs.whole(kd), ss) == K.Atoms.shs(as, kd, ss) : Maybe<&2, List<&2, K.Sh>>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      con.cong(sh.whole2(a, kd, ss), K.Atom.sh(a, kd, ss), K.Atoms.shs(rest, W.Defs.whole(kd), ss), K.Atoms.shs(rest, kd, ss), sh.whole(a, kd, ss), shs.whole(rest, kd, ss))

def held.whole(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ss: List<&2, K.Sh>) -> {K.Atoms.held(as, W.Defs.whole(kd), ss) == K.Atoms.held(as, kd, ss) : Maybe<&2, List<&2, K.Sh>>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      con.cong(K.Sh.held(sh.whole2(a, kd, ss)), K.Sh.held(K.Atom.sh(a, kd, ss)), K.Atoms.held(rest, W.Defs.whole(kd), ss), K.Atoms.held(rest, kd, ss),
        (%sh.whole(a, kd, ss) : {K.Sh.held(sh.whole2(a, kd, ss)) == K.Sh.held(_) : Maybe<&2, K.Sh>}; {==}), held.whole(rest, kd, ss))

def terms.whole(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ss: List<&2, K.Sh>) -> {K.Atoms.are_terms(as, W.Defs.whole(kd), ss) == K.Atoms.are_terms(as, kd, ss) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      -t1 = K.Sh.is_term(sh.whole2(a, kd, ss))
      -t2 = Bool.and(t1, K.Atoms.are_terms(rest, W.Defs.whole(kd), ss))
      %{(%sh.whole(a, kd, ss) : {t1 == K.Sh.is_term(_) : Bool}; {==}) : {t1 == K.Sh.is_term(K.Atom.sh(a, kd, ss)) : Bool}} : {t2 == Bool.and(_, K.Atoms.are_terms(rest, kd, ss)) : Bool}
      %terms.whole(rest, kd, ss) : {t2 == Bool.and(t1, _) : Bool}
      {==}

# Codes
# -----

def last.whole(c: Cd.Code, -n: Nat, h: K.Last(c, n)) -> K.Last(Cd.Code.whole(c), n):
  match c:
    case Cd.Code.ret{_}:
      h
    case Cd.Code.lit{_}:
      h
    case Cd.Code.eval{_}:
      h
    case Cd.Code.app{_, _, _}:
      h
    case Cd.Code.apply{_, _, _}:
      h
    case Cd.Code.call{_, _}:
      h
    case Cd.Code.jump{_}:
      h
    case Cd.Code.push{_, _, _}:
      h
    case Cd.Code.tup{_, _, _, _}:
      h
    case Cd.Code.con{_, _, _}:
      h
    case Cd.Code.clo{_, _, _, _}:
      h
    case Cd.Code.exp{_, _, _}:
      h
    case Cd.Code.pap{_, _, _, _}:
      h
    case Cd.Code.open{_, _}:
      h
    case Cd.Code.split{_, _, _}:
      h
    case Cd.Code.unpair{_, _}:
      h
    case Cd.Code.data{_, _}:
      h
    case Cd.Code.mat{_, _, _, _}:
      h
    case Cd.Code.case{_, _, _, _, _}:
      h
    case Cd.Code.rfl{_, _}:
      h
    case Cd.Code.min{_, _}:
      h
    case Cd.Code.cut{_, _}:
      h
    case Cd.Code.more{_, _, _}:
      h
    case Cd.Code.stuck{}:
      h

# the whole of a code gives a list just when it does
def gives.whole(+c: Cd.Code) -> {Ps.gives.whole(c) == Ps.Code.gives(c) : Bool}:
  match c:
    case Cd.Code.con{+a, +b, +c2}:
      {\{Cd.Code.ret: _ => r2 => {==}; \{Cd.Code.lit: _ => r2 => r2; \{Cd.Code.eval: _ => r2 => r2; \{Cd.Code.app: _ => _ => _ => r2 => r2; \{Cd.Code.apply: _ => _ => _ => r2 => r2; \{Cd.Code.call: _ => _ => r2 => r2; \{Cd.Code.jump: _ => r2 => r2; \{Cd.Code.push: _ => _ => _ => r2 => r2; \{Cd.Code.tup: _ => _ => _ => _ => r2 => r2; \{Cd.Code.con: _ => _ => _ => r2 => r2; \{Cd.Code.clo: _ => _ => _ => _ => r2 => r2; \{Cd.Code.exp: _ => _ => _ => r2 => r2; \{Cd.Code.pap: _ => _ => _ => _ => r2 => r2; \{Cd.Code.open: _ => _ => r2 => r2; \{Cd.Code.split: _ => _ => _ => r2 => r2; \{Cd.Code.unpair: _ => _ => r2 => r2; \{Cd.Code.data: _ => _ => r2 => r2; \{Cd.Code.mat: _ => _ => _ => _ => r2 => r2; \{Cd.Code.case: _ => _ => _ => _ => _ => r2 => r2; \{Cd.Code.rfl: _ => _ => r2 => r2; \{Cd.Code.min: _ => _ => r2 => r2; \{Cd.Code.cut: _ => _ => r2 => r2; \{Cd.Code.more: _ => _ => _ => r2 => r2; \{Cd.Code.stuck: r2 => r2; \{}}}}}}}}}}}}}}}}}}}}}}}}} : @c22: Cd.Code -> @r2: {Ps.gives.whole(c22) == Ps.Code.gives(c22) : Bool} -> {Ps.Code.gives(Cd.Code.con{a, b, Cd.Code.whole(c22)}) == Ps.Code.gives(Cd.Code.con{a, b, c22}) : Bool}}(c2, gives.whole(c2))
    case Cd.Code.open{_, d}:
      gives.whole(d)
    case Cd.Code.unpair{_, d}:
      gives.whole(d)
    case Cd.Code.cut{_, d}:
      gives.whole(d)
    case Cd.Code.push{f, _, _}:
      gives.whole(f)
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

# the code c fits in the whole program as it fits in kd
def kd.program(+c: Cd.Code, +kd: List<&2, Cd.Def>, +ss: List<&2, K.Sh>, +g: Bool, h: K.Kd(c, kd, ss, g)) -> K.Kd(c, W.Defs.whole(kd), ss, g):
  match c:
    case Cd.Code.ret{+a}:
      tp(s => K1.Yes(K.Sh.gives(s, g)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), h)
    case Cd.Code.lit{_}:
      h
    case Cd.Code.eval{+a}:
      (x, y) = h
      (x, tp.Yes(a, kd, ss, y))
    case Cd.Code.app{_, +f, +x}:
      (p, (q, r)) = h
      (p, (tp.Yes(f, kd, ss, q), tp.Yes(x, kd, ss, r)))
    case Cd.Code.apply{_, +f, +x}:
      (p, (q, r)) = h
      (p, (tp.Yes(f, kd, ss, q), tp(s => K1.Yes(K.Sh.is_list(s)), K.Atom.sh(x, kd, ss), sh.whole2(x, kd, ss), sh.whole(x, kd, ss), r)))
    case Cd.Code.call{_, as}:
      match as:
        case Nil{}:
          h
        case Con{+a, +rest}:
          (p, q) = h
          (p, tpb(t => K1.Yes(t), K.Atoms.are_terms(as, kd, ss), K.Atoms.are_terms(as, W.Defs.whole(kd), ss), terms.whole(as, kd, ss), q))
    case Cd.Code.jump{_}:
      h
    case Cd.Code.min{+a, +b}:
      (p, (q, r)) = h
      (p, (tp.Yes(a, kd, ss, q), tp.Yes(b, kd, ss, r)))
    case Cd.Code.push{+f, +as, +c2}:
      -t4 = Ps.Code.gives(f)
      -t2 = W.Defs.whole(kd)
      +t1 = Ps.Code.gives(c2)
      with.whole(K.Atoms.held(as, kd, ss), K.Atoms.held(as, t2, ss), held.whole(as, kd, ss), vs => K1.P3({t4 == g : Bool}, K.Kd(c2, kd, ss, t1), K.Kd(f, kd, K.append.first(vs, c2), g)), vs => K1.P3({t4 == g : Bool}, K.Kd(c2, t2, ss, t1), K.Kd(f, t2, K.append.first(vs, c2), g)), h,
        +vs => x => (+t3 = K.append.first(vs, c2); p3.map({t4 == g : Bool}, K.Kd(c2, kd, ss, t1), K.Kd(f, kd, t3, g),
          {t4 == g : Bool}, K.Kd(c2, t2, ss, t1), K.Kd(f, t2, t3, g),
          y => y, y => kd.program(c2, kd, ss, t1, y), y => kd.program(f, kd, t3, g, y), x)))
    case Cd.Code.clo{_, +f, +as, +c2}:
      -t6 = K1.No(Ps.Code.gives(f))
      -t5 = K.Last(c2, K.Shs.length(ss))
      with.whole(K.Atoms.held(as, kd, ss), K.Atoms.held(as, W.Defs.whole(kd), ss), held.whole(as, kd, ss), vs => K1.P4(K1.No(g), t5, t6, K.Kd(f, kd, K.append.term(vs), False{})), vs => K1.P4(K1.No(g), t5, t6, K.Kd(f, W.Defs.whole(kd), K.append.term(vs), False{})), h,
        +vs => x => p4.map(K1.No(g), t5, t6, K.Kd(f, kd, K.append.term(vs), False{}),
          K1.No(g), t5, t6, K.Kd(f, W.Defs.whole(kd), K.append.term(vs), False{}),
          y => y, y => y, y => y, y => kd.program(f, kd, K.append.term(vs), False{}, y), x))
    case Cd.Code.exp{+f, +as, +c2}:
      -t8 = K1.No(Ps.Code.gives(f))
      -t7 = K.Last(c2, K.Shs.length(ss))
      with.whole(K.Atoms.held(as, kd, ss), K.Atoms.held(as, W.Defs.whole(kd), ss), held.whole(as, kd, ss), vs => K1.P4(K1.No(g), t7, t8, K.Kd(f, kd, vs, False{})), vs => K1.P4(K1.No(g), t7, t8, K.Kd(f, W.Defs.whole(kd), vs, False{})), h,
        +vs => x => p4.map(K1.No(g), t7, t8, K.Kd(f, kd, vs, False{}),
          K1.No(g), t7, t8, K.Kd(f, W.Defs.whole(kd), vs, False{}),
          y => y, y => y, y => y, y => kd.program(f, kd, vs, False{}, y), x))
    case Cd.Code.tup{_, +a, +b, +c2}:
      (x, (y, z)) = h
      (tp.Yes(a, kd, ss, x), (tp.Yes(b, kd, ss, y), kd.program(c2, kd, K.append.term(ss), g, z)))
    case Cd.Code.con{+a, +b, +c2}:
      tp(y => K.Made(sh.whole2(a, kd, ss), y, s => K.Kd(c2, W.Defs.whole(kd), K.Shs.append(ss, [s]), g)), K.Atom.sh(b, kd, ss), sh.whole2(b, kd, ss), sh.whole(b, kd, ss),
        tp(x => K.Made(x, K.Atom.sh(b, kd, ss), s => K.Kd(c2, W.Defs.whole(kd), K.Shs.append(ss, [s]), g)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss),
          made.map(K.Atom.sh(a, kd, ss), K.Atom.sh(b, kd, ss), s => K.Kd(c2, kd, K.Shs.append(ss, [s]), g), s => K.Kd(c2, W.Defs.whole(kd), K.Shs.append(ss, [s]), g), s => z => kd.program(c2, kd, K.Shs.append(ss, [s]), g, z), h)))
    case Cd.Code.pap{+k, _, +a, +c2}:
      (l, (p, (q, r))) = h
      (l, (tpb(t => K1.Yes(t), K.Def.is_fun(Cd.Def.find(kd, k)), K.Def.is_fun(Cd.Def.find(W.Defs.whole(kd), k)), fun.whole(kd, k), p), (tp(s => K1.Yes(K.Sh.is_full(s)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), q), kd.program(c2, kd, K.append.term(ss), g, r))))
    case Cd.Code.open{+a, +c2}:
      tp(x => K.Open(x, vs => K.Kd(c2, W.Defs.whole(kd), K.Shs.append(ss, vs), g)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), open.map(K.Atom.sh(a, kd, ss), vs => K.Kd(c2, kd, K.Shs.append(ss, vs), g), vs => K.Kd(c2, W.Defs.whole(kd), K.Shs.append(ss, vs), g), vs => z => kd.program(c2, kd, K.Shs.append(ss, vs), g, z), h))
    case Cd.Code.split{_, +a, +c2}:
      +t9 = K.Shs.append(ss, K.Shs.terms(2n))
      tp(x => K.Apart(x, K.Kd(c2, W.Defs.whole(kd), t9, g)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), apart.map(K.Atom.sh(a, kd, ss), K.Kd(c2, kd, t9, g), K.Kd(c2, W.Defs.whole(kd), t9, g), z => kd.program(c2, kd, t9, g, z), h))
    case Cd.Code.unpair{+a, +c2}:
      +t10 = K.Shs.append(ss, K.Shs.terms(3n))
      tp(x => K.Apart(x, K.Kd(c2, W.Defs.whole(kd), t10, g)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), apart.map(K.Atom.sh(a, kd, ss), K.Kd(c2, kd, t10, g), K.Kd(c2, W.Defs.whole(kd), t10, g), z => kd.program(c2, kd, t10, g, z), h))
    case Cd.Code.data{+a, +c2}:
      tp(x => K.Apart(x, K.Kd(c2, W.Defs.whole(kd), ss, g)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), apart.map(K.Atom.sh(a, kd, ss), K.Kd(c2, kd, ss, g), K.Kd(c2, W.Defs.whole(kd), ss, g), z => kd.program(c2, kd, ss, g, z), h))
    case Cd.Code.rfl{+a, +c2}:
      tp(x => K.Apart(x, K.Kd(c2, W.Defs.whole(kd), ss, g)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), apart.map(K.Atom.sh(a, kd, ss), K.Kd(c2, kd, ss, g), K.Kd(c2, W.Defs.whole(kd), ss, g), z => kd.program(c2, kd, ss, g, z), h))
    case Cd.Code.case{+a, _, +n, +c1, +c2}:
      (p, q) = h
      -t13 = W.Defs.whole(kd)
      +t11 = K.Shs.append(ss, K.Shs.terms(n))
      -t12 = K1.P2(K.Kd(c1, t13, t11, g), K.Kd(c2, t13, ss, g))
      (p, tp(x => K.Apart(x, t12), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), apart.map(K.Atom.sh(a, kd, ss), K1.P2(K.Kd(c1, kd, t11, g), K.Kd(c2, kd, ss, g)), t12, z => p2.map(K.Kd(c1, kd, t11, g), K.Kd(c2, kd, ss, g), K.Kd(c1, t13, t11, g), K.Kd(c2, t13, ss, g), y => kd.program(c1, kd, t11, g, y), y => kd.program(c2, kd, ss, g, y), z), q)))
    case Cd.Code.mat{+a, +k, +c1, +c2}:
      -t14 = W.Defs.whole(kd)
      tp(x => K.Mat(x, k, K.Kd(c1, t14, ss, g), K.Kd(c2, t14, ss, g)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), mat.map(K.Atom.sh(a, kd, ss), k, K.Kd(c1, kd, ss, g), K.Kd(c2, kd, ss, g), K.Kd(c1, t14, ss, g), K.Kd(c2, t14, ss, g), y => kd.program(c1, kd, ss, g, y), y => kd.program(c2, kd, ss, g, y), h))
    case Cd.Code.more{+a, +c1, +c2}:
      -t16 = W.Defs.whole(kd)
      +t15 = K.Atom.fill(ss, a)
      tp(x => K.More(x, K.Kd(c1, t16, t15, g), K.Kd(c2, t16, ss, g)), K.Atom.sh(a, kd, ss), sh.whole2(a, kd, ss), sh.whole(a, kd, ss), more.map(K.Atom.sh(a, kd, ss), K.Kd(c1, kd, t15, g), K.Kd(c2, kd, ss, g), K.Kd(c1, t16, t15, g), K.Kd(c2, t16, ss, g), y => kd.program(c1, kd, t15, g, y), y => kd.program(c2, kd, ss, g, y), h))
    case Cd.Code.cut{+as, +c2}:
      with.whole(K.Atoms.shs(as, kd, ss), K.Atoms.shs(as, W.Defs.whole(kd), ss), shs.whole(as, kd, ss), vs => K.Kd(c2, kd, vs, g), vs => K.Kd(c2, W.Defs.whole(kd), vs, g), h, vs => z => kd.program(c2, kd, vs, g, z))
    case Cd.Code.stuck{}:
      h

# the whole of a code fits as the code does, in the same program kd
def code.whole(+c: Cd.Code, +kd: List<&2, Cd.Def>, +ss: List<&2, K.Sh>, +g: Bool, h: K.Kd(c, kd, ss, g)) -> K.Kd(Cd.Code.whole(c), kd, ss, g):
  match c:
    case Cd.Code.ret{_}:
      h
    case Cd.Code.lit{+v}:
      (x, y) = h
      (x, Ck.const.whole(v, y))
    case Cd.Code.eval{_}:
      h
    case Cd.Code.app{_, _, _}:
      h
    case Cd.Code.apply{_, _, _}:
      h
    case Cd.Code.call{_, _}:
      h
    case Cd.Code.jump{_}:
      h
    case Cd.Code.min{_, _}:
      h
    case Cd.Code.push{+f, +as, +c2}:
      +t2 = Ps.Code.gives(c2)
      -t1 = Ps.gives.whole(c2)
      with.at(K.Atoms.held(as, kd, ss), vs => K1.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, kd, ss, t2), K.Kd(f, kd, K.append.first(vs, c2), g)), vs => K1.P3({Ps.gives.whole(f) == g : Bool}, K.Kd(Cd.Code.whole(c2), kd, ss, t1), K.Kd(Cd.Code.whole(f), kd, K.Shs.append(vs, [K.Sh.first(t1)]), g)), h,
        +vs => x => p3.map({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, kd, ss, t2), K.Kd(f, kd, K.append.first(vs, c2), g),
          {Ps.gives.whole(f) == g : Bool}, K.Kd(Cd.Code.whole(c2), kd, ss, t1), K.Kd(Cd.Code.whole(f), kd, K.Shs.append(vs, [K.Sh.first(t1)]), g),
          y => (%y : {Ps.gives.whole(f) == _ : Bool}; gives.whole(f)),
          y => tpb(t => K.Kd(Cd.Code.whole(c2), kd, ss, t), t2, t1, gives.whole(c2), code.whole(c2, kd, ss, t2, y)),
          y => tpb(t => K.Kd(Cd.Code.whole(f), kd, K.Shs.append(vs, [K.Sh.first(t)]), g), t2, t1, gives.whole(c2), code.whole(f, kd, K.append.first(vs, c2), g, y)), x))
    case Cd.Code.clo{_, +f, +as, +c2}:
      with.at(K.Atoms.held(as, kd, ss), vs => K1.P4(K1.No(g), K.Last(c2, K.Shs.length(ss)), K1.No(Ps.Code.gives(f)), K.Kd(f, kd, K.append.term(vs), False{})), vs => K1.P4(K1.No(g), K.Last(Cd.Code.whole(c2), K.Shs.length(ss)), K1.No(Ps.gives.whole(f)), K.Kd(Cd.Code.whole(f), kd, K.append.term(vs), False{})), h,
        +vs => x => p4.map(K1.No(g), K.Last(c2, K.Shs.length(ss)), K1.No(Ps.Code.gives(f)), K.Kd(f, kd, K.append.term(vs), False{}),
          K1.No(g), K.Last(Cd.Code.whole(c2), K.Shs.length(ss)), K1.No(Ps.gives.whole(f)), K.Kd(Cd.Code.whole(f), kd, K.append.term(vs), False{}),
          y => y, y => last.whole(c2, K.Shs.length(ss), y), y => (%y : {Ps.gives.whole(f) == _ : Bool}; gives.whole(f)), y => code.whole(f, kd, K.append.term(vs), False{}, y), x))
    case Cd.Code.exp{+f, +as, +c2}:
      with.at(K.Atoms.held(as, kd, ss), vs => K1.P4(K1.No(g), K.Last(c2, K.Shs.length(ss)), K1.No(Ps.Code.gives(f)), K.Kd(f, kd, vs, False{})), vs => K1.P4(K1.No(g), K.Last(Cd.Code.whole(c2), K.Shs.length(ss)), K1.No(Ps.gives.whole(f)), K.Kd(Cd.Code.whole(f), kd, vs, False{})), h,
        +vs => x => p4.map(K1.No(g), K.Last(c2, K.Shs.length(ss)), K1.No(Ps.Code.gives(f)), K.Kd(f, kd, vs, False{}),
          K1.No(g), K.Last(Cd.Code.whole(c2), K.Shs.length(ss)), K1.No(Ps.gives.whole(f)), K.Kd(Cd.Code.whole(f), kd, vs, False{}),
          y => y, y => last.whole(c2, K.Shs.length(ss), y), y => (%y : {Ps.gives.whole(f) == _ : Bool}; gives.whole(f)), y => code.whole(f, kd, vs, False{}, y), x))
    case Cd.Code.tup{_, _, _, +c2}:
      (x, (y, z)) = h
      (x, (y, code.whole(c2, kd, K.append.term(ss), g, z)))
    case Cd.Code.con{+a, +b, +c2}:
      made.map(K.Atom.sh(a, kd, ss), K.Atom.sh(b, kd, ss), s => K.Kd(c2, kd, K.Shs.append(ss, [s]), g), s => K.Kd(Cd.Code.whole(c2), kd, K.Shs.append(ss, [s]), g), s => z => code.whole(c2, kd, K.Shs.append(ss, [s]), g, z), h)
    case Cd.Code.pap{_, _, _, +c2}:
      (l, (p, (q, r))) = h
      (last.whole(c2, K.Shs.length(ss), l), (p, (q, code.whole(c2, kd, K.append.term(ss), g, r))))
    case Cd.Code.open{+a, +c2}:
      open.map(K.Atom.sh(a, kd, ss), vs => K.Kd(c2, kd, K.Shs.append(ss, vs), g), vs => K.Kd(Cd.Code.whole(c2), kd, K.Shs.append(ss, vs), g), vs => z => code.whole(c2, kd, K.Shs.append(ss, vs), g, z), h)
    case Cd.Code.split{_, +a, +c2}:
      +t3 = K.Shs.append(ss, K.Shs.terms(2n))
      apart.map(K.Atom.sh(a, kd, ss), K.Kd(c2, kd, t3, g), K.Kd(Cd.Code.whole(c2), kd, t3, g), z => code.whole(c2, kd, t3, g, z), h)
    case Cd.Code.unpair{+a, +c2}:
      +t4 = K.Shs.append(ss, K.Shs.terms(3n))
      apart.map(K.Atom.sh(a, kd, ss), K.Kd(c2, kd, t4, g), K.Kd(Cd.Code.whole(c2), kd, t4, g), z => code.whole(c2, kd, t4, g, z), h)
    case Cd.Code.data{+a, +c2}:
      apart.map(K.Atom.sh(a, kd, ss), K.Kd(c2, kd, ss, g), K.Kd(Cd.Code.whole(c2), kd, ss, g), z => code.whole(c2, kd, ss, g, z), h)
    case Cd.Code.rfl{+a, +c2}:
      apart.map(K.Atom.sh(a, kd, ss), K.Kd(c2, kd, ss, g), K.Kd(Cd.Code.whole(c2), kd, ss, g), z => code.whole(c2, kd, ss, g, z), h)
    case Cd.Code.case{+a, _, +n, +c1, +c2}:
      (p, q) = h
      +t5 = K.Shs.append(ss, K.Shs.terms(n))
      (p, apart.map(K.Atom.sh(a, kd, ss), K1.P2(K.Kd(c1, kd, t5, g), K.Kd(c2, kd, ss, g)), K1.P2(K.Kd(Cd.Code.whole(c1), kd, t5, g), K.Kd(Cd.Code.whole(c2), kd, ss, g)),
        z => p2.map(K.Kd(c1, kd, t5, g), K.Kd(c2, kd, ss, g), K.Kd(Cd.Code.whole(c1), kd, t5, g), K.Kd(Cd.Code.whole(c2), kd, ss, g), y => code.whole(c1, kd, t5, g, y), y => code.whole(c2, kd, ss, g, y), z), q))
    case Cd.Code.mat{+a, +k, +c1, +c2}:
      mat.map(K.Atom.sh(a, kd, ss), k, K.Kd(c1, kd, ss, g), K.Kd(c2, kd, ss, g), K.Kd(Cd.Code.whole(c1), kd, ss, g), K.Kd(Cd.Code.whole(c2), kd, ss, g), y => code.whole(c1, kd, ss, g, y), y => code.whole(c2, kd, ss, g, y), h)
    case Cd.Code.more{+a, +c1, +c2}:
      more.map(K.Atom.sh(a, kd, ss), K.Kd(c1, kd, K.Atom.fill(ss, a), g), K.Kd(c2, kd, ss, g), K.Kd(Cd.Code.whole(c1), kd, K.Atom.fill(ss, a), g), K.Kd(Cd.Code.whole(c2), kd, ss, g), y => code.whole(c1, kd, K.Atom.fill(ss, a), g, y), y => code.whole(c2, kd, ss, g, y), h)
    case Cd.Code.cut{+as, +c2}:
      with.at(K.Atoms.shs(as, kd, ss), vs => K.Kd(c2, kd, vs, g), vs => K.Kd(Cd.Code.whole(c2), kd, vs, g), h, vs => z => code.whole(c2, kd, vs, g, z))
    case Cd.Code.stuck{}:
      h

# and so does its whole
def kd.whole(+c: Cd.Code, +kd: List<&2, Cd.Def>, +ss: List<&2, K.Sh>, +g: Bool, h: K.Kd(c, kd, ss, g)) -> K.Kd(Cd.Code.whole(c), W.Defs.whole(kd), ss, g):
  code.whole(c, W.Defs.whole(kd), ss, g, kd.program(c, kd, ss, g, h))
