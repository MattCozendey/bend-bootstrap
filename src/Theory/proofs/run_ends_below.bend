import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ../live.bend as Lv
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z

# An argument that descends is smaller
# ====================================
#
# Lean: pat_below. When the live check finds an argument no bigger than a piece of a column, then
# in a run it is a closed value of no bigger size, and of a smaller size when the check says less.

# Numbers
# -------

def le.more(c: Nat, +d: Nat, +n: Nat, g: {Nat.is_le(c, d) == True{} : Bool}) -> {Nat.is_le(c, Nat.add(n, d)) == True{} : Bool}:
  %K.add.comm(d, n) : {Nat.is_le(c, _) == True{} : Bool}
  K.le.trans(c, d, Nat.add(d, n), g, K.le.add(d, n))

def le.add(a: Nat, +b: Nat, c: Nat, +d: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_le(c, d) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      g
    case 0n 1n+q:
      le.more(c, d, 1n+q, g)
    case 1n+p 0n:
      K.ff({Nat.is_le(Nat.add(1n+p, c), Nat.add(0n, d)) == True{} : Bool}, h)
    case 1n+p 1n+q:
      le.add(p, q, c, d, h, g)

def le.less(+a: Nat, +b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), h)

# Paths
# -----

def path.eq.cons(x: Bool, y: Bool, +xs: List<&2, Bool>, -ys: List<&2, Bool>, h: {Lv.Path.is_eq.if(x, y, Lv.Path.is_eq(xs, ys)) == True{} : Bool}, r: @y: {Lv.Path.is_eq(xs, ys) == True{} : Bool} -> {xs == ys : List<&2, Bool>}) -> {Con{x, xs} == Con{y, ys} : List<&2, Bool>}:
  match x y:
    case True{} True{}:
      %r(h) : {Con{True{}, xs} == Con{True{}, _} : List<&2, Bool>}
      {==}
    case False{} False{}:
      %r(h) : {Con{False{}, xs} == Con{False{}, _} : List<&2, Bool>}
      {==}
    case True{} False{}:
      K.ff({Con{True{}, xs} == Con{False{}, ys} : List<&2, Bool>}, h)
    case False{} True{}:
      K.ff({Con{False{}, xs} == Con{True{}, ys} : List<&2, Bool>}, h)

def path.eq(xs: List<&2, Bool>, ys: List<&2, Bool>, h: {Lv.Path.is_eq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, Bool>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      K.ff({Nil{} == Con{y, ys} : List<&2, Bool>}, h)
    case Con{x, xs} Nil{}:
      K.ff({Con{x, xs} == Nil{} : List<&2, Bool>}, h)
    case Con{x, +xs} Con{y, +ys}:
      path.eq.cons(x, y, xs, ys, h, z => path.eq(xs, ys, z))

# Pieces that the case tree saw
# -----------------------------

# x is closed, and it is the piece when b is on
def Found(b: Bool, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, -x: Bk.Term) -> Data:
  match b:
    case True{}:
      K.P2({Th.Term.is_closed(x, 0n) == True{} : Bool}, {Z.Args.piece(xs, j, path) == Some{x} : Maybe<&2, Bk.Term>})
    case False{}:
      K.P2({Th.Term.is_closed(x, 0n) == True{} : Bool}, Unit)

def found.closed(b: Bool, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, -x: Bk.Term, f: Found(b, xs, j, path, x)) -> {Th.Term.is_closed(x, 0n) == True{} : Bool}:
  match b:
    case True{}:
      K.p2.fst({Th.Term.is_closed(x, 0n) == True{} : Bool}, {Z.Args.piece(xs, j, path) == Some{x} : Maybe<&2, Bk.Term>}, f)
    case False{}:
      K.p2.fst({Th.Term.is_closed(x, 0n) == True{} : Bool}, Unit, f)

def seen.one(m: Maybe<&2, Lv.Piece>, b: Bool, -x: Bk.Term, -xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, h: {Lv.Piece.is(m, j, path) == True{} : Bool}, s: Z.Seen.one(m, x, b, xs)) -> Found(b, xs, j, path, x):
  match m b:
    case None{} +c:
      K.ff(Found(c, xs, j, path, x), h)
    case Some{Lv.Piece{+c, +at}} True{}:
      +hh = {h : {Bool.and(Nat.is_eq(c, j), Lv.Path.is_eq(at, path)) == True{} : Bool}}
      %K.eq.nat(c, j, K.and.l(Nat.is_eq(c, j), Lv.Path.is_eq(at, path), hh)) : Found(True{}, xs, _, path, x)
      %path.eq(at, path, K.and.r(Nat.is_eq(c, j), Lv.Path.is_eq(at, path), hh)) : Found(True{}, xs, c, _, x)
      s
    case Some{Lv.Piece{+c, +at}} False{}:
      s

def seen.at(ts: List<&2, Maybe<&2, Lv.Piece>>, e: List<&2, Bk.Term>, G: List<&2, Bool>, v: Nat, -xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, h: {Lv.Piece.is(Lv.Tags.at(ts, v), j, path) == True{} : Bool}, s: Z.Seen(ts, e, G, xs)) -> Found(A.Flags.at(G, v), xs, j, path, Ev.Env.sub(e, v)):
  match ts e G v:
    case Nil{} +e +G +v:
      K.ff(Found(A.Flags.at(G, v), xs, j, path, Ev.Env.sub(e, v)), h)
    case Con{_, _} Nil{} +G +v:
      Empty.absurd(Found(A.Flags.at(G, v), xs, j, path, Ev.Env.sub(Nil{}, v)), s)
    case Con{_, _} Con{+x, +e} Nil{} +v:
      Empty.absurd(Found(A.Flags.at(Nil{}, v), xs, j, path, Ev.Env.sub(Con{x, e}, v)), s)
    case Con{m, ts} Con{+x, e} Con{b, G} 0n:
      (s0, _) = s
      seen.one(m, b, x, xs, j, path, h, s0)
    case Con{m, ts} Con{+x, e} Con{b, G} 1n+w:
      (_, s1) = s
      seen.at(ts, e, G, w, xs, j, path, h, s1)

# a tag under d binders is not one of theirs
def under.lt(d: Nat, v: Nat, -ts: List<&2, Maybe<&2, Lv.Piece>>, -j: Nat, -path: List<&2, Bool>, h: {Lv.Piece.is(Lv.Tags.at(Z.Tags.under(d, ts), v), j, path) == True{} : Bool}) -> {Nat.is_lt(v, d) == False{} : Bool}:
  match d v:
    case 0n 0n:
      {==}
    case 0n 1n+w:
      {==}
    case 1n+p 0n:
      K.ff({True{} == False{} : Bool}, h)
    case 1n+p 1n+w:
      under.lt(p, w, ts, j, path, h)

def under.tag(d: Nat, v: Nat, -ts: List<&2, Maybe<&2, Lv.Piece>>, -j: Nat, -path: List<&2, Bool>, h: {Lv.Piece.is(Lv.Tags.at(Z.Tags.under(d, ts), v), j, path) == True{} : Bool}) -> {Lv.Piece.is(Lv.Tags.at(ts, Nat.sub(v, d)), j, path) == True{} : Bool}:
  match d v:
    case 0n +w:
      %Equal.sym(Nat, Nat.sub(w, 0n), w, K.sub.zero(w)) : {Lv.Piece.is(Lv.Tags.at(ts, _), j, path) == True{} : Bool}
      h
    case 1n+p 0n:
      K.ff({Lv.Piece.is(Lv.Tags.at(ts, Nat.sub(0n, 1n+p)), j, path) == True{} : Bool}, h)
    case 1n+p 1n+w:
      under.tag(p, w, ts, j, path, h)

# the variable v under d binders, that the case tree bound to a piece
def seen.var(+ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +v: Nat, -xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +h: {Lv.Piece.is(Lv.Tags.at(Z.Tags.under(d, ts), v), j, path) == True{} : Bool}, s: Z.Seen(ts, e, G, xs)) -> Found(A.Flags.at(G, Nat.sub(v, d)), xs, j, path, Ev.Term.subst(Bk.Term.Var{v}, e, d)):
  +f = {seen.at(ts, e, G, Nat.sub(v, d), xs, j, path, under.tag(d, v, ts, j, path, h), s) : Found(A.Flags.at(G, Nat.sub(v, d)), xs, j, path, Ev.Env.sub(e, Nat.sub(v, d)))}
  %MS.lift_eq(e, d, v) : Found(A.Flags.at(G, Nat.sub(v, d)), xs, j, path, _)
  %Equal.sym(Bool, Nat.is_lt(v, d), False{}, under.lt(d, v, ts, j, path, h)) : Found(A.Flags.at(G, Nat.sub(v, d)), xs, j, path, Ev.Term.lift.at(_, v, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(v, d)), d, 0n)))
  %MS.closed_shift(Ev.Env.sub(e, Nat.sub(v, d)), 0n, d, 0n, found.closed(A.Flags.at(G, Nat.sub(v, d)), xs, j, path, Ev.Env.sub(e, Nat.sub(v, d)), f)) : Found(A.Flags.at(G, Nat.sub(v, d)), xs, j, path, _)
  f

def found.on(b: Bool, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, -x: Bk.Term, eb: {b == True{} : Bool}, f: Found(b, xs, j, path, x)) -> {Z.Args.piece(xs, j, path) == Some{x} : Maybe<&2, Bk.Term>}:
  match b:
    case True{}:
      K.p2.snd({Th.Term.is_closed(x, 0n) == True{} : Bool}, {Z.Args.piece(xs, j, path) == Some{x} : Maybe<&2, Bk.Term>}, f)
    case False{}:
      K.ff({Z.Args.piece(xs, j, path) == Some{x} : Maybe<&2, Bk.Term>}, eb)

def hits.has.if(b: Bool, r: Bool, h: {Bool.or(b, r) == True{} : Bool}, -G: Data, f: @y: {b == True{} : Bool} -> G, g: @y: {r == True{} : Bool} -> G) -> G:
  match b:
    case True{}:
      f({==})
    case False{}:
      g(h)

def hits.at(hs: List<&2, Lv.Hit>, -xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +k: List<&2, Word(8n)>, h: {Lv.Hits.has(hs, j, path, k) == True{} : Bool}, s: Z.Hits(hs, xs)) -> {Z.Args.piece(xs, j, path) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}:
  match hs:
    case Nil{}:
      K.ff({Z.Args.piece(xs, j, path) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}, h)
    case Con{Lv.Hit{+c, +at, +l}, +rest}:
      (+s0, +s1) = s
      hits.has.if(Bool.and(Bool.and(Nat.is_eq(c, j), Lv.Path.is_eq(at, path)), Sd.Name.is_eq(l, k)), Lv.Hits.has(rest, j, path, k), h, {Z.Args.piece(xs, j, path) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>},
        +y => (%K.eq.nat(c, j, K.and.l(Nat.is_eq(c, j), Lv.Path.is_eq(at, path), K.and.l(Bool.and(Nat.is_eq(c, j), Lv.Path.is_eq(at, path)), Sd.Name.is_eq(l, k), y))) : {Z.Args.piece(xs, _, path) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}; %path.eq(at, path, K.and.r(Nat.is_eq(c, j), Lv.Path.is_eq(at, path), K.and.l(Bool.and(Nat.is_eq(c, j), Lv.Path.is_eq(at, path)), Sd.Name.is_eq(l, k), y))) : {Z.Args.piece(xs, c, _) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}; %Pk.name.eq(l, k, K.and.r(Bool.and(Nat.is_eq(c, j), Lv.Path.is_eq(at, path)), Sd.Name.is_eq(l, k), y)) : {Z.Args.piece(xs, c, at) == Some{Bk.Term.Lab{_}} : Maybe<&2, Bk.Term>}; s0),
        y => hits.at(rest, xs, j, path, k, y, s1))

# Values
# ------

def Maybe.vals(m: Maybe<&2, Bk.Term>, +ds: List<&2, Bk.Def>) -> Bool:
  match m:
    case Some{+x}:
      Ev.Eval.vals(ds, x, False{})
    case None{}:
      True{}

def or.on(q: Bk.Quan, +a: Bk.Term, +ds: List<&2, Bk.Def>, h: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, a, False{})) == True{} : Bool}) -> {Maybe.vals(Z.Field.first(q, a), ds) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def step.vals(m: Maybe<&2, Bk.Term>, b: Bool, +ds: List<&2, Bk.Def>, h: {Maybe.vals(m, ds) == True{} : Bool}) -> {Maybe.vals(Z.Piece.step(m, b), ds) == True{} : Bool}:
  match m b:
    case None{} _:
      {==}
    case Some{Bk.Term.Tup{+q, +x, +y}} True{}:
      K.and.r(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})), Ev.Eval.vals(ds, y, False{}), h)
    case Some{Bk.Term.Tup{+q, +x, +y}} False{}:
      or.on(q, x, ds, K.and.l(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})), Ev.Eval.vals(ds, y, False{}), h))
    case Some{Bk.Term.Var{+z0}} _:
      {==}
    case Some{Bk.Term.Ref{+z0}} _:
      {==}
    case Some{Bk.Term.Ann{+z0, +z1}} _:
      {==}
    case Some{Bk.Term.Let{+z0, +z1, +z2}} _:
      {==}
    case Some{Bk.Term.Typ{+z0}} _:
      {==}
    case Some{Bk.Term.Min{+z0, +z1}} _:
      {==}
    case Some{Bk.Term.All{+z0, +z1, +z2}} _:
      {==}
    case Some{Bk.Term.Lam{+z0, +z1}} _:
      {==}
    case Some{Bk.Term.App{+z0, +z1, +z2}} _:
      {==}
    case Some{Bk.Term.Sig{+z0, +z1, +z2}} _:
      {==}
    case Some{Bk.Term.Prj{+z0}} _:
      {==}
    case Some{Bk.Term.Enu{+z0}} _:
      {==}
    case Some{Bk.Term.Lab{+z0}} _:
      {==}
    case Some{Bk.Term.Mat{+z0, +z1, +z2}} _:
      {==}
    case Some{Bk.Term.Efq{}} _:
      {==}
    case Some{Bk.Term.Eql{+z0, +z1, +z2}} _:
      {==}
    case Some{Bk.Term.Rfl{}} _:
      {==}
    case Some{Bk.Term.Rwt{+z0, +z1, +z2}} _:
      {==}

def piece.vals(path: List<&2, Bool>, +xs: List<&2, Ev.Arg>, +j: Nat, +ds: List<&2, Bk.Def>, h: {Maybe.vals(Z.Args.term(xs, j), ds) == True{} : Bool}) -> {Maybe.vals(Z.Args.piece(xs, j, path), ds) == True{} : Bool}:
  match path:
    case Nil{}:
      h
    case Con{+b, +rest}:
      step.vals(Z.Args.piece(xs, j, rest), b, ds, piece.vals(rest, xs, j, ds, h))

# Below
# -----

def some.inj(-x: Bk.Term, -y: Bk.Term, h: {Some{x} == Some{y} : Maybe<&2, Bk.Term>}) -> {x == y : Bk.Term}:
  %h : {x == K.Maybe.or_else(Bk.Term, _, x) : Bk.Term}
  {==}

# x is a closed value, and its size and k more are no bigger than the piece
type Below<-ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, -x: Bk.Term, -k: Nat> is Data:
  Below{
    y: Bk.Term,
    at: {Z.Args.piece(xs, j, path) == Some{y} : Maybe<&2, Bk.Term>},
    vx: {Ev.Eval.vals(ds, x, False{}) == True{} : Bool},
    cx: {Th.Term.is_closed(x, 0n) == True{} : Bool},
    le: {Nat.is_le(Nat.add(k, Z.Term.size(x)), Z.Term.size(y)) == True{} : Bool}
  }

def below.piece(-ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, +x: Bk.Term, +at: {Z.Args.piece(xs, j, path) == Some{x} : Maybe<&2, Bk.Term>}, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, v: {Maybe.vals(Z.Args.piece(xs, j, path), ds) == True{} : Bool}) -> Below<ds, xs, j, path, x, 0n>:
  Below{x, at, (%at : {Maybe.vals(_, ds) == True{} : Bool}; v), cx, K.le.refl(Z.Term.size(x))}

# the same, when it was 1 smaller
def below.weak(-ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, +x: Bk.Term, b: Below<ds, xs, j, path, x, 1n>) -> Below<ds, xs, j, path, x, 0n>:
  match b:
    case Below{+y, at, vx, cx, le}:
      Below{y, at, vx, cx, le.less(Z.Term.size(x), Z.Term.size(y), le)}

# a field of a pair is smaller than the pair
def first.size(q: Bk.Quan, +x: Bk.Term, -y: Bk.Term, +z: Bk.Term, +n: Nat, e: {Z.Field.first(q, x) == Some{y} : Maybe<&2, Bk.Term>}, le: {Nat.is_le(n, Z.Term.size(y)) == True{} : Bool}) -> {Nat.is_le(1n+n, Z.Term.size(Bk.Term.Tup{q, x, z})) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.none.some(Bk.Term, {Nat.is_le(1n+n, Z.Term.size(Bk.Term.Tup{Bk.Quan.Q0{}, x, z})) == True{} : Bool}, y, e)
    case Bk.Quan.Q1{}:
      K.le.trans(n, Z.Term.size(x), Nat.add(Z.Term.size(x), Z.Term.size(z)), (%Equal.sym(Bk.Term, x, y, some.inj(x, y, e)) : {Nat.is_le(n, Z.Term.size(_)) == True{} : Bool}; le), K.le.add(Z.Term.size(x), Z.Term.size(z)))
    case Bk.Quan.Q2{}:
      K.le.trans(n, Z.Term.size(x), Nat.add(Z.Term.size(x), Z.Term.size(z)), (%Equal.sym(Bk.Term, x, y, some.inj(x, y, e)) : {Nat.is_le(n, Z.Term.size(_)) == True{} : Bool}; le), K.le.add(Z.Term.size(x), Z.Term.size(z)))

def second.size(+q: Bk.Quan, +x: Bk.Term, -y: Bk.Term, +z: Bk.Term, +n: Nat, e: {Some{z} == Some{y} : Maybe<&2, Bk.Term>}, le: {Nat.is_le(n, Z.Term.size(y)) == True{} : Bool}) -> {Nat.is_le(1n+n, Z.Term.size(Bk.Term.Tup{q, x, z})) == True{} : Bool}:
  le.more(n, Z.Term.size(z), Z.Quan.count(q, Z.Term.size(x)), (%Equal.sym(Bk.Term, z, y, some.inj(z, y, e)) : {Nat.is_le(n, Z.Term.size(_)) == True{} : Bool}; le))

# what is below a field of a pair is 1 more below the pair
def below.up.at(m: Maybe<&2, Bk.Term>, b: Bool, -ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, +x: Bk.Term, +k: Nat, -y: Bk.Term, em: {Z.Args.piece(xs, j, path) == m : Maybe<&2, Bk.Term>}, e: {Z.Piece.step(m, b) == Some{y} : Maybe<&2, Bk.Term>}, vx: {Ev.Eval.vals(ds, x, False{}) == True{} : Bool}, cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, le: {Nat.is_le(Nat.add(k, Z.Term.size(x)), Z.Term.size(y)) == True{} : Bool}) -> Below<ds, xs, j, path, x, 1n+k>:
  match m b:
    case Some{Bk.Term.Tup{+q, +a, +z}} True{}:
      Below{Bk.Term.Tup{q, a, z}, em, vx, cx, second.size(q, a, y, z, Nat.add(k, Z.Term.size(x)), e, le)}
    case Some{Bk.Term.Tup{+q, +a, +z}} False{}:
      Below{Bk.Term.Tup{q, a, z}, em, vx, cx, first.size(q, a, y, z, Nat.add(k, Z.Term.size(x)), e, le)}
    case None{} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Var{+z0}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Ref{+z0}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Ann{+z0, +z1}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Let{+z0, +z1, +z2}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Typ{+z0}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Min{+z0, +z1}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.All{+z0, +z1, +z2}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Lam{+z0, +z1}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.App{+z0, +z1, +z2}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Sig{+z0, +z1, +z2}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Prj{+z0}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Enu{+z0}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Lab{+z0}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Mat{+z0, +z1, +z2}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Efq{}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Eql{+z0, +z1, +z2}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Rfl{}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)
    case Some{Bk.Term.Rwt{+z0, +z1, +z2}} _:
      K.none.some(Bk.Term, Below<ds, xs, j, path, x, 1n+k>, y, e)

def below.up(+b: Bool, -ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, +j: Nat, +path: List<&2, Bool>, +x: Bk.Term, +k: Nat, w: Below<ds, xs, j, Con{b, path}, x, k>) -> Below<ds, xs, j, path, x, 1n+k>:
  match w:
    case Below{+y, at, vx, cx, le}:
      below.up.at(Z.Args.piece(xs, j, path), b, ds, xs, j, path, x, k, y, {==}, at, vx, cx, le)

# what the first field xa of a pair shows: it is below the first field of the piece, or it is
# dead and closed
def First(-ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, q: Bk.Quan, -xa: Bk.Term, -k: Nat) -> Data:
  match q:
    case Bk.Quan.Q0{}:
      {Th.Term.is_closed(xa, 0n) == True{} : Bool}
    case _:
      Below<ds, xs, j, Con{False{}, path}, xa, k>

# the size that a comparison leaves free
def Cmp.gap(o: Cmp) -> Nat:
  match o:
    case LT{}:
      1n
    case _:
      0n

def pair.size(+sa: Nat, +sb: Nat, +ta: Nat, +tb: Nat, +k: Nat, a: {Nat.is_le(sa, ta) == True{} : Bool}, b: {Nat.is_le(Nat.add(k, sb), tb) == True{} : Bool}) -> {Nat.is_le(Nat.add(k, 1n+Nat.add(sa, sb)), 1n+Nat.add(ta, tb)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(k, 1n+Nat.add(sa, sb)), 1n+Nat.add(k, Nat.add(sa, sb)), K.add.succ(k, Nat.add(sa, sb))) : {Nat.is_le(_, 1n+Nat.add(ta, tb)) == True{} : Bool}
  %K.add.swap(k, sa, sb) : {Nat.is_le(1n+_, 1n+Nat.add(ta, tb)) == True{} : Bool}
  le.add(sa, ta, Nat.add(k, sb), tb, a, b)

def gap.less(o: Cmp, +n: Nat, +m: Nat, h: {Nat.is_le(Nat.add(Cmp.gap(o), n), m) == True{} : Bool}) -> {Nat.is_le(n, m) == True{} : Bool}:
  match o:
    case LT{}:
      le.less(n, m, h)
    case EQ{}:
      h
    case GT{}:
      h

def tup.first.at(r: Bk.Quan, -u: Bk.Term, -y: Bk.Term, -n: Nat, e: {Z.Field.first(r, u) == Some{y} : Maybe<&2, Bk.Term>}, le: {Nat.is_le(n, Z.Term.size(y)) == True{} : Bool}) -> {Nat.is_le(n, Z.Quan.count(r, Z.Term.size(u))) == True{} : Bool}:
  match r:
    case Bk.Quan.Q0{}:
      K.none.some(Bk.Term, {Nat.is_le(n, 0n) == True{} : Bool}, y, e)
    case Bk.Quan.Q1{}:
      %Equal.sym(Bk.Term, u, y, some.inj(u, y, e)) : {Nat.is_le(n, Z.Term.size(_)) == True{} : Bool}
      le
    case Bk.Quan.Q2{}:
      %Equal.sym(Bk.Term, u, y, some.inj(u, y, e)) : {Nat.is_le(n, Z.Term.size(_)) == True{} : Bool}
      le

def tup.first(-ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, r: Bk.Quan, -u: Bk.Term, -w: Bk.Term, -n: Nat, em: {Z.Args.piece(xs, j, path) == Some{Bk.Term.Tup{r, u, w}} : Maybe<&2, Bk.Term>}, -y: Bk.Term, at: {Z.Piece.step(Z.Args.piece(xs, j, path), False{}) == Some{y} : Maybe<&2, Bk.Term>}, le: {Nat.is_le(n, Z.Term.size(y)) == True{} : Bool}) -> {Nat.is_le(n, Z.Quan.count(r, Z.Term.size(u))) == True{} : Bool}:
  tup.first.at(r, u, y, n, (%em : {Z.Piece.step(_, False{}) == Some{y} : Maybe<&2, Bk.Term>}; at), le)

def vals.tup(+ds: List<&2, Bk.Def>, +xa: Bk.Term, +xb: Bk.Term, va: {Ev.Eval.vals(ds, xa, False{}) == True{} : Bool}, vb: {Ev.Eval.vals(ds, xb, False{}) == True{} : Bool}) -> {Bool.and(Ev.Eval.vals(ds, xa, False{}), Ev.Eval.vals(ds, xb, False{})) == True{} : Bool}:
  K.and.i(Ev.Eval.vals(ds, xa, False{}), Ev.Eval.vals(ds, xb, False{}), va, vb)

# a pair whose fields are below the fields of the piece is below the piece
def tup.join(q: Bk.Quan, o: Cmp, +ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, +xa: Bk.Term, +xb: Bk.Term, +r: Cmp, +s: Bk.Quan, +u: Bk.Term, +w: Bk.Term, dead: {Bool.or(Ev.Quan.live(q), Cmp.is_eq(o)) == True{} : Bool}, ng: {Cmp.is_gt(o) == False{} : Bool}, +em: {Z.Args.piece(xs, j, path) == Some{Bk.Term.Tup{s, u, w}} : Maybe<&2, Bk.Term>}, vb: {Ev.Eval.vals(ds, xb, False{}) == True{} : Bool}, cb: {Th.Term.is_closed(xb, 0n) == True{} : Bool}, lb: {Nat.is_le(Nat.add(Cmp.gap(r), Z.Term.size(xb)), Z.Term.size(w)) == True{} : Bool}, f: First(ds, xs, j, path, q, xa, Cmp.gap(o))) -> Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>:
  match q o f:
    case Bk.Quan.Q0{} LT{} _:
      K.ff(Below<ds, xs, j, path, Bk.Term.Tup{Bk.Quan.Q0{}, xa, xb}, 1n>, dead)
    case Bk.Quan.Q0{} EQ{} f:
      Below{Bk.Term.Tup{s, u, w}, em, vb, K.and.i(Th.Term.is_closed(xa, 0n), Th.Term.is_closed(xb, 0n), f, cb),
        pair.size(0n, Z.Term.size(xb), Z.Quan.count(s, Z.Term.size(u)), Z.Term.size(w), Cmp.gap(r), K.le.of_zero(Z.Quan.count(s, Z.Term.size(u))), lb)}
    case Bk.Quan.Q0{} GT{} _:
      K.ft(Below<ds, xs, j, path, Bk.Term.Tup{Bk.Quan.Q0{}, xa, xb}, 0n>, ng)
    case Bk.Quan.Q1{} LT{} Below{+y, at, va, ca, la}:
      Below{Bk.Term.Tup{s, u, w}, em, vals.tup(ds, xa, xb, va, vb), K.and.i(Th.Term.is_closed(xa, 0n), Th.Term.is_closed(xb, 0n), ca, cb),
        le.add(1n+Z.Term.size(xa), Z.Quan.count(s, Z.Term.size(u)), Z.Term.size(xb), Z.Term.size(w), tup.first(ds, xs, j, path, s, u, w, 1n+Z.Term.size(xa), em, y, at, la), gap.less(r, Z.Term.size(xb), Z.Term.size(w), lb))}
    case Bk.Quan.Q1{} EQ{} Below{+y, at, va, ca, la}:
      Below{Bk.Term.Tup{s, u, w}, em, vals.tup(ds, xa, xb, va, vb), K.and.i(Th.Term.is_closed(xa, 0n), Th.Term.is_closed(xb, 0n), ca, cb),
        pair.size(Z.Term.size(xa), Z.Term.size(xb), Z.Quan.count(s, Z.Term.size(u)), Z.Term.size(w), Cmp.gap(r), tup.first(ds, xs, j, path, s, u, w, Z.Term.size(xa), em, y, at, la), lb)}
    case Bk.Quan.Q1{} GT{} _:
      K.ft(Below<ds, xs, j, path, Bk.Term.Tup{Bk.Quan.Q1{}, xa, xb}, 0n>, ng)
    case Bk.Quan.Q2{} LT{} Below{+y, at, va, ca, la}:
      Below{Bk.Term.Tup{s, u, w}, em, vals.tup(ds, xa, xb, va, vb), K.and.i(Th.Term.is_closed(xa, 0n), Th.Term.is_closed(xb, 0n), ca, cb),
        le.add(1n+Z.Term.size(xa), Z.Quan.count(s, Z.Term.size(u)), Z.Term.size(xb), Z.Term.size(w), tup.first(ds, xs, j, path, s, u, w, 1n+Z.Term.size(xa), em, y, at, la), gap.less(r, Z.Term.size(xb), Z.Term.size(w), lb))}
    case Bk.Quan.Q2{} EQ{} Below{+y, at, va, ca, la}:
      Below{Bk.Term.Tup{s, u, w}, em, vals.tup(ds, xa, xb, va, vb), K.and.i(Th.Term.is_closed(xa, 0n), Th.Term.is_closed(xb, 0n), ca, cb),
        pair.size(Z.Term.size(xa), Z.Term.size(xb), Z.Quan.count(s, Z.Term.size(u)), Z.Term.size(w), Cmp.gap(r), tup.first(ds, xs, j, path, s, u, w, Z.Term.size(xa), em, y, at, la), lb)}
    case Bk.Quan.Q2{} GT{} _:
      K.ft(Below<ds, xs, j, path, Bk.Term.Tup{Bk.Quan.Q2{}, xa, xb}, 0n>, ng)

def tup.at(m: Maybe<&2, Bk.Term>, +q: Bk.Quan, +o: Cmp, +ds: List<&2, Bk.Def>, -xs: List<&2, Ev.Arg>, -j: Nat, -path: List<&2, Bool>, +xa: Bk.Term, +xb: Bk.Term, +r: Cmp, -y: Bk.Term, dead: {Bool.or(Ev.Quan.live(q), Cmp.is_eq(o)) == True{} : Bool}, ng: {Cmp.is_gt(o) == False{} : Bool}, em: {Z.Args.piece(xs, j, path) == m : Maybe<&2, Bk.Term>}, eb: {Z.Piece.step(m, True{}) == Some{y} : Maybe<&2, Bk.Term>}, vb: {Ev.Eval.vals(ds, xb, False{}) == True{} : Bool}, cb: {Th.Term.is_closed(xb, 0n) == True{} : Bool}, lb: {Nat.is_le(Nat.add(Cmp.gap(r), Z.Term.size(xb)), Z.Term.size(y)) == True{} : Bool}, f: First(ds, xs, j, path, q, xa, Cmp.gap(o))) -> Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>:
  match m:
    case Some{Bk.Term.Tup{+s, +u, +w}}:
      tup.join(q, o, ds, xs, j, path, xa, xb, r, s, u, w, dead, ng, em, vb, cb, (%Equal.sym(Bk.Term, w, y, some.inj(w, y, eb)) : {Nat.is_le(Nat.add(Cmp.gap(r), Z.Term.size(xb)), Z.Term.size(_)) == True{} : Bool}; lb), f)
    case None{}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Var{+z0}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Ref{+z0}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Ann{+z0, +z1}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Let{+z0, +z1, +z2}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Typ{+z0}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Min{+z0, +z1}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.All{+z0, +z1, +z2}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Lam{+z0, +z1}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.App{+z0, +z1, +z2}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Sig{+z0, +z1, +z2}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Prj{+z0}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Enu{+z0}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Lab{+z0}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Mat{+z0, +z1, +z2}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Efq{}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Eql{+z0, +z1, +z2}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Rfl{}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
    case Some{Bk.Term.Rwt{+z0, +z1, +z2}}:
      K.none.some(Bk.Term, Below<ds, xs, j, path, Bk.Term.Tup{q, xa, xb}, Cmp.gap(Lv.Cmp.then(o, r))>, y, eb)
