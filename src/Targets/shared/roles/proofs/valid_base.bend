# roles: the program of a role, in general
# =========================================
#
# rs: the runtime of the role, r: the one before; ss: the functions that start the program; gl: those of the role, with the bounds es; ps: the homes
# of the program of the ordinary law, and hs: those of the role.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/valid.bend as V
import ./valid_deep.bend as D
import ./valid_grow.bend as G
import ./valid_need.bend as N
import ./valid_role.bend as R
import ./valid_site.bend as Si
import ./valid_sub.bend as S

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

def Parts() -> Data:
  List<&2, Nt.Part>

# the number of the first function of the role
def At(+ss: Funs()) -> Nat:
  Nat.add(127n, R.Len(ss))

# all functions
def All(rs: Funs(), +ss: Funs(), gl: Funs(), hs: Parts()) -> Funs():
  R.Cat(R.New(rs, ss, gl), Nt.Parts.funs(hs))

# More functions at the end
# -------------------------

def in.with(b: Bool, +d: Nt.Fun, +n: Nat, +rest: Funs(), +ys: Funs(), +f: Nt.Fn, h: V.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(b, d, u => Nt.Fun.find(rest, f)), n))), g: S.In(rest, f, n) -> S.In(R.Cat(rest, ys), f, n)) ->
  V.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(b, d, u => Nt.Fun.find(R.Cat(rest, ys), f)), n))):
  match b h:
    case True{} h:
      h
    case False{} h:
      g(h)

def in.app(xs: Funs(), +ys: Funs(), +f: Nt.Fn, +n: Nat, h: S.In(xs, f, n)) -> S.In(R.Cat(xs, ys), f, n):
  match xs h:
    case Nil{} h:
      K.ff(S.In(ys, f, n), h)
    case Con{+d, +rest} h:
      in.with(Nt.Fun.is_at(d, f), d, n, rest, ys, f, h, x => in.app(rest, ys, f, n, x))

def takes.app(xs: Funs(), +ys: Funs(), +n: Nat, h: V.T(Nt.Fun.any_takes(xs, n))) -> V.T(Nt.Fun.any_takes(R.Cat(xs, ys), n)):
  match xs h:
    case Nil{} h:
      K.ff(V.T(Nt.Fun.any_takes(ys, n)), h)
    case Con{Nt.Fun{_, +m, _}, +rest} h:
      N.or.take(Nat.is_le(n, m), Nt.Fun.any_takes(rest, n), Nat.is_le(n, m), Nt.Fun.any_takes(R.Cat(rest, ys), n), x => x, x => takes.app(rest, ys, n, x), h)

# The functions of the runtime
# ----------------------------

# those that a role goes on with
def Low() -> N.Sigs():
  [N.Sig{8n, 1n, 0n}, N.Sig{9n, 3n, 0n}, N.Sig{13n, 1n, 1n}, N.Sig{92n, 4n, 5n}, N.Sig{28n, 1n, 6n}, N.Sig{26n, 1n, 14n}, N.Sig{27n, 4n, 7n}, N.Sig{31n, 1n, 4n}, N.Sig{42n, 2n, 14n},
    N.Sig{43n, 3n, 14n}, N.Sig{44n, 4n, 14n}, N.Sig{45n, 5n, 14n}, N.Sig{46n, 6n, 14n}, N.Sig{47n, 7n, 14n}, N.Sig{48n, 8n, 14n}, N.Sig{49n, 9n, 14n}, N.Sig{50n, 10n, 14n}, N.Sig{51n, 11n, 14n},
    N.Sig{52n, 12n, 14n}, N.Sig{53n, 13n, 14n}, N.Sig{54n, 14n, 14n}, N.Sig{55n, 15n, 14n}, N.Sig{56n, 16n, 14n}, N.Sig{57n, 17n, 14n}, N.Sig{58n, 18n, 14n}, N.Sig{59n, 19n, 14n}, N.Sig{60n, 20n, 14n},
    N.Sig{61n, 21n, 14n}, N.Sig{62n, 22n, 14n}, N.Sig{63n, 23n, 14n}, N.Sig{64n, 24n, 14n}, N.Sig{65n, 25n, 14n}, N.Sig{66n, 26n, 14n}, N.Sig{111n, 27n, 14n}, N.Sig{112n, 28n, 14n},
    N.Sig{113n, 29n, 14n}, N.Sig{114n, 30n, 14n}, N.Sig{115n, 31n, 14n}, N.Sig{116n, 32n, 14n}, N.Sig{117n, 33n, 14n}, N.Sig{118n, 34n, 14n}, N.Sig{119n, 35n, 14n}, N.Sig{120n, 36n, 14n},
    N.Sig{121n, 37n, 14n}, N.Sig{122n, 38n, 14n}, N.Sig{123n, 39n, 14n}, N.Sig{124n, 40n, 14n}, N.Sig{125n, 41n, 14n}, N.Sig{126n, 42n, 14n}]

def Sig.test(s: N.Sig, +fs: Funs(), +ds: Nats()) -> Bool:
  match s:
    case N.Sig{+u, m, e}:
      Nt.Fun.is_in(fs, Nt.Fn.rt{u}, m) && Nat.is_eq(Nt.Fn.depth(Nt.Fn.rt{u}, ds), e)
    case N.Def{_, _}:
      False{}

def Sigs.test(ts: N.Sigs(), +fs: Funs(), +ds: Nats()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Sig.test(t, fs, ds) && Sigs.test(rest, fs, ds)

def sig.of(s: N.Sig, +fs: Funs(), +gs: Funs(), +ds: Nats(), +h: V.T(Sig.test(s, fs, ds))) -> N.Sig.ok(s, R.Cat(fs, gs), ds):
  match s h:
    case N.Sig{+u, +m, +e} +h:
      +a = Nt.Fun.is_in(fs, Nt.Fn.rt{u}, m)
      +b = Nat.is_eq(Nt.Fn.depth(Nt.Fn.rt{u}, ds), e)
      (in.app(fs, gs, Nt.Fn.rt{u}, m, K.and.l(a, b, h)), K.eq.nat(Nt.Fn.depth(Nt.Fn.rt{u}, ds), e, K.and.r(a, b, h)))
    case N.Def{+f, +m} h:
      K.ff(N.Sig.ok(N.Def{f, m}, R.Cat(fs, gs), ds), h)

def sigs.of(ts: N.Sigs(), +fs: Funs(), +gs: Funs(), +ds: Nats(), +h: V.T(Sigs.test(ts, fs, ds))) -> N.Sigs.ok(ts, R.Cat(fs, gs), ds):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      +a = Sig.test(t, fs, ds)
      +b = Sigs.test(rest, fs, ds)
      (sig.of(t, fs, gs, ds, K.and.l(a, b, h)), sigs.of(rest, fs, gs, ds, K.and.r(a, b, h)))

# what the test says of rs, when more functions follow
def Runs(+rs: Funs(), +ds: Nats()) -> Bool:
  Sigs.test(Low(), rs, ds) && Nt.Fun.any_takes(rs, N.Goto.most()) && Nt.Fun.is_in(rs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n) && Nt.Fun.is_in(rs, Nt.Fn.rt{Rt.Rt.run()}, 2n) && D.are.these(rs, R.First(), ds) && Nat.is_eq(R.Len(rs), 127n)

def Known(+rs: Funs(), +fs: Funs(), +ds: Nats()) -> Data:
  K.P2(N.Know(Low(), fs, ds), K.P2(S.In(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n), K.P2(S.In(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n), K.P2(N.Bounds(rs, R.First(), ds), {R.Len(rs) == 127n : Nat}))))

def known.app(+rs: Funs(), +gs: Funs(), +ds: Nats(), +h: V.T(Runs(rs, ds))) -> Known(rs, R.Cat(rs, gs), ds):
  +a = Sigs.test(Low(), rs, ds)
  +b = Nt.Fun.any_takes(rs, N.Goto.most())
  +c = Nt.Fun.is_in(rs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
  +d = Nt.Fun.is_in(rs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
  +e = D.are.these(rs, R.First(), ds)
  +f = Nat.is_eq(R.Len(rs), 127n)
  +h5 = {K.and.l(a && b && c && d && e, f, h) : V.T(a && b && c && d && e)}
  +h4 = {K.and.l(a && b && c && d, e, h5) : V.T(a && b && c && d)}
  +h3 = {K.and.l(a && b && c, d, h4) : V.T(a && b && c)}
  +h2 = {K.and.l(a && b, c, h3) : V.T(a && b)}
  ((sigs.of(Low(), rs, gs, ds, K.and.l(a, b, h2)), takes.app(rs, gs, N.Goto.most(), K.and.r(a, b, h2))),
    (in.app(rs, gs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, K.and.r(a && b, c, h3)), (in.app(rs, gs, Nt.Fn.rt{Rt.Rt.run()}, 2n, K.and.r(a && b && c, d, h4)),
      (D.these.bounds(rs, R.First(), ds, K.and.r(a && b && c && d, e, h5)), K.eq.nat(R.Len(rs), 127n, K.and.r(a && b && c && d && e, f, h))))))

def app.assoc(xs: Funs(), +ys: Funs(), +zs: Funs()) -> {R.Cat(R.Cat(xs, ys), zs) == R.Cat(xs, R.Cat(ys, zs)) : Funs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Funs(), Funs(), r => Con{x, r}, R.Cat(R.Cat(rest, ys), zs), R.Cat(rest, R.Cat(ys, zs)), app.assoc(rest, ys, zs))

def known.of(+rs: Funs(), +ss: Funs(), +gl: Funs(), +hs: Parts(), +ds: Nats(), +h: V.T(Runs(rs, ds))) -> Known(rs, All(rs, ss, gl, hs), ds):
  +a = R.Cat(ss, gl)
  +b = Nt.Parts.funs(hs)
  %Equal.sym(Funs(), R.Cat(R.Cat(rs, a), b), R.Cat(rs, R.Cat(a, b)), app.assoc(rs, a, b)) : Known(rs, _, ds)
  known.app(rs, R.Cat(a, b), ds, h)

# The functions of the role
# -------------------------

def Named(+rs: Funs(), +ss: Funs(), +gl: Funs()) -> Data:
  G.Named(R.New(rs, ss, gl), Nt.Home.rt{}, 0n)

def has(+rs: Funs(), +ss: Funs(), +gl: Funs(), +hs: Parts(), +l: {R.Len(rs) == 127n : Nat}, +n: Named(rs, ss, gl), +j: Nat, +m: Nat, h: V.T(R.Starts(G.Drop(j, gl), m))) -> S.In(All(rs, ss, gl, hs), Nt.Fn.rt{Nat.add(j, At(ss))}, m):
  %l : S.In(All(rs, ss, gl, hs), Nt.Fn.rt{Nat.add(j, Nat.add(_, R.Len(ss)))}, m)
  R.role.has(rs, ss, gl, Nt.Parts.funs(hs), j, m, n, h)

def seg(+rs: Funs(), +ss: Funs(), +gl: Funs(), +hs: Parts(), +l: {R.Len(rs) == 127n : Nat}, +n: Named(rs, ss, gl), +j: Nat, +gs: Funs(), +more: Funs(), +e: {G.Drop(j, gl) == R.Cat(gs, more) : Funs()}, h: R.Numbers(gs, Nat.add(j, At(ss)))) ->
  Gc.Funs.in(gs, All(rs, ss, gl, hs)):
  R.role.seg(rs, ss, gl, Nt.Parts.funs(hs), j, gs, more, n, e, (%Equal.sym(Nat, R.Len(rs), 127n, l) : R.Numbers(gs, Nat.add(j, Nat.add(_, R.Len(ss)))); h))

# a row of the table of what a function goes on with
def row(+rs: Funs(), +ss: Funs(), +gl: Funs(), +hs: Parts(), +es: Nats(), +l: {R.Len(rs) == 127n : Nat}, +n: Named(rs, ss, gl), +small: D.Smalls(es), +j: Nat, +m: Nat, +e: Nat, h: V.T(R.Starts(G.Drop(j, gl), m)), g: {List.get(&2, Nat, es, j) == Some{e} : Maybe<&2, Nat>}) ->
  N.Sig.ok(N.Sig{Nat.add(j, At(ss)), m, e}, All(rs, ss, gl, hs), R.Deep(ss, es)):
  (has(rs, ss, gl, hs, l, n, j, m, h), R.nth(es, At(ss), R.Deep(ss, es), j, e, R.bounds.at(ss, es, small), g))

# The whole program
# -----------------

# what the program of the ordinary law gives, before a function of the role is known to be valid
def Has(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: Parts(), +hs: Parts()) -> Data:
  K.P2(G.Are(R.Homes(R.New(rs, ss, gl), hs)), S.Sub(R.Whole(R.Cat(r, ss), ps), All(rs, ss, gl, hs)))

def names(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: Parts(), +hs: Parts(), +l: {R.Len(r) == 127n : Nat}, +same: V.T(R.are.same(r, rs)), num: R.Numbers(gl, At(ss)), +n: G.Are(R.Homes(R.Cat(r, ss), ps)), +gh: G.Grown(ps, hs)) -> Has(r, rs, ss, gl, ps, hs):
  +ng = {(%Equal.sym(Nat, R.Len(r), 127n, l) : G.Named(gl, Nt.Home.rt{}, Nat.add(_, R.Len(ss))); R.numbers.named(gl, At(ss), num)) : G.Named(gl, Nt.Home.rt{}, Nat.add(R.Len(r), R.Len(ss)))}
  +a = R.Homes(R.Cat(r, ss), ps)
  +b = R.Homes(R.New(rs, ss, gl), hs)
  +g = {R.grown(r, rs, ss, gl, ps, hs, same, ng, gh) : G.Grown(a, b)}
  (G.grown.named(a, b, n, g), G.grown.sub(a, b, n, g))

def start.named(+r: Funs(), +ss: Funs(), +ps: Parts(), +l: {R.Len(r) == 127n : Nat}, +n: G.Are(R.Homes(R.Cat(r, ss), ps))) -> G.Named(ss, Nt.Home.rt{}, 127n):
  %l : G.Named(ss, Nt.Home.rt{}, _)
  %G.add.zero(R.Len(r)) : G.Named(ss, Nt.Home.rt{}, _)
  R.named.tail(r, ss, 0n, G.part.named(Nt.Home.rt{}, R.Cat(r, ss), ps, n))

def pairs.app(as: Funs(), xs: Nats(), +bs: Funs(), +ys: Nats(), a: D.Pairs(as, xs), b: D.Pairs(bs, ys)) -> D.Pairs(R.Cat(as, bs), R.Join(xs, ys)):
  match as xs a:
    case Nil{} Nil{} _:
      b
    case Con{_, +r} Con{_, +s} a:
      pairs.app(r, s, bs, ys, a, b)
    case Nil{} Con{+x, +s} a:
      Empty.absurd(D.Pairs(bs, Con{x, R.Join(s, ys)}), a)
    case Con{+x, +r} Nil{} a:
      Empty.absurd(D.Pairs(Con{x, R.Cat(r, bs)}, ys), a)

def smalls.app(xs: Nats(), +ys: Nats(), a: D.Smalls(xs), b: D.Smalls(ys)) -> D.Smalls(R.Join(xs, ys)):
  match xs a:
    case Nil{} _:
      b
    case Con{_, +rest} Tuple{h, a}:
      (h, smalls.app(rest, ys, a, b))

# FACT: the program of a role is valid when its functions are, in their places
def whole(~memory: Rt.Layout, +r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +es: Nats(), +ps: Parts(), +hs: Parts(), +l: {R.Len(r) == 127n : Nat}, +n: G.Are(R.Homes(R.Cat(r, ss), ps)), +has: Has(r, rs, ss, gl, ps, hs),
  +known: Known(rs, All(rs, ss, gl, hs), R.Deep(ss, es)), +num: R.Numbers(gl, At(ss)), +pairs: D.Pairs(gl, es), +small: D.Smalls(es),
  +as: N.Are(rs, R.First(), All(rs, ss, gl, hs), R.Deep(ss, es)), +bs: N.Are(ss, Si.ends(ss), All(rs, ss, gl, hs), R.Deep(ss, es)), +cs: N.Are(gl, es, All(rs, ss, gl, hs), R.Deep(ss, es)),
  +ds: N.Are(Nt.Parts.funs(hs), Si.ends(Nt.Parts.funs(hs)), All(rs, ss, gl, hs), R.Deep(ss, es))) ->
  {Nt.Program.is_valid(Rup.Source.program(~memory, Rup.Source{rs, R.Cat(ss, gl), hs}), R.Deep(ss, es)) == True{} : Bool}:
  match has known:
    case Tuple{+na, _} Tuple{_, Tuple{+al, Tuple{+ru, Tuple{+br, _}}}}:
      +w = All(rs, ss, gl, hs)
      +d = R.Deep(ss, es)
      +x = R.Join(Si.ends(ss), es)
      R.valid(~memory, rs, R.Cat(ss, gl), hs, R.Join(R.First(), x), d, na, al, ru,
        D.bounds.app(rs, R.First(), R.Cat(ss, gl), x, d, br, D.bounds.app(ss, Si.ends(ss), gl, es, d,
          D.bounds.of(ss, Si.ends(ss), 127n, d, start.named(r, ss, ps, l, n), D.ends.pairs(ss), R.bounds.start(ss, es)),
          D.bounds.of(gl, es, At(ss), d, R.numbers.named(gl, At(ss), num), pairs, R.bounds.at(ss, es, small)))),
        N.are.app(rs, R.First(), R.Cat(ss, gl), x, w, d, as, N.are.app(ss, Si.ends(ss), gl, es, w, d, bs, cs)), ds)

# From the ordinary law
# ---------------------

def Old(+r: Funs(), +ss: Funs(), +ps: Parts()) -> Funs():
  R.Whole(R.Cat(r, ss), ps)

# what is left to show for a role
def Left(+rs: Funs(), +gl: Funs(), +es: Nats(), +hs: Parts(), +w: Funs(), +d: Nats()) -> Data:
  K.P2(N.Are(rs, R.First(), w, d), K.P2(N.Are(gl, es, w, d), N.Are(Nt.Parts.funs(hs), Si.ends(Nt.Parts.funs(hs)), w, d)))

# and what is known for it
def Given(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: Parts(), +hs: Parts(), +w: Funs(), +d: Nats()) -> Data:
  K.P2(Named(rs, ss, gl), K.P2({R.Len(rs) == 127n : Nat}, K.P2(N.Know(Low(), w, d), K.P2(S.Sub(Old(r, ss, ps), w), K.P2(N.Are(r, R.First(), w, d), K.P2(G.Are(hs), S.Sub(Nt.Parts.funs(hs), w)))))))

def core.end(~memory: Rt.Layout, +r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +es: Nats(), +ps: Parts(), +hs: Parts(), +l: {R.Len(r) == 127n : Nat}, +past: {D.Drop(R.Len(r), V.Depths()) == Nil{} : Nats()},
  +num: R.Numbers(gl, At(ss)), +pairs: D.Pairs(gl, es), +small: D.Smalls(es), +n: G.Are(R.Homes(R.Cat(r, ss), ps)), +g: R.Good(R.Cat(r, ss), ps), +has: Has(r, rs, ss, gl, ps, hs), +known: Known(rs, All(rs, ss, gl, hs), R.Deep(ss, es)),
  +left: Left(rs, gl, es, hs, All(rs, ss, gl, hs), R.Deep(ss, es))) -> {Nt.Program.is_valid(Rup.Source.program(~memory, Rup.Source{rs, R.Cat(ss, gl), hs}), R.Deep(ss, es)) == True{} : Bool}:
  match has left:
    case Tuple{+na, +sub} Tuple{+as, Tuple{+cs, +ds}}:
      whole(~memory, r, rs, ss, gl, es, ps, hs, l, n, (na, sub), known, num, pairs, small, as, R.stay.start(r, ss, ps, All(rs, ss, gl, hs), R.More(ss, es), sub, past, g), cs, ds)

# a program has the functions of its homes
def self(+fs: Funs(), +hs: Parts(), +n: G.Are(R.Homes(fs, hs))) -> S.Sub(Nt.Parts.funs(hs), R.Cat(fs, Nt.Parts.funs(hs))):
  +h = {Nt.Home.rt{} : Nt.Home}
  +r = {G.part.rest(h, fs, hs, n) : G.Are(hs)}
  G.sub.skip(Nt.Parts.funs(hs), fs, Nt.Parts.funs(hs), h, G.part.named(h, fs, hs, n), G.off.parts(hs, h, G.part.new(h, fs, hs, n), r), G.grown.sub(hs, hs, r, R.grown.refl(hs)))

def given(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +es: Nats(), +ps: Parts(), +hs: Parts(), +firsts: V.T(D.are.these(r, R.First(), V.Depths())), +g: R.Good(R.Cat(r, ss), ps), has: Has(r, rs, ss, gl, ps, hs), known: Known(rs, All(rs, ss, gl, hs), R.Deep(ss, es))) ->
  Given(r, rs, ss, gl, ps, hs, All(rs, ss, gl, hs), R.Deep(ss, es)):
  match has known:
    case Tuple{+na, +sub} Tuple{+low, Tuple{_, Tuple{_, Tuple{_, +l}}}}:
      (G.part.named(Nt.Home.rt{}, R.New(rs, ss, gl), hs, na), (l, (low, (sub, (R.stay.first(r, ss, ps, All(rs, ss, gl, hs), R.More(ss, es), sub, firsts, g), (G.part.rest(Nt.Home.rt{}, R.New(rs, ss, gl), hs, na), self(R.New(rs, ss, gl), hs, na)))))))

# FACT: a role is valid, when its functions are, where they stand
def core(~memory: Rt.Layout, +r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +es: Nats(), +ps: Parts(), +hs: Parts(), +l: {R.Len(r) == 127n : Nat}, +past: {D.Drop(R.Len(r), V.Depths()) == Nil{} : Nats()}, +firsts: V.T(D.are.these(r, R.First(), V.Depths())),
  +same: V.T(R.are.same(r, rs)), +runs: V.T(Runs(rs, R.Deep(ss, es))), +num: R.Numbers(gl, At(ss)), +pairs: D.Pairs(gl, es), +small: D.Smalls(es), +g: R.Good(R.Cat(r, ss), ps), +gh: G.Grown(ps, hs),
  f: Given(r, rs, ss, gl, ps, hs, All(rs, ss, gl, hs), R.Deep(ss, es)) -> Left(rs, gl, es, hs, All(rs, ss, gl, hs), R.Deep(ss, es))) -> {Nt.Program.is_valid(Rup.Source.program(~memory, Rup.Source{rs, R.Cat(ss, gl), hs}), R.Deep(ss, es)) == True{} : Bool}:
  match g:
    case Tuple{+n, +h}:
      +has = {names(r, rs, ss, gl, ps, hs, l, same, num, n, gh) : Has(r, rs, ss, gl, ps, hs)}
      +known = {known.of(rs, ss, gl, hs, R.Deep(ss, es), runs) : Known(rs, All(rs, ss, gl, hs), R.Deep(ss, es))}
      core.end(~memory, r, rs, ss, gl, es, ps, hs, l, past, num, pairs, small, n, (n, h), has, known, f(given(r, rs, ss, gl, es, ps, hs, firsts, (n, h), has, known)))
