# Drive, tests: a value that K held
# =================================
#
# Dr.Tab.holds finds a value among those that the naive code at hand started with, or among the
# fields of one of them. K held the words of its start, and a field has no more words than its
# constructor.

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_st.bend as St
import ./code_sym.bend as Sy
import ./call_words.bend as Wo
import ./call_does.bend as Do
import ./test_fields.bend as Fs
import ./test_ent.bend as En
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/shared.bend as Sd
import ./terms.bend as Te

# Words of lists
# --------------

# the words of the values of a list
def sum(xs: Cd.Val) -> Nat:
  match xs:
    case Cd.Val.con{a, b}:
      Nat.add(Wo.one(a), sum(b))
    case _:
      0n

def sum.append(us: Cd.Val, +ws: Cd.Val) -> {sum(Cd.Val.append(us, ws)) == Nat.add(sum(us), sum(ws)) : Nat}:
  match us:
    case Cd.Val.con{+a, +b}:
      -t1 = Nat.add(Nat.add(Wo.one(a), sum(b)), sum(ws))
      %Equal.sym(Nat, sum(Cd.Val.append(b, ws)), Nat.add(sum(b), sum(ws)), sum.append(b, ws)) : {Nat.add(Wo.one(a), _) == t1 : Nat}
      Equal.sym(Nat, t1, Nat.add(Wo.one(a), Nat.add(sum(b), sum(ws))), Kt.add.assoc(Wo.one(a), sum(b), sum(ws)))
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def entry.le(a: Cd.Val, +s: Nat, +w: Nat, h: Ki.Le(s, w)) -> Ki.Le(Nat.add(Wo.one(a), s), Sp.Entry.words(a, Wo.one(a), w)):
  match a:
    case Cd.Val.nil{}:
      h
    case Cd.Val.tup{+q, +x, +y}:
      +n = Wo.one(a)
      Kt.le.succ(Nat.add(n, s), Nat.add(n, w), L.le.sum(n, n, s, w, Kt.le.refl(n), h))
    case Cd.Val.lab{_}:
      Kt.le.succ(s, w, h)
    case Cd.Val.rfl{}:
      Kt.le.succ(s, w, h)
    case Cd.Val.opq{}:
      Kt.le.succ(s, w, h)
    case Cd.Val.fun{+d, +f, +vs}:
      +n = Wo.one(a)
      Kt.le.succ(Nat.add(n, s), Nat.add(n, w), L.le.sum(n, n, s, w, Kt.le.refl(n), h))
    case Cd.Val.exp{+f, +vs}:
      +n = Wo.one(a)
      Kt.le.succ(Nat.add(n, s), Nat.add(n, w), L.le.sum(n, n, s, w, Kt.le.refl(n), h))
    case Cd.Val.pap{+k, +d, +vs}:
      +n = Wo.one(a)
      Kt.le.succ(Nat.add(n, s), Nat.add(n, w), L.le.sum(n, n, s, w, Kt.le.refl(n), h))
    case Cd.Val.con{+x, +y}:
      +n = Wo.one(a)
      Kt.le.succ(Nat.add(n, s), Nat.add(n, w), L.le.sum(n, n, s, w, Kt.le.refl(n), h))

# a list has at least the words of its values
def sum.all(xs: Cd.Val) -> Ki.Le(sum(xs), Wo.all(xs)):
  match xs:
    case Cd.Val.con{+a, +b}:
      entry.le(a, sum(b), Wo.all(b), sum.all(b))
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.tup{+q, +x, +y}:
      Kt.le.of_zero(Wo.all(xs))
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{+d, +f, +vs}:
      Kt.le.of_zero(Wo.all(xs))
    case Cd.Val.exp{+f, +vs}:
      Kt.le.of_zero(Wo.all(xs))
    case Cd.Val.pap{+k, +d, +vs}:
      Kt.le.of_zero(Wo.all(xs))

def field.le(dead: Bool, m: Maybe<&2, Cd.Val>, +a: Cd.Val, +ws: Cd.Val, +w: Nat, h: R.Is(Cd.Val.fields.con(dead, a, m), ws), f: @+vs: Cd.Val -> R.Is(m, vs) -> Ki.Le(sum(vs), w)) -> Ki.Le(sum(ws), 2n+Nat.add(Wo.one(a), w)):
  match dead m:
    case False{} Some{+vs}:
      Sy.is.use(Cd.Val.con{a, vs}, z => Ki.Le(sum(z), 2n+Nat.add(Wo.one(a), w)), ws, h,
        Kt.le.succ(Nat.add(Wo.one(a), sum(vs)), 1n+Nat.add(Wo.one(a), w), Kt.le.succ(Nat.add(Wo.one(a), sum(vs)), Nat.add(Wo.one(a), w), L.le.sum(Wo.one(a), Wo.one(a), sum(vs), w, Kt.le.refl(Wo.one(a)), f(vs, {==})))))
    case _ None{}:
      Sy.no.use(Ki.Le(sum(ws), 2n+Nat.add(Wo.one(a), w)), ws, h)
    case True{} Some{_}:
      Sy.no.use(Ki.Le(sum(ws), 2n+Nat.add(Wo.one(a), w)), ws, h)
# ws: the first n fields of t
def fields.le(n: Nat, t: Cd.Val, +ws: Cd.Val, h: R.Is(Cd.Val.fields(n, t), ws)) -> Ki.Le(sum(ws), Wo.one(t)):
  match n t:
    case 0n +v0:
      By.bool(Cd.Val.is_unit(v0), ok => @h2: R.Is(Cd.Val.fields.end(ok), ws) -> Ki.Le(sum(ws), Wo.one(v0)), h2 => Sy.is.use(Cd.Val.nil{}, z => Ki.Le(sum(z), Wo.one(v0)), ws, h2, Kt.le.of_zero(Wo.one(v0))), h2 => Sy.no.use(Ki.Le(sum(ws), Wo.one(v0)), ws, h2))(h)
    case 1n+(+p) Cd.Val.tup{+q, +a, +b}:
      field.le(Cd.Quan.is_dead(q), Cd.Val.fields(p, b), a, ws, Wo.one(b), h, vs => e => fields.le(p, b, vs, e))
    case 1n+_ Cd.Val.nil{}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(t)), ws, h)
    case 1n+_ Cd.Val.lab{+k}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(t)), ws, h)
    case 1n+_ Cd.Val.rfl{}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(t)), ws, h)
    case 1n+_ Cd.Val.opq{}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(t)), ws, h)
    case 1n+_ Cd.Val.fun{+d, +f, +vs}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.fun{d, f, vs})), ws, h)
    case 1n+_ Cd.Val.exp{+f, +vs}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.exp{f, vs})), ws, h)
    case 1n+_ Cd.Val.pap{+k, +d, +vs}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.pap{k, d, vs})), ws, h)
    case 1n+_ Cd.Val.con{+x, +y}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(t)), ws, h)

# the fields of the name whose entry is e and whose value is v
def Kids(e: Dr.Ent, -x: R.Cx, -r: D.Rho(), -v: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, ws => Kt.P2(R.Is(D.Syms.den(R.Cx.defs(x), r, Dr.Ent.fields(e)), ws), Ki.Le(sum(ws), Wo.one(v)))>

def kids.none(+v: Cd.Val, -x: R.Cx, -r: D.Rho()) -> Sigma<&2, &2, Cd.Val, ws => Kt.P2(R.Is(D.Syms.den(R.Cx.defs(x), r, Nil{}), ws), Ki.Le(sum(ws), Wo.one(v)))>:
  (Cd.Val.nil{}, ({==}, Kt.le.of_zero(Wo.one(v))))

# the value v of the name i is one of the values xs of ss, or a field of one
def holds.le(n: Nat, +t: Dr.Tab, ss: List<&2, Dr.Sym>, +i: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, +q: R.Is(D.Rho.at(r, i), v), +xs: Cd.Val, +e: Kt.Yes(Dr.Tab.holds(n, t, ss, i)), d: R.is.defs2(x, r, ss, xs)) ->
  Ki.Le(Wo.one(v), sum(xs)):
  match n ss:
    case 0n _:
      Kt.ff(Ki.Le(Wo.one(v), sum(xs)), e)
    case 1n+_ Nil{}:
      Kt.ff(Ki.Le(Wo.one(v), sum(xs)), e)
    case 1n+(+p) Con{Dr.Sym.nam{+j}, +rest}:
      +t1 = Dr.Ent.fields(Dr.Tab.at(t, j))
      Sy.con.use(D.Rho.at(r, j), R.den.defs(x, r, rest), z => Ki.Le(Wo.one(v), sum(z)), xs, d,
        +u => +us => a => b => (-t3 = Ki.Le(Wo.one(v), Nat.add(Wo.one(u), sum(us))); By.bool.of(Nat.is_eq(i, j), hit => @e3: Kt.Yes(Sd.Bool.or_else(hit, w => Dr.Tab.holds(p, t, Dr.Syms.append(rest, t1), i))) -> t3, eh => e3 => (%Kt.some.one(Cd.Val, D.Rho.at(r, j), v, u, (%Kt.eq.nat(i, j, eh) : R.Is(D.Rho.at(r, _), v); q), a) : Ki.Le(Wo.one(v), Nat.add(Wo.one(_), sum(us))); Kt.le.add(Wo.one(v), sum(us))), eh => e3 => Ki.sig.use(Cd.Val, ws2 => Kt.P2(R.Is(D.Syms.den(R.Cx.defs(x), r, t1), ws2), Ki.Le(sum(ws2), Wo.one(u))), t3, {\{Dr.Ent: +at => +nd => +so => +up => h4 => {\{Dr.Node.view: +k2 => +as => \{Tuple: +ws => \{Tuple: d4 => w2 => (ws, (d4, {\{Tuple: +t2 => \{Tuple: e2 => g => Fs.view.use(u, k2, t2, z2 => Ki.Le(sum(ws), Wo.one(z2)), e2, q2 => d2 => Kt.le.succ(sum(ws), 1n+Wo.one(t2), Kt.le.succ(sum(ws), Wo.one(t2), fields.le(List.length(&2, Dr.Sym, as), t2, ws, g)))); \{}}; \{}} : @h2: R.View(u, k2, List.length(&2, Dr.Sym, as), ws) -> Ki.Le(sum(ws), Wo.one(u))}(w2))); \{}}; \{}}; \{Dr.Node.any: h3 => kids.none(u, x, r); \{Dr.Node.tup: _ => _ => _ => h3 => kids.none(u, x, r); \{Dr.Node.row: _ => h3 => kids.none(u, x, r); \{Dr.Node.ctor: _ => _ => h3 => kids.none(u, x, r); \{Dr.Node.norm: _ => h3 => kids.none(u, x, r); \{Dr.Node.two: _ => _ => _ => h3 => kids.none(u, x, r); \{Dr.Node.fun: _ => _ => _ => h3 => kids.none(u, x, r); \{Dr.Node.pap: _ => _ => _ => h3 => kids.none(u, x, r); \{Dr.Node.exp: _ => _ => h3 => kids.none(u, x, r); \{Dr.Node.part: _ => _ => _ => h3 => kids.none(u, x, r); \{Dr.Node.rest: _ => _ => h3 => kids.none(u, x, r); \{Dr.Node.tail: _ => _ => _ => h3 => kids.none(u, x, r); \{Dr.Node.open: _ => h3 => kids.none(u, x, r); \{Dr.Node.prim: _ => _ => _ => h3 => kids.none(u, x, r); \{Dr.Node.pick: _ => _ => _ => _ => _ => h3 => kids.none(u, x, r); \{}}}}}}}}}}}}}}}}} : @nd2: Dr.Node -> @h3: R.Known(nd2, R.Cx.env(x), env, r, u) -> Kids(Dr.Ent{at, nd2, so, up}, x, r, u)}(nd, En.ent.known(Dr.Ent{at, nd, so, up}, x, j, env, r, u, h4)); \{}} : @e4: Dr.Ent -> @h4: R.EntOk(e4, x, j, env, r, u) -> Kids(e4, x, r, u)}(Dr.Tab.at(t, j), T.tab.at(t, x, env, r, h, j, u, a)), ws2 => k => Kt.both(R.Is(D.Syms.den(R.Cx.defs(x), r, t1), ws2), Ki.Le(sum(ws2), Wo.one(u)), t3, k, d3 => l => L.le([Wo.one(v), sum(us), sum(ws2), Wo.one(u)], [L.f.V2(), L.F{L.V{2n}, L.V{3n}}], L.V{0n}, L.P{L.V{3n}, L.V{1n}}, ((%sum.append(us, ws2) : Ki.Le(Wo.one(v), _); holds.le(p, t, Dr.Syms.append(rest, t1), i, x, env, r, h, v, q, Cd.Val.append(us, ws2), e3, Sy.syms.append(rest, t1, R.Cx.defs(x), r, us, ws2, b, d3))), (l, {==}))))))(e)))
    case 1n+(+p) Con{Dr.Sym.con{+a, +b}, +rest}:
      +t5 = D.Sym.den(R.Cx.defs(x), r, b)
      +t4 = D.Sym.den(R.Cx.defs(x), r, a)
      Sy.con.use(Cd.Atom.vals.con(t4, t5), R.den.defs(x, r, rest), z => Ki.Le(Wo.one(v), sum(z)), xs, d,
        u => +us => du => ds => Sy.con.use(t4, t5, z => Ki.Le(Wo.one(v), Nat.add(Wo.one(z), sum(us))), u, du,
          +ua => +ub => da => db => L.le([Wo.one(v), Wo.one(ua), Wo.one(ub), sum(us), Wo.one(Cd.Val.con{ua, ub})], [L.F{L.V{0n}, L.p.V3()}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{4n}}], L.V{0n}, L.P{L.V{4n}, L.V{3n}}, (holds.le(p, t, Con{a, Con{b, rest}}, i, x, env, r, h, v, q, Cd.Val.con{ua, Cd.Val.con{ub, us}}, e,
              Sy.con.mk(t4, D.Syms.den(R.Cx.defs(x), r, Con{b, rest}), ua, Cd.Val.con{ub, us}, da, Sy.con.mk(t5, R.den.defs(x, r, rest), ub, us, db, ds))), ((%Equal.sym(Nat, Wo.one(Cd.Val.con{ua, ub}), Nat.add(Wo.one(ua), Wo.in(ub)), Wo.one.con(ua, ub)) : Ki.Le(Nat.add(Wo.one(ua), Wo.one(ub)), _); L.le.sum(Wo.one(ua), Wo.one(ua), Wo.one(ub), Wo.in(ub), Kt.le.refl(Wo.one(ua)), Wo.one.in(ub))), {==})))))
    case 1n+(+p) Con{Dr.Sym.imm{+w}, +rest}:
      Sy.con.use(D.Imm.den(R.Cx.defs(x), w), R.den.defs(x, r, rest), z => Ki.Le(Wo.one(v), sum(z)), xs, d,
        +u => +us => _ => b => Kt.le.trans(Wo.one(v), sum(us), Nat.add(Wo.one(u), sum(us)), holds.le(p, t, rest, i, x, env, r, h, v, q, us, e, b), L.le.up(Wo.one(u), sum(us))))

def holds.big(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, o: Dr.Mode, +i: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n), +v: Cd.Val, +q: R.Is(D.Rho.at(r, i), v),
  k: Kt.Yes(Dr.St.holds(Te.st.code(c, e, fs, t, o), i))) -> Kt.P2(Kt.Yes(R.Cx.plain(x)), Do.Big(v, x)):
  match o:
    case Dr.Mode{+tk, +sh, +no, +sl, True{}, +go, Some{+e0}}:
      St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, Kt.P2(Kt.Yes(R.Cx.plain(x)), Do.Big(v, x)), h,
        tb => _ => _ => m => _ => p => (Equal.sym(Bool, True{}, R.Cx.plain(x), p), {\{Tuple: +xs => \{Tuple: +gs => \{Tuple: d => \{Tuple: _ => w => (+all = Nat.add(Wo.all(xs), Sp.Frames.words(gs)); (all, ((n, Ru.held.more(x, n, 4n, 4n, all, w)), Kt.le.trans(Wo.one(v), sum(xs), all, holds.le(48n, t, e0, i, x, env, r, tb, v, q, xs, k, d), Kt.le.trans(sum(xs), Wo.all(xs), all, sum.all(xs), Kt.le.add(Wo.all(xs), Sp.Frames.words(gs))))))); \{}}; \{}}; \{}}; \{}} : @k4: R.Kept(Some{e0}, fs, x, r, n) -> Do.Big(v, x)}(m)))
    case Dr.Mode{_, _, _, _, True{}, _, None{}}:
      Kt.ff(Kt.P2(Kt.Yes(R.Cx.plain(x)), Do.Big(v, x)), k)
    case Dr.Mode{_, _, _, _, False{}, _, _}:
      Kt.ff(Kt.P2(Kt.Yes(R.Cx.plain(x)), Do.Big(v, x)), k)
