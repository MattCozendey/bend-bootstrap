# Drive, tests: a value that K held
# =================================
#
# Dr.Tab.holds finds a value among those that the naive code at hand started with, or among the
# fields of one of them. K held the words of its start, and a field has no more words than its
# constructor.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../Code/impl.bend as Cd
import ../../Code/proofs/view.bend as Cv
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as Nk
import ../../../Shared/proofs/lin.bend as Li
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_nat.bend as W
import ./tab_tpl.bend as Tp
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_st.bend as St
import ./code_sym.bend as Sy
import ./call_words.bend as Wo
import ./call_does.bend as Do
import ./test_fields.bend as Fs
import ./test_ent.bend as En

# Words of lists
# --------------

# the words of the values of a list
def sum(xs: Cd.Val) -> Nat:
  match xs:
    case Cd.Val.con{a, b}:
      Nat.add(Wo.one(a), sum(b))
    case _:
      0n

def sum.append.con(+u: Unit, +a: Cd.Val, +b: Cd.Val,
  ih: @+ws: Cd.Val -> {sum(Cd.Val.append(b, ws)) == Nat.add(sum(b), sum(ws)) : Nat}, +ws: Cd.Val) ->
  {sum(Cd.Val.append(Cd.Val.con{a, b}, ws)) == Nat.add(sum(Cd.Val.con{a, b}), sum(ws)) : Nat}:
  (%Equal.sym(Nat, sum(Cd.Val.append(b, ws)), Nat.add(sum(b), sum(ws)), ih(ws)) : {Nat.add(Wo.one(a), _) == Nat.add(Nat.add(Wo.one(a), sum(b)), sum(ws)) : Nat};
   Equal.sym(Nat, Nat.add(Nat.add(Wo.one(a), sum(b)), sum(ws)), Nat.add(Wo.one(a), Nat.add(sum(b), sum(ws))), Kt.add.assoc(Wo.one(a), sum(b), sum(ws))))

def sum.append(us: Cd.Val, +ws: Cd.Val) -> {sum(Cd.Val.append(us, ws)) == Nat.add(sum(us), sum(ws)) : Nat}:
  Cv.val.con.rec(~Unit, ~Type,
    ~(_ => us => @+ws: Cd.Val -> {sum(Cd.Val.append(us, ws)) == Nat.add(sum(us), sum(ws)) : Nat}),
    ~(_ => _ => @+ws: Cd.Val -> {sum(ws) == sum(ws) : Nat}),
    ~(_ => _ => result => result),
    ~(+_ => +_ => +ws => {==}),
    ~sum.append.con,
    ~(+_ => {==}), Unit{}, us)(ws)


def entry.le(a: Cd.Val, +s: Nat, +w: Nat, h: Ki.Le(s, w)) -> Ki.Le(Nat.add(Wo.one(a), s), Sp.Entry.words(a, Wo.one(a), w)):
  match a:
    case Cd.Val.nil{}:
      h
    case Cd.Val.tup{+q, +x, +y}:
      +n = Wo.one(Cd.Val.tup{q, x, y})
      Ki.le.up(Nat.add(n, s), Nat.add(n, w), Ki.le.plus(n, n, s, w, Ki.le.refl(n), h))
    case Cd.Val.lab{_}:
      Ki.le.up(s, w, h)
    case Cd.Val.rfl{}:
      Ki.le.up(s, w, h)
    case Cd.Val.opq{}:
      Ki.le.up(s, w, h)
    case Cd.Val.fun{+d, +f, +vs}:
      +n = Wo.one(Cd.Val.fun{d, f, vs})
      Ki.le.up(Nat.add(n, s), Nat.add(n, w), Ki.le.plus(n, n, s, w, Ki.le.refl(n), h))
    case Cd.Val.exp{+f, +vs}:
      +n = Wo.one(Cd.Val.exp{f, vs})
      Ki.le.up(Nat.add(n, s), Nat.add(n, w), Ki.le.plus(n, n, s, w, Ki.le.refl(n), h))
    case Cd.Val.pap{+k, +d, +vs}:
      +n = Wo.one(Cd.Val.pap{k, d, vs})
      Ki.le.up(Nat.add(n, s), Nat.add(n, w), Ki.le.plus(n, n, s, w, Ki.le.refl(n), h))
    case Cd.Val.con{+x, +y}:
      +n = Wo.one(Cd.Val.con{x, y})
      Ki.le.up(Nat.add(n, s), Nat.add(n, w), Ki.le.plus(n, n, s, w, Ki.le.refl(n), h))

# a list has at least the words of its values
def sum.all(xs: Cd.Val) -> Ki.Le(sum(xs), Wo.all(xs)):
  match xs:
    case Cd.Val.con{+a, +b}:
      entry.le(a, sum(b), Wo.all(b), sum.all(b))
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.tup{+q, +x, +y}:
      Li.le.zero(Wo.all(Cd.Val.tup{q, x, y}))
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{+d, +f, +vs}:
      Li.le.zero(Wo.all(Cd.Val.fun{d, f, vs}))
    case Cd.Val.exp{+f, +vs}:
      Li.le.zero(Wo.all(Cd.Val.exp{f, vs}))
    case Cd.Val.pap{+k, +d, +vs}:
      Li.le.zero(Wo.all(Cd.Val.pap{k, d, vs}))

def con.le(+a: Cd.Val, +b: Cd.Val) -> Ki.Le(Nat.add(Wo.one(a), Wo.one(b)), Wo.one(Cd.Val.con{a, b})):
  %Equal.sym(Nat, Wo.one(Cd.Val.con{a, b}), Nat.add(Wo.one(a), Wo.in(b)), Wo.one.con(a, b)) : Ki.Le(Nat.add(Wo.one(a), Wo.one(b)), _)
  Ki.le.plus(Wo.one(a), Wo.one(a), Wo.one(b), Wo.in(b), Ki.le.refl(Wo.one(a)), Wo.one.in(b))

# Fields
# ------

def end.le(ok: Bool, +ws: Cd.Val, +w: Nat, h: R.Is(Cd.Val.fields.end(ok), ws)) -> Ki.Le(sum(ws), w):
  match ok:
    case True{}:
      Sy.is.use(Cd.Val.nil{}, z => Ki.Le(sum(z), w), ws, h, Li.le.zero(w))
    case False{}:
      Sy.no.use(Ki.Le(sum(ws), w), ws, h)

def field.le(dead: Bool, m: Maybe<&2, Cd.Val>, +a: Cd.Val, +ws: Cd.Val, +w: Nat, h: R.Is(Cd.Val.fields.con(dead, a, m), ws), f: @+vs: Cd.Val -> R.Is(m, vs) -> Ki.Le(sum(vs), w)) -> Ki.Le(sum(ws), 2n+Nat.add(Wo.one(a), w)):
  match dead m:
    case False{} Some{+vs}:
      Sy.is.use(Cd.Val.con{a, vs}, z => Ki.Le(sum(z), 2n+Nat.add(Wo.one(a), w)), ws, h,
        Ki.le.up(Nat.add(Wo.one(a), sum(vs)), 1n+Nat.add(Wo.one(a), w), Ki.le.up(Nat.add(Wo.one(a), sum(vs)), Nat.add(Wo.one(a), w), Ki.le.plus(Wo.one(a), Wo.one(a), sum(vs), w, Ki.le.refl(Wo.one(a)), f(vs, {==})))))
    case False{} None{}:
      Sy.no.use(Ki.Le(sum(ws), 2n+Nat.add(Wo.one(a), w)), ws, h)
    case True{} Some{_}:
      Sy.no.use(Ki.Le(sum(ws), 2n+Nat.add(Wo.one(a), w)), ws, h)
    case True{} None{}:
      Sy.no.use(Ki.Le(sum(ws), 2n+Nat.add(Wo.one(a), w)), ws, h)

# ws: the first n fields of t
def fields.le(n: Nat, t: Cd.Val, +ws: Cd.Val, h: R.Is(Cd.Val.fields(n, t), ws)) -> Ki.Le(sum(ws), Wo.one(t)):
  match n t:
    case 0n +v0:
      end.le(Cd.Val.is_unit(v0), ws, Wo.one(v0), h)
    case 1n+(+p) Cd.Val.tup{+q, +a, +b}:
      field.le(Cd.Quan.is_dead(q), Cd.Val.fields(p, b), a, ws, Wo.one(b), h, +vs => e => fields.le(p, b, vs, e))
    case 1n+_ Cd.Val.nil{}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.nil{})), ws, h)
    case 1n+_ Cd.Val.lab{+k}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.lab{k})), ws, h)
    case 1n+_ Cd.Val.rfl{}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.rfl{})), ws, h)
    case 1n+_ Cd.Val.opq{}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.opq{})), ws, h)
    case 1n+_ Cd.Val.fun{+d, +f, +vs}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.fun{d, f, vs})), ws, h)
    case 1n+_ Cd.Val.exp{+f, +vs}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.exp{f, vs})), ws, h)
    case 1n+_ Cd.Val.pap{+k, +d, +vs}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.pap{k, d, vs})), ws, h)
    case 1n+_ Cd.Val.con{+x, +y}:
      Sy.no.use(Ki.Le(sum(ws), Wo.one(Cd.Val.con{x, y})), ws, h)

def view.le(+v: Cd.Val, -k: List<&2, Word(8n)>, +n: Nat, +ws: Cd.Val, h: R.View(v, k, n, ws)) -> Ki.Le(sum(ws), Wo.one(v)):
  (+t, (e, g)) = h
  Fs.view.use(v, k, t, z => Ki.Le(sum(ws), Wo.one(z)), e, q => d => Ki.le.up(sum(ws), 1n+Wo.one(t), Ki.le.up(sum(ws), Wo.one(t), fields.le(n, t, ws, g))))

# the fields of the name whose entry is e and whose value is v
def Kids(e: Dr.Ent, -x: R.Cx, -r: D.Rho(), -v: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, ws => R.P2(R.Is(D.Syms.den(R.Cx.defs(x), r, Dr.Ent.fields(e)), ws), Ki.Le(sum(ws), Wo.one(v)))>

def kids.none(+v: Cd.Val, -x: R.Cx, -r: D.Rho()) -> Sigma<&2, &2, Cd.Val, ws => R.P2(R.Is(D.Syms.den(R.Cx.defs(x), r, Nil{}), ws), Ki.Le(sum(ws), Wo.one(v)))>:
  (Cd.Val.nil{}, ({==}, Li.le.zero(Wo.one(v))))

def kids.node(nd: Dr.Node, -at: Maybe<&2, Fl.Atom>, -so: Dr.Sort, -up: Maybe<&2, Nat>, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, h: R.Known(nd, R.Cx.env(x), env, r, v)) -> Kids(Dr.Ent{at, nd, so, up}, x, r, v):
  match nd:
    case Dr.Node.view{+k, +as}:
      (+ws, (d, w)) = h
      (ws, (d, view.le(v, k, List.length(&2, Dr.Sym, as), ws, w)))
    case Dr.Node.any{}:
      kids.none(v, x, r)
    case Dr.Node.tup{_, _, _}:
      kids.none(v, x, r)
    case Dr.Node.row{_}:
      kids.none(v, x, r)
    case Dr.Node.ctor{_, _}:
      kids.none(v, x, r)
    case Dr.Node.norm{_}:
      kids.none(v, x, r)
    case Dr.Node.two{_, _, _}:
      kids.none(v, x, r)
    case Dr.Node.fun{_, _, _}:
      kids.none(v, x, r)
    case Dr.Node.pap{_, _, _}:
      kids.none(v, x, r)
    case Dr.Node.exp{_, _}:
      kids.none(v, x, r)
    case Dr.Node.part{_, _, _}:
      kids.none(v, x, r)
    case Dr.Node.rest{_, _}:
      kids.none(v, x, r)
    case Dr.Node.tail{_, _, _}:
      kids.none(v, x, r)
    case Dr.Node.open{_}:
      kids.none(v, x, r)
    case Dr.Node.prim{_, _, _}:
      kids.none(v, x, r)
    case Dr.Node.pick{_, _, _, _, _}:
      kids.none(v, x, r)

def kids.ok(e: Dr.Ent, +x: R.Cx, -j: Nat, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, h: R.EntOk(e, x, j, env, r, v)) -> Kids(e, x, r, v):
  match e:
    case Dr.Ent{+at, +nd, +so, +up}:
      kids.node(nd, at, so, up, x, env, r, v, En.ent.known(Dr.Ent{at, nd, so, up}, x, j, env, r, v, h))

# What Tab.holds finds
# --------------------

# the name j, whose value is u, then the list of the values us. more: what the rest of the
# search says
def name.le(hit: Bool, +t: Dr.Tab, +i: Nat, +j: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, +q: R.Is(D.Rho.at(r, i), v), +u: Cd.Val, +us: Cd.Val, +a: R.Is(D.Rho.at(r, j), u), eh: {Nat.is_eq(i, j) == hit : Bool}, -next: Bool, e: R.True(Dr.Bool.any(hit, w => next)),
  more: @+ws: Cd.Val -> R.True(next) -> R.Is(D.Syms.den(R.Cx.defs(x), r, Dr.Ent.fields(Dr.Tab.at(t, j))), ws) -> Ki.Le(Wo.one(v), sum(Cd.Val.append(us, ws)))) -> Ki.Le(Wo.one(v), Nat.add(Wo.one(u), sum(us))):
  match hit:
    case True{}:
      %Ki.some.one(Cd.Val, D.Rho.at(r, j), v, u, (%Tp.nat.eq(i, j, eh) : R.Is(D.Rho.at(r, _), v); q), a) : Ki.Le(Wo.one(v), Nat.add(Wo.one(_), sum(us)))
      Li.le.add(Wo.one(v), sum(us))
    case False{}:
      Ki.sig.use(Cd.Val, ws => R.P2(R.Is(D.Syms.den(R.Cx.defs(x), r, Dr.Ent.fields(Dr.Tab.at(t, j))), ws), Ki.Le(sum(ws), Wo.one(u))), Ki.Le(Wo.one(v), Nat.add(Wo.one(u), sum(us))), kids.ok(Dr.Tab.at(t, j), x, j, env, r, u, T.tab.at(t, x, env, r, h, j, u, a)),
        ws => k => Ki.p2.use(R.Is(D.Syms.den(R.Cx.defs(x), r, Dr.Ent.fields(Dr.Tab.at(t, j))), ws), Ki.Le(sum(ws), Wo.one(u)), Ki.Le(Wo.one(v), Nat.add(Wo.one(u), sum(us))), k,
          d => l => Li.lin([Wo.one(v), sum(us), sum(ws), Wo.one(u)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, {==},
            ((%sum.append(us, ws) : Ki.Le(Wo.one(v), _); more(ws, e, d)), (l, {==})))))

# the value v of the name i is one of the values xs of ss, or a field of one
def holds.le(n: Nat, +t: Dr.Tab, ss: List<&2, Dr.Sym>, +i: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, +q: R.Is(D.Rho.at(r, i), v), +xs: Cd.Val, +e: R.True(Dr.Tab.holds(n, t, ss, i)), d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), xs)) ->
  Ki.Le(Wo.one(v), sum(xs)):
  match n ss:
    case 0n _:
      Nk.ff(Ki.Le(Wo.one(v), sum(xs)), e)
    case 1n+_ Nil{}:
      Nk.ff(Ki.Le(Wo.one(v), sum(xs)), e)
    case 1n+(+p) Con{Dr.Sym.nam{+j}, +rest}:
      Sy.con.use(D.Rho.at(r, j), D.Syms.den(R.Cx.defs(x), r, rest), z => Ki.Le(Wo.one(v), sum(z)), xs, d,
        +u => +us => a => +b => name.le(Nat.is_eq(i, j), t, i, j, x, env, r, h, v, q, u, us, a, {==}, Dr.Tab.holds(p, t, Dr.Syms.append(rest, Dr.Ent.fields(Dr.Tab.at(t, j))), i), e,
          +ws => e2 => d2 => holds.le(p, t, Dr.Syms.append(rest, Dr.Ent.fields(Dr.Tab.at(t, j))), i, x, env, r, h, v, q, Cd.Val.append(us, ws), e2, Sy.syms.append(rest, Dr.Ent.fields(Dr.Tab.at(t, j)), R.Cx.defs(x), r, us, ws, b, d2))))
    case 1n+(+p) Con{Dr.Sym.con{+a, +b}, +rest}:
      Sy.con.use(Cd.Atom.vals.con(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b)), D.Syms.den(R.Cx.defs(x), r, rest), z => Ki.Le(Wo.one(v), sum(z)), xs, d,
        +u => +us => du => +ds => Sy.con.use(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => Ki.Le(Wo.one(v), Nat.add(Wo.one(z), sum(us))), u, du,
          +ua => +ub => +da => +db => Li.lin([Wo.one(v), Wo.one(ua), Wo.one(ub), sum(us), Wo.one(Cd.Val.con{ua, ub})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{4n}}],
            Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}, {==},
            (holds.le(p, t, Con{a, Con{b, rest}}, i, x, env, r, h, v, q, Cd.Val.con{ua, Cd.Val.con{ub, us}}, e,
              Sy.con.mk(D.Sym.den(R.Cx.defs(x), r, a), D.Syms.den(R.Cx.defs(x), r, Con{b, rest}), ua, Cd.Val.con{ub, us}, da, Sy.con.mk(D.Sym.den(R.Cx.defs(x), r, b), D.Syms.den(R.Cx.defs(x), r, rest), ub, us, db, ds))), (con.le(ua, ub), {==})))))
    case 1n+(+p) Con{Dr.Sym.imm{+w}, +rest}:
      Sy.con.use(D.Imm.den(R.Cx.defs(x), w), D.Syms.den(R.Cx.defs(x), r, rest), z => Ki.Le(Wo.one(v), sum(z)), xs, d,
        +u => +us => _ => b => Ki.le.trans(Wo.one(v), sum(us), Nat.add(Wo.one(u), sum(us)), holds.le(p, t, rest, i, x, env, r, h, v, q, us, e, b), Ki.le.after(Wo.one(u), sum(us))))

# What the naive code started with
# --------------------------------

# the start e0 of the naive code at hand holds the value v of the name i
def kept.big(+fuel: Nat, +e0: List<&2, Dr.Sym>, +t: Dr.Tab, +i: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, -fs: List<&2, Dr.Fr>, h: R.TabOk(t, x, env, r), +v: Cd.Val, q: R.Is(D.Rho.at(r, i), v), k: R.Kept(Some{e0}, fs, x, r, n), e: R.True(Dr.Tab.holds(fuel, t, e0, i))) -> Do.Big(v, x):
  (+xs, k1) = k
  (+gs, k2) = k1
  (d, k3) = k2
  (_, w) = k3
  +all = Nat.add(Wo.all(xs), Sp.Frames.words(gs))
  (all, ((n, Ru.held.more(x, n, 4n, 4n, all, w)),
    Ki.le.trans(Wo.one(v), sum(xs), all, holds.le(fuel, t, e0, i, x, env, r, h, v, q, xs, e, d), Ki.le.trans(sum(xs), Wo.all(xs), all, sum.all(xs), Li.le.add(Wo.all(xs), Sp.Frames.words(gs))))))

def holds.big(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, o: Dr.Mode, +i: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n), +v: Cd.Val, +q: R.Is(D.Rho.at(r, i), v),
  k: R.True(Dr.St.holds(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, i))) -> R.P2(R.True(R.Cx.plain(x)), Do.Big(v, x)):
  match o:
    case Dr.Mode{+tk, +sh, +no, +sl, True{}, +go, Some{+e0}}:
      St.ok.use(Dr.Run.code{c, e}, fs, t, Dr.Mode{tk, sh, no, sl, True{}, go, Some{e0}}, x, env, r, n, R.P2(R.True(R.Cx.plain(x)), Do.Big(v, x)), h,
        tb => _ => _ => m => _ => p => (Equal.sym(Bool, True{}, R.Cx.plain(x), p), kept.big(Cfg.limit(~Dr.Hold.limit(limits)), e0, t, i, x, env, r, n, fs, tb, v, q, m, k)))
    case Dr.Mode{_, _, _, _, True{}, _, None{}}:
      Nk.ff(R.P2(R.True(R.Cx.plain(x)), Do.Big(v, x)), k)
    case Dr.Mode{_, _, _, _, False{}, _, _}:
      Nk.ff(R.P2(R.True(R.Cx.plain(x)), Do.Big(v, x)), k)
