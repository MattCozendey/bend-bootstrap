# flat: side.has and start.has, each template of a side has its block
# ===================================================================
#
# The list of the templates of a side is an environment that has them, since their names
# differ. So each site has its block there, with this template (run_places.bend: Each).

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Drive/impl.bend as Dr
import ../../Runtime/impl.bend as Rt
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/run_find.bend as Fi
import ../../Drive/proofs/run_lists.bend as Li
import ../../Drive/proofs/run_plain.bend as Px
import ../../Drive/proofs/made_names.bend as Mn
import ../../Drive/proofs/name_eq.bend as En
import ../../Drive/proofs/tab_kit.bend as B
import ../impl.bend as Fa
import ./plain.bend as Pl
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_spec.bend as Pr
import ./run_code.bend as C
import ./run_sites.bend as St
import ./run_flags.bend as Pf
import ./run_places.bend as P
import ../../Build/proofs/whole.bend as Bw

# A block that has the template of its site
# -----------------------------------------

def There(-bs: List<&2, Fl.Block>, -f: Nt.Fn, -t: Dr.Tpl) -> Data:
  Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(bs, f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}>

def step.there(t0: Dr.Tpl, +g: Nt.Fn, -l: D.Fit, -g0: Bool, -ss: List<&2, D.Spec>, -b: Fl.Block, +c: Fl.Code, -bs: List<&2, Fl.Block>, +f: Nt.Fn, -t: Dr.Tpl, eb: {b == Dr.Tpl.block(t0, g, c) : Fl.Block},
  e: {D.Spec.find(Con{D.Spec{g, t0, l, g0}, ss}, f) == Some{t} : Maybe<&2, Dr.Tpl>}, k: @h: {D.Spec.find(ss, f) == Some{t} : Maybe<&2, Dr.Tpl>} -> There(bs, f, t)) -> There(Con{b, bs}, f, t):
  match t0:
    case Dr.Tpl{+w, +b0, +tb, +s0}:
      %Equal.sym(Fl.Block, b, Dr.Tpl.block(t0, g, c), eb) : There(Con{_, bs}, f, t)
      {\{True: +e2 => h2 => k2 => (%B.some.inj(Dr.Tpl, t0, t, h2) : Sigma<&2, &2, Fl.Code, c2 => {Some{Dr.Tpl.block(t0, g, c)} == Some{Dr.Tpl.block(_, f, c2)} : Maybe<&2, Fl.Block>}>; %En.fn.eq(g, f, e2) : Sigma<&2, &2, Fl.Code, c2 => {Some{Dr.Tpl.block(t0, g, c)} == Some{Dr.Tpl.block(t0, _, c2)} : Maybe<&2, Fl.Block>}>; (c, {==})); \{False: +e2 => h2 => k2 => k2(h2); \{}}} : @hit2: Bool -> @+e2: {Nt.Fn.is_eq(g, f) == hit2 : Bool} -> @h2: {D.Spec.find.if(hit2, t0, z => D.Spec.find(ss, f)) == Some{t} : Maybe<&2, Dr.Tpl>} -> @k2: (@h2: {D.Spec.find(ss, f) == Some{t} : Maybe<&2, Dr.Tpl>} -> There(bs, f, t)) -> Sigma<&2, &2, Fl.Code, c22 => {Fl.Block.find.if(hit2, Dr.Tpl.block(t0, g, c), z => Fl.Block.find(bs, f)) == Some{Dr.Tpl.block(t, f, c22)} : Maybe<&2, Fl.Block>}>}(Nt.Fn.is_eq(g, f), {==}, e, k)

# in the list of the sites
def sites.there(ss: List<&2, Ps.Site>, bs: List<&2, Fl.Block>, +u: Nat, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, -E: D.Env, -kd: List<&2, Cd.Def>, +f: Nt.Fn, +t: Dr.Tpl, i: P.Each(ss, bs, u, h, ns, E, kd), e: {D.Spec.find(Ps.Sites.specs(ss, h, u), f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> There(bs, f, t):
  match ss bs:
    case Nil{} Nil{}:
      B.none.some(Dr.Tpl, There(ss, f, t), t, e)
    case Con{+s, +ss2} Con{+b, +bs2}:
      (i1, i2) = i
      {\{Ps.Site: +w => +q => +xs => +l => +e0 => \{Tuple: +u2 => \{Tuple: eb => _ => e3 => (+c = C.Code.plain(q, Fa.Place{h, ns}, P.Site.levels(w, xs, l), P.Site.count(w, xs), u2); +g = Nt.Home.fn(h, u); step.there(Ps.Way.tpl(w, q, xs), g, D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Way.gives(w, e0), Ps.Sites.specs(ss2, h, 1n+u), b, c, bs2, f, t, Equal.trans(Fl.Block, b, Fl.Block{g, w, P.Site.count(w, xs), c}, Dr.Tpl.block(Ps.Way.tpl(w, q, xs), g, c), eb, P.tpl.site(w, q, xs, g, c)), e3, e2 => sites.there(ss2, bs2, 1n+u, h, ns, E, kd, f, t, i2, e2))); \{}}; \{}}; \{}} : @s2: Ps.Site -> @i3: P.Site.is(s2, b, u, h, ns, E, kd) -> @e3: {D.Spec.find(Con{Ps.Site.spec(s2, Nt.Home.fn(h, u)), Ps.Sites.specs(ss2, h, 1n+u)}, f) == Some{t} : Maybe<&2, Dr.Tpl>} -> There(Con{b, bs2}, f, t)}(s, i1, e)
    case Nil{} Con{_, _}:
      Empty.absurd(There(bs, f, t), i)
    case Con{_, _} Nil{}:
      Empty.absurd(There(bs, f, t), i)

# The environment of a side
# -------------------------

# the list of the side itself
def Own.list(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +as: List<&2, Bool>, d: Cd.Def) -> List<&2, D.Spec>:
  List.append(&2, D.Spec, Ps.Side.specs(s, ns, as, d), Nil{})

def own.has(+s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +as: List<&2, Bool>, +d: Cd.Def) -> Pr.Has(Ps.Side.specs(s, ns, as, d), D.Env{Nil{}, Own.list(s, ns, as, d)}):
  +ss = Ps.Side.specs(s, ns, as, d)
  Px.side.has(s, ns, as, d, Nil{}, Own.list(s, ns, as, d), Li.all.front(ss, Nil{}, Li.up.apart(ss, Nt.Home.def{s, Cd.Def.name(d)}, Px.Side.first(s), Px.side.up(s, ns, as, d))))

# but for its first four templates
def Four(ss: List<&2, D.Spec>) -> List<&2, D.Spec>:
  match ss:
    case Con{_, Con{_, Con{_, Con{_, r}}}}:
      r
    case _:
      Nil{}

def Block.code(b: Fl.Block) -> Fl.Code:
  match b:
    case Fl.Block{_, _, _, c}:
      c

def fresh.not(ss: List<&2, D.Spec>, +g: Nt.Fn, +f: Nt.Fn, +t: Dr.Tpl, a: Li.Fresh(g, ss), e: {D.Spec.find(ss, f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> {Nt.Fn.is_eq(g, f) == False{} : Bool}:
  match ss:
    case Nil{}:
      B.none.some(Dr.Tpl, {Nt.Fn.is_eq(g, f) == False{} : Bool}, t, e)
    case Con{D.Spec{+j, +t0, _, _}, +rest}:
      (a1, a2) = a
      {\{True: e3 => h2 => k2 => (%En.fn.eq(j, f, e3) : {Nt.Fn.is_eq(g, _) == False{} : Bool}; a1); \{False: e3 => h2 => k2 => k2(h2); \{}}} : @hit2: Bool -> @e3: {Nt.Fn.is_eq(j, f) == hit2 : Bool} -> @h2: {D.Spec.find.if(hit2, t0, z => D.Spec.find(rest, f)) == Some{t} : Maybe<&2, Dr.Tpl>} -> @k2: (@h2: {D.Spec.find(rest, f) == Some{t} : Maybe<&2, Dr.Tpl>} -> {Nt.Fn.is_eq(g, f) == False{} : Bool}) -> {Nt.Fn.is_eq(g, f) == False{} : Bool}}(Nt.Fn.is_eq(j, f), {==}, e, e2 => fresh.not(rest, g, f, t, a2, e2))

# d: the code of a def of the book kd. The values have no templates in the list, and a side that the def does not have
# has none either
def side.there(s: Nt.Side, d: Cd.Def, +ns: Nm.Trie<Fc.Info>, +as: List<&2, Bool>, +kd: List<&2, Cd.Def>, +f: Nt.Fn, +t: Dr.Tpl, +df: K.Df(d, kd), +e: {D.Spec.find(Ps.Side.specs(s, ns, as, d), f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> There(Pl.Side.blocks(s, ns, as, d), f, t):
  match s d:
    case Nt.Side.call{} Cd.Def.run{+k, +c}:
      +h = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      +ls = P.Call.levels()
      +ss = Ps.Sites.specs(Ps.Code.sites(c, ls, 0n), h, 1n)
      +bs = St.Code.blocks(c, Fa.Place{h, ns}, ls, 0n, 1n)
      +b0 = {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{h, ns}, ls, 0n, 1n)} : Fl.Block}
      %Equal.sym(List<&2, Fl.Block>, Fa.Def.call(ns, as, Cd.Def.run{k, c}), Con{b0, bs}, P.call.all(k, c, ns, as, kd, df)) : There(_, f, t)
      %Equal.sym(Bool, Nt.Fn.is_eq(Nt.Fn.call(k), f), False{}, fresh.not(ss, Nt.Fn.call(k), f, t, Li.fresh.up(ss, h, 0n, 1n, {==}, Px.side.up(Nt.Side.call{}, ns, as, Cd.Def.run{k, c})), e)) : Sigma<&2, &2, Fl.Code, c2 => {Fl.Block.find.if(_, b0, z => Fl.Block.find(bs, f)) == Some{Dr.Tpl.block(t, f, c2)} : Maybe<&2, Fl.Block>}>
      +E = {D.Env{Nil{}, Own.list(Nt.Side.call{}, ns, as, Cd.Def.run{k, c})} : D.Env}
      sites.there(Ps.Code.sites(c, ls, 0n), bs, 1n, h, ns, E, kd, f, t, P.each.is(c, h, ns, E, kd, ls, 0n, 1n, False{}, P.run.fit(k, c, kd, df), own.has(Nt.Side.call{}, ns, as, Cd.Def.run{k, c})), e)
    case Nt.Side.tree{} Cd.Def.fun{+k, +x, +c}:
      +h2 = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      +o = {Fa.Place{h2, ns} : Fa.Place}
      +ls2 = P.Tree.levels()
      +ss3 = Ps.Sites.specs(Ps.Code.sites(c, ls2, 1n), h2, 4n)
      +bs2 = St.Code.blocks(c, o, ls2, 1n, 4n)
      +c0 = C.Code.plain(c, o, ls2, 1n, 4n)
      +b02 = {Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, c0} : Fl.Block}
      +E = {D.Env{Nil{}, Own.list(Nt.Side.tree{}, ns, as, Cd.Def.fun{k, x, c})} : D.Env}
      +s3 = {Con{Ps.Site.spec(Ps.Site{Fl.Way.frame{}, c, Nil{}, True{}, False{}}, Nt.Fn.def{Nt.Side.tree{}, k, 3n}), ss3} : List<&2, D.Spec>}
      +s2 = {Con{Ps.Pap.spec(k, 2n, True{}), s3} : List<&2, D.Spec>}
      +s1 = {Con{Ps.Pap.spec(k, 1n, False{}), s2} : List<&2, D.Spec>}
      %Equal.sym(List<&2, Fl.Block>, Fa.Def.tree(ns, Cd.Def.fun{k, x, c}), Con{b02, List.append(&2, Fl.Block, P.Tree.own(k), bs2)}, P.tree.all(k, x, c, ns, kd, df)) : There(_, f, t)
      step.there(Ps.Way.tpl(Fl.Way.run{}, c, ls2), Nt.Fn.tree(k), D.Fit.of{False{}, Ps.Held.sizes(ls2)}, False{}, s1, b02, c0, List.append(&2, Fl.Block, P.Tree.own(k), bs2), f, t, P.tpl.site(Fl.Way.run{}, c, ls2, Nt.Fn.tree(k), c0), e, e1 => step.there(D.Tree.fun(k, False{}), Nt.Fn.def{Nt.Side.tree{}, k, 1n}, D.Fit.of{False{}, [1n]}, False{}, s2, Fa.Block.pap(k, False{}), Block.code(Fa.Block.pap(k, False{})), Con{Fa.Block.pap(k, True{}), Con{Pr.Joined.block(k), bs2}}, f, t, {==}, e1, e2 => step.there(D.Tree.fun(k, True{}), Nt.Fn.def{Nt.Side.tree{}, k, 2n}, D.Fit.of{False{}, [1n]}, False{}, s3, Fa.Block.pap(k, True{}), Block.code(Fa.Block.pap(k, True{})), Con{Pr.Joined.block(k), bs2}, f, t, {==}, e2, e3 => step.there(Ps.Way.tpl(Fl.Way.frame{}, c, Nil{}), Nt.Fn.def{Nt.Side.tree{}, k, 3n}, D.Fit.of{True{}, Nil{}}, False{}, ss3, Pr.Joined.block(k), Block.code(Pr.Joined.block(k)), bs2, f, t, {==}, e3, e4 => sites.there(Ps.Code.sites(c, ls2, 1n), bs2, 4n, h2, ns, E, kd, f, t, P.each.is(c, h2, ns, E, kd, ls2, 1n, 4n, False{}, P.fun.fit(k, x, c, kd, df), {\{Nil: o2 => Unit{}; \{Con: \{D.Spec: _ => _ => _ => _ => \{Nil: o2 => Unit{}; \{Con: \{D.Spec: _ => _ => _ => _ => \{Nil: o2 => Unit{}; \{Con: \{D.Spec: _ => _ => _ => _ => \{Nil: o2 => Unit{}; \{Con: \{D.Spec: _ => _ => _ => _ => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => a => a; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}} : @ss2: List<&2, D.Spec> -> @o2: Pr.Has(ss2, D.Env{Nil{}, Own.list(Nt.Side.tree{}, ns, as, Cd.Def.fun{k, x, c})}) -> Pr.Has(Four(ss2), D.Env{Nil{}, Own.list(Nt.Side.tree{}, ns, as, Cd.Def.fun{k, x, c})})}(Ps.Side.specs(Nt.Side.tree{}, ns, as, Cd.Def.fun{k, x, c}), own.has(Nt.Side.tree{}, ns, as, Cd.Def.fun{k, x, c}))), e4)))))
    case Nt.Side.call{} Cd.Def.fun{+k, +x, +c}:
      B.none.some(Dr.Tpl, There(Pl.Side.blocks(s, ns, as, d), f, t), t, e)
    case Nt.Side.tree{} Cd.Def.run{+k, +c}:
      B.none.some(Dr.Tpl, There(Pl.Side.blocks(s, ns, as, d), f, t), t, e)
    case Nt.Side.value{} Cd.Def.run{+k, +c}:
      B.none.some(Dr.Tpl, There(Pl.Side.blocks(s, ns, as, d), f, t), t, e)
    case Nt.Side.value{} Cd.Def.fun{+k, +x, +c}:
      B.none.some(Dr.Tpl, There(Pl.Side.blocks(s, ns, as, d), f, t), t, e)

# a def of the book is what K finds under its name
def def.fits(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, h: Mn.Known(ds, k, d)) -> K.Df(S.Def.code(ds, d), Bw.Book.made(ds)):
  (e, (_, f)) = h
  K.def.kinds(ds, d, (%e : {Cd.Def.find(Bw.Book.made(ds), _) == Some{S.Def.code(ds, d)} : Maybe<&2, Cd.Def>}; f))

# The start
# ---------

def Start.list(+ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> List<&2, D.Spec>:
  List.append(&2, D.Spec, Ps.Start.specs(Rt.Rt.start(), ns, c), Nil{})

def start.there(+ns: Nm.Trie<Fc.Info>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +f: Nt.Fn, +t: Dr.Tpl, +r: K.Root(c, kd, K.Sh.term{}), e: {D.Spec.find(Ps.Start.specs(Rt.Rt.start(), ns, c), f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> There(Fa.Start.flat(Rt.Rt.start(), ns, c), f, t):
  +h = {Nt.Home.rt{} : Nt.Home}
  +o = {Fa.Place{h, ns} : Fa.Place}
  +ls = P.Start.levels()
  +ss = Ps.Sites.specs(Ps.Code.sites(c, ls, 1n), h, 1n+Rt.Rt.start())
  +bs = St.Code.blocks(c, o, ls, 1n, 1n+Rt.Rt.start())
  +c0 = C.Code.plain(c, o, ls, 1n, 1n+Rt.Rt.start())
  +b0 = {Fl.Block{Nt.Fn.rt{Rt.Rt.start()}, Fl.Way.run{}, 1n, c0} : Fl.Block}
  +E = {D.Env{Nil{}, Start.list(ns, c)} : D.Env}
  %Equal.sym(List<&2, Fl.Block>, Fa.Start.flat(Rt.Rt.start(), ns, c), Con{b0, bs}, P.start.all(c, Rt.Rt.start(), ns, kd, r)) : There(_, f, t)
  step.there(Ps.Way.tpl(Fl.Way.run{}, c, ls), Nt.Fn.rt{Rt.Rt.start()}, D.Fit.of{False{}, Ps.Held.sizes(ls)}, False{}, ss, b0, c0, bs, f, t, P.tpl.site(Fl.Way.run{}, c, ls, Nt.Fn.rt{Rt.Rt.start()}, c0), e,
    e1 => sites.there(Ps.Code.sites(c, ls, 1n), bs, 1n+Rt.Rt.start(), h, ns, E, kd, f, t, P.each.is(c, h, ns, E, kd, ls, 1n, 1n+Rt.Rt.start(), False{}, P.start.fit(c, kd, r),
      {\{Tuple: _ => a => a; \{}} : @o2: K.P2(P.Said(E, Nt.Fn.rt{Rt.Rt.start()}, Ps.Way.tpl(Fl.Way.run{}, c, ls), D.Fit.of{False{}, Ps.Held.sizes(ls)}, False{}), Pr.Has(ss, E)) -> Pr.Has(ss, E)}((+ss2 = Ps.Start.specs(Rt.Rt.start(), ns, c); Px.has.start(ss2, Nil{}, Start.list(ns, c), 0n, Li.all.front(ss2, Nil{}, Li.up.apart(ss2, Nt.Home.rt{}, Rt.Rt.start(), Px.start.up(Rt.Rt.start(), ns, c))), Px.start.up(Rt.Rt.start(), ns, c), Pf.start.flags(Rt.Rt.start(), ns, c))))), e1))

# the laws
# --------

def out(-bs: List<&2, Fl.Block>, -f: Nt.Fn, -t: Dr.Tpl, h: There(bs, f, t)) -> &c: Fl.Code -> {Fl.Block.find(bs, f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}:
  (c, e) = h
  (c, e)

def Pr.side.has(ds, k, d, at, s, ns, as, f, t, e):
  out(Pl.Side.blocks(s, ns, as, S.Def.code(ds, d)), f, t, side.there(s, S.Def.code(ds, d), ns, as, Bw.Book.made(ds), f, t, def.fits(ds, k, d, Mn.known(ds, k, d, at)), e))

def Pr.start.has(ds, k, ns, f, t, e):
  +c = Nv.Book.start(Nv.Sigs.of(ds), k)
  out(Fa.Start.flat(Rt.Rt.start(), ns, c), f, t, start.there(ns, c, Bw.Book.made(ds), f, t, K.start.kinds(ds, k), e))
