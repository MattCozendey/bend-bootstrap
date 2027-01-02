# Drive: book.has, each template of a program has its block
# =========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flat/proofs/run_spec.bend as Pr
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./tab_nat.bend as T
import ./call_defs.bend as Cf
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_plain.bend as Px
import ./run_homes.bend as H
import ./run_look.bend as Lo
import ./run_blocks.bend as Bs
import ./run_known.bend as Kn
import ./run_owns.bend as Ow
import ./run_has.bend as Ha
import ./run_first.bend as Fi
import ./prog_find.bend as P
import ./prog_rt.bend as Pt
import ./prog_homes.bend as Ph
import ./prog_whole.bend as W
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A
import ./prog_opt.bend as Pro
import ./made_names.bend as Mad
import ./run_ctx.bend as Run
import ../../Flat/impl.bend as Imp
import ../../Flat/proofs/specs.bend as Spe
import ./run_sides.bend as Run2
import ./terms.bend as Te
import ../../Spirv/Build/proofs/terms.bend as Te2

# The program of a book
# ---------------------

def Blocks(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Bp.Book.prog(n, ds, hs))

# the blocks that start it
def Start(+ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  W.Start.of(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(ds))

def start.named(+ds: List<&2, Bk.Def>) -> K1.Yes(Fs.Blocks.are_of(Start(ds), Nt.Home.rt{}, Fs.Prog.start())):
  W.start.names(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(ds))

def parts.named(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(n, ds, hs)) -> K1.Yes(Fs.Parts.are_named(W.Parts.of(hs, n, ds))):
  W.parts.named(hs, n, ds, K1.and.l(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(n, ds, hs), Bd.Defs.of(ds)), ok))

# the block of a def is the one of its home
def home.block(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(n, ds, hs), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, p: K1.Yes(W.has.of(hs, n, ds, s, k))) ->
  {Fl.Block.find(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}) == Fl.Block.find(W.blocks.def(s, k, n, ds), Nt.Fn.def{s, k, u}) : Maybe<&2, Fl.Block>}:
  W.all.find(Start(ds), hs, n, ds, s, k, u, start.named(ds), p, parts.named(n, ds, hs, ok))

def home.there(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, ok: Bp.Homes.are_ok(n, ds, hs), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, p: K1.Yes(W.has.of(hs, n, ds, s, k)),
  h: Fi.There(W.blocks.def(s, k, n, ds), Nt.Fn.def{s, k, u}, t)) -> Fi.There(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}, t):
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}), Fl.Block.find(W.blocks.def(s, k, n, ds), Nt.Fn.def{s, k, u}), home.block(n, ds, hs, ok, s, k, u, p)) :
    Sigma<&2, &2, Fl.Code, c => {_ == Some{Dr.Tpl.block(t, Nt.Fn.def{s, k, u}, c)} : Maybe<&2, Fl.Block>}>
  h

# Names of defs
# -------------

# what each case has: the def d of the book, and its home in the program
def Asks(-n: Nat, +ds: List<&2, Bk.Def>, -hs: List<&2, Nt.Home>, -s: Nt.Side, -k: List<&2, Word(8n)>, -d: Bk.Def) -> Data:
  K1.P3(Bp.Homes.are_ok(n, ds, hs), S.Def.at(ds, k, d), K1.Yes(W.has.of(hs, n, ds, s, k)))

# a template of the list, from a number that no other home has
def list.has(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, a: Asks(n, ds, hs, s, k, d), +u: Nat, +t: Dr.Tpl, l: T.Le(Px.Side.first(s), u), e: Lo.Found(H.Tpls(n, ds, hs), Nt.Fn.def{s, k, u}, t)) ->
  Fi.There(Blocks(n, ds, hs), Nt.Fn.def{s, k, u}, t):
  (ok, (_, p)) = a
  +t6: Nt.Side = Nt.Side.call{}
  +t3: Nt.Side = Nt.Side.value{}
  home.there(n, ds, hs, ok, s, k, u, t, p, By.maybe.of(Bk.Def, Te.get.of(k, ds), m => @e2: Lo.Found(B.Home.specs.of(m, s, n, ds), Nt.Fn.def{s, k, u}, t) -> Pro.Tpl.there(W.Side.blocks(m, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, u, t), +q => e2 => K1.none.some(Dr.Tpl, Pro.Tpl.there(Nil{}, Nt.Home.def{s, k}, u, t), t, e2), +d => +q => e2 => (+t13 = S.def.call(ds, d); (+t12 = S.def.value(ds, d); (+t10 = H.Def.home(t3, ds, d); (+t9 = H.Def.home(t6, ds, d); (+t8 = B.Def.own(ds, d); (+t5 = B.Def.infos(ds, d); (+t2 = S.Def.code(ds, d); (+t1 = S.Def.info(ds, d); +t7 = Dr.Info.ds(t1); -t4 = K1.P2({D.Info.of(ds, k) == Some{t1} : Maybe<&2, Fc.Info>}, {Bw.find.made2(ds, k) == Some{t2} : Maybe<&2, Cd.Def>}); (%Equal.sym(List<&2, Word(8n)>, k, S.name.code(ds, d), K1.p2.fst({k == S.name.code(ds, d) : List<&2, Word(8n)>}, t4, Mad.known(ds, k, d, q))) : Pro.Tpl.there(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), Nt.Home.def{s, _}, u, t); {\{Nt.Side.call: \{Zero: e3 => Ha.plain.has(t6, t8, t7, ds, k, d, q, t9, u, t, e3); \{Succ: +p => e3 => (-t15 = S.calls.code(ds, d, p); (-t11 = Dr.Call.opt(1n+p, t5, t1, t2); (%Equal.sym(List<&2, Fl.Block>, Bp.Def.blocks(Bd.Known.of(1n+p, ds), t6, d), Bp.Opt.blocks(t11), Run.blocks.call(1n+p, ds, d)) : Pro.Tpl.there(_, t9, u, t); +c = t2; +z = Fc.Def.size(c); +i = t1; +ns = t8; +ow = t5; +o = {t13 : Nt.Home}; %Equal.sym(Nt.Home, t9, t13, H.home.is(t6, ds, d)) : Pro.Tpl.there(Bp.Opt.blocks(t11), _, u, t); %Equal.sym(Dr.Opt, t11, Dr.Blocks.opt(t15, x => Imp.Def.call(Dr.Infos.defs(t5), t7, t2)), Run.call.opt(p, ds, d)) : Pro.Tpl.there(Bp.Opt.blocks(_), o, u, t); Ha.blocks.has(Dr.Def.calls(c, i, S.ctx.call(ds, d), Dr.Oracle.of(1n+p, z), Dr.Acts.of(z)), x => Te.call.defs(ow, i, c), o, c, ow, 1n, x => Spe.Side.specs(t6, ns, Dr.Info.ds(i), c), u, t, (%Run.own.is(ds, d) : Run2.Kept(t15, t13, t2, _, 1n); Run.call.kept(p, ds, d)), (%H.home.is(t6, ds, d) : Lo.Found(B.Blocks.specs(t15, Dr.Ctx{t13, t2, t5}, u2 => Spe.Side.specs(t6, t8, t7, t2)), Nt.Home.fn(_, u), t); (%Run.call.open(p, ds, d) : Lo.Found(_, Nt.Home.fn(t9, u), t); e3)), e23 => Ha.plain.has(t6, ns, Dr.Info.ds(i), ds, k, d, q, o, u, t, e23))))); \{}}}; \{Nt.Side.value: \{Zero: e3 => Ha.plain.has(t3, t8, t7, ds, k, d, q, t10, u, t, e3); \{Succ: +p => e3 => (-t16 = B.opt.infos(p, ds, d); (-t14 = S.values.code(ds, d, p); (%Equal.sym(List<&2, Fl.Block>, Bp.Def.blocks(Bd.Known.of(1n+p, ds), t3, d), Bp.Opt.blocks(t16), Run.blocks.value(1n+p, ds, d)) : Pro.Tpl.there(_, t10, u, t); +c2 = t2; +z2 = Fc.Def.size(c2); +i2 = t1; +ns2 = t8; +ow2 = t5; +o2 = {t12 : Nt.Home}; %Equal.sym(Nt.Home, t10, t12, H.home.is(t3, ds, d)) : Pro.Tpl.there(Bp.Opt.blocks(t16), _, u, t); %Equal.sym(Dr.Opt, t16, Dr.Blocks.opt(t14, x2 => Imp.Def.value(t7, t2)), Run.value.opt(p, ds, d)) : Pro.Tpl.there(Bp.Opt.blocks(_), o2, u, t); Ha.blocks.has(Dr.Def.values(c2, i2, S.ctx.value(ds, d), Dr.Oracle.of(1n+p, z2), Dr.Acts.of(z2)), x2 => Te.value.ds(i2, c2), o2, c2, ow2, Te.length.of3(i2), x2 => Spe.Side.specs(t3, ns2, Dr.Info.ds(i2), c2), u, t, (%Run.own.is(ds, d) : Run2.Kept(t14, t12, t2, _, Te.length.of3(i2)); Run.value.kept(p, ds, d, H.own.info(ds, d))), (%H.home.is(t3, ds, d) : Lo.Found(B.Blocks.specs(t14, Dr.Ctx{t12, t2, t5}, u3 => Spe.Side.specs(t3, t8, t7, t2)), Nt.Home.fn(_, u), t); (%Run.value.open(p, ds, d) : Lo.Found(_, Nt.Home.fn(t10, u), t); e3)), e22 => Ha.plain.has(t3, ns2, Dr.Info.ds(i2), ds, k, d, q, o2, u, t, e22))))); \{}}}; \{Nt.Side.tree: \{Zero: e3 => Ha.plain.has(Nt.Side.tree{}, B.Def.scope(ds, d), t7, ds, k, d, q, H.Def.home(Nt.Side.tree{}, ds, d), u, t, e3); \{Succ: _ => e3 => Ha.plain.has(Nt.Side.tree{}, B.Def.scope(ds, d), t7, ds, k, d, q, H.Def.home(Nt.Side.tree{}, ds, d), u, t, e3); \{}}}; \{}}}} : @s2: Nt.Side -> @n2: Nat -> @e3: Lo.Found(B.Def.specs(s2, n2, ds, d), Nt.Home.fn(H.Def.home(s2, ds, d), u), t) -> Pro.Tpl.there(Bp.Def.blocks(Bd.Known.of(n2, ds), s2, d), H.Def.home(s2, ds, d), u, t)}(s, n, (%K1.p2.fst({k == S.name.code(ds, d) : List<&2, Word(8n)>}, t4, Mad.known(ds, k, d, q)) : Lo.Found(B.Def.specs(s, n, ds, d), Nt.Fn.def{s, _, u}, t); e2))))))))))))((+f = {Nt.Fn.def{s, k, u} : Nt.Fn}; +a = B.append.specs(ds, hs, n); Lo.homes.find(hs, n, ds, Nt.Home.def{s, k}, u, t, (%Lo.find.skip(B.Start.specs(ds), B.Homes.specs(hs, n, ds), f, Lo.lacks.home(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, H.named.specs(ds))) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; (%Lo.find.skip(B.Entries.specs(Bw.Book.made(ds), ds), a, f, Lo.entries.lacks(Bw.Book.made(ds), ds, s, k, u, l)) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e))))))

def own.is(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, o: S.Own(E, f, t)) -> {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}:
  (a, _) = o
  a

def def.all(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, a: Asks(n, ds, hs, s, k, d)) -> Li.All(B.Def.specs(s, n, ds, d), H.Tpls(n, ds, hs)):
  (_, (at, p)) = a
  -t1 = Li.All(B.Def.specs(s, n, ds, d), H.Tpls(n, ds, hs))
  By.maybe(Bk.Def, Te.get.of(k, ds), m => @q: {m == Some{d} : Maybe<&2, Bk.Def>} -> @a2: Li.All(B.Home.specs.of(m, s, n, ds), H.Tpls(n, ds, hs)) -> t1, q => a2 => K1.none.some(Bk.Def, t1, d, q), d2 => q => a2 => (%K1.some.inj(Bk.Def, d2, d, q) : Li.All(B.Def.specs(s, n, ds, _), H.Tpls(n, ds, hs)); a2))(at)((+h = {Nt.Home.def{s, k} : Nt.Home}; +ss = B.Home.specs(h, n, ds); +nm = {H.fine.named(ss, h, Px.Side.first(s), H.home.fine(h, n, ds)) : Li.Named(ss, h, Px.Side.first(s))}; Li.all.after(B.Entries.specs(Bw.Book.made(ds), ds), ss, B.append.specs(ds, hs, n), H.entries.others(Bw.Book.made(ds), ds, ss, s, k, nm), Li.all.after(B.Start.specs(ds), ss, B.Homes.specs(hs, n, ds), Li.others.home(B.Start.specs(ds), ss, Nt.Home.rt{}, Fs.Prog.start(), h, Px.Side.first(s), {==}, H.named.specs(ds), nm), H.homes.all(hs, n, ds, h, By.bool.of(Te2.has.def(hs, s, k), b => K1.Yes(b), +e => {==}, e => (%W.parts.none(hs, n, ds, Nt.Home.def{s, k}, e) : K1.Yes(_); p)))))))

def start.there(-bs: List<&2, Fl.Block>, +u: Nat, -t: Dr.Tpl, h: &c: Fl.Code -> {Fl.Block.find(bs, Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c)} : Maybe<&2, Fl.Block>}) -> Fi.There(bs, Nt.Fn.rt{u}, t):
  (+c, e) = h
  (c, e)

# a name that the list has, has a number from lo on
def found.from(ss: List<&2, D.Spec>, +h: Nt.Home, +lo: Nat, +v: Nat, +t: Dr.Tpl, n: Li.Named(ss, h, lo), e: Lo.Found(ss, Nt.Home.fn(h, v), t)) -> T.Le(lo, v):
  match ss:
    case Nil{}:
      K1.none.some(Dr.Tpl, T.Le(lo, v), t, e)
    case Con{D.Spec{+j, +t0, _, _}, +rest}:
      ((+u, (+a, l)), r) = n
      By.bool.of(Nt.Fn.is_eq(j, Nt.Home.fn(h, v)), hit => @e3: {D.Spec.find.if(hit, t0, z => D.Spec.find(rest, Nt.Home.fn(h, v))) == Some{t} : Maybe<&2, Dr.Tpl>} -> T.Le(lo, v), q => e3 => A.le.to(lo, u, v, l, K1.eq.nat(u, v, (%Bs.fn.number(h, u, v) : K1.Yes(_); (%a : K1.Yes(Nt.Fn.is_eq(_, Nt.Home.fn(h, v))); q)))), q => e3 => found.from(rest, h, lo, v, t, r, e3))(e)

def le.split(a: Nat, b: Nat, l: T.Le(a, b)) -> Sigma<&2, &2, Nat, i => {Nat.add(a, i) == b : Nat}>:
  match a b:
    case 0n _:
      (b, {==})
    case 1n+a2 0n:
      K1.ff(Sigma<&2, &2, Nat, i => {Nat.add(1n+a2, i) == 0n : Nat}>, l)
    case 1n+(+a2) 1n+(+b2):
      {\{Tuple: +i2 => e => (i2, (%e : {1n+Nat.add(a2, i2) == 1n+_ : Nat}; {==})); \{}} : @s2: Sigma<&2, &2, Nat, i3 => {Nat.add(a2, i3) == b2 : Nat}> -> Sigma<&2, &2, Nat, i3 => {Nat.add(1n+a2, i3) == 1n+b2 : Nat}>}(le.split(a2, b2, l))

# a name without a def has no template
def none.case(-G: Type, s: Nt.Side, +u: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +t: Dr.Tpl, +g: {Te.get.of(k, ds) == None{} : Maybe<&2, Bk.Def>}, +f: {Bw.find.made2(ds, k) == None{} : Maybe<&2, Cd.Def>},
  e: {D.Spec.at(B.Book.env(n, ds, hs), Nt.Fn.def{s, k, u}) == Some{t} : Maybe<&2, Dr.Tpl>}) -> G:
  match s:
    case Nt.Side.call{}:
      Kn.unknown(G, n, ds, hs, s, k, u, t, g, f, e)
    case Nt.Side.value{}:
      Lo.or.first(D.Value.tpl(D.args.of(ds, k), k, u), D.Spec.find(H.Tpls(n, ds, hs), Nt.Fn.value(k, u)), t, G, e,
        x => K1.none.some(Dr.Tpl, G, t, (%g : {D.Value.tpl(Fc.Info.args(D.Info.made(_, ds)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; x)), y => Kn.unknown(G, n, ds, hs, s, k, u, t, g, f, y))
    case Nt.Side.tree{}:
      Lo.or.first(D.Tree.tpl(D.args.of(ds, k), k, u), D.Spec.find(H.Tpls(n, ds, hs), Nt.Fn.def{s, k, u}), t, G, e,
        x => K1.none.some(Dr.Tpl, G, t, (%g : {D.Tree.tpl(Fc.Info.args(D.Info.made(_, ds)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; x)), y => Kn.unknown(G, n, ds, hs, s, k, u, t, g, f, y))

def has.of(f: Nt.Fn, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs), +t: Dr.Tpl, +h: K1.Yes(Bp.Homes.within([Bp.Fn.home(f)], Bd.Defs.of(ds), W.Parts.of(hs, n, ds))),
  +e: {D.Spec.at(B.Book.env(n, ds, hs), f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Fi.There(Blocks(n, ds, hs), f, t):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      +t9: Nt.Side = Nt.Side.tree{}
      +t7 = W.Parts.of(hs, n, ds)
      +t5 = H.Tpls(n, ds, hs)
      +t3: Nt.Side = Nt.Side.value{}
      +t2 = B.Book.env(n, ds, hs)
      +t1 = Blocks(n, ds, hs)
      +w = {K1.and.l(Ph.Fn.in(f, Bd.Defs.of(ds), t7), True{}, h) : K1.Yes(Ph.Fn.in(f, Bd.Defs.of(ds), t7))}
      Kn.book.case(ds, k, Fi.There(t1, f, t), g => f0 => none.case(Fi.There(t1, f, t), s, u, n, ds, hs, k, t, g, f0, e),
        +d => +at => (+t8 = Ow.Name(ds, d); (+t6 = Dr.Info.ds(S.Def.info(ds, d)); {\{Nt.Side.call: \{Zero: \{Tuple: ok4 => \{Tuple: +at5 => _ => w2 => e3 => (+E = t2; +xs = t6; +c4 = Dr.Def.code(S.Def.code(ds, d)); %K1.some.inj(Dr.Tpl, S.Call.entry(ds, d), t, (%own.is(E, Nt.Fn.call(k), S.Call.entry(ds, d), Ow.first.call(ds, t5, k, d, at5, B.book.entries(n, ds, hs))) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e3)) : Fi.There(t1, Nt.Fn.call(k), _); Fi.takes.there(Fl.Block.find(t1, Nt.Fn.call(k)), t1, Nt.Fn.call(k), xs, c4, {==}, W.call.jump(Gh.bod(El.Book.get(ds, k)), Start(ds), hs, n, ds, k, List.length(&2, Bool, xs), (start.named(ds), parts.named(n, ds, hs, ok4)), {==}, Cf.get(ds, k), Fi.info.calls(ds, k, S.Def.info(ds, d), Kn.info(ds, k, d, at5)), w2))); \{}}; \{}}; \{Succ: +v => a4 => w2 => e3 => list.has(n, ds, hs, Nt.Side.call{}, k, d, a4, 1n+v, t, K1.le.of_zero(v), e3); \{}}}; \{Nt.Side.value: +v => +a4 => w2 => e3 => (-t4 = Nt.Fn.value(k, v); Lo.or.first(D.Value.tpl(D.args.of(ds, k), k, v), D.Spec.find(t5, t4), t, Fi.There(t1, t4, t), e3, +x => {\{Tuple: ok3 => \{Tuple: +at3 => p => (+g3 = {Kn.name(ds, k, d, at3) : {k == t8 : List<&2, Word(8n)>}}; +s22 = {own.is(t2, t4, t, Ow.own.part(ds, t5, k, v, t, x)) : {D.Spec.at(t2, t4) == Some{t} : Maybe<&2, Dr.Tpl>}}; %Equal.sym(List<&2, Word(8n)>, k, t8, g3) : Fi.There(t1, Nt.Fn.value(_, v), t); {\{Tuple: +ok2 => \{Tuple: +at2 => p0 => (+k2 = t8; +p2 = {p0 : K1.Yes(Fs.Parts.has(t7, Te.def.value(k2)))}; home.there(n, ds, hs, ok2, t3, k2, v, t, p2, (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k2, ds), Some{d}, at2) : Fi.There(W.Side.blocks(_, t3, Bd.Known.of(n, ds)), Nt.Fn.value(k2, v), t); Fi.value.part(n, n, {==}, ds, hs, d, at2, v, t, def.all(n, ds, hs, t3, k2, d, (ok2, (at2, p2))), (%g3 : {D.Value.tpl(t6, _, v) == Some{t} : Maybe<&2, Dr.Tpl>}; (%Kn.args(ds, k, d, at3) : {D.Value.tpl(_, k, v) == Some{t} : Maybe<&2, Dr.Tpl>}; x)), (%g3 : {D.Spec.at(t2, Nt.Fn.value(_, v)) == Some{t} : Maybe<&2, Dr.Tpl>}; s22))))); \{}}; \{}} : @a2: Asks(n, ds, hs, t3, t8, d) -> Fi.There(t1, Nt.Fn.value(t8, v), t)}((%g3 : Asks(n, ds, hs, t3, _, d); (ok3, (at3, p))))); \{}}; \{}} : @a3: Asks(n, ds, hs, t3, k, d) -> Fi.There(t1, t4, t)}(a4), y => list.has(n, ds, hs, t3, k, d, a4, v, t, K1.le.of_zero(v), y))); \{Nt.Side.tree: +v => +a4 => w2 => e3 => Lo.or.first(D.Tree.tpl(D.args.of(ds, k), k, v), D.Spec.find(t5, Nt.Fn.def{t9, k, v}), t, Fi.There(t1, Nt.Fn.def{t9, k, v}, t), e3, x => (+at4 = {{\{Tuple: _ => \{Tuple: at22 => _ => at22; \{}}; \{}} : @a22: Asks(n, ds, hs, t9, k, d) -> S.Def.at(ds, k, d)}(a4) : S.Def.at(ds, k, d)}; list.has(n, ds, hs, t9, k, d, a4, v, t, K1.le.of_zero(v), Fi.tree.of(S.Def.code(ds, d), ds, k, v, B.Def.scope(ds, d), t6, t5, t, Kn.code(ds, k, d, at4), Kn.name(ds, k, d, at4), x, def.all(n, ds, hs, t9, k, d, a4)))), y => list.has(n, ds, hs, t9, k, d, a4, v, t, K1.le.of_zero(v), y)); \{}}}} : @s3: Nt.Side -> @u2: Nat -> @+a4: Asks(n, ds, hs, s3, k, d) -> @w2: K1.Yes(Ph.Fn.in(Nt.Fn.def{s3, k, u2}, Bd.Defs.of(ds), t7)) -> @e3: {D.Spec.at(t2, Nt.Fn.def{s3, k, u2}) == Some{t} : Maybe<&2, Dr.Tpl>} -> Fi.There(t1, Nt.Fn.def{s3, k, u2}, t)}(s, u, (ok, (at, K1.or_no(Maybe.is_some(&2, Bk.Def, Te.get.of(k, ds)), W.has.of(hs, n, ds, s, k), w, (%at : {Maybe.is_some(&2, Bk.Def, Te.get.of(k, ds)) == Maybe.is_some(&2, Bk.Def, _) : Bool}; {==})))), w, e))))
    case Nt.Fn.rt{+u}:
      -t13 = Blocks(n, ds, hs)
      -t11 = Fi.There(t13, Nt.Fn.rt{u}, t)
      Lo.or.first(D.Rt.tpl(u), D.Spec.find(H.Tpls(n, ds, hs), Nt.Fn.rt{u}), t, t11, e, a => {\{Tuple: c => \{Tuple: e2 => _ => (c, e2); \{}}; \{}} : @h2: (&c2: Fl.Code -> &_2: {Fl.Block.find(t13, Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c2)} : Maybe<&2, Fl.Block>} -> N.Block.right(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), Nt.Fn.rt{u}, t, c2)) -> t11}(S.rt.ok(Bp.Book.prog(n, ds, hs), B.Book.env(n, ds, hs), u, t, a)), +b => {\{Tuple: +i => g0 => (+t10: Nt.Fn = Nt.Fn.rt{Nat.add(Fs.Prog.start(), i)}; (+g2 = {g0 : {Nat.add(Fs.Prog.start(), i) == u : Nat}}; %g2 : Fi.There(t13, Nt.Fn.rt{_}, t); {\{Tuple: +c3 => e22 => (+f2 = {t10 : Nt.Fn}; -t12 = Dr.Tpl.block(t, f2, c3); +ps = W.blocks.of(hs, n, ds); (c3, (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, Start(ds), ps), f2), P.Find.or(Fl.Block.find(Start(ds), f2), Fl.Block.find(ps, f2)), P.find.append(Start(ds), ps, f2)) : {_ == Some{t12} : Maybe<&2, Fl.Block>}; (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Start(ds), f2), Some{t12}, e22) : {P.Find.or(_, Fl.Block.find(ps, f2)) == Some{t12} : Maybe<&2, Fl.Block>}; {==})))); \{}} : @h22: Fi.There(Start(ds), t10, t) -> Fi.There(t13, t10, t)}(start.there(Start(ds), Nat.add(Fs.Prog.start(), i), t, Pr.start.has(ds, Pg.Program.name.main(), W.Start.infos(ds), t10, t, (%Equal.sym(Nat, Nat.add(Fs.Prog.start(), i), u, g2) : Lo.Found(B.Start.specs(ds), Nt.Fn.rt{_}, t); Lo.rt.find(n, ds, hs, u, t, b))))))); \{}} : @s2: Sigma<&2, &2, Nat, i2 => {Nat.add(Fs.Prog.start(), i2) == u : Nat}> -> t11}(le.split(Fs.Prog.start(), u, found.from(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start(), u, t, H.named.specs(ds), Lo.rt.find(n, ds, hs, u, t, b)))))

def B.book.has(n, ds, hs, ok):
  f => t => h => e => has.of(f, n, ds, hs, ok, t, h, e)
