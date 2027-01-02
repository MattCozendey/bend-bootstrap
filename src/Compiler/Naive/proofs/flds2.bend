# Naive: the fields that a case takes, and all other values
# =========================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./nodes3.bend as N3
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./walk.bend as W
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ../../Names/proof.bend as Rn
import ./kwj.bend as Kj
import ./flds.bend as Fl
import ../../../Shared/proofs/split.bend as By

# x is not the n fields that h takes first
def nofld(h: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tree: Bool, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +t: Bool, +q: Bk.Quan, +x: Gh.G, +ys: List<&2, El.Arg>, +n: Nat,
  +hq: {Cd.Quan.is_dead(q) == False{} : Bool}, +hx: Pd.IOk(tree, t, q, x, ds), +en: {Nv.Mat.fields(h) == Some{n} : Maybe<&2, Nat>}, +ef: {Cd.Val.fields(n, Gh.val(sg, x)) == None{} : Maybe<&2, Cd.Val>}) ->
  Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys):
  match h:
    case Bk.Term.Prj{Bk.Term.Lam{+p, +b}}:
      {\{Tuple: +hv => +hw => \{Tuple: +k2 => \{Tuple: hp => \{Tuple: +hb2 => hn => Fl.nf.prj(sg, tree, ds, p, b, e, t, q, x, ys, n, k2, G2.tv(x, sg, ds, hw), hq, (hv, hw), hp, hn, ef, a2 => c2 => hi2 => hk2 => nofld(b, sg, tree, ds, Con{Gh.tm(a2), e}, t, q, c2, ys, k2, hq, hi2, hb2, hk2)); \{}}; \{}}; \{}}; \{}} : @+hx2: Pd.IOk(tree, t, q, x, ds) -> @l2: Sigma<&2, &2, Nat, k3 => K.P2({Cd.Quan.is_dead(p) == False{} : Bool}, K.P2({Nv.Mat.fields(b) == Some{k3} : Maybe<&2, Nat>}, {1n+k3 == n : Nat}))> -> Fl.NF(tree, ds, Bk.Term.Prj{Bk.Term.Lam{p, b}}, e, q, Gh.tm(x), ys)}(hx, Fl.fl.lam(Cd.Quan.is_dead(p), Nv.Mat.fields(b), n, en))
    case Bk.Term.Mat{+k, +h1, +m}:
      {\{Tuple: +hv2 => +hw2 => \{Tuple: hm => \{Tuple: ek => hn2 => (%hm : Fl.NF(tree, ds, Bk.Term.Mat{k, h1, _}, e, q, Gh.tm(x), ys); {\{G2.LV.no: +ht => _ => Ev.mat.no(tree, ds, k, h1, Bk.Term.Efq{}, e, q, Gh.tm(x), ys, Kj.and.no(El.Quan.live(q), G2.isL(Gh.tm(x)), El.Quan.live(q), ht, {==}), Kt.vx.of(tree, t, q, x, ds, (hv2, hw2))); \{G2.LV.lab: +j => +g => (+xl = {Bk.Term.Lab{j} : Bk.Term}; +l22 = {Bk.Term.Mat{k, h1, Bk.Term.Efq{}} : Bk.Term}; +vx = {(%Equal.sym(Gh.G, Gh.G.lab{j}, x, g) : Ev.Vx(tree, ds, q, Gh.tm(_)); Kt.vx.of(tree, t, q, x, ds, (hv2, hw2)) : Ev.Vx(tree, ds, q, Gh.tm(x))) : Ev.Vx(tree, ds, q, Gh.tm(Gh.G.lab{j}))}; +el = {(%Equal.sym(Gh.G, Gh.G.lab{j}, x, g) : {Cd.Val.fields(0n, Gh.val(sg, _)) == None{} : Maybe<&2, Cd.Val>}; (%Equal.sym(Nat, 0n, n, hn2) : {Cd.Val.fields(_, Gh.val(sg, x)) == None{} : Maybe<&2, Cd.Val>}; ef : {Cd.Val.fields(n, Gh.val(sg, x)) == None{} : Maybe<&2, Cd.Val>}) : {Cd.Val.fields(0n, Gh.val(sg, x)) == None{} : Maybe<&2, Cd.Val>}) : {Cd.Val.fields(0n, Gh.val(sg, Gh.G.lab{j})) == None{} : Maybe<&2, Cd.Val>}}; %g : Fl.NF(tree, ds, Bk.Term.Mat{k, h1, Bk.Term.Efq{}}, e, q, Gh.tm(_), ys); Fl.en.es(tree, ds, El.Term.spine(Con{El.Arg{q, xl}, ys}, El.Term.subst(l22, e, 0n)), W.WP(l22, e, Con{El.Arg{q, xl}, ys}), El.Term.spine(Con{El.Arg{q, xl}, ys}, El.Term.subst(Bk.Term.Efq{}, e, 0n)), W.WP(Bk.Term.Efq{}, e, Con{El.Arg{q, xl}, ys}), Ev.mat.miss(tree, ds, k, h1, Bk.Term.Efq{}, e, q, j, ys, Pd.live.of(q, hq), (%Equal.sym(List<&2, Word(8n)>, k, Cd.Name.unit(), Rn.name.eq(k, Cd.Name.unit(), ek)) : {Sd.Name.is_eq(j, _) == False{} : Bool}; Fl.fe.none(Sd.Name.is_eq(j, Cd.Name.unit()), el)), vx), Ev.efq.no(tree, ds, e, q, xl, ys, vx))); \{}}} : @v2: G2.LV<sg, x> -> Fl.NF(tree, ds, Bk.Term.Mat{k, h1, Bk.Term.Efq{}}, e, q, Gh.tm(x), ys)}(G2.lv(x, sg, ds, hw2))); \{}}; \{}}; \{}} : @+hx22: Pd.IOk(tree, t, q, x, ds) -> @l3: K.P2({Bk.Term.Efq{} == m : Bk.Term}, K.P2({Sd.Name.is_eq(k, Cd.Name.unit()) == True{} : Bool}, {0n == n : Nat})) -> Fl.NF(tree, ds, Bk.Term.Mat{k, h1, m}, e, q, Gh.tm(x), ys)}(hx, Fl.fl.mat(m, k, h1, n, en))
    case Bk.Term.Var{+z0}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Ref{+z0}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Ann{+z0, +z1}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Let{+z0, +z1, +z2}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Typ{+z0}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Min{+z0, +z1}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.All{+z0, +z1, +z2}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Lam{+z0, +z1}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.App{+z0, +z1, +z2}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Enu{+z0}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Lab{+z0}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Efq{}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Rfl{}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Var{+z0}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Ref{+z0}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Ann{+z0, +z1}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Let{+z0, +z1, +z2}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Typ{+z0}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Min{+z0, +z1}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.All{+z0, +z1, +z2}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.App{+z0, +z1, +z2}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Sig{+z0, +z1, +z2}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Tup{+z0, +z1, +z2}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Prj{+z0}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Enu{+z0}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Lab{+z0}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Mat{+z0, +z1, +z2}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Efq{}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Eql{+z0, +z1, +z2}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Rfl{}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)
    case Bk.Term.Prj{Bk.Term.Rwt{+z0, +z1, +z2}}:
      Pd.mn.no(Fl.NF(tree, ds, h, e, q, Gh.tm(x), ys), n, en)

# The fields of a value
# ---------------------

type FV<-sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, -tree: Bool, -t: Bool, -n: Nat, -x: Gh.G> is Data:
  FV.ok{fs: List<&2, Pd.FI>, el: {Pd.flen(fs) == n : Nat}, ev: {Cd.Val.fields(Pd.flen(fs), Gh.val(sg, x)) == Some{N3.fds(Pd.fvs(sg, fs), Cd.Val.nil{})} : Maybe<&2, Cd.Val>},
    et: {Pd.bt(fs) == Gh.tm(x) : Bk.Term}, hf: Pd.FOk(fs, tree, t, ds)}
  FV.no{e: {Cd.Val.fields(n, Gh.val(sg, x)) == None{} : Maybe<&2, Cd.Val>}}

def fv(n: Nat, x: Gh.G, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, +tree: Bool, +t: Bool, +h: Pd.IOk(tree, t, Bk.Quan.Q1{}, x, ds)) -> FV<sg, ds, tree, t, n, x>:
  match n x:
    case 0n Gh.G.lab{+j}:
      By.bool.of(Sd.Name.is_eq(j, Cd.Name.unit()), ok => FV<sg, ds, tree, t, 0n, Gh.G.lab{j}>, +e => FV.ok{Nil{}, {==}, (%Equal.sym(Bool, Sd.Name.is_eq(j, Cd.Name.unit()), True{}, e) : {Cd.Val.fields.end(_) == Some{Cd.Val.nil{}} : Maybe<&2, Cd.Val>}; {==}), Equal.cong(List<&2, Word(8n)>, Bk.Term, k => Bk.Term.Lab{k}, Cd.Name.unit(), j, Equal.sym(List<&2, Word(8n)>, j, Cd.Name.unit(), Rn.name.eq(j, Cd.Name.unit(), e))), {==}}, +e => FV.no{(%Equal.sym(Bool, Sd.Name.is_eq(j, Cd.Name.unit()), False{}, e) : {Cd.Val.fields.end(_) == None{} : Maybe<&2, Cd.Val>}; {==})})
    case 0n Gh.G.rfl{}:
      FV.no{{==}}
    case 0n Gh.G.opq{_}:
      FV.no{{==}}
    case 0n Gh.G.tup{_, _, _}:
      FV.no{{==}}
    case 0n Gh.G.bad{_}:
      FV.no{{==}}
    case 0n Gh.G.ref{_, _}:
      FV.no{{==}}
    case 0n Gh.G.fun{_, _}:
      FV.no{{==}}
    case 0n Gh.G.par{_, _, _, _, _}:
      FV.no{{==}}
    case 0n Gh.G.thk{_, _}:
      FV.no{{==}}
    case 0n Gh.G.nil{}:
      FV.no{{==}}
    case 0n Gh.G.con{_, _, _}:
      FV.no{{==}}
    case 0n Gh.G.arg{_, _, _}:
      FV.no{{==}}
    case 1n+p Gh.G.tup{+r, +a, +c}:
      {\{Tuple: h1 => +h2 => {\{True: +ed2 => _ => FV.no{(%Equal.sym(Bool, Cd.Quan.is_dead(r), True{}, ed2) : {Cd.Val.fields.con(_, Gh.val(sg, a), Cd.Val.fields(p, Gh.val(sg, c))) == None{} : Maybe<&2, Cd.Val>}; {==})}; \{False: +ed2 => \{FV.no: +e2 => FV.no{(%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.fields(p, Gh.val(sg, c)), None{}, e2) : {Cd.Val.fields.con(Cd.Quan.is_dead(r), Gh.val(sg, a), _) == None{} : Maybe<&2, Cd.Val>}; By.bool(Cd.Quan.is_dead(r), d2 => {Cd.Val.fields.con(d2, Gh.val(sg, a), None{}) == None{} : Maybe<&2, Cd.Val>}, {==}, {==}))}; \{FV.ok: +fs => el => +ev => +et => hf => (+w = N3.fds(Pd.fvs(sg, fs), Cd.Val.nil{}); FV.ok{Con{Pd.FI{r, a}, fs}, Equal.cong(Nat, Nat, n2 => 1n+n2, Pd.flen(fs), p, el), (%Equal.sym(Bool, Cd.Quan.is_dead(r), False{}, ed2) : {Cd.Val.fields.con(_, Gh.val(sg, a), Cd.Val.fields(Pd.flen(fs), Gh.val(sg, c))) == Some{Cd.Val.con{Gh.val(sg, a), w}} : Maybe<&2, Cd.Val>}; (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.fields(Pd.flen(fs), Gh.val(sg, c)), Some{w}, ev) : {Cd.Val.fields.con(False{}, Gh.val(sg, a), _) == Some{Cd.Val.con{Gh.val(sg, a), w}} : Maybe<&2, Cd.Val>}; {==} : {Cd.Val.fields.con(False{}, Gh.val(sg, a), Cd.Val.fields(Pd.flen(fs), Gh.val(sg, c))) == Some{Cd.Val.con{Gh.val(sg, a), w}} : Maybe<&2, Cd.Val>})), Equal.cong(Bk.Term, Bk.Term, u => Bk.Term.Tup{r, Gh.tm(a), u}, Pd.bt(fs), Gh.tm(c), et), (ed2, Kt.iok.q1(tree, t, El.Quan.fld(r, Bk.Quan.Q1{}), a, ds, Kj.fld.live(r, Bk.Quan.Q1{}, {==}, ed2), h1), hf)}); \{}}}; \{}}} : @d3: Bool -> @+ed2: {Cd.Quan.is_dead(r) == d3 : Bool} -> @v2: FV<sg, ds, tree, t, p, c> -> FV<sg, ds, tree, t, 1n+p, Gh.G.tup{r, a, c}>}(Cd.Quan.is_dead(r), {==}, fv(p, c, sg, ds, tree, t, h2)); \{}} : @h3: K.P2(Pd.IOk(tree, t, El.Quan.fld(r, Bk.Quan.Q1{}), a, ds), Pd.IOk(tree, t, Bk.Quan.Q1{}, c, ds)) -> FV<sg, ds, tree, t, 1n+p, Gh.G.tup{r, a, c}>}(Fl.nf.ok(tree, t, Bk.Quan.Q1{}, r, a, c, ds, {==}, h))
    case 1n+p Gh.G.lab{_}:
      FV.no{{==}}
    case 1n+p Gh.G.rfl{}:
      FV.no{{==}}
    case 1n+p Gh.G.opq{_}:
      FV.no{{==}}
    case 1n+p Gh.G.bad{_}:
      FV.no{{==}}
    case 1n+p Gh.G.ref{_, _}:
      FV.no{{==}}
    case 1n+p Gh.G.fun{_, _}:
      FV.no{{==}}
    case 1n+p Gh.G.par{_, _, _, _, _}:
      FV.no{{==}}
    case 1n+p Gh.G.thk{_, _}:
      FV.no{{==}}
    case 1n+p Gh.G.nil{}:
      FV.no{{==}}
    case 1n+p Gh.G.con{_, _, _}:
      FV.no{{==}}
    case 1n+p Gh.G.arg{_, _, _}:
      FV.no{{==}}
