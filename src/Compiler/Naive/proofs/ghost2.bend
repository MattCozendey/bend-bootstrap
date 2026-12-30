# Naive: what a ghost's term is
# =============================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./nodes.bend as N
import ./nodes2.bend as M
import ./walk.bend as W
import ./kind.bend as Kd
import ./eval.bend as E
import ./ghost.bend as Gh

def isT(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{_, _, _}:
      True{}
    case _:
      False{}

def isL(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case _:
      False{}

# The kinds of terms
# ------------------

def ty.data(t: Bk.Term, h: {Gh.is_ty(t) == True{} : Bool}) -> {El.Term.is_data(t) == False{} : Bool}:
  Vt.term.at.type.b(t, Gh.is_ty, u => {El.Term.is_data(u) == False{} : Bool}, h, {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==})

def ty.tup(t: Bk.Term, h: {Gh.is_ty(t) == True{} : Bool}) -> {isT(t) == False{} : Bool}:
  Vt.term.at.type.b(t, Gh.is_ty, u => {isT(u) == False{} : Bool}, h, {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==})

def ty.lab(t: Bk.Term, h: {Gh.is_ty(t) == True{} : Bool}) -> {isL(t) == False{} : Bool}:
  Vt.term.at.type.b(t, Gh.is_ty, u => {isL(u) == False{} : Bool}, h, {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==})

def ty.vl(t: Bk.Term, -ds: List<&2, Bk.Def>, h: {Gh.is_ty(t) == True{} : Bool}) -> E.Vl(ds, t):
  Vt.term.at.type.b(t, Gh.is_ty, u => E.Vl(ds, u), h, {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==})

def takes.at(t: Bk.Term, -G: Bk.Term -> Type, +h: {El.Term.takes(t) == True{} : Bool},
  hlam: @+q: Bk.Quan -> @+f: Bk.Term -> G(Bk.Term.Lam{q, f}),
  hprj: @+p: Bk.Term -> G(Bk.Term.Prj{p}),
  hmat: @+k: List<&2, Word(8n)> -> @+p: Bk.Term -> @+m: Bk.Term -> G(Bk.Term.Mat{k, p, m}),
  hefq: G(Bk.Term.Efq{})) -> G(t):
  Vt.term.at.walk(Bool, t, El.Term.takes, _ => False{}, u => b => {b == True{} : Bool} -> G(u),
    +u => hb => K.ff(G(u), hb), {==},
    +q => +f => _ => hlam(q, f), +q => +f => +x => hb => K.ff(G(Bk.Term.App{q, f, x}), hb),
    +p => _ => hprj(p), +k => +p => +m => _ => hmat(k, p, m), _ => hefq)(h)

def node.data(t: Bk.Term, -e: List<&2, Bk.Term>, h: {El.Term.takes(t) == True{} : Bool}) -> {El.Term.is_data(El.Term.subst(t, e, 0n)) == False{} : Bool}:
  takes.at(t, u => {El.Term.is_data(El.Term.subst(u, e, 0n)) == False{} : Bool}, h, _ => _ => {==}, _ => {==}, _ => _ => _ => {==}, {==})

def node.tup(t: Bk.Term, -e: List<&2, Bk.Term>, h: {El.Term.takes(t) == True{} : Bool}) -> {isT(El.Term.subst(t, e, 0n)) == False{} : Bool}:
  takes.at(t, u => {isT(El.Term.subst(u, e, 0n)) == False{} : Bool}, h, _ => _ => {==}, _ => {==}, _ => _ => _ => {==}, {==})

def node.lab(t: Bk.Term, -e: List<&2, Bk.Term>, h: {El.Term.takes(t) == True{} : Bool}) -> {isL(El.Term.subst(t, e, 0n)) == False{} : Bool}:
  takes.at(t, u => {isL(El.Term.subst(u, e, 0n)) == False{} : Bool}, h, _ => _ => {==}, _ => {==}, _ => _ => _ => {==}, {==})

def node.vl(t: Bk.Term, -ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, h: {El.Term.takes(t) == True{} : Bool}) -> E.Vl(ds, El.Term.subst(t, e, 0n)):
  takes.at(t, u => E.Vl(ds, El.Term.subst(u, e, 0n)), h, _ => _ => {==}, _ => {==}, _ => _ => _ => {==}, {==})

def node.waits(t: Bk.Term, -e: List<&2, Bk.Term>, h: {El.Term.takes(t) == True{} : Bool}) -> {W.WP(t, e, Nil{}) == W.WR.waits{t, e} : W.WR}:
  takes.at(t, u => {W.WP(u, e, Nil{}) == W.WR.waits{u, e} : W.WR}, h, _ => _ => {==}, _ => {==}, _ => _ => _ => {==}, {==})

def runs.at(t: Bk.Term, -G: Bk.Term -> Type, +h: {Gh.runs(t) == True{} : Bool},
  href: @+k: List<&2, Word(8n)> -> G(Bk.Term.Ref{k}),
  hann: @+x: Bk.Term -> @+T: Bk.Term -> G(Bk.Term.Ann{x, T}),
  hlet: @+q: Bk.Quan -> @+v: Bk.Term -> @+f: Bk.Term -> G(Bk.Term.Let{q, v, f}),
  hmin: @+a: Bk.Term -> @+b: Bk.Term -> G(Bk.Term.Min{a, b}),
  happ: @+q: Bk.Quan -> @+f: Bk.Term -> @+x: Bk.Term -> G(Bk.Term.App{q, f, x}),
  hrwt: @+e0: Bk.Term -> @+P: Bk.Term -> @+f: Bk.Term -> G(Bk.Term.Rwt{e0, P, f})) -> G(t):
  Vt.term.at.step(Bool, t, Gh.runs, _ => False{}, u => b => {b == True{} : Bool} -> G(u),
    +u => hb => K.ff(G(u), hb), {==},
    +i => hb => K.ff(G(Bk.Term.Var{i}), hb), +k => _ => href(k), +x => +T => _ => hann(x, T),
    +q => +v => +f => _ => hlet(q, v, f), +a => +b => _ => hmin(a, b),
    +q => +f => +x => _ => happ(q, f, x), +q => +a => +b => hb => K.ff(G(Bk.Term.Tup{q, a, b}), hb),
    +e0 => +P => +f => _ => hrwt(e0, P, f))(h)

def runs.data(t: Bk.Term, -e: List<&2, Bk.Term>, h: {Gh.runs(t) == True{} : Bool}) -> {El.Term.is_data(El.Term.subst(t, e, 0n)) == False{} : Bool}:
  runs.at(t, u => {El.Term.is_data(El.Term.subst(u, e, 0n)) == False{} : Bool}, h, _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==})

def runs.tup(t: Bk.Term, -e: List<&2, Bk.Term>, h: {Gh.runs(t) == True{} : Bool}) -> {isT(El.Term.subst(t, e, 0n)) == False{} : Bool}:
  runs.at(t, u => {isT(El.Term.subst(u, e, 0n)) == False{} : Bool}, h, _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==})

def runs.lab(t: Bk.Term, -e: List<&2, Bk.Term>, h: {Gh.runs(t) == True{} : Bool}) -> {isL(El.Term.subst(t, e, 0n)) == False{} : Bool}:
  runs.at(t, u => {isL(El.Term.subst(u, e, 0n)) == False{} : Bool}, h, _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==})

def rt.data(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>) -> {El.Term.is_data(Gh.rt(xs, k)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, _}:
      {==}

def rt.tup(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>) -> {isT(Gh.rt(xs, k)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, _}:
      {==}

def rt.lab(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>) -> {isL(Gh.rt(xs, k)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, _}:
      {==}

# Data
# ----

def tup.data.q(q: Bk.Quan, -x: Bool, -y: Bool) ->
  {Bool.and(Bool.or(Cd.Quan.is_dead(q), x), y) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), x), y) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def tup.data(q: Bk.Quan, -x: Bool, -y: Bool, -a: Bool, -b: Bool, ha: {x == a : Bool}, hb: {y == b : Bool}) ->
  {Bool.and(Bool.or(Cd.Quan.is_dead(q), x), y) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), a), b) : Bool}:
  %ha : {Bool.and(Bool.or(Cd.Quan.is_dead(q), x), y) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), b) : Bool}
  %hb : {Bool.and(Bool.or(Cd.Quan.is_dead(q), x), y) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), x), _) : Bool}
  tup.data.q(q, x, y)

def data.eq(g: Gh.G, -sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> {Cd.Val.is_data(Gh.val(sg, g)) == El.Term.is_data(Gh.tm(g)) : Bool}:
  match g:
    case Gh.G.tup{+q, +a, +b}:
      (ha, hb) = h
      tup.data(q, Cd.Val.is_data(Gh.val(sg, a)), Cd.Val.is_data(Gh.val(sg, b)), El.Term.is_data(Gh.tm(a)), El.Term.is_data(Gh.tm(b)), data.eq(a, sg, ds, ha), data.eq(b, sg, ds, hb))
    case Gh.G.opq{t}:
      Equal.sym(Bool, El.Term.is_data(t), False{}, ty.data(t, h))
    case Gh.G.fun{u, es}:
      (hu, _) = h
      Equal.sym(Bool, El.Term.is_data(El.Term.subst(u, Gh.te(es), 0n)), False{}, node.data(u, Gh.te(es), hu))
    case Gh.G.par{k, _, xs, _, _}:
      Equal.sym(Bool, El.Term.is_data(Gh.rt(Gh.xa(xs), k)), False{}, rt.data(Gh.xa(xs), k))
    case Gh.G.thk{u, es}:
      (hu, _) = h
      Equal.sym(Bool, El.Term.is_data(El.Term.subst(u, Gh.te(es), 0n)), False{}, runs.data(u, Gh.te(es), hu))
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}
    case Gh.G.arg{_, _, _}:
      {==}

def fits.eq(p: Bk.Quan, g: Gh.G, -sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> {N.fits(p, Gh.val(sg, g)) == El.Quan.fits(p, Gh.tm(g)) : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      data.eq(g, sg, ds, h)

# Pairs and labels
# ----------------

type TV<-sg: Nm.Trie<Nv.Sig>, -g: Gh.G> is Data:
  TV.tup{r: Bk.Quan, a: Gh.G, b: Gh.G, e: {Gh.G.tup{r, a, b} == g : Gh.G}}
  TV.no{ht: {isT(Gh.tm(g)) == False{} : Bool}, hv: {M.is_tup(Gh.val(sg, g)) == False{} : Bool}}

type LV<-sg: Nm.Trie<Nv.Sig>, -g: Gh.G> is Data:
  LV.lab{j: List<&2, Word(8n)>, e: {Gh.G.lab{j} == g : Gh.G}}
  LV.no{ht: {isL(Gh.tm(g)) == False{} : Bool}, hv: {M.is_lab(Gh.val(sg, g)) == False{} : Bool}}

def tv(g: Gh.G, -sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> TV<sg, g>:
  match g:
    case Gh.G.tup{+r, +a, +b}:
      TV.tup{r, a, b, {==}}
    case Gh.G.opq{t}:
      TV.no{ty.tup(t, h), {==}}
    case Gh.G.fun{u, es}:
      (hu, _) = h
      TV.no{node.tup(u, Gh.te(es), hu), {==}}
    case Gh.G.par{k, _, xs, _, _}:
      TV.no{rt.tup(Gh.xa(xs), k), {==}}
    case Gh.G.thk{u, es}:
      (hu, _) = h
      TV.no{runs.tup(u, Gh.te(es), hu), {==}}
    case Gh.G.lab{_}:
      TV.no{{==}, {==}}
    case Gh.G.rfl{}:
      TV.no{{==}, {==}}
    case Gh.G.bad{_}:
      TV.no{{==}, {==}}
    case Gh.G.ref{_, _}:
      TV.no{{==}, {==}}
    case Gh.G.nil{}:
      TV.no{{==}, {==}}
    case Gh.G.con{_, _, _}:
      TV.no{{==}, {==}}
    case Gh.G.arg{_, _, _}:
      TV.no{{==}, {==}}

def lv(g: Gh.G, -sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> LV<sg, g>:
  match g:
    case Gh.G.lab{+j}:
      LV.lab{j, {==}}
    case Gh.G.opq{t}:
      LV.no{ty.lab(t, h), {==}}
    case Gh.G.fun{u, es}:
      (hu, _) = h
      LV.no{node.lab(u, Gh.te(es), hu), {==}}
    case Gh.G.par{k, _, xs, _, _}:
      LV.no{rt.lab(Gh.xa(xs), k), {==}}
    case Gh.G.thk{u, es}:
      (hu, _) = h
      LV.no{runs.lab(u, Gh.te(es), hu), {==}}
    case Gh.G.rfl{}:
      LV.no{{==}, {==}}
    case Gh.G.tup{_, _, _}:
      LV.no{{==}, {==}}
    case Gh.G.bad{_}:
      LV.no{{==}, {==}}
    case Gh.G.ref{_, _}:
      LV.no{{==}, {==}}
    case Gh.G.nil{}:
      LV.no{{==}, {==}}
    case Gh.G.con{_, _, _}:
      LV.no{{==}, {==}}
    case Gh.G.arg{_, _, _}:
      LV.no{{==}, {==}}

# Spines of a def
# ---------------

# the live arguments are values
def vargs(+ds: List<&2, Bk.Def>, xs: List<&2, El.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{q, x}, rest}:
      vargs(ds, rest) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))

def rt.args(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>) -> {vargs(ds, xs) == El.Eval.vals(ds, Gh.rt(xs, k), True{}) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{q, x}, rest}:
      %rt.args(rest, k, ds) : {vargs(ds, Con{El.Arg{q, x}, rest}) == Bool.and(_, Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})) : Bool}
      {==}

def rt.head(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>) -> {El.Term.head(Gh.rt(xs, k)) == Bk.Term.Ref{k} : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, rest}:
      rt.head(rest, k)

def rt.argl(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>, +ys: List<&2, El.Arg>) -> {El.Term.args(Gh.rt(xs, k), ys) == Gh.rapp(xs, ys) : List<&2, El.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, rest}:
      rt.argl(rest, k, Con{El.Arg{q, x}, ys})

def mt.is(m: Maybe<Bk.Term>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def mt.no(-X: Type, -t: Bk.Term, e: {None{} == Some{t} : Maybe<Bk.Term>}) -> X:
  Empty.absurd(X, (%Equal.sym(Maybe<Bk.Term>, None{}, Some{t}, e) : mt.is(_); Unit{} : Empty))

def mt.get(+d: Bk.Term, m: Maybe<Bk.Term>) -> Bk.Term:
  match m:
    case Some{t}:
      t
    case None{}:
      d

def cw.bod(m: Maybe<Bk.Def>, +v: Bk.Term, +xs: List<&2, El.Arg>, e: {Gh.bod(m) == Some{v} : Maybe<Bk.Term>}) -> {El.Eval.callWalk.def(m, xs) == El.Eval.walk(v, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case Some{Bk.Def{_, _, +w, _}}:
      %Equal.cong(Maybe<Bk.Term>, Bk.Term, z => mt.get(w, z), Some{w}, Some{v}, e) : {El.Eval.walk(w, Nil{}, xs) == El.Eval.walk(_, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}
      {==}
    case None{}:
      mt.no({None{} == El.Eval.walk(v, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}, v, e)

# the walk of a spine of the def k
def rt.walk(+xs: List<&2, El.Arg>, +k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Bk.Def>, h: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.callWalk(ds, Gh.rt(xs, k)) == W.ev(W.WP(v, Nil{}, Gh.rapp(xs, Nil{}))) : Maybe<Maybe<Bk.Term>>}:
  %Equal.sym(Bk.Term, El.Term.head(Gh.rt(xs, k)), Bk.Term.Ref{k}, rt.head(xs, k)) :
    {El.Eval.callWalk.head(ds, _, El.Term.args(Gh.rt(xs, k), Nil{})) == W.ev(W.WP(v, Nil{}, Gh.rapp(xs, Nil{}))) : Maybe<Maybe<Bk.Term>>}
  %Equal.sym(List<&2, El.Arg>, El.Term.args(Gh.rt(xs, k), Nil{}), Gh.rapp(xs, Nil{}), rt.argl(xs, k, Nil{})) :
    {El.Eval.callWalk.head(ds, Bk.Term.Ref{k}, _) == W.ev(W.WP(v, Nil{}, Gh.rapp(xs, Nil{}))) : Maybe<Maybe<Bk.Term>>}
  Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk.def(El.Book.get(ds, k), Gh.rapp(xs, Nil{})), El.Eval.walk(v, Nil{}, Gh.rapp(xs, Nil{})), W.ev(W.WP(v, Nil{}, Gh.rapp(xs, Nil{}))),
    cw.bod(El.Book.get(ds, k), v, Gh.rapp(xs, Nil{}), h), W.wp.eval(v, Nil{}, Gh.rapp(xs, Nil{})))

# a spine whose walk waits is a value
def rt.vl(+xs: List<&2, El.Arg>, +k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Bk.Def>, -u: Bk.Term, -e: List<&2, Bk.Term>, h: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>},
  hw: {W.WP(v, Nil{}, Gh.rapp(xs, Nil{})) == W.WR.waits{u, e} : W.WR}, hv: {vargs(ds, xs) == True{} : Bool}) -> E.Vl(ds, Gh.rt(xs, k)):
  E.as_args(ds, Gh.rt(xs, k), (%rt.args(xs, k, ds) : {_ == True{} : Bool}; hv : {El.Eval.vals(ds, Gh.rt(xs, k), True{}) == True{} : Bool}),
    (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Gh.rt(xs, k)), W.ev(W.WP(v, Nil{}, Gh.rapp(xs, Nil{}))), rt.walk(xs, k, v, ds, h)) : {El.Eval.waits(_) == True{} : Bool};
      (%Equal.sym(W.WR, W.WP(v, Nil{}, Gh.rapp(xs, Nil{})), W.WR.waits{u, e}, hw) : {El.Eval.waits(W.ev(_)) == True{} : Bool}; {==} : {El.Eval.waits(W.ev(W.WP(v, Nil{}, Gh.rapp(xs, Nil{})))) == True{} : Bool})
      : {El.Eval.waits(El.Eval.callWalk(ds, Gh.rt(xs, k))) == True{} : Bool}))

# Full ghosts are values
# ----------------------

def tup.vl(q: Bk.Quan, fa: Bool, fb: Bool, -ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, ha: Gh.Imp(fa, E.Vl(ds, a)), hb: Gh.Imp(fb, E.Vl(ds, b))) ->
  Gh.Imp(Bool.or(Cd.Quan.is_dead(q), fa) && fb, E.Vl(ds, Bk.Term.Tup{q, a, b})):
  match q fa fb:
    case Bk.Quan.Q0{} _ True{}:
      hb
    case Bk.Quan.Q1{} True{} True{}:
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, ha) : {Bool.and(_, El.Eval.vals(ds, b, False{})) == True{} : Bool}
      hb
    case Bk.Quan.Q2{} True{} True{}:
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, ha) : {Bool.and(_, El.Eval.vals(ds, b, False{})) == True{} : Bool}
      hb
    case Bk.Quan.Q0{} _ False{}:
      {==}
    case Bk.Quan.Q1{} False{} _:
      {==}
    case Bk.Quan.Q2{} False{} _:
      {==}
    case Bk.Quan.Q1{} True{} False{}:
      {==}
    case Bk.Quan.Q2{} True{} False{}:
      {==}

# a live part is a value
def lv.or(q: Bk.Quan, fa: Bool, -ds: List<&2, Bk.Def>, -a: Bk.Term, h: {Bool.or(Cd.Quan.is_dead(q), fa) == True{} : Bool}, ha: Gh.Imp(fa, E.Vl(ds, a))) ->
  {Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})) == True{} : Bool}:
  match q fa:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} True{}:
      ha
    case Bk.Quan.Q2{} True{}:
      ha
    case Bk.Quan.Q1{} False{}:
      K.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool}, h)
    case Bk.Quan.Q2{} False{}:
      K.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool}, h)

def VF(g: Gh.G, m: Gh.Md, -ds: List<&2, Bk.Def>) -> Data:
  match m:
    case Gh.Md.val{}:
      Gh.Imp(Gh.full(g), E.Vl(ds, Gh.tm(g)))
    case Gh.Md.env{}:
      Gh.Tt()
    case Gh.Md.args{}:
      {vargs(ds, Gh.xa(g)) == True{} : Bool}

def ref.vl(+k: List<&2, Word(8n)>, +v: Bk.Term, +ds: List<&2, Bk.Def>, hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, h: Sigma<&2, &2, Bk.Term, u => Sigma<&2, &2, List<&2, Bk.Term>, e => {W.WP(v, Nil{}, Nil{}) == W.WR.waits{u, e} : W.WR}>>) -> E.Vl(ds, Bk.Term.Ref{k}):
  (+u, +e, hw) = h
  rt.vl(Nil{}, k, v, ds, u, e, hb, hw, {==})

def vf(g: Gh.G, m: Gh.Md, +ds: List<&2, Bk.Def>, h: Gh.wfm(g, m, ds)) -> VF(g, m, ds):
  match g m:
    case Gh.G.opq{t} Gh.Md.val{}:
      ty.vl(t, ds, h)
    case Gh.G.tup{+q, +a, +b} Gh.Md.val{}:
      (ha, hb) = h
      tup.vl(q, Gh.full(a), Gh.full(b), ds, Gh.tm(a), Gh.tm(b), vf(a, Gh.Md.val{}, ds, ha), vf(b, Gh.Md.val{}, ds, hb))
    case Gh.G.ref{+k, +v} Gh.Md.val{}:
      (hb, hu) = h
      ref.vl(k, v, ds, hb, Kd.wr.wait(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hu)))
    case Gh.G.fun{u, es} Gh.Md.val{}:
      (hu, _) = h
      node.vl(u, ds, Gh.te(es), hu)
    case Gh.G.par{+k, +v, +xs, +u, +e} Gh.Md.val{}:
      ((hb, _), hu, hw, hx) = h
      rt.vl(Gh.xa(xs), k, v, ds, u, e, hb, hw, vf(xs, Gh.Md.args{}, ds, hx))
    case Gh.G.arg{+q, +a, +b} Gh.Md.args{}:
      (hf, ha, hb) = h
      K.and.i(vargs(ds, Gh.xa(b)), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, Gh.tm(a), False{})), vf(b, Gh.Md.args{}, ds, hb), lv.or(q, Gh.full(a), ds, Gh.tm(a), hf, vf(a, Gh.Md.val{}, ds, ha)))
    case Gh.G.lab{_} Gh.Md.val{}:
      {==}
    case Gh.G.rfl{} Gh.Md.val{}:
      {==}
    case Gh.G.bad{_} Gh.Md.val{}:
      {==}
    case Gh.G.thk{_, _} Gh.Md.val{}:
      {==}
    case Gh.G.nil{} Gh.Md.val{}:
      {==}
    case Gh.G.con{_, _, _} Gh.Md.val{}:
      {==}
    case Gh.G.arg{_, _, _} Gh.Md.val{}:
      {==}
    case _ Gh.Md.env{}:
      {==}
    case Gh.G.lab{_} Gh.Md.args{}:
      {==}
    case Gh.G.rfl{} Gh.Md.args{}:
      {==}
    case Gh.G.opq{_} Gh.Md.args{}:
      {==}
    case Gh.G.tup{_, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.bad{_} Gh.Md.args{}:
      {==}
    case Gh.G.ref{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.fun{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.par{_, _, _, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.thk{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.nil{} Gh.Md.args{}:
      {==}
    case Gh.G.con{_, _, _} Gh.Md.args{}:
      {==}

def imp.t(b: Bool, -A: Data, h: Gh.Imp(b, A), e: {b == True{} : Bool}) -> A:
  match b:
    case True{}:
      h
    case False{}:
      K.ff(A, e)

def vl.full(+g: Gh.G, +ds: List<&2, Bk.Def>, h: Gh.wf(g, ds), e: {Gh.full(g) == True{} : Bool}) -> E.Vl(ds, Gh.tm(g)):
  imp.t(Gh.full(g), E.Vl(ds, Gh.tm(g)), vf(g, Gh.Md.val{}, ds, h), e)

def args.full(+R: Gh.G, +ds: List<&2, Bk.Def>, h: Gh.wa(R, ds)) -> {vargs(ds, Gh.xa(R)) == True{} : Bool}:
  vf(R, Gh.Md.args{}, ds, h)
