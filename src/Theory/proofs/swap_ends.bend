import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ../ends.bend as En
import ./typed_data.bend as TD
import ./run_type_gen.bend as RG
import ./run_value_form.bend as VF
import ./run_value.bend as VL
import ./run_live.bend as RL
import ./swap_subst.bend as SS
import ./swap_rule.bend as SR
import ./swap_moves.bend as SM
import ./swap_walk.bend as SW
import ./swap_vals.bend as SV
import ./swap_step.bend as SP
import ./swap_back.bend as SB

# A swapped term that ends is a value
# ===================================
#
# The swapped term has no type; the term that it comes from has one.

# Values
# ------

# a typed value that goes to x2
type Val<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -x2: Bk.Term, -D: Bk.Term> is Data:
  Val{y: Bk.Term, p: TD.TypedD<ds, Nil{}, y, D>, g: {RL.Term.good(y, ds) == True{} : Bool}, v: {Ev.Eval.vals(ds, y, False{}) == True{} : Bool}, w: Sw.Swap<rs, y, x2>}

def val.of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -rs: List<&2, Sw.Rule>, -x: Bk.Term, -x2: Bk.Term, +D: Bk.Term, +px: TD.TypedD<ds, Nil{}, x, D>, r: SV.Settled<ds, rs, x, x2, False{}>) -> Val<ds, rs, x2, D>:
  match r:
    case SV.Settled{+y, m, g, w, v, _}:
      Val{y, SM.moves_type(ds, book, x, y, m, D, px), g, v, w}

def val(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, +x: Bk.Term, +x2: Bk.Term, +D: Bk.Term, +px: TD.TypedD<ds, Nil{}, x, D>, +gx: {RL.Term.good(x, ds) == True{} : Bool}, +c2: {Th.Term.is_closed(x2, 0n) == True{} : Bool}, +sx: Sw.Swap<rs, x, x2>, +v2: {Ev.Eval.vals(es, x2, False{}) == True{} : Bool}) -> Val<ds, rs, x2, D>:
  val.of(ds, book, rs, x, x2, D, px, SV.settle(ds, book, live, short, rs, hold, es, defs, rc, x, x2, sx, x, {==}, x2, {==}, False{}, D, px, gx, c2, v2))

def type_form(z: Bk.Term, h: {Sw.Term.is_type(z) == True{} : Bool}) -> {VF.Term.form(z) == 1n : Nat}:
  match z:
    case Bk.Term.Var{+z0}:
      K.ff({VF.Term.form(Bk.Term.Var{z0}) == 1n : Nat}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({VF.Term.form(Bk.Term.Ref{z0}) == 1n : Nat}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({VF.Term.form(Bk.Term.Ann{z0, z1}) == 1n : Nat}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({VF.Term.form(Bk.Term.Let{z0, z1, z2}) == 1n : Nat}, h)
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      K.ff({VF.Term.form(Bk.Term.Min{z0, z1}) == 1n : Nat}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({VF.Term.form(Bk.Term.Lam{z0, z1}) == 1n : Nat}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({VF.Term.form(Bk.Term.App{z0, z1, z2}) == 1n : Nat}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({VF.Term.form(Bk.Term.Tup{z0, z1, z2}) == 1n : Nat}, h)
    case Bk.Term.Prj{+z0}:
      K.ff({VF.Term.form(Bk.Term.Prj{z0}) == 1n : Nat}, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      K.ff({VF.Term.form(Bk.Term.Lab{z0}) == 1n : Nat}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({VF.Term.form(Bk.Term.Mat{z0, z1, z2}) == 1n : Nat}, h)
    case Bk.Term.Efq{}:
      K.ff({VF.Term.form(Bk.Term.Efq{}) == 1n : Nat}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      K.ff({VF.Term.form(Bk.Term.Rfl{}) == 1n : Nat}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({VF.Term.form(Bk.Term.Rwt{z0, z1, z2}) == 1n : Nat}, h)

def type_former(z: Bk.Term, h: {Sw.Term.is_type(z) == True{} : Bool}) -> {Ev.Term.is_former(z) == True{} : Bool}:
  match z:
    case Bk.Term.Var{+z0}:
      K.ff({Ev.Term.is_former(Bk.Term.Var{z0}) == True{} : Bool}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({Ev.Term.is_former(Bk.Term.Ref{z0}) == True{} : Bool}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Ev.Term.is_former(Bk.Term.Ann{z0, z1}) == True{} : Bool}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Ev.Term.is_former(Bk.Term.Let{z0, z1, z2}) == True{} : Bool}, h)
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Ev.Term.is_former(Bk.Term.Min{z0, z1}) == True{} : Bool}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({Ev.Term.is_former(Bk.Term.Lam{z0, z1}) == True{} : Bool}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({Ev.Term.is_former(Bk.Term.App{z0, z1, z2}) == True{} : Bool}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({Ev.Term.is_former(Bk.Term.Tup{z0, z1, z2}) == True{} : Bool}, h)
    case Bk.Term.Prj{+z0}:
      K.ff({Ev.Term.is_former(Bk.Term.Prj{z0}) == True{} : Bool}, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      K.ff({Ev.Term.is_former(Bk.Term.Lab{z0}) == True{} : Bool}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({Ev.Term.is_former(Bk.Term.Mat{z0, z1, z2}) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({Ev.Term.is_former(Bk.Term.Efq{}) == True{} : Bool}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      K.ff({Ev.Term.is_former(Bk.Term.Rfl{}) == True{} : Bool}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Ev.Term.is_former(Bk.Term.Rwt{z0, z1, z2}) == True{} : Bool}, h)

# a former of a function type takes an argument
def fun_form(+ds: List<&2, Bk.Def>, +z: Bk.Term, +q: Bk.Quan, +D: Bk.Term, +E: Bk.Term, p: TD.TypedD<ds, Nil{}, z, Bk.Term.All{q, D, E}>, f: {Ev.Term.is_former(z) == True{} : Bool}) -> {VF.Term.form(z) == 2n : Nat}:
  VF.form_kind(ds, Bk.Term.All{q, D, E}, VF.Term.form(z), 1n, {==}, VF.form_gen(z, ds, Bk.Term.All{q, D, E}, f, RG.gen(ds, Nil{}, z, Bk.Term.All{q, D, E}, p, Bk.Term.All{q, D, E}, {==})))

def no_type(-J: Type, +ds: List<&2, Bk.Def>, +z: Bk.Term, +q: Bk.Quan, +D: Bk.Term, +E: Bk.Term, p: TD.TypedD<ds, Nil{}, z, Bk.Term.All{q, D, E}>, +h: {Sw.Term.is_type(z) == True{} : Bool}) -> J:
  VF.apart(J, 1n, 2n, {==}, Equal.trans(Nat, 1n, VF.Term.form(z), 2n, Equal.sym(Nat, VF.Term.form(z), 1n, type_form(z, h)), fun_form(ds, z, q, D, E, p, type_former(z, h))), {==})

def pair.in(-rs: List<&2, Sw.Rule>, +q: Bk.Quan, +r: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -x2: Bk.Term, l: {Ev.Quan.live(q) == True{} : Bool}, h: SB.Paired<rs, r, a, b, x2>) -> VL.PairArg<q, x2>:
  match h:
    case SB.Paired{+a2, +b2, e, _, _}:
      VL.PairArg{l, VF.IsTup{r, a2, b2, e}}

def pair.up(-rs: List<&2, Sw.Rule>, +q: Bk.Quan, +y: Bk.Term, -x2: Bk.Term, w: Sw.Swap<rs, y, x2>, h: VL.PairArg<q, y>) -> VL.PairArg<q, x2>:
  match h:
    case VL.PairArg{l, VF.IsTup{+r, +a, +b, +e}}:
      pair.in(rs, q, r, a, b, x2, l, SB.tup(rs, y, x2, w, r, a, b, e))

def label.up(-rs: List<&2, Sw.Rule>, +q: Bk.Quan, +y: Bk.Term, -x2: Bk.Term, w: Sw.Swap<rs, y, x2>, h: VL.LabelArg<q, y>) -> VL.LabelArg<q, x2>:
  match h:
    case VL.LabelArg{l, +k, +e}:
      VL.LabelArg{l, k, SB.lab(rs, y, x2, w, k, e)}

def quan.up(-rs: List<&2, Sw.Rule>, +y: Bk.Term, -x2: Bk.Term, w: Sw.Swap<rs, y, x2>, h: VL.Quan<y>) -> VL.Quan<x2>:
  match h:
    case VL.Quan{+q, +e}:
      VL.Quan{q, SB.lab(rs, y, x2, w, Ev.Quan.name(q), e)}

# Calls
# -----

def call.runs(+ds: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +t: Bk.Term, +k: List<&2, Word(8n)>, +ys: List<&2, Ev.Arg>, +ys2: List<&2, Ev.Arg>, +e2: {t == Ev.Term.spine(ys2, Bk.Term.Ref{k}) : Bk.Term}, ar: SW.Passes(rs, ys, ys2), h: {VL.Walk.is(Ev.Eval.callWalk.head(ds, Bk.Term.Ref{k}, ys)) == True{} : Bool}, x: SV.Body<ds, rs, es, k>) -> {VL.Walk.is(Ev.Eval.callWalk(es, t)) == True{} : Bool}:
  match x:
    case SV.Body{+n, +T, +v, +o, +eg, +n2, +T2, +v2, +o2, +eh, w, _}:
      %Equal.sym(Bk.Term, t, Ev.Term.spine(ys2, Bk.Term.Ref{k}), e2) : {VL.Walk.is(Ev.Eval.callWalk(es, _)) == True{} : Bool}
      %Equal.sym(Maybe<Maybe<Bk.Term>>, Ev.Eval.callWalk(es, Ev.Term.spine(ys2, Bk.Term.Ref{k})), Ev.Eval.walk(v2, Nil{}, ys2), SV.call_walk(es, ys2, k, n2, T2, v2, o2, eh)) : {VL.Walk.is(_) == True{} : Bool}
      SB.walk_is(rs, v, v2, w, v, {==}, v2, {==}, Nil{}, Nil{}, ys, ys2, Unit{}, SB.args_of(rs, ys, ys2, ar), (%eg : {VL.Walk.is(Ev.Eval.callWalk.def(_, ys)) == True{} : Bool}; h))

def call.waits(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, s, T>, +va: {Ev.Eval.vals(es, t, True{}) == True{} : Bool}, ends: {Ev.Eval.call(es, t) == None{} : Maybe<Bk.Term>}, x: SV.Settled<ds, rs, s, t, True{}>) -> {Ev.Eval.waits(Ev.Eval.callWalk(es, t)) == True{} : Bool}:
  match x:
    case SV.Settled{+s2, m, +g, _, +v, SV.Called{+k, +ys, +ys2, +e1, +e2, ar}}:
      VL.call_waits.at(Ev.Eval.vals(es, t, True{}), Ev.Eval.callWalk(es, t), va,
        call.runs(ds, rs, es, t, k, ys, ys2, e2, ar,
          VL.call_runs.head(Bk.Term.Ref{k}, ds, book, live, ys, T, (%e1 : TD.TypedD<ds, Nil{}, _, T>; SM.moves_type(ds, book, s, s2, m, T, p)),
            (%SR.args_spine(ys, Bk.Term.Ref{k}) : {VL.Args.vals(_, ds) == True{} : Bool}; VL.args_vals(Ev.Term.spine(ys, Bk.Term.Ref{k}), ds, Nil{}, (%e1 : {Ev.Eval.vals(ds, _, True{}) == True{} : Bool}; v), {==})), {==}),
          SV.body(ds, live, rs, es, defs, k, SV.alive_head(ys, Bk.Term.Ref{k}, ds, (%e1 : {A.Term.alive(_, ds, Nil{}) == True{} : Bool}; RL.good.a(s2, ds, g))))),
        ends)

# where no call is left, the call waits
def call(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, +s: Bk.Term, +t: Bk.Term, +T: Bk.Term, +w: Sw.Swap<rs, s, t>, +p: TD.TypedD<ds, Nil{}, s, T>, +g: {RL.Term.good(s, ds) == True{} : Bool}, +ct: {Th.Term.is_closed(t, 0n) == True{} : Bool}, +va: {Ev.Eval.vals(es, t, True{}) == True{} : Bool}, ends: {Ev.Eval.call(es, t) == None{} : Maybe<Bk.Term>}) -> {Ev.Eval.waits(Ev.Eval.callWalk(es, t)) == True{} : Bool}:
  call.waits(ds, book, live, short, rs, hold, es, defs, rc, s, t, T, p, va, ends, SV.settle(ds, book, live, short, rs, hold, es, defs, rc, s, t, w, s, {==}, t, {==}, True{}, T, p, g, ct, va))

# Applications
# ------------

def app_at(+f2: Bk.Term, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +q: Bk.Quan, +x2: Bk.Term, +z: Bk.Term, +y: Bk.Term, +D: Bk.Term, +E: Bk.Term, hz: SM.Front(rs, z, f2), +pz: TD.TypedD<ds, Nil{}, z, Bk.Term.All{q, D, E}>, +py: TD.TypedD<ds, Nil{}, y, D>, +vy: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, y, False{})) == True{} : Bool}, sy: Sw.Swap<rs, y, x2>, +cf: {Th.Term.is_closed(f2, 0n) == True{} : Bool}, +vf: {Ev.Eval.vals(es, f2, False{}) == True{} : Bool}, +vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, x2, False{})) == True{} : Bool}, r: {Ev.Eval.redex(es, q, f2, x2) == None{} : Maybe<Bk.Term>},
    cv: @+va: {Ev.Eval.vals(es, Bk.Term.App{q, f2, x2}, True{}) == True{} : Bool} -> @r: {Ev.Eval.call(es, Bk.Term.App{q, f2, x2}) == None{} : Maybe<Bk.Term>} -> {Ev.Eval.waits(Ev.Eval.callWalk(es, Bk.Term.App{q, f2, x2})) == True{} : Bool}) -> {Ev.Eval.vals(es, Bk.Term.App{q, f2, x2}, False{}) == True{} : Bool}:
  match f2:
    case Bk.Term.Var{+z0}:
      K.lt.zero({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Var{z0}, x2}, False{}) == True{} : Bool}, z0, cf)
    case Bk.Term.Ref{+z0}:
      +va = {K.and.i(Ev.Eval.vals(es, Bk.Term.Ref{z0}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, x2, False{})), {==}, vx) : {Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Ref{z0}, x2}, True{}) == True{} : Bool}}
      K.and.i(Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Ref{z0}, x2}, True{}), Ev.Eval.waits(Ev.Eval.callWalk(es, Bk.Term.App{q, Bk.Term.Ref{z0}, x2})), va, cv(va, r))
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Ann{z0, z1}, x2}, False{}) == True{} : Bool}, vf)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, x2}, False{}) == True{} : Bool}, vf)
    case Bk.Term.Typ{+z0}:
      no_type({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Typ{z0}, x2}, False{}) == True{} : Bool}, ds, z, q, D, E, pz, hz)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Min{z0, z1}, x2}, False{}) == True{} : Bool}, vf)
    case Bk.Term.All{+z0, +z1, +z2}:
      no_type({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.All{z0, z1, z2}, x2}, False{}) == True{} : Bool}, ds, z, q, D, E, pz, hz)
    case Bk.Term.Lam{+z0, +z1}:
      (+f, h1) = hz
      (+ez, _) = h1
      VL.redex_if({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Lam{z0, z1}, x2}, False{}) == True{} : Bool}, Ev.Quan.binds(z0, q, x2), Ev.Term.inst(z1, x2), SB.binds(rs, z0, q, y, x2, sy, VL.binds(ds, book, live, z0, f, q, y, D, E, py, vy, RG.gen(ds, Nil{}, Bk.Term.Lam{z0, f}, Bk.Term.All{q, D, E}, (%ez : TD.TypedD<ds, Nil{}, _, Bk.Term.All{q, D, E}>; pz), Bk.Term.All{q, D, E}, {==}))), r)
    case Bk.Term.App{+z0, +z1, +z2}:
      +va = {K.and.i(Ev.Eval.vals(es, Bk.Term.App{z0, z1, z2}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, x2, False{})), K.and.l(Ev.Eval.vals(es, Bk.Term.App{z0, z1, z2}, True{}), Ev.Eval.waits(Ev.Eval.callWalk(es, Bk.Term.App{z0, z1, z2})), vf), vx) : {Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x2}, True{}) == True{} : Bool}}
      K.and.i(Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x2}, True{}), Ev.Eval.waits(Ev.Eval.callWalk(es, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x2})), va, cv(va, r))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      no_type({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Sig{z0, z1, z2}, x2}, False{}) == True{} : Bool}, ds, z, q, D, E, pz, hz)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      (+a, h1) = hz
      (+b, h2) = h1
      (+ez, _) = h2
      VF.apart({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, x2}, False{}) == True{} : Bool}, 3n, 2n, {==}, fun_form(ds, Bk.Term.Tup{z0, a, b}, q, D, E, (%ez : TD.TypedD<ds, Nil{}, _, Bk.Term.All{q, D, E}>; pz), {==}), {==})
    case Bk.Term.Prj{+z0}:
      (+h, h1) = hz
      (+ez, _) = h1
      VL.redex_prj({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Prj{z0}, x2}, False{}) == True{} : Bool}, es, z0, q, x2, r, pair.up(rs, q, y, x2, sy, VL.pair(ds, book, live, h, q, y, D, E, py, vy, RG.gen(ds, Nil{}, Bk.Term.Prj{h}, Bk.Term.All{q, D, E}, (%ez : TD.TypedD<ds, Nil{}, _, Bk.Term.All{q, D, E}>; pz), Bk.Term.All{q, D, E}, {==}))))
    case Bk.Term.Enu{+z0}:
      no_type({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Enu{z0}, x2}, False{}) == True{} : Bool}, ds, z, q, D, E, pz, hz)
    case Bk.Term.Lab{+z0}:
      +ez = {hz : {z == Bk.Term.Lab{z0} : Bk.Term}}
      VF.apart({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Lab{z0}, x2}, False{}) == True{} : Bool}, 4n, 2n, {==}, fun_form(ds, Bk.Term.Lab{z0}, q, D, E, (%ez : TD.TypedD<ds, Nil{}, _, Bk.Term.All{q, D, E}>; pz), {==}), {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      (+h, h1) = hz
      (+m, h2) = h1
      (+ez, _) = h2
      VL.redex_mat({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, x2}, False{}) == True{} : Bool}, es, z0, z1, z2, q, x2, r, label.up(rs, q, y, x2, sy, VL.label(ds, book, live, z0, h, m, q, y, D, E, py, vy, RG.gen(ds, Nil{}, Bk.Term.Mat{z0, h, m}, Bk.Term.All{q, D, E}, (%ez : TD.TypedD<ds, Nil{}, _, Bk.Term.All{q, D, E}>; pz), Bk.Term.All{q, D, E}, {==}))))
    case Bk.Term.Efq{}:
      +ez = {hz : {z == Bk.Term.Efq{} : Bk.Term}}
      VL.no_label(ds, book, live, {Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Efq{}, x2}, False{}) == True{} : Bool}, q, y, D, E, py, vy, RG.gen(ds, Nil{}, Bk.Term.Efq{}, Bk.Term.All{q, D, E}, (%ez : TD.TypedD<ds, Nil{}, _, Bk.Term.All{q, D, E}>; pz), Bk.Term.All{q, D, E}, {==}))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      no_type({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Eql{z0, z1, z2}, x2}, False{}) == True{} : Bool}, ds, z, q, D, E, pz, hz)
    case Bk.Term.Rfl{}:
      +ez = {hz : {z == Bk.Term.Rfl{} : Bk.Term}}
      VF.apart({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Rfl{}, x2}, False{}) == True{} : Bool}, 5n, 2n, {==}, fun_form(ds, Bk.Term.Rfl{}, q, D, E, (%ez : TD.TypedD<ds, Nil{}, _, Bk.Term.All{q, D, E}>; pz), {==}), {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Ev.Eval.vals(es, Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, x2}, False{}) == True{} : Bool}, vf)

def app_go(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, +q: Bk.Quan, +f2: Bk.Term, +x2: Bk.Term, +s: Bk.Term, +T: Bk.Term, +w: Sw.Swap<rs, s, Bk.Term.App{q, f2, x2}>, +p: TD.TypedD<ds, Nil{}, s, T>, +g: {RL.Term.good(s, ds) == True{} : Bool}, +ct: {Th.Term.is_closed(Bk.Term.App{q, f2, x2}, 0n) == True{} : Bool}, +f: Bk.Term, +x: Bk.Term, +D: Bk.Term, +E: Bk.Term, +pf: TD.TypedD<ds, Nil{}, f, Bk.Term.All{q, D, E}>, +px: TD.TypedD<ds, Nil{}, x, D>, +vf: {Ev.Eval.vals(es, f2, False{}) == True{} : Bool}, +vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(es, x2, False{})) == True{} : Bool}, r: {Ev.Eval.redex(es, q, f2, x2) == None{} : Maybe<Bk.Term>}, h: SM.Pushed<ds, rs, f, f2>, k: SV.Kept<ds, rs, q, x, x2>) -> {Ev.Eval.vals(es, Bk.Term.App{q, f2, x2}, False{}) == True{} : Bool}:
  match h k:
    case SM.Pushed{+z, mz, _, hz} SV.Kept{+y, my, _, _, sy, v, _}:
      app_at(f2, ds, book, live, rs, es, q, x2, z, y, D, E, hz, SM.moves_type(ds, book, f, z, mz, Bk.Term.All{q, D, E}, pf), SM.moves_type(ds, book, x, y, my, D, px), SV.when_or(q, Ev.Eval.vals(ds, y, False{}), v), sy, K.and.l(Th.Term.is_closed(f2, 0n), Th.Term.is_closed(x2, 0n), ct), vf, vx, r,
        (va => r1 => call(ds, book, live, short, rs, hold, es, defs, rc, s, Bk.Term.App{q, f2, x2}, T, w, p, g, ct, va, r1)))

def app_of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, +q: Bk.Quan, +f2: Bk.Term, +x2: Bk.Term, +s: Bk.Term, +T: Bk.Term, +w: Sw.Swap<rs, s, Bk.Term.App{q, f2, x2}>, +p: TD.TypedD<ds, Nil{}, s, T>, +g: {RL.Term.good(s, ds) == True{} : Bool}, +ct: {Th.Term.is_closed(Bk.Term.App{q, f2, x2}, 0n) == True{} : Bool}, +y: SP.OpenApp<ds, rs, s, q, f2, x2>, e: VL.AppEnds<Ev.Eval.vals(es, f2, False{}), q, Ev.Eval.vals(es, x2, False{}), Ev.Eval.redex(es, q, f2, x2)>) -> {Ev.Eval.vals(es, Bk.Term.App{q, f2, x2}, False{}) == True{} : Bool}:
  match y e:
    case SP.OpenApp{+f, +x, +D, +E, _, _, +pf, +px, +gf, +cx, +ax, +sf, +sx} VL.AppEnds{+vf, +vx, r}:
      app_go(ds, book, live, short, rs, hold, es, defs, rc, q, f2, x2, s, T, w, p, g, ct, f, x, D, E, pf, px, vf, vx, r, SM.push(ds, book, live, short, rs, hold, f, f2, sf, f, {==}, Bk.Term.All{q, D, E}, pf, gf),
        SV.part(q, ds, rs, es, x, x2, D, px, cx, ax, sx, SV.or_when(q, Ev.Eval.vals(es, x2, False{}), vx), (p1 => g1 => v1 => SV.settle(ds, book, live, short, rs, hold, es, defs, rc, x, x2, sx, x, {==}, x2, {==}, False{}, D, p1, g1, K.and.r(Th.Term.is_closed(f2, 0n), Th.Term.is_closed(x2, 0n), ct), v1))))

def app_dead(sf: Maybe<Bk.Term>, vf: Bool, -sx: Maybe<Bk.Term>, -vx: Bool, -f: Bk.Term, +x: Bk.Term, -r: Maybe<Bk.Term>, ends: {Ev.Eval.step.app(Bk.Quan.Q0{}, f, x, sf, vf, False{}, sx, vx, r) == None{} : Maybe<Bk.Term>}, ihf: @e: {sf == None{} : Maybe<Bk.Term>} -> {vf == True{} : Bool}) -> VL.AppEnds<vf, Bk.Quan.Q0{}, vx, r>:
  match sf vf:
    case Some{+u} _:
      VL.some_none(VL.AppEnds<vf, Bk.Quan.Q0{}, vx, r>, Bk.Term.App{Bk.Quan.Q0{}, u, x}, ends)
    case None{} False{}:
      K.ff(VL.AppEnds<False{}, Bk.Quan.Q0{}, vx, r>, ihf({==}))
    case None{} True{}:
      VL.AppEnds{{==}, {==}, ends}

def app_ends(q: Bk.Quan, +ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, -s: Bk.Term, +f2: Bk.Term, +x2: Bk.Term, y: SP.OpenApp<ds, rs, s, q, f2, x2>, ends: {Ev.Eval.step(es, Bk.Term.App{q, f2, x2}) == None{} : Maybe<Bk.Term>}, rf: @+s: Bk.Term -> @+T: Bk.Term -> @+w: Sw.Swap<rs, s, f2> -> @+p: TD.TypedD<ds, Nil{}, s, T> -> @+g: {RL.Term.good(s, ds) == True{} : Bool} -> @ends: {Ev.Eval.step(es, f2) == None{} : Maybe<Bk.Term>} -> {Ev.Eval.vals(es, f2, False{}) == True{} : Bool}, rx: @+s: Bk.Term -> @+T: Bk.Term -> @+w: Sw.Swap<rs, s, x2> -> @+p: TD.TypedD<ds, Nil{}, s, T> -> @+g: {RL.Term.good(s, ds) == True{} : Bool} -> @ends: {Ev.Eval.step(es, x2) == None{} : Maybe<Bk.Term>} -> {Ev.Eval.vals(es, x2, False{}) == True{} : Bool}) -> VL.AppEnds<Ev.Eval.vals(es, f2, False{}), q, Ev.Eval.vals(es, x2, False{}), Ev.Eval.redex(es, q, f2, x2)>:
  match q:
    case Bk.Quan.Q0{}:
      match y:
        case SP.OpenApp{+f, +x, +D, +E, _, _, +pf, +px, +gf, +cx, +ax, +sf, +sx}:
          app_dead(Ev.Eval.step(es, f2), Ev.Eval.vals(es, f2, False{}), Ev.Eval.step(es, x2), Ev.Eval.vals(es, x2, False{}), f2, x2, Ev.Eval.redex(es, Bk.Quan.Q0{}, f2, x2), ends, rf(f, Bk.Term.All{Bk.Quan.Q0{}, D, E}, sf, pf, gf))
    case Bk.Quan.Q1{}:
      match y:
        case SP.OpenApp{+f, +x, +D, +E, _, _, +pf, +px, +gf, +cx, +ax, +sf, +sx}:
          VL.app_ends(Ev.Eval.step(es, f2), Ev.Eval.vals(es, f2, False{}), True{}, Ev.Eval.step(es, x2), Ev.Eval.vals(es, x2, False{}), Bk.Quan.Q1{}, f2, x2, Ev.Eval.redex(es, Bk.Quan.Q1{}, f2, x2), {==}, ends, rf(f, Bk.Term.All{Bk.Quan.Q1{}, D, E}, sf, pf, gf), rx(x, D, sx, px, RL.good.of(x, ds, cx, ax)))
    case Bk.Quan.Q2{}:
      match y:
        case SP.OpenApp{+f, +x, +D, +E, _, _, +pf, +px, +gf, +cx, +ax, +sf, +sx}:
          VL.app_ends(Ev.Eval.step(es, f2), Ev.Eval.vals(es, f2, False{}), True{}, Ev.Eval.step(es, x2), Ev.Eval.vals(es, x2, False{}), Bk.Quan.Q2{}, f2, x2, Ev.Eval.redex(es, Bk.Quan.Q2{}, f2, x2), {==}, ends, rf(f, Bk.Term.All{Bk.Quan.Q2{}, D, E}, sf, pf, gf), rx(x, D, sx, px, RL.good.of(x, ds, cx, ax)))

# Other terms
# -----------

def let_data(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, +D: Bk.Term, -v2: Bk.Term, pd: TD.TypedD<ds, Nil{}, D, Th.Term.T2()>, y: Val<ds, rs, v2, D>) -> {Ev.Quan.fits(Bk.Quan.Q2{}, v2) == True{} : Bool}:
  match y:
    case Val{+y1, py, _, vy, w}:
      SB.fits(rs, Bk.Quan.Q2{}, y1, v2, w, VL.fits(ds, book, live, Bk.Quan.Q2{}, y1, D, pd, py, vy))

def let_val(q: Bk.Quan, -J: Type, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +v2: Bk.Term, +f2: Bk.Term, +cv2: {Th.Term.is_closed(v2, 0n) == True{} : Bool}, y: SP.OpenLet<ds, rs, s, q, v2, f2>, ends: {Ev.Eval.step(es, Bk.Term.Let{q, v2, f2}) == None{} : Maybe<Bk.Term>}, rv: @+s: Bk.Term -> @+T: Bk.Term -> @+w: Sw.Swap<rs, s, v2> -> @+p: TD.TypedD<ds, Nil{}, s, T> -> @+g: {RL.Term.good(s, ds) == True{} : Bool} -> @ends: {Ev.Eval.step(es, v2) == None{} : Maybe<Bk.Term>} -> {Ev.Eval.vals(es, v2, False{}) == True{} : Bool}) -> J:
  match q:
    case Bk.Quan.Q0{}:
      VL.some_none(J, Ev.Term.inst(f2, v2), ends)
    case Bk.Quan.Q1{}:
      match y:
        case SP.OpenLet{+v, +f, +D, _, _, +pv, +pd, +cv, +av, _, _, _, +sv, _}:
          VL.let_ends(J, True{}, Ev.Eval.step(es, v2), Ev.Eval.vals(es, v2, False{}), Ev.Quan.fits(Bk.Quan.Q1{}, v2), Bk.Quan.Q1{}, v2, f2, {==}, ends, rv(v, D, sv, pv, RL.good.of(v, ds, cv, av)), (h => {==}))
    case Bk.Quan.Q2{}:
      match y:
        case SP.OpenLet{+v, +f, +D, _, _, +pv, +pd, +cv, +av, _, _, _, +sv, _}:
          VL.let_ends(J, True{}, Ev.Eval.step(es, v2), Ev.Eval.vals(es, v2, False{}), Ev.Quan.fits(Bk.Quan.Q2{}, v2), Bk.Quan.Q2{}, v2, f2, {==}, ends, rv(v, D, sv, pv, RL.good.of(v, ds, cv, av)), (h => let_data(ds, book, live, rs, D, v2, pd, val(ds, book, live, short, rs, hold, es, defs, rc, v, v2, D, pv, RL.good.of(v, ds, cv, av), cv2, sv, h))))

def tup_val(q: Bk.Quan, +ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, -s: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, y: SP.OpenTup<ds, rs, s, q, a2, b2>, ends: {Ev.Eval.step(es, Bk.Term.Tup{q, a2, b2}) == None{} : Maybe<Bk.Term>}, ra: @+s: Bk.Term -> @+T: Bk.Term -> @+w: Sw.Swap<rs, s, a2> -> @+p: TD.TypedD<ds, Nil{}, s, T> -> @+g: {RL.Term.good(s, ds) == True{} : Bool} -> @ends: {Ev.Eval.step(es, a2) == None{} : Maybe<Bk.Term>} -> {Ev.Eval.vals(es, a2, False{}) == True{} : Bool}, rb: @+s: Bk.Term -> @+T: Bk.Term -> @+w: Sw.Swap<rs, s, b2> -> @+p: TD.TypedD<ds, Nil{}, s, T> -> @+g: {RL.Term.good(s, ds) == True{} : Bool} -> @ends: {Ev.Eval.step(es, b2) == None{} : Maybe<Bk.Term>} -> {Ev.Eval.vals(es, b2, False{}) == True{} : Bool}) -> {Ev.Eval.vals(es, Bk.Term.Tup{q, a2, b2}, False{}) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      match y:
        case SP.OpenTup{+a, +b, +D, +E, _, _, +pa, +pb, +ca, +aa, +gb, +sa, +sb}:
          VL.tup_b_ends(Ev.Eval.step(es, b2), Ev.Eval.vals(es, b2, False{}), Bk.Quan.Q0{}, a2, ends, rb(b, E, sb, pb, gb))
    case Bk.Quan.Q1{}:
      match y:
        case SP.OpenTup{+a, +b, +D, +E, _, _, +pa, +pb, +ca, +aa, +gb, +sa, +sb}:
          VL.tup_ends(True{}, Ev.Eval.step(es, a2), Ev.Eval.vals(es, a2, False{}), Ev.Eval.step(es, b2), Ev.Eval.vals(es, b2, False{}), Bk.Quan.Q1{}, a2, b2, ends, ra(a, D, sa, pa, RL.good.of(a, ds, ca, aa)), rb(b, E, sb, pb, gb))
    case Bk.Quan.Q2{}:
      match y:
        case SP.OpenTup{+a, +b, +D, +E, _, _, +pa, +pb, +ca, +aa, +gb, +sa, +sb}:
          VL.tup_ends(True{}, Ev.Eval.step(es, a2), Ev.Eval.vals(es, a2, False{}), Ev.Eval.step(es, b2), Ev.Eval.vals(es, b2, False{}), Bk.Quan.Q2{}, a2, b2, ends, ra(a, D, sa, pa, RL.good.of(a, ds, ca, aa)), rb(b, E, sb, pb, gb))

def quan(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, -a2: Bk.Term, y: Val<ds, rs, a2, Bk.Term.Enu{Th.Names.quans()}>) -> VL.Quan<a2>:
  match y:
    case Val{+y1, +py, _, vy, w}:
      quan.up(rs, y1, a2, w, VL.quan_of(y1, VF.is_lab(ds, book, live, y1, Th.Names.quans(), py, vy)))

def min_val(-J: Type, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +ca: {Th.Term.is_closed(a2, 0n) == True{} : Bool}, +cb: {Th.Term.is_closed(b2, 0n) == True{} : Bool}, y: SP.OpenMin<ds, rs, s, a2, b2>, ends: {Ev.Eval.step(es, Bk.Term.Min{a2, b2}) == None{} : Maybe<Bk.Term>}, ra: @+s: Bk.Term -> @+T: Bk.Term -> @+w: Sw.Swap<rs, s, a2> -> @+p: TD.TypedD<ds, Nil{}, s, T> -> @+g: {RL.Term.good(s, ds) == True{} : Bool} -> @ends: {Ev.Eval.step(es, a2) == None{} : Maybe<Bk.Term>} -> {Ev.Eval.vals(es, a2, False{}) == True{} : Bool}, rb: @+s: Bk.Term -> @+T: Bk.Term -> @+w: Sw.Swap<rs, s, b2> -> @+p: TD.TypedD<ds, Nil{}, s, T> -> @+g: {RL.Term.good(s, ds) == True{} : Bool} -> @ends: {Ev.Eval.step(es, b2) == None{} : Maybe<Bk.Term>} -> {Ev.Eval.vals(es, b2, False{}) == True{} : Bool}) -> J:
  match y:
    case SP.OpenMin{+a, +b, _, _, +pa, +pb, +ga, +gb, +sa, +sb}:
      VL.min_ends(J, Ev.Eval.step(es, a2), Ev.Eval.vals(es, a2, False{}), Ev.Eval.step(es, b2), Ev.Eval.vals(es, b2, False{}), a2, b2, ends, ra(a, Bk.Term.Enu{Th.Names.quans()}, sa, pa, ga), rb(b, Bk.Term.Enu{Th.Names.quans()}, sb, pb, gb),
        (h => quan(ds, book, live, rs, a2, val(ds, book, live, short, rs, hold, es, defs, rc, a, a2, Bk.Term.Enu{Th.Names.quans()}, pa, ga, ca, sa, h))), (h => quan(ds, book, live, rs, b2, val(ds, book, live, short, rs, hold, es, defs, rc, b, b2, Bk.Term.Enu{Th.Names.quans()}, pb, gb, cb, sb, h))))

def refl(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -rs: List<&2, Sw.Rule>, -e2: Bk.Term, +a: Bk.Term, +b: Bk.Term, +D: Bk.Term, y: Val<ds, rs, e2, Bk.Term.Eql{a, b, D}>) -> {e2 == Bk.Term.Rfl{} : Bk.Term}:
  match y:
    case Val{+y1, +py, _, vy, w}:
      SB.rfl(rs, y1, e2, w, Unit{}, VF.is_rfl(ds, book, live, y1, a, b, D, py, vy))

def rwt_val(-J: Type, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, -s: Bk.Term, +e2: Bk.Term, +P2: Bk.Term, +f2: Bk.Term, +ce: {Th.Term.is_closed(e2, 0n) == True{} : Bool}, y: SP.OpenRwt<ds, rs, s, e2, f2>, ends: {Ev.Eval.step(es, Bk.Term.Rwt{e2, P2, f2}) == None{} : Maybe<Bk.Term>}, re: @+s: Bk.Term -> @+T: Bk.Term -> @+w: Sw.Swap<rs, s, e2> -> @+p: TD.TypedD<ds, Nil{}, s, T> -> @+g: {RL.Term.good(s, ds) == True{} : Bool} -> @ends: {Ev.Eval.step(es, e2) == None{} : Maybe<Bk.Term>} -> {Ev.Eval.vals(es, e2, False{}) == True{} : Bool}) -> J:
  match y:
    case SP.OpenRwt{+e, _, _, +a, +b, +D, _, _, +pe, +ge, _, _, +se, _}:
      VL.cast_ends(J, Ev.Eval.step(es, e2), Ev.Eval.vals(es, e2, False{}), e2, P2, f2, ends, re(e, Bk.Term.Eql{a, b, D}, se, pe, ge), (h => refl(ds, book, live, rs, e2, a, b, D, val(ds, book, live, short, rs, hold, es, defs, rc, e, e2, Bk.Term.Eql{a, b, D}, pe, ge, ce, se, h))))

# The induction
# -------------

def value(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +es: List<&2, Bk.Def>, +defs: Sw.Defs.Swapped(rs, es, ds), +rc: {SS.Rules.closed(rs) == True{} : Bool}, +t: Bk.Term, +s: Bk.Term, +T: Bk.Term, +w: Sw.Swap<rs, s, t>, +p: TD.TypedD<ds, Nil{}, s, T>, +g: {RL.Term.good(s, ds) == True{} : Bool}, +ct: {Th.Term.is_closed(t, 0n) == True{} : Bool}, ends: {Ev.Eval.step(es, t) == None{} : Maybe<Bk.Term>}) -> {Ev.Eval.vals(es, t, False{}) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      K.lt.zero({Ev.Eval.vals(es, Bk.Term.Var{z0}, False{}) == True{} : Bool}, z0, ct)
    case Bk.Term.Ref{+z0}:
      call(ds, book, live, short, rs, hold, es, defs, rc, s, Bk.Term.Ref{z0}, T, w, p, g, ct, {==}, ends)
    case Bk.Term.Ann{+z0, +z1}:
      VL.some_none({Ev.Eval.vals(es, Bk.Term.Ann{z0, z1}, False{}) == True{} : Bool}, z0, ends)
    case Bk.Term.Let{+z0, +z1, +z2}:
      let_val(z0, {Ev.Eval.vals(es, Bk.Term.Let{z0, z1, z2}, False{}) == True{} : Bool}, ds, book, live, short, rs, hold, es, defs, rc, s, z1, z2, K.and.l(Th.Term.is_closed(z1, 0n), Th.Term.is_closed(z2, 1n), ct), SP.open_let(ds, book, live, short, rs, hold, s, T, p, z0, z1, z2, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Let{z0, z1, z2}, w, s, {==}, T, p, g)), ends, (s1 => T1 => w1 => p1 => g1 => e1 => value(ds, book, live, short, rs, hold, es, defs, rc, z1, s1, T1, w1, p1, g1, K.and.l(Th.Term.is_closed(z1, 0n), Th.Term.is_closed(z2, 1n), ct), e1)))
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      min_val({Ev.Eval.vals(es, Bk.Term.Min{z0, z1}, False{}) == True{} : Bool}, ds, book, live, short, rs, hold, es, defs, rc, s, z0, z1, K.and.l(Th.Term.is_closed(z0, 0n), Th.Term.is_closed(z1, 0n), ct), K.and.r(Th.Term.is_closed(z0, 0n), Th.Term.is_closed(z1, 0n), ct), SP.open_min(ds, book, live, short, rs, hold, s, T, p, z0, z1, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Min{z0, z1}, w, s, {==}, T, p, g)), ends, (s1 => T1 => w1 => p1 => g1 => e1 => value(ds, book, live, short, rs, hold, es, defs, rc, z0, s1, T1, w1, p1, g1, K.and.l(Th.Term.is_closed(z0, 0n), Th.Term.is_closed(z1, 0n), ct), e1)), (s1 => T1 => w1 => p1 => g1 => e1 => value(ds, book, live, short, rs, hold, es, defs, rc, z1, s1, T1, w1, p1, g1, K.and.r(Th.Term.is_closed(z0, 0n), Th.Term.is_closed(z1, 0n), ct), e1)))
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      +op = {SP.open_app(ds, book, live, short, rs, hold, s, T, p, z0, z1, z2, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.App{z0, z1, z2}, w, s, {==}, T, p, g)) : SP.OpenApp<ds, rs, s, z0, z1, z2>}
      app_of(ds, book, live, short, rs, hold, es, defs, rc, z0, z1, z2, s, T, w, p, g, ct, op, app_ends(z0, ds, rs, es, s, z1, z2, op, ends, (s1 => T1 => w1 => p1 => g1 => e1 => value(ds, book, live, short, rs, hold, es, defs, rc, z1, s1, T1, w1, p1, g1, K.and.l(Th.Term.is_closed(z1, 0n), Th.Term.is_closed(z2, 0n), ct), e1)), (s1 => T1 => w1 => p1 => g1 => e1 => value(ds, book, live, short, rs, hold, es, defs, rc, z2, s1, T1, w1, p1, g1, K.and.r(Th.Term.is_closed(z1, 0n), Th.Term.is_closed(z2, 0n), ct), e1))))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      tup_val(z0, ds, rs, es, s, z1, z2, SP.open_tup(ds, book, live, short, rs, hold, s, T, p, z0, z1, z2, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Tup{z0, z1, z2}, w, s, {==}, T, p, g)), ends, (s1 => T1 => w1 => p1 => g1 => e1 => value(ds, book, live, short, rs, hold, es, defs, rc, z1, s1, T1, w1, p1, g1, K.and.l(Th.Term.is_closed(z1, 0n), Th.Term.is_closed(z2, 0n), ct), e1)), (s1 => T1 => w1 => p1 => g1 => e1 => value(ds, book, live, short, rs, hold, es, defs, rc, z2, s1, T1, w1, p1, g1, K.and.r(Th.Term.is_closed(z1, 0n), Th.Term.is_closed(z2, 0n), ct), e1)))
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      rwt_val({Ev.Eval.vals(es, Bk.Term.Rwt{z0, z1, z2}, False{}) == True{} : Bool}, ds, book, live, short, rs, hold, es, defs, rc, s, z0, z1, z2, K.and.l(Th.Term.is_closed(z0, 0n), Th.Term.is_closed(z1, 2n), K.and.l(Bool.and(Th.Term.is_closed(z0, 0n), Th.Term.is_closed(z1, 2n)), Th.Term.is_closed(z2, 0n), ct)), SP.open_rwt(ds, book, live, short, rs, hold, s, T, p, z0, z2, z1, SM.push(ds, book, live, short, rs, hold, s, Bk.Term.Rwt{z0, z1, z2}, w, s, {==}, T, p, g)), ends, (s1 => T1 => w1 => p1 => g1 => e1 => value(ds, book, live, short, rs, hold, es, defs, rc, z0, s1, T1, w1, p1, g1, K.and.l(Th.Term.is_closed(z0, 0n), Th.Term.is_closed(z1, 2n), K.and.l(Bool.and(Th.Term.is_closed(z0, 0n), Th.Term.is_closed(z1, 2n)), Th.Term.is_closed(z2, 0n), ct)), e1)))
