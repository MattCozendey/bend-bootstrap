# Facts: a value of a type that holds no array holds no array
# ===========================================================
#
# LAW (no_array): in a typed and live book ds, a closed live term x of a type T with Type.may_array(Types.of(ds), T) ==
# False ends, wherever Eval ends it, at a value that is not an array: a label that is not ALeaf or ANode, {==}, or a pair
# whose two parts have types that hold no array either. So, part by part, no ALeaf or ANode is ever in it.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/claims.bend as Cl
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/run_type_conv.bend as RC
import ../../../Theory/proofs/run_type_fits.bend as RF
import ../../../Theory/proofs/run_type.bend as RT
import ../../../Theory/proofs/run_value.bend as V
import ../../../Theory/proofs/run_value_form.bend as VF
import ../../../Theory/proofs/run_rewrite.bend as RW
import ../../Flow/impl.bend as Fw
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../shared/wasm/kit.bend as K
import ../impl.bend as F
import ./types_order.bend as O
import ./types_mono.bend as M
import ./types_subst.bend as Su
import ./types_step.bend as S
import ./types_table.bend as Tb

# What a value that holds no array is
# -----------------------------------

type Free<-ds: List<&2, Bk.Def>, -tab: Nm.Trie<F.Fam>, -w: Bk.Term> is Data:
  # a label that is not ALeaf or ANode
  Free.lab{k: List<&2, Word(8n)>, e: {w == Bk.Term.Lab{k} : Bk.Term}, h: {F.Labels.hold(Con{k, Nil{}}) == False{} : Bool}}
  Free.rfl{e: {w == Bk.Term.Rfl{} : Bk.Term}}
  # a pair whose parts have types that hold no array
  Free.tup{
    r: Bk.Quan,
    a: Bk.Term,
    b: Bk.Term,
    A: Bk.Term,
    B: Bk.Term,
    e: {w == Bk.Term.Tup{r, a, b} : Bk.Term},
    pa: TD.TypedD<ds, Nil{}, a, A>,
    ha: {F.Type.may_array(tab, A) == False{} : Bool},
    pb: TD.TypedD<ds, Nil{}, b, B>,
    hb: {F.Type.may_array(tab, B) == False{} : Bool}
  }

# Bools
# -----

def or.false.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def or.false.r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

# x below y, where y is False
def hle.false(x: Bool, -y: Bool, h: {O.Hold.le(x, y) == True{} : Bool}, g: {y == False{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%g : {O.Hold.le(True{}, _) == True{} : Bool}; h))
    case False{}:
      {==}

def labels.at(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +eb: {Sd.Name.is_eq(j, k) == b : Bool}, hk: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool},
  +hl: {F.Labels.hold(Con{j, rest}) == False{} : Bool}, rec: {Th.Names.has(rest, k) == True{} : Bool} -> {F.Labels.hold(Con{k, Nil{}}) == False{} : Bool}) -> {F.Labels.hold(Con{k, Nil{}}) == False{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, eb) : {F.Labels.hold(Con{_, Nil{}}) == False{} : Bool}
      %Equal.sym(Bool, Bool.or(Bool.or(Sd.Name.is_eq(j, Fw.Name.leaf()), Sd.Name.is_eq(j, Fw.Name.node())), False{}), Bool.or(Sd.Name.is_eq(j, Fw.Name.leaf()), Sd.Name.is_eq(j, Fw.Name.node())), K.or.f(Bool.or(Sd.Name.is_eq(j, Fw.Name.leaf()), Sd.Name.is_eq(j, Fw.Name.node())))) : {_ == False{} : Bool}
      or.false.l(Bool.or(Sd.Name.is_eq(j, Fw.Name.leaf()), Sd.Name.is_eq(j, Fw.Name.node())), F.Labels.hold(rest), hl)
    case False{}:
      rec(hk)

# a label of ks, where no label of ks is ALeaf or ANode
def labels.one(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, hk: {Th.Names.has(ks, k) == True{} : Bool}, +hl: {F.Labels.hold(ks) == False{} : Bool}) -> {F.Labels.hold(Con{k, Nil{}}) == False{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({F.Labels.hold(Con{k, Nil{}}) == False{} : Bool}, hk)
    case Con{+j, +rest}:
      labels.at(Sd.Name.is_eq(j, k), j, k, rest, {==}, hk, hl, h => labels.one(rest, k, h, or.false.r(Bool.or(Sd.Name.is_eq(j, Fw.Name.leaf()), Sd.Name.is_eq(j, Fw.Name.node())), F.Labels.hold(rest), hl)))

# The forms of a value
# --------------------

def free.typ(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +T: Bk.Term, -C: Bk.Term, -g: Bk.Term, +hc: {F.Arg.hold(F.Arg.of(C, Nil{}, Nil{}, tab)) == False{} : Bool}, rt: RC.RunTyp<ds, g, C>) -> Free<ds, tab, w>:
  match rt:
    case RC.RunTyp{+g2, _, +eu}:
      K.ft(Free<ds, tab, w>, (%eu : {F.Arg.hold(F.Arg.of(_, Nil{}, Nil{}, tab)) == False{} : Bool}; hc))
def free.all(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +T: Bk.Term, -C: Bk.Term, -q: Bk.Quan, -A0: Bk.Term, -B0: Bk.Term, +hc: {F.Arg.hold(F.Arg.of(C, Nil{}, Nil{}, tab)) == False{} : Bool}, rt: RC.RunAll<ds, q, A0, B0, C>) -> Free<ds, tab, w>:
  match rt:
    case RC.RunAll{+A2, +B2, _, _, +eu}:
      K.ft(Free<ds, tab, w>, (%eu : {F.Arg.hold(F.Arg.of(_, Nil{}, Nil{}, tab)) == False{} : Bool}; hc))
def free.parts(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +q: Bk.Quan, +A2: Bk.Term, +B2: Bk.Term, +e: {w == Bk.Term.Tup{r, a, b} : Bk.Term}, +hA: {F.Arg.hold(F.Arg.of(A2, Nil{}, Nil{}, tab)) == False{} : Bool}, +hB: {F.Arg.hold(F.Arg.of(B2, Nil{}, Con{F.Arg.top(), Nil{}}, tab)) == False{} : Bool}, y: RT.Parts<ds, Nil{}, r, a, b, q, A2, B2>) -> Free<ds, tab, w>:
  match y:
    case RT.Parts{_, pa, pb}:
      Free.tup{r, a, b, A2, Ev.Term.inst(B2, a), e, pa, hA, pb, hle.false(F.Arg.hold(F.Arg.of(Ev.Term.inst(B2, a), Nil{}, Nil{}, tab)), F.Arg.hold(F.Arg.of(B2, Nil{}, Con{F.Arg.top(), Nil{}}, tab)), O.le.hold(F.Arg.of(Ev.Term.inst(B2, a), Nil{}, Nil{}, tab), F.Arg.of(B2, Nil{}, Con{F.Arg.top(), Nil{}}, tab), O.le.trans(F.Arg.of(Ev.Term.inst(B2, a), Nil{}, Nil{}, tab), F.Arg.of(B2, Nil{}, Con{F.Arg.of(a, Nil{}, Nil{}, tab), Nil{}}, tab), F.Arg.of(B2, Nil{}, Con{F.Arg.top(), Nil{}}, tab), Su.subst(B2, a, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, tab, {==}, {==}, {==}), M.mono(B2, Nil{}, Nil{}, Con{F.Arg.of(a, Nil{}, Nil{}, tab), Nil{}}, Con{F.Arg.top(), Nil{}}, tab, {==}, O.env.con(F.Arg.of(a, Nil{}, Nil{}, tab), F.Arg.top(), Nil{}, Nil{}, {==}, {==})))), hB)}
def free.tup(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +q: Bk.Quan, +A2: Bk.Term, +B2: Bk.Term, +pw: TD.TypedD<ds, Nil{}, w, Bk.Term.Sig{q, A2, B2}>, +hA: {F.Arg.hold(F.Arg.of(A2, Nil{}, Nil{}, tab)) == False{} : Bool}, +hB: {F.Arg.hold(F.Arg.of(B2, Nil{}, Con{F.Arg.top(), Nil{}}, tab)) == False{} : Bool}, it: VF.IsTup<w>) -> Free<ds, tab, w>:
  match it:
    case VF.IsTup{+r, +a, +b, +e}:
      free.parts(ds, book, live, tab, w, v, r, a, b, q, A2, B2, e, hA, hB, RT.parts(ds, Nil{}, r, a, b, q, A2, B2, (%e : TD.TypedD<ds, Nil{}, _, Bk.Term.Sig{q, A2, B2}>; pw)))
def free.sig(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +T: Bk.Term, +C: Bk.Term, +q0: Bk.Quan, -A0: Bk.Term, -B0: Bk.Term, +pw: TD.TypedD<ds, Nil{}, w, T>, +pa: MF.Run<ds, T, C>, +hc: {F.Arg.hold(F.Arg.of(C, Nil{}, Nil{}, tab)) == False{} : Bool}, rt: RC.RunSig<ds, q0, A0, B0, C>) -> Free<ds, tab, w>:
  match rt:
    case RC.RunSig{+A2, +B2, _, _, +eu}:
      free.tup(ds, book, live, tab, w, v, q0, A2, B2, (%eu : TD.TypedD<ds, Nil{}, w, _>; TD.TypedD.conv{T, pw, TD.FitsD.conv{TD.ConvD{C, pa, MF.Run.refl{{==}}}}}),
        or.false.l(F.Arg.hold(F.Arg.of(A2, Nil{}, Nil{}, tab)), F.Arg.hold(F.Arg.of(B2, Nil{}, Con{F.Arg.top(), Nil{}}, tab)), (%eu : {F.Arg.hold(F.Arg.of(_, Nil{}, Nil{}, tab)) == False{} : Bool}; hc)),
        or.false.r(F.Arg.hold(F.Arg.of(A2, Nil{}, Nil{}, tab)), F.Arg.hold(F.Arg.of(B2, Nil{}, Con{F.Arg.top(), Nil{}}, tab)), (%eu : {F.Arg.hold(F.Arg.of(_, Nil{}, Nil{}, tab)) == False{} : Bool}; hc)),
        VF.is_tup(ds, book, live, w, q0, A2, B2, (%eu : TD.TypedD<ds, Nil{}, w, _>; TD.TypedD.conv{T, pw, TD.FitsD.conv{TD.ConvD{C, pa, MF.Run.refl{{==}}}}}), v))
def free.lab(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +js: List<&2, List<&2, Word(8n)>>, +hl: {F.Labels.hold(js) == False{} : Bool}, il: VF.IsLab<w, js>) -> Free<ds, tab, w>:
  match il:
    case VF.IsLab{+k, hk, +e}:
      Free.lab{k, e, labels.one(js, k, hk, hl)}
def free.enu(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +T: Bk.Term, +C: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +pw: TD.TypedD<ds, Nil{}, w, T>, +pa: MF.Run<ds, T, C>, +hc: {F.Arg.hold(F.Arg.of(C, Nil{}, Nil{}, tab)) == False{} : Bool}, rt: RC.RunEnu<ds, ks, C>) -> Free<ds, tab, w>:
  match rt:
    case RC.RunEnu{+eu}:
      free.lab(ds, book, live, tab, w, v, ks, (%eu : {F.Arg.hold(F.Arg.of(_, Nil{}, Nil{}, tab)) == False{} : Bool}; hc), VF.is_lab(ds, book, live, w, ks, (%eu : TD.TypedD<ds, Nil{}, w, _>; TD.TypedD.conv{T, pw, TD.FitsD.conv{TD.ConvD{C, pa, MF.Run.refl{{==}}}}}), v))
def free.eql(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +T: Bk.Term, +C: Bk.Term, -a0: Bk.Term, -b0: Bk.Term, -A0: Bk.Term, +pw: TD.TypedD<ds, Nil{}, w, T>, +pa: MF.Run<ds, T, C>, rt: RC.RunEql<ds, a0, b0, A0, C>) -> Free<ds, tab, w>:
  match rt:
    case RC.RunEql{+a2, +b2, +T2, _, _, _, +eu}:
      Free.rfl{VF.is_rfl(ds, book, live, w, a2, b2, T2, (%eu : TD.TypedD<ds, Nil{}, w, _>; TD.TypedD.conv{T, pw, TD.FitsD.conv{TD.ConvD{C, pa, MF.Run.refl{{==}}}}}), v)}
def free.at(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +T: Bk.Term, Y: Bk.Term, -k: Nat, +ek: {RC.kind(Y) == 1n+k : Nat}, +C: Bk.Term, +pw: TD.TypedD<ds, Nil{}, w, T>, +pa: MF.Run<ds, T, C>, pb: MF.Run<ds, Y, C>, +hc: {F.Arg.hold(F.Arg.of(C, Nil{}, Nil{}, tab)) == False{} : Bool}) -> Free<ds, tab, w>:
  match Y:
    case Bk.Term.Typ{+g}:
      free.typ(ds, book, live, tab, w, v, T, C, g, hc, RC.run_typ(ds, Bk.Term.Typ{g}, C, pb, g, {==}))
    case Bk.Term.All{+q, +A0, +B0}:
      free.all(ds, book, live, tab, w, v, T, C, q, A0, B0, hc, RC.run_all(ds, Bk.Term.All{q, A0, B0}, C, pb, q, A0, B0, {==}))
    case Bk.Term.Sig{+q, +A0, +B0}:
      free.sig(ds, book, live, tab, w, v, T, C, q, A0, B0, pw, pa, hc, RC.run_sig(ds, Bk.Term.Sig{q, A0, B0}, C, pb, q, A0, B0, {==}))
    case Bk.Term.Enu{+ks}:
      free.enu(ds, book, live, tab, w, v, T, C, ks, pw, pa, hc, RC.run_enu(ds, Bk.Term.Enu{ks}, C, pb, ks, {==}))
    case Bk.Term.Eql{+a0, +b0, +A0}:
      free.eql(ds, book, live, tab, w, v, T, C, a0, b0, A0, pw, pa, RC.run_eql(ds, Bk.Term.Eql{a0, b0, A0}, C, pb, a0, b0, A0, {==}))
    case Bk.Term.Var{_}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Ref{_}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Ann{_, _}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Let{_, _, _}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Min{_, _}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Lam{_, _}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.App{_, _, _}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Tup{_, _, _}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Prj{_}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Lab{_}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Mat{_, _, _}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Efq{}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Rfl{}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
    case Bk.Term.Rwt{_, _, _}:
      K.zero.succ(Free<ds, tab, w>, k, ek)
def free.conv(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +hs: {S.Defs.sound(ds, tab) == True{} : Bool}, +T: Bk.Term, +Y: Bk.Term, -k: Nat, +ek: {RC.kind(Y) == 1n+k : Nat}, +pw: TD.TypedD<ds, Nil{}, w, T>, +h: {F.Arg.hold(F.Arg.of(T, Nil{}, Nil{}, tab)) == False{} : Bool}, c: TD.ConvD<ds, T, Y>) -> Free<ds, tab, w>:
  match c:
    case TD.ConvD{+C, +pa, pb}:
      free.at(ds, book, live, tab, w, v, T, Y, k, ek, C, pw, pa, pb, hle.false(F.Arg.hold(F.Arg.of(C, Nil{}, Nil{}, tab)), F.Arg.hold(F.Arg.of(T, Nil{}, Nil{}, tab)), O.le.hold(F.Arg.of(C, Nil{}, Nil{}, tab), F.Arg.of(T, Nil{}, Nil{}, tab), S.run(ds, T, C, pa, tab, hs, T, {==}, C, {==})), h))
def free.kinded(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +hs: {S.Defs.sound(ds, tab) == True{} : Bool}, +T: Bk.Term, -k: Nat, +pw: TD.TypedD<ds, Nil{}, w, T>, +h: {F.Arg.hold(F.Arg.of(T, Nil{}, Nil{}, tab)) == False{} : Bool}, kd: RF.Kinded<ds, T, k>) -> Free<ds, tab, w>:
  match kd:
    case RF.Kinded{+Y, c, +ek}:
      free.conv(ds, book, live, tab, w, v, hs, T, Y, k, ek, pw, h, c)
def free.form(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +hs: {S.Defs.sound(ds, tab) == True{} : Bool}, +T: Bk.Term, +pw: TD.TypedD<ds, Nil{}, w, T>, +h: {F.Arg.hold(F.Arg.of(T, Nil{}, Nil{}, tab)) == False{} : Bool}, f: VF.Form<ds, T, VF.Term.form(w)>) -> Free<ds, tab, w>:
  match f:
    case VF.Form{+U, +k, fit, +eU, _}:
      free.kinded(ds, book, live, tab, w, v, hs, T, k, pw, h, RF.fits_kind(ds, U, T, fit, U, {==}, U, k, TD.ConvD.refl(ds, U), eU))
# a value of a type that holds no array, in a table that says of each def no less than its body
def free(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +tab: Nm.Trie<F.Fam>, +w: Bk.Term, +v: {Ev.Eval.vals(ds, w, False{}) == True{} : Bool}, +hs: {S.Defs.sound(ds, tab) == True{} : Bool}, +T: Bk.Term, +pw: TD.TypedD<ds, Nil{}, w, T>, +h: {F.Arg.hold(F.Arg.of(T, Nil{}, Nil{}, tab)) == False{} : Bool}) -> Free<ds, tab, w>:
  free.form(ds, book, live, tab, w, v, hs, T, pw, h, VF.form(ds, book, live, w, T, pw, v))

# The law
# -------

def ran(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -x: Bk.Term, +T: Bk.Term, +w: Bk.Term, +h: {F.Type.may_array(F.Types.of(ds), T) == False{} : Bool},
  +stop: {Ev.Eval.step(ds, w) == None{} : Maybe<Bk.Term>}, r: RW.Ran<ds, x, w, T>) -> Free<ds, F.Types.of(ds), w>:
  match r:
    case RW.Ran{_, +pw}:
      free(ds, book, live, F.Types.of(ds), w, V.value()(ds, book, live, w, T, pw, stop), Tb.types.sound(ds), T, pw, h)

# LAW: where Eval ends a closed live term x of a type that holds no array, at w, w is a label that is not ALeaf or ANode,
# {==}, or a pair whose parts have types that hold no array
def no_array(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +x: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, x, T>, +l: {Cl.Term.is_live(ds, x) == True{} : Bool},
  +h: {F.Type.may_array(F.Types.of(ds), T) == False{} : Bool}, +n: Nat, +w: Bk.Term, e: {Ev.Eval.steps(n, ds, x) == Some{w} : Maybe<Bk.Term>}, +stop: {Ev.Eval.step(ds, w) == None{} : Maybe<Bk.Term>}) -> Free<ds, F.Types.of(ds), w>:
  ran(ds, book, live, x, T, w, h, stop, RW.ran(n, ds, book, live, x, w, T, p, l, e))
