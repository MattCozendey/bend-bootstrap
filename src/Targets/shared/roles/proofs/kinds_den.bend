# The values of a frame that K has too
# ====================================
#
# For Kinds.law of steps.bend. Drive says of each frame of a right run which frames of K it is (Stack.den of
# ../../../../Compiler/Drive/proofs/den.bend), and what its values are: terms, or lists of terms (Fit). FACT frame: so each level
# of the frame is a term or a list of terms. FACT back: what comes back to a frame that waits for no list is a term.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Code/spec.bend as Ks
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Drive/impl.bend as Dr
import ../../../../Compiler/Drive/proofs/den.bend as D
import ../../../../Compiler/Drive/proofs/rel.bend as R
import ../../../../Compiler/Drive/proofs/run.bend as N
import ../../../../Compiler/Drive/proofs/val_kit.bend as Vk
import ../../../../Compiler/Drive/proofs/val_den.bend as Vd
import ./state.bend as Sa

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# Values
# ------

def term(+v: Fl.Val, +E: D.Env, +x: Cd.Val, h: R.Is(D.Val.den(E, v), x), t: T(Ks.Val.is_term(x))) -> T(Fl.Val.is_term(v)):
  Equal.trans(Bool, Fl.Val.is_term(v), Ks.Val.is_term(x), True{}, Vd.term.of(v, E, x, h), t)

# a list of terms is no term
def list.if(v: Fl.Val, +E: D.Env, +x: Cd.Val, h: R.Is(D.Val.den(E, v), x), t: T(Ks.Val.are_terms(x))) -> T(Sa.Val.is_list(v)):
  match v:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      Vk.con.use(D.Val.den(E, a), D.Val.den(E, b), z => T(Ks.Val.are_terms(z)) -> T(Sa.Val.is_list(Fl.Val.con{a, b})), x, h,
        +y => +z => p => q => +w => Vk.and.i(Fl.Val.is_term(a), Sa.Val.is_list(b), term(a, E, y, p, Vk.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(z), w)), list.if(b, E, z, q, Vk.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(z), w))))(t)
    case Fl.Val.lab{+x0}:
      Vd.no.list(T(Sa.Val.is_list(Fl.Val.lab{x0})), Fl.Val.lab{x0}, E, x, h, t, {==})
    case Fl.Val.rfl{}:
      Vd.no.list(T(Sa.Val.is_list(Fl.Val.rfl{})), Fl.Val.rfl{}, E, x, h, t, {==})
    case Fl.Val.opq{}:
      Vd.no.list(T(Sa.Val.is_list(Fl.Val.opq{})), Fl.Val.opq{}, E, x, h, t, {==})
    case Fl.Val.tup{+x0, +x1, +x2}:
      Vd.no.list(T(Sa.Val.is_list(Fl.Val.tup{x0, x1, x2})), Fl.Val.tup{x0, x1, x2}, E, x, h, t, {==})
    case Fl.Val.ctor{+x0, +x1}:
      Vd.no.list(T(Sa.Val.is_list(Fl.Val.ctor{x0, x1})), Fl.Val.ctor{x0, x1}, E, x, h, t, {==})
    case Fl.Val.nat{+x0}:
      Vd.no.list(T(Sa.Val.is_list(Fl.Val.nat{x0})), Fl.Val.nat{x0}, E, x, h, t, {==})
    case Fl.Val.u32{+x0}:
      Vd.no.list(T(Sa.Val.is_list(Fl.Val.u32{x0})), Fl.Val.u32{x0}, E, x, h, t, {==})
    case Fl.Val.word{+x0, +x1}:
      Vd.no.list(T(Sa.Val.is_list(Fl.Val.word{x0, x1})), Fl.Val.word{x0, x1}, E, x, h, t, {==})
    case Fl.Val.fun{+x0, +x1}:
      Vd.no.list(T(Sa.Val.is_list(Fl.Val.fun{x0, x1})), Fl.Val.fun{x0, x1}, E, x, h, t, {==})
    case Fl.Val.exp{+x0, +x1}:
      Vd.no.list(T(Sa.Val.is_list(Fl.Val.exp{x0, x1})), Fl.Val.exp{x0, x1}, E, x, h, t, {==})
    case Fl.Val.odd{+x0}:
      Vk.no.use(T(Sa.Val.is_list(Fl.Val.odd{x0})), x, h)

def or.r(a: Bool, -b: Bool, h: T(b)) -> T(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# a list that has n values or more, all of terms
def long(n: Nat, x: Cd.Val, +t: T(D.Val.is_long(n, x))) -> T(Ks.Val.are_terms(x)):
  match n x:
    case 0n _:
      t
    case 1n+(+p) Cd.Val.con{+a, +b}:
      Vk.and.i(Ks.Val.is_term(a), Ks.Val.are_terms(b), Vk.and.l(Ks.Val.is_term(a), D.Val.is_long(p, b), t), long(p, b, Vk.and.r(Ks.Val.is_term(a), D.Val.is_long(p, b), t)))
    case 1n+_ Cd.Val.nil{}:
      K.ff(T(Ks.Val.are_terms(Cd.Val.nil{})), t)
    case 1n+_ Cd.Val.lab{+x0}:
      K.ff(T(Ks.Val.are_terms(Cd.Val.lab{x0})), t)
    case 1n+_ Cd.Val.rfl{}:
      K.ff(T(Ks.Val.are_terms(Cd.Val.rfl{})), t)
    case 1n+_ Cd.Val.opq{}:
      K.ff(T(Ks.Val.are_terms(Cd.Val.opq{})), t)
    case 1n+_ Cd.Val.tup{+x0, +x1, +x2}:
      K.ff(T(Ks.Val.are_terms(Cd.Val.tup{x0, x1, x2})), t)
    case 1n+_ Cd.Val.fun{+x0, +x1, +x2}:
      K.ff(T(Ks.Val.are_terms(Cd.Val.fun{x0, x1, x2})), t)
    case 1n+_ Cd.Val.exp{+x0, +x1}:
      K.ff(T(Ks.Val.are_terms(Cd.Val.exp{x0, x1})), t)
    case 1n+_ Cd.Val.pap{+x0, +x1, +x2}:
      K.ff(T(Ks.Val.are_terms(Cd.Val.pap{x0, x1, x2})), t)

# n: what the value is (Fit.of)
def kind(n: Nat, +v: Fl.Val, +E: D.Env, +x: Cd.Val, h: R.Is(D.Val.den(E, v), x), t: T(D.Val.fits(n, x))) -> T(Bool.or(Fl.Val.is_term(v), Sa.Val.is_list(v))):
  match n:
    case 0n:
      %Equal.sym(Bool, Fl.Val.is_term(v), True{}, term(v, E, x, h, t)) : T(Bool.or(_, Sa.Val.is_list(v)))
      {==}
    case 1n+(+p):
      or.r(Fl.Val.is_term(v), Sa.Val.is_list(v), list.if(v, E, x, h, long(1n+p, x, t)))

# the values of a block
def terms(vs: Fl.Val, +E: D.Env, +x: Cd.Val, h: R.Is(D.Val.den(E, vs), x), t: T(Ks.Val.are_terms(x))) -> T(Sa.Levels.are_kinds(vs)):
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      Vk.con.use(D.Val.den(E, a), D.Val.den(E, b), z => T(Ks.Val.are_terms(z)) -> T(Sa.Levels.are_kinds(Fl.Val.con{a, b})), x, h,
        +y => +z => p => q => +w => Vk.and.i(Bool.or(Fl.Val.is_term(a), Sa.Val.is_list(a)), Sa.Levels.are_kinds(b), kind(0n, a, E, y, p, Vk.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(z), w)), terms(b, E, z, q, Vk.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(z), w))))(t)
    case Fl.Val.lab{+x0}:
      Vd.no.list(T(Sa.Levels.are_kinds(Fl.Val.lab{x0})), Fl.Val.lab{x0}, E, x, h, t, {==})
    case Fl.Val.rfl{}:
      Vd.no.list(T(Sa.Levels.are_kinds(Fl.Val.rfl{})), Fl.Val.rfl{}, E, x, h, t, {==})
    case Fl.Val.opq{}:
      Vd.no.list(T(Sa.Levels.are_kinds(Fl.Val.opq{})), Fl.Val.opq{}, E, x, h, t, {==})
    case Fl.Val.tup{+x0, +x1, +x2}:
      Vd.no.list(T(Sa.Levels.are_kinds(Fl.Val.tup{x0, x1, x2})), Fl.Val.tup{x0, x1, x2}, E, x, h, t, {==})
    case Fl.Val.ctor{+x0, +x1}:
      Vd.no.list(T(Sa.Levels.are_kinds(Fl.Val.ctor{x0, x1})), Fl.Val.ctor{x0, x1}, E, x, h, t, {==})
    case Fl.Val.nat{+x0}:
      Vd.no.list(T(Sa.Levels.are_kinds(Fl.Val.nat{x0})), Fl.Val.nat{x0}, E, x, h, t, {==})
    case Fl.Val.u32{+x0}:
      Vd.no.list(T(Sa.Levels.are_kinds(Fl.Val.u32{x0})), Fl.Val.u32{x0}, E, x, h, t, {==})
    case Fl.Val.word{+x0, +x1}:
      Vd.no.list(T(Sa.Levels.are_kinds(Fl.Val.word{x0, x1})), Fl.Val.word{x0, x1}, E, x, h, t, {==})
    case Fl.Val.fun{+x0, +x1}:
      Vd.no.list(T(Sa.Levels.are_kinds(Fl.Val.fun{x0, x1})), Fl.Val.fun{x0, x1}, E, x, h, t, {==})
    case Fl.Val.exp{+x0, +x1}:
      Vd.no.list(T(Sa.Levels.are_kinds(Fl.Val.exp{x0, x1})), Fl.Val.exp{x0, x1}, E, x, h, t, {==})
    case Fl.Val.odd{+x0}:
      Vk.no.use(T(Sa.Levels.are_kinds(Fl.Val.odd{x0})), x, h)

def fit.term(ns: List<&2, Nat>, x: Cd.Val, t: T(D.Vals.fit.of(ns, x)), e: T(Ks.Val.is_term(x))) -> {False{} == True{} : Bool}:
  match ns x:
    case Nil{} Cd.Val.nil{}:
      e
    case Nil{} Cd.Val.con{_, _}:
      e
    case Con{_, _} Cd.Val.nil{}:
      e
    case Con{_, _} Cd.Val.con{_, _}:
      e
    case Nil{} Cd.Val.lab{_}:
      t
    case Con{_, _} Cd.Val.lab{_}:
      t
    case Nil{} Cd.Val.rfl{}:
      t
    case Con{_, _} Cd.Val.rfl{}:
      t
    case Nil{} Cd.Val.opq{}:
      t
    case Con{_, _} Cd.Val.opq{}:
      t
    case Nil{} Cd.Val.tup{_, _, _}:
      t
    case Con{_, _} Cd.Val.tup{_, _, _}:
      t
    case Nil{} Cd.Val.fun{_, _, _}:
      t
    case Con{_, _} Cd.Val.fun{_, _, _}:
      t
    case Nil{} Cd.Val.exp{_, _}:
      t
    case Con{_, _} Cd.Val.exp{_, _}:
      t
    case Nil{} Cd.Val.pap{_, _, _}:
      t
    case Con{_, _} Cd.Val.pap{_, _, _}:
      t

# values that fit are no term
def fit.no(-G: Type, +v: Fl.Val, +ns: List<&2, Nat>, +E: D.Env, +x: Cd.Val, h: R.Is(D.Val.den(E, v), x), t: T(D.Vals.fit.of(ns, x)), e: T(Fl.Val.is_term(v))) -> G:
  K.ff(G, fit.term(ns, x, t, Equal.trans(Bool, Ks.Val.is_term(x), Fl.Val.is_term(v), True{}, Equal.sym(Bool, Fl.Val.is_term(v), Ks.Val.is_term(x), Vd.term.of(v, E, x, h)), e)))

def fits(vs: Fl.Val, +ns: List<&2, Nat>, +E: D.Env, +x: Cd.Val, h: R.Is(D.Val.den(E, vs), x), t: T(D.Vals.fit.of(ns, x))) -> T(Sa.Levels.are_kinds(vs)):
  match vs ns:
    case Fl.Val.nil{} _:
      {==}
    case Fl.Val.con{+a, +b} Con{+n, +rest}:
      Vk.con.use(D.Val.den(E, a), D.Val.den(E, b), z => T(D.Vals.fit.of(Con{n, rest}, z)) -> T(Sa.Levels.are_kinds(Fl.Val.con{a, b})), x, h,
        +y => +z => p => q => +w => Vk.and.i(Bool.or(Fl.Val.is_term(a), Sa.Val.is_list(a)), Sa.Levels.are_kinds(b), kind(n, a, E, y, p, Vk.and.l(D.Val.fits(n, y), D.Vals.fit.of(rest, z), w)), fits(b, rest, E, z, q, Vk.and.r(D.Val.fits(n, y), D.Vals.fit.of(rest, z), w))))(t)
    case Fl.Val.con{+a, +b} Nil{}:
      Vk.con.use(D.Val.den(E, a), D.Val.den(E, b), z => T(D.Vals.fit.of(Nil{}, z)) -> T(Sa.Levels.are_kinds(Fl.Val.con{a, b})), x, h, +y => +z => p => q => w => K.ff(T(Sa.Levels.are_kinds(Fl.Val.con{a, b})), w))(t)
    case Fl.Val.lab{+x0} _:
      fit.no(T(Sa.Levels.are_kinds(Fl.Val.lab{x0})), Fl.Val.lab{x0}, ns, E, x, h, t, {==})
    case Fl.Val.rfl{} _:
      fit.no(T(Sa.Levels.are_kinds(Fl.Val.rfl{})), Fl.Val.rfl{}, ns, E, x, h, t, {==})
    case Fl.Val.opq{} _:
      fit.no(T(Sa.Levels.are_kinds(Fl.Val.opq{})), Fl.Val.opq{}, ns, E, x, h, t, {==})
    case Fl.Val.tup{+x0, +x1, +x2} _:
      fit.no(T(Sa.Levels.are_kinds(Fl.Val.tup{x0, x1, x2})), Fl.Val.tup{x0, x1, x2}, ns, E, x, h, t, {==})
    case Fl.Val.ctor{+x0, +x1} _:
      fit.no(T(Sa.Levels.are_kinds(Fl.Val.ctor{x0, x1})), Fl.Val.ctor{x0, x1}, ns, E, x, h, t, {==})
    case Fl.Val.nat{+x0} _:
      fit.no(T(Sa.Levels.are_kinds(Fl.Val.nat{x0})), Fl.Val.nat{x0}, ns, E, x, h, t, {==})
    case Fl.Val.u32{+x0} _:
      fit.no(T(Sa.Levels.are_kinds(Fl.Val.u32{x0})), Fl.Val.u32{x0}, ns, E, x, h, t, {==})
    case Fl.Val.word{+x0, +x1} _:
      fit.no(T(Sa.Levels.are_kinds(Fl.Val.word{x0, x1})), Fl.Val.word{x0, x1}, ns, E, x, h, t, {==})
    case Fl.Val.fun{+x0, +x1} _:
      fit.no(T(Sa.Levels.are_kinds(Fl.Val.fun{x0, x1})), Fl.Val.fun{x0, x1}, ns, E, x, h, t, {==})
    case Fl.Val.exp{+x0, +x1} _:
      fit.no(T(Sa.Levels.are_kinds(Fl.Val.exp{x0, x1})), Fl.Val.exp{x0, x1}, ns, E, x, h, t, {==})
    case Fl.Val.odd{+x0} _:
      Vk.no.use(T(Sa.Levels.are_kinds(Fl.Val.odd{x0})), x, h)

def vals(l: D.Fit, +vs: Fl.Val, +E: D.Env, +x: Cd.Val, h: R.Is(D.Val.den(E, vs), x), t: T(D.Vals.fit(l, x))) -> T(Sa.Levels.are_kinds(vs)):
  match l:
    case D.Fit.terms{}:
      terms(vs, E, x, h, t)
    case D.Fit.of{_, +ns}:
      fits(vs, ns, E, x, h, t)

# Frames
# ------

def Fs() -> Data:
  List<&2, Cd.Frame>

def when.use(ok: Bool, -v: Unit -> Maybe<&2, Fs()>, -gs: Fs(), h: {D.Frame.when(ok, v) == Some{gs} : Maybe<&2, Fs()>}) -> T(ok):
  match ok:
    case True{}:
      {==}
    case False{}:
      Vk.none.some(Fs(), T(False{}), gs, h)

def frame.of(t: Maybe<&2, Dr.Tpl>, xs: Maybe<&2, Cd.Val>, kf: Maybe<&2, Fs()>, +kd: List<&2, Cd.Def>, +l: D.Fit, +vs: Fl.Val, +E: D.Env, -gs: Fs(), e: {D.Val.den(E, vs) == xs : Maybe<&2, Cd.Val>}, h: {D.Frame.den(t, kd, l, vs, xs, kf) == Some{gs} : Maybe<&2, Fs()>}) -> T(Sa.Levels.are_kinds(vs)):
  match t xs kf:
    case Some{Dr.Tpl{Fl.Way.frame{}, +b, +t2, _}} Some{+ys} Some{+g}:
      vals(l, vs, E, ys, e, Vk.and.l(D.Vals.fit(l, ys), D.Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs}),
        when.use(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs})), u => D.Holds.frames(D.Frame.den.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), g), ys, g), gs, h)))
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} Some{_} None{}:
      Vk.none.some(Fs(), T(Sa.Levels.are_kinds(vs)), gs, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} None{} _:
      Vk.none.some(Fs(), T(Sa.Levels.are_kinds(vs)), gs, h)
    case Some{Dr.Tpl{Fl.Way.run{}, _, _, _}} _ _:
      Vk.none.some(Fs(), T(Sa.Levels.are_kinds(vs)), gs, h)
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}} _ _:
      Vk.none.some(Fs(), T(Sa.Levels.are_kinds(vs)), gs, h)
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}} _ _:
      Vk.none.some(Fs(), T(Sa.Levels.are_kinds(vs)), gs, h)
    case None{} _ _:
      Vk.none.some(Fs(), T(Sa.Levels.are_kinds(vs)), gs, h)

# FACT: the first frame of a stack that K has
def frame(+E: D.Env, +g: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, -kf: Fs(), h: {D.Stack.den(E, Con{Fl.Frame{g, vs}, fs}) == Some{kf} : Maybe<&2, Fs()>}) -> T(Sa.Levels.are_kinds(vs)):
  frame.of(D.Spec.at(E, g), D.Val.den(E, vs), D.Stack.den(E, fs), D.Env.defs(E), D.Fn.gets(E, g), vs, E, kf, {==}, h)
