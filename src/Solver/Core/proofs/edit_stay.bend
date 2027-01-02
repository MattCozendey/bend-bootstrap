import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_check.bend as Ck
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ./terms.bend as Te

# What does not go
# ================
#
# The defs of the names ks name only names of ks. When no name of ks is among the ones that go first (g), each name of
# ks that a part has stays in this part.

def Defs() -> Data:
  List<&2, Bk.Def>

def Closed(+f: Defs(), +ks: R.Names()) -> Data:
  K.Yes(Te.within.keep(f, ks))

def safe_all(f: Defs(), +ps: R.Names(), +ks: R.Names(), h: Closed(f, ks)) -> Sp.Every(Bk.Def, D.Defs.keep(f, ps), d => Lf.Safe(ks, d)):
  match f:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      +t2 = Te.and.within(T, ks, v)
      +t1 = Th.Names.has(ks, k)
      {\{True: \{True: eb2 => h3 => (+h2 = h3; +l = K.and.l(t2, Te.within.keep(r, ks), h2); Sp.And{(%Equal.sym(Bool, t1, True{}, eb2) : Lf.Safe.if(_, T, v, ks); Sp.And{K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), l), K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), l)}), safe_all(r, ps, ks, K.and.r(t2, Te.within.keep(r, ks), h2))}); \{False: eb2 => h3 => Sp.And{(%Equal.sym(Bool, t1, False{}, eb2) : Lf.Safe.if(_, T, v, ks); Unit{}), safe_all(r, ps, ks, h3)}; \{}}}; \{False: \{True: eb2 => h3 => safe_all(r, ps, ks, K.and.r(t2, Te.within.keep(r, ks), h3)); \{False: eb2 => h3 => safe_all(r, ps, ks, h3); \{}}}; \{}}} : @p2: Bool -> @b2: Bool -> @eb2: {t1 == b2 : Bool} -> @h3: K.Yes(Sl.Defs.within(Te.if.Def(b2, k, T, v, o, r, ks), ks)) -> Sp.Every(Bk.Def, Te.if.Def(p2, k, T, v, o, r, ps), d3 => Lf.Safe(ks, d3))}(Th.Names.has(ps, k), t1, {==}, h)

def stays(+f: Defs(), +ps: R.Names(), +g: Lf.Gone(), +ks: R.Names(), +j: R.Name(), hc: Closed(f, ks), a: R.Apart(ks, g), hj: K.Yes(Th.Names.has(ks, j)), hp: K.Yes(Th.Names.has(ps, j))) ->
  K.Yes(Th.Names.has(E.Names.out(ps, Lf.Out(D.Defs.keep(f, ps), g)), j)):
  +t1 = D.Defs.keep(f, ps)
  +gone = Lf.Out(t1, g)
  R.out_has(ps, gone, j, hp, R.every_has(ks, j, k => K.No(Y.Marks.has(k, gone)), {\{Lf.Kept: a2 => _ => a2; \{}} : @k2: Lf.Kept<ks, E.Left.from(t1, g)> -> R.Apart(ks, E.Left.gone(E.Left.from(t1, g)))}(Lf.more_kept(Lf.Len(t1), Lf.Len(t1), Lf.Start(t1, g), ks, Lf.go_kept(t1, Nil{}, g, ks, a, safe_all(f, ps, ks, hc), Unit{}))), hj))

# The lists of parts
# ------------------

def in_part(js: R.Names(), +k: R.Name(), h: K.Yes(Th.Names.has(js, k))) -> K.Yes(V.Part.has(V.Part.of(js), k)):
  +js2 = js
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(js2)), Th.Names.has(js2, k), Ck.marks(js2, k)) : K.Yes(_)
  h

def put_new(js: R.Names(), +rest: List<&2, V.Part>, +k: R.Name(), h: K.Yes(Th.Names.has(js, k))) -> K.Yes(V.Parts.has(E.Parts.put(js, rest), k)):
  match js:
    case Nil{}:
      K.ff(K.Yes(V.Parts.has(rest, k)), h)
    case Con{+j, +more}:
      %Equal.sym(Bool, V.Part.has(V.Part.of(js), k), True{}, in_part(js, k, h)) : K.Yes(Bool.or(_, V.Parts.has(rest, k)))
      {==}

def put_old(js: R.Names(), +rest: List<&2, V.Part>, +k: R.Name(), h: K.Yes(V.Parts.has(rest, k))) -> K.Yes(V.Parts.has(E.Parts.put(js, rest), k)):
  match js:
    case Nil{}:
      h
    case Con{+j, +more}:
      %Equal.sym(Bool, V.Parts.has(rest, k), True{}, h) : K.Yes(Bool.or(V.Part.has(V.Part.of(js), k), _))
      K.or.t(V.Part.has(V.Part.of(js), k))
