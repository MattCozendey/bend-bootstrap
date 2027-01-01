import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_check.bend as Ck
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ./ctx.bend as Ctx
import ../../../Shared/proofs/bools.bend as Bo

# What does not go
# ================
#
# The defs of the names ks name only names of ks. When no name of ks is among the ones that go first (g), each name of
# ks that a part has stays in this part.

def Closed(+f: Ctx.Defs(), +ks: R.Names()) -> Data:
  Bo.True(Sl.Defs.within(D.Defs.keep(f, ks), ks))

def safe_step(p: Bool, b: Bool, +ks: R.Names(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -r: Ctx.Defs(), -a: Ctx.Defs(), eb: {Th.Names.has(ks, k) == b : Bool}, h: Bo.True(Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, a), ks)),
  go: Bo.True(Sl.Defs.within(a, ks)) -> Sp.Every(Bk.Def, r, d => Lf.Safe(ks, d))) -> Sp.Every(Bk.Def, D.Defs.keep.if(p, Bk.Def{k, T, v, o}, r), d => Lf.Safe(ks, d)):
  match p b:
    case True{} True{}:
      +h2 = h
      +l = K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(a, ks), h2)
      Sp.And{(%Equal.sym(Bool, Th.Names.has(ks, k), True{}, eb) : Lf.Safe.if(_, T, v, ks); Sp.And{K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), l), K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), l)}),
        go(K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(a, ks), h2))}
    case True{} False{}:
      Sp.And{(%Equal.sym(Bool, Th.Names.has(ks, k), False{}, eb) : Lf.Safe.if(_, T, v, ks); Unit{}), go(h)}
    case False{} True{}:
      go(K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(a, ks), h))
    case False{} False{}:
      go(h)

def safe_all(f: Ctx.Defs(), +ps: R.Names(), +ks: R.Names(), h: Closed(f, ks)) -> Sp.Every(Bk.Def, D.Defs.keep(f, ps), d => Lf.Safe(ks, d)):
  match f:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      safe_step(Th.Names.has(ps, k), Th.Names.has(ks, k), ks, k, T, v, o, D.Defs.keep(r, ps), D.Defs.keep(r, ks), {==}, h, x => safe_all(r, ps, ks, x))

def stays(+f: Ctx.Defs(), +ps: R.Names(), +g: Lf.Gone(), +ks: R.Names(), +j: R.Name(), hc: Closed(f, ks), a: R.Apart(ks, g), hj: Bo.True(Th.Names.has(ks, j)), hp: Bo.True(Th.Names.has(ps, j))) ->
  Bo.True(Th.Names.has(E.Names.out(ps, Lf.Out(D.Defs.keep(f, ps), g)), j)):
  +gone = Lf.Out(D.Defs.keep(f, ps), g)
  R.out_has(ps, gone, j, hp, R.every_has(ks, j, k => Bo.False(Y.Marks.has(k, gone)), Lf.out_apart(D.Defs.keep(f, ps), g, ks, a, safe_all(f, ps, ks, hc)), hj))

# The lists of parts
# ------------------

def in_part(js: R.Names(), +k: R.Name(), h: Bo.True(Th.Names.has(js, k))) -> Bo.True(V.Part.has(V.Part.of(js), k)):
  +js2 = js
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(js2)), Th.Names.has(js2, k), Ck.marks(js2, k)) : Bo.True(_)
  h

def put_new(js: R.Names(), +rest: List<&2, V.Part>, +k: R.Name(), h: Bo.True(Th.Names.has(js, k))) -> Bo.True(V.Parts.has(E.Parts.put(js, rest), k)):
  match js:
    case Nil{}:
      K.ff(Bo.True(V.Parts.has(rest, k)), h)
    case Con{+j, +more}:
      %Equal.sym(Bool, V.Part.has(V.Part.of(Con{j, more}), k), True{}, in_part(Con{j, more}, k, h)) : Bo.True(Bool.or(_, V.Parts.has(rest, k)))
      {==}

def put_old(js: R.Names(), +rest: List<&2, V.Part>, +k: R.Name(), h: Bo.True(V.Parts.has(rest, k))) -> Bo.True(V.Parts.has(E.Parts.put(js, rest), k)):
  match js:
    case Nil{}:
      h
    case Con{+j, +more}:
      %Equal.sym(Bool, V.Parts.has(rest, k), True{}, h) : Bo.True(Bool.or(V.Part.has(V.Part.of(Con{j, more}), k), _))
      K.or.t(V.Part.has(V.Part.of(Con{j, more}), k))
