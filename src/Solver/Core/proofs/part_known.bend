import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Theory/proofs/part_live.bend as Pl
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./array.bend as Ar
import ./part_run.bend as Rc
import ./part_proof.bend as Pp
import ./impl.bend as I
import ./laws.bend as La
import ./heads_typed.bend as Hd
import ./heads.bend as He
import ./small.bend as Sm
import ./sealed.bend as Se
import ../../../Shared/proofs/split.bend as By

# A good part, from a 1 for each of its defs
# ==========================================
#
# Each 1 may come from another run, of another book. All that a def rests on, which are the defs of some closed names,
# is in both books, so the def is good in both. A run then asks only for the defs that have no 1 yet.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Name() -> Data:
  List<&2, Word(8n)>

def Defs() -> Data:
  List<&2, Bk.Def>

def within_has(js: Names(), +ps: Names(), +k: Name(), +h: {Th.Names.within(js, ps) == True{} : Bool}, e: {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(ps, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Th.Names.has(ps, k) == True{} : Bool}, e)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @e3: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool} -> {Th.Names.has(ps, k) == True{} : Bool}, eb => e3 => (%Np.name.eq(j, k, eb) : {Th.Names.has(ps, _) == True{} : Bool}; K.and.l(Th.Names.has(ps, j), Th.Names.within(rest, ps), h)), eb => e3 => within_has(rest, ps, k, K.and.r(Th.Names.has(ps, j), Th.Names.within(rest, ps), h), e3))(e)

def Meet.if(b: Bool, k: Name(), rest: Names()) -> Names():
  match b:
    case True{}:
      Con{k, rest}
    case False{}:
      rest

# the names of cs that are in ks
def Meet(cs: Names(), +ks: Names()) -> Names():
  match cs:
    case Nil{}:
      cs
    case Con{+k, rest}:
      Meet.if(Th.Names.has(ks, k), k, Meet(rest, ks))

def meet_left(cs: Names(), +ks: Names()) -> {Th.Names.within(Meet(cs, ks), cs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      By.bool(Th.Names.has(ks, k), b => {Th.Names.within(Meet.if(b, k, Meet(rest, ks)), Con{k, rest}) == True{} : Bool}, K.and.i(Th.Names.has(Con{k, rest}, k), Th.Names.within(Meet(rest, ks), Con{k, rest}), (%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.or(_, Th.Names.has(rest, k)) == True{} : Bool}; {==}), Pb.within_more(Meet(rest, ks), rest, k, meet_left(rest, ks))), Pb.within_more(Meet(rest, ks), rest, k, meet_left(rest, ks)))

def meet_right(cs: Names(), +ks: Names()) -> {Th.Names.within(Meet(cs, ks), ks) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      By.bool.of(Th.Names.has(ks, k), b => {Th.Names.within(Meet.if(b, k, Meet(rest, ks)), ks) == True{} : Bool}, eb => K.and.i(Th.Names.has(ks, k), Th.Names.within(Meet(rest, ks), ks), eb, meet_right(rest, ks)), eb => meet_right(rest, ks))

def meet_has(cs: Names(), +ks: Names(), +k: Name(), hc: {Th.Names.has(cs, k) == True{} : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool}) -> {Th.Names.has(Meet(cs, ks), k) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.ff({False{} == True{} : Bool}, hc)
    case Con{+j, +rest}:
      By.bool.of(Th.Names.has(ks, j), m => @hc2: {Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)) == True{} : Bool} -> {Th.Names.has(Meet.if(m, j, Meet(rest, ks)), k) == True{} : Bool}, em => By.bool.of(Sd.Name.is_eq(j, k), b => @hc2: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool} -> {Th.Names.has(Meet.if(True{}, j, Meet(rest, ks)), k) == True{} : Bool}, eb => hc2 => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Bool.or(_, Th.Names.has(Meet(rest, ks), k)) == True{} : Bool}; {==}), eb => hc2 => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Bool.or(_, Th.Names.has(Meet(rest, ks), k)) == True{} : Bool}; meet_has(rest, ks, k, hc2, hk))), em => By.bool.of(Sd.Name.is_eq(j, k), b => @hc2: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool} -> {Th.Names.has(Meet.if(False{}, j, Meet(rest, ks)), k) == True{} : Bool}, eb => hc2 => K.ff({Th.Names.has(Meet(rest, ks), k) == True{} : Bool}, (%em : {_ == True{} : Bool}; (%Equal.sym(Name(), j, k, Np.name.eq(j, k, eb)) : {Th.Names.has(ks, _) == True{} : Bool}; hk))), eb => hc2 => meet_has(rest, ks, k, hc2, hk)))(hc)

def within_meet(t: Bk.Term, +cs: Names(), +ks: Names(), +a: {Sl.Term.within(t, cs) == True{} : Bool}, +b: {Sl.Term.within(t, ks) == True{} : Bool}) -> {Sl.Term.within(t, Meet(cs, ks)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+k}:
      meet_has(cs, ks, k, a, b)
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Sl.Term.within(x, Meet(cs, ks)), Sl.Term.within(T, Meet(cs, ks)), within_meet(x, cs, ks, K.and.l(Sl.Term.within(x, cs), Sl.Term.within(T, cs), a), K.and.l(Sl.Term.within(x, ks), Sl.Term.within(T, ks), b)), within_meet(T, cs, ks, K.and.r(Sl.Term.within(x, cs), Sl.Term.within(T, cs), a), K.and.r(Sl.Term.within(x, ks), Sl.Term.within(T, ks), b)))
    case Bk.Term.Let{_, +v, +f}:
      K.and.i(Sl.Term.within(v, Meet(cs, ks)), Sl.Term.within(f, Meet(cs, ks)), within_meet(v, cs, ks, K.and.l(Sl.Term.within(v, cs), Sl.Term.within(f, cs), a), K.and.l(Sl.Term.within(v, ks), Sl.Term.within(f, ks), b)), within_meet(f, cs, ks, K.and.r(Sl.Term.within(v, cs), Sl.Term.within(f, cs), a), K.and.r(Sl.Term.within(v, ks), Sl.Term.within(f, ks), b)))
    case Bk.Term.Typ{+x}:
      within_meet(x, cs, ks, a, b)
    case Bk.Term.Min{+x, +y}:
      K.and.i(Sl.Term.within(x, Meet(cs, ks)), Sl.Term.within(y, Meet(cs, ks)), within_meet(x, cs, ks, K.and.l(Sl.Term.within(x, cs), Sl.Term.within(y, cs), a), K.and.l(Sl.Term.within(x, ks), Sl.Term.within(y, ks), b)), within_meet(y, cs, ks, K.and.r(Sl.Term.within(x, cs), Sl.Term.within(y, cs), a), K.and.r(Sl.Term.within(x, ks), Sl.Term.within(y, ks), b)))
    case Bk.Term.All{_, +A, +B}:
      K.and.i(Sl.Term.within(A, Meet(cs, ks)), Sl.Term.within(B, Meet(cs, ks)), within_meet(A, cs, ks, K.and.l(Sl.Term.within(A, cs), Sl.Term.within(B, cs), a), K.and.l(Sl.Term.within(A, ks), Sl.Term.within(B, ks), b)), within_meet(B, cs, ks, K.and.r(Sl.Term.within(A, cs), Sl.Term.within(B, cs), a), K.and.r(Sl.Term.within(A, ks), Sl.Term.within(B, ks), b)))
    case Bk.Term.Lam{_, +f}:
      within_meet(f, cs, ks, a, b)
    case Bk.Term.App{_, +f, +x}:
      K.and.i(Sl.Term.within(f, Meet(cs, ks)), Sl.Term.within(x, Meet(cs, ks)), within_meet(f, cs, ks, K.and.l(Sl.Term.within(f, cs), Sl.Term.within(x, cs), a), K.and.l(Sl.Term.within(f, ks), Sl.Term.within(x, ks), b)), within_meet(x, cs, ks, K.and.r(Sl.Term.within(f, cs), Sl.Term.within(x, cs), a), K.and.r(Sl.Term.within(f, ks), Sl.Term.within(x, ks), b)))
    case Bk.Term.Sig{_, +A, +B}:
      K.and.i(Sl.Term.within(A, Meet(cs, ks)), Sl.Term.within(B, Meet(cs, ks)), within_meet(A, cs, ks, K.and.l(Sl.Term.within(A, cs), Sl.Term.within(B, cs), a), K.and.l(Sl.Term.within(A, ks), Sl.Term.within(B, ks), b)), within_meet(B, cs, ks, K.and.r(Sl.Term.within(A, cs), Sl.Term.within(B, cs), a), K.and.r(Sl.Term.within(A, ks), Sl.Term.within(B, ks), b)))
    case Bk.Term.Tup{_, +x, +y}:
      K.and.i(Sl.Term.within(x, Meet(cs, ks)), Sl.Term.within(y, Meet(cs, ks)), within_meet(x, cs, ks, K.and.l(Sl.Term.within(x, cs), Sl.Term.within(y, cs), a), K.and.l(Sl.Term.within(x, ks), Sl.Term.within(y, ks), b)), within_meet(y, cs, ks, K.and.r(Sl.Term.within(x, cs), Sl.Term.within(y, cs), a), K.and.r(Sl.Term.within(x, ks), Sl.Term.within(y, ks), b)))
    case Bk.Term.Prj{+g}:
      within_meet(g, cs, ks, a, b)
    case Bk.Term.Mat{_, +g, +m}:
      K.and.i(Sl.Term.within(g, Meet(cs, ks)), Sl.Term.within(m, Meet(cs, ks)), within_meet(g, cs, ks, K.and.l(Sl.Term.within(g, cs), Sl.Term.within(m, cs), a), K.and.l(Sl.Term.within(g, ks), Sl.Term.within(m, ks), b)), within_meet(m, cs, ks, K.and.r(Sl.Term.within(g, cs), Sl.Term.within(m, cs), a), K.and.r(Sl.Term.within(g, ks), Sl.Term.within(m, ks), b)))
    case Bk.Term.Eql{+x, +y, +T}:
      K.and.i(Bool.and(Sl.Term.within(x, Meet(cs, ks)), Sl.Term.within(y, Meet(cs, ks))), Sl.Term.within(T, Meet(cs, ks)), K.and.i(Sl.Term.within(x, Meet(cs, ks)), Sl.Term.within(y, Meet(cs, ks)), within_meet(x, cs, ks, K.and.l(Sl.Term.within(x, cs), Sl.Term.within(y, cs), K.and.l(Bool.and(Sl.Term.within(x, cs), Sl.Term.within(y, cs)), Sl.Term.within(T, cs), a)), K.and.l(Sl.Term.within(x, ks), Sl.Term.within(y, ks), K.and.l(Bool.and(Sl.Term.within(x, ks), Sl.Term.within(y, ks)), Sl.Term.within(T, ks), b))), within_meet(y, cs, ks, K.and.r(Sl.Term.within(x, cs), Sl.Term.within(y, cs), K.and.l(Bool.and(Sl.Term.within(x, cs), Sl.Term.within(y, cs)), Sl.Term.within(T, cs), a)), K.and.r(Sl.Term.within(x, ks), Sl.Term.within(y, ks), K.and.l(Bool.and(Sl.Term.within(x, ks), Sl.Term.within(y, ks)), Sl.Term.within(T, ks), b)))), within_meet(T, cs, ks, K.and.r(Bool.and(Sl.Term.within(x, cs), Sl.Term.within(y, cs)), Sl.Term.within(T, cs), a), K.and.r(Bool.and(Sl.Term.within(x, ks), Sl.Term.within(y, ks)), Sl.Term.within(T, ks), b)))
    case Bk.Term.Rwt{+u, +Q, +f}:
      K.and.i(Bool.and(Sl.Term.within(u, Meet(cs, ks)), Sl.Term.within(Q, Meet(cs, ks))), Sl.Term.within(f, Meet(cs, ks)), K.and.i(Sl.Term.within(u, Meet(cs, ks)), Sl.Term.within(Q, Meet(cs, ks)), within_meet(u, cs, ks, K.and.l(Sl.Term.within(u, cs), Sl.Term.within(Q, cs), K.and.l(Bool.and(Sl.Term.within(u, cs), Sl.Term.within(Q, cs)), Sl.Term.within(f, cs), a)), K.and.l(Sl.Term.within(u, ks), Sl.Term.within(Q, ks), K.and.l(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(Q, ks)), Sl.Term.within(f, ks), b))), within_meet(Q, cs, ks, K.and.r(Sl.Term.within(u, cs), Sl.Term.within(Q, cs), K.and.l(Bool.and(Sl.Term.within(u, cs), Sl.Term.within(Q, cs)), Sl.Term.within(f, cs), a)), K.and.r(Sl.Term.within(u, ks), Sl.Term.within(Q, ks), K.and.l(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(Q, ks)), Sl.Term.within(f, ks), b)))), within_meet(f, cs, ks, K.and.r(Bool.and(Sl.Term.within(u, cs), Sl.Term.within(Q, cs)), Sl.Term.within(f, cs), a), K.and.r(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(Q, ks)), Sl.Term.within(f, ks), b)))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# A part of a part
# ----------------

def not_has(b: Bool, -G: Type, h: {b == True{} : Bool} -> {False{} == True{} : Bool}, g: {b == False{} : Bool} -> G) -> G:
  match b:
    case True{}:
      K.ff(G, h({==}))
    case False{}:
      g({==})

def keep_sub(ds: Defs(), +ps: Names(), +cs: Names(), +h: {Th.Names.within(cs, ps) == True{} : Bool}) -> {D.Defs.keep(ds, cs) == D.Defs.keep(D.Defs.keep(ds, ps), cs) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      {\{True: \{True: eb2 => hp2 => (%Equal.sym(Bool, Th.Names.has(cs, k), True{}, eb2) : {Con{Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)} == D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(D.Defs.keep(r, ps), cs)) : Defs()}; Equal.cong(Defs(), Defs(), x2 => Con{Bk.Def{k, T, v, o}, x2}, D.Defs.keep(r, cs), D.Defs.keep(D.Defs.keep(r, ps), cs), keep_sub(r, ps, cs, h))); \{False: eb2 => hp2 => (%Equal.sym(Bool, Th.Names.has(cs, k), False{}, eb2) : {D.Defs.keep(r, cs) == D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(D.Defs.keep(r, ps), cs)) : Defs()}; keep_sub(r, ps, cs, h)); \{}}}; \{False: \{True: eb2 => hp2 => K.ff({Con{Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)} == D.Defs.keep(D.Defs.keep(r, ps), cs) : Defs()}, hp2({==})); \{False: eb2 => hp2 => keep_sub(r, ps, cs, h); \{}}}; \{}}} : @p2: Bool -> @b2: Bool -> @eb2: {Th.Names.has(cs, k) == b2 : Bool} -> @hp2: ({b2 == True{} : Bool} -> {p2 == True{} : Bool}) -> {D.Defs.keep.if(b2, Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)) == D.Defs.keep(D.Defs.keep.if(p2, Bk.Def{k, T, v, o}, D.Defs.keep(r, ps)), cs) : Defs()}}(Th.Names.has(ps, k), Th.Names.has(cs, k), {==}, x => within_has(cs, ps, k, h, x))

def rank_sub(ds: Defs(), i: Nat, +ps: Names(), +cs: Names(), +h: {Th.Names.within(cs, ps) == True{} : Bool}) -> {Pb.rank(ds, i, cs) == Pb.rank(D.Defs.keep(ds, ps), Pb.rank(ds, i, ps), cs) : Nat}:
  match ds i:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} 0n:
      Equal.sym(Nat, Pb.rank(D.Defs.keep(ds, ps), 0n, cs), 0n, Pa.rank_zero(D.Defs.keep(ds, ps), cs))
    case Con{Bk.Def{+k, +T, +v, +o}, +r} 1n++j:
      By.bool(Th.Names.has(ps, k), p => @hp: ({Th.Names.has(cs, k) == True{} : Bool} -> {p == True{} : Bool}) -> {Pb.rank.if(Th.Names.has(cs, k), Pb.rank(r, j, cs)) == Pb.rank(D.Defs.keep.if(p, Bk.Def{k, T, v, o}, D.Defs.keep(r, ps)), Pb.rank.if(p, Pb.rank(r, j, ps)), cs) : Nat}, hp => Equal.cong(Nat, Nat, x2 => Pb.rank.if(Th.Names.has(cs, k), x2), Pb.rank(r, j, cs), Pb.rank(D.Defs.keep(r, ps), Pb.rank(r, j, ps), cs), rank_sub(r, j, ps, cs, h)), hp => not_has(Th.Names.has(cs, k), {Pb.rank.if(Th.Names.has(cs, k), Pb.rank(r, j, cs)) == Pb.rank(D.Defs.keep(r, ps), Pb.rank(r, j, ps), cs) : Nat}, hp, e => (%Equal.sym(Bool, Th.Names.has(cs, k), False{}, e) : {Pb.rank.if(_, Pb.rank(r, j, cs)) == Pb.rank(D.Defs.keep(r, ps), Pb.rank(r, j, ps), cs) : Nat}; rank_sub(r, j, ps, cs, h))))(x => within_has(cs, ps, k, h, x))

def kept_sub(ds: Defs(), i: Nat, +ps: Names(), +cs: Names(), +ek: {Pb.kept(ds, i, ps) == True{} : Bool}) -> {Pb.kept(ds, i, cs) == Pb.kept(D.Defs.keep(ds, ps), Pb.rank(ds, i, ps), cs) : Bool}:
  match ds i:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} 0n:
      By.bool(Th.Names.has(ps, k), p => @ek2: {p == True{} : Bool} -> {Th.Names.has(cs, k) == Pb.kept(D.Defs.keep.if(p, Bk.Def{k, T, v, o}, D.Defs.keep(r, ps)), 0n, cs) : Bool}, ek2 => {==}, ek2 => K.ff({Th.Names.has(cs, k) == Pb.kept(D.Defs.keep(r, ps), 0n, cs) : Bool}, ek2))(ek)
    case Con{Bk.Def{+k, +T, +v, +o}, +r} 1n++j:
      By.bool(Th.Names.has(ps, k), p2 => {Pb.kept(r, j, cs) == Pb.kept(D.Defs.keep.if(p2, Bk.Def{k, T, v, o}, D.Defs.keep(r, ps)), Pb.rank.if(p2, Pb.rank(r, j, ps)), cs) : Bool}, kept_sub(r, j, ps, cs, ek), kept_sub(r, j, ps, cs, ek))

def get_sub(ds: Defs(), i: Nat, +ps: Names(), +ek: {Pb.kept(ds, i, ps) == True{} : Bool}) -> {List.get(&2, Bk.Def, ds, i) == List.get(&2, Bk.Def, D.Defs.keep(ds, ps), Pb.rank(ds, i, ps)) : Maybe<&2, Bk.Def>}:
  match ds i:
    case Nil{} _:
      K.ff({List.get(&2, Bk.Def, ds, i) == List.get(&2, Bk.Def, ds, 0n) : Maybe<&2, Bk.Def>}, ek)
    case Con{Bk.Def{+k, +T, +v, +o}, +r} 0n:
      By.bool(Th.Names.has(ps, k), p => @ek2: {p == True{} : Bool} -> {Some{Bk.Def{k, T, v, o}} == List.get(&2, Bk.Def, D.Defs.keep.if(p, Bk.Def{k, T, v, o}, D.Defs.keep(r, ps)), 0n) : Maybe<&2, Bk.Def>}, ek2 => {==}, ek2 => K.ff({Some{Bk.Def{k, T, v, o}} == List.get(&2, Bk.Def, D.Defs.keep(r, ps), 0n) : Maybe<&2, Bk.Def>}, ek2))(ek)
    case Con{Bk.Def{+k, +T, +v, +o}, +r} 1n++j:
      By.bool(Th.Names.has(ps, k), p2 => {List.get(&2, Bk.Def, r, j) == List.get(&2, Bk.Def, D.Defs.keep.if(p2, Bk.Def{k, T, v, o}, D.Defs.keep(r, ps)), Pb.rank.if(p2, Pb.rank(r, j, ps))) : Maybe<&2, Bk.Def>}, get_sub(r, j, ps, ek), get_sub(r, j, ps, ek))

def kept_meet(ds: Defs(), i: Nat, +cs: Names(), +ks: Names(), +a: {Pb.kept(ds, i, cs) == True{} : Bool}, +b: {Pb.kept(ds, i, ks) == True{} : Bool}) -> {Pb.kept(ds, i, Meet(cs, ks)) == True{} : Bool}:
  match ds i:
    case Nil{} _:
      a
    case Con{Bk.Def{+k, _, _, _}, _} 0n:
      meet_has(cs, ks, k, a, b)
    case Con{_, +r} 1n+j:
      kept_meet(r, j, cs, ks, a, b)

# the name of a def that is kept is one of the names
def kept_named(ds: Defs(), i: Nat, +ks: Names(), -d: Bk.Def, e: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}, h: {Pb.kept(ds, i, ks) == True{} : Bool}) -> {Th.Names.has(ks, L.Def.name(d)) == True{} : Bool}:
  match ds i:
    case Nil{} _:
      K.ff({Th.Names.has(ks, L.Def.name(d)) == True{} : Bool}, h)
    case Con{Bk.Def{+n, +T0, +v0, +o0}, _} 0n:
      %Equal.cong(Maybe<&2, Bk.Def>, Name(), z => By.maybe(Bk.Def, z, m => Name(), Nil{}, d2 => L.Def.name(d2)), Some{Bk.Def{n, T0, v0, o0}}, Some{d}, e) : {Th.Names.has(ks, _) == True{} : Bool}
      h
    case Con{_, +r} 1n+j:
      kept_named(r, j, ks, d, e, h)

def Same(-a: Bool, -b: Bool) -> Data:
  {a == b : Bool}

# a name is one of the names that two lists have when it is in both
def meet_and(m: Bool, a: Bool, b: Bool, ha: {m == True{} : Bool} -> {a == True{} : Bool}, hb: {m == True{} : Bool} -> {b == True{} : Bool}, hm: {a == True{} : Bool} -> {b == True{} : Bool} -> {m == True{} : Bool}) -> Same(m, Bool.and(a, b)):
  match m a b:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      Equal.sym(Bool, b, m, hb({==}))
    case True{} False{} _:
      Equal.sym(Bool, a, m, ha({==}))
    case False{} True{} True{}:
      hm({==}, {==})
    case False{} True{} False{}:
      {==}
    case False{} False{} _:
      {==}

def meet_is(+cs: Names(), +ks: Names(), +k: Name()) -> Same(Th.Names.has(Meet(cs, ks), k), Bool.and(Th.Names.has(cs, k), Th.Names.has(ks, k))):
  meet_and(Th.Names.has(Meet(cs, ks), k), Th.Names.has(cs, k), Th.Names.has(ks, k), x => within_has(Meet(cs, ks), cs, k, meet_left(cs, ks), x), x => within_has(Meet(cs, ks), ks, k, meet_right(cs, ks), x), x => y => meet_has(cs, ks, k, x, y))

def keep_meet(ds: Defs(), +cs: Names(), +ks: Names()) -> {D.Defs.keep(ds, Meet(cs, ks)) == D.Defs.keep(D.Defs.keep(ds, cs), ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      %Equal.sym(Bool, Th.Names.has(Meet(cs, ks), k), Bool.and(Th.Names.has(cs, k), Th.Names.has(ks, k)), meet_is(cs, ks, k)) : {D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(r, Meet(cs, ks))) == D.Defs.keep(D.Defs.keep.if(Th.Names.has(cs, k), Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)), ks) : Defs()}
      {\{False: _ => eb2 => keep_meet(r, cs, ks); \{True: \{True: eb2 => (%Equal.sym(Bool, Th.Names.has(ks, k), True{}, eb2) : {Con{Bk.Def{k, T, v, o}, D.Defs.keep(r, Meet(cs, ks))} == D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(D.Defs.keep(r, cs), ks)) : Defs()}; Equal.cong(Defs(), Defs(), z => Con{Bk.Def{k, T, v, o}, z}, D.Defs.keep(r, Meet(cs, ks)), D.Defs.keep(D.Defs.keep(r, cs), ks), keep_meet(r, cs, ks))); \{False: eb2 => (%Equal.sym(Bool, Th.Names.has(ks, k), False{}, eb2) : {D.Defs.keep(r, Meet(cs, ks)) == D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(D.Defs.keep(r, cs), ks)) : Defs()}; keep_meet(r, cs, ks)); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @eb2: {Th.Names.has(ks, k) == b2 : Bool} -> {D.Defs.keep.if(Bool.and(a2, b2), Bk.Def{k, T, v, o}, D.Defs.keep(r, Meet(cs, ks))) == D.Defs.keep(D.Defs.keep.if(a2, Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)), ks) : Defs()}}(Th.Names.has(cs, k), Th.Names.has(ks, k), {==})

def rank_meet(ds: Defs(), i: Nat, +cs: Names(), +ks: Names()) -> {Pb.rank(ds, i, Meet(cs, ks)) == Pb.rank(D.Defs.keep(ds, cs), Pb.rank(ds, i, cs), ks) : Nat}:
  match ds i:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} 0n:
      Equal.sym(Nat, Pb.rank(D.Defs.keep(ds, cs), 0n, ks), 0n, Pa.rank_zero(D.Defs.keep(ds, cs), ks))
    case Con{Bk.Def{+k, +T, +v, +o}, +r} 1n++j:
      %Equal.sym(Bool, Th.Names.has(Meet(cs, ks), k), Bool.and(Th.Names.has(cs, k), Th.Names.has(ks, k)), meet_is(cs, ks, k)) : {Pb.rank.if(_, Pb.rank(r, j, Meet(cs, ks))) == Pb.rank(D.Defs.keep.if(Th.Names.has(cs, k), Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)), Pb.rank.if(Th.Names.has(cs, k), Pb.rank(r, j, cs)), ks) : Nat}
      By.bool(Th.Names.has(cs, k), a => {Pb.rank.if(Bool.and(a, Th.Names.has(ks, k)), Pb.rank(r, j, Meet(cs, ks))) == Pb.rank(D.Defs.keep.if(a, Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)), Pb.rank.if(a, Pb.rank(r, j, cs)), ks) : Nat}, Equal.cong(Nat, Nat, z => Pb.rank.if(Th.Names.has(ks, k), z), Pb.rank(r, j, Meet(cs, ks)), Pb.rank(D.Defs.keep(r, cs), Pb.rank(r, j, cs), ks), rank_meet(r, j, cs, ks)), rank_meet(r, j, cs, ks))

# Books with heads
# ----------------

def heads_refl(ds: Defs()) -> Hd.Heads(ds, ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{_, T, _, _}, +r}:
      ({==}, ({==}, (Hd.BodyOf.same{{==}}, heads_refl(r))))

def kept_heads(a: Defs(), b: Defs(), i: Nat, +ks: Names(), h: Hd.Heads(a, b)) -> Same(Pb.kept(a, i, ks), Pb.kept(b, i, ks)):
  match a b i h:
    case Nil{} Nil{} _ _:
      {==}
    case Nil{} Con{_, _} _ h:
      Empty.absurd(Same(Pb.kept(a, i, ks), Pb.kept(b, i, ks)), h)
    case Con{_, _} Nil{} _ h:
      Empty.absurd(Same(Pb.kept(a, i, ks), Pb.kept(b, i, ks)), h)
    case Con{Bk.Def{+k, T, _, _}, _} Con{Bk.Def{k2, T2, _, _}, _} 0n Tuple{ek, _}:
      Equal.cong(Name(), Bool, z => Th.Names.has(ks, z), k, k2, ek)
    case Con{Bk.Def{_, T, _, _}, r} Con{Bk.Def{_, T2, _, _}, r2} 1n+j Tuple{_, Tuple{_, Tuple{_, h}}}:
      kept_heads(r, r2, j, ks, h)

def rank_heads(a: Defs(), b: Defs(), i: Nat, +ks: Names(), h: Hd.Heads(a, b)) -> {Pb.rank(a, i, ks) == Pb.rank(b, i, ks) : Nat}:
  match a b i h:
    case Nil{} Nil{} _ _:
      {==}
    case Nil{} Con{_, _} _ h:
      Empty.absurd({Pb.rank(a, i, ks) == Pb.rank(b, i, ks) : Nat}, h)
    case Con{_, _} Nil{} _ h:
      Empty.absurd({Pb.rank(a, i, ks) == Pb.rank(b, i, ks) : Nat}, h)
    case Con{Bk.Def{_, T, _, _}, _} Con{Bk.Def{_, T2, _, _}, _} 0n _:
      {==}
    case Con{Bk.Def{+k, T, _, _}, +r} Con{Bk.Def{_, T2, _, _}, +r2} 1n++j Tuple{ek, Tuple{_, Tuple{_, h}}}:
      %ek : {Pb.rank.if(Th.Names.has(ks, k), Pb.rank(r, j, ks)) == Pb.rank.if(Th.Names.has(ks, _), Pb.rank(r2, j, ks)) : Nat}
      Equal.cong(Nat, Nat, z => Pb.rank.if(Th.Names.has(ks, k), z), Pb.rank(r, j, ks), Pb.rank(r2, j, ks), rank_heads(r, r2, j, ks, h))

def heads_keep(a: Defs(), b: Defs(), +ks: Names(), +h: Hd.Heads(a, b)) -> Hd.Heads(D.Defs.keep(a, ks), D.Defs.keep(b, ks)):
  match a b h:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{_, _} h:
      Empty.absurd(Hd.Heads(a, D.Defs.keep(b, ks)), h)
    case Con{_, _} Nil{} h:
      Empty.absurd(Hd.Heads(D.Defs.keep(a, ks), b), h)
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Con{Bk.Def{_, T2, +v2, +o2}, +r2} Tuple{ek, Tuple{eT, Tuple{hb, h}}}:
      %ek : Hd.Heads(D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, D.Defs.keep(r, ks)), D.Defs.keep.if(Th.Names.has(ks, _), Bk.Def{_, T2, v2, o2}, D.Defs.keep(r2, ks)))
      %eT : Hd.Heads(D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, D.Defs.keep(r, ks)), D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, _, v2, o2}, D.Defs.keep(r2, ks)))
      By.bool(Th.Names.has(ks, k), b2 => Hd.Heads(D.Defs.keep.if(b2, Bk.Def{k, T, v, o}, D.Defs.keep(r, ks)), D.Defs.keep.if(b2, Bk.Def{k, T, v2, o2}, D.Defs.keep(r2, ks))), ({==}, ({==}, (hb, heads_keep(r, r2, ks, h)))), heads_keep(r, r2, ks, h))

def In(-ds: Defs(), +ks: Names()) -> Data:
  {Sl.Defs.within(ds, ks) == True{} : Bool}

# the defs of closed names name nothing else, also in a part of the book
def part_in(ds: Defs(), +cs: Names(), +ks: Names(), +h: In(D.Defs.keep(ds, ks), ks)) -> In(D.Defs.keep(D.Defs.keep(ds, cs), ks), ks):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      {\{False: +b2 => eb2 => +h2 => part_in(r, cs, ks, Rc.in_later(b2, Bk.Def{k, T, v, o}, D.Defs.keep(r, ks), ks, k, T, v, o, {==}, h2)); \{True: \{True: eb2 => +h2 => (%Equal.sym(Bool, Th.Names.has(ks, k), True{}, eb2) : In(D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(D.Defs.keep(r, cs), ks)), ks); K.and.i(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(D.Defs.keep(D.Defs.keep(r, cs), ks), ks), K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(D.Defs.keep(r, ks), ks), h2), part_in(r, cs, ks, K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(D.Defs.keep(r, ks), ks), h2)))); \{False: eb2 => +h2 => (%Equal.sym(Bool, Th.Names.has(ks, k), False{}, eb2) : In(D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(D.Defs.keep(r, cs), ks)), ks); part_in(r, cs, ks, h2)); \{}}}; \{}}} : @a2: Bool -> @b3: Bool -> @eb2: {Th.Names.has(ks, k) == b3 : Bool} -> @+h2: In(D.Defs.keep.if(b3, Bk.Def{k, T, v, o}, D.Defs.keep(r, ks)), ks) -> In(D.Defs.keep(D.Defs.keep.if(a2, Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)), ks), ks)}(Th.Names.has(cs, k), Th.Names.has(ks, k), {==}, h)

# The defs a name only names of cs, and b has them, with bodies for the heads. When what b has of ks is closed, so is what a
# has of both
def closed_heads(a: Defs(), b: Defs(), +cs: Names(), +ks: Names(), +h: Hd.Heads(a, b), +wa: In(a, cs), +wb: In(D.Defs.keep(b, ks), ks)) -> In(D.Defs.keep(a, ks), Meet(cs, ks)):
  match a b h:
    case Nil{} _ _:
      {==}
    case Con{_, _} Nil{} h:
      Empty.absurd(In(D.Defs.keep(a, ks), Meet(cs, ks)), h)
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Con{Bk.Def{+k2, +T2, +v2, +o2}, +r2} Tuple{+ek, Tuple{+eT, Tuple{hb, +h}}}:
      +wb2 : In(D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v2, o2}, D.Defs.keep(r2, ks)), ks) =
        (%Equal.sym(Name(), k, k2, ek) : In(D.Defs.keep.if(Th.Names.has(ks, _), Bk.Def{_, T, v2, o2}, D.Defs.keep(r2, ks)), ks);
         %Equal.sym(Bk.Term, T, T2, eT) : In(D.Defs.keep.if(Th.Names.has(ks, k2), Bk.Def{k2, _, v2, o2}, D.Defs.keep(r2, ks)), ks); wb)
      By.bool.of(Th.Names.has(ks, k), b2 => @+wk: In(D.Defs.keep.if(b2, Bk.Def{k, T, v2, o2}, D.Defs.keep(r2, ks)), ks) -> In(D.Defs.keep.if(b2, Bk.Def{k, T, v, o}, D.Defs.keep(r, ks)), Meet(cs, ks)), +eb => +wk => (+e = K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v2, ks)), Sl.Defs.within(D.Defs.keep(r2, ks), ks), wk); K.and.i(Bool.and(Sl.Term.within(T, Meet(cs, ks)), Sl.Term.within(v, Meet(cs, ks))), Sl.Defs.within(D.Defs.keep(r, ks), Meet(cs, ks)), K.and.i(Sl.Term.within(T, Meet(cs, ks)), Sl.Term.within(v, Meet(cs, ks)), within_meet(T, cs, ks, K.and.l(Sl.Term.within(T, cs), Sl.Term.within(v, cs), K.and.l(Bool.and(Sl.Term.within(T, cs), Sl.Term.within(v, cs)), Sl.Defs.within(r, cs), wa)), K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v2, ks), e)), {\{Hd.BodyOf.same: e2 => within_meet(v, cs, ks, K.and.r(Sl.Term.within(T, cs), Sl.Term.within(v, cs), K.and.l(Bool.and(Sl.Term.within(T, cs), Sl.Term.within(v, cs)), Sl.Defs.within(r, cs), wa)), (%Equal.sym(Bk.Term, v, v2, e2) : {Sl.Term.within(_, ks) == True{} : Bool}; K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v2, ks), e))); \{Hd.BodyOf.head: +e2 => (%Equal.sym(Bk.Term, v, Bk.Term.Ref{k}, e2) : {Sl.Term.within(_, Meet(cs, ks)) == True{} : Bool}; meet_has(cs, ks, k, (%e2 : {Sl.Term.within(_, cs) == True{} : Bool}; K.and.r(Sl.Term.within(T, cs), Sl.Term.within(v, cs), K.and.l(Bool.and(Sl.Term.within(T, cs), Sl.Term.within(v, cs)), Sl.Defs.within(r, cs), wa))), eb)); \{}}} : @h2: Hd.BodyOf<k, v, v2> -> {Sl.Term.within(v, Meet(cs, ks)) == True{} : Bool}}(hb)), closed_heads(r, r2, cs, ks, h, K.and.r(Bool.and(Sl.Term.within(T, cs), Sl.Term.within(v, cs)), Sl.Defs.within(r, cs), wa), K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v2, ks)), Sl.Defs.within(D.Defs.keep(r2, ks), ks), wk)))), +eb => +wk => closed_heads(r, r2, cs, ks, h, K.and.r(Bool.and(Sl.Term.within(T, cs), Sl.Term.within(v, cs)), Sl.Defs.within(r, cs), wa), wk))(wb2)

# No opaque body
# --------------

def seal_less(-bs: Defs(), -j: Nat, +S: Defs(), +T: Defs(), -o: Bool, +ls: Names(), sl: Se.Seal<bs, j, S, T, o>) -> Se.Seal<bs, j, D.Defs.keep(S, ls), D.Defs.keep(T, ls), o>:
  match sl:
    case Se.Seal.opaque{_}:
      sl
    case Se.Seal.both{e, h}:
      Se.Seal.both{e, (%Equal.sym(Defs(), Se.Sealed(D.Defs.keep(S, ls)), D.Defs.keep(Se.Sealed(S), ls), Se.seal_keep(S, ls)) : Hd.Heads(_, Se.Sealed(D.Defs.keep(T, ls)));
        %Equal.sym(Defs(), Se.Sealed(D.Defs.keep(T, ls)), D.Defs.keep(Se.Sealed(T), ls), Se.seal_keep(T, ls)) : Hd.Heads(D.Defs.keep(Se.Sealed(S), ls), _); heads_keep(Se.Sealed(S), Se.Sealed(T), ls, h))}
    case Se.Seal.whole{h}:
      Se.Seal.whole{(%Equal.sym(Defs(), Se.Sealed(D.Defs.keep(T, ls)), D.Defs.keep(Se.Sealed(T), ls), Se.seal_keep(T, ls)) : Hd.Heads(D.Defs.keep(S, ls), _); heads_keep(S, Se.Sealed(T), ls, h))}

# the def is opaque in the book when it is in the part
def flag_sub(ds: Defs(), +i: Nat, +ps: Names(), ek: {Pb.kept(ds, i, ps) == True{} : Bool}) -> {Se.Def.flag(ds, i) == Se.Def.flag(D.Defs.keep(ds, ps), Pb.rank(ds, i, ps)) : Bool}:
  Equal.cong(Maybe<&2, Bk.Def>, Bool, m => Se.Got.flag(m), List.get(&2, Bk.Def, ds, i), List.get(&2, Bk.Def, D.Defs.keep(ds, ps), Pb.rank(ds, i, ps)), get_sub(ds, i, ps, ek))

# What is known
# -------------

# a known def, that rests only on names of ls
type Small<-ds: Defs(), -i: Nat, -ls: Names()> is Data:
  Small{
    bs: Defs(), j: Nat, ks: Names(), js: Names(), f: L.Found<bs, j>,
    kb: {Pb.kept(bs, j, ks) == True{} : Bool}, kd: {Pb.kept(ds, i, js) == True{} : Bool}, er: {Pb.rank(bs, j, ks) == Pb.rank(ds, i, js) : Nat},
    small: Hd.Heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js)), closed: Rc.Closed.in(bs, ks), hs: {Th.Names.within(js, ls) == True{} : Bool},
    sl: Se.Seal<bs, j, D.Defs.keep(bs, ks), D.Defs.keep(ds, js), Se.Def.flag(ds, i)>}

def small(+ds: Defs(), +i: Nat, +ls: Names(), +ek: {Pb.kept(ds, i, ls) == True{} : Bool}, +hw: Rc.Closed.in(ds, ls), x: Sp.Known<ds, i>) -> Small<ds, i, ls>:
  match x:
    case Sp.Known{+bs, +j, +ks, +js, f, +kb, +kd, +er, +hd, +closed, sl}:
      +bl : {Pb.kept(bs, j, ls) == True{} : Bool} =
        (%Equal.sym(Bool, Pb.kept(bs, j, ls), Pb.kept(D.Defs.keep(bs, ks), Pb.rank(bs, j, ks), ls), kept_sub(bs, j, ks, ls, kb)) : {_ == True{} : Bool};
         %Equal.sym(Bool, Pb.kept(D.Defs.keep(bs, ks), Pb.rank(bs, j, ks), ls), Pb.kept(D.Defs.keep(ds, js), Pb.rank(bs, j, ks), ls), kept_heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), Pb.rank(bs, j, ks), ls, hd)) : {_ == True{} : Bool};
         %Equal.sym(Nat, Pb.rank(bs, j, ks), Pb.rank(ds, i, js), er) : {Pb.kept(D.Defs.keep(ds, js), _, ls) == True{} : Bool};
         %kept_sub(ds, i, js, ls, kd) : {_ == True{} : Bool}; ek)
      Small{bs, j, Meet(ks, ls), Meet(js, ls), f, kept_meet(bs, j, ks, ls, kb, bl), kept_meet(ds, i, js, ls, kd, ek),
        (%Equal.sym(Nat, Pb.rank(bs, j, Meet(ks, ls)), Pb.rank(D.Defs.keep(bs, ks), Pb.rank(bs, j, ks), ls), rank_meet(bs, j, ks, ls)) : {_ == Pb.rank(ds, i, Meet(js, ls)) : Nat};
         %Equal.sym(Nat, Pb.rank(ds, i, Meet(js, ls)), Pb.rank(D.Defs.keep(ds, js), Pb.rank(ds, i, js), ls), rank_meet(ds, i, js, ls)) : {Pb.rank(D.Defs.keep(bs, ks), Pb.rank(bs, j, ks), ls) == _ : Nat};
         %er : {Pb.rank(D.Defs.keep(bs, ks), Pb.rank(bs, j, ks), ls) == Pb.rank(D.Defs.keep(ds, js), _, ls) : Nat};
         rank_heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), Pb.rank(bs, j, ks), ls, hd)),
        (%Equal.sym(Defs(), D.Defs.keep(bs, Meet(ks, ls)), D.Defs.keep(D.Defs.keep(bs, ks), ls), keep_meet(bs, ks, ls)) : Hd.Heads(_, D.Defs.keep(ds, Meet(js, ls)));
         %Equal.sym(Defs(), D.Defs.keep(ds, Meet(js, ls)), D.Defs.keep(D.Defs.keep(ds, js), ls), keep_meet(ds, js, ls)) : Hd.Heads(D.Defs.keep(D.Defs.keep(bs, ks), ls), _);
         heads_keep(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), ls, hd)),
        (%Equal.sym(Defs(), D.Defs.keep(bs, Meet(ks, ls)), D.Defs.keep(D.Defs.keep(bs, ks), ls), keep_meet(bs, ks, ls)) : In(_, Meet(ks, ls));
         closed_heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), ks, ls, hd, closed, part_in(ds, js, ls, hw))),
        meet_right(js, ls),
        (%Equal.sym(Defs(), D.Defs.keep(bs, Meet(ks, ls)), D.Defs.keep(D.Defs.keep(bs, ks), ls), keep_meet(bs, ks, ls)) : Se.Seal<bs, j, _, D.Defs.keep(ds, Meet(js, ls)), Se.Def.flag(ds, i)>;
         %Equal.sym(Defs(), D.Defs.keep(ds, Meet(js, ls)), D.Defs.keep(D.Defs.keep(ds, js), ls), keep_meet(ds, js, ls)) : Se.Seal<bs, j, D.Defs.keep(D.Defs.keep(bs, ks), ls), _, Se.Def.flag(ds, i)>;
         seal_less(bs, j, D.Defs.keep(bs, ks), D.Defs.keep(ds, js), Se.Def.flag(ds, i), ls, sl))}

def known_into(+ds: Defs(), +i: Nat, +ks: Names(), +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: Rc.Closed.in(ds, ks), x: Sp.Known<ds, i>) -> Sp.Known<D.Defs.keep(ds, ks), Pb.rank(ds, i, ks)>:
  {\{Small: +bs => +j => +ks2 => +js => f => kb => kd => er => hd => closed => +hs => sl => Sp.Known{bs, j, ks2, js, f, kb, (%kept_sub(ds, i, ks, js, ek) : {_ == True{} : Bool}; kd), (%rank_sub(ds, i, ks, js, hs) : {Pb.rank(bs, j, ks2) == _ : Nat}; er), (%keep_sub(ds, ks, js, hs) : Hd.Heads(D.Defs.keep(bs, ks2), _); hd), closed, (%keep_sub(ds, ks, js, hs) : Se.Seal<bs, j, D.Defs.keep(bs, ks2), _, Se.Def.flag(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks))>; %flag_sub(ds, i, ks, ek) : Se.Seal<bs, j, D.Defs.keep(bs, ks2), D.Defs.keep(ds, js), _>; sl)}; \{}} : @x2: Small<ds, i, ks> -> Sp.Known<D.Defs.keep(ds, ks), Pb.rank(ds, i, ks)>}(small(ds, i, ks, ek, hw, x))

def known_onto(+ds: Defs(), +i: Nat, +ks: Names(), +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: Rc.Closed.in(ds, ks), x: Sp.Known<D.Defs.keep(ds, ks), Pb.rank(ds, i, ks)>) -> Sp.Known<ds, i>:
  {\{Small: +bs => +j => +ks2 => +js => f => kb => kd => er => hd => closed => +hs => sl => Sp.Known{bs, j, ks2, js, f, kb, Equal.trans(Bool, Pb.kept(ds, i, js), Pb.kept(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), js), True{}, kept_sub(ds, i, ks, js, ek), kd), Equal.trans(Nat, Pb.rank(bs, j, ks2), Pb.rank(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), js), Pb.rank(ds, i, js), er, Equal.sym(Nat, Pb.rank(ds, i, js), Pb.rank(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), js), rank_sub(ds, i, ks, js, hs))), (%Equal.sym(Defs(), D.Defs.keep(ds, js), D.Defs.keep(D.Defs.keep(ds, ks), js), keep_sub(ds, ks, js, hs)) : Hd.Heads(D.Defs.keep(bs, ks2), _); hd), closed, (%Equal.sym(Defs(), D.Defs.keep(ds, js), D.Defs.keep(D.Defs.keep(ds, ks), js), keep_sub(ds, ks, js, hs)) : Se.Seal<bs, j, D.Defs.keep(bs, ks2), _, Se.Def.flag(ds, i)>; %Equal.sym(Bool, Se.Def.flag(ds, i), Se.Def.flag(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks)), flag_sub(ds, i, ks, ek)) : Se.Seal<bs, j, D.Defs.keep(bs, ks2), D.Defs.keep(D.Defs.keep(ds, ks), js), _>; sl)}; \{}} : @x2: Small<D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), ks> -> Sp.Known<ds, i>}(small(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), ks, (%kept_sub(ds, i, ks, ks, ek) : {_ == True{} : Bool}; ek), (%keep_sub(ds, ks, ks, Pb.within_self(ks)) : {Sl.Defs.within(_, ks) == True{} : Bool}; hw), x))

# What is known is good
# ---------------------

# the first of its name in the book is the first of its name in the part
def index_part(+ds: Defs(), +i: Nat, +ks: Names(), +k: Name(), +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool}, fi: {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}) -> {Lv.Book.index(D.Defs.keep(ds, ks), k) == Some{Pb.rank(ds, i, ks)} : Maybe<&2, Nat>}:
  Sm.class_at(Lv.Book.index(D.Defs.keep(ds, ks), k), Pb.rank(ds, i, ks),
    (%Pb.class_keep(ds, i, ks, k, ek, hk) : {_ == EQ{} : Cmp}; (%Equal.sym(Maybe<&2, Nat>, Lv.Book.index(ds, k), Some{i}, fi) : {Pb.class(_, i) == EQ{} : Cmp}; Sm.cmp_same(i))))

def part_good(+bs: Defs(), +j: Nat, +ks: Names(), +kb: {Pb.kept(bs, j, ks) == True{} : Bool}, +closed: Rc.Closed.in(bs, ks), f: L.Found<bs, j>, g: I.Good<bs, j>) -> I.Good<D.Defs.keep(bs, ks), Pb.rank(bs, j, ks)>:
  match g:
    case I.Good{k, +T, +v, +o, +at, +fi, _, _, _, _}:
      +n = He.Name.at(List.get(&2, Bk.Def, bs, j))
      +en = {Equal.cong(Maybe<&2, Bk.Def>, Name(), m => He.Name.at(m), Some{Bk.Def{k, T, v, o}}, List.get(&2, Bk.Def, bs, j), Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, bs, j), Some{Bk.Def{k, T, v, o}}, at)) : {k == n : Name()}}
      +at2 : {List.get(&2, Bk.Def, bs, j) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>} = (%en : {List.get(&2, Bk.Def, bs, j) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; at)
      +hk : {Th.Names.has(ks, n) == True{} : Bool} = kept_named(bs, j, ks, Bk.Def{n, T, v, o}, at2, kb)
      {\{Ar.Both: _ => +hv => \{Pp.Mine: pT => pv => ec => lv => I.Good{n, T, v, o, (%get_sub(bs, j, ks, kb) : {_ == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}; at2), index_part(bs, j, ks, n, kb, hk, (%en : {Lv.Book.index(bs, _) == Some{j} : Maybe<&2, Nat>}; fi)), pT, pv, ec, (%Pl.is_live(bs, j, ks, kb, v, hv) : {_ == True{} : Bool}; lv)}; \{}}; \{}} : @w2: Ar.Both<Rc.W(T, ks), Rc.W(v, ks)> -> @x2: Pp.Mine<bs, ks, j, T, v> -> I.Good<D.Defs.keep(bs, ks), Pb.rank(bs, j, ks)>}(Rc.in_at(bs, j, ks, ks, n, T, v, o, hk, at2, closed), Pp.mine_found(bs, ks, closed, j, n, T, v, o, hk, at2, f))

def known_fact(+ds: Defs(), +i: Nat, x: Sp.Known<ds, i>) -> L.Good<ds, i>:
  match x:
    case Sp.Known{+bs, +j, +ks, +js, +f, +kb, +kd, +er, +hd, +closed, _}:
      La.good_of(ds, i, Sm.part_fact(ds, i, js, kd, (%er : I.Good<D.Defs.keep(ds, js), _>; He.fact(D.Defs.keep(bs, ks), D.Defs.keep(ds, js), hd, Pb.rank(bs, j, ks), part_good(bs, j, ks, kb, closed, f, La.found_fact(bs, j, f))))))

def into_go(+ds: Defs(), rest: Defs(), +ks: Names(), +i: Nat, +hw: Rc.Closed.in(ds, ks), +e: {Pa.drop(ds, i) == rest : Defs()}, xs: Sp.KnownsIn(ds, ks, i, rest)) -> Sp.Knowns(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), D.Defs.keep(rest, ks)):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +r} Sp.And{x, more}:
      By.bool(Th.Names.has(ks, n), h => @eh: {Pb.kept(ds, i, ks) == h : Bool} -> @x2: Sp.Known.if(h, ds, i) -> @more2: Sp.Knowns(D.Defs.keep(ds, ks), Pb.rank.if(h, Pb.rank(ds, i, ks)), D.Defs.keep(r, ks)) -> Sp.Knowns(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), D.Defs.keep.if(h, Bk.Def{n, T, v, o}, D.Defs.keep(r, ks))), eh => x2 => more2 => Sp.And{known_into(ds, i, ks, eh, hw, x2), more2}, eh => x2 => more2 => more2)(Pa.kept_drop(ds, i, ks, n, T, v, o, r, e))(x)((%Pa.rank_drop(ds, i, ks, n, T, v, o, r, e) : Sp.Knowns(D.Defs.keep(ds, ks), _, D.Defs.keep(r, ks)); into_go(ds, r, ks, 1n+i, hw, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), more)))

# closed names, of which each def is known, are a piece
def piece(+ds: Defs(), +ks: Names(), +hw: Rc.Closed.in(ds, ks), xs: Sp.KnownsIn(ds, ks, 0n, ds)) -> Sp.Piece<ks, D.Defs.keep(ds, ks)>:
  Sp.Piece{hw, (%Pa.rank_zero(ds, ks) : Sp.Knowns(D.Defs.keep(ds, ks), _, D.Defs.keep(ds, ks)); into_go(ds, ds, ks, 0n, hw, Pa.drop_zero(ds), xs))}

type Onto<-h: Bool, -ds: Defs(), -ks: Names(), -i: Nat, -r: Defs()> is Data:
  Onto{x: Sp.Known.if(h, ds, i), more: Sp.Knowns(D.Defs.keep(ds, ks), Pb.rank.if(h, Pb.rank(ds, i, ks)), r)}

def onto_go(+ds: Defs(), rest: Defs(), +ks: Names(), +i: Nat, +hw: Rc.Closed.in(ds, ks), +e: {Pa.drop(ds, i) == rest : Defs()}, xs: Sp.Knowns(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), D.Defs.keep(rest, ks))) -> Sp.KnownsIn(ds, ks, i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      {\{Onto: x2 => more3 => Sp.And{x2, onto_go(ds, r, ks, 1n+i, hw, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), (%Equal.sym(Nat, Pb.rank(ds, 1n+i, ks), Pb.rank.if(Th.Names.has(ks, n), Pb.rank(ds, i, ks)), Pa.rank_drop(ds, i, ks, n, T, v, o, r, e)) : Sp.Knowns(D.Defs.keep(ds, ks), _, D.Defs.keep(r, ks)); more3))}; \{}} : @x3: Onto<Th.Names.has(ks, n), ds, ks, i, D.Defs.keep(r, ks)> -> Sp.And<Sp.Known.if(Th.Names.has(ks, n), ds, i), Sp.KnownsIn(ds, ks, 1n+i, r)>}({\{True: eh2 => \{Sp.And: x => more2 => Onto{known_onto(ds, i, ks, eh2, hw, x), more2}; \{}}; \{False: eh2 => more2 => Onto{Unit{}, more2}; \{}}} : @h2: Bool -> @eh2: {Pb.kept(ds, i, ks) == h2 : Bool} -> @xs2: Sp.Knowns(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), D.Defs.keep.if(h2, Bk.Def{n, T, v, o}, D.Defs.keep(r, ks))) -> Onto<h2, ds, ks, i, D.Defs.keep(r, ks)>}(Th.Names.has(ks, n), Pa.kept_drop(ds, i, ks, n, T, v, o, r, e), xs))

# what a piece says in the book
def knowns(+ds: Defs(), +ks: Names(), x: Sp.Piece<ks, D.Defs.keep(ds, ks)>) -> Sp.KnownsIn(ds, ks, 0n, ds):
  match x:
    case Sp.Piece{hw, all}:
      onto_go(ds, ds, ks, 0n, hw, Pa.drop_zero(ds), (%Equal.sym(Nat, Pb.rank(ds, 0n, ks), 0n, Pa.rank_zero(ds, ks)) : Sp.Knowns(D.Defs.keep(ds, ks), _, D.Defs.keep(ds, ks)); all))

# each name of cs is one of ks or of js
def Covered(cs: Names(), +ks: Names(), +js: Names()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      Bool.and(Bool.or(Th.Names.has(ks, k), Th.Names.has(js, k)), Covered(rest, ks, js))

def covered(cs: Names(), +ks: Names(), +js: Names(), +k: Name(), +h: {Covered(cs, ks, js) == True{} : Bool}, hk: {Th.Names.has(cs, k) == True{} : Bool}) -> {Bool.or(Th.Names.has(ks, k), Th.Names.has(js, k)) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.ff({Bool.or(Th.Names.has(ks, k), Th.Names.has(js, k)) == True{} : Bool}, hk)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b2 => @hk2: {Bool.or(b2, Th.Names.has(rest, k)) == True{} : Bool} -> {Bool.or(Th.Names.has(ks, k), Th.Names.has(js, k)) == True{} : Bool}, eb => hk2 => (%Np.name.eq(j, k, eb) : {Bool.or(Th.Names.has(ks, _), Th.Names.has(js, _)) == True{} : Bool}; K.and.l(Bool.or(Th.Names.has(ks, j), Th.Names.has(js, j)), Covered(rest, ks, js), h)), eb => hk2 => covered(rest, ks, js, k, K.and.r(Bool.or(Th.Names.has(ks, j), Th.Names.has(js, j)), Covered(rest, ks, js), h), hk2))(hk)

def join(-ds: Defs(), rest: Defs(), +ks: Names(), +js: Names(), +cs: Names(), +i: Nat, +h: {Covered(cs, ks, js) == True{} : Bool}, xs: Sp.KnownsIn(ds, ks, i, rest), ys: Sp.KnownsIn(ds, js, i, rest)) -> Sp.KnownsIn(ds, cs, i, rest):
  match rest xs ys:
    case Nil{} _ _:
      Unit{}
    case Con{Bk.Def{+k, _, _, _}, +r} Sp.And{x, xs} Sp.And{y, ys}:
      Sp.And{{\{False: _ => _ => h2 => x2 => y2 => Unit{}; \{True: \{True: _ => h2 => x2 => y2 => x2; \{False: \{True: h2 => x2 => y2 => y2; \{False: h2 => x2 => y2 => K.ff(Sp.Known<ds, i>, h2({==})); \{}}}; \{}}}; \{}}} : @c2: Bool -> @a2: Bool -> @b2: Bool -> @h2: ({c2 == True{} : Bool} -> {Bool.or(a2, b2) == True{} : Bool}) -> @x2: Sp.Known.if(a2, ds, i) -> @y2: Sp.Known.if(b2, ds, i) -> Sp.Known.if(c2, ds, i)}(Th.Names.has(cs, k), Th.Names.has(ks, k), Th.Names.has(js, k), a => covered(cs, ks, js, k, h, a), x, y), join(ds, r, ks, js, cs, 1n+i, h, xs, ys)}

def less(-ds: Defs(), rest: Defs(), +ks: Names(), +cs: Names(), +i: Nat, +h: {Th.Names.within(cs, ks) == True{} : Bool}, xs: Sp.KnownsIn(ds, ks, i, rest)) -> Sp.KnownsIn(ds, cs, i, rest):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, _, _, _}, +r} Sp.And{x, xs}:
      Sp.And{{\{False: _ => h2 => x2 => Unit{}; \{True: \{True: h2 => x2 => x2; \{False: h2 => x2 => K.ff(Sp.Known<ds, i>, h2({==})); \{}}}; \{}}} : @c2: Bool -> @a2: Bool -> @h2: ({c2 == True{} : Bool} -> {a2 == True{} : Bool}) -> @x2: Sp.Known.if(a2, ds, i) -> Sp.Known.if(c2, ds, i)}(Th.Names.has(cs, k), Th.Names.has(ks, k), x => within_has(cs, ks, k, h, x), x), less(ds, r, ks, cs, 1n+i, h, xs)}

# a closed part of a piece is one
def piece_less(+ds: Defs(), +ks: Names(), +cs: Names(), +h: {Th.Names.within(cs, ks) == True{} : Bool}, +hw: Rc.Closed.in(ds, cs), x: Sp.Piece<ks, D.Defs.keep(ds, ks)>) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  piece(ds, cs, hw, less(ds, ds, ks, cs, 0n, h, knowns(ds, ks, x)))
