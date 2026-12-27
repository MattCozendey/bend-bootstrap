import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/sums.bend as U
import ./state.bend as St
import ./impl.bend as I
import ./top_core.bend as Co
import ./part_run.bend as Rc
import ./part_proof.bend as Pp
import ./heads.bend as He
import ./laws.bend as Lp
import ./seal_book.bend as Sb
import ./sealed.bend as Se
import ./seal_told.bend as Tl
import ../laws.bend as La

# A def that is not opaque does not rest on opaque bodies
# =======================================================

def Name() -> Data:
  List<&2, Word(8n)>

def ds_shut(+c: St.Ctx, -ds: Sb.Defs(), e: {St.Ctx.ds(c) == ds : List<&2, Bk.Def>}) -> {St.Ctx.ds(Tl.Shut(c)) == Se.Sealed(ds) : List<&2, Bk.Def>}:
  match c:
    case St.Ctx{k, N, es, w0, d}:
      Equal.cong(List<&2, Bk.Def>, List<&2, Bk.Def>, x => Se.Sealed(x), es, ds, e)

# what is known at the place of the index i is known at i
def at_index(-ds: Sb.Defs(), -self: U32, +i: Nat, ps: St.Placed(Se.Sealed(ds), self, i), -c: St.Ctx, +ed: {St.Ctx.ds(Tl.Shut(c)) == Se.Sealed(ds) : List<&2, Bk.Def>}, t: I.Told<Tl.Shut(c), self>) -> I.Good<Se.Sealed(ds), i>:
  match t:
    case I.Told{+j, pj, g}:
      %Rc.one_index(Se.Sealed(ds), self, j, i, (%ed : St.Placed(_, self, j); pj), ps) : I.Good<Se.Sealed(ds), _>
      (%ed : I.Good<_, j>; g)

def asked_sealed(+ds: Sb.Defs(), +i: U32, hn: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, -c: St.Ctx, ed: {St.Ctx.ds(Tl.Shut(c)) == Se.Sealed(ds) : List<&2, Bk.Def>}, -k: Name(), -T: Bk.Term, -v: Bk.Term,
  at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, +j: Nat, +ps: St.Placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j), +g: I.Good<ds, j>,
  f: Tl.Plain<ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> I.Told<Tl.Shut(c), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>) -> I.Good<Se.Sealed(ds), U32.to_nat(i)>:
  +e : {U32.to_nat(i) == j : Nat} = Pp.self_at(ds, U.U(List.length(&2, Bk.Def, ds)), i, j, N.fits.le(32n, j, List.length(&2, Bk.Def, ds), K.lt.weak(j, List.length(&2, Bk.Def, ds), Lp.good_lt(ds, j, g, ds, {==})), hn), List.length(&2, Bk.Def, ds), {==}, {==}, ps)
  +pi : St.Placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), U32.to_nat(i)) = Pp.place_of(ds, Nil{}, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), U32.to_nat(i), j, e, ps)
  at_index(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), U32.to_nat(i), Tl.placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), U32.to_nat(i), pi), c, ed, f(Tl.Plain{U32.to_nat(i), k, T, v, pi, at}))

def told_sealed(+ds: Sb.Defs(), +i: U32, hn: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, -c: St.Ctx, +ex: {St.Ctx.ds(c) == ds : List<&2, Bk.Def>}, ed: {St.Ctx.ds(Tl.Shut(c)) == Se.Sealed(ds) : List<&2, Bk.Def>}, -k: Name(), -T: Bk.Term, -v: Bk.Term,
  at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, t: I.Told<c, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>,
  f: Tl.Plain<ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> I.Told<Tl.Shut(c), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>) -> I.Good<Se.Sealed(ds), U32.to_nat(i)>:
  match t:
    case I.Told{+j, ps, g}:
      asked_sealed(ds, i, hn, c, ed, k, T, v, at, j, (%ex : St.Placed(_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j); ps), (%ex : I.Good<_, j>; g), f)

def ctx_shut(-c: St.Ctx, -ds: Sb.Defs(), e: {St.Ctx.ds(c) == ds : List<&2, Bk.Def>}, -self: U32, t: I.Run<c, self>) -> {St.Ctx.ds(Tl.Shut(c)) == Se.Sealed(ds) : List<&2, Bk.Def>}:
  match t:
    case I.Run{+x, +ex, w, m, us, k, steps, m2, us2, b, ok, fi, fu, hl, _, eq, al, h1}:
      %ex : {St.Ctx.ds(Tl.Shut(_)) == Se.Sealed(ds) : List<&2, Bk.Def>}
      ds_shut(x, ds, (%Equal.sym(St.Ctx, x, c, ex) : {St.Ctx.ds(_) == ds : List<&2, Bk.Def>}; e))

def ran_sealed(+ds: Sb.Defs(), -n: Nat, -k: Name(), -T: Bk.Term, -v: Bk.Term, at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, q: Lp.Ran<ds, n>) -> I.Good<Se.Sealed(ds), n>:
  match q:
    case Lp.Ran{+i, +en, x, +ex, nb, t}:
      +t2 : I.Run<x, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> = (%ex : I.Run<x, Co.Self(U.U(List.length(&2, Bk.Def, _)), i)>; t)
      +xe = Equal.sym(List<&2, Bk.Def>, St.Ctx.ds(x), ds, ex)
      %Equal.sym(Nat, n, U32.to_nat(i), en) : I.Good<Se.Sealed(ds), _>
      told_sealed(ds, i, (%ex : {N.fits(32n, List.length(&2, Bk.Def, _)) == True{} : Bool}; nb), x, ex, ctx_shut(x, ds, ex, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), t2), k, T, v,
        (%en : {List.get(&2, Bk.Def, ds, _) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}; at), I.told_of(x, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), t2),
        a => Tl.told_shut(x, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), (%xe : Tl.Plain<_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>; a), t2))

# as Data
def seals(+ds: Sb.Defs(), +es: Sb.Defs(), +i: Nat, -k: Name(), -T: Bk.Term, -v: Bk.Term, at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, h: La.Defs.Resealed(ds, es), f: La.Found<ds, i>) -> I.Good<es, i>:
  He.fact(Se.Sealed(ds), es, Sb.heads(ds, es, h), i, ran_sealed(ds, i, k, T, v, at, Lp.found_ran(ds, i, f)))

def Law.Seals() -> La.Law.Seals():
  +ds => +es => +i => +k => +T => +v => at => h => f => Lp.good_of(es, i, seals(ds, es, i, k, T, v, at, h, f))
