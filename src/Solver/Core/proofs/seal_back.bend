import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ./meaning.bend as Mg
import ./state.bend as St
import ./impl.bend as I
import ./part_run.bend as Rc
import ./seal_book.bend as Sb
import ./seal_told.bend as Tl
import ./sealed.bend as Se
import ./heads_typed.bend as Hd
import ./heads_live.bend as Hl

# What the sealed book tells of a def that is not opaque
# ======================================================

# a def that is not opaque is the same in the sealed book, so what the shut state tells of it, the state tells
# a def that is not opaque is the same in the sealed book
def get_plain(+ds: Sb.Defs(), +j: Nat, -n: Mg.Name, -T: Bk.Term, -v: Bk.Term, h: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, False{}}} : Maybe<&2, Bk.Def>}) ->
  {List.get(&2, Bk.Def, Se.Sealed(ds), j) == Some{Bk.Def{n, T, v, False{}}} : Maybe<&2, Bk.Def>}:
  Equal.trans(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, Se.Sealed(ds), j), Sb.Got(List.get(&2, Bk.Def, ds, j)), Some{Bk.Def{n, T, v, False{}}}, Sb.get_all(ds, j),
    Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Bk.Def>, m => Sb.Got(m), List.get(&2, Bk.Def, ds, j), Some{Bk.Def{n, T, v, False{}}}, h))

def Name.of(m: Maybe<&2, Bk.Def>) -> Mg.Name:
  match m:
    case Some{Bk.Def{k, _, _, _}}:
      k
    case None{}:
      Nil{}

def good_unshut(+ds: Sb.Defs(), +i: Nat, -n: Mg.Name, -T0: Bk.Term, -v0: Bk.Term, +at0: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{n, T0, v0, False{}}} : Maybe<&2, Bk.Def>}, g: I.Good<Se.Sealed(ds), i>) -> I.Good<ds, i>:
  match g:
    case I.Good{k, +T, +v, +o, at, fi, pT, pv, ec, lv}:
      +at2 = Equal.trans(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{n, T0, v0, False{}}}, Some{Bk.Def{k, T, v, o}}, at0,
        Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{n, T0, v0, False{}}}, List.get(&2, Bk.Def, Se.Sealed(ds), i), Some{Bk.Def{k, T, v, o}},
          Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, Se.Sealed(ds), i), Some{Bk.Def{n, T0, v0, False{}}}, get_plain(ds, i, n, T0, v0, at0)), at))
      +nm = Name.of(List.get(&2, Bk.Def, ds, i))
      +ek = Equal.cong(Maybe<&2, Bk.Def>, Mg.Name, m => Name.of(m), List.get(&2, Bk.Def, ds, i), Some{Bk.Def{k, T, v, o}}, at2)
      I.Good{k, T, v, o, at2,
        (%ek : {Lv.Book.index(ds, _) == Some{i} : Maybe<&2, Nat>};
         Equal.trans(Maybe<&2, Nat>, Lv.Book.index(ds, nm), Lv.Book.index(Se.Sealed(ds), nm), Some{i}, Sb.index_sealed(ds, nm),
           (%Equal.sym(Mg.Name, nm, k, ek) : {Lv.Book.index(Se.Sealed(ds), _) == Some{i} : Maybe<&2, Nat>}; fi))),
        Hd.typed(Se.Sealed(ds), ds, Se.own_heads(ds), Nil{}, T, Th.Term.T1(), pT),
        Hd.typed(Se.Sealed(ds), ds, Se.own_heads(ds), Nil{}, v, T, pv),
        ec,
        Equal.trans(Bool, Lv.Def.is_live(ds, i, v), Lv.Def.is_live(Se.Sealed(ds), i, v), True{}, Equal.sym(Bool, Lv.Def.is_live(Se.Sealed(ds), i, v), Lv.Def.is_live(ds, i, v), Hl.is_live(Se.Sealed(ds), ds, Se.own_heads(ds), i, v)), lv)}

def told_unshut(+c: St.Ctx, +self: U32, a: Tl.Plain<St.Ctx.ds(c), self>, t: I.Told<Tl.Shut(c), self>) -> I.Told<c, self>:
  match c a t:
    case St.Ctx{+cc, +N, +ds, +w0, +d} Tl.Plain{+j, n, T0, v0, +pa, at0} I.Told{+i, +pt, g}:
      +pt2 = {(%Equal.sym(Nat, List.length(&2, Bk.Def, ds), List.length(&2, Bk.Def, Se.Sealed(ds)), Sb.len_sealed(ds)) : {Nat.add(U32.to_nat(self), _) == Nat.add(i, St.Whole(16777216, i)) : Nat}; pt) : St.Placed(ds, self, i)}
      I.Told{i, pt2, good_unshut(ds, i, n, T0, v0, (%Rc.one_index(ds, self, j, i, pa, pt2) : {List.get(&2, Bk.Def, ds, _) == Some{Bk.Def{n, T0, v0, False{}}} : Maybe<&2, Bk.Def>}; at0), g)}
