import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Solver/Core/proofs/heads_live.bend as Hl
import ../live.bend as Lv
import ./part_book.bend as Pb

# The live check in a part of a book
# ==================================
#
# The live check reads of the book only where the called names are, before the def, at it or after it. A
# part keeps that order for its names, so a def of the part whose body has only names of the part passes the
# check in the part when it passes it in the book, and the other way. The cases are made by a script from
# ../live.bend.

def head_within(t: Bk.Term, +ks: List<&2, Pb.Name()>, +hw: {Sl.Term.within(t, ks) == True{} : Bool}) -> {Sl.Term.within(Ev.Term.head(t), ks) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i1}:
      hw
    case Bk.Term.Ref{+k1}:
      hw
    case Bk.Term.Ann{+x1, +T1}:
      hw
    case Bk.Term.Let{+q1, +v1, +f1}:
      hw
    case Bk.Term.Typ{+q1}:
      hw
    case Bk.Term.Min{+a1, +b1}:
      hw
    case Bk.Term.All{+q1, +A1, +B1}:
      hw
    case Bk.Term.Lam{+q1, +f1}:
      hw
    case Bk.Term.App{+q, +f, +x}:
      head_within(f, ks, K.and.l(Sl.Term.within(f, ks), Sl.Term.within(x, ks), hw))
    case Bk.Term.Sig{+q1, +A1, +B1}:
      hw
    case Bk.Term.Tup{+q1, +a1, +b1}:
      hw
    case Bk.Term.Prj{+h1}:
      hw
    case Bk.Term.Enu{+ks1}:
      hw
    case Bk.Term.Lab{+k1}:
      hw
    case Bk.Term.Mat{+k1, +h1, +m1}:
      hw
    case Bk.Term.Efq{}:
      hw
    case Bk.Term.Eql{+a1, +b1, +T1}:
      hw
    case Bk.Term.Rfl{}:
      hw
    case Bk.Term.Rwt{+e1, +P1, +f1}:
      hw

def head_same(t: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: {Sl.Term.within(t, ks) == True{} : Bool}, +xs: List<&2, Ev.Arg>, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>) -> {Lv.Term.called.head(t, xs, Lv.Guard{ds, i, cols, tags, hits}) == Lv.Term.called.head(t, xs, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}) : Bool}:
  match t:
    case Bk.Term.Var{i1}:
      {==}
    case Bk.Term.Ref{+k}:
      Pb.called_keep(ds, i, ks, k, ek, hw, u => Lv.Arg.descend(xs, Lv.Guard{ds, i, cols, tags, hits}, 0n), u => Lv.Arg.descend(xs, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, 0n), Hl.descend(xs, ds, i, D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits, 0n))
    case Bk.Term.Ann{x1, T1}:
      {==}
    case Bk.Term.Let{q1, v1, f1}:
      {==}
    case Bk.Term.Typ{q1}:
      {==}
    case Bk.Term.Min{a1, b1}:
      {==}
    case Bk.Term.All{q1, A1, B1}:
      {==}
    case Bk.Term.Lam{q1, f1}:
      {==}
    case Bk.Term.App{q1, f1, x1}:
      {==}
    case Bk.Term.Sig{q1, A1, B1}:
      {==}
    case Bk.Term.Tup{q1, a1, b1}:
      {==}
    case Bk.Term.Prj{h1}:
      {==}
    case Bk.Term.Enu{ks1}:
      {==}
    case Bk.Term.Lab{k1}:
      {==}
    case Bk.Term.Mat{k1, h1, m1}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a1, b1, T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e1, P1, f1}:
      {==}

def called(+t: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: {Sl.Term.within(t, ks) == True{} : Bool}, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>) -> {Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, t) == Lv.Term.called(Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, t) : Bool}:
  head_same(Ev.Term.head(t), ds, i, ks, ek, head_within(t, ks, hw), Ev.Term.args(t, Nil{}), cols, tags, hits)

# The check
# ---------

def live(t: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: {Sl.Term.within(t, ks) == True{} : Bool}, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +top: Bool) -> {Lv.Term.live(t, Lv.Guard{ds, i, cols, tags, hits}, top) == Lv.Term.live(t, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, top) : Bool}:
  match t:
    case Bk.Term.Var{i1}:
      {==}
    case Bk.Term.Ref{+k}:
      Hl.or_same(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, Bk.Term.Ref{k}), u => Lv.Term.called(Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, Bk.Term.Ref{k}), called(Bk.Term.Ref{k}, ds, i, ks, ek, hw, cols, tags, hits))
    case Bk.Term.Ann{+x, +T}:
      live(x, ds, i, ks, ek, K.and.l(Sl.Term.within(x, ks), Sl.Term.within(T, ks), hw), cols, tags, hits, True{})
    case Bk.Term.Let{+q, +v, +f}:
      Hl.and_same(Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, Lv.Guard{ds, i, cols, tags, hits}, True{}))), Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}))), Lv.Term.live(f, Lv.Guard{ds, i, cols, Con{None{}, tags}, hits}, True{}), Lv.Term.live(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, Con{None{}, tags}, hits}, True{}), Hl.and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, Lv.Guard{ds, i, cols, tags, hits}, True{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{})), {==}, Hl.or_same(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, Lv.Guard{ds, i, cols, tags, hits}, True{}), u => Lv.Term.live(v, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), live(v, ds, i, ks, ek, K.and.l(Sl.Term.within(v, ks), Sl.Term.within(f, ks), hw), cols, tags, hits, True{}))), live(f, ds, i, ks, ek, K.and.r(Sl.Term.within(v, ks), Sl.Term.within(f, ks), hw), cols, Con{None{}, tags}, hits, True{}))
    case Bk.Term.Typ{q1}:
      {==}
    case Bk.Term.Min{+a, +b}:
      Hl.and_same(Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(a, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), live(a, ds, i, ks, ek, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), cols, tags, hits, True{}), live(b, ds, i, ks, ek, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), cols, tags, hits, True{}))
    case Bk.Term.All{q1, A1, B1}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      Hl.and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.live(f, Lv.Guard{ds, i, cols, Con{None{}, tags}, hits}, True{}), Lv.Term.live(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, Con{None{}, tags}, hits}, True{}), {==}, live(f, ds, i, ks, ek, hw, cols, Con{None{}, tags}, hits, True{}))
    case Bk.Term.App{+q, +f, +x}:
      Hl.and_same(Bool.and(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, Bk.Term.App{q, f, x})), Lv.Term.live(f, Lv.Guard{ds, i, cols, tags, hits}, False{})), Bool.and(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, Bk.Term.App{q, f, x})), Lv.Term.live(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, Lv.Guard{ds, i, cols, tags, hits}, True{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{})), Hl.and_same(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, Bk.Term.App{q, f, x})), Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, Bk.Term.App{q, f, x})), Lv.Term.live(f, Lv.Guard{ds, i, cols, tags, hits}, False{}), Lv.Term.live(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, False{}), Hl.or_same(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, Bk.Term.App{q, f, x}), u => Lv.Term.called(Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, Bk.Term.App{q, f, x}), called(Bk.Term.App{q, f, x}, ds, i, ks, ek, hw, cols, tags, hits)), live(f, ds, i, ks, ek, K.and.l(Sl.Term.within(f, ks), Sl.Term.within(x, ks), hw), cols, tags, hits, False{})), Hl.or_same(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, Lv.Guard{ds, i, cols, tags, hits}, True{}), u => Lv.Term.live(x, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), live(x, ds, i, ks, ek, K.and.r(Sl.Term.within(f, ks), Sl.Term.within(x, ks), hw), cols, tags, hits, True{})))
    case Bk.Term.Sig{q1, A1, B1}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      Hl.and_same(Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{})), Lv.Term.live(b, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), Hl.or_same(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{}), u => Lv.Term.live(a, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), live(a, ds, i, ks, ek, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), cols, tags, hits, True{})), live(b, ds, i, ks, ek, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), cols, tags, hits, True{}))
    case Bk.Term.Prj{+h}:
      live(h, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Enu{ks1}:
      {==}
    case Bk.Term.Lab{k1}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      Hl.and_same(Lv.Term.live(h, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), Lv.Term.live(m, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), live(h, ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, True{}), live(m, ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, True{}))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a1, b1, T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      Hl.and_same(Lv.Term.live(e, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(e, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), Lv.Term.live(f, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), live(e, ds, i, ks, ek, K.and.l(Sl.Term.within(e, ks), Sl.Term.within(P, ks), K.and.l(Bool.and(Sl.Term.within(e, ks), Sl.Term.within(P, ks)), Sl.Term.within(f, ks), hw)), cols, tags, hits, True{}), live(f, ds, i, ks, ek, K.and.r(Bool.and(Sl.Term.within(e, ks), Sl.Term.within(P, ks)), Sl.Term.within(f, ks), hw), cols, tags, hits, True{}))

def tree(t: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: {Sl.Term.within(t, ks) == True{} : Bool}, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>) -> {Lv.Term.tree(t, Lv.Guard{ds, i, cols, tags, hits}, ps) == Lv.Term.tree(t, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, ps) : Bool}:
  match t ps:
    case Bk.Term.Lam{+q, +f} Nil{}:
      Hl.and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{ds, i, Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}, hits}, Nil{}), Lv.Term.tree(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}, hits}, Nil{}), {==}, tree(f, ds, i, ks, ek, hw, Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}, hits, Nil{}))
    case Bk.Term.Lam{+q, +f} Con{+p1, +rest}:
      Hl.and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{ds, i, cols, Con{p1, tags}, hits}, rest), Lv.Term.tree(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, Con{p1, tags}, hits}, rest), {==}, tree(f, ds, i, ks, ek, hw, cols, Con{p1, tags}, hits, rest))
    case Bk.Term.Prj{+h} Nil{}:
      tree(h, ds, i, ks, ek, hw, Lv.Cols.add(cols, True{}), tags, hits, Con{Lv.Piece.field(Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, False{}), Con{Lv.Piece.field(Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, True{}), Nil{}}})
    case Bk.Term.Prj{+h} Con{+p1, +rest}:
      tree(h, ds, i, ks, ek, hw, cols, tags, hits, Con{Lv.Piece.field(p1, False{}), Con{Lv.Piece.field(p1, True{}), rest}})
    case Bk.Term.Mat{+k, +h, +m} Nil{}:
      Hl.and_same(Lv.Term.tree(h, Lv.Guard{ds, i, Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}}, Nil{}), Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}}, Nil{}), Lv.Term.tree(m, Lv.Guard{ds, i, Lv.Cols.add(cols, True{}), tags, hits}, Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}}), Lv.Term.tree(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), Lv.Cols.add(cols, True{}), tags, hits}, Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}}), tree(h, ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}, Nil{}), tree(m, ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), Lv.Cols.add(cols, True{}), tags, hits, Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}}))
    case Bk.Term.Mat{+k, +h, +m} Con{None{}, +rest}:
      Hl.and_same(Lv.Term.tree(h, Lv.Guard{ds, i, cols, tags, hits}, rest), Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, rest), Lv.Term.tree(m, Lv.Guard{ds, i, cols, tags, hits}, Con{None{}, rest}), Lv.Term.tree(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, Con{None{}, rest}), tree(h, ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, rest), tree(m, ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, Con{None{}, rest}))
    case Bk.Term.Mat{+k, +h, +m} Con{Some{Lv.Piece{+pj, +pp}}, +rest}:
      Hl.and_same(Lv.Term.tree(h, Lv.Guard{ds, i, cols, tags, Con{Lv.Hit{pj, pp, k}, hits}}, rest), Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, Con{Lv.Hit{pj, pp, k}, hits}}, rest), Lv.Term.tree(m, Lv.Guard{ds, i, cols, tags, hits}, Con{Some{Lv.Piece{pj, pp}}, rest}), Lv.Term.tree(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, Con{Some{Lv.Piece{pj, pp}}, rest}), tree(h, ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, Con{Lv.Hit{pj, pp, k}, hits}, rest), tree(m, ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, Con{Some{Lv.Piece{pj, pp}}, rest}))
    case Bk.Term.Var{+i1} +ps:
      live(Bk.Term.Var{i1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Ref{+k1} +ps:
      live(Bk.Term.Ref{k1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Ann{+x1, +T1} +ps:
      live(Bk.Term.Ann{x1, T1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Let{+q1, +v1, +f1} +ps:
      live(Bk.Term.Let{q1, v1, f1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Typ{+q1} +ps:
      live(Bk.Term.Typ{q1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Min{+a1, +b1} +ps:
      live(Bk.Term.Min{a1, b1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.All{+q1, +A1, +B1} +ps:
      live(Bk.Term.All{q1, A1, B1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Var{+i1}} +ps:
      Hl.tree_app(Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{i1}}), u => Lv.Term.tree(f, Lv.Guard{ds, i, cols, tags, hits}, Con{Lv.Tags.at(tags, i1), ps}), u => Lv.Term.tree(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, Con{Lv.Tags.at(tags, i1), ps}), u => Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{i1}}, Lv.Guard{ds, i, cols, tags, hits}, True{}), u => Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{i1}}, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), tree(f, ds, i, ks, ek, K.and.l(Sl.Term.within(f, ks), True{}, hw), cols, tags, hits, Con{Lv.Tags.at(tags, i1), ps}), live(Bk.Term.App{q, f, Bk.Term.Var{i1}}, ds, i, ks, ek, hw, cols, tags, hits, True{}))
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+k1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Ref{k1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+x1, +T1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Ann{x1, T1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Let{+q1, +v1, +f1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Let{q1, v1, f1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+q1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Typ{q1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Min{+a1, +b1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Min{a1, b1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.All{+q1, +A1, +B1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.All{q1, A1, B1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+q1, +f1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Lam{q1, f1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.App{+q1, +f1, +x1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.App{q1, f1, x1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+q1, +A1, +B1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Sig{q1, A1, B1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+q1, +a1, +b1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Tup{q1, a1, b1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+h1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Prj{h1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+ks1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Enu{ks1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+k1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Lab{k1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+k1, +h1, +m1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Mat{k1, h1, m1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Efq{}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+a1, +b1, +T1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Eql{a1, b1, T1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Rfl{}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+e1, +P1, +f1}} +ps:
      live(Bk.Term.App{q, f, Bk.Term.Rwt{e1, P1, f1}}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Sig{+q1, +A1, +B1} +ps:
      live(Bk.Term.Sig{q1, A1, B1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Tup{+q1, +a1, +b1} +ps:
      live(Bk.Term.Tup{q1, a1, b1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Enu{+ks1} +ps:
      live(Bk.Term.Enu{ks1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Lab{+k1} +ps:
      live(Bk.Term.Lab{k1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Efq{} +ps:
      {==}
    case Bk.Term.Eql{+a1, +b1, +T1} +ps:
      live(Bk.Term.Eql{a1, b1, T1}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Rfl{} +ps:
      live(Bk.Term.Rfl{}, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Rwt{+e1, +P1, +f1} +ps:
      live(Bk.Term.Rwt{e1, P1, f1}, ds, i, ks, ek, hw, cols, tags, hits, True{})

# a def of the part is live there when it is live in the book, and the other way
def is_live(+ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +v: Bk.Term, +hw: {Sl.Term.within(v, ks) == True{} : Bool}) -> {Lv.Def.is_live(ds, i, v) == Lv.Def.is_live(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), v) : Bool}:
  tree(v, ds, i, ks, ek, hw, Nil{}, Nil{}, Nil{}, Nil{})
