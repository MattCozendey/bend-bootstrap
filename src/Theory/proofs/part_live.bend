import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Solver/Core/proofs/heads_live.bend as Hl
import ../live.bend as Lv
import ./part_book.bend as Pb
import ../../Shared/proofs/bools.bend as Bo
import ../../Solver/Core/proofs/terms.bend as Te
import ./terms.bend as Te2

# The live check in a part of a book
# ==================================
#
# The live check reads of the book only where the called names are, before the def, at it or after it. A
# part keeps that order for its names, so a def of the part whose body has only names of the part passes the
# check in the part when it passes it in the book, and the other way. The cases are made by a script from
# ../live.bend.

def head_within(t: Bk.Term, +ks: List<&2, Pb.Name()>, +hw: K.Yes(Sl.Term.within(t, ks))) -> K.Yes(Sl.Term.within(Ev.Term.head(t), ks)):
  match t:
    case Bk.Term.Var{_}:
      hw
    case Bk.Term.Ref{_}:
      hw
    case Bk.Term.Ann{_, +T1}:
      hw
    case Bk.Term.Let{_, _, _}:
      hw
    case Bk.Term.Typ{_}:
      hw
    case Bk.Term.Min{_, _}:
      hw
    case Bk.Term.All{_, +A1, +B1}:
      hw
    case Bk.Term.Lam{_, _}:
      hw
    case Bk.Term.App{_, +f, +x}:
      head_within(f, ks, K.and.l(Sl.Term.within(f, ks), Sl.Term.within(x, ks), hw))
    case Bk.Term.Sig{_, +A1, +B1}:
      hw
    case Bk.Term.Tup{_, _, _}:
      hw
    case Bk.Term.Prj{_}:
      hw
    case Bk.Term.Enu{_}:
      hw
    case Bk.Term.Lab{_}:
      hw
    case Bk.Term.Mat{_, _, _}:
      hw
    case Bk.Term.Efq{}:
      hw
    case Bk.Term.Eql{_, _, +T1}:
      hw
    case Bk.Term.Rfl{}:
      hw
    case Bk.Term.Rwt{_, +P1, _}:
      hw

def head_same(t: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: K.Yes(Pb.kept(ds, i, ks)), +hw: K.Yes(Sl.Term.within(t, ks)), +xs: List<&2, Ev.Arg>, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>) -> {Lv.Term.called.head(t, xs, Lv.Guard{ds, i, cols, tags, hits}) == Lv.Term.called.head(t, xs, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+k}:
      Pb.called_keep(ds, i, ks, k, ek, hw, u => Lv.Arg.descend(xs, Lv.Guard{ds, i, cols, tags, hits}, 0n), u => Lv.Arg.descend(xs, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, 0n), Hl.descend(xs, ds, i, D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits, 0n))
    case Bk.Term.Ann{_, T1}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, A1, B1}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, A1, B1}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, P1, _}:
      {==}

def called(+t: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: K.Yes(Pb.kept(ds, i, ks)), +hw: K.Yes(Sl.Term.within(t, ks)), +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>) -> {Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, t) == Lv.Term.called(Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, t) : Bool}:
  head_same(Ev.Term.head(t), ds, i, ks, ek, head_within(t, ks, hw), Ev.Term.args(t, Nil{}), cols, tags, hits)

# The check
# ---------

def live(t: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: K.Yes(Pb.kept(ds, i, ks)), +hw: K.Yes(Sl.Term.within(t, ks)), +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +top: Bool) -> {Lv.Term.live(t, Lv.Guard{ds, i, cols, tags, hits}, top) == Lv.Term.live(t, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, top) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+k}:
      Hl.or_same(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, t), u => Lv.Term.called(Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, t), called(t, ds, i, ks, ek, hw, cols, tags, hits))
    case Bk.Term.Ann{+x, +T}:
      live(x, ds, i, ks, ek, K.and.l(Sl.Term.within(x, ks), Sl.Term.within(T, ks), hw), cols, tags, hits, True{})
    case Bk.Term.Let{+q, +v, +f}:
      -t3 = Te2.allows.uses(q, f)
      -t2 = Lv.Term.live(v, Lv.Guard{ds, i, cols, tags, hits}, True{})
      -t4 = Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => t2)
      -t1 = Lv.Term.live(v, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{})
      -t5 = Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => t1)
      Bo.and.both(Bool.and(t3, t4), Lv.Term.live(f, Lv.Guard{ds, i, cols, Con{None{}, tags}, hits}, True{}), Bool.and(t3, t5), Lv.Term.live(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, Con{None{}, tags}, hits}, True{}), Bo.and.both(t3, t4, t3, t5, {==}, Hl.or_same(Bool.not(Ev.Quan.live(q)), u => t2, u => t1, live(v, ds, i, ks, ek, K.and.l(Sl.Term.within(v, ks), Sl.Term.within(f, ks), hw), cols, tags, hits, True{}))), live(f, ds, i, ks, ek, K.and.r(Sl.Term.within(v, ks), Sl.Term.within(f, ks), hw), cols, Con{None{}, tags}, hits, True{}))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+a, +b}:
      Bo.and.both(Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(a, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), live(a, ds, i, ks, ek, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), cols, tags, hits, True{}), live(b, ds, i, ks, ek, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), cols, tags, hits, True{}))
    case Bk.Term.All{_, A1, B1}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      Bo.and.both(Te2.allows.uses(q, f), Lv.Term.live(f, Lv.Guard{ds, i, cols, Con{None{}, tags}, hits}, True{}), Te2.allows.uses(q, f), Lv.Term.live(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, Con{None{}, tags}, hits}, True{}), {==}, live(f, ds, i, ks, ek, hw, cols, Con{None{}, tags}, hits, True{}))
    case Bk.Term.App{+q, +f, +x}:
      -t11 = Lv.Term.live(x, Lv.Guard{ds, i, cols, tags, hits}, True{})
      -t10 = Lv.Term.live(f, Lv.Guard{ds, i, cols, tags, hits}, False{})
      -t9 = Lv.Term.live(x, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{})
      -t8 = Lv.Term.live(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, False{})
      -t7 = Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, t)
      -t6 = Lv.Term.called(Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, t)
      Bo.and.both(Bool.and(Lv.Bool.or_else(Bool.not(top), u => t7), t10), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => t11), Bool.and(Lv.Bool.or_else(Bool.not(top), u => t6), t8), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => t9), Bo.and.both(Lv.Bool.or_else(Bool.not(top), u => t7), t10, Lv.Bool.or_else(Bool.not(top), u => t6), t8, Hl.or_same(Bool.not(top), u => t7, u => t6, called(t, ds, i, ks, ek, hw, cols, tags, hits)), live(f, ds, i, ks, ek, K.and.l(Sl.Term.within(f, ks), Sl.Term.within(x, ks), hw), cols, tags, hits, False{})), Hl.or_same(Bool.not(Ev.Quan.live(q)), u => t11, u => t9, live(x, ds, i, ks, ek, K.and.r(Sl.Term.within(f, ks), Sl.Term.within(x, ks), hw), cols, tags, hits, True{})))
    case Bk.Term.Sig{_, A1, B1}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      -t13 = Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{})
      -t12 = Lv.Term.live(a, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{})
      Bo.and.both(Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => t13), Lv.Term.live(b, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => t12), Lv.Term.live(b, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), Hl.or_same(Bool.not(Ev.Quan.live(q)), u => t13, u => t12, live(a, ds, i, ks, ek, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), cols, tags, hits, True{})), live(b, ds, i, ks, ek, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), cols, tags, hits, True{}))
    case Bk.Term.Prj{+h}:
      live(h, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      Bo.and.both(Lv.Term.live(h, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(m, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), Lv.Term.live(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), live(h, ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, True{}), live(m, ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, True{}))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      Bo.and.both(Lv.Term.live(e, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(f, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(e, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), Lv.Term.live(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), live(e, ds, i, ks, ek, K.and.l(Sl.Term.within(e, ks), Sl.Term.within(P, ks), K.and.l(Te.and.within(e, ks, P), Sl.Term.within(f, ks), hw)), cols, tags, hits, True{}), live(f, ds, i, ks, ek, K.and.r(Te.and.within(e, ks, P), Sl.Term.within(f, ks), hw), cols, tags, hits, True{}))

def tree(t: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: K.Yes(Pb.kept(ds, i, ks)), +hw: K.Yes(Sl.Term.within(t, ks)), +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>) -> {Lv.Term.tree(t, Lv.Guard{ds, i, cols, tags, hits}, ps) == Lv.Term.tree(t, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, ps) : Bool}:
  match t ps:
    case Bk.Term.Lam{+q, +f} Nil{}:
      +t2 = Te2.Piece.of2(cols, ps)
      +t1 = Lv.Cols.add(cols, Ev.Quan.live(q))
      Bo.and.both(Te2.allows.uses(q, f), Lv.Term.tree(f, Lv.Guard{ds, i, t1, Con{Some{t2}, tags}, hits}, ps), Te2.allows.uses(q, f), Lv.Term.tree(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), t1, Con{Some{t2}, tags}, hits}, ps), {==}, tree(f, ds, i, ks, ek, hw, t1, Con{Some{t2}, tags}, hits, ps))
    case Bk.Term.Lam{+q, +f} Con{+p1, +rest}:
      Bo.and.both(Te2.allows.uses(q, f), Lv.Term.tree(f, Lv.Guard{ds, i, cols, Con{p1, tags}, hits}, rest), Te2.allows.uses(q, f), Lv.Term.tree(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, Con{p1, tags}, hits}, rest), {==}, tree(f, ds, i, ks, ek, hw, cols, Con{p1, tags}, hits, rest))
    case Bk.Term.Prj{+h} Nil{}:
      tree(h, ds, i, ks, ek, hw, Lv.Cols.add(cols, True{}), tags, hits, Con{Lv.Piece.field(Some{Te2.Piece.of2(cols, ps)}, False{}), Con{Lv.Piece.field(Some{Te2.Piece.of2(cols, ps)}, True{}), ps}})
    case Bk.Term.Prj{+h} Con{+p1, +rest}:
      tree(h, ds, i, ks, ek, hw, cols, tags, hits, Con{Lv.Piece.field(p1, False{}), Con{Lv.Piece.field(p1, True{}), rest}})
    case Bk.Term.Mat{+k, +h, +m} Nil{}:
      +t4 = Te2.Piece.of2(cols, ps)
      +t3 = Lv.Cols.add(cols, True{})
      Bo.and.both(Lv.Term.tree(h, Lv.Guard{ds, i, t3, tags, Con{Lv.Hit{List.length(&2, Bool, cols), ps, k}, hits}}, ps), Lv.Term.tree(m, Lv.Guard{ds, i, t3, tags, hits}, Con{Some{t4}, ps}), Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), t3, tags, Con{Lv.Hit{List.length(&2, Bool, cols), ps, k}, hits}}, ps), Lv.Term.tree(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), t3, tags, hits}, Con{Some{t4}, ps}), tree(h, ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), t3, tags, Con{Lv.Hit{List.length(&2, Bool, cols), ps, k}, hits}, ps), tree(m, ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), t3, tags, hits, Con{Some{t4}, ps}))
    case Bk.Term.Mat{_, +h, +m} Con{None{}, +rest}:
      Bo.and.both(Lv.Term.tree(h, Lv.Guard{ds, i, cols, tags, hits}, rest), Lv.Term.tree(m, Lv.Guard{ds, i, cols, tags, hits}, ps), Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, rest), Lv.Term.tree(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, ps), tree(h, ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, rest), tree(m, ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, ps))
    case Bk.Term.Mat{+k, +h, +m} Con{Some{Lv.Piece{+pj, +pp}}, +rest}:
      Bo.and.both(Lv.Term.tree(h, Lv.Guard{ds, i, cols, tags, Con{Lv.Hit{pj, pp, k}, hits}}, rest), Lv.Term.tree(m, Lv.Guard{ds, i, cols, tags, hits}, ps), Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, Con{Lv.Hit{pj, pp, k}, hits}}, rest), Lv.Term.tree(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, ps), tree(h, ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, Con{Lv.Hit{pj, pp, k}, hits}, rest), tree(m, ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, ps))
    case Bk.Term.Var{+i1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Ref{+k1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Ann{+x1, +T1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Let{+q1, +v1, +f1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Typ{+q1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Min{+a1, +b1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.All{+q1, +A1, +B1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Var{+i1}} +ps:
      Hl.tree_app(Lv.Term.node(t), u => Lv.Term.tree(f, Lv.Guard{ds, i, cols, tags, hits}, Con{Lv.Tags.at(tags, i1), ps}), u => Lv.Term.tree(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, Con{Lv.Tags.at(tags, i1), ps}), u => Lv.Term.live(t, Lv.Guard{ds, i, cols, tags, hits}, True{}), u => Lv.Term.live(t, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, True{}), tree(f, ds, i, ks, ek, K.and.l(Sl.Term.within(f, ks), True{}, hw), cols, tags, hits, Con{Lv.Tags.at(tags, i1), ps}), live(t, ds, i, ks, ek, hw, cols, tags, hits, True{}))
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+k1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+x1, +T1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Let{+q1, +v1, +f1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+q1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Min{+a1, +b1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.All{+q1, +A1, +B1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+q1, +f1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.App{+q1, +f1, +x1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+q1, +A1, +B1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+q1, +a1, +b1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+h1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+ks1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+k1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+k1, +h1, +m1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+a1, +b1, +T1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+e1, +P1, +f1}} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Sig{+q1, +A1, +B1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Tup{+q1, +a1, +b1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Enu{+ks1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Lab{+k1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Efq{} +ps:
      {==}
    case Bk.Term.Eql{+a1, +b1, +T1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Rfl{} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})
    case Bk.Term.Rwt{+e1, +P1, +f1} +ps:
      live(t, ds, i, ks, ek, hw, cols, tags, hits, True{})

# a def of the part is live there when it is live in the book, and the other way
def is_live(+ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: K.Yes(Pb.kept(ds, i, ks)), +v: Bk.Term, +hw: K.Yes(Sl.Term.within(v, ks))) -> {Lv.Def.is_live(ds, i, v) == Lv.Def.is_live(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), v) : Bool}:
  tree(v, ds, i, ks, ek, hw, Nil{}, Nil{}, Nil{}, Nil{})
