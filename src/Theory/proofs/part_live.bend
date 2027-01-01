import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Solver/Core/proofs/heads_live.bend as Hl
import ../live.bend as Lv
import ./part_book.bend as Pb
import ../../Book/proofs/view_term.bend as Vt

# The live check in a part of a book
# ==================================
#
# The live check reads of the book only where the called names are, before the def, at it or after it. A
# part keeps that order for its names, so a def of the part whose body has only names of the part passes the
# check in the part when it passes it in the book, and the other way. The cases are made by a script from
# ../live.bend.

def head_within.Goal(u: Bk.Term, r: Bk.Term) -> Type:
  @+ks0: List<&2, Pb.Name()> -> @+hw0: {Sl.Term.within(u, ks0) == True{} : Bool} -> {Sl.Term.within(r, ks0) == True{} : Bool}

def head_within.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  ih: head_within.Goal(f, Ev.Term.head(f))) -> head_within.Goal(Bk.Term.App{q, f, x}, Ev.Term.head(Bk.Term.App{q, f, x})):
  +ks0 => +hw0 =>
    ih(ks0, K.and.l(Sl.Term.within(f, ks0), Sl.Term.within(x, ks0), hw0))

def head_within(t: Bk.Term, +ks: List<&2, Pb.Name()>, +hw: {Sl.Term.within(t, ks) == True{} : Bool}) -> {Sl.Term.within(Ev.Term.head(t), ks) == True{} : Bool}:
  Vt.term.app_ind(~Bk.Term, ~Ev.Term.head,
    ~(u => u), ~head_within.Goal,
    ~(_ => _ => hw0 => hw0),
    ~head_within.app, {==}, t)(ks, hw)

def head_same(t: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: {Sl.Term.within(t, ks) == True{} : Bool}, +xs: List<&2, Ev.Arg>, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>) -> {Lv.Term.called.head(t, xs, Lv.Guard{ds, i, cols, tags, hits}) == Lv.Term.called.head(t, xs, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}) : Bool}:
  Vt.term.at.f(1n, K.P2(Bool, Bool), t,
    u => (Lv.Term.called.head(u, xs, Lv.Guard{ds, i, cols, tags, hits}), Lv.Term.called.head(u, xs, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits})),
    _ => (True{}, True{}),
    u => r => @+hw0: {Sl.Term.within(u, ks) == True{} : Bool} -> {K.p2.fst(Bool, Bool, r) == K.p2.snd(Bool, Bool, r) : Bool},
    _ => _ => {==}, {==},
    k => hw0 => Pb.called_keep(ds, i, ks, k, ek, hw0, u => Lv.Arg.descend(xs, Lv.Guard{ds, i, cols, tags, hits}, 0n), u => Lv.Arg.descend(xs, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, 0n), Hl.descend(xs, ds, i, D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits, 0n)))(hw)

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

def tree.lam(+q: Bk.Quan, +f: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: {Sl.Term.within(f, ks) == True{} : Bool}, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, ps: List<&2, Maybe<&2, Lv.Piece>>, ih: @+ds0: List<&2, Bk.Def> -> @+i0: Nat -> @+ks0: List<&2, Pb.Name()> -> @+ek0: {Pb.kept(ds0, i0, ks0) == True{} : Bool} -> @+hw0: {Sl.Term.within(f, ks0) == True{} : Bool} -> @+cols0: List<&2, Bool> -> @+tags0: List<&2, Maybe<&2, Lv.Piece>> -> @+hits0: List<&2, Lv.Hit> -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> {Lv.Term.tree(f, Lv.Guard{ds0, i0, cols0, tags0, hits0}, ps0) == Lv.Term.tree(f, Lv.Guard{D.Defs.keep(ds0, ks0), Pb.rank(ds0, i0, ks0), cols0, tags0, hits0}, ps0) : Bool}) -> {Lv.Term.tree(Bk.Term.Lam{q, f}, Lv.Guard{ds, i, cols, tags, hits}, ps) == Lv.Term.tree(Bk.Term.Lam{q, f}, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, ps) : Bool}:
  match ps:
    case Nil{}:
      Hl.and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{ds, i, Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}, hits}, Nil{}), Lv.Term.tree(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}, hits}, Nil{}), {==}, ih(ds, i, ks, ek, hw, Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}, hits, Nil{}))
    case Con{+p1, +rest}:
      Hl.and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{ds, i, cols, Con{p1, tags}, hits}, rest), Lv.Term.tree(f, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, Con{p1, tags}, hits}, rest), {==}, ih(ds, i, ks, ek, hw, cols, Con{p1, tags}, hits, rest))

def tree.prj(+h: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: {Sl.Term.within(h, ks) == True{} : Bool}, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, ps: List<&2, Maybe<&2, Lv.Piece>>, ih: @+ds0: List<&2, Bk.Def> -> @+i0: Nat -> @+ks0: List<&2, Pb.Name()> -> @+ek0: {Pb.kept(ds0, i0, ks0) == True{} : Bool} -> @+hw0: {Sl.Term.within(h, ks0) == True{} : Bool} -> @+cols0: List<&2, Bool> -> @+tags0: List<&2, Maybe<&2, Lv.Piece>> -> @+hits0: List<&2, Lv.Hit> -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> {Lv.Term.tree(h, Lv.Guard{ds0, i0, cols0, tags0, hits0}, ps0) == Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds0, ks0), Pb.rank(ds0, i0, ks0), cols0, tags0, hits0}, ps0) : Bool}) -> {Lv.Term.tree(Bk.Term.Prj{h}, Lv.Guard{ds, i, cols, tags, hits}, ps) == Lv.Term.tree(Bk.Term.Prj{h}, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, ps) : Bool}:
  match ps:
    case Nil{}:
      ih(ds, i, ks, ek, hw, Lv.Cols.add(cols, True{}), tags, hits, Con{Lv.Piece.field(Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, False{}), Con{Lv.Piece.field(Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, True{}), Nil{}}})
    case Con{+p1, +rest}:
      ih(ds, i, ks, ek, hw, cols, tags, hits, Con{Lv.Piece.field(p1, False{}), Con{Lv.Piece.field(p1, True{}), rest}})

def tree.mat(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: {Sl.Term.within(Bk.Term.Mat{k, h, m}, ks) == True{} : Bool}, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, ps: List<&2, Maybe<&2, Lv.Piece>>, ihh: @+ds0: List<&2, Bk.Def> -> @+i0: Nat -> @+ks0: List<&2, Pb.Name()> -> @+ek0: {Pb.kept(ds0, i0, ks0) == True{} : Bool} -> @+hw0: {Sl.Term.within(h, ks0) == True{} : Bool} -> @+cols0: List<&2, Bool> -> @+tags0: List<&2, Maybe<&2, Lv.Piece>> -> @+hits0: List<&2, Lv.Hit> -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> {Lv.Term.tree(h, Lv.Guard{ds0, i0, cols0, tags0, hits0}, ps0) == Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds0, ks0), Pb.rank(ds0, i0, ks0), cols0, tags0, hits0}, ps0) : Bool}, ihm: @+ds0: List<&2, Bk.Def> -> @+i0: Nat -> @+ks0: List<&2, Pb.Name()> -> @+ek0: {Pb.kept(ds0, i0, ks0) == True{} : Bool} -> @+hw0: {Sl.Term.within(m, ks0) == True{} : Bool} -> @+cols0: List<&2, Bool> -> @+tags0: List<&2, Maybe<&2, Lv.Piece>> -> @+hits0: List<&2, Lv.Hit> -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> {Lv.Term.tree(m, Lv.Guard{ds0, i0, cols0, tags0, hits0}, ps0) == Lv.Term.tree(m, Lv.Guard{D.Defs.keep(ds0, ks0), Pb.rank(ds0, i0, ks0), cols0, tags0, hits0}, ps0) : Bool}) -> {Lv.Term.tree(Bk.Term.Mat{k, h, m}, Lv.Guard{ds, i, cols, tags, hits}, ps) == Lv.Term.tree(Bk.Term.Mat{k, h, m}, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, ps) : Bool}:
  match ps:
    case Nil{}:
      Hl.and_same(Lv.Term.tree(h, Lv.Guard{ds, i, Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}}, Nil{}), Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}}, Nil{}), Lv.Term.tree(m, Lv.Guard{ds, i, Lv.Cols.add(cols, True{}), tags, hits}, Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}}), Lv.Term.tree(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), Lv.Cols.add(cols, True{}), tags, hits}, Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}}), ihh(ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}, Nil{}), ihm(ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), Lv.Cols.add(cols, True{}), tags, hits, Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}}))
    case Con{None{}, +rest}:
      Hl.and_same(Lv.Term.tree(h, Lv.Guard{ds, i, cols, tags, hits}, rest), Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, rest), Lv.Term.tree(m, Lv.Guard{ds, i, cols, tags, hits}, Con{None{}, rest}), Lv.Term.tree(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, Con{None{}, rest}), ihh(ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, rest), ihm(ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, Con{None{}, rest}))
    case Con{Some{Lv.Piece{+pj, +pp}}, +rest}:
      Hl.and_same(Lv.Term.tree(h, Lv.Guard{ds, i, cols, tags, Con{Lv.Hit{pj, pp, k}, hits}}, rest), Lv.Term.tree(h, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, Con{Lv.Hit{pj, pp, k}, hits}}, rest), Lv.Term.tree(m, Lv.Guard{ds, i, cols, tags, hits}, Con{Some{Lv.Piece{pj, pp}}, rest}), Lv.Term.tree(m, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, Con{Some{Lv.Piece{pj, pp}}, rest}), ihh(ds, i, ks, ek, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, Con{Lv.Hit{pj, pp, k}, hits}, rest), ihm(ds, i, ks, ek, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), cols, tags, hits, Con{Some{Lv.Piece{pj, pp}}, rest}))

def tree.view(u: Bk.Term) -> List<&2, Bk.Def> -> Nat -> List<&2, Pb.Name()> -> List<&2, Bool> -> List<&2, Maybe<&2, Lv.Piece>> -> List<&2, Lv.Hit> -> List<&2, Maybe<&2, Lv.Piece>> -> K.P2(Bool, Bool):
  ds0 => i0 => ks0 => cols0 => tags0 => hits0 => ps0 =>
    +u = u
    +ds0 = ds0
    +i0 = i0
    +ks0 = ks0
    +cols0 = cols0
    +tags0 = tags0
    +hits0 = hits0
    +ps0 = ps0
    (Lv.Term.tree(u, Lv.Guard{ds0, i0, cols0, tags0, hits0}, ps0), Lv.Term.tree(u, Lv.Guard{D.Defs.keep(ds0, ks0), Pb.rank(ds0, i0, ks0), cols0, tags0, hits0}, ps0))

def tree.default(u: Bk.Term) -> List<&2, Bk.Def> -> Nat -> List<&2, Pb.Name()> -> List<&2, Bool> -> List<&2, Maybe<&2, Lv.Piece>> -> List<&2, Lv.Hit> -> List<&2, Maybe<&2, Lv.Piece>> -> K.P2(Bool, Bool):
  ds0 => i0 => ks0 => cols0 => tags0 => hits0 => _ =>
    +u = u
    +ds0 = ds0
    +i0 = i0
    +ks0 = ks0
    +cols0 = cols0
    +tags0 = tags0
    +hits0 = hits0
    (Lv.Term.live(u, Lv.Guard{ds0, i0, cols0, tags0, hits0}, True{}), Lv.Term.live(u, Lv.Guard{D.Defs.keep(ds0, ks0), Pb.rank(ds0, i0, ks0), cols0, tags0, hits0}, True{}))

def tree.Goal(u: Bk.Term,
  r: List<&2, Bk.Def> -> Nat -> List<&2, Pb.Name()> -> List<&2, Bool> -> List<&2, Maybe<&2, Lv.Piece>> -> List<&2, Lv.Hit> -> List<&2, Maybe<&2, Lv.Piece>> -> K.P2(Bool, Bool)) -> Type:
  @+ds0: List<&2, Bk.Def> -> @+i0: Nat -> @+ks0: List<&2, Pb.Name()> -> @+ek0: {Pb.kept(ds0, i0, ks0) == True{} : Bool} -> @+hw0: {Sl.Term.within(u, ks0) == True{} : Bool} -> @+cols0: List<&2, Bool> -> @+tags0: List<&2, Maybe<&2, Lv.Piece>> -> @+hits0: List<&2, Lv.Hit> -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> {K.p2.fst(Bool, Bool, r(ds0, i0, ks0, cols0, tags0, hits0, ps0)) == K.p2.snd(Bool, Bool, r(ds0, i0, ks0, cols0, tags0, hits0, ps0)) : Bool}

def tree.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  ih: tree.Goal(f, tree.view(f))) -> tree.Goal(Bk.Term.App{q, f, x}, tree.view(Bk.Term.App{q, f, x})):
  +ds0 => +i0 => +ks0 => +ek0 => +hw0 => +cols0 => +tags0 => +hits0 => +ps0 =>
    Vt.term.at.f(0n, K.P2(Bool, Bool), x,
      y => (Lv.Term.tree(Bk.Term.App{q, f, y}, Lv.Guard{ds0, i0, cols0, tags0, hits0}, ps0), Lv.Term.tree(Bk.Term.App{q, f, y}, Lv.Guard{D.Defs.keep(ds0, ks0), Pb.rank(ds0, i0, ks0), cols0, tags0, hits0}, ps0)),
      y => (Lv.Term.live(Bk.Term.App{q, f, y}, Lv.Guard{ds0, i0, cols0, tags0, hits0}, True{}), Lv.Term.live(Bk.Term.App{q, f, y}, Lv.Guard{D.Defs.keep(ds0, ks0), Pb.rank(ds0, i0, ks0), cols0, tags0, hits0}, True{})),
      y => r => @+hw1: {Sl.Term.within(Bk.Term.App{q, f, y}, ks0) == True{} : Bool} -> {K.p2.fst(Bool, Bool, r) == K.p2.snd(Bool, Bool, r) : Bool},
      y => hw1 => live(Bk.Term.App{q, f, y}, ds0, i0, ks0, ek0, hw1, cols0, tags0, hits0, True{}), {==},
      i1 => hw1 => Hl.tree_app(Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{i1}}), u => Lv.Term.tree(f, Lv.Guard{ds0, i0, cols0, tags0, hits0}, Con{Lv.Tags.at(tags0, i1), ps0}), u => Lv.Term.tree(f, Lv.Guard{D.Defs.keep(ds0, ks0), Pb.rank(ds0, i0, ks0), cols0, tags0, hits0}, Con{Lv.Tags.at(tags0, i1), ps0}), u => Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{i1}}, Lv.Guard{ds0, i0, cols0, tags0, hits0}, True{}), u => Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{i1}}, Lv.Guard{D.Defs.keep(ds0, ks0), Pb.rank(ds0, i0, ks0), cols0, tags0, hits0}, True{}), ih(ds0, i0, ks0, ek0, K.and.l(Sl.Term.within(f, ks0), True{}, hw1), cols0, tags0, hits0, Con{Lv.Tags.at(tags0, i1), ps0}), live(Bk.Term.App{q, f, Bk.Term.Var{i1}}, ds0, i0, ks0, ek0, hw1, cols0, tags0, hits0, True{})))(hw0)

def tree(t: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hw: {Sl.Term.within(t, ks) == True{} : Bool}, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>) -> {Lv.Term.tree(t, Lv.Guard{ds, i, cols, tags, hits}, ps) == Lv.Term.tree(t, Lv.Guard{D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), cols, tags, hits}, ps) : Bool}:
  Vt.term.walk_ind(~(List<&2, Bk.Def> -> Nat -> List<&2, Pb.Name()> -> List<&2, Bool> -> List<&2, Maybe<&2, Lv.Piece>> -> List<&2, Lv.Hit> -> List<&2, Maybe<&2, Lv.Piece>> -> K.P2(Bool, Bool)), ~tree.view,
    ~tree.default, ~tree.Goal,
    ~(u => ds0 => i0 => ks0 => ek0 => hw0 => cols0 => tags0 => hits0 => _ => live(u, ds0, i0, ks0, ek0, hw0, cols0, tags0, hits0, True{})),
    ~(q => f => ih => ds0 => i0 => ks0 => ek0 => hw0 => cols0 => tags0 => hits0 => ps0 => tree.lam(q, f, ds0, i0, ks0, ek0, hw0, cols0, tags0, hits0, ps0, ih)),
    ~tree.app,
    ~(h => ih => ds0 => i0 => ks0 => ek0 => hw0 => cols0 => tags0 => hits0 => ps0 => tree.prj(h, ds0, i0, ks0, ek0, hw0, cols0, tags0, hits0, ps0, ih)),
    ~(k => h => m => ihh => ihm => ds0 => i0 => ks0 => ek0 => hw0 => cols0 => tags0 => hits0 => ps0 => tree.mat(k, h, m, ds0, i0, ks0, ek0, hw0, cols0, tags0, hits0, ps0, ihh, ihm)),
    ~(_ => _ => _ => _ => _ => _ => _ => _ => _ => {==}), {==}, t)(ds, i, ks, ek, hw, cols, tags, hits, ps)

# a def of the part is live there when it is live in the book, and the other way
def is_live(+ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +v: Bk.Term, +hw: {Sl.Term.within(v, ks) == True{} : Bool}) -> {Lv.Def.is_live(ds, i, v) == Lv.Def.is_live(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), v) : Bool}:
  tree(v, ds, i, ks, ek, hw, Nil{}, Nil{}, Nil{}, Nil{})
