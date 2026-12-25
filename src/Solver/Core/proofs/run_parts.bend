import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../run.bend as R
import ../write.bend as W
import ./write.bend as Wp
import ./run_cut.bend as Cu

# The parts of a book: read, filled and kept
# ==========================================

# A def that is written
# ---------------------

def Sol(s: List<&2, Word(8n)>) -> Data:
  Cu.Tr(Cu.Solid(s))

def sol_quan(q: Bk.Quan, -r: List<&2, Word(8n)>, h: Sol(r)) -> Sol(W.Write.quan(q, r)):
  match q:
    case Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def sol_nat(n: Nat, -r: List<&2, Word(8n)>, h: Sol(r)) -> Sol(W.Write.nat(n, r)):
  match n:
    case 0n:
      h
    case 1n+p:
      sol_nat(p, W.Write.token(4, r), h)

def sol_name(k: List<&2, Word(8n)>, -r: List<&2, Word(8n)>, h: Sol(r)) -> Sol(W.Write.name(k, r)):
  match k:
    case Nil{}:
      h
    case Con{b, more}:
      sol_name(more, Con{Sd.Byte.from_u32(6), Con{b, r}}, h)

def sol_names(ks: List<&2, List<&2, Word(8n)>>, -r: List<&2, Word(8n)>, h: Sol(r)) -> Sol(W.Write.names(ks, r)):
  match ks:
    case Nil{}:
      h
    case Con{k, more}:
      sol_names(more, W.Write.name(k, W.Write.token(8, r)), sol_name(k, W.Write.token(8, r), h))

def sol_flag(o: Bool, -r: List<&2, Word(8n)>, h: Sol(r)) -> Sol(W.Write.flag(o, r)):
  match o:
    case False{}:
      h
    case True{}:
      h

def sol_term(t: Bk.Term, -r: List<&2, Word(8n)>, h: Sol(r)) -> Sol(W.Write.term(t, r)):
  match t:
    case Bk.Term.Var{x0}:
      sol_nat(x0, W.Write.token(14, r), h)
    case Bk.Term.Ref{x0}:
      sol_name(x0, W.Write.token(15, r), h)
    case Bk.Term.Ann{x0, x1}:
      sol_term(x0, W.Write.term(x1, W.Write.token(16, r)), sol_term(x1, W.Write.token(16, r), h))
    case Bk.Term.Let{x0, x1, x2}:
      sol_quan(x0, W.Write.term(x1, W.Write.term(x2, W.Write.token(17, r))), sol_term(x1, W.Write.term(x2, W.Write.token(17, r)), sol_term(x2, W.Write.token(17, r), h)))
    case Bk.Term.Typ{x0}:
      sol_term(x0, W.Write.token(18, r), h)
    case Bk.Term.Min{x0, x1}:
      sol_term(x0, W.Write.term(x1, W.Write.token(19, r)), sol_term(x1, W.Write.token(19, r), h))
    case Bk.Term.All{x0, x1, x2}:
      sol_quan(x0, W.Write.term(x1, W.Write.term(x2, W.Write.token(20, r))), sol_term(x1, W.Write.term(x2, W.Write.token(20, r)), sol_term(x2, W.Write.token(20, r), h)))
    case Bk.Term.Lam{x0, x1}:
      sol_quan(x0, W.Write.term(x1, W.Write.token(21, r)), sol_term(x1, W.Write.token(21, r), h))
    case Bk.Term.App{x0, x1, x2}:
      sol_quan(x0, W.Write.term(x1, W.Write.term(x2, W.Write.token(22, r))), sol_term(x1, W.Write.term(x2, W.Write.token(22, r)), sol_term(x2, W.Write.token(22, r), h)))
    case Bk.Term.Sig{x0, x1, x2}:
      sol_quan(x0, W.Write.term(x1, W.Write.term(x2, W.Write.token(23, r))), sol_term(x1, W.Write.term(x2, W.Write.token(23, r)), sol_term(x2, W.Write.token(23, r), h)))
    case Bk.Term.Tup{x0, x1, x2}:
      sol_quan(x0, W.Write.term(x1, W.Write.term(x2, W.Write.token(24, r))), sol_term(x1, W.Write.term(x2, W.Write.token(24, r)), sol_term(x2, W.Write.token(24, r), h)))
    case Bk.Term.Prj{x0}:
      sol_term(x0, W.Write.token(25, r), h)
    case Bk.Term.Enu{x0}:
      sol_names(x0, W.Write.token(26, r), h)
    case Bk.Term.Lab{x0}:
      sol_name(x0, W.Write.token(27, r), h)
    case Bk.Term.Mat{x0, x1, x2}:
      sol_name(x0, W.Write.term(x1, W.Write.term(x2, W.Write.token(28, r))), sol_term(x1, W.Write.term(x2, W.Write.token(28, r)), sol_term(x2, W.Write.token(28, r), h)))
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{x0, x1, x2}:
      sol_term(x0, W.Write.term(x1, W.Write.term(x2, W.Write.token(30, r))), sol_term(x1, W.Write.term(x2, W.Write.token(30, r)), sol_term(x2, W.Write.token(30, r), h)))
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{x0, x1, x2}:
      sol_term(x0, W.Write.term(x1, W.Write.term(x2, W.Write.token(32, r))), sol_term(x1, W.Write.term(x2, W.Write.token(32, r)), sol_term(x2, W.Write.token(32, r), h)))

def sol_def(d: Bk.Def) -> Sol(W.Write.def(d, W.Write.token(12, Nil{}))):
  match d:
    case Bk.Def{k, T, v, o}:
      sol_name(k, W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, Nil{}))))),
        sol_term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, Nil{})))),
          sol_term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, Nil{}))), sol_flag(o, W.Write.token(13, W.Write.token(12, Nil{})), {==}))))

# the bytes of a def that is written
def one_new(+d: Bk.Def) -> Cu.One(W.Write.def(d, W.Write.token(12, Nil{})), d):
  Cu.Both{Wp.defn(d, W.Write.token(12, Nil{}), Con{Bk.Item.defs{Nil{}}, Nil{}}), sol_def(d)}

# The parts
# ---------

# the parts ps are those of the defs ds
def Ok(ps: List<&2, R.Part>, ds: List<&2, Bk.Def>) -> Data:
  match ps ds:
    case Nil{} Nil{}:
      Unit
    case Con{R.Part{d, bs}, ps} Con{e, ds}:
      Cu.Both<{d == e : Bk.Def}, Cu.Both<Cu.One(bs, e), Ok(ps, ds)>>
    case _ _:
      Empty

def Ok.maybe(ps: Maybe<&2, List<&2, R.Part>>, ds: List<&2, Bk.Def>) -> Data:
  match ps:
    case None{}:
      Unit
    case Some{ps}:
      Ok(ps, ds)

def ok_put(ps: Maybe<&2, List<&2, R.Part>>, -d: Bk.Def, -s: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>, o: Cu.One(s, d), k: Ok.maybe(ps, ds)) -> Ok.maybe(R.Parts.put(Some{R.Part{d, s}}, ps), Con{d, ds}):
  match ps:
    case None{}:
      Unit{}
    case Some{ps}:
      Cu.Both{{==}, Cu.Both{o, k}}

def part_of(-s: List<&2, Word(8n)>, -d: Bk.Def, o: Cu.One(s, d)) -> {R.Part.of(s) == Some{R.Part{d, s}} : Maybe<&2, R.Part>}:
  %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(s, Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}), Some{Con{d, Nil{}}}, Cu.fst({Bk.Book.read.go(s, Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}, Cu.Tr(Cu.Solid(s)), o)) :
    {R.Part.put(_, s) == Some{R.Part{d, s}} : Maybe<&2, R.Part>}
  {==}

def parts_of(ss: List<&2, List<&2, Word(8n)>>, ds: List<&2, Bk.Def>, e: Cu.Each(ss, ds)) -> Ok.maybe(R.Parts.of(ss), ds):
  match ss ds e:
    case Nil{} Nil{} e:
      Unit{}
    case Nil{} Con{d, ds} e:
      Empty.absurd(Empty, e)
    case Con{s, ss} Nil{} e:
      Empty.absurd(Ok.maybe(R.Parts.of(Con{s, ss}), Nil{}), e)
    case Con{+s, +ss} Con{+d, +ds} Cu.Both{+o, e}:
      %Equal.sym(Maybe<&2, R.Part>, R.Part.of(s), Some{R.Part{d, s}}, part_of(s, d, o)) : Ok.maybe(R.Parts.put(_, R.Parts.of(ss)), Con{d, ds})
      ok_put(R.Parts.of(ss), d, s, ds, o, parts_of(ss, ds, e))

def bytes_of(ps: List<&2, R.Part>, ds: List<&2, Bk.Def>, e: Ok(ps, ds)) -> Cu.Each(R.Parts.bytes(ps), ds):
  match ps ds e:
    case Nil{} Nil{} e:
      Unit{}
    case Nil{} Con{d, ds} e:
      e
    case Con{R.Part{d, bs}, ps} Nil{} e:
      e
    case Con{R.Part{d, bs}, ps} Con{c, ds} Cu.Both{_, Cu.Both{o, e}}:
      Cu.Both{o, bytes_of(ps, ds, e)}

# The bodies
# ----------

def Else(m: Maybe<&2, Bk.Term>, v: Bk.Term) -> Bk.Term:
  match m:
    case None{}:
      v
    case Some{x}:
      x

def body_if(b: Bool, -x: Bk.Term, -v: Bk.Term, -r: Bk.Term, -m: Maybe<&2, Bk.Term>, e: {r == Else(m, v) : Bk.Term}) -> {D.World.body.if(b, x, r) == Else(R.World.at.if(b, x, m), v) : Bk.Term}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

def body_at(open: List<&2, List<&2, Word(8n)>>, world: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, -v: Bk.Term) -> {D.World.body(open, world, k, v) == Else(R.World.at(open, world, k), v) : Bk.Term}:
  match open world:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+n, +names} Con{+x, +xs}:
      body_if(Sd.Name.is_eq(n, k), x, v, D.World.body(names, xs, k, v), R.World.at(names, xs, k), body_at(names, xs, k, v))

def fill_one(x: Maybe<&2, Bk.Term>, +k: List<&2, Word(8n)>, +T: Bk.Term, -v: Bk.Term, +o: Bool, -bs: List<&2, Word(8n)>, -ps: List<&2, R.Part>, -ds: List<&2, Bk.Def>, h: Cu.One(bs, Bk.Def{k, T, v, o}), e: Ok(ps, ds)) ->
  Ok(Con{R.Part.fill(x, R.Part{Bk.Def{k, T, v, o}, bs}), ps}, Con{Bk.Def{k, T, Else(x, v), o}, ds}):
  match x:
    case None{}:
      Cu.Both{{==}, Cu.Both{h, e}}
    case Some{+w}:
      Cu.Both{{==}, Cu.Both{one_new(Bk.Def{k, T, w, o}), e}}

def fill_of(ps: List<&2, R.Part>, ds: List<&2, Bk.Def>, +open: List<&2, List<&2, Word(8n)>>, +world: List<&2, Bk.Term>, e: Ok(ps, ds)) -> Ok(R.Parts.fill(ps, open, world), D.Defs.fill(ds, open, world)):
  match ps ds e:
    case Nil{} Nil{} e:
      Unit{}
    case Nil{} Con{Bk.Def{k, T, v, o}, ds} e:
      e
    case Con{R.Part{d, bs}, ps} Nil{} e:
      Empty.absurd(Ok(R.Parts.fill(Con{R.Part{d, bs}, ps}, open, world), D.Defs.fill(Nil{}, open, world)), e)
    case Con{R.Part{d, bs}, +ps} Con{Bk.Def{+k, +T, +v, +o}, +ds} Cu.Both{ed, Cu.Both{h, e}}:
      %Equal.sym(Bk.Def, d, Bk.Def{k, T, v, o}, ed) : Ok(Con{R.Part.fill(R.World.at(open, world, R.Def.name(_)), R.Part{_, bs}), R.Parts.fill(ps, open, world)}, Con{Bk.Def{k, T, D.World.body(open, world, k, v), o}, D.Defs.fill(ds, open, world)})
      %Equal.sym(Bk.Term, D.World.body(open, world, k, v), Else(R.World.at(open, world, k), v), body_at(open, world, k, v)) :
        Ok(Con{R.Part.fill(R.World.at(open, world, k), R.Part{Bk.Def{k, T, v, o}, bs}), R.Parts.fill(ps, open, world)}, Con{Bk.Def{k, T, _, o}, D.Defs.fill(ds, open, world)})
      fill_one(R.World.at(open, world, k), k, T, v, o, bs, R.Parts.fill(ps, open, world), D.Defs.fill(ds, open, world), h, fill_of(ps, ds, open, world, e))

# The names
# ---------

def marks_put(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +s: Nm.Trie<Bool>, -r: Bool, ih: {R.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {R.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {R.Marks.has(_, Nm.Trie.set(Bool, j, Some{True{}}, s)) == True{} : Bool}
      Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{True{}}, s)), Some{True{}}, Np.get.same(Bool, j, Some{True{}}, s))
    case False{}:
      Equal.trans(Bool, R.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)), R.Marks.has(k, s), r,
        Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Nm.Trie.get(Bool, k, s),
          Np.get.other(Bool, k, j, Some{True{}}, s, Np.name.sym(j, k, e))), ih)

def marks_empty(+k: List<&2, Word(8n)>) -> {R.Marks.has(k, Nm.Trie.empty{}) == False{} : Bool}:
  Np.to.get(Bool, m => {Maybe.is_some(&2, Bool, m) == False{} : Bool}, k, Nm.Trie.empty{}, {==})

def marks(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> {R.Marks.has(k, R.Marks.of(ks)) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      marks_empty(k)
    case Con{+j, +rest}:
      marks_put(Sd.Name.is_eq(j, k), j, k, R.Marks.of(rest), Th.Names.has(rest, k), marks(rest, k), {==})

def keep_one(b: Bool, -d: Bk.Def, -bs: List<&2, Word(8n)>, -ps: List<&2, R.Part>, -ds: List<&2, Bk.Def>, h: Cu.One(bs, d), e: Ok(ps, ds)) -> Ok(R.Parts.keep.if(b, R.Part{d, bs}, ps), D.Defs.keep.if(b, d, ds)):
  match b:
    case True{}:
      Cu.Both{{==}, Cu.Both{h, e}}
    case False{}:
      e

def keep_of(ps: List<&2, R.Part>, ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, e: Ok(ps, ds)) -> Ok(R.Parts.keep(ps, R.Marks.of(ks)), D.Defs.keep(ds, ks)):
  match ps ds e:
    case Nil{} Nil{} e:
      Unit{}
    case Nil{} Con{Bk.Def{k, T, v, o}, ds} e:
      Empty.absurd(Ok(R.Parts.keep(Nil{}, R.Marks.of(ks)), D.Defs.keep(Con{Bk.Def{k, T, v, o}, ds}, ks)), e)
    case Con{R.Part{d, bs}, ps} Nil{} e:
      Empty.absurd(Ok(R.Parts.keep(Con{R.Part{d, bs}, ps}, R.Marks.of(ks)), D.Defs.keep(Nil{}, ks)), e)
    case Con{R.Part{d, bs}, +ps} Con{Bk.Def{+k, +T, +v, +o}, +ds} Cu.Both{ed, Cu.Both{h, e}}:
      %Equal.sym(Bk.Def, d, Bk.Def{k, T, v, o}, ed) : Ok(R.Parts.keep.if(R.Marks.has(R.Def.name(_), R.Marks.of(ks)), R.Part{_, bs}, R.Parts.keep(ps, R.Marks.of(ks))), D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, D.Defs.keep(ds, ks)))
      %marks(ks, k) : Ok(R.Parts.keep.if(R.Marks.has(k, R.Marks.of(ks)), R.Part{Bk.Def{k, T, v, o}, bs}, R.Parts.keep(ps, R.Marks.of(ks))), D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(ds, ks)))
      keep_one(R.Marks.has(k, R.Marks.of(ks)), Bk.Def{k, T, v, o}, bs, R.Parts.keep(ps, R.Marks.of(ks)), D.Defs.keep(ds, ks), h, keep_of(ps, ds, ks, e))
