import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../Theory/live.bend as Lv
import ../../solver_contract/spec.bend as Contract
import ../impl.bend as S
import ../spec.bend as D
import ./impl.bend as St

# Store laws
# ==========
#
# The statements of Law.Keeps and Law.Reads as Bend2 types, with the relations they need
# (TODO.md 1.1 and section 4). Law.Meets stays word for word in ../laws.bend.
# Statements only: no proofs, no search code, no tests.

# Reference semantics of books and edits
# --------------------------------------

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

def Defs.count.if(same: Bool, n: Nat) -> Nat:
  match same:
    case True{}:
      1n+n
    case False{}:
      n

# how many defs in ds have the name k
def Defs.count(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{d, tail}:
      Defs.count.if(Sd.Name.is_eq(Def.name(d), k), Defs.count(tail, k))

def Defs.remove.if(same: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match same:
    case True{}:
      rest
    case False{}:
      Con{d, rest}

# ds with every def of the name k removed
def Defs.remove(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, tail}:
      Defs.remove.if(Sd.Name.is_eq(Def.name(d), k), d, Defs.remove(tail, k))

def Defs.append(ds: List<&2, Bk.Def>, d: Bk.Def) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{h, t}:
      Con{h, Defs.append(t, d)}

def Defs.put_keep.if(
  same: Bool,
  h: Bk.Def,
  +d: Bk.Def,
  tail: List<&2, Bk.Def>,
  rest: Unit -> List<&2, Bk.Def>
) -> List<&2, Bk.Def>:
  match same:
    case True{}:
      Con{d, Defs.remove(tail, Def.name(d))}
    case False{}:
      Con{h, rest(Unit{})}

# replace the first def of d's name (dropping later duplicates), or append d if absent
def Defs.put_keep(ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{+h, +tail}:
      Defs.put_keep.if(Sd.Name.is_eq(Def.name(h), Def.name(d)), h, d, tail, u => Defs.put_keep(tail, d))

def Defs.insert_before.if(
  same: Bool,
  h: Bk.Def,
  d: Bk.Def,
  tail: List<&2, Bk.Def>,
  rest: Unit -> List<&2, Bk.Def>
) -> List<&2, Bk.Def>:
  match same:
    case True{}:
      Con{d, Con{h, tail}}
    case False{}:
      Con{h, rest(Unit{})}

# insert d right before the first def named target, or at the end if target is absent
def Defs.insert_before(ds: List<&2, Bk.Def>, +target: List<&2, Word(8n)>, +d: Bk.Def) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{+h, +tail}:
      Defs.insert_before.if(
        Sd.Name.is_eq(Def.name(h), target),
        h,
        d,
        tail,
        u => Defs.insert_before(tail, target, d)
      )

def Defs.put_before.if(
  same: Bool,
  ds: List<&2, Bk.Def>,
  target: List<&2, Word(8n)>,
  +d: Bk.Def
) -> List<&2, Bk.Def>:
  match same:
    case True{}:
      Defs.put_keep(ds, d)
    case False{}:
      Defs.insert_before(Defs.remove(ds, Def.name(d)), target, d)

# put d at the requested place in ds
def Defs.put_at(ds: List<&2, Bk.Def>, +d: Bk.Def, at: St.Place) -> List<&2, Bk.Def>:
  match at:
    case St.Place.before{+target}:
      Defs.put_before.if(Sd.Name.is_eq(Def.name(d), target), ds, target, d)
    case St.Place.keep{}:
      Defs.put_keep(ds, d)
    case St.Place.end{}:
      Defs.append(Defs.remove(ds, Def.name(d)), d)

def Names.remove.if(same: Bool, n: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match same:
    case True{}:
      rest
    case False{}:
      Con{n, rest}

# ks with every occurrence of k removed
def Names.remove(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+n, tail}:
      Names.remove.if(Sd.Name.is_eq(n, k), n, Names.remove(tail, k))

# the instance after applying an edit: put places d and drops any prior duplicate of its name;
# remove drops all defs of name and removes name from open; open_hole/close_hole change open
def Instance.edit(i: S.Instance, e: St.Edit) -> S.Instance:
  match i e:
    case S.Instance{ds, open} St.Edit.put{d, at}:
      S.Instance{Defs.put_at(ds, d, at), open}
    case S.Instance{ds, open} St.Edit.remove{+k}:
      S.Instance{Defs.remove(ds, k), Names.remove(open, k)}
    case S.Instance{ds, open} St.Edit.open_hole{k}:
      S.Instance{ds, Con{k, open}}
    case S.Instance{ds, open} St.Edit.close_hole{k}:
      S.Instance{ds, Names.remove(open, k)}

def Instance.book(i: S.Instance) -> List<&2, Bk.Def>:
  match i:
    case S.Instance{ds, _}:
      ds

def Instance.open(i: S.Instance) -> List<&2, List<&2, Word(8n)>>:
  match i:
    case S.Instance{_, open}:
      open

# which of the two defs a and b comes first in ds; None when either is absent
def Book.order.cmp(ia: Maybe<&2, Nat>, ib: Maybe<&2, Nat>) -> Maybe<&2, Cmp>:
  match ia ib:
    case Some{x} Some{y}:
      Some{Nat.cmp(x, y)}
    case _ _:
      None{}

def Book.order(+ds: List<&2, Bk.Def>, a: List<&2, Word(8n)>, b: List<&2, Word(8n)>) -> Maybe<&2, Cmp>:
  Book.order.cmp(Lv.Book.index(ds, a), Lv.Book.index(ds, b))

# Arrays
# ------

def Rows.cap.pick(-T: Type, r: Array<T> & U32) -> U32:
  (_, n) = r
  n

# the capacity of a without threading the array back
def Rows.cap(-T: Type, a: Array<T>) -> U32:
  Rows.cap.pick(T, Array.size(T, a))

def Rows.at.pick(-T: Data, r: Array<T> & T) -> Maybe<&2, T>:
  (_, v) = r
  Some{v}

def Rows.at.if(-T: Data, ok: Bool, a: Array<T>, i: U32) -> Maybe<&2, T>:
  match ok:
    case True{}:
      Rows.at.pick(T, Array.get(T, a, i))
    case False{}:
      None{}

def Rows.at.sized(-T: Data, +i: U32, r: Array<T> & U32) -> Maybe<&2, T>:
  (a, n) = r
  Rows.at.if(T, U32.is_lt(i, n), a, i)

# the value at index i, or None when i is past the capacity
def Rows.at(-T: Data, a: Array<T>, +i: U32) -> Maybe<&2, T>:
  Rows.at.sized(T, i, Array.size(T, a))

# List membership and Slots lookup
# --------------------------------

def Fills.In(xs: List<&2, St.Fill>, x: St.Fill) -> Type:
  match xs:
    case Nil{}:
      Empty
    case Con{h, t}:
      Either<{h == x : St.Fill}, Fills.In(t, x)>

def Slots.code.if(zero: Bool, k: U32) -> Nat:
  match zero:
    case True{}:
      0n
    case False{}:
      1n+U32.to_nat(U32.and(k, 3))

# 0 when k is 0 (this node's value), else 1 + low two bits of k (which child)
def Slots.code(+k: U32) -> Nat:
  Slots.code.if(U32.is_zero(k), k)

def Slots.at.go(-V: Data, m: St.Slots<V>, c: Nat, +r: U32) -> Maybe<&2, V>:
  match m c:
    case St.Slots.empty{} _:
      None{}
    case St.Slots.node{val, _, _, _, _} 0n:
      val
    case St.Slots.node{_, a, _, _, _} 1n:
      Slots.at.go(V, a, Slots.code(r), U32.shrn(r, 2n))
    case St.Slots.node{_, _, b, _, _} 2n:
      Slots.at.go(V, b, Slots.code(r), U32.shrn(r, 2n))
    case St.Slots.node{_, _, _, x, _} 3n:
      Slots.at.go(V, x, Slots.code(r), U32.shrn(r, 2n))
    case St.Slots.node{_, _, _, _, y} _:
      Slots.at.go(V, y, Slots.code(r), U32.shrn(r, 2n))

# look up key k in a 4-way radix map
def Slots.at(-V: Data, m: St.Slots<V>, +k: U32) -> Maybe<&2, V>:
  Slots.at.go(V, m, Slots.code(k), U32.shrn(k, 2n))

def Order.at.leaf(same: Bool, nid: U32) -> Maybe<&2, U32>:
  match same:
    case True{}:
      Some{nid}
    case False{}:
      None{}

def Order.at.go(o: St.Order, +p: U32, tag: Nat, +rem: U32) -> Maybe<&2, U32>:
  match o tag:
    case St.Order.empty{} _:
      None{}
    case St.Order.leaf{q, nid} _:
      Order.at.leaf(U32.is_eq(q, p), nid)
    case St.Order.node{a, _, _, _} 0n:
      Order.at.go(a, p, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n))
    case St.Order.node{_, b, _, _} 1n:
      Order.at.go(b, p, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n))
    case St.Order.node{_, _, c, _} 2n:
      Order.at.go(c, p, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n))
    case St.Order.node{_, _, _, d} _:
      Order.at.go(d, p, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n))

# look up place p in the MSB-first 4-way place-order trie
def Order.at(o: St.Order, +p: U32) -> Maybe<&2, U32>:
  Order.at.go(o, p, U32.to_nat(U32.shrn(p, 30n)), U32.shln(p, 2n))

# Term head decoding and loose-variable bound
# -------------------------------------------

# kind in bits 0..4, quantity in bits 5..6, loose bound in bits 7..31
def Head.kind(h: U32) -> U32:
  U32.and(h, 31)

def Head.quan(h: U32) -> U32:
  U32.and(U32.shrn(h, 5n), 3)

def Head.loose(h: U32) -> U32:
  U32.shrn(h, 7n)

def Quan.code(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      0
    case Bk.Quan.Q1{}:
      1
    case Bk.Quan.Q2{}:
      2

# one more than the greatest loose de Bruijn index of t, or 0 when t is closed
def Term.loose(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Var{i}:
      1n+i
    case Bk.Term.Ref{_}:
      0n
    case Bk.Term.Ann{x, T}:
      Nat.max(Term.loose(x), Term.loose(T))
    case Bk.Term.Let{_, v, f}:
      Nat.max(Term.loose(v), Nat.sub(Term.loose(f), 1n))
    case Bk.Term.Typ{q}:
      Term.loose(q)
    case Bk.Term.Min{a, b}:
      Nat.max(Term.loose(a), Term.loose(b))
    case Bk.Term.All{_, A, B}:
      Nat.max(Term.loose(A), Nat.sub(Term.loose(B), 1n))
    case Bk.Term.Lam{_, f}:
      Nat.sub(Term.loose(f), 1n)
    case Bk.Term.App{_, f, x}:
      Nat.max(Term.loose(f), Term.loose(x))
    case Bk.Term.Sig{_, A, B}:
      Nat.max(Term.loose(A), Nat.sub(Term.loose(B), 1n))
    case Bk.Term.Tup{_, a, b}:
      Nat.max(Term.loose(a), Term.loose(b))
    case Bk.Term.Prj{h}:
      Term.loose(h)
    case Bk.Term.Enu{_}:
      0n
    case Bk.Term.Lab{_}:
      0n
    case Bk.Term.Mat{_, h, m}:
      Nat.max(Term.loose(h), Term.loose(m))
    case Bk.Term.Efq{}:
      0n
    case Bk.Term.Eql{a, b, T}:
      Nat.max(Term.loose(a), Nat.max(Term.loose(b), Term.loose(T)))
    case Bk.Term.Rfl{}:
      0n
    case Bk.Term.Rwt{e, P, f}:
      Nat.max(Term.loose(e), Nat.max(Nat.sub(Term.loose(P), 2n), Term.loose(f)))

# Decoding relations: store ids to kernel objects
# -----------------------------------------------

# name id stands for name bytes k in st
def Name.At(st: St.Store, id: U32, k: List<&2, Word(8n)>) -> Type:
  Sigma<
    {U32.is_lt(id, St.Store.name_count(st)) == True{} : Bool},
    _ => {Rows.at(List<&2, Word(8n)>, St.Store.name_bytes(st), id) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}>

# label-list id stands for label names ks in st (0 = Nil; 1 + row id = Con)
def Labels.At(st: St.Store, id: U32, ks: List<&2, List<&2, Word(8n)>>) -> Type:
  match ks:
    case Nil{}:
      {id == 0 : U32}
    case Con{k, rest}:
      Sigma<
        {U32.is_zero(id) == False{} : Bool},
        _ => Sigma<
          {U32.is_lt(U32.sub(id, 1), St.Store.label_count(st)) == True{} : Bool},
          _ => Sigma<
            U32,
            nid => Sigma<
              U32,
              tail => Sigma<
                {
                  Rows.at(St.LabelRow, St.Store.label_rows(st), U32.sub(id, 1))
                    == Some{St.LabelRow{nid, tail}} : Maybe<&2, St.LabelRow>
                },
                _ => Sigma<Name.At(st, nid, k), _ => Labels.At(st, tail, rest)>>>>>>

# the TermRow at id in st exists, has kind, quantity, loose bound, and parts matching P
def TermRow.At(
  st: St.Store,
  id: U32,
  kind: U32,
  quan: U32,
  loose: Nat,
  P: U32 -> U32 -> U32 -> Type
) -> Type:
  Sigma<
    {U32.is_lt(id, St.Store.term_count(st)) == True{} : Bool},
    _ => Sigma<
      U32,
      head => Sigma<
        U32,
        a => Sigma<
          U32,
          b => Sigma<
            U32,
            c => Sigma<
              {Rows.at(St.TermRow, St.Store.term_rows(st), id) == Some{St.TermRow{head, a, b, c}} : Maybe<&2, St.TermRow>},
              _ => Sigma<
                {Head.kind(head) == kind : U32},
                _ => Sigma<
                  {Head.quan(head) == quan : U32},
                  _ => Sigma<{U32.to_nat(Head.loose(head)) == loose : Nat}, _ => P(a, b, c)>>>>>>>>>

# term id stands for kernel term t in st, with matching head (kind, quantity, loose bound)
# Kind numbers follow Bk.Term order: 0 Var, 1 Ref, 2 Ann, 3 Let, 4 Typ, 5 Min, 6 All, 7 Lam,
# 8 App, 9 Sig, 10 Tup, 11 Prj, 12 Enu, 13 Lab, 14 Mat, 15 Efq, 16 Eql, 17 Rfl, 18 Rwt
def Term.At(st: St.Store, id: U32, +t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Var{i}:
      TermRow.At(st, id, 0, 0, Term.loose(t), a => b => c =>
        Sigma<{U32.to_nat(a) == i : Nat}, _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>)
    case Bk.Term.Ref{k}:
      TermRow.At(st, id, 1, 0, 0n, a => b => c =>
        Sigma<Name.At(st, a, k), _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>)
    case Bk.Term.Ann{x, T}:
      TermRow.At(st, id, 2, 0, Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, x), _ => Sigma<Term.At(st, b, T), _ => {c == 0 : U32}>>)
    case Bk.Term.Let{q, v, f}:
      TermRow.At(st, id, 3, Quan.code(q), Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, v), _ => Sigma<Term.At(st, b, f), _ => {c == 0 : U32}>>)
    case Bk.Term.Typ{q}:
      TermRow.At(st, id, 4, 0, Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, q), _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>)
    case Bk.Term.Min{x, y}:
      TermRow.At(st, id, 5, 0, Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, x), _ => Sigma<Term.At(st, b, y), _ => {c == 0 : U32}>>)
    case Bk.Term.All{q, A, B}:
      TermRow.At(st, id, 6, Quan.code(q), Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, A), _ => Sigma<Term.At(st, b, B), _ => {c == 0 : U32}>>)
    case Bk.Term.Lam{q, f}:
      TermRow.At(st, id, 7, Quan.code(q), Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, f), _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>)
    case Bk.Term.App{q, f, x}:
      TermRow.At(st, id, 8, Quan.code(q), Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, f), _ => Sigma<Term.At(st, b, x), _ => {c == 0 : U32}>>)
    case Bk.Term.Sig{q, A, B}:
      TermRow.At(st, id, 9, Quan.code(q), Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, A), _ => Sigma<Term.At(st, b, B), _ => {c == 0 : U32}>>)
    case Bk.Term.Tup{q, x, y}:
      TermRow.At(st, id, 10, Quan.code(q), Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, x), _ => Sigma<Term.At(st, b, y), _ => {c == 0 : U32}>>)
    case Bk.Term.Prj{h}:
      TermRow.At(st, id, 11, 0, Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, h), _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>)
    case Bk.Term.Enu{ks}:
      TermRow.At(st, id, 12, 0, 0n, a => b => c =>
        Sigma<Labels.At(st, a, ks), _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>)
    case Bk.Term.Lab{k}:
      TermRow.At(st, id, 13, 0, 0n, a => b => c =>
        Sigma<Name.At(st, a, k), _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>)
    case Bk.Term.Mat{k, h, m}:
      TermRow.At(st, id, 14, 0, Term.loose(t), a => b => c =>
        Sigma<Name.At(st, a, k), _ => Sigma<Term.At(st, b, h), _ => Term.At(st, c, m)>>)
    case Bk.Term.Efq{}:
      TermRow.At(st, id, 15, 0, 0n, a => b => c =>
        Sigma<{a == 0 : U32}, _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>)
    case Bk.Term.Eql{x, y, T}:
      TermRow.At(st, id, 16, 0, Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, x), _ => Sigma<Term.At(st, b, y), _ => Term.At(st, c, T)>>)
    case Bk.Term.Rfl{}:
      TermRow.At(st, id, 17, 0, 0n, a => b => c =>
        Sigma<{a == 0 : U32}, _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>)
    case Bk.Term.Rwt{e, P, f}:
      TermRow.At(st, id, 18, 0, Term.loose(t), a => b => c =>
        Sigma<Term.At(st, a, e), _ => Sigma<Term.At(st, b, P), _ => Term.At(st, c, f)>>)

# def id stands for kernel def d in st
def Def.At(st: St.Store, id: U32, d: Bk.Def) -> Type:
  match d:
    case Bk.Def{k, T, v, o}:
      Sigma<
        {U32.is_lt(id, St.Store.def_count(st)) == True{} : Bool},
        _ => Sigma<
          U32,
          nid => Sigma<
            U32,
            tid => Sigma<
              U32,
              bid => Sigma<
                {Rows.at(St.DefRow, St.Store.def_rows(st), id) == Some{St.DefRow{nid, tid, bid, o}} : Maybe<&2, St.DefRow>},
                _ => Sigma<Name.At(st, nid, k), _ => Sigma<Term.At(st, tid, T), _ => Term.At(st, bid, v)>>>>>>>

def Asked.At(st: St.Store, xs: List<&2, St.TagAt>, ys: List<&2, S.Asked>) -> Type:
  match xs ys:
    case Nil{} Nil{}:
      Unit
    case Con{St.TagAt{St.Pos{nid, c1}, t1}, tx} Con{S.Asked{S.Position{k, c2}, t2}, ty}:
      Sigma<
        Name.At(st, nid, k),
        _ => Sigma<
          {c1 == c2 : S.Claim},
          _ => Sigma<{t1 == t2 : Contract.Tag}, _ => Asked.At(st, tx, ty)>>>
    case _ _:
      Empty

# goal g stands for question q in st
def Goal.At(st: St.Store, g: St.Goal, q: S.Question) -> Type:
  match g q:
    case St.Goal{xs, r1} S.Question{ys, r2}:
      Sigma<{r1 == r2 : Contract.Tag}, _ => Asked.At(st, xs, ys)>

# Reads and kept answers
# ----------------------

# the type of k in instance i matches the seen value in st
def Seen.Holds(st: St.Store, i: S.Instance, k: List<&2, Word(8n)>, got: St.Seen) -> Type:
  match got:
    case St.Seen.none{}:
      {Defs.count(Instance.book(i), k) == 0n : Nat}
    case St.Seen.one{tid}:
      Sigma<
        {Defs.count(Instance.book(i), k) == 1n : Nat},
        _ => Sigma<
          List<&2, Word(8n)>,
          n => Sigma<
            Bk.Term,
            T => Sigma<
              Bk.Term,
              v => Sigma<
                Bool,
                o => Sigma<
                  {Ev.Book.get(Instance.book(i), k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>},
                  _ => Term.At(st, tid, T)>>>>>>
    case St.Seen.many{}:
      {Nat.is_gt(Defs.count(Instance.book(i), k), 1n) == True{} : Bool}

# the body (and openness) of k in instance i matches the seen value in st
def BodySeen.Holds(st: St.Store, i: S.Instance, k: List<&2, Word(8n)>, got: St.BodySeen) -> Type:
  match got:
    case St.BodySeen.none{}:
      {Defs.count(Instance.book(i), k) == 0n : Nat}
    case St.BodySeen.open{}:
      Sigma<
        {Defs.count(Instance.book(i), k) == 1n : Nat},
        _ => {Th.Names.has(Instance.open(i), k) == True{} : Bool}>
    case St.BodySeen.one{bid}:
      Sigma<
        {Defs.count(Instance.book(i), k) == 1n : Nat},
        _ => Sigma<
          {Th.Names.has(Instance.open(i), k) == False{} : Bool},
          _ => Sigma<
            List<&2, Word(8n)>,
            n => Sigma<
              Bk.Term,
              T => Sigma<
                Bk.Term,
                v => Sigma<
                  Bool,
                  o => Sigma<
                    {Ev.Book.get(Instance.book(i), k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>},
                    _ => Term.At(st, bid, v)>>>>>>>
    case St.BodySeen.many{}:
      {Nat.is_gt(Defs.count(Instance.book(i), k), 1n) == True{} : Bool}

# one read r holds in instance i, interpreted through st
def Read.Holds(st: St.Store, i: S.Instance, r: St.Read) -> Type:
  match r:
    case St.Read.type{nid, got}:
      Sigma<List<&2, Word(8n)>, k => Sigma<Name.At(st, nid, k), _ => Seen.Holds(st, i, k, got)>>
    case St.Read.body{nid, got}:
      Sigma<List<&2, Word(8n)>, k => Sigma<Name.At(st, nid, k), _ => BodySeen.Holds(st, i, k, got)>>
    case St.Read.before{a, b, got}:
      Sigma<
        List<&2, Word(8n)>,
        ka => Sigma<
          List<&2, Word(8n)>,
          kb => Sigma<
            Name.At(st, a, ka),
            _ => Sigma<
              Name.At(st, b, kb),
              _ => {Book.order(Instance.book(i), ka, kb) == got : Maybe<&2, Cmp>}>>>>

# every read in rs holds in instance i
def Reads.Hold(st: St.Store, i: S.Instance, rs: List<&2, St.Read>) -> Type:
  match rs:
    case Nil{}:
      Unit
    case Con{r, rest}:
      Sigma<Read.Holds(st, i, r), _ => Reads.Hold(st, i, rest)>

# every fill in fills names a valid name and term in st
def Fills.Valid(st: St.Store, fills: List<&2, St.Fill>) -> Type:
  match fills:
    case Nil{}:
      Unit
    case Con{St.Fill{nid, bid}, rest}:
      Sigma<
        Sigma<List<&2, Word(8n)>, k => Name.At(st, nid, k)>,
        _ => Sigma<Sigma<Bk.Term, t => Term.At(st, bid, t)>, _ => Fills.Valid(st, rest)>>

# world w gives each open name that fills binds the term that fills names
def World.Agrees(
  st: St.Store,
  fills: List<&2, St.Fill>,
  open: List<&2, List<&2, Word(8n)>>,
  w: List<&2, Bk.Term>
) -> Type:
  @nid: U32 -> @bid: U32 -> Fills.In(fills, St.Fill{nid, bid}) -> @k: List<&2, Word(8n)> -> Name.At(
    st,
    nid,
    k
  ) -> @t: Bk.Term -> Term.At(st, bid, t) -> {
    Th.Names.has(open, k) == True{} : Bool
  } -> @x: Bk.Term -> {D.World.body(open, w, k, x) == t : Bk.Term}

# if the answer carries a witness, its verdict is Found, fills names valid rows, some world
# agrees with fills, and every world that agrees with fills matches q for i
def Witness.True(
  st: St.Store,
  i: S.Instance,
  q: S.Question,
  verdict: Contract.Verdict,
  witness: Maybe<&2, List<&2, St.Fill>>
) -> Type:
  match witness:
    case None{}:
      Unit
    case Some{fills}:
      Sigma<
        {verdict == Contract.Verdict.Found{} : Contract.Verdict},
        _ => Sigma<
          Fills.Valid(st, fills),
          _ => Sigma<
            Sigma<List<&2, Bk.Term>, w => World.Agrees(st, fills, Instance.open(i), w)>,
            _ => @w: List<&2, Bk.Term> -> World.Agrees(
              st,
              fills,
              Instance.open(i),
              w
            ) -> Contract.Matches(D.domain(), i, q, w)>>>

# the answer's verdict (and witness, if any) is true for question q in instance i
def Answer.True(st: St.Store, i: S.Instance, q: S.Question, ans: St.Answer) -> Type:
  match ans:
    case St.Answer{_, verdict, witness, _}:
      Sigma<
        Contract.Verdict.True(D.domain(), i, q, verdict),
        _ => Witness.True(st, i, q, verdict, witness)>

# Store invariants and book representation
# ----------------------------------------

# each name, label list, term and def is stored once (content uniqueness); and every kept
# answer in st.answers is true in each book where its reads hold
def Names.Unique(st: St.Store) -> Type:
  @i: U32 -> @j: U32 -> @k: List<&2, Word(8n)> -> Name.At(st, i, k) -> Name.At(st, j, k) -> {i == j : U32}

def Labels.Unique(st: St.Store) -> Type:
  @i: U32 -> @j: U32 -> @ks: List<&2, List<&2, Word(8n)>> -> Labels.At(st, i, ks) -> Labels.At(st, j, ks) -> {i == j : U32}

def Terms.Unique(st: St.Store) -> Type:
  @i: U32 -> @j: U32 -> @t: Bk.Term -> Term.At(st, i, t) -> Term.At(st, j, t) -> {i == j : U32}

def Defs.Unique(st: St.Store) -> Type:
  @i: U32 -> @j: U32 -> @d: Bk.Def -> Def.At(st, i, d) -> Def.At(st, j, d) -> {i == j : U32}

def Answers.Sound(st: St.Store) -> Type:
  @idx: U32 -> @ans: St.Answer -> {U32.is_lt(idx, St.Store.answer_count(st)) == True{} : Bool} -> {
    Rows.at(Maybe<&2, St.Answer>, St.Store.answers(st), idx) == Some{Some{ans}} : Maybe<&2, Maybe<&2, St.Answer>>
  } -> @q: S.Question -> Goal.At(st, St.Answer.goal(ans), q) -> @i: S.Instance -> Reads.Hold(
    st,
    i,
    St.Answer.reads(ans)
  ) -> Answer.True(st, i, q, ans)

# Well-formed rows and kept answers (bottom up, closed below counts)
# ------------------------------------------------------------------

def U32.sub1.if(zero: Bool, x: U32) -> U32:
  match zero:
    case True{}:
      0
    case False{}:
      U32.sub(x, 1)

# saturating x - 1 on U32
def U32.sub1(+x: U32) -> U32:
  U32.sub1.if(U32.is_zero(x), x)

# saturating x - 2 on U32
def U32.sub2(x: U32) -> U32:
  U32.sub1(U32.sub1(x))

# every label row below label_count names an existing name and a tail strictly below itself
def Labels.WellFormed(st: St.Store) -> Type:
  @id: U32 -> @nid: U32 -> @tail: U32 -> {U32.is_lt(id, St.Store.label_count(st)) == True{} : Bool} -> {
    Rows.at(St.LabelRow, St.Store.label_rows(st), id) == Some{St.LabelRow{nid, tail}} : Maybe<&2, St.LabelRow>
  } -> Sigma<
    {U32.is_lt(nid, St.Store.name_count(st)) == True{} : Bool},
    _ => {U32.is_le(tail, id) == True{} : Bool}>

# child term id cid lies strictly below parent id and has loose bound l
def TermChild.Loose(st: St.Store, id: U32, cid: U32, l: U32) -> Type:
  Sigma<
    {U32.is_lt(cid, id) == True{} : Bool},
    _ => Sigma<
      U32,
      h => Sigma<
        U32,
        a => Sigma<
          U32,
          b => Sigma<
            U32,
            c => Sigma<
              {Rows.at(St.TermRow, St.Store.term_rows(st), cid) == Some{St.TermRow{h, a, b, c}} : Maybe<&2, St.TermRow>},
              _ => {Head.loose(h) == l : U32}>>>>>>

def TermRow.Wf.unit(q: U32, l: U32, a: U32, b: U32, c: U32) -> Type:
  Sigma<
    {q == 0 : U32},
    _ => Sigma<{l == 0 : U32}, _ => Sigma<{a == 0 : U32}, _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>>>

def TermRow.Wf.name(st: St.Store, q: U32, l: U32, a: U32, b: U32, c: U32) -> Type:
  Sigma<
    {q == 0 : U32},
    _ => Sigma<
      {l == 0 : U32},
      _ => Sigma<
        {U32.is_lt(a, St.Store.name_count(st)) == True{} : Bool},
        _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>>>

def TermRow.Wf.un(st: St.Store, id: U32, q: U32, l: U32, a: U32, b: U32, c: U32) -> Type:
  Sigma<
    {q == 0 : U32},
    _ => Sigma<TermChild.Loose(st, id, a, l), _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>>

def TermRow.Wf.bin(st: St.Store, id: U32, Q: Type, l: U32, a: U32, b: U32, c: U32) -> Type:
  Sigma<
    Q,
    _ => Sigma<
      U32,
      la => Sigma<
        U32,
        lb => Sigma<
          TermChild.Loose(st, id, a, la),
          _ => Sigma<
            TermChild.Loose(st, id, b, lb),
            _ => Sigma<{l == U32.max(la, lb) : U32}, _ => {c == 0 : U32}>>>>>>

def TermRow.Wf.bind(st: St.Store, id: U32, q: U32, l: U32, a: U32, b: U32, c: U32) -> Type:
  Sigma<
    {U32.is_lt(q, 3) == True{} : Bool},
    _ => Sigma<
      U32,
      la => Sigma<
        U32,
        lb => Sigma<
          TermChild.Loose(st, id, a, la),
          _ => Sigma<
            TermChild.Loose(st, id, b, lb),
            _ => Sigma<{l == U32.max(la, U32.sub1(lb)) : U32}, _ => {c == 0 : U32}>>>>>>

# term row at id is well formed by its kind: known kind (0..18), valid quantity, exact loose
# bound, unused parts 0, names/labels below counts, and child terms strictly below id
def TermRow.WellFormed.kind(
  st: St.Store,
  id: U32,
  k: Nat,
  q: U32,
  l: U32,
  a: U32,
  b: U32,
  c: U32
) -> Type:
  match k:
    # 0 Var
    case 0n:
      Sigma<
        {q == 0 : U32},
        _ => Sigma<
          {U32.is_lt(a, 33554431) == True{} : Bool},
          _ => Sigma<{l == U32.inc(a) : U32}, _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>>>
    # 1 Ref
    case 1n:
      TermRow.Wf.name(st, q, l, a, b, c)
    # 2 Ann
    case 2n:
      TermRow.Wf.bin(st, id, {q == 0 : U32}, l, a, b, c)
    # 3 Let
    case 3n:
      TermRow.Wf.bind(st, id, q, l, a, b, c)
    # 4 Typ
    case 4n:
      TermRow.Wf.un(st, id, q, l, a, b, c)
    # 5 Min
    case 5n:
      TermRow.Wf.bin(st, id, {q == 0 : U32}, l, a, b, c)
    # 6 All
    case 6n:
      TermRow.Wf.bind(st, id, q, l, a, b, c)
    # 7 Lam
    case 7n:
      Sigma<
        {U32.is_lt(q, 3) == True{} : Bool},
        _ => Sigma<
          U32,
          la => Sigma<
            TermChild.Loose(st, id, a, la),
            _ => Sigma<{l == U32.sub1(la) : U32}, _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>>>>
    # 8 App
    case 8n:
      TermRow.Wf.bin(st, id, {U32.is_lt(q, 3) == True{} : Bool}, l, a, b, c)
    # 9 Sig
    case 9n:
      TermRow.Wf.bind(st, id, q, l, a, b, c)
    # 10 Tup
    case 10n:
      TermRow.Wf.bin(st, id, {U32.is_lt(q, 3) == True{} : Bool}, l, a, b, c)
    # 11 Prj
    case 11n:
      TermRow.Wf.un(st, id, q, l, a, b, c)
    # 12 Enu
    case 12n:
      Sigma<
        {q == 0 : U32},
        _ => Sigma<
          {l == 0 : U32},
          _ => Sigma<
            {U32.is_le(a, St.Store.label_count(st)) == True{} : Bool},
            _ => Sigma<{b == 0 : U32}, _ => {c == 0 : U32}>>>>
    # 13 Lab
    case 13n:
      TermRow.Wf.name(st, q, l, a, b, c)
    # 14 Mat
    case 14n:
      Sigma<
        {q == 0 : U32},
        _ => Sigma<
          {U32.is_lt(a, St.Store.name_count(st)) == True{} : Bool},
          _ => Sigma<
            U32,
            lb => Sigma<
              U32,
              lc => Sigma<
                TermChild.Loose(st, id, b, lb),
                _ => Sigma<TermChild.Loose(st, id, c, lc), _ => {l == U32.max(lb, lc) : U32}>>>>>>
    # 15 Efq
    case 15n:
      TermRow.Wf.unit(q, l, a, b, c)
    # 16 Eql
    case 16n:
      Sigma<
        {q == 0 : U32},
        _ => Sigma<
          U32,
          la => Sigma<
            U32,
            lb => Sigma<
              U32,
              lc => Sigma<
                TermChild.Loose(st, id, a, la),
                _ => Sigma<
                  TermChild.Loose(st, id, b, lb),
                  _ => Sigma<
                    TermChild.Loose(st, id, c, lc),
                    _ => {l == U32.max(la, U32.max(lb, lc)) : U32}>>>>>>>
    # 17 Rfl
    case 17n:
      TermRow.Wf.unit(q, l, a, b, c)
    # 18 Rwt
    case 18n:
      Sigma<
        {q == 0 : U32},
        _ => Sigma<
          U32,
          la => Sigma<
            U32,
            lb => Sigma<
              U32,
              lc => Sigma<
                TermChild.Loose(st, id, a, la),
                _ => Sigma<
                  TermChild.Loose(st, id, b, lb),
                  _ => Sigma<
                    TermChild.Loose(st, id, c, lc),
                    _ => {l == U32.max(la, U32.max(U32.sub2(lb), lc)) : U32}>>>>>>>
    case 19n+_:
      Empty

def Terms.WellFormed(st: St.Store) -> Type:
  @id: U32 -> @h: U32 -> @a: U32 -> @b: U32 -> @c: U32 -> {
    U32.is_lt(id, St.Store.term_count(st)) == True{} : Bool
  } -> {
    Rows.at(St.TermRow, St.Store.term_rows(st), id) == Some{St.TermRow{h, a, b, c}} : Maybe<&2, St.TermRow>
  } -> TermRow.WellFormed.kind(st, id, U32.to_nat(Head.kind(h)), Head.quan(h), Head.loose(h), a, b, c)

# every def row below def_count names an existing name and existing type/body terms
def Defs.WellFormed(st: St.Store) -> Type:
  @id: U32 -> @nid: U32 -> @tid: U32 -> @bid: U32 -> @o: Bool -> {
    U32.is_lt(id, St.Store.def_count(st)) == True{} : Bool
  } -> {
    Rows.at(St.DefRow, St.Store.def_rows(st), id) == Some{St.DefRow{nid, tid, bid, o}} : Maybe<&2, St.DefRow>
  } -> Sigma<
    {U32.is_lt(nid, St.Store.name_count(st)) == True{} : Bool},
    _ => Sigma<
      {U32.is_lt(tid, St.Store.term_count(st)) == True{} : Bool},
      _ => {U32.is_lt(bid, St.Store.term_count(st)) == True{} : Bool}>>

def Asked.InBounds(st: St.Store, xs: List<&2, St.TagAt>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{St.TagAt{St.Pos{nid, _}, _}, rest}:
      Sigma<{U32.is_lt(nid, St.Store.name_count(st)) == True{} : Bool}, _ => Asked.InBounds(st, rest)>

def Goal.InBounds(st: St.Store, g: St.Goal) -> Type:
  match g:
    case St.Goal{xs, _}:
      Asked.InBounds(st, xs)

def Fills.InBounds(st: St.Store, fills: List<&2, St.Fill>) -> Type:
  match fills:
    case Nil{}:
      Unit
    case Con{St.Fill{nid, bid}, rest}:
      Sigma<
        {U32.is_lt(nid, St.Store.name_count(st)) == True{} : Bool},
        _ => Sigma<{U32.is_lt(bid, St.Store.term_count(st)) == True{} : Bool}, _ => Fills.InBounds(st, rest)>>

def Witness.InBounds(st: St.Store, witness: Maybe<&2, List<&2, St.Fill>>) -> Type:
  match witness:
    case None{}:
      Unit
    case Some{fills}:
      Fills.InBounds(st, fills)

def Seen.InBounds(st: St.Store, got: St.Seen) -> Type:
  match got:
    case St.Seen.one{tid}:
      {U32.is_lt(tid, St.Store.term_count(st)) == True{} : Bool}
    case _:
      Unit

def BodySeen.InBounds(st: St.Store, got: St.BodySeen) -> Type:
  match got:
    case St.BodySeen.one{bid}:
      {U32.is_lt(bid, St.Store.term_count(st)) == True{} : Bool}
    case _:
      Unit

def Read.InBounds(st: St.Store, r: St.Read) -> Type:
  match r:
    case St.Read.type{nid, got}:
      Sigma<{U32.is_lt(nid, St.Store.name_count(st)) == True{} : Bool}, _ => Seen.InBounds(st, got)>
    case St.Read.body{nid, got}:
      Sigma<{U32.is_lt(nid, St.Store.name_count(st)) == True{} : Bool}, _ => BodySeen.InBounds(st, got)>
    case St.Read.before{a, b, _}:
      Sigma<
        {U32.is_lt(a, St.Store.name_count(st)) == True{} : Bool},
        _ => {U32.is_lt(b, St.Store.name_count(st)) == True{} : Bool}>

def Reads.InBounds(st: St.Store, rs: List<&2, St.Read>) -> Type:
  match rs:
    case Nil{}:
      Unit
    case Con{r, rest}:
      Sigma<Read.InBounds(st, r), _ => Reads.InBounds(st, rest)>

# every kept answer's goal, witness and reads name only rows that exist below the counts
def Answers.WellFormed(st: St.Store) -> Type:
  @idx: U32 -> @goal: St.Goal -> @v: Contract.Verdict -> @w: Maybe<&2, List<&2, St.Fill>> -> @rs: List<&2, St.Read> -> {
    U32.is_lt(idx, St.Store.answer_count(st)) == True{} : Bool
  } -> {
    Rows.at(Maybe<&2, St.Answer>, St.Store.answers(st), idx)
      == Some{Some{St.Answer{goal, v, w, rs}}} : Maybe<&2, Maybe<&2, St.Answer>>
  } -> Sigma<Goal.InBounds(st, goal), _ => Sigma<Witness.InBounds(st, w), _ => Reads.InBounds(st, rs)>>

def Store.WellFormed(st: St.Store) -> Type:
  Sigma<
    Labels.WellFormed(st),
    _ => Sigma<Terms.WellFormed(st), _ => Sigma<Defs.WellFormed(st), _ => Answers.WellFormed(st)>>>

# Finders and array capacities
# ----------------------------

# cap is a power of two in 1 .. Arr.MAX() (never 0 from depth-32 wraparound)
def Cap.Valid(+cap: U32) -> Bool:
  U32.is_gt(cap, 0) && U32.is_le(cap, St.Rows.MAX()) && U32.is_zero(U32.and(cap, U32.sub(cap, 1)))

# row target is reachable from chain head cur (0 = empty, 1 + id = row id) along next,
# stepping only strictly downward
type Chain.Has<-next: Array<U32>, -cur: U32, -target: U32> is Type:
  Chain.here{e: {cur == U32.inc(target) : U32}}
  Chain.step{
    id: U32,
    nxt: U32,
    ec: {cur == U32.inc(id) : U32},
    lt: {U32.is_lt(target, id) == True{} : Bool},
    en: {Rows.at(U32, next, id) == Some{nxt} : Maybe<&2, U32>},
    rest: Chain.Has<next, nxt, target>
  }

# finder f is valid for count rows in rows under hash:
# - rows, next and buckets have valid power-of-two capacities <= Arr.MAX();
# - rows and next hold at least count entries; buckets has capacity mask + 1;
# - each non-zero bucket head is 1 + id with id < count and belongs to that bucket;
# - each non-zero next[id] is 1 + prev with prev < id and belongs to the same bucket;
# - every row id < count is reachable from bucket (hash(row[id]) & mask).
def Finder.Valid(
  -R: Data,
  rows: Array<R>,
  count: U32,
  f: St.Finder,
  hash: R -> U32
) -> Type:
  match f:
    case St.Finder{buckets, mask, next}:
      Sigma<
        {Cap.Valid(Rows.cap(R, rows)) == True{} : Bool},
        _ => Sigma<
          {U32.is_le(count, Rows.cap(R, rows)) == True{} : Bool},
          _ => Sigma<
            {Cap.Valid(Rows.cap(U32, next)) == True{} : Bool},
            _ => Sigma<
              {U32.is_le(count, Rows.cap(U32, next)) == True{} : Bool},
              _ => Sigma<
                {Cap.Valid(Rows.cap(U32, buckets)) == True{} : Bool},
                _ => Sigma<
                  {U32.is_lt(mask, Rows.cap(U32, buckets)) == True{} : Bool},
                  _ => Sigma<
                    {U32.is_eq(U32.inc(mask), Rows.cap(U32, buckets)) == True{} : Bool},
                    _ => Sigma<
                      @b: U32 -> @head: U32 -> {U32.is_lt(b, Rows.cap(U32, buckets)) == True{} : Bool} -> {
                        Rows.at(U32, buckets, b) == Some{head} : Maybe<&2, U32>
                      } -> {U32.is_zero(head) == False{} : Bool} -> Sigma<
                        {U32.is_lt(U32.sub(head, 1), count) == True{} : Bool},
                        _ => @r: R -> {Rows.at(R, rows, U32.sub(head, 1)) == Some{r} : Maybe<&2, R>} -> {
                          U32.and(hash(r), mask) == b : U32
                        }>,
                      _ => Sigma<
                        @id: U32 -> @r: R -> @nxt: U32 -> {U32.is_lt(id, count) == True{} : Bool} -> {
                          Rows.at(R, rows, id) == Some{r} : Maybe<&2, R>
                        } -> {Rows.at(U32, next, id) == Some{nxt} : Maybe<&2, U32>} -> {
                          U32.is_zero(nxt) == False{} : Bool
                        } -> Sigma<
                          {U32.is_lt(U32.sub(nxt, 1), id) == True{} : Bool},
                          _ => @rp: R -> {Rows.at(R, rows, U32.sub(nxt, 1)) == Some{rp} : Maybe<&2, R>} -> {
                            U32.and(hash(rp), mask) == U32.and(hash(r), mask) : U32
                          }>,
                        _ => @id: U32 -> @r: R -> {U32.is_lt(id, count) == True{} : Bool} -> {
                          Rows.at(R, rows, id) == Some{r} : Maybe<&2, R>
                        } -> Sigma<
                          U32,
                          head => Sigma<
                            {Rows.at(U32, buckets, U32.and(hash(r), mask)) == Some{head} : Maybe<&2, U32>},
                            _ => Chain.Has<next, head, id>>>>>>>>>>>>

# capacities of non-finder arrays (valid power of two <= Arr.MAX()) and mark <= count bounds
def Store.Bounds(st: St.Store) -> Type:
  Sigma<
    {Cap.Valid(Rows.cap(U32, St.Store.node_types(st))) == True{} : Bool},
    _ => Sigma<
      {U32.is_le(St.Store.term_count(st), Rows.cap(U32, St.Store.node_types(st))) == True{} : Bool},
      _ => Sigma<
        {Cap.Valid(Rows.cap(Maybe<&2, St.Book>, St.Store.books(st))) == True{} : Bool},
        _ => Sigma<
          {U32.is_le(St.Store.book_count(st), Rows.cap(Maybe<&2, St.Book>, St.Store.books(st))) == True{} : Bool},
          _ => Sigma<
            {Cap.Valid(Rows.cap(Maybe<&2, St.Answer>, St.Store.answers(st))) == True{} : Bool},
            _ => Sigma<
              {U32.is_le(St.Store.answer_count(st), Rows.cap(Maybe<&2, St.Answer>, St.Store.answers(st))) == True{} : Bool},
              _ => Sigma<
                {U32.is_le(St.Mark.names(St.Store.mark(st)), St.Store.name_count(st)) == True{} : Bool},
                _ => Sigma<
                  {U32.is_le(St.Mark.labels(St.Store.mark(st)), St.Store.label_count(st)) == True{} : Bool},
                  _ => Sigma<
                    {U32.is_le(St.Mark.terms(St.Store.mark(st)), St.Store.term_count(st)) == True{} : Bool},
                    _ => {U32.is_le(St.Mark.defs(St.Store.mark(st)), St.Store.def_count(st)) == True{} : Bool}>>>>>>>>>

def Store.Finders(st: St.Store) -> Type:
  Sigma<
    Finder.Valid(List<&2, Word(8n)>, St.Store.name_bytes(st), St.Store.name_count(st), St.Store.name_find(st), St.Hash.name),
    _ => Sigma<
      Finder.Valid(St.LabelRow, St.Store.label_rows(st), St.Store.label_count(st), St.Store.label_find(st), St.Hash.label),
      _ => Sigma<
        Finder.Valid(St.TermRow, St.Store.term_rows(st), St.Store.term_count(st), St.Store.term_find(st), St.Hash.term),
        _ => Finder.Valid(St.DefRow, St.Store.def_rows(st), St.Store.def_count(st), St.Store.def_find(st), St.Hash.def)>>>

def Store.Valid(st: St.Store) -> Type:
  Sigma<
    Names.Unique(st),
    _ => Sigma<
      Labels.Unique(st),
      _ => Sigma<
        Terms.Unique(st),
        _ => Sigma<
          Defs.Unique(st),
          _ => Sigma<
            Store.WellFormed(st),
            _ => Sigma<Store.Finders(st), _ => Sigma<Store.Bounds(st), _ => Answers.Sound(st)>>>>>>>

# the book bk in st holds the instance i: same defs (with dup flag), same relative order
# (places), no ghost entries, and same open names
def Book.Holds(st: St.Store, bk: St.Book, i: S.Instance) -> Type:
  Sigma<
    @k: List<&2, Word(8n)> -> @d: Bk.Def -> {
      Ev.Book.get(Instance.book(i), k) == Some{d} : Maybe<Bk.Def>
    } -> Sigma<
      U32,
      nid => Sigma<
        U32,
        did => Sigma<
          U32,
          place => Sigma<
            Name.At(st, nid, k),
            _ => Sigma<
              Def.At(st, did, d),
              _ => {
                Slots.at(St.BookEntry, St.Book.entries(bk), nid)
                  == Some{St.BookEntry{did, place, Nat.is_gt(Defs.count(Instance.book(i), k), 1n)}}
                  : Maybe<&2, St.BookEntry>
              }>>>>>,
    _ => Sigma<
      @nid: U32 -> @e: St.BookEntry -> {
        Slots.at(St.BookEntry, St.Book.entries(bk), nid) == Some{e} : Maybe<&2, St.BookEntry>
      } -> Sigma<
        List<&2, Word(8n)>,
        k => Sigma<
          Name.At(st, nid, k),
          _ => {Maybe.is_some(&1, Bk.Def, Ev.Book.get(Instance.book(i), k)) == True{} : Bool}>>,
      _ => Sigma<
        @n1: U32 -> @n2: U32 -> @k1: List<&2, Word(8n)> -> @k2: List<&2, Word(8n)> -> @e1: St.BookEntry -> @e2: St.BookEntry -> Name.At(
          st,
          n1,
          k1
        ) -> Name.At(st, n2, k2) -> {
          Slots.at(St.BookEntry, St.Book.entries(bk), n1) == Some{e1} : Maybe<&2, St.BookEntry>
        } -> {
          Slots.at(St.BookEntry, St.Book.entries(bk), n2) == Some{e2} : Maybe<&2, St.BookEntry>
        } -> {
          Book.order(Instance.book(i), k1, k2) == Some{U32.cmp(St.BookEntry.place(e1), St.BookEntry.place(e2))}
            : Maybe<&2, Cmp>
        },
        _ => Sigma<
          @k: List<&2, Word(8n)> -> {
            Th.Names.has(Instance.open(i), k) == True{} : Bool
          } -> Sigma<
            U32,
            nid => Sigma<
              Name.At(st, nid, k),
              _ => {Slots.at(Unit, St.Book.open(bk), nid) == Some{Unit{}} : Maybe<&2, Unit>}>>,
          _ => Sigma<
            @nid: U32 -> {
              Slots.at(Unit, St.Book.open(bk), nid) == Some{Unit{}} : Maybe<&2, Unit>
            } -> Sigma<
              List<&2, Word(8n)>,
              k => Sigma<
                Name.At(st, nid, k),
                _ => {Th.Names.has(Instance.open(i), k) == True{} : Bool}>>,
            _ => @p: U32 -> @nid: U32 -> Sigma<
              ({Order.at(St.Book.order(bk), p) == Some{nid} : Maybe<&2, U32>} -> Sigma<
                St.BookEntry,
                e => Sigma<
                  {Slots.at(St.BookEntry, St.Book.entries(bk), nid) == Some{e} : Maybe<&2, St.BookEntry>},
                  _ => {St.BookEntry.place(e) == p : U32}>>),
              _ => @e: St.BookEntry -> {
                Slots.at(St.BookEntry, St.Book.entries(bk), nid) == Some{e} : Maybe<&2, St.BookEntry>
              } -> {St.BookEntry.place(e) == p : U32} -> {
                Order.at(St.Book.order(bk), p) == Some{nid} : Maybe<&2, U32>
              }>>>>>>

# book handle b is open in st and holds instance i
def Holds(st: St.Store, b: St.BookId, i: S.Instance) -> Type:
  Sigma<
    {U32.is_lt(St.BookId.id(b), St.Store.book_count(st)) == True{} : Bool},
    _ => Sigma<
      St.Book,
      bk => Sigma<
        {Rows.at(Maybe<&2, St.Book>, St.Store.books(st), St.BookId.id(b)) == Some{Some{bk}} : Maybe<&2, Maybe<&2, St.Book>>},
        _ => Book.Holds(st, bk, i)>>>

# Capacity bounds (all on U32 using St.Rows.MAX(), no large unary Nat literals)
# ----------------------------------------------------------------------------

# a + b <= limit in U32 without wrapping
def U32.fits_add(+a: U32, +b: U32, +limit: U32) -> Bool:
  U32.is_le(a, limit) && U32.is_le(b, U32.sub(limit, a))

def U32.checked_add.if(ok: Bool, a: U32, b: U32) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      Some{U32.add(a, b)}
    case False{}:
      None{}

# a + b when it fits within St.Rows.MAX(), else None
def U32.checked_add(+a: U32, +b: U32) -> Maybe<&2, U32>:
  U32.checked_add.if(U32.fits_add(a, b, St.Rows.MAX()), a, b)

def U32.add_maybe(x: Maybe<&2, U32>, y: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match x y:
    case Some{a} Some{b}:
      U32.checked_add(a, b)
    case _ _:
      None{}

def U32.inc_maybe(x: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match x:
    case Some{a}:
      U32.checked_add(1, a)
    case None{}:
      None{}

def Names.len_u32(ks: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, U32>:
  match ks:
    case Nil{}:
      Some{0}
    case Con{_, rest}:
      U32.inc_maybe(Names.len_u32(rest))

# variable index i fits in the 25-bit loose field of TermRow.head (0 .. 33554430)
def Var.Fits(i: Nat) -> Type:
  Sigma<U32, u => Sigma<{U32.is_lt(u, 33554431) == True{} : Bool}, _ => {U32.to_nat(u) == i : Nat}>>

# every de Bruijn variable index in t fits in 25 bits
def Term.Fits(t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Var{i}:
      Var.Fits(i)
    case Bk.Term.Ann{x, T}:
      Sigma<Term.Fits(x), _ => Term.Fits(T)>
    case Bk.Term.Let{_, v, f}:
      Sigma<Term.Fits(v), _ => Term.Fits(f)>
    case Bk.Term.Typ{q}:
      Term.Fits(q)
    case Bk.Term.Min{a, b}:
      Sigma<Term.Fits(a), _ => Term.Fits(b)>
    case Bk.Term.All{_, A, B}:
      Sigma<Term.Fits(A), _ => Term.Fits(B)>
    case Bk.Term.Lam{_, f}:
      Term.Fits(f)
    case Bk.Term.App{_, f, x}:
      Sigma<Term.Fits(f), _ => Term.Fits(x)>
    case Bk.Term.Sig{_, A, B}:
      Sigma<Term.Fits(A), _ => Term.Fits(B)>
    case Bk.Term.Tup{_, a, b}:
      Sigma<Term.Fits(a), _ => Term.Fits(b)>
    case Bk.Term.Prj{h}:
      Term.Fits(h)
    case Bk.Term.Mat{_, h, m}:
      Sigma<Term.Fits(h), _ => Term.Fits(m)>
    case Bk.Term.Eql{a, b, T}:
      Sigma<Term.Fits(a), _ => Sigma<Term.Fits(b), _ => Term.Fits(T)>>
    case Bk.Term.Rwt{e, P, f}:
      Sigma<Term.Fits(e), _ => Sigma<Term.Fits(P), _ => Term.Fits(f)>>
    case _:
      Unit

def Def.Fits(d: Bk.Def) -> Type:
  match d:
    case Bk.Def{_, T, v, _}:
      Sigma<Term.Fits(T), _ => Term.Fits(v)>

def Defs.Fits(ds: List<&2, Bk.Def>) -> Type:
  match ds:
    case Nil{}:
      Unit
    case Con{d, rest}:
      Sigma<Def.Fits(d), _ => Defs.Fits(rest)>

def Edit.Fits(e: St.Edit) -> Type:
  match e:
    case St.Edit.put{d, _}:
      Def.Fits(d)
    case _:
      Unit

# upper bound on new rows (names, labels, terms) that storing t can add; None if >= 2^32
def Term.nodes(t: Bk.Term) -> Maybe<&2, U32>:
  match t:
    case Bk.Term.Ann{x, T}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(x), Term.nodes(T)))
    case Bk.Term.Let{_, v, f}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(v), Term.nodes(f)))
    case Bk.Term.Typ{q}:
      U32.inc_maybe(Term.nodes(q))
    case Bk.Term.Min{a, b}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(a), Term.nodes(b)))
    case Bk.Term.All{_, A, B}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(A), Term.nodes(B)))
    case Bk.Term.Lam{_, f}:
      U32.inc_maybe(Term.nodes(f))
    case Bk.Term.App{_, f, x}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(f), Term.nodes(x)))
    case Bk.Term.Sig{_, A, B}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(A), Term.nodes(B)))
    case Bk.Term.Tup{_, a, b}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(a), Term.nodes(b)))
    case Bk.Term.Prj{h}:
      U32.inc_maybe(Term.nodes(h))
    case Bk.Term.Enu{ks}:
      U32.inc_maybe(Names.len_u32(ks))
    case Bk.Term.Mat{_, h, m}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(h), Term.nodes(m)))
    case Bk.Term.Eql{a, b, T}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(a), U32.add_maybe(Term.nodes(b), Term.nodes(T))))
    case Bk.Term.Rwt{e, P, f}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(e), U32.add_maybe(Term.nodes(P), Term.nodes(f))))
    case _:
      Some{1}

def Def.nodes(d: Bk.Def) -> Maybe<&2, U32>:
  match d:
    case Bk.Def{_, T, v, _}:
      U32.inc_maybe(U32.add_maybe(Term.nodes(T), Term.nodes(v)))

def Defs.nodes(ds: List<&2, Bk.Def>) -> Maybe<&2, U32>:
  match ds:
    case Nil{}:
      Some{0}
    case Con{d, rest}:
      U32.add_maybe(Def.nodes(d), Defs.nodes(rest))

def Instance.size(i: S.Instance) -> Maybe<&2, U32>:
  match i:
    case S.Instance{ds, open}:
      U32.add_maybe(Defs.nodes(ds), Names.len_u32(open))

def Edit.size(e: St.Edit) -> Maybe<&2, U32>:
  match e:
    case St.Edit.put{d, _}:
      U32.inc_maybe(Def.nodes(d))
    case St.Edit.remove{_}:
      Some{0}
    case St.Edit.open_hole{_}:
      Some{1}
    case St.Edit.close_hole{_}:
      Some{0}

# st has room within St.Rows.MAX() for n new rows (names, labels, terms, defs) and 1 book
def Store.Room.of(st: St.Store, +n: U32) -> Type:
  Sigma<
    {U32.fits_add(St.Store.name_count(st), n, St.Rows.MAX()) == True{} : Bool},
    _ => Sigma<
      {U32.fits_add(St.Store.label_count(st), n, St.Rows.MAX()) == True{} : Bool},
      _ => Sigma<
        {U32.fits_add(St.Store.term_count(st), n, St.Rows.MAX()) == True{} : Bool},
        _ => Sigma<
          {U32.fits_add(St.Store.def_count(st), n, St.Rows.MAX()) == True{} : Bool},
          _ => {U32.fits_add(St.Store.book_count(st), 1, St.Rows.MAX()) == True{} : Bool}>>>>

def Store.Room(st: St.Store, sz: Maybe<&2, U32>) -> Type:
  match sz:
    case None{}:
      Empty
    case Some{n}:
      Store.Room.of(st, n)

# The laws
# --------

# opening or editing keeps the store valid and every previously open book as it was;
# ok gives the target book; full is allowed only when the input does not fit or has no room
def Opened.Keeps(st: St.Store, target: S.Instance, CanFit: Type, out: St.Opened) -> Type:
  match out:
    case St.Opened.ok{st2, b2}:
      Sigma<
        Store.Valid(st2),
        _ => Sigma<
          Holds(st2, b2, target),
          _ => @b0: St.BookId -> @i0: S.Instance -> Holds(st, b0, i0) -> Holds(st2, b0, i0)>>
    case St.Opened.full{st2}:
      Sigma<
        Store.Valid(st2),
        _ => Sigma<
          @b0: St.BookId -> @i0: S.Instance -> Holds(st, b0, i0) -> Holds(st2, b0, i0),
          _ => CanFit -> Empty>>

# Law.Keeps: the empty store is valid (with no open books); opening or editing a book gives
# that book (or reports full only when it does not fit or there is no room), and each book
# that was open before stays as it was. Replaces Law.Edit of ../laws.bend.
def Law.Keeps(
  empty: St.Store,
  open: St.Store -> S.Instance -> St.Opened,
  edit: St.Store -> St.BookId -> St.Edit -> St.Opened
) -> Type:
  Sigma<
    Store.Valid(empty),
    _ => Sigma<
      {St.Store.book_count(empty) == 0 : U32},
      _ => Sigma<
        @st: St.Store -> @i: S.Instance -> Store.Valid(st) -> Opened.Keeps(
          st,
          i,
          Sigma<Defs.Fits(Instance.book(i)), _ => Store.Room(st, Instance.size(i))>,
          open(st, i)
        ),
        _ => @st: St.Store -> @b: St.BookId -> @i: S.Instance -> @e: St.Edit -> Store.Valid(st) -> Holds(
          st,
          b,
          i
        ) -> Opened.Keeps(
          st,
          Instance.edit(i, e),
          Sigma<Edit.Fits(e), _ => Store.Room(st, Edit.size(e))>,
          edit(st, b, e)
        )>>>

def Outcome.Reads(
  st: St.Store,
  i1: S.Instance,
  g: St.Goal,
  q: S.Question,
  fuel: U32,
  out: St.Outcome
) -> Type:
  match out:
    case St.Outcome{st2, next_fuel, ans}:
      Sigma<
        Store.Valid(st2),
        _ => Sigma<
          {U32.is_le(next_fuel, fuel) == True{} : Bool},
          _ => Sigma<
            @b0: St.BookId -> @i0: S.Instance -> Holds(st, b0, i0) -> Holds(st2, b0, i0),
            _ => Sigma<
              {St.Answer.goal(ans) == g : St.Goal},
              _ => Sigma<
                Goal.At(st2, g, q),
                _ => Sigma<
                  Reads.Hold(st2, i1, St.Answer.reads(ans)),
                  _ => @i2: S.Instance -> Reads.Hold(st2, i2, St.Answer.reads(ans)) -> Answer.True(st2, i2, q, ans)>>>>>>

# Law.Reads: an answer is true in each book that agrees on what the answer read.
def Law.Reads(ask: St.Store -> St.BookId -> St.Goal -> U32 -> St.Outcome) -> Type:
  @st: St.Store -> @b: St.BookId -> @i1: S.Instance -> @g: St.Goal -> @q: S.Question -> @fuel: U32 -> Store.Valid(
    st
  ) -> Holds(st, b, i1) -> Goal.At(st, g, q) -> Outcome.Reads(st, i1, g, q, fuel, ask(st, b, g, fuel))
