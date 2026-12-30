import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../rest.bend as Y
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./solver_hints.bend as H
import ./solver_names.bend as N
import ./solver_out.bend as O
import ./solver_rest.bend as R
import ../../../Book/proofs/view_term.bend as Vt
import ./term_refs.bend as Tr

# Two ways to the part of some names
# ==================================
#
# Index.reach finds what names rest on with one look at each reference. Rest.names finds it with passes over all defs,
# and its facts are proven. Both give the same names.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Has(a: Names(), k: Name()) -> Data:
  {Th.Names.has(a, k) == True{} : Bool}

def Len(a: Names()) -> Nat:
  List.length(&2, Name(), a)

def Join(a: Names(), b: Names()) -> Names():
  List.append(&2, Name(), a, b)

# The names that a term names, each one time
# ------------------------------------------

def Add(is_in: Bool, k: Name(), l: Names()) -> Names():
  match is_in:
    case True{}:
      l
    case False{}:
      Con{k, l}

def Sn(t: Bk.Term, +l: Names()) -> Names():
  match t:
    case Bk.Term.Ref{+k}:
      Add(Th.Names.has(l, k), k, l)
    case Bk.Term.Ann{+x0, +T0}:
      Sn(x0, Sn(T0, l))
    case Bk.Term.Let{_, +x0, +f0}:
      Sn(x0, Sn(f0, l))
    case Bk.Term.Typ{+q0}:
      Sn(q0, l)
    case Bk.Term.Min{+a0, +b0}:
      Sn(a0, Sn(b0, l))
    case Bk.Term.All{_, +A0, +B0}:
      Sn(A0, Sn(B0, l))
    case Bk.Term.Lam{_, +f0}:
      Sn(f0, l)
    case Bk.Term.App{_, +f0, +x0}:
      Sn(f0, Sn(x0, l))
    case Bk.Term.Sig{_, +A0, +B0}:
      Sn(A0, Sn(B0, l))
    case Bk.Term.Tup{_, +a0, +b0}:
      Sn(a0, Sn(b0, l))
    case Bk.Term.Prj{+h0}:
      Sn(h0, l)
    case Bk.Term.Mat{_, +h0, +m0}:
      Sn(h0, Sn(m0, l))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      Sn(a0, Sn(b0, Sn(T0, l)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      Sn(e0, Sn(P0, Sn(f0, l)))
    case _:
      l

def add_is(b: Bool, +k: Name(), +l: Names()) -> {Y.Seen.if(b, k, Y.Seen{l, V.Marks.of(l)}) == Y.Seen{Add(b, k, l), V.Marks.of(Add(b, k, l))} : Y.Seen}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def sn_step(+_: Unit, +k: Name(), +l: Names()) -> Names():
  Add(Th.Names.has(l, k), k, l)

def sn_eq(t: Bk.Term, +l: Names()) -> {Sn(t, l) == Tr.rfold(~Unit, ~Names(), ~sn_step, Unit{}, Tr.rtree(t), l) : Names()}:
  Tr.fold_eq(~Unit, ~Names(), ~sn_step, ~(_ => t0 => l0 => Sn(t0, l0)), Unit{}, {==}, t, l)

def seen_step(+k: Name(), +l: Names()) -> {Y.Seen.put(Y.Seen{l, V.Marks.of(l)}, k) == Y.Seen{sn_step(Unit{}, k, l), V.Marks.of(sn_step(Unit{}, k, l))} : Y.Seen}:
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(l)), Th.Names.has(l, k), Ck.marks(l, k)) : {Y.Seen.if(_, k, Y.Seen{l, V.Marks.of(l)}) == Y.Seen{Add(Th.Names.has(l, k), k, l), V.Marks.of(Add(Th.Names.has(l, k), k, l))} : Y.Seen}
  add_is(Th.Names.has(l, k), k, l)

def seen_is(t: Bk.Term, +l: Names()) -> {Y.Term.seen(t, Y.Seen{l, V.Marks.of(l)}) == Y.Seen{Sn(t, l), V.Marks.of(Sn(t, l))} : Y.Seen}:
  Tr.with_term(t, u => {Y.Term.seen(u, Y.Seen{l, V.Marks.of(l)}) == Y.Seen{Sn(u, l), V.Marks.of(Sn(u, l))} : Y.Seen}, +u =>
    (%Equal.sym(Y.Seen, Y.Term.seen(u, Y.Seen{l, V.Marks.of(l)}), Tr.rfold(~Unit, ~Y.Seen, ~(_ => k => s => Y.Seen.put(s, k)), Unit{}, Tr.rtree(u), Y.Seen{l, V.Marks.of(l)}), Tr.seen_eq(u, Y.Seen{l, V.Marks.of(l)})) : {_ == Y.Seen{Sn(u, l), V.Marks.of(Sn(u, l))} : Y.Seen}
      %Equal.sym(Names(), Sn(u, l), Tr.rfold(~Unit, ~Names(), ~sn_step, Unit{}, Tr.rtree(u), l), sn_eq(u, l)) : {Tr.rfold(~Unit, ~Y.Seen, ~(_ => k => s => Y.Seen.put(s, k)), Unit{}, Tr.rtree(u), Y.Seen{l, V.Marks.of(l)}) == Y.Seen{_, V.Marks.of(_)} : Y.Seen}
      Tr.rfold_sim(~Unit, ~Unit, ~Unit, ~Y.Seen, ~Names(), ~(_ => _ => _ => Unit), ~(_ => k => s => Y.Seen.put(s, k)), ~sn_step, ~(_ => _ => _ => s => l0 => {s == Y.Seen{l0, V.Marks.of(l0)} : Y.Seen}),
        ~(_ => _ => _ => _ => k => s => l0 => e => (%Equal.sym(Y.Seen, s, Y.Seen{l0, V.Marks.of(l0)}, e) : {Y.Seen.put(_, k) == Y.Seen{sn_step(Unit{}, k, l0), V.Marks.of(sn_step(Unit{}, k, l0))} : Y.Seen}; seen_step(k, l0))),
        Unit{}, Unit{}, Unit{}, Unit{}, Tr.rtree(u), Y.Seen{l, V.Marks.of(l)}, l, {==})))

def add_tail(b: Bool, +k: Name(), +l: Names(), +js: Names(), h: O.In(Add(b, k, l), js)) -> O.In(l, js):
  match b:
    case True{}:
      h
    case False{}:
      K.and.r(Th.Names.has(js, k), Th.Names.within(l, js), h)

def add_has(b: Bool, +k: Name(), +l: Names(), +js: Names(), +e: {Th.Names.has(l, k) == b : Bool}, +h: O.In(Add(b, k, l), js)) -> Has(js, k):
  match b:
    case True{}:
      O.has_in(l, js, k, h, e)
    case False{}:
      K.and.l(Th.Names.has(js, k), Th.Names.within(l, js), h)

def sn_tail(t: Bk.Term, +l: Names(), +js: Names(), h: O.In(Sn(t, l), js)) -> O.In(l, js):
  Tr.with_term(t, u => O.In(Sn(u, l), js) -> O.In(l, js), +u => h0 =>
    Tr.rfold_back(~Unit, ~Names(), ~Names(), ~sn_step, ~(_ => js0 => l0 => O.In(l0, js0)),
      ~(_ => js0 => k => l0 => y => add_tail(Th.Names.has(l0, k), k, l0, js0, y)),
      Unit{}, js, Tr.rtree(u), l, (%sn_eq(u, l) : O.In(_, js); h0)))(h)

def sn_within(t: Bk.Term, +l: Names(), +js: Names(), +h: O.In(Sn(t, l), js)) -> {Sl.Term.within(t, js) == True{} : Bool}:
  Tr.with_term(t, u => @+h0: O.In(Sn(u, l), js) -> {Sl.Term.within(u, js) == True{} : Bool}, +u => +h0 =>
    (%Equal.sym(Bool, Sl.Term.within(u, js), Tr.rand(~Names(), ~False{}, ~(js0 => k => Th.Names.has(js0, k)), js, Tr.rtree(u)), Tr.within_eq(js, u)) : {_ == True{} : Bool}
      Tr.rfold_to_and(~Unit, ~Names(), ~Names(), ~False{}, ~sn_step, ~(js0 => k => Th.Names.has(js0, k)), ~(_ => js0 => l0 => O.In(l0, js0)),
        ~(_ => js0 => k => l0 => y => add_tail(Th.Names.has(l0, k), k, l0, js0, y)),
        ~(b => {b == True{} : Bool}), ~(_ => js0 => k => l0 => y => add_has(Th.Names.has(l0, k), k, l0, js0, {==}, y)),
        {==}, Unit{}, js, Tr.rtree(u), l, (%sn_eq(u, l) : O.In(_, js); h0))))(h)

# Names that a closed term names
# ------------------------------

def Closed(t: Bk.Term, r: Names(), +ds: Defs()) -> Data:
  {Cl.Term.closed(t, V.Marks.of(r), H.Known(ds)) == True{} : Bool}

def Cov(a: Names(), +b: Names(), +ds: Defs()) -> Data:
  {R.Cover(a, b, Sl.Defs.names(ds)) == True{} : Bool}

# as Name.is_closed, with the list in place of its set
def one_has(+k: Name(), +r: Names(), +ds: Defs(), c: {Cl.Name.is_closed(k, V.Marks.of(r), H.Known(ds)) == True{} : Bool}) -> {Bool.or(Th.Names.has(r, k), Bool.not(Y.Marks.has(k, H.Known(ds)))) == True{} : Bool}:
  %Ck.marks(r, k) : {Bool.or(_, Bool.not(Y.Marks.has(k, H.Known(ds)))) == True{} : Bool}
  c

def has_one(+k: Name(), +r: Names(), +ds: Defs(), c: {Bool.or(Th.Names.has(r, k), Bool.not(Y.Marks.has(k, H.Known(ds)))) == True{} : Bool}) -> {Cl.Name.is_closed(k, V.Marks.of(r), H.Known(ds)) == True{} : Bool}:
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(r)), Th.Names.has(r, k), Ck.marks(r, k)) : {Bool.or(_, Bool.not(Y.Marks.has(k, H.Known(ds)))) == True{} : Bool}
  c

def one_cover(+k: Name(), +r: Names(), +ds: Defs(), +c: {Cl.Name.is_closed(k, V.Marks.of(r), H.Known(ds)) == True{} : Bool}) -> {R.Cover.one(k, r, Sl.Defs.names(ds)) == True{} : Bool}:
  R.cover_if(Th.Names.has(Sl.Defs.names(ds), k), k, r, Sl.Defs.names(ds), {==}, y => R.cover_out(Th.Names.has(r, k), Y.Marks.has(k, H.Known(ds)), one_has(k, r, ds, c), H.is_known(ds, k, y)))

def add_cover(b: Bool, +k: Name(), +l: Names(), +r: Names(), +ds: Defs(), h: {R.Cover.one(k, r, Sl.Defs.names(ds)) == True{} : Bool}, g: Cov(l, r, ds)) -> Cov(Add(b, k, l), r, ds):
  match b:
    case True{}:
      g
    case False{}:
      K.and.i(R.Cover.one(k, r, Sl.Defs.names(ds)), R.Cover(l, r, Sl.Defs.names(ds)), h, g)

def sn_cover_c(+p: K.P2(Names(), Defs()), +k: Name()) -> Bool:
  Cl.Name.is_closed(k, V.Marks.of(K.p2.fst(Names(), Defs(), p)), H.Known(K.p2.snd(Names(), Defs(), p)))

def sn_cover(t: Bk.Term, +l: Names(), +r: Names(), +ds: Defs(), +c: Closed(t, r, ds), +g: Cov(l, r, ds)) -> Cov(Sn(t, l), r, ds):
  Tr.with_term(t, u => @+c0: Closed(u, r, ds) -> Cov(Sn(u, l), r, ds), +u => +c0 =>
    (%Equal.sym(Names(), Sn(u, l), Tr.rfold(~Unit, ~Names(), ~sn_step, Unit{}, Tr.rtree(u), l), sn_eq(u, l)) : Cov(_, r, ds)
      Tr.rfold_and_fwd(~Unit, ~K.P2(Names(), Defs()), ~Unit, ~Names(), ~True{}, ~sn_step, ~sn_cover_c,
        ~(_ => p => _ => l0 => Cov(l0, K.p2.fst(Names(), Defs(), p), K.p2.snd(Names(), Defs(), p))),
        ~(_ => p => _ => k => l0 => hp => hg => add_cover(Th.Names.has(l0, k), k, l0, K.p2.fst(Names(), Defs(), p), K.p2.snd(Names(), Defs(), p), one_cover(k, K.p2.fst(Names(), Defs(), p), K.p2.snd(Names(), Defs(), p), hp), hg)),
        Unit{}, (r, ds), Unit{}, Tr.rtree(u), l, (%Tr.and_eq(~K.P2(Names(), Defs()), ~True{}, ~sn_cover_c, ~(p => u0 => Cl.Term.closed(u0, V.Marks.of(K.p2.fst(Names(), Defs(), p)), H.Known(K.p2.snd(Names(), Defs(), p)))), (r, ds), u, {==}) : {_ == True{} : Bool}; c0), g)))(c)

def within_closed(t: Bk.Term, +r: Names(), +ds: Defs(), +w: {Sl.Term.within(t, r) == True{} : Bool}) -> Closed(t, r, ds):
  Vt.term.bool_imp(
    ~K.P2(Names(), Defs()), ~(_ => Unit), ~Unit, ~False{}, ~True{}, ~(_ => e => e),
    ~(x => _ => u => Sl.Term.within(u, K.p2.fst(Names(), Defs(), x))),
    ~(x => _ => u => Cl.Term.closed(u, V.Marks.of(K.p2.fst(Names(), Defs(), x)), H.Known(K.p2.snd(Names(), Defs(), x)))),
    ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}),
    ~(x => _ => k => Th.Names.has(K.p2.fst(Names(), Defs(), x), k)),
    ~(x => _ => k => Cl.Name.is_closed(k, V.Marks.of(K.p2.fst(Names(), Defs(), x)), H.Known(K.p2.snd(Names(), Defs(), x)))),
    ~(_ => _ => _ => _ => _ => {==}),
    ~(+x => _ => _ => +k => +h0 =>
      %Equal.sym(Bool, Th.Names.has(K.p2.fst(Names(), Defs(), x), k), True{}, h0) : {Cl.Name.is_closed(k, V.Marks.of(K.p2.fst(Names(), Defs(), x)), H.Known(K.p2.snd(Names(), Defs(), x))) == _ : Bool}
      has_one(k, K.p2.fst(Names(), Defs(), x), K.p2.snd(Names(), Defs(), x), N.or.l(Th.Names.has(K.p2.fst(Names(), Defs(), x), k), Bool.not(Y.Marks.has(k, H.Known(K.p2.snd(Names(), Defs(), x)))), h0))),
    t, (r, ds), Unit{}, Unit{}, w, {==}, {==})

def one_more(b: Bool, +k: Name(), +a: Names(), +r: Names(), +ds: Defs(), +e: {Y.Marks.has(k, H.Known(ds)) == b : Bool}, +cv: Cov(a, r, ds), h: {Bool.or(Th.Names.has(a, k), Bool.not(b)) == True{} : Bool}) -> {Bool.or(Th.Names.has(r, k), Bool.not(b)) == True{} : Bool}:
  match b:
    case True{}:
      N.or.l(Th.Names.has(r, k), False{}, R.cover_in(k, r, Sl.Defs.names(ds), R.cover_at(a, r, Sl.Defs.names(ds), k, cv, R.cover_out(Th.Names.has(a, k), True{}, h, {==})), R.known_in(ds, k, e)))
    case False{}:
      O.or_right(Th.Names.has(r, k), True{}, {==})

# more names keep it closed
def closed_more(t: Bk.Term, +a: Names(), +r: Names(), +ds: Defs(), +cv: Cov(a, r, ds), +c: Closed(t, a, ds)) -> Closed(t, r, ds):
  Vt.term.bool_imp(
    ~K.P2(Names(), K.P2(Names(), Defs())),
    ~(x => Cov(K.p2.fst(Names(), K.P2(Names(), Defs()), x), K.p2.fst(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x)), K.p2.snd(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x)))),
    ~Unit, ~True{}, ~True{}, ~(_ => e => e),
    ~(x => _ => u => Cl.Term.closed(u, V.Marks.of(K.p2.fst(Names(), K.P2(Names(), Defs()), x)), H.Known(K.p2.snd(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x))))),
    ~(x => _ => u => Cl.Term.closed(u, V.Marks.of(K.p2.fst(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x))), H.Known(K.p2.snd(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x))))),
    ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}),
    ~(x => _ => k => Cl.Name.is_closed(k, V.Marks.of(K.p2.fst(Names(), K.P2(Names(), Defs()), x)), H.Known(K.p2.snd(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x))))),
    ~(x => _ => k => Cl.Name.is_closed(k, V.Marks.of(K.p2.fst(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x))), H.Known(K.p2.snd(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x))))),
    ~(_ => _ => _ => _ => _ => {==}),
    ~(+x => +w0 => _ => +k => +h0 =>
      %Equal.sym(Bool, Cl.Name.is_closed(k, V.Marks.of(K.p2.fst(Names(), K.P2(Names(), Defs()), x)), H.Known(K.p2.snd(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x)))), True{}, h0) : {Cl.Name.is_closed(k, V.Marks.of(K.p2.fst(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x))), H.Known(K.p2.snd(Names(), Defs(), K.p2.snd(Names(), K.P2(Names(), Defs()), x)))) == _ : Bool}
      +a0 = K.p2.fst(Names(), K.P2(Names(), Defs()), x)
      +rd = K.p2.snd(Names(), K.P2(Names(), Defs()), x)
      +r0 = K.p2.fst(Names(), Defs(), rd)
      +d0 = K.p2.snd(Names(), Defs(), rd)
      has_one(k, r0, d0, one_more(Y.Marks.has(k, H.Known(d0)), k, a0, r0, d0, {==}, w0, one_has(k, a0, d0, h0)))),
    t, (a, (r, ds)), cv, Unit{}, c, {==}, {==})

def AllClosed(xs: Defs(), r: Names(), +ds: Defs()) -> Data:
  {Cl.Defs.closed(xs, V.Marks.of(r), H.Known(ds)) == True{} : Bool}

def all_more(xs: Defs(), +a: Names(), +r: Names(), +ds: Defs(), +cv: Cov(a, r, ds), +c: AllClosed(xs, a, ds)) -> AllClosed(xs, r, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      +ca = V.Marks.of(a)
      +cr = V.Marks.of(r)
      +kn = H.Known(ds)
      +c2 = K.and.r(Cl.Term.closed(T, ca, kn), Bool.and(Cl.Term.closed(v, ca, kn), Cl.Defs.closed(rest, ca, kn)), c)
      K.and.i(Cl.Term.closed(T, cr, kn), Bool.and(Cl.Term.closed(v, cr, kn), Cl.Defs.closed(rest, cr, kn)),
        closed_more(T, a, r, ds, cv, K.and.l(Cl.Term.closed(T, ca, kn), Bool.and(Cl.Term.closed(v, ca, kn), Cl.Defs.closed(rest, ca, kn)), c)),
        K.and.i(Cl.Term.closed(v, cr, kn), Cl.Defs.closed(rest, cr, kn), closed_more(v, a, r, ds, cv, K.and.l(Cl.Term.closed(v, ca, kn), Cl.Defs.closed(rest, ca, kn), c2)),
          all_more(rest, a, r, ds, cv, K.and.r(Cl.Term.closed(v, ca, kn), Cl.Defs.closed(rest, ca, kn), c2))))

# The index
# ---------

def Found() -> Data:
  Maybe<&2, List<&2, List<&2, Word(8n)>>>

def Ix.refs(x: Y.Index) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match x:
    case Y.Index{refs, _}:
      refs

def Ix.n(x: Y.Index) -> Nat:
  match x:
    case Y.Index{_, n}:
      n

# the names of a def
def Ns(+T: Bk.Term, +v: Bk.Term) -> Names():
  Sn(T, Sn(v, Nil{}))

def ns_is(+T: Bk.Term, +v: Bk.Term) -> {Y.Seen.ks(Y.Term.seen(T, Y.Term.seen(v, Y.Seen{Nil{}, Nm.Trie.empty{}}))) == Ns(T, v) : Names()}:
  %Equal.sym(Y.Seen, Y.Term.seen(v, Y.Seen{Nil{}, V.Marks.of(Nil{})}), Y.Seen{Sn(v, Nil{}), V.Marks.of(Sn(v, Nil{}))}, seen_is(v, Nil{})) : {Y.Seen.ks(Y.Term.seen(T, _)) == Ns(T, v) : Names()}
  %Equal.sym(Y.Seen, Y.Term.seen(T, Y.Seen{Sn(v, Nil{}), V.Marks.of(Sn(v, Nil{}))}), Y.Seen{Ns(T, v), V.Marks.of(Ns(T, v))}, seen_is(T, Sn(v, Nil{}))) : {Y.Seen.ks(_) == Ns(T, v) : Names()}
  {==}

def Spec.if(same: Bool, js: Names(), m: Found()) -> Found():
  match same:
    case True{}:
      Some{Join(js, Y.Refs.list(m))}
    case False{}:
      m

# the names of the defs with the name k
def Spec(ds: Defs(), +k: Name()) -> Found():
  match ds:
    case Nil{}:
      None{}
    case Con{Bk.Def{+n, +T, +v, _}, rest}:
      Spec.if(Sd.Name.is_eq(n, k), Ns(T, v), Spec(rest, k))

def put_refs(x: Y.Index, +k: Name(), +js: Names()) -> {Ix.refs(Y.Index.put(k, js, x)) == Nm.Trie.set(Names(), k, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), k, Ix.refs(x))))}, Ix.refs(x)) : Nm.Trie<List<&2, List<&2, Word(8n)>>>}:
  match x:
    case Y.Index{_, _}:
      {==}

def put_n(x: Y.Index, +k: Name(), +js: Names()) -> {Ix.n(Y.Index.put(k, js, x)) == Nat.add(Len(js), 1n+Ix.n(x)) : Nat}:
  match x:
    case Y.Index{_, _}:
      {==}

def spec_put(b: Bool, +n: Name(), +k: Name(), +js: Names(), +t: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +m: Found(), +e: {Sd.Name.is_eq(n, k) == b : Bool}, +ih: {Nm.Trie.get(Names(), k, t) == m : Found()}) ->
  {Nm.Trie.get(Names(), k, Nm.Trie.set(Names(), n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t)) == Spec.if(b, js, m) : Found()}:
  match b:
    case True{}:
      %ih : {Nm.Trie.get(Names(), k, Nm.Trie.set(Names(), n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t)) == Some{Join(js, Y.Refs.list(_))} : Found()}
      %Np.name.eq(n, k, e) : {Nm.Trie.get(Names(), _, Nm.Trie.set(Names(), n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t)) == Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), _, t)))} : Found()}
      Np.get.same(Names(), n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t)
    case False{}:
      Equal.trans(Found(), Nm.Trie.get(Names(), k, Nm.Trie.set(Names(), n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t)), Nm.Trie.get(Names(), k, t), m,
        Np.get.other(Names(), k, n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t, Np.name.sym(n, k, e)), ih)

# How many looks are left
# -----------------------

def Cost(is_out: Bool, js: Names(), n: Nat) -> Nat:
  match is_out:
    case True{}:
      n
    case False{}:
      1n+Nat.add(Len(js), n)

def Left(ds: Defs(), +out: Names()) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{Bk.Def{+n, +T, +v, _}, rest}:
      Cost(Th.Names.has(out, n), Ns(T, v), Left(rest, out))

def join_len(a: Names(), +b: Names()) -> {Len(Join(a, b)) == Nat.add(Len(a), Len(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Len(Join(rest, b)), Nat.add(Len(rest), Len(b)), join_len(rest, b))

def LeP(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def cost_step(same: Bool, b: Bool, +js: Names(), +m: Found(), +u2: Nat, +u: Nat, no: {Bool.and(same, b) == False{} : Bool}, +ih: LeP(Nat.add(Len(Y.Refs.list(m)), u2), u)) -> LeP(Nat.add(Len(Y.Refs.list(Spec.if(same, js, m))), Cost(Bool.or(same, b), js, u2)), Cost(b, js, u)):
  match same b:
    case True{} True{}:
      K.ft(LeP(Nat.add(Len(Join(js, Y.Refs.list(m))), u2), u), no)
    case True{} False{}:
      +l = Y.Refs.list(m)
      %Equal.sym(Nat, Len(Join(js, l)), Nat.add(Len(js), Len(l)), join_len(js, l)) : LeP(Nat.add(_, u2), 1n+Nat.add(Len(js), u))
      %Equal.sym(Nat, Nat.add(Nat.add(Len(js), Len(l)), u2), Nat.add(Len(js), Nat.add(Len(l), u2)), K.add.assoc(Len(js), Len(l), u2)) : LeP(_, 1n+Nat.add(Len(js), u))
      K.le.succ(Nat.add(Len(js), Nat.add(Len(l), u2)), Nat.add(Len(js), u), K.le.mono(Len(js), Nat.add(Len(l), u2), u, ih))
    case False{} True{}:
      ih
    case False{} False{}:
      +l = Y.Refs.list(m)
      %Equal.sym(Nat, Nat.add(Len(l), 1n+Nat.add(Len(js), u2)), 1n+Nat.add(Len(l), Nat.add(Len(js), u2)), K.add.succ(Len(l), Nat.add(Len(js), u2))) : LeP(_, 1n+Nat.add(Len(js), u))
      %Equal.sym(Nat, Nat.add(Len(l), Nat.add(Len(js), u2)), Nat.add(Len(js), Nat.add(Len(l), u2)), K.add.swap(Len(js), Len(l), u2)) : LeP(1n+_, 1n+Nat.add(Len(js), u))
      K.le.mono(Len(js), Nat.add(Len(l), u2), u, ih)

def not_out(b: Bool, +k: Name(), +n: Name(), +out: Names(), +e: {Sd.Name.is_eq(k, n) == b : Bool}, +hno: {Th.Names.has(out, k) == False{} : Bool}) -> {Bool.and(b, Th.Names.has(out, n)) == False{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(k, n, e) : {Th.Names.has(out, _) == False{} : Bool}
      hno
    case False{}:
      {==}

def turn_if(b: Bool, +a: Name(), +c: Name(), +e: {Sd.Name.is_eq(a, c) == b : Bool}) -> {b == Sd.Name.is_eq(c, a) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(a, c, e) : {True{} == Sd.Name.is_eq(_, a) : Bool}
      Equal.sym(Bool, Sd.Name.is_eq(a, a), True{}, Np.name.refl(a))
    case False{}:
      Equal.sym(Bool, Sd.Name.is_eq(c, a), False{}, Np.name.sym(a, c, e))

def eq_turn(+a: Name(), +c: Name()) -> {Sd.Name.is_eq(a, c) == Sd.Name.is_eq(c, a) : Bool}:
  turn_if(Sd.Name.is_eq(a, c), a, c, {==})

# to put a name out frees as many looks as its defs have names
def left_step(ds: Defs(), +out: Names(), +k: Name(), +hno: {Th.Names.has(out, k) == False{} : Bool}) -> LeP(Nat.add(Len(Y.Refs.list(Spec(ds, k))), Left(ds, Con{k, out})), Left(ds, out)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      %eq_turn(k, n) : LeP(Nat.add(Len(Y.Refs.list(Spec.if(_, Ns(T, v), Spec(rest, k)))), Cost(Bool.or(Sd.Name.is_eq(k, n), Th.Names.has(out, n)), Ns(T, v), Left(rest, Con{k, out}))), Cost(Th.Names.has(out, n), Ns(T, v), Left(rest, out)))
      cost_step(Sd.Name.is_eq(k, n), Th.Names.has(out, n), Ns(T, v), Spec(rest, k), Left(rest, Con{k, out}), Left(rest, out), not_out(Sd.Name.is_eq(k, n), k, n, out, {==}, hno), left_step(rest, out, k, hno))

def look_less(+js: Names(), +more: Names(), +u2: Nat, +u: Nat, +m: Nat, +h: LeP(Nat.add(Len(js), u2), u), +g: LeP(Nat.add(Len(more), u), m)) -> LeP(Nat.add(Len(Join(js, more)), u2), m):
  %Equal.sym(Nat, Len(Join(js, more)), Nat.add(Len(js), Len(more)), join_len(js, more)) : LeP(Nat.add(_, u2), m)
  %Equal.sym(Nat, Nat.add(Nat.add(Len(js), Len(more)), u2), Nat.add(Len(js), Nat.add(Len(more), u2)), K.add.assoc(Len(js), Len(more), u2)) : LeP(_, m)
  %Equal.sym(Nat, Nat.add(Len(js), Nat.add(Len(more), u2)), Nat.add(Len(more), Nat.add(Len(js), u2)), K.add.swap(Len(more), Len(js), u2)) : LeP(_, m)
  K.le.trans(Nat.add(Len(more), Nat.add(Len(js), u2)), Nat.add(Len(more), u), m, K.le.mono(Len(more), Nat.add(Len(js), u2), u, h), g)

# Lists that are joined
# ---------------------

def join_if(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, b) == True{} : Bool}, go: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      go(h)

def join_has_l(a: Names(), +b: Names(), +k: Name(), h: Has(a, k)) -> Has(Join(a, b), k):
  match a:
    case Nil{}:
      K.ff(Has(b, k), h)
    case Con{+j, +rest}:
      join_if(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), Th.Names.has(Join(rest, b), k), h, y => join_has_l(rest, b, k, y))

def join_has_r(a: Names(), +b: Names(), +k: Name(), h: Has(b, k)) -> Has(Join(a, b), k):
  match a:
    case Nil{}:
      h
    case Con{+j, +rest}:
      O.or_right(Sd.Name.is_eq(j, k), Th.Names.has(Join(rest, b), k), join_has_r(rest, b, k, h))

# the names of xs are in js
def join_in_l(a: Names(), +b: Names(), +js: Names(), +h: O.In(Join(a, b), js)) -> O.In(a, js):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(rest, js), K.and.l(Th.Names.has(js, k), Th.Names.within(Join(rest, b), js), h), join_in_l(rest, b, js, K.and.r(Th.Names.has(js, k), Th.Names.within(Join(rest, b), js), h)))

def join_in_r(a: Names(), +b: Names(), +js: Names(), +h: O.In(Join(a, b), js)) -> O.In(b, js):
  match a:
    case Nil{}:
      h
    case Con{+k, +rest}:
      join_in_r(rest, b, js, K.and.r(Th.Names.has(js, k), Th.Names.within(Join(rest, b), js), h))

def in_join_l(xs: Names(), +a: Names(), +b: Names(), +h: O.In(xs, a)) -> O.In(xs, Join(a, b)):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(Join(a, b), k), Th.Names.within(rest, Join(a, b)), join_has_l(a, b, k, K.and.l(Th.Names.has(a, k), Th.Names.within(rest, a), h)), in_join_l(rest, a, b, K.and.r(Th.Names.has(a, k), Th.Names.within(rest, a), h)))

def in_join_r(xs: Names(), +a: Names(), +b: Names(), +h: O.In(xs, b)) -> O.In(xs, Join(a, b)):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(Join(a, b), k), Th.Names.within(rest, Join(a, b)), join_has_r(a, b, k, K.and.l(Th.Names.has(b, k), Th.Names.within(rest, b), h)), in_join_r(rest, a, b, K.and.r(Th.Names.has(b, k), Th.Names.within(rest, b), h)))

def join_in(a: Names(), +b: Names(), +js: Names(), +h: O.In(a, js), +g: O.In(b, js)) -> O.In(Join(a, b), js):
  match a:
    case Nil{}:
      g
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(Join(rest, b), js), K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), h), join_in(rest, b, js, K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), h), g))

def join_cover(a: Names(), +b: Names(), +r: Names(), +ds: Defs(), +h: Cov(a, r, ds), +g: Cov(b, r, ds)) -> Cov(Join(a, b), r, ds):
  match a:
    case Nil{}:
      g
    case Con{+k, +rest}:
      +ns = Sl.Defs.names(ds)
      K.and.i(R.Cover.one(k, r, ns), R.Cover(Join(rest, b), r, ns), K.and.l(R.Cover.one(k, r, ns), R.Cover(rest, r, ns), h), join_cover(rest, b, r, ds, K.and.r(R.Cover.one(k, r, ns), R.Cover(rest, r, ns), h), g))

def two_in(+k: Name(), +a: Names(), +b: Names(), +ns: Names(), +hk: Has(ns, k), h: {R.Cover.one(k, a, ns) == True{} : Bool}, +g: {R.Cover(a, b, ns) == True{} : Bool}) -> Has(b, k):
  R.cover_in(k, b, ns, R.cover_at(a, b, ns, k, g, R.cover_in(k, a, ns, h, hk)), hk)

def cover_two(xs: Names(), +a: Names(), +b: Names(), +ds: Defs(), +h: Cov(xs, a, ds), +g: Cov(a, b, ds)) -> Cov(xs, b, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +ns = Sl.Defs.names(ds)
      K.and.i(R.Cover.one(k, b, ns), R.Cover(rest, b, ns),
        R.cover_if(Th.Names.has(ns, k), k, b, ns, {==}, y => two_in(k, a, b, ns, y, K.and.l(R.Cover.one(k, a, ns), R.Cover(rest, a, ns), h), g)),
        cover_two(rest, a, b, ds, K.and.r(R.Cover.one(k, a, ns), R.Cover(rest, a, ns), h), g))

# The defs of one name
# --------------------

def Ks(ds: Defs()) -> Names():
  Sl.Defs.names(ds)

def is_no(m: Found()) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

def none_is(-A: Type, -js: Names(), h: {Some{js} == None{} : Found()}) -> A:
  K.ff(A, Equal.cong(Found(), Bool, m => is_no(m), Some{js}, None{}, h))

def spec_none_if(b: Bool, -js: Names(), -m: Found(), -r: Bool, h: {Spec.if(b, js, m) == None{} : Found()}, go: {m == None{} : Found()} -> {r == False{} : Bool}) -> {Bool.or(b, r) == False{} : Bool}:
  match b:
    case True{}:
      none_is({True{} == False{} : Bool}, Join(js, Y.Refs.list(m)), h)
    case False{}:
      go(h)

def spec_none(ds: Defs(), +k: Name(), h: {Spec(ds, k) == None{} : Found()}) -> {Th.Names.has(Ks(ds), k) == False{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      spec_none_if(Sd.Name.is_eq(n, k), Ns(T, v), Spec(rest, k), Th.Names.has(Ks(rest), k), h, y => spec_none(rest, k, y))

def spec_some_if(b: Bool, -js: Names(), -m: Found(), -r: Bool, -out: Names(), h: {Spec.if(b, js, m) == Some{out} : Found()}, go: {m == Some{out} : Found()} -> {r == True{} : Bool}) -> {Bool.or(b, r) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      go(h)

def spec_some(ds: Defs(), +k: Name(), -js: Names(), h: {Spec(ds, k) == Some{js} : Found()}) -> Has(Ks(ds), k):
  match ds:
    case Nil{}:
      none_is(Has(Nil{}, k), js, Equal.sym(Found(), None{}, Some{js}, h))
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      spec_some_if(Sd.Name.is_eq(n, k), Ns(T, v), Spec(rest, k), Th.Names.has(Ks(rest), k), js, h, y => spec_some(rest, k, js, y))

def list_rest(b: Bool, +js: Names(), +m: Found(), +z: Names(), h: O.In(Y.Refs.list(Spec.if(b, js, m)), z)) -> O.In(Y.Refs.list(m), z):
  match b:
    case True{}:
      join_in_r(js, Y.Refs.list(m), z, h)
    case False{}:
      h

def kept_rest(b: Bool, +d: Bk.Def, +kept: Defs(), +r: Names(), +ds: Defs(), c: AllClosed(D.Defs.keep.if(b, d, kept), r, ds)) -> AllClosed(kept, r, ds):
  match b d:
    case True{} Bk.Def{k, +T, +v, o}:
      +m = V.Marks.of(r)
      +kn = H.Known(ds)
      K.and.r(Cl.Term.closed(v, m, kn), Cl.Defs.closed(kept, m, kn), K.and.r(Cl.Term.closed(T, m, kn), Bool.and(Cl.Term.closed(v, m, kn), Cl.Defs.closed(kept, m, kn)), c))
    case False{} d:
      c

def out_one(a: Bool, b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +kept2: Defs(), +m: Found(), +z: Names(), +ds: Defs(), +c: AllClosed(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, kept), z, ds),
  +h: O.In(Y.Refs.list(Spec.if(a, Ns(T, v), m)), z), +ih: AllClosed(kept2, z, ds)) -> AllClosed(D.Defs.keep.if(Bool.or(a, b), Bk.Def{k, T, v, o}, kept2), z, ds):
  match a b:
    case True{} _:
      +mz = V.Marks.of(z)
      +kn = H.Known(ds)
      +g = join_in_l(Ns(T, v), Y.Refs.list(m), z, h)
      K.and.i(Cl.Term.closed(T, mz, kn), Bool.and(Cl.Term.closed(v, mz, kn), Cl.Defs.closed(kept2, mz, kn)), within_closed(T, z, ds, sn_within(T, Sn(v, Nil{}), z, g)),
        K.and.i(Cl.Term.closed(v, mz, kn), Cl.Defs.closed(kept2, mz, kn), within_closed(v, z, ds, sn_within(v, Nil{}, z, sn_tail(T, Sn(v, Nil{}), z, g))), ih))
    case False{} True{}:
      +mz = V.Marks.of(z)
      +kn = H.Known(ds)
      +R0 = Cl.Defs.closed(kept, mz, kn)
      +c2 = K.and.r(Cl.Term.closed(T, mz, kn), Bool.and(Cl.Term.closed(v, mz, kn), R0), c)
      K.and.i(Cl.Term.closed(T, mz, kn), Bool.and(Cl.Term.closed(v, mz, kn), Cl.Defs.closed(kept2, mz, kn)), K.and.l(Cl.Term.closed(T, mz, kn), Bool.and(Cl.Term.closed(v, mz, kn), R0), c),
        K.and.i(Cl.Term.closed(v, mz, kn), Cl.Defs.closed(kept2, mz, kn), K.and.l(Cl.Term.closed(v, mz, kn), R0, c2), ih))
    case False{} False{}:
      ih

# z has the names of the defs out, and of the ones with the name k: so it does with k out
def out_more(xs: Defs(), +out: Names(), +k: Name(), +z: Names(), +ds: Defs(), +c: AllClosed(D.Defs.keep(xs, out), z, ds), +h: O.In(Y.Refs.list(Spec(xs, k)), z)) -> AllClosed(D.Defs.keep(xs, Con{k, out}), z, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      out_one(Sd.Name.is_eq(k, n), Th.Names.has(out, n), n, T, v, o, D.Defs.keep(rest, out), D.Defs.keep(rest, Con{k, out}), Spec(rest, k), z, ds, c,
        (%eq_turn(n, k) : O.In(Y.Refs.list(Spec.if(_, Ns(T, v), Spec(rest, k))), z); h),
        out_more(rest, out, k, z, ds, kept_rest(Th.Names.has(out, n), Bk.Def{n, T, v, o}, D.Defs.keep(rest, out), z, ds, c), list_rest(Sd.Name.is_eq(n, k), Ns(T, v), Spec(rest, k), z, h)))

def ns_cover(+T: Bk.Term, +v: Bk.Term, -n: Name(), -o: Bool, +kept: Defs(), +r: Names(), +ds: Defs(), +c: AllClosed(Con{Bk.Def{n, T, v, o}, kept}, r, ds)) -> Cov(Ns(T, v), r, ds):
  +m = V.Marks.of(r)
  +kn = H.Known(ds)
  sn_cover(T, Sn(v, Nil{}), r, ds, K.and.l(Cl.Term.closed(T, m, kn), Bool.and(Cl.Term.closed(v, m, kn), Cl.Defs.closed(kept, m, kn)), c),
    sn_cover(v, Nil{}, r, ds, K.and.l(Cl.Term.closed(v, m, kn), Cl.Defs.closed(kept, m, kn), K.and.r(Cl.Term.closed(T, m, kn), Bool.and(Cl.Term.closed(v, m, kn), Cl.Defs.closed(kept, m, kn)), c)), {==}))

def def_cover(b: Bool, +n: Name(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +m: Found(), +r: Names(), +ds: Defs(), +e: {Sd.Name.is_eq(n, k) == b : Bool}, +hk: Has(r, k), +c: AllClosed(D.Defs.keep.if(Th.Names.has(r, n), Bk.Def{n, T, v, o}, kept), r, ds),
  ih: Cov(Y.Refs.list(m), r, ds)) -> Cov(Y.Refs.list(Spec.if(b, Ns(T, v), m)), r, ds):
  match b:
    case True{}:
      join_cover(Ns(T, v), Y.Refs.list(m), r, ds, ns_cover(T, v, n, o, kept, r, ds,
        (%Equal.trans(Bool, Th.Names.has(r, n), Th.Names.has(r, k), True{}, Equal.cong(Name(), Bool, j => Th.Names.has(r, j), n, k, Np.name.eq(n, k, e)), hk) : AllClosed(D.Defs.keep.if(_, Bk.Def{n, T, v, o}, kept), r, ds); c)), ih)
    case False{}:
      ih

# the defs of k are in the closed part r, so r has their names
def spec_cover(xs: Defs(), +k: Name(), +r: Names(), +ds: Defs(), +hk: Has(r, k), +c: AllClosed(D.Defs.keep(xs, r), r, ds)) -> Cov(Y.Refs.list(Spec(xs, k)), r, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      def_cover(Sd.Name.is_eq(n, k), n, k, T, v, o, D.Defs.keep(rest, r), Spec(rest, k), r, ds, {==}, hk, c,
        spec_cover(rest, k, r, ds, hk, kept_rest(Th.Names.has(r, n), Bk.Def{n, T, v, o}, D.Defs.keep(rest, r), r, ds, c)))

# Lists with the same names keep the same defs
# --------------------------------------------

def same_if(p: Bool, q: Bool, pq: {p == True{} : Bool} -> {q == True{} : Bool}, qp: {q == True{} : Bool} -> {p == True{} : Bool}) -> {p == q : Bool}:
  match p q:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Equal.sym(Bool, False{}, True{}, pq({==}))
    case False{} True{}:
      qp({==})

def keep_same(xs: Defs(), +a: Names(), +b: Names(), +h: O.In(a, b), +g: O.In(b, a)) -> {D.Defs.keep(xs, a) == D.Defs.keep(xs, b) : Defs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      Ck.keep_if(Th.Names.has(a, n), Th.Names.has(b, n), Bk.Def{n, T, v, o}, D.Defs.keep(rest, a), D.Defs.keep(rest, b), same_if(Th.Names.has(a, n), Th.Names.has(b, n), y => O.has_in(a, b, n, h, y), y => O.has_in(b, a, n, g, y)), keep_same(rest, a, b, h, g))

def in_two(a: Names(), +b: Names(), +c: Names(), +h: O.In(a, b), +g: O.In(b, c)) -> O.In(a, c):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(c, k), Th.Names.within(rest, c), O.has_in(b, c, k, g, K.and.l(Th.Names.has(b, k), Th.Names.within(rest, b), h)), in_two(rest, b, c, K.and.r(Th.Names.has(b, k), Th.Names.within(rest, b), h), g))
