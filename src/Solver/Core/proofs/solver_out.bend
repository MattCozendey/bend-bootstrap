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
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./term_refs.bend as Tr
import ./ctx.bend as Ctx

# The names in a part that no def of the book has
# ===============================================
#
# With them, the names of a closed part hold all that its defs name; and they add no def to it.

def Defs() -> Data:
  List<&2, Bk.Def>

def In(ks: Ctx.Names(), js: Ctx.Names()) -> Data:
  {Th.Names.within(ks, js) == True{} : Bool}

def Out.if(known: Bool, k: Ctx.Name(), rest: Ctx.Names()) -> Ctx.Names():
  match known:
    case True{}:
      rest
    case False{}:
      Con{k, rest}

# rest, and before it the names in the term that are not in names
def Term.out(t: Bk.Term, +names: Nm.Trie<Bool>, rest: Ctx.Names()) -> Ctx.Names():
  match t:
    case Bk.Term.Ref{+k}:
      Out.if(Y.Marks.has(k, names), k, rest)
    case Bk.Term.Ann{+x0, +T0}:
      Term.out(x0, names, Term.out(T0, names, rest))
    case Bk.Term.Let{_, +x0, +f0}:
      Term.out(x0, names, Term.out(f0, names, rest))
    case Bk.Term.Typ{+q0}:
      Term.out(q0, names, rest)
    case Bk.Term.Min{+a0, +b0}:
      Term.out(a0, names, Term.out(b0, names, rest))
    case Bk.Term.All{_, +A0, +B0}:
      Term.out(A0, names, Term.out(B0, names, rest))
    case Bk.Term.Lam{_, +f0}:
      Term.out(f0, names, rest)
    case Bk.Term.App{_, +f0, +x0}:
      Term.out(f0, names, Term.out(x0, names, rest))
    case Bk.Term.Sig{_, +A0, +B0}:
      Term.out(A0, names, Term.out(B0, names, rest))
    case Bk.Term.Tup{_, +a0, +b0}:
      Term.out(a0, names, Term.out(b0, names, rest))
    case Bk.Term.Prj{+h0}:
      Term.out(h0, names, rest)
    case Bk.Term.Mat{_, +h0, +m0}:
      Term.out(h0, names, Term.out(m0, names, rest))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      Term.out(a0, names, Term.out(b0, names, Term.out(T0, names, rest)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      Term.out(e0, names, Term.out(P0, names, Term.out(f0, names, rest)))
    case _:
      rest

def Defs.out(ds: Defs(), +names: Nm.Trie<Bool>, rest: Ctx.Names()) -> Ctx.Names():
  match ds:
    case Nil{}:
      rest
    case Con{Bk.Def{_, T, v, _}, more}:
      Term.out(T, names, Term.out(v, names, Defs.out(more, names, rest)))

# Lists that hold lists
# ---------------------

def if_tail(known: Bool, +k: Ctx.Name(), +rest: Ctx.Names(), +js: Ctx.Names(), h: In(Out.if(known, k, rest), js)) -> In(rest, js):
  match known:
    case True{}:
      h
    case False{}:
      K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), h)

def out_step(+names: Nm.Trie<Bool>, +k: Ctx.Name(), +rest: Ctx.Names()) -> Ctx.Names():
  Out.if(Y.Marks.has(k, names), k, rest)

def out_eq(+names: Nm.Trie<Bool>, t: Bk.Term, +rest: Ctx.Names()) -> {Term.out(t, names, rest) == Tr.rfold(~Nm.Trie<Bool>, ~Ctx.Names(), ~out_step, names, Tr.rtree(t), rest) : Ctx.Names()}:
  Tr.fold_eq(~Nm.Trie<Bool>, ~Ctx.Names(), ~out_step, ~(ns => t0 => r => Term.out(t0, ns, r)), ~(_ => {==}), names, t, rest)

def tail_go(x: Tr.RTree, +names: Nm.Trie<Bool>, +rest: Ctx.Names(), +js: Ctx.Names(), h: In(Tr.rfold(~Nm.Trie<Bool>, ~Ctx.Names(), ~out_step, names, x, rest), js)) -> In(rest, js):
  Tr.rfold_back(~Nm.Trie<Bool>, ~Ctx.Names(), ~Ctx.Names(), ~out_step, ~(_ => js0 => r => In(r, js0)),
    ~(ns => js0 => k => r => y => if_tail(Y.Marks.has(k, ns), k, r, js0, y)), names, js, x, rest, h)

def tail(t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Ctx.Names(), +js: Ctx.Names(), h: In(Term.out(t, names, rest), js)) -> In(rest, js):
  Tr.with_term(t, u => In(Term.out(u, names, rest), js) -> In(rest, js), +u => h0 =>
    tail_go(Tr.rtree(u), names, rest, js, (%out_eq(names, u, rest) : In(_, js); h0)))(h)

def defs_tail(ds: Defs(), +names: Nm.Trie<Bool>, +rest: Ctx.Names(), +js: Ctx.Names(), h: In(Defs.out(ds, names, rest), js)) -> In(rest, js):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      defs_tail(more, names, rest, js, tail(v, names, Defs.out(more, names, rest), js, tail(T, names, Term.out(v, names, Defs.out(more, names, rest)), js, h)))

def or_right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def has_in_if(b: Bool, -more: Ctx.Names(), +js: Ctx.Names(), +j: Ctx.Name(), +k: Ctx.Name(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, hj: {Th.Names.has(js, j) == True{} : Bool}, e: {Bool.or(b, Th.Names.has(more, k)) == True{} : Bool},
  go: {Th.Names.has(more, k) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, eb) : {Th.Names.has(js, _) == True{} : Bool}
      hj
    case False{}:
      go(e)

def has_in(ks: Ctx.Names(), +js: Ctx.Names(), +k: Ctx.Name(), +h: In(ks, js), e: {Th.Names.has(ks, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, e)
    case Con{+j, +more}:
      has_in_if(Sd.Name.is_eq(j, k), more, js, j, k, {==}, K.and.l(Th.Names.has(js, j), Th.Names.within(more, js), h), e, y => has_in(more, js, k, K.and.r(Th.Names.has(js, j), Th.Names.within(more, js), h), y))

# one more name in the list that holds the other one
def in_more(ks: Ctx.Names(), +js: Ctx.Names(), +j: Ctx.Name(), +h: In(ks, js)) -> In(ks, Con{j, js}):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +more}:
      K.and.i(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(js, k)), Th.Names.within(more, Con{j, js}),
        or_right(Sd.Name.is_eq(j, k), Th.Names.has(js, k), K.and.l(Th.Names.has(js, k), Th.Names.within(more, js), h)), in_more(more, js, j, K.and.r(Th.Names.has(js, k), Th.Names.within(more, js), h)))

def in_self(ks: Ctx.Names()) -> In(ks, ks):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +more}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.and(Bool.or(_, Th.Names.has(more, k)), Th.Names.within(more, Con{k, more})) == True{} : Bool}
      in_more(more, more, k, in_self(more))

# A closed term
# -------------

def ref_if(a: Bool, b: Bool, +k: Ctx.Name(), +ks: Ctx.Names(), +rest: Ctx.Names(), +js: Ctx.Names(), +hk: In(ks, js), ea: {Th.Names.has(ks, k) == a : Bool}, c: {Bool.or(a, Bool.not(b)) == True{} : Bool}, h: In(Out.if(b, k, rest), js)) -> {Th.Names.has(js, k) == True{} : Bool}:
  match a b:
    case True{} _:
      has_in(ks, js, k, hk, ea)
    case False{} True{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, c)
    case False{} False{}:
      K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), h)

def within_go(x: Tr.RTree, +ks: Ctx.Names(), +names: Nm.Trie<Bool>, +rest: Ctx.Names(), +js: Ctx.Names(), +hk: In(ks, js),
  +c: {Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(ks), names), x) == True{} : Bool},
  +h: In(Tr.rfold(~Nm.Trie<Bool>, ~Ctx.Names(), ~out_step, names, x, rest), js)) ->
  {Tr.rand(~Ctx.Names(), ~False{}, ~(js0 => k => Th.Names.has(js0, k)), js, x) == True{} : Bool}:
  match x:
    case Tr.RTree.nil{}:
      {==}
    case Tr.RTree.ref{+k}:
      ref_if(Th.Names.has(ks, k), Y.Marks.has(k, names), k, ks, rest, js, hk, {==}, (%Ck.marks(ks, k) : {Bool.or(_, Bool.not(Y.Marks.has(k, names))) == True{} : Bool}; c), h)
    case Tr.RTree.two{+a, +b}:
      +rb = Tr.rfold(~Nm.Trie<Bool>, ~Ctx.Names(), ~out_step, names, b, rest)
      K.and.i(Tr.rand(~Ctx.Names(), ~False{}, ~(js0 => k => Th.Names.has(js0, k)), js, a), Tr.rand(~Ctx.Names(), ~False{}, ~(js0 => k => Th.Names.has(js0, k)), js, b),
        within_go(a, ks, names, rb, js, hk, K.and.l(Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(ks), names), a), Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(ks), names), b), c), h),
        within_go(b, ks, names, rest, js, hk, K.and.r(Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(ks), names), a), Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(ks), names), b), c), tail_go(a, names, rb, js, h)))
    case Tr.RTree.tri{+a, +b, +c0}:
      +rc = Tr.rfold(~Nm.Trie<Bool>, ~Ctx.Names(), ~out_step, names, c0, rest)
      +rb = Tr.rfold(~Nm.Trie<Bool>, ~Ctx.Names(), ~out_step, names, b, rc)
      +hb = tail_go(a, names, rb, js, h)
      +ca = Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(ks), names), a)
      +cb = Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(ks), names), b)
      +cc = Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(ks), names), c0)
      +cbc = K.and.r(ca, Bool.and(cb, cc), c)
      +wa = Tr.rand(~Ctx.Names(), ~False{}, ~(js0 => k => Th.Names.has(js0, k)), js, a)
      +wb = Tr.rand(~Ctx.Names(), ~False{}, ~(js0 => k => Th.Names.has(js0, k)), js, b)
      +wc = Tr.rand(~Ctx.Names(), ~False{}, ~(js0 => k => Th.Names.has(js0, k)), js, c0)
      K.and.i(Bool.and(wa, wb), wc, K.and.i(wa, wb,
        within_go(a, ks, names, rb, js, hk, K.and.l(ca, Bool.and(cb, cc), c), h),
        within_go(b, ks, names, rc, js, hk, K.and.l(cb, cc, cbc), hb)),
        within_go(c0, ks, names, rest, js, hk, K.and.r(cb, cc, cbc), tail_go(b, names, rc, js, hb)))

def within(t: Bk.Term, +ks: Ctx.Names(), +names: Nm.Trie<Bool>, +rest: Ctx.Names(), +js: Ctx.Names(), +hk: In(ks, js), +c: {Cl.Term.closed(t, V.Marks.of(ks), names) == True{} : Bool}, +h: In(Term.out(t, names, rest), js)) -> {Sl.Term.within(t, js) == True{} : Bool}:
  Tr.with_term(t, u => @+c0: {Cl.Term.closed(u, V.Marks.of(ks), names) == True{} : Bool} -> @+h0: In(Term.out(u, names, rest), js) -> {Sl.Term.within(u, js) == True{} : Bool}, +u => +c0 => +h0 =>
    (%Equal.sym(Bool, Sl.Term.within(u, js), Tr.rand(~Ctx.Names(), ~False{}, ~(js0 => k => Th.Names.has(js0, k)), js, Tr.rtree(u)), Tr.within_eq(js, u)) : {_ == True{} : Bool}
      within_go(Tr.rtree(u), ks, names, rest, js, hk, (%Tr.closed_eq(V.Marks.of(ks), names, u) : {_ == True{} : Bool}; c0), (%out_eq(names, u, rest) : In(_, js); h0))))(c, h)

def defs_within(ds: Defs(), +ks: Ctx.Names(), +names: Nm.Trie<Bool>, +rest: Ctx.Names(), +js: Ctx.Names(), +hk: In(ks, js), +c: {Cl.Defs.closed(ds, V.Marks.of(ks), names) == True{} : Bool}, +h: In(Defs.out(ds, names, rest), js)) -> {Sl.Defs.within(ds, js) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      K.and.i(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Sl.Defs.within(more, js),
        K.and.i(Sl.Term.within(T, js), Sl.Term.within(v, js),
          within(T, ks, names, Term.out(v, names, Defs.out(more, names, rest)), js, hk, K.and.l(Cl.Term.closed(T, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(v, V.Marks.of(ks), names), Cl.Defs.closed(more, V.Marks.of(ks), names)), c), h),
          within(v, ks, names, Defs.out(more, names, rest), js, hk, K.and.l(Cl.Term.closed(v, V.Marks.of(ks), names), Cl.Defs.closed(more, V.Marks.of(ks), names), K.and.r(Cl.Term.closed(T, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(v, V.Marks.of(ks), names), Cl.Defs.closed(more, V.Marks.of(ks), names)), c)), tail(T, names, Term.out(v, names, Defs.out(more, names, rest)), js, h))),
        defs_within(more, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(v, V.Marks.of(ks), names), Cl.Defs.closed(more, V.Marks.of(ks), names), K.and.r(Cl.Term.closed(T, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(v, V.Marks.of(ks), names), Cl.Defs.closed(more, V.Marks.of(ks), names)), c)),
          tail(v, names, Defs.out(more, names, rest), js, tail(T, names, Term.out(v, names, Defs.out(more, names, rest)), js, h))))

# They add no def
# ---------------

def apart_if(b: Bool, +k: Ctx.Name(), +n: Ctx.Name(), +names: Nm.Trie<Bool>, +e: {Sd.Name.is_eq(k, n) == b : Bool}, hn: {Y.Marks.has(n, names) == True{} : Bool}, hk: {Y.Marks.has(k, names) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Y.Marks.has(k, names), False{}, (%Equal.sym(Ctx.Name(), k, n, Np.name.eq(k, n, e)) : {True{} == Y.Marks.has(_, names) : Bool}; Equal.sym(Bool, Y.Marks.has(n, names), True{}, hn)), hk)
    case False{}:
      {==}

def ref_same(b: Bool, +k: Ctx.Name(), +n: Ctx.Name(), +names: Nm.Trie<Bool>, +rest: Ctx.Names(), hn: {Y.Marks.has(n, names) == True{} : Bool}, eb: {Y.Marks.has(k, names) == b : Bool}) -> {Th.Names.has(Out.if(b, k, rest), n) == Th.Names.has(rest, n) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, n), False{}, apart_if(Sd.Name.is_eq(k, n), k, n, names, {==}, hn, eb)) : {Bool.or(_, Th.Names.has(rest, n)) == Th.Names.has(rest, n) : Bool}
      {==}

# a name that is in names is in the list only when it was there before
def same(t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Ctx.Names(), +n: Ctx.Name(), +hn: {Y.Marks.has(n, names) == True{} : Bool}) -> {Th.Names.has(Term.out(t, names, rest), n) == Th.Names.has(rest, n) : Bool}:
  Tr.with_term(t, u => {Th.Names.has(Term.out(u, names, rest), n) == Th.Names.has(rest, n) : Bool}, +u =>
    (%Equal.sym(Ctx.Names(), Term.out(u, names, rest), Tr.rfold(~Nm.Trie<Bool>, ~Ctx.Names(), ~out_step, names, Tr.rtree(u), rest), out_eq(names, u, rest)) : {Th.Names.has(_, n) == Th.Names.has(rest, n) : Bool}
      Tr.rfold_obs(~Nm.Trie<Bool>, ~Ctx.Name(), ~Ctx.Names(), ~Bool, ~(ns => n0 => {Y.Marks.has(n0, ns) == True{} : Bool}), ~out_step, ~(n0 => r => Th.Names.has(r, n0)),
        ~(ns => n0 => w => k => r => ref_same(Y.Marks.has(k, ns), k, n0, ns, r, w, {==})), names, n, hn, Tr.rtree(u), rest)))

def defs_same(ds: Defs(), +names: Nm.Trie<Bool>, +rest: Ctx.Names(), +n: Ctx.Name(), +hn: {Y.Marks.has(n, names) == True{} : Bool}) -> {Th.Names.has(Defs.out(ds, names, rest), n) == Th.Names.has(rest, n) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      Equal.trans(Bool, Th.Names.has(Term.out(T, names, Term.out(v, names, Defs.out(more, names, rest))), n), Th.Names.has(Term.out(v, names, Defs.out(more, names, rest)), n), Th.Names.has(rest, n),
        same(T, names, Term.out(v, names, Defs.out(more, names, rest)), n, hn),
        Equal.trans(Bool, Th.Names.has(Term.out(v, names, Defs.out(more, names, rest)), n), Th.Names.has(Defs.out(more, names, rest), n), Th.Names.has(rest, n),
          same(v, names, Defs.out(more, names, rest), n, hn), defs_same(more, names, rest, n, hn)))

# each def has a name of names
def Marked(ds: Defs(), +names: Nm.Trie<Bool>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, more}:
      Sp.And<{Y.Marks.has(k, names) == True{} : Bool}, Marked(more, names)>

# the part of bs is the same with the names in ds that are not in names
def keep_same(bs: Defs(), +ds: Defs(), +names: Nm.Trie<Bool>, +ks: Ctx.Names(), h: Marked(bs, names)) -> {D.Defs.keep(bs, Defs.out(ds, names, ks)) == D.Defs.keep(bs, ks) : Defs()}:
  match bs h:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, T, v, o}, +more} Sp.And{+a, b}:
      Ck.keep_if(Th.Names.has(Defs.out(ds, names, ks), k), Th.Names.has(ks, k), Bk.Def{k, T, v, o}, D.Defs.keep(more, Defs.out(ds, names, ks)), D.Defs.keep(more, ks), defs_same(ds, names, ks, k, a), keep_same(more, ds, names, ks, b))
