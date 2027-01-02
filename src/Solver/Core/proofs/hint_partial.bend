import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Theory/proofs/weak_good.bend as Wg
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../turns.bend as T
import ./heads_typed.bend as Hd
import ./hint_ask.bend as Ak
import ./hint_goals.bend as Gs
import ./hint_part.bend as Pr
import ./hint_shape.bend as Sa
import ./hint_split.bend as Hs
import ./hint_type.bend as Ty
import ./solver_bodies.bend as Bo
import ./solver_failed.bend as Fd
import ./solver_fill.bend as Fi
import ./solver_flat.bend as Fl
import ./solver_goals.bend as Go
import ./solver_checks.bend as Sc
import ./solver_part.bend as Pt
import ./solver_plain.bend as Pl
import ./solver_trial.bend as Tr
import ./solver_verdict.bend as Vd
import ./solver_work.bend as W
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo1
import ../../../Shared/proofs/arith.bend as A1
import ./small.bend as Sma
import ./small_law.bend as Sma2
import ./terms.bend as Te

# A best result is a partial result
# =================================
#
# The core accepted all that the question rests on but the goals. So the question holds in each world that fills the
# goals.

def Has(ks: Fi.Names(), k: Fi.Name()) -> Data:
  K.Yes(Th.Names.has(ks, k))

def Not(ks: Fi.Names(), k: Fi.Name()) -> Data:
  K.No(Th.Names.has(ks, k))

def Next(+ds: Fi.Defs(), +open: Fi.Names(), +all: Fi.Choices(), +new: Fi.News()) -> D.Instance:
  V.Instance.with(D.Instance{ds, open}, all, new)

# The proofs of the heads, once for each name
# -------------------------------------------

def Rep(js: Fi.Names(), +hs: Fi.Names()) -> Fi.Names():
  match js:
    case Nil{}:
      js
    case Con{_, rest}:
      Pl.Join(hs, Rep(rest, hs))

def rep_in(js: Fi.Names(), +hs: Fi.Names(), +to: Fi.Names(), +h: Pl.In(hs, to)) -> Pl.In(Rep(js, hs), to):
  match js:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Tr.join_in(hs, Rep(rest, hs), to, h, rep_in(rest, hs, to, h))

def split(hs: Fi.Names(), -ds: Fi.Defs(), +b: Fi.Names(), p: Sl.Goals.Proven(ds, Pl.Join(hs, b))) -> Sigma<Sl.Goals.Proven(ds, hs), _ => Sl.Goals.Proven(ds, b)>:
  match hs p:
    case Nil{} p:
      Tuple{Unit{}, p}
    case Con{+k, +rest} Tuple{one, more}:
      {\{Tuple: p2 => q => Tuple{Tuple{one, p2}, q}; \{}} : @x2: Sigma<Sl.Goals.Proven(ds, rest), _2 => Sl.Goals.Proven(ds, b)> -> Sigma<Sl.Goals.Proven(ds, Con{k, rest}), _2 => Sl.Goals.Proven(ds, b)>}(split(rest, ds, b, more))

def each(js: Fi.Names(), +N: Fi.Defs(), +c: Fi.Names(), +S: Fi.Defs(), +hs: Fi.Names(), +hd: Hd.Heads(S, D.Defs.keep(N, c)), +fs: Pr.Facts(S, hs, 0n, S), +hc: Pl.In(js, c), +hn: Pl.In(js, Sl.Defs.names(N)), p: Sl.Goals.Proven(N, Rep(js, hs))) -> Sl.Goals.Proven(N, js):
  match js:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      +t1 = Sl.Defs.names(N)
      {\{Tuple: p2 => more2 => Tuple{Pr.proven(N, c, S, hs, hd, fs, k, K.and.l(Th.Names.has(c, k), Th.Names.within(rest, c), hc), K.and.l(Th.Names.has(t1, k), Th.Names.within(rest, t1), hn), p2), each(rest, N, c, S, hs, hd, fs, K.and.r(Th.Names.has(c, k), Th.Names.within(rest, c), hc), K.and.r(Th.Names.has(t1, k), Th.Names.within(rest, t1), hn), more2)}; \{}} : @x2: Sigma<Sl.Goals.Proven(N, hs), _ => Sl.Goals.Proven(N, Rep(rest, hs))> -> Sl.Goals.Proven(N, Con{k, rest})}(split(hs, N, Rep(rest, hs), p))

def Part(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +plain: Bool) -> Fi.Defs():
  Tr.Tb(i, Vd.G(i), x0, all, new, ks, plain)

def Tops(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names()) -> Fi.Names():
  Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks))

def raw_facts(+S: Fi.Defs(), +hs: Fi.Names(), -t: T.Trial, -plain: Bool, +eb: {Sp.Trial.book(t, plain) == S : Fi.Defs()}, eh: {Sp.Trial.heads(t) == hs : Fi.Names()}, w: Sp.Whole<t, plain>) -> Pr.Facts(S, hs, 0n, S):
  match w:
    case Sp.Whole{+old, h, fs}:
      Hs.facts(S, S, Sl.Defs.names(S), hs, old, 0n, Pb.within_self(Sl.Defs.names(S)), (%eb : Sp.KnownsIn(_, old, 0n, _); h), (%eh : Sp.Founds.in(S, V.Names.left(V.Names.left(Sl.Defs.names(S), _), old), 0n, S); %eb : Sp.Founds.in(_, V.Names.left(V.Names.left(Sl.Defs.names(_), Sp.Trial.heads(t)), old), 0n, _); fs))

# in each world of the partial result, the part is this one
def part_heads(+ds: Fi.Defs(), +open: Fi.Names(), +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +plain: Bool, +w: Fi.World()) ->
  Hd.Heads(Part(D.Instance{ds, open}, x0, all, new, ks, plain), D.Defs.keep(D.Instance.fill(Next(ds, open, all, new), w), Tr.Cs(x0, all, new, ks))):
  +left = V.Names.left(open, Sh.Choices.names(all))
  Hs.heads(ds, open, V.World.given(open, ds), all, new, Pl.Join(left, Sh.News.names(new)), Tr.Cs(x0, all, new, ks), w, plain, Pl.in_l(left, Sh.News.names(new)), Pl.in_r(left, Sh.News.names(new)))

# The question
# ------------

def in_part(js: Fi.Names(), +i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +b: Tr.Base<i, Vd.G(i), x0, all, new>, +hj: Pl.In(js, ks), +hd: Pl.In(js, Sl.Defs.names(Tr.Dw(i, Vd.G(i), all, new)))) -> Pl.In(js, Tr.Cs(x0, all, new, ks)):
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +t1 = Sl.Defs.names(Tr.Dw(i, Vd.G(i), all, new))
      K.and.i(Th.Names.has(Tr.Cs(x0, all, new, ks), k), Th.Names.within(rest, Tr.Cs(x0, all, new, ks)),
        Pt.asked(Tr.X1(x0, all, new), Tr.Dw(i, Vd.G(i), all, new), Tr.Shelf.now(i, Vd.G(i), x0, all, new, b), Tr.Asked(ks, new), k, Pl.join_l(ks, Sh.News.names(new), k, K.and.l(Th.Names.has(ks, k), Th.Names.within(rest, ks), hj)), K.and.l(Th.Names.has(t1, k), Th.Names.within(rest, t1), hd)),
        in_part(rest, i, x0, all, new, ks, b, K.and.r(Th.Names.has(ks, k), Th.Names.within(rest, ks), hj), K.and.r(Th.Names.has(t1, k), Th.Names.within(rest, t1), hd)))

def fill_nil(ds: Fi.Defs(), +open: Fi.Names()) -> {D.Defs.fill(ds, open, Nil{}) == ds : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest}:
      %Equal.sym(Bk.Term, D.World.body(open, Nil{}, k, v), v, {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @open2: Fi.Names() -> {D.World.body(open2, Nil{}, k, v) == v : Bk.Term}}(open)) : {Con{Bk.Def{k, Q, _, o}, D.Defs.fill(rest, open, Nil{})} == ds : Fi.Defs()}
      Equal.cong(Fi.Defs(), Fi.Defs(), x => Con{Bk.Def{k, Q, v, o}, x}, D.Defs.fill(rest, open, Nil{}), rest, fill_nil(rest, open))
def Is.some(m: Maybe<Bk.Def>) -> Data:
  match m:
    case None{}:
      Empty
    case Some{_}:
      Unit

def some(ds: Fi.Defs(), +k: Fi.Name(), +h: Has(Sl.Defs.names(ds), k)) -> Is.some(Ev.Book.get(ds, k)):
  match ds:
    case Nil{}:
      K.ff(Is.some(None{}), h)
    case Con{Bk.Def{+n, +Q, +v, +o}, +rest}:
      By.bool(Sd.Name.is_eq(n, k), b => @go: (K.No(b) -> Is.some(Ev.Book.get(rest, k))) -> Is.some(Ev.Book.get.if(b, Bk.Def{n, Q, v, o}, Ev.Book.get(rest, k))), go => Unit{}, go => go({==}))(e => some(rest, k, Bo1.or.not(Sd.Name.is_eq(n, k), Te.has.names(rest, k), h, e)))

# what a goal is: a hole of the book, or a def with a type that the kernel accepts
def GoalIs(+own: Fi.Names(), +ns: Fi.Defs(), +k: Fi.Name(), m: Maybe<Bk.Def>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{d}:
      Either<Has(own, k), Sl.Is.type(ns, Sl.Goal.type(d))>

def kind_new(+own: Fi.Names(), +ns: Fi.Defs(), -k: Fi.Name(), +c: Fi.Names(), +S: Fi.Defs(), +n: Fi.Name(), m: Maybe<Bk.Def>, +hn: Not(Sl.Defs.names(ns), n), +hd: Hd.Heads(S, D.Defs.keep(ns, c)), h: Ty.Said(S, n, m)) -> GoalIs(own, ns, k, m):
  match m:
    case None{}:
      Unit{}
    case Some{Bk.Def{_, +Q, _, _}}:
      +t4: Bk.Def = Bk.Def{n, Th.Term.T1(), Q, False{}}
      -t2 = D.Defs.keep(ns, Ty.More(c, n))
      +t1 = D.Defs.keep(ns, c)
      Inr{(+d = T.Goal.type(n, Q); -t5 = D.Defs.keep(Ty.Behind(ns, d), Ty.More(c, n)); +e : {t5 == Ty.Behind(t1, d) : Fi.Defs()} = {(+d2 = {t4 : Bk.Def}; -t3 = D.Defs.keep(Con{d2, Nil{}}, Ty.More(c, n)); %Equal.sym(Fi.Defs(), D.Defs.keep(Ty.Behind(ns, d2), Ty.More(c, n)), List.append(&2, Bk.Def, t2, t3), Fl.keep_app(ns, Con{d2, Nil{}}, Ty.More(c, n))) : {_ == Ty.Behind(t1, d2) : Fi.Defs()}; %Equal.sym(Fi.Defs(), t2, t1, Ty.keep_more(ns, c, n, hn)) : {List.append(&2, Bk.Def, _, t3) == Ty.Behind(t1, d2) : Fi.Defs()}; Equal.cong(Fi.Defs(), Fi.Defs(), x => List.append(&2, Bk.Def, t1, x), t3, Con{d2, Nil{}}, By.bool(Th.Names.has(Ty.More(c, n), n), b => @h2: K.Yes(b) -> {D.Defs.keep.if(b, d2, Nil{}) == Con{d2, Nil{}} : Fi.Defs()}, h2 => {==}, h2 => K.ff({Nil{} == Con{d2, Nil{}} : Fi.Defs()}, h2))(Ty.has_self(n, c)))) : {D.Defs.keep(Ty.Behind(ns, t4), Ty.More(c, n)) == Ty.Behind(t1, t4) : Fi.Defs()}}; Tuple{n, Tuple{hn, Sma.small_good(Ty.Behind(S, d), Ty.Len(S), h, Ty.Behind(ns, d), Ty.Len(ns), Sma2.Small{Ty.More(c, n), (%Equal.sym(Fi.Defs(), t5, Ty.Behind(t1, d), e) : Hd.Heads(Ty.Behind(S, d), _); Ty.heads_behind(S, t1, d, hd)), Ty.kept_last(ns, Ty.More(c, n), n, Th.Term.T1(), Q, False{}, Ty.has_self(n, c)), (%Equal.sym(Nat, Pb.rank(Ty.Behind(ns, d), Ty.Len(ns), Ty.More(c, n)), Ty.Len(t2), Ty.rank_last(ns, Ty.More(c, n), d)) : {Ty.Len(S) == _ : Nat}; %Equal.sym(Fi.Defs(), t2, t1, Ty.keep_more(ns, c, n, hn)) : {Ty.Len(S) == Ty.Len(_) : Nat}; Ty.heads_length(S, t1, hd))})}})}

def one_goal(m: Maybe<Bk.Def>, +own: Fi.Names(), +ns: Fi.Defs(), +k: Fi.Name(), +rest: Fi.Names(), em: {Ev.Book.get(ns, k) == m : Maybe<Bk.Def>}, hm: Is.some(m), x: GoalIs(own, ns, k, m), more: Sl.Goals.Are(own, ns, rest)) -> Sl.Goals.Are(own, ns, Con{k, rest}):
  match m:
    case None{}:
      Empty.absurd(Sl.Goals.Are(own, ns, Con{k, rest}), hm)
    case Some{+d}:
      Tuple{d, Tuple{em, Tuple{x, more}}}

def goals_are(gs: Fi.Names(), +ds: Fi.Defs(), +open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News(), +c: Fi.Names(), +S: Fi.Defs(), +n: Fi.Name(), +hg: Pl.In(gs, Pl.Join(V.Names.left(open, Sh.Choices.names(cs)), Sh.News.names(new))),
  +hw: Pl.In(open, Sl.Defs.names(ds)), +hp: Pl.In(Sh.News.places(new), Sl.Defs.names(ds)), +ha: Pl.Apart(Sh.News.names(new), Sl.Defs.names(ds)), +hn: Not(Sl.Defs.names(Sh.Defs.with(ds, cs, new)), n), +hd: Hd.Heads(S, D.Defs.keep(Sh.Defs.with(ds, cs, new), c)), +ty: Sp.Goals.Typed(S, n, new)) -> Sl.Goals.Are(Sl.Defs.names(ds), Sh.Defs.with(ds, cs, new), gs):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      +t3 = Sh.News.names(new)
      +t2 = Sl.Defs.names(ds)
      +t1 = Sh.Defs.with(ds, cs, new)
      +to = Pl.Join(V.Names.left(open, Sh.Choices.names(cs)), t3)
      +t4 = K.and.r(Th.Names.has(to, k), Th.Names.within(rest, to), hg)
      By.bool.of(Th.Names.has(t3, k), b => Sl.Goals.Are(t2, t1, Con{k, rest}), +eb => one_goal(Ev.Book.get(t1, k), t2, t1, k, rest, {==}, some(t1, k, {\{Sa.Place: j => hj => hk => Sa.there(ds, cs, new, j, k, hj, hk); \{}} : @x2: Sa.Place<new, t2, k> -> Sa.Has(Sl.Defs.names(t1), k)}(Sa.place(new, t2, k, hp, eb))), kind_new(t2, t1, k, c, S, n, Ev.Book.get(t1, k), hn, hd, Ty.new_said(ds, cs, new, S, n, k, Sc.apart_no(t3, t2, k, ha, eb), ty)), goals_are(rest, ds, open, cs, new, c, S, n, t4, hw, hp, ha, hn, hd, ty)), eb => (+h = {(+left = V.Names.left(open, Sh.Choices.names(cs)); Wg.has_in(left, t2, k, Pl.in_two(left, open, t2, Tr.left_in(open, Sh.Choices.names(cs)), hw), By.bool(Th.Names.has(left, k), a => @h2: K.Yes(Bool.or(a, Th.Names.has(t3, k))) -> K.Yes(a), h2 => {==}, h2 => (%eb : {_ == True{} : Bool}; h2))((%Pl.join_has(left, t3, k) : K.Yes(_); K.and.l(Th.Names.has(to, k), Th.Names.within(rest, to), hg))))) : Has(t2, k)}; one_goal(Ev.Book.get(t1, k), t2, t1, k, rest, {==}, some(t1, k, Fi.names_more(ds, cs, new, k, h)), {\{None: Unit{}; \{Some: _ => Inl{h}; \{}}} : @m2: Maybe<Bk.Def> -> GoalIs(t2, t1, k, m2)}(Ev.Book.get(t1, k)), goals_are(rest, ds, open, cs, new, c, S, n, t4, hw, hp, ha, hn, hd, ty))))

# no body and no goal
def with_nil(ds: Fi.Defs()) -> {Sh.Defs.with(ds, Nil{}, Nil{}) == ds : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest}:
      Equal.cong(Fi.Defs(), Fi.Defs(), x => Con{Bk.Def{k, Q, v, o}, x}, Sh.Defs.with(rest, Nil{}, Nil{}), rest, with_nil(rest))

def left_nil(open: Fi.Names()) -> {Pl.Join(V.Names.left(open, Nil{}), Nil{}) == open : Fi.Names()}:
  match open:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %left_nil(rest) : {Con{k, Pl.Join(V.Names.left(rest, Nil{}), Nil{})} == Con{k, _} : Fi.Names()}
      {==}

def hint_of(all: Fi.Choices(), new: Fi.News(), +ds: Fi.Defs(), +open: Fi.Names()) -> {T.Partial.of(D.Instance{ds, open}, all, new) == Sl.Hint.partial{Sh.Choices.names(all), Next(ds, open, all, new)} : Sl.Hint}:
  match all new:
    case Nil{} Nil{}:
      %Equal.sym(Fi.Defs(), Sh.Defs.with(ds, all, all), ds, with_nil(ds)) : {Sl.Hint.partial{all, D.Instance{ds, open}} == Sl.Hint.partial{all, D.Instance{_, Pl.Join(V.Names.left(open, all), all)}} : Sl.Hint}
      %Equal.sym(Fi.Names(), Pl.Join(V.Names.left(open, all), all), open, left_nil(open)) : {Sl.Hint.partial{all, D.Instance{ds, open}} == Sl.Hint.partial{all, D.Instance{ds, _}} : Sl.Hint}
      {==}
    case _ Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
def Means(+i: D.Instance, +q: D.Question, h: Sl.Hint) -> Type:
  match h:
    case Sl.Hint.partial{filled, next}:
      Sl.Partial.True(i, q, filled, next)
    case _:
      Unit

# the best result of a question that is asked for the names ks is a partial result of it
def best(+i: D.Instance, +q: D.Question, +ks: Fi.Names(), +h: Sl.Hint, +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, x: Sp.Partial.Of<i, ks, h>) -> Means(i, q, h):
  match i x:
    case D.Instance{+ds, +open} Sp.Partial.Of{+x0, +sf, +all, +new, +plain, +fa, +fp, +hw, +fg, +eh, +w, +ty}:
      +t13 = Sa.Open(open, all, new)
      +t10 = Tr.Cs(x0, all, new, ks)
      +t9 = Sl.Defs.names(Sh.Defs.with(ds, all, new))
      +t8 = Next(ds, open, all, new)
      +t4 = Sh.News.names(new)
      +t3 = Sh.Choices.names(all)
      +t12 = V.Names.left(open, t3)
      +t2 = Sl.Defs.names(ds)
      +i = {D.Instance{ds, open} : D.Instance}
      +t7 = Go.fit_apart(new, t2, Sp.Names.marked(i), {==}, fg)
      +t6 = W.given_length(Sl.Instance.open(i), Sl.Instance.book(i))
      +t5 = Go.fit_apart(new, Tr.Own(i), Sp.Names.marked(i), {==}, fg)
      %Equal.sym(Sl.Hint, h, Sl.Hint.partial{t3, t8}, (%hint_of(all, new, ds, open) : {h == _ : Sl.Hint}; eh)) : Means(i, q, _)
      +i3 = {D.Instance{ds, open} : D.Instance}
      +t1 = Vd.raw_is(i3, x0, all, new, ks, Vd.Heads(i3, x0, all, new, ks), plain, Tr.Base{t6, sf, fa, hw, fp, t5}, {==})
      +left = Pl.Join(t12, t4)
      +S = Part(i3, x0, all, new, ks, plain)
      Tuple{Bo.question_known(q, i3, Sp.Names.marked(i3), ks, {==}, ea), Tuple{Sa.drop_with(ds, all, new, Sa.All(open, all, new), Pl.in_r(left, t3), Pl.in_two(t4, t13, Sa.All(open, all, new), Pl.in_r(t12, t4), Pl.in_l(t13, t3))), Tuple{(+l = t12; Sa.free_app(t13, t3, t2, open, Sa.free_app(l, t4, t2, open, Sa.free_open(l, t2, open, Tr.left_in(open, t3)), Sa.free_new(t4, t2, open, t7)), Sa.free_open(t3, t2, open, fa))), Tuple{Sa.kept(open, open, all, new, Pb.within_self(open)), Tuple{Sa.heads(ds, all, new, t7), Tuple{ goals_are(left, ds, open, all, new, t10, S, T.Goals.free(i3, new), Pb.within_self(left), hw, fp, t7, (+ks2 = Pl.Join(t2, t4); +n = T.Goals.free(D.Instance{ds, open}, new); Fi.not_in(t9, ks2, n, Th.Names.has(t9, n), {==}, Fl.too_long(Th.Names.has(ks2, n), ks2, 1n+T.Names.longest(ks2), {==}, A1.lt.next(T.Names.longest(ks2))), e => By.bool.of(Th.Names.has(t4, n), b2 => Has(Pl.Join(t2, t4), n), +eb => Pl.join_r(t2, t4, n, eb), eb => Pl.join_l(t2, t4, n, Fi.names_back(ds, all, new, n, eb, e))))), (%fill_nil(Sh.Defs.with(ds, all, new), left) : Hd.Heads(S, D.Defs.keep(_, t10)); part_heads(ds, open, x0, all, new, ks, plain, Nil{})), (%t1 : Sp.Goals.Typed(_, T.Goals.free(i3, new), new); ty)), +w1 => g => Gs.holds(t8, q, w1, Sp.Names.marked(i3), ks, ea, +js => +hj => (+i2 = {D.Instance{ds, open} : D.Instance}; +t11 = Tr.Left(i2, all, new); +hs = Tops(i2, x0, all, new, ks); +hd = Pl.in_two(js, ks, t2, hj, Ak.book_in(q, i3, ks, ea)); each(js, D.Instance.fill(t8, w1), t10, Part(i2, x0, all, new, ks, plain), hs, part_heads(ds, open, x0, all, new, ks, plain, w1), raw_facts(Part(i3, x0, all, new, ks, plain), Tops(i3, x0, all, new, ks), Sp.Partial.trial(i3, x0, all, new, ks), plain, t1, Vd.heads_is(i3, x0, all, new, ks, Vd.Heads(i3, x0, all, new, ks), Tr.Base{t6, sf, fa, hw, fp, t5}, {==}), w), in_part(js, i2, x0, all, new, ks, Tr.Base{t6, sf, fa, hw, fp, t5}, hj, Pl.names_go(js, Tr.Filled(i2, Vd.G(i2)), all, new, (%Equal.sym(Fi.Names(), Sl.Defs.names(Tr.Filled(i2, Vd.G(i2))), t2, Fd.names_fill(i2, Vd.G(i2))) : Pl.In(js, _); hd))), (%Equal.sym(Fi.Names(), Sl.Defs.names(D.Instance.fill(t8, w1)), t9, Fd.names_fill(t8, w1)) : Pl.In(js, _); Pl.names_go(js, ds, all, new, hd)), g(Rep(js, hs), rep_in(js, hs, t11, Tr.in_within(t11, V.Part.of(t10), t11, Pb.within_self(t11)))))))}}}}}}
