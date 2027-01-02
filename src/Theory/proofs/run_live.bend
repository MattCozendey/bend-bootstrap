import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ./subst.bend as S
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_live_steps.bend as St
import ../../Shared/proofs/split.bend as By
import ./terms.bend as Te
import ../../Compiler/Naive/proofs/terms.bend as Te2

# A step keeps a closed live term closed and live
# ===============================================
#
# Lean: ev and pars_closed (bend/bend2/bendtt.lean). The live check is turned into alive
# (src/Theory/proofs/run_live_alive.bend), a step keeps alive, and alive is turned back.

# The live check gives alive
# --------------------------

# a term whose head is a def names one of the book
def and.alive2(r: Bk.Quan, a: Bk.Term, +ds: List<&2, Bk.Def>, b: Bk.Term) -> Bool:
  Bool.and(A.when.alive(r, a, ds), A.Term.alive(b, ds, Nil{}))

def and.alive(+x: Bk.Term, q: Bk.Quan, ds: List<&2, Bk.Def>) -> Bool:
  Bool.and(Th.Term.is_closed(x, 0n), A.when.alive(q, x, ds))

def alive.of2(f: Bk.Term, ds: List<&2, Bk.Def>) -> Bool:
  A.Term.alive(f, ds, Con{True{}, Nil{}})

def is_closed.of2(t: Bk.Term, e: List<&2, Bk.Term>) -> Bool:
  Th.Term.is_closed(t, List.length(&2, Bk.Term, e))

def and.is_closed(f: Bk.Term, x: Bk.Term) -> Bool:
  Bool.and(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n))

def Head.has(h: Bk.Term, +ds: List<&2, Bk.Def>) -> Bool:
  match h:
    case Bk.Term.Ref{k}:
      A.Book.has(ds, k)
    case _:
      True{}

def Term.headed(t: Bk.Term, +ds: List<&2, Bk.Def>) -> Bool:
  Head.has(Ev.Term.head(t), ds)

def Guard.book(g: Lv.Guard) -> List<&2, Bk.Def>:
  match g:
    case Lv.Guard{ds, _, _, _, _}:
      ds

def called.has(hd: Bk.Term, +ds: List<&2, Bk.Def>, -self: Nat, -cols: List<&2, Bool>, -tags: List<&2, Maybe<&2, Lv.Piece>>, -hits: List<&2, Lv.Hit>, -xs: List<&2, Ev.Arg>, h: K.Yes(Lv.Term.called.head(hd, xs, Lv.Guard{ds, self, cols, tags, hits}))) -> K.Yes(Head.has(hd, ds)):
  match hd:
    case Bk.Term.Ref{+k}:
      By.maybe(Nat, Lv.Book.index(ds, k), m => @h2: {Lv.Term.called.at(m, self, u => Lv.Arg.descend(xs, Lv.Guard{ds, self, cols, tags, hits}, 0n)) == True{} : Bool} -> K.Yes(K.Maybe.is(Nat, m)), h2 => h2, _ => h2 => {==})(h)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def live.headed(t: Bk.Term, +ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +h: K.Yes(Lv.Term.live(t, Lv.Guard{ds, self, cols, tags, hits}, True{}))) -> K.Yes(Term.headed(t, ds)):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+z0}:
      called.has(t, ds, self, cols, tags, hits, Nil{}, h)
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      +t1 = Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{})
      called.has(Ev.Term.head(z1), ds, self, cols, tags, hits, Ev.Term.args(t, Nil{}), K.and.l(Lv.Bool.or_else(Bool.not(True{}), u => Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, t)), t1, K.and.l(Bool.and(Lv.Bool.or_else(Bool.not(True{}), u => Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, t)), t1), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})), h)))
    case Bk.Term.Sig{_, _, _}:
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def when.of(q: Bk.Quan, -a: Bool, -b: Bool, h: {Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => a) == True{} : Bool}, f: @+y: K.Yes(a) -> K.Yes(b)) -> K.Yes(A.Quan.when(q, b)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      f(h)
    case Bk.Quan.Q2{}:
      f(h)

def when.to(q: Bk.Quan, -a: Bool, -b: Bool, h: K.Yes(A.Quan.when(q, a)), f: @y: K.Yes(a) -> K.Yes(b)) -> {Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      f(h)
    case Bk.Quan.Q2{}:
      f(h)

# a term that passes the live check is alive
def live.alive(+t: Bk.Term, +ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +top: Bool, +G: List<&2, Bool>, +a: K.Yes(A.Flags.all(G)), +hd: K.Yes(Term.headed(t, ds)), +h: K.Yes(Lv.Term.live(t, Lv.Guard{ds, self, cols, tags, hits}, top))) -> K.Yes(A.Term.alive(t, ds, G)):
  match t:
    case Bk.Term.Var{+z0}:
      A.all.at(G, z0, a)
    case Bk.Term.Ref{_}:
      hd
    case Bk.Term.Ann{+z0, _}:
      live.alive(z0, ds, self, cols, tags, hits, True{}, G, a, live.headed(z0, ds, self, cols, tags, hits, h), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      -t5 = A.Term.alive(z1, ds, G)
      +t4 = Ev.Quan.live(z0)
      +t3 = Te.allows.uses(z0, z2)
      -t2 = Lv.Term.live(z2, Lv.Guard{ds, self, cols, Con{None{}, tags}, hits}, True{})
      +t1 = Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{})
      K.and.i(t3, Bool.and(A.Quan.when(z0, t5), A.Term.alive(z2, ds, Con{True{}, G})), K.and.l(t3, Lv.Bool.or_else(Bool.not(t4), u => t1), K.and.l(Bool.and(t3, Lv.Bool.or_else(Bool.not(t4), u => t1)), t2, h)), K.and.i(A.Quan.when(z0, t5), A.Term.alive(z2, ds, Con{True{}, G}), when.of(z0, t1, t5, K.and.r(t3, Lv.Bool.or_else(Bool.not(t4), u => t1), K.and.l(Bool.and(t3, Lv.Bool.or_else(Bool.not(t4), u => t1)), t2, h)), +y => live.alive(z1, ds, self, cols, tags, hits, True{}, G, a, live.headed(z1, ds, self, cols, tags, hits, y), y)), live.alive(z2, ds, self, cols, Con{None{}, tags}, hits, True{}, Con{True{}, G}, a, live.headed(z2, ds, self, cols, Con{None{}, tags}, hits, K.and.r(Bool.and(t3, Lv.Bool.or_else(Bool.not(t4), u => t1)), t2, h)), K.and.r(Bool.and(t3, Lv.Bool.or_else(Bool.not(t4), u => t1)), t2, h))))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      -t7 = Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{})
      +t6 = Lv.Term.live(z0, Lv.Guard{ds, self, cols, tags, hits}, True{})
      K.and.i(A.Term.alive(z0, ds, G), A.Term.alive(z1, ds, G), live.alive(z0, ds, self, cols, tags, hits, True{}, G, a, live.headed(z0, ds, self, cols, tags, hits, K.and.l(t6, t7, h)), K.and.l(t6, t7, h)), live.alive(z1, ds, self, cols, tags, hits, True{}, G, a, live.headed(z1, ds, self, cols, tags, hits, K.and.r(t6, t7, h)), K.and.r(t6, t7, h)))
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      +t9 = Te.allows.uses(z0, z1)
      -t8 = Lv.Term.live(z1, Lv.Guard{ds, self, cols, Con{None{}, tags}, hits}, True{})
      K.and.i(t9, A.Term.alive(z1, ds, Con{True{}, G}), K.and.l(t9, t8, h), live.alive(z1, ds, self, cols, Con{None{}, tags}, hits, True{}, Con{True{}, G}, a, live.headed(z1, ds, self, cols, Con{None{}, tags}, hits, K.and.r(t9, t8, h)), K.and.r(t9, t8, h)))
    case Bk.Term.App{+z0, +z1, +z2}:
      +t12 = Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, t)
      -t11 = Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})
      -t13 = Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => t11)
      +t10 = Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{})
      K.and.i(A.Term.alive(z1, ds, G), A.Quan.when(z0, A.Term.alive(z2, ds, G)), live.alive(z1, ds, self, cols, tags, hits, False{}, G, a, hd, K.and.r(Lv.Bool.or_else(Bool.not(top), u => t12), t10, K.and.l(Bool.and(Lv.Bool.or_else(Bool.not(top), u => t12), t10), t13, h))), when.of(z0, t11, A.Term.alive(z2, ds, G), K.and.r(Bool.and(Lv.Bool.or_else(Bool.not(top), u => t12), t10), t13, h), +y => live.alive(z2, ds, self, cols, tags, hits, True{}, G, a, live.headed(z2, ds, self, cols, tags, hits, y), y)))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      -t15 = Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})
      +t14 = Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{})
      K.and.i(A.Quan.when(z0, A.Term.alive(z1, ds, G)), A.Term.alive(z2, ds, G), when.of(z0, t14, A.Term.alive(z1, ds, G), K.and.l(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => t14), t15, h), +y => live.alive(z1, ds, self, cols, tags, hits, True{}, G, a, live.headed(z1, ds, self, cols, tags, hits, y), y)), live.alive(z2, ds, self, cols, tags, hits, True{}, G, a, live.headed(z2, ds, self, cols, tags, hits, K.and.r(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => t14), t15, h)), K.and.r(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => t14), t15, h)))
    case Bk.Term.Prj{+z0}:
      live.alive(z0, ds, self, cols, tags, hits, True{}, G, a, live.headed(z0, ds, self, cols, tags, hits, h), h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +z1, +z2}:
      -t17 = Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})
      +t16 = Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{})
      K.and.i(A.Term.alive(z1, ds, G), A.Term.alive(z2, ds, G), live.alive(z1, ds, self, cols, tags, hits, True{}, G, a, live.headed(z1, ds, self, cols, tags, hits, K.and.l(t16, t17, h)), K.and.l(t16, t17, h)), live.alive(z2, ds, self, cols, tags, hits, True{}, G, a, live.headed(z2, ds, self, cols, tags, hits, K.and.r(t16, t17, h)), K.and.r(t16, t17, h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, _, +z2}:
      -t19 = Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})
      +t18 = Lv.Term.live(z0, Lv.Guard{ds, self, cols, tags, hits}, True{})
      K.and.i(A.Term.alive(z0, ds, G), A.Term.alive(z2, ds, G), live.alive(z0, ds, self, cols, tags, hits, True{}, G, a, live.headed(z0, ds, self, cols, tags, hits, K.and.l(t18, t19, h)), K.and.l(t18, t19, h)), live.alive(z2, ds, self, cols, tags, hits, True{}, G, a, live.headed(z2, ds, self, cols, tags, hits, K.and.r(t18, t19, h)), K.and.r(t18, t19, h)))

def live.alive.at(+t: Bk.Term, g: Lv.Guard, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, a: K.Yes(A.Flags.all(G)), e: {Guard.book(g) == ds : List<&2, Bk.Def>}, +h: K.Yes(Lv.Term.live(t, g, True{}))) -> K.Yes(A.Term.alive(t, ds, G)):
  match g:
    case Lv.Guard{+es, +self, +cols, +tags, +hits}:
      %e : K.Yes(A.Term.alive(t, _, G))
      live.alive(t, es, self, cols, tags, hits, True{}, G, a, live.headed(t, es, self, cols, tags, hits, h), h)

# Case trees
# ----------

def book.next(g: Lv.Guard, ps: List<&2, Maybe<&2, Lv.Piece>>, -l: Bool, -ds: List<&2, Bk.Def>, e: {Guard.book(g) == ds : List<&2, Bk.Def>}) -> {Guard.book(Lv.Next.guard(Lv.Guard.next(g, ps, l))) == ds : List<&2, Bk.Def>}:
  match g ps:
    case Lv.Guard{_, _, _, _, _} Nil{}:
      e
    case Lv.Guard{_, _, _, _, _} Con{_, _}:
      e
# a case tree that passes the live check is alive
def tree.alive(+t: Bk.Term, +g: Lv.Guard, +ps: List<&2, Maybe<&2, Lv.Piece>>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +a: K.Yes(A.Flags.all(G)), +e: {Guard.book(g) == ds : List<&2, Bk.Def>}, +h: K.Yes(Lv.Term.tree(t, g, ps))) -> K.Yes(A.Term.alive(t, ds, G)):
  match t:
    case Bk.Term.Lam{+q, +f}:
      +n = {Lv.Guard.next(g, ps, Ev.Quan.live(q)) : Lv.Next}
      +t3 = Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n))
      +al = {Te.allows.uses(q, f) : Bool}
      +tr = {Lv.Term.tree(f, t3, Lv.Next.rest(n)) : Bool}
      K.and.i(al, A.Term.alive(f, ds, Con{True{}, G}), K.and.l(al, tr, h),
        tree.alive(f, t3, Lv.Next.rest(n), ds, Con{True{}, G}, a, {\{Lv.Guard: _ => _ => _ => _ => _ => e2 => e2; \{}} : @g2: Lv.Guard -> @e2: {Guard.book(g2) == ds : List<&2, Bk.Def>} -> {Guard.book(Lv.Guard.bind(g2, Lv.Next.tag(n))) == ds : List<&2, Bk.Def>}}(Lv.Next.guard(n), book.next(g, ps, Ev.Quan.live(q), ds, e)), K.and.r(al, tr, h)))
    case Bk.Term.Prj{+f}:
      +n = {Lv.Guard.next(g, ps, True{}) : Lv.Next}
      tree.alive(f, Lv.Next.guard(n), Con{Lv.Piece.field(Lv.Next.tag(n), False{}), Con{Lv.Piece.field(Lv.Next.tag(n), True{}), Lv.Next.rest(n)}}, ds, G, a, book.next(g, ps, True{}, ds, e), h)
    case Bk.Term.Mat{+k, +f, +m}:
      +n = {Lv.Guard.next(g, ps, True{}) : Lv.Next}
      +t6 = Lv.Next.rest(n)
      +t5 = Lv.Next.tag(n)
      +t4 = Lv.Next.guard(n)
      +t1 = {Lv.Term.tree(f, Lv.Guard.hit(t4, t5, k), t6) : Bool}
      +t2 = {Lv.Term.tree(m, t4, Con{t5, t6}) : Bool}
      +en = {book.next(g, ps, True{}, ds, e) : {Guard.book(t4) == ds : List<&2, Bk.Def>}}
      K.and.i(A.Term.alive(f, ds, G), A.Term.alive(m, ds, G),
        tree.alive(f, Lv.Guard.hit(t4, t5, k), t6, ds, G, a, {\{Lv.Guard: _ => _ => _ => _ => _ => \{None: e3 => e3; \{Some: \{Lv.Piece: _ => _ => e3 => e3; \{}}; \{}}}; \{}} : @g3: Lv.Guard -> @p2: Maybe<&2, Lv.Piece> -> @e3: {Guard.book(g3) == ds : List<&2, Bk.Def>} -> {Guard.book(Lv.Guard.hit(g3, p2, k)) == ds : List<&2, Bk.Def>}}(t4, t5, en), K.and.l(t1, t2, h)),
        tree.alive(m, t4, Con{t5, t6}, ds, G, a, en, K.and.r(t1, t2, h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}}:
      By.bool(Lv.Term.node(t), b => @h2: {Lv.Term.tree.app(b, u => Lv.Term.tree(f, g, Con{Lv.Tags.at(Lv.Guard.tags(g), v), ps}), u => Lv.Term.live(Te2.App.Var(q, f, v), g, True{})) == True{} : Bool} -> K.Yes(A.Term.alive(Te2.App.Var(q, f, v), ds, G)), h2 => K.and.i(A.Term.alive(f, ds, G), A.Quan.when(q, A.Flags.at(G, v)), tree.alive(f, g, Con{Lv.Tags.at(Lv.Guard.tags(g), v), ps}, ds, G, a, e, h2), St.when.in(q, A.Flags.at(G, v), A.all.at(G, v, a))), h2 => live.alive.at(Te2.App.Var(q, f, v), g, ds, G, a, e, h2))(h)
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+z0}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+z0, +z1}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Let{+z0, +z1, +z2}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+z0}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Min{+z0, +z1}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.All{+z0, +z1, +z2}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+z0, +z1}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.App{+z0, +z1, +z2}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+z0, +z1, +z2}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+z0, +z1, +z2}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+z0}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+z0}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+z0}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+z0, +z1, +z2}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+z0, +z1, +z2}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+z0, +z1, +z2}}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Var{+z0}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Ref{+z0}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Ann{+z0, +z1}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Typ{+z0}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Min{+z0, +z1}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Enu{+z0}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Lab{+z0}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Rfl{}:
      live.alive.at(t, g, ds, G, a, e, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      live.alive.at(t, g, ds, G, a, e, h)

# Alive gives the live check
# --------------------------

def index.below(m: Maybe<&2, Nat>, n: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{i}:
      Nat.is_lt(i, n)

def index.if(b: Bool, m: Maybe<&2, Nat>, -n: Nat, h: K.Yes(K.Maybe.is(Nat, Lv.Book.index.if(b, m))), r: @y: K.Yes(K.Maybe.is(Nat, m)) -> K.Yes(index.below(m, n))) -> K.Yes(index.below(Lv.Book.index.if(b, m), 1n+n)):
  match b m:
    case True{} _:
      {==}
    case False{} None{}:
      h
    case False{} Some{_}:
      r({==})

# the index of a name is below the length of the book
def index.lt(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: K.Yes(A.Book.has(ds, k))) -> K.Yes(index.below(Lv.Book.index(ds, k), List.length(&2, Bk.Def, ds))):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+n, +T, _, _}, +rest}:
      index.if(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k), List.length(&2, Bk.Def, rest), h, y => index.lt(rest, k, y))

def called.lt(m: Maybe<&2, Nat>, +n: Nat, -f: Unit -> Cmp, h: K.Yes(index.below(m, n))) -> K.Yes(Lv.Term.called.at(m, n, f)):
  match m:
    case None{}:
      h
    case Some{+i}:
      %Equal.sym(Bool, Nat.is_lt(i, n), True{}, h) : {Lv.Bool.or_else(_, u => Lv.Term.called.own(Nat.is_eq(i, n), f)) == True{} : Bool}
      {==}

def called.out(hd: Bk.Term, +ds: List<&2, Bk.Def>, -cols: List<&2, Bool>, -tags: List<&2, Maybe<&2, Lv.Piece>>, -hits: List<&2, Lv.Hit>, -xs: List<&2, Ev.Arg>, h: K.Yes(Head.has(hd, ds))) -> K.Yes(Lv.Term.called.head(hd, xs, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits})):
  match hd:
    case Bk.Term.Ref{+k}:
      called.lt(Lv.Book.index(ds, k), List.length(&2, Bk.Def, ds), u => Lv.Arg.descend(xs, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, 0n), index.lt(ds, k, h))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def top.or(top: Bool, -b: Bool, h: K.Yes(b)) -> {Lv.Bool.or_else(Bool.not(top), u => b) == True{} : Bool}:
  match top:
    case True{}:
      h
    case False{}:
      {==}

def alive.headed(t: Bk.Term, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, h: K.Yes(A.Term.alive(t, ds, G))) -> K.Yes(Term.headed(t, ds)):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      alive.headed(z1, ds, G, K.and.l(A.Term.alive(z1, ds, G), A.Quan.when(z0, A.Term.alive(z2, ds, G)), h))
    case Bk.Term.Sig{_, _, _}:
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# an alive term passes the live check outside of the book
def alive.live(+t: Bk.Term, +ds: List<&2, Bk.Def>, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +top: Bool, +G: List<&2, Bool>, +h: K.Yes(A.Term.alive(t, ds, G))) -> K.Yes(Lv.Term.live(t, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, top)):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+z0}:
      top.or(top, Lv.Term.called(Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, t), called.out(t, ds, cols, tags, hits, Nil{}, h))
    case Bk.Term.Ann{+z0, _}:
      alive.live(z0, ds, cols, tags, hits, True{}, G, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      -t5 = A.Term.alive(z2, ds, Con{True{}, G})
      +t4 = A.Quan.when(z0, A.Term.alive(z1, ds, G))
      +t3 = Te.allows.uses(z0, z2)
      -t2 = Lv.Term.live(z1, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, True{})
      -t6 = Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => t2)
      -t1 = Bool.and(t4, t5)
      K.and.i(Bool.and(t3, t6), Lv.Term.live(z2, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, Con{None{}, tags}, hits}, True{}), K.and.i(t3, t6, K.and.l(t3, t1, h), when.to(z0, A.Term.alive(z1, ds, G), t2, K.and.l(t4, t5, K.and.r(t3, t1, h)), y => alive.live(z1, ds, cols, tags, hits, True{}, G, y))), alive.live(z2, ds, cols, Con{None{}, tags}, hits, True{}, Con{True{}, G}, K.and.r(t4, t5, K.and.r(t3, t1, h))))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      K.and.i(Lv.Term.live(z0, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, True{}), Lv.Term.live(z1, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, True{}), alive.live(z0, ds, cols, tags, hits, True{}, G, K.and.l(A.Term.alive(z0, ds, G), A.Term.alive(z1, ds, G), h)), alive.live(z1, ds, cols, tags, hits, True{}, G, K.and.r(A.Term.alive(z0, ds, G), A.Term.alive(z1, ds, G), h)))
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      K.and.i(Te.allows.uses(z0, z1), Lv.Term.live(z1, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, Con{None{}, tags}, hits}, True{}), K.and.l(Te.allows.uses(z0, z1), A.Term.alive(z1, ds, Con{True{}, G}), h), alive.live(z1, ds, cols, Con{None{}, tags}, hits, True{}, Con{True{}, G}, K.and.r(Te.allows.uses(z0, z1), A.Term.alive(z1, ds, Con{True{}, G}), h)))
    case Bk.Term.App{+z0, +z1, +z2}:
      +t12 = A.Term.alive(z1, ds, G)
      -t9 = A.Quan.when(z0, A.Term.alive(z2, ds, G))
      -t8 = List.length(&2, Bk.Def, ds)
      -t11 = Lv.Term.live(z2, Lv.Guard{ds, t8, cols, tags, hits}, True{})
      -t10 = Lv.Term.live(z1, Lv.Guard{ds, t8, cols, tags, hits}, False{})
      -t7 = Lv.Term.called(Lv.Guard{ds, t8, cols, tags, hits}, t)
      K.and.i(Bool.and(Lv.Bool.or_else(Bool.not(top), u => t7), t10), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => t11), K.and.i(Lv.Bool.or_else(Bool.not(top), u => t7), t10, top.or(top, t7, called.out(Ev.Term.head(z1), ds, cols, tags, hits, Ev.Term.args(t, Nil{}), alive.headed(z1, ds, G, K.and.l(t12, t9, h)))), alive.live(z1, ds, cols, tags, hits, False{}, G, K.and.l(t12, t9, h))), when.to(z0, A.Term.alive(z2, ds, G), t11, K.and.r(t12, t9, h), y => alive.live(z2, ds, cols, tags, hits, True{}, G, y)))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      +t14 = A.Term.alive(z1, ds, G)
      -t13 = Lv.Term.live(z1, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, True{})
      K.and.i(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => t13), Lv.Term.live(z2, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, True{}), when.to(z0, t14, t13, K.and.l(A.Quan.when(z0, t14), A.Term.alive(z2, ds, G), h), y => alive.live(z1, ds, cols, tags, hits, True{}, G, y)), alive.live(z2, ds, cols, tags, hits, True{}, G, K.and.r(A.Quan.when(z0, t14), A.Term.alive(z2, ds, G), h)))
    case Bk.Term.Prj{+z0}:
      alive.live(z0, ds, cols, tags, hits, True{}, G, h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +z1, +z2}:
      K.and.i(Lv.Term.live(z1, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, True{}), alive.live(z1, ds, cols, tags, hits, True{}, G, K.and.l(A.Term.alive(z1, ds, G), A.Term.alive(z2, ds, G), h)), alive.live(z2, ds, cols, tags, hits, True{}, G, K.and.r(A.Term.alive(z1, ds, G), A.Term.alive(z2, ds, G), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, _, +z2}:
      K.and.i(Lv.Term.live(z0, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, True{}), alive.live(z0, ds, cols, tags, hits, True{}, G, K.and.l(A.Term.alive(z0, ds, G), A.Term.alive(z2, ds, G), h)), alive.live(z2, ds, cols, tags, hits, True{}, G, K.and.r(A.Term.alive(z0, ds, G), A.Term.alive(z2, ds, G), h)))

# Arguments
# ---------

# each argument is closed, and each live one is alive
def Args.good(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Ev.Arg{q, +x}, rest}:
      Bool.and(and.alive(x, q, ds), Args.good(rest, ds))

# t is closed and alive
def Term.good(+t: Bk.Term, +ds: List<&2, Bk.Def>) -> Bool:
  Bool.and(Th.Term.is_closed(t, 0n), A.Term.alive(t, ds, Nil{}))

def good.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +h: K.Yes(Term.good(f, ds)), +cx: K.Yes(Th.Term.is_closed(x, 0n)), ax: K.Yes(A.when.alive(q, x, ds))) -> K.Yes(Term.good(Bk.Term.App{q, f, x}, ds)):
  +t2 = Th.Term.is_closed(f, 0n)
  -t1 = A.Term.alive(f, ds, Nil{})
  K.and.i(and.is_closed(f, x), Bool.and(t1, A.when.alive(q, x, ds)),
    K.and.i(t2, Th.Term.is_closed(x, 0n), K.and.l(t2, t1, h), cx), K.and.i(t1, A.when.alive(q, x, ds), K.and.r(t2, t1, h), ax))

def good.spine(xs: List<&2, Ev.Arg>, +t: Bk.Term, +ds: List<&2, Bk.Def>, +h: K.Yes(Term.good(t, ds)), +g: K.Yes(Args.good(xs, ds))) -> K.Yes(Term.good(Ev.Term.spine(xs, t), ds)):
  match xs:
    case Nil{}:
      h
    case Con{Ev.Arg{+q, +x}, +rest}:
      +gx = {K.and.l(and.alive(x, q, ds), Args.good(rest, ds), g) : K.Yes(and.alive(x, q, ds))}
      good.spine(rest, Bk.Term.App{q, t, x}, ds, good.app(q, t, x, ds, h, K.and.l(Th.Term.is_closed(x, 0n), A.when.alive(q, x, ds), gx), K.and.r(Th.Term.is_closed(x, 0n), A.when.alive(q, x, ds), gx)), K.and.r(and.alive(x, q, ds), Args.good(rest, ds), g))

def good.args(t: Bk.Term, +xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +c: K.Yes(Th.Term.is_closed(t, 0n)), +a: K.Yes(A.Term.alive(t, ds, Nil{})), +g: K.Yes(Args.good(xs, ds))) -> K.Yes(Args.good(Ev.Term.args(t, xs), ds)):
  match t:
    case Bk.Term.App{+q, +f, +x}:
      -t1 = Th.Term.is_closed(x, 0n)
      good.args(f, Con{Ev.Arg{q, x}, xs}, ds, K.and.l(Th.Term.is_closed(f, 0n), t1, c), K.and.l(A.Term.alive(f, ds, Nil{}), A.when.alive(q, x, ds), a),
        K.and.i(and.alive(x, q, ds), Args.good(xs, ds), K.and.i(t1, A.when.alive(q, x, ds), K.and.r(Th.Term.is_closed(f, 0n), t1, c), K.and.r(A.Term.alive(f, ds, Nil{}), A.when.alive(q, x, ds), a)), g))
    case Bk.Term.Var{_}:
      g
    case Bk.Term.Ref{_}:
      g
    case Bk.Term.Ann{_, _}:
      g
    case Bk.Term.Let{_, _, _}:
      g
    case Bk.Term.Typ{_}:
      g
    case Bk.Term.Min{_, _}:
      g
    case Bk.Term.All{_, _, _}:
      g
    case Bk.Term.Lam{_, _}:
      g
    case Bk.Term.Sig{_, _, _}:
      g
    case Bk.Term.Tup{_, _, _}:
      g
    case Bk.Term.Prj{_}:
      g
    case Bk.Term.Enu{_}:
      g
    case Bk.Term.Lab{_}:
      g
    case Bk.Term.Mat{_, _, _}:
      g
    case Bk.Term.Efq{}:
      g
    case Bk.Term.Eql{_, _, _}:
      g
    case Bk.Term.Rfl{}:
      g
    case Bk.Term.Rwt{_, _, _}:
      g

# the body of a binder is alive with its variable on only when the binder is live
def body.alive(p: Bk.Quan, +f: Bk.Term, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +u: K.Yes(Te.allows.uses(p, f)), +h: K.Yes(A.Term.alive(f, ds, Con{True{}, G}))) -> K.Yes(A.Term.alive(f, ds, Con{Ev.Quan.live(p), G})):
  match p:
    case Bk.Quan.Q0{}:
      A.alive_off(f, ds, Con{True{}, G}, 0n, By.nat(Lv.Term.uses(f, 0n), n => @h2: K.Yes(Nat.is_eq(n, 0n)) -> {n == 0n : Nat}, h2 => {==}, p2 => h2 => K.ff({1n+p2 == 0n : Nat}, h2))(u), h)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def flag.when(q: Bk.Quan, -b: Bool, h: K.Yes(A.Quan.when(q, b))) -> K.Yes(Sb.Flag.when(Ev.Quan.live(q), b)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def field.when(r: Bk.Quan, q: Bk.Quan, -b: Bool, hq: K.Yes(Ev.Quan.live(q)), h: K.Yes(A.Quan.when(r, b))) -> K.Yes(A.Quan.when(Ev.Quan.fld(r, q), b)):
  match r q:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      h
    case Bk.Quan.Q2{} _:
      h

# a walk from a closed alive case tree, on good arguments, ends at a good leaf
def walk.keeps(-t0: Bk.Term, -e0: List<&2, Bk.Term>, -xs0: List<&2, Ev.Arg>, -u: Bk.Term, w: St.Walk<t0, e0, xs0, u>, +t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +st: {t == t0 : Bk.Term}, +se: {e == e0 : List<&2, Bk.Term>}, +sx: {xs == xs0 : List<&2, Ev.Arg>}, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +ce: K.Yes(Sb.Env.closed(e)), +ae: K.Yes(Sb.Env.alive(e, ds, G)), +ct: K.Yes(is_closed.of2(t, e)), +at: K.Yes(A.Term.alive(t, ds, G)), +g: K.Yes(Args.good(xs, ds))) -> K.Yes(Term.good(u, ds)):
  match w:
    case St.Walk.lam{+p, +f, +q, +x, +rest, +hb, w, +et0, +ex0}:
      +t4 = Th.Term.is_closed(x, 0n)
      -t3 = A.Term.alive(x, ds, Nil{})
      +t2 = and.alive(x, q, ds)
      -t1 = A.Term.alive(f, ds, Con{True{}, G})
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Lam{p, f}, st, et0) : {t == Bk.Term.Lam{p, f} : Bk.Term}}
      +ex = {Equal.trans(List<&2, Ev.Arg>, xs, xs0, Con{Ev.Arg{q, x}, rest}, sx, ex0) : {xs == Con{Ev.Arg{q, x}, rest} : List<&2, Ev.Arg>}}
      +hc = {(%et : K.Yes(Th.Term.is_closed(_, List.length(&2, Bk.Term, e))); ct) : K.Yes(Th.Term.is_closed(f, 1n+List.length(&2, Bk.Term, e)))}
      +ha = {(%et : K.Yes(A.Term.alive(_, ds, G)); at) : K.Yes(Bool.and(Te.allows.uses(p, f), t1))}
      +hg = {(%ex : K.Yes(Args.good(_, ds)); g) : K.Yes(Bool.and(t2, Args.good(rest, ds)))}
      +gx = {K.and.l(t2, Args.good(rest, ds), hg) : K.Yes(t2)}
      walk.keeps(f, Con{x, e0}, rest, u, w, f, Con{x, e}, rest, {==}, (%se : {Con{x, e} == Con{x, _} : List<&2, Bk.Term>}; {==}), {==}, ds, Con{Ev.Quan.live(p), G},
        K.and.i(t4, Sb.Env.closed(e), K.and.l(t4, A.when.alive(q, x, ds), gx), ce),
        K.and.i(Sb.Flag.when(Ev.Quan.live(p), t3), Sb.Env.alive(e, ds, G), (%Equal.sym(Bool, Ev.Quan.live(p), Ev.Quan.live(q), {\{Bk.Quan.Q0: \{Bk.Quan.Q0: h2 => {==}; \{Bk.Quan.Q1: h2 => h2; \{Bk.Quan.Q2: h2 => h2; \{}}}}; \{Bk.Quan.Q1: \{Bk.Quan.Q0: h2 => K.ff(K.No(True{}), h2); \{Bk.Quan.Q1: h2 => {==}; \{Bk.Quan.Q2: h2 => {==}; \{}}}}; \{Bk.Quan.Q2: \{Bk.Quan.Q0: h2 => K.ff(K.No(True{}), h2); \{Bk.Quan.Q1: h2 => {==}; \{Bk.Quan.Q2: h2 => {==}; \{}}}}; \{}}}} : @p2: Bk.Quan -> @q2: Bk.Quan -> @h2: K.Yes(Ev.Quan.binds(p2, q2, x)) -> {Ev.Quan.live(p2) == Ev.Quan.live(q2) : Bool}}(p, q, hb)) : K.Yes(Sb.Flag.when(_, t3)); flag.when(q, t3, K.and.r(t4, A.when.alive(q, x, ds), gx))), ae),
        hc, body.alive(p, f, ds, G, K.and.l(Te.allows.uses(p, f), t1, ha), K.and.r(Te.allows.uses(p, f), t1, ha)), K.and.r(t2, Args.good(rest, ds), hg))
    case St.Walk.prj{+h, +q, +r, +a, +b, +rest, +hq, w, +et0, +ex0}:
      +t12 = and.alive2(r, a, ds, b)
      -t11 = Th.Term.is_closed(b, 0n)
      -t10 = A.Term.alive(b, ds, Nil{})
      -t9 = A.Quan.when(Ev.Quan.fld(r, q), A.Term.alive(a, ds, Nil{}))
      +t8 = Th.Term.is_closed(a, 0n)
      -t7 = Args.good(rest, ds)
      +t6 = and.is_closed(a, b)
      +t5 = A.Quan.when(q, t12)
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Prj{h}, st, et0) : {t == Bk.Term.Prj{h} : Bk.Term}}
      +ex = {Equal.trans(List<&2, Ev.Arg>, xs, xs0, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, sx, ex0) : {xs == Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest} : List<&2, Ev.Arg>}}
      +hg = {(%ex : K.Yes(Args.good(_, ds)); g) : K.Yes(Bool.and(Bool.and(t6, t5), t7))}
      +gp = {K.and.l(Bool.and(t6, t5), t7, hg) : K.Yes(Bool.and(t6, t5))}
      +cp = {K.and.l(t6, t5, gp) : K.Yes(t6)}
      +ap = {St.when.on(q, t12, hq, K.and.r(t6, t5, gp)) : K.Yes(t12)}
      walk.keeps(h, e0, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, u, w, h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, {==}, se, {==}, ds, G, ce, ae,
        (%et : K.Yes(Th.Term.is_closed(_, List.length(&2, Bk.Term, e))); ct), (%et : K.Yes(A.Term.alive(_, ds, G)); at),
        K.and.i(Bool.and(t8, t9), Bool.and(and.alive(b, q, ds), t7),
          K.and.i(t8, t9, K.and.l(t8, t11, cp), field.when(r, q, A.Term.alive(a, ds, Nil{}), hq, K.and.l(A.when.alive(r, a, ds), t10, ap))),
          K.and.i(and.alive(b, q, ds), t7, K.and.i(t11, A.when.alive(q, b, ds), K.and.r(t8, t11, cp), St.when.in(q, t10, K.and.r(A.when.alive(r, a, ds), t10, ap))), K.and.r(Bool.and(t6, t5), t7, hg))))
    case St.Walk.hit{+k, +h, +m, +q, +rest, _, w, +et0, +ex0}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Mat{k, h, m}, st, et0) : {t == Bk.Term.Mat{k, h, m} : Bk.Term}}
      +ex = {Equal.trans(List<&2, Ev.Arg>, xs, xs0, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}, sx, ex0) : {xs == Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest} : List<&2, Ev.Arg>}}
      +hc = {(%et : K.Yes(Th.Term.is_closed(_, List.length(&2, Bk.Term, e))); ct) : K.Yes(Bool.and(is_closed.of2(h, e), is_closed.of2(m, e)))}
      +ha = {(%et : K.Yes(A.Term.alive(_, ds, G)); at) : K.Yes(Bool.and(A.Term.alive(h, ds, G), A.Term.alive(m, ds, G)))}
      +hg = {(%ex : K.Yes(Args.good(_, ds)); g) : K.Yes(Bool.and(A.Quan.when(q, True{}), Args.good(rest, ds)))}
      walk.keeps(h, e0, rest, u, w, h, e, rest, {==}, se, {==}, ds, G, ce, ae, K.and.l(is_closed.of2(h, e), is_closed.of2(m, e), hc), K.and.l(A.Term.alive(h, ds, G), A.Term.alive(m, ds, G), ha), K.and.r(A.Quan.when(q, True{}), Args.good(rest, ds), hg))
    case St.Walk.miss{+k, +h, +m, +q, +j, +rest, _, _, w, +et0, +ex0}:
      +t13: Ev.Arg = Ev.Arg{q, Bk.Term.Lab{j}}
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Mat{k, h, m}, st, et0) : {t == Bk.Term.Mat{k, h, m} : Bk.Term}}
      +ex = {Equal.trans(List<&2, Ev.Arg>, xs, xs0, Con{t13, rest}, sx, ex0) : {xs == Con{t13, rest} : List<&2, Ev.Arg>}}
      +hc = {(%et : K.Yes(Th.Term.is_closed(_, List.length(&2, Bk.Term, e))); ct) : K.Yes(Bool.and(is_closed.of2(h, e), is_closed.of2(m, e)))}
      +ha = {(%et : K.Yes(A.Term.alive(_, ds, G)); at) : K.Yes(Bool.and(A.Term.alive(h, ds, G), A.Term.alive(m, ds, G)))}
      walk.keeps(m, e0, Con{t13, rest}, u, w, m, e, Con{t13, rest}, {==}, se, {==}, ds, G, ce, ae, K.and.r(is_closed.of2(h, e), is_closed.of2(m, e), hc), K.and.r(A.Term.alive(h, ds, G), A.Term.alive(m, ds, G), ha), (%ex : K.Yes(Args.good(_, ds)); g))
    case St.Walk.app{+q, +f, +v, _, w, +et0}:
      -t16 = A.Quan.when(q, A.Flags.at(G, v))
      -t15 = Nat.is_lt(v, List.length(&2, Bk.Term, e))
      +t14 = Ev.Env.sub(e, v)
      -t17 = A.Term.alive(t14, ds, Nil{})
      +et = {Equal.trans(Bk.Term, t, t0, Te2.App.Var(q, f, v), st, et0) : {t == Te2.App.Var(q, f, v) : Bk.Term}}
      +hc = {(%et : K.Yes(Th.Term.is_closed(_, List.length(&2, Bk.Term, e))); ct) : K.Yes(Bool.and(is_closed.of2(f, e), t15))}
      +ha = {(%et : K.Yes(A.Term.alive(_, ds, G)); at) : K.Yes(Bool.and(A.Term.alive(f, ds, G), t16))}
      +rv = {K.and.r(is_closed.of2(f, e), t15, hc) : K.Yes(t15)}
      walk.keeps(f, e0, Con{Ev.Arg{q, Ev.Env.sub(e0, v)}, xs0}, u, w, f, e, Con{Ev.Arg{q, t14}, xs}, {==}, se, (%se : {Con{Ev.Arg{q, t14}, xs} == Con{Ev.Arg{q, Ev.Env.sub(_, v)}, xs0} : List<&2, Ev.Arg>}; %sx : {Con{Ev.Arg{q, t14}, xs} == Con{Ev.Arg{q, t14}, _} : List<&2, Ev.Arg>}; {==}), ds, G, ce, ae, K.and.l(is_closed.of2(f, e), t15, hc), K.and.l(A.Term.alive(f, ds, G), t16, ha),
        K.and.i(Bool.and(Th.Term.is_closed(t14, 0n), A.Quan.when(q, t17)), Args.good(xs, ds), K.and.i(Th.Term.is_closed(t14, 0n), A.Quan.when(q, t17), Sb.closed.at(e, v, ce, rv), A.when.map(q, A.Flags.at(G, v), t17, K.and.r(A.Term.alive(f, ds, G), t16, ha), y => (%Equal.sym(Bk.Term, t14, Ev.Term.shift(t14, 0n, 0n), S.shift_zero(t14, 0n)) : K.Yes(A.Term.alive(_, ds, Nil{})); Sb.shift.alive(e, ds, G, v, 0n, 0n, ce, ae, y)))), g))
    case St.Walk.done{_, +eu}:
      +t18 = Ev.Term.subst(t, e, 0n)
      %Equal.sym(Bk.Term, u, Te.spine.subst(xs0, t0, e0), eu) : K.Yes(Term.good(_, ds))
      %st : K.Yes(Term.good(Ev.Term.spine(xs0, Ev.Term.subst(_, e0, 0n)), ds))
      %se : K.Yes(Term.good(Ev.Term.spine(xs0, Ev.Term.subst(t, _, 0n)), ds))
      %sx : K.Yes(Term.good(Ev.Term.spine(_, t18), ds))
      good.spine(xs, t18, ds, K.and.i(Th.Term.is_closed(t18, 0n), A.Term.alive(t18, ds, Nil{}), Sb.closed_subst(t, e, 0n, ce, ct), Sb.alive_subst(t, e, ds, G, 0n, ce, ae, at)), g)

# Books
# -----

def Got(m: Maybe<Bk.Def>) -> Type:
  match m:
    case Some{_}:
      Empty
    case None{}:
      Unit

# the body of each def of the book is closed and alive
def defs.good(rest: List<&2, Bk.Def>, +i: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +h: K.Yes(Cl.Defs.are_live(rest, i, ds)), e: {Ev.Book.get(rest, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> K.Yes(Term.good(v, ds)):
  match rest:
    case Nil{}:
      Empty.absurd(K.Yes(Term.good(v, ds)), (%e : Got(_); Unit{}))
    case Con{Bk.Def{+n1, +T1, +v1, +o1}, +tail}:
      +t2 = Lv.Def.is_live(ds, i, v1)
      +t1 = Th.Term.is_closed(v1, 0n)
      +t3 = K.and.l(Bool.and(t1, t2), Cl.Defs.are_live(tail, 1n+i, ds), h)
      By.bool(Sd.Name.is_eq(n1, k), b => @e2: {Ev.Book.get.if(b, Bk.Def{n1, T1, v1, o1}, Ev.Book.get(tail, k)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> K.Yes(Term.good(v, ds)), e2 => (%{(%e2 : {v1 == {\{Some: \{Bk.Def: _ => _ => v2 => _ => v2; \{}}; \{None: v1; \{}}} : @m2: Maybe<Bk.Def> -> Bk.Term}(_) : Bk.Term}; {==}) : {v1 == v : Bk.Term}} : K.Yes(Term.good(_, ds)); K.and.i(t1, A.Term.alive(v1, ds, Nil{}), K.and.l(t1, t2, t3), tree.alive(v1, Lv.Guard{ds, i, Nil{}, Nil{}, Nil{}}, Nil{}, ds, Nil{}, {==}, {==}, K.and.r(t1, t2, t3)))), e2 => defs.good(tail, 1n+i, ds, k, n, T, v, o, K.and.r(Bool.and(t1, t2), Cl.Defs.are_live(tail, 1n+i, ds), h), e2))(e)

# Steps
# -----

def good.of(+t: Bk.Term, +ds: List<&2, Bk.Def>, c: K.Yes(Th.Term.is_closed(t, 0n)), a: K.Yes(A.Term.alive(t, ds, Nil{}))) -> K.Yes(Term.good(t, ds)):
  K.and.i(Th.Term.is_closed(t, 0n), A.Term.alive(t, ds, Nil{}), c, a)

def good.c(+t: Bk.Term, +ds: List<&2, Bk.Def>, h: K.Yes(Term.good(t, ds))) -> K.Yes(Th.Term.is_closed(t, 0n)):
  K.and.l(Th.Term.is_closed(t, 0n), A.Term.alive(t, ds, Nil{}), h)

def good.a(+t: Bk.Term, +ds: List<&2, Bk.Def>, h: K.Yes(Term.good(t, ds))) -> K.Yes(A.Term.alive(t, ds, Nil{})):
  K.and.r(Th.Term.is_closed(t, 0n), A.Term.alive(t, ds, Nil{}), h)

# the body f of a binder of the quantity q, with x put in
def good.inst(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +cf: K.Yes(Th.Term.is_closed(f, 1n)), +cx: K.Yes(Th.Term.is_closed(x, 0n)), +u: K.Yes(Te.allows.uses(q, f)), +af: K.Yes(alive.of2(f, ds)), +ax: K.Yes(A.when.alive(q, x, ds))) -> K.Yes(Term.good(Ev.Term.inst(f, x), ds)):
  +ce = {K.and.i(Th.Term.is_closed(x, 0n), True{}, cx, {==}) : K.Yes(Sb.Env.closed(Con{x, Nil{}}))}
  good.of(Ev.Term.inst(f, x), ds, Sb.closed_subst(f, Con{x, Nil{}}, 0n, ce, cf),
    Sb.alive_subst(f, Con{x, Nil{}}, ds, Con{Ev.Quan.live(q), Nil{}}, 0n, ce, K.and.i(Sb.Flag.when(Ev.Quan.live(q), A.Term.alive(x, ds, Nil{})), True{}, flag.when(q, A.Term.alive(x, ds, Nil{}), ax), {==}), body.alive(q, f, ds, Nil{}, u, af)))

def when.same(p: Bk.Quan, q: Bk.Quan, -x: Bk.Term, -b: Bool, hb: K.Yes(Ev.Quan.binds(p, q, x)), h: K.Yes(A.Quan.when(q, b))) -> K.Yes(A.Quan.when(p, b)):
  match p q:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff(K.Yes(b), hb)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      h
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff(K.Yes(b), hb)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      h

# a step of a good term gives a good term
def step.keeps(+ds: List<&2, Bk.Def>, +book: K.Yes(Cl.Book.is_live(ds)), -t0: Bk.Term, -u: Bk.Term, s: St.Step<ds, t0, u>, +t: Bk.Term, +st: {t == t0 : Bk.Term}, +gt: K.Yes(Term.good(t, ds))) -> K.Yes(Term.good(u, ds)):
  match s:
    case St.Step.ann{+x, +T, +et0, +eu}:
      +t1: Bk.Term = Bk.Term.Ann{x, T}
      +et = {Equal.trans(Bk.Term, t, t0, t1, st, et0) : {t == t1 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t1, ds))}
      +cc = {good.c(t1, ds, gl) : K.Yes(and.is_closed(x, T))}
      +aa = {good.a(t1, ds, gl) : K.Yes(A.Term.alive(x, ds, Nil{}))}
      %Equal.sym(Bk.Term, u, x, eu) : K.Yes(Term.good(_, ds))
      good.of(x, ds, K.and.l(Th.Term.is_closed(x, 0n), Th.Term.is_closed(T, 0n), cc), aa)
    case St.Step.app_f{+q, +f, +g, +x, s, +et0, +eu}:
      -t5 = Th.Term.is_closed(x, 0n)
      +t4 = A.Term.alive(f, ds, Nil{})
      -t3 = A.when.alive(q, x, ds)
      +t2: Bk.Term = Bk.Term.App{q, f, x}
      +et = {Equal.trans(Bk.Term, t, t0, t2, st, et0) : {t == t2 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t2, ds))}
      +cc = {good.c(t2, ds, gl) : K.Yes(and.is_closed(f, x))}
      +aa = {good.a(t2, ds, gl) : K.Yes(Bool.and(t4, t3))}
      +gy = {step.keeps(ds, book, f, g, s, f, {==}, good.of(f, ds, K.and.l(Th.Term.is_closed(f, 0n), t5, cc), K.and.l(t4, t3, aa))) : K.Yes(Term.good(g, ds))}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, g, x}, eu) : K.Yes(Term.good(_, ds))
      good.of(Bk.Term.App{q, g, x}, ds, K.and.i(Th.Term.is_closed(g, 0n), t5, good.c(g, ds, gy), K.and.r(Th.Term.is_closed(f, 0n), t5, cc)), K.and.i(A.Term.alive(g, ds, Nil{}), t3, good.a(g, ds, gy), K.and.r(t4, t3, aa)))
    case St.Step.app_x{+q, +f, +x, +y, _, +hq, s, +et0, +eu}:
      +t8 = Th.Term.is_closed(f, 0n)
      +t7: Bk.Term = Bk.Term.App{q, f, x}
      +t6 = A.Term.alive(f, ds, Nil{})
      +et = {Equal.trans(Bk.Term, t, t0, t7, st, et0) : {t == t7 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t7, ds))}
      +cc = {good.c(t7, ds, gl) : K.Yes(and.is_closed(f, x))}
      +aa = {good.a(t7, ds, gl) : K.Yes(Bool.and(t6, A.when.alive(q, x, ds)))}
      +gy = {step.keeps(ds, book, x, y, s, x, {==}, good.of(x, ds, K.and.r(t8, Th.Term.is_closed(x, 0n), cc), St.when.on(q, A.Term.alive(x, ds, Nil{}), hq, K.and.r(t6, A.when.alive(q, x, ds), aa)))) : K.Yes(Term.good(y, ds))}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f, y}, eu) : K.Yes(Term.good(_, ds))
      good.of(Bk.Term.App{q, f, y}, ds, K.and.i(t8, Th.Term.is_closed(y, 0n), K.and.l(t8, Th.Term.is_closed(x, 0n), cc), good.c(y, ds, gy)), K.and.i(t6, A.when.alive(q, y, ds), K.and.l(t6, A.when.alive(q, x, ds), aa), St.when.in(q, A.Term.alive(y, ds, Nil{}), good.a(y, ds, gy))))
    case St.Step.beta{+p, +f, +q, +x, _, +hb, +et0, +eu}:
      -t14 = Th.Term.is_closed(x, 0n)
      -t12 = A.when.alive(q, x, ds)
      +t9: Bk.Term = Bk.Term.Lam{p, f}
      +t13 = Th.Term.is_closed(t9, 0n)
      +t11: Bk.Term = Bk.Term.App{q, t9, x}
      +t10 = A.Term.alive(t9, ds, Nil{})
      +et = {Equal.trans(Bk.Term, t, t0, t11, st, et0) : {t == t11 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t11, ds))}
      +cc = {good.c(t11, ds, gl) : K.Yes(Bool.and(t13, t14))}
      +aa = {good.a(t11, ds, gl) : K.Yes(Bool.and(t10, t12))}
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, x), eu) : K.Yes(Term.good(_, ds))
      good.inst(p, f, x, ds, K.and.l(t13, t14, cc), K.and.r(t13, t14, cc), K.and.l(Te.allows.uses(p, f), alive.of2(f, ds), K.and.l(t10, t12, aa)), K.and.r(Te.allows.uses(p, f), alive.of2(f, ds), K.and.l(t10, t12, aa)), when.same(p, q, x, A.Term.alive(x, ds, Nil{}), hb, K.and.r(t10, t12, aa)))
    case St.Step.split{+h, +q, +r, +a, +b, _, +hq, +et0, +eu}:
      -t20 = A.Term.alive(b, ds, Nil{})
      +t19 = Te.App.Prj(q, h, r, a, b)
      +t18 = Th.Term.is_closed(Bk.Term.Prj{h}, 0n)
      +t17 = A.Term.alive(Bk.Term.Prj{h}, ds, Nil{})
      -t16 = Th.Term.is_closed(Bk.Term.Tup{r, a, b}, 0n)
      -t15 = A.Quan.when(q, A.Term.alive(Bk.Term.Tup{r, a, b}, ds, Nil{}))
      +et = {Equal.trans(Bk.Term, t, t0, t19, st, et0) : {t == t19 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t19, ds))}
      +cc = {good.c(t19, ds, gl) : K.Yes(Bool.and(t18, t16))}
      +aa = {good.a(t19, ds, gl) : K.Yes(Bool.and(t17, t15))}
      %Equal.sym(Bk.Term, u, Te.App.App(q, r, h, a, b), eu) : K.Yes(Term.good(_, ds))
      good.app(q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b, ds, good.app(Ev.Quan.fld(r, q), h, a, ds, good.of(h, ds, K.and.l(t18, t16, cc), K.and.l(t17, t15, aa)), K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), K.and.r(t18, t16, cc)), field.when(r, q, A.Term.alive(a, ds, Nil{}), hq, K.and.l(A.when.alive(r, a, ds), t20, St.when.on(q, and.alive2(r, a, ds, b), hq, K.and.r(t17, t15, aa))))), K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), K.and.r(t18, t16, cc)), St.when.in(q, t20, K.and.r(A.when.alive(r, a, ds), t20, St.when.on(q, and.alive2(r, a, ds, b), hq, K.and.r(t17, t15, aa)))))
    case St.Step.hit{+k, +h, +m, +q, _, +et0, +eu}:
      -t23 = A.Quan.when(q, A.Term.alive(Bk.Term.Lab{k}, ds, Nil{}))
      +t22: Bk.Term = Bk.Term.Mat{k, h, m}
      +t21: Bk.Term = Bk.Term.App{q, t22, Bk.Term.Lab{k}}
      +et = {Equal.trans(Bk.Term, t, t0, t21, st, et0) : {t == t21 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t21, ds))}
      +cc = {good.c(t21, ds, gl) : K.Yes(Bool.and(Th.Term.is_closed(t22, 0n), Th.Term.is_closed(Bk.Term.Lab{k}, 0n)))}
      +aa = {good.a(t21, ds, gl) : K.Yes(Bool.and(A.Term.alive(t22, ds, Nil{}), t23))}
      %Equal.sym(Bk.Term, u, h, eu) : K.Yes(Term.good(_, ds))
      good.of(h, ds, K.and.l(Th.Term.is_closed(h, 0n), Th.Term.is_closed(m, 0n), K.and.l(Th.Term.is_closed(t22, 0n), Th.Term.is_closed(Bk.Term.Lab{k}, 0n), cc)), K.and.l(A.Term.alive(h, ds, Nil{}), A.Term.alive(m, ds, Nil{}), K.and.l(A.Term.alive(t22, ds, Nil{}), t23, aa)))
    case St.Step.miss{+k, +h, +m, +q, +j, _, _, +et0, +eu}:
      +t26 = A.Term.alive(Bk.Term.Mat{k, h, m}, ds, Nil{})
      -t25 = A.Quan.when(q, A.Term.alive(Bk.Term.Lab{j}, ds, Nil{}))
      +t24 = Te.App.Mat(q, k, h, m, j)
      +et = {Equal.trans(Bk.Term, t, t0, t24, st, et0) : {t == t24 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t24, ds))}
      +cc = {good.c(t24, ds, gl) : K.Yes(Bool.and(Th.Term.is_closed(Bk.Term.Mat{k, h, m}, 0n), Th.Term.is_closed(Bk.Term.Lab{j}, 0n)))}
      +aa = {good.a(t24, ds, gl) : K.Yes(Bool.and(t26, t25))}
      %Equal.sym(Bk.Term, u, Te.App.Lab(q, m, j), eu) : K.Yes(Term.good(_, ds))
      good.app(q, m, Bk.Term.Lab{j}, ds, good.of(m, ds, K.and.r(Th.Term.is_closed(h, 0n), Th.Term.is_closed(m, 0n), K.and.l(Th.Term.is_closed(Bk.Term.Mat{k, h, m}, 0n), Th.Term.is_closed(Bk.Term.Lab{j}, 0n), cc)), K.and.r(A.Term.alive(h, ds, Nil{}), A.Term.alive(m, ds, Nil{}), K.and.l(t26, t25, aa))), {==}, St.when.in(q, True{}, {==}))
    case St.Step.call{+k, +n, +T, +v, +o, _, +hd, _, w}:
      +gv = {defs.good(ds, 0n, ds, k, n, T, v, o, book, hd) : K.Yes(Term.good(v, ds))}
      walk.keeps(v, Nil{}, Ev.Term.args(t0, Nil{}), u, w, v, Nil{}, Ev.Term.args(t, Nil{}), {==}, {==}, (%st : {Ev.Term.args(t, Nil{}) == Ev.Term.args(_, Nil{}) : List<&2, Ev.Arg>}; {==}), ds, Nil{}, {==}, {==}, good.c(v, ds, gv), good.a(v, ds, gv), good.args(t, Nil{}, ds, good.c(t, ds, gt), good.a(t, ds, gt), {==}))
    case St.Step.let_v{+q, +v, +w, +f, +hq, s, +et0, +eu}:
      +t32 = Th.Term.is_closed(v, 0n)
      -t31 = alive.of2(f, ds)
      +t30: Bk.Term = Bk.Term.Let{q, v, f}
      -t29 = Th.Term.is_closed(f, 1n)
      +t28 = Te.allows.uses(q, f)
      -t27 = Bool.and(A.when.alive(q, v, ds), t31)
      +et = {Equal.trans(Bk.Term, t, t0, t30, st, et0) : {t == t30 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t30, ds))}
      +cc = {good.c(t30, ds, gl) : K.Yes(Bool.and(t32, t29))}
      +aa = {good.a(t30, ds, gl) : K.Yes(Bool.and(t28, t27))}
      +gy = {step.keeps(ds, book, v, w, s, v, {==}, good.of(v, ds, K.and.l(t32, t29, cc), St.when.on(q, A.Term.alive(v, ds, Nil{}), hq, K.and.l(A.when.alive(q, v, ds), t31, K.and.r(t28, t27, aa))))) : K.Yes(Term.good(w, ds))}
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, w, f}, eu) : K.Yes(Term.good(_, ds))
      good.of(Bk.Term.Let{q, w, f}, ds, K.and.i(Th.Term.is_closed(w, 0n), t29, good.c(w, ds, gy), K.and.r(t32, t29, cc)), K.and.i(t28, Bool.and(A.when.alive(q, w, ds), t31), K.and.l(t28, t27, aa), K.and.i(A.when.alive(q, w, ds), t31, St.when.in(q, A.Term.alive(w, ds, Nil{}), good.a(w, ds, gy)), K.and.r(A.when.alive(q, v, ds), t31, K.and.r(t28, t27, aa)))))
    case St.Step.unlet{+q, +v, +f, _, _, +et0, +eu}:
      -t37 = Th.Term.is_closed(f, 1n)
      +t36 = Th.Term.is_closed(v, 0n)
      +t35 = Te.allows.uses(q, f)
      +t34: Bk.Term = Bk.Term.Let{q, v, f}
      -t33 = Bool.and(A.when.alive(q, v, ds), alive.of2(f, ds))
      +et = {Equal.trans(Bk.Term, t, t0, t34, st, et0) : {t == t34 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t34, ds))}
      +cc = {good.c(t34, ds, gl) : K.Yes(Bool.and(t36, t37))}
      +aa = {good.a(t34, ds, gl) : K.Yes(Bool.and(t35, t33))}
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, v), eu) : K.Yes(Term.good(_, ds))
      good.inst(q, f, v, ds, K.and.r(t36, t37, cc), K.and.l(t36, t37, cc), K.and.l(t35, t33, aa), K.and.r(A.when.alive(q, v, ds), alive.of2(f, ds), K.and.r(t35, t33, aa)), K.and.l(A.when.alive(q, v, ds), alive.of2(f, ds), K.and.r(t35, t33, aa)))
    case St.Step.tup_a{+q, +a, +c, +b, +hq, s, +et0, +eu}:
      -t40 = Th.Term.is_closed(b, 0n)
      -t39 = A.Term.alive(b, ds, Nil{})
      +t38: Bk.Term = Bk.Term.Tup{q, a, b}
      +et = {Equal.trans(Bk.Term, t, t0, t38, st, et0) : {t == t38 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t38, ds))}
      +cc = {good.c(t38, ds, gl) : K.Yes(and.is_closed(a, b))}
      +aa = {good.a(t38, ds, gl) : K.Yes(and.alive2(q, a, ds, b))}
      +gy = {step.keeps(ds, book, a, c, s, a, {==}, good.of(a, ds, K.and.l(Th.Term.is_closed(a, 0n), t40, cc), St.when.on(q, A.Term.alive(a, ds, Nil{}), hq, K.and.l(A.when.alive(q, a, ds), t39, aa)))) : K.Yes(Term.good(c, ds))}
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, c, b}, eu) : K.Yes(Term.good(_, ds))
      good.of(Bk.Term.Tup{q, c, b}, ds, K.and.i(Th.Term.is_closed(c, 0n), t40, good.c(c, ds, gy), K.and.r(Th.Term.is_closed(a, 0n), t40, cc)), K.and.i(A.when.alive(q, c, ds), t39, St.when.in(q, A.Term.alive(c, ds, Nil{}), good.a(c, ds, gy)), K.and.r(A.when.alive(q, a, ds), t39, aa)))
    case St.Step.tup_b{+q, +a, +b, +c, _, s, +et0, +eu}:
      +t42 = Th.Term.is_closed(a, 0n)
      +t41: Bk.Term = Bk.Term.Tup{q, a, b}
      +et = {Equal.trans(Bk.Term, t, t0, t41, st, et0) : {t == t41 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t41, ds))}
      +cc = {good.c(t41, ds, gl) : K.Yes(and.is_closed(a, b))}
      +aa = {good.a(t41, ds, gl) : K.Yes(and.alive2(q, a, ds, b))}
      +gy = {step.keeps(ds, book, b, c, s, b, {==}, good.of(b, ds, K.and.r(t42, Th.Term.is_closed(b, 0n), cc), K.and.r(A.when.alive(q, a, ds), A.Term.alive(b, ds, Nil{}), aa))) : K.Yes(Term.good(c, ds))}
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a, c}, eu) : K.Yes(Term.good(_, ds))
      good.of(Bk.Term.Tup{q, a, c}, ds, K.and.i(t42, Th.Term.is_closed(c, 0n), K.and.l(t42, Th.Term.is_closed(b, 0n), cc), good.c(c, ds, gy)), K.and.i(A.when.alive(q, a, ds), A.Term.alive(c, ds, Nil{}), K.and.l(A.when.alive(q, a, ds), A.Term.alive(b, ds, Nil{}), aa), good.a(c, ds, gy)))
    case St.Step.rwt{+e, +c, +P, +f, s, +et0, +eu}:
      +t48 = A.Term.alive(e, ds, Nil{})
      +t47: Bk.Term = Bk.Term.Rwt{e, P, f}
      -t46 = A.Term.alive(f, ds, Nil{})
      -t45 = Th.Term.is_closed(f, 0n)
      +t44 = Th.Term.is_closed(e, 0n)
      +t43 = Th.Term.is_closed(P, 2n)
      +et = {Equal.trans(Bk.Term, t, t0, t47, st, et0) : {t == t47 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t47, ds))}
      +cc = {good.c(t47, ds, gl) : K.Yes(Bool.and(Bool.and(t44, t43), t45))}
      +aa = {good.a(t47, ds, gl) : K.Yes(Bool.and(t48, t46))}
      +gy = {step.keeps(ds, book, e, c, s, e, {==}, good.of(e, ds, K.and.l(t44, t43, K.and.l(Bool.and(t44, t43), t45, cc)), K.and.l(t48, t46, aa))) : K.Yes(Term.good(c, ds))}
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{c, P, f}, eu) : K.Yes(Term.good(_, ds))
      good.of(Bk.Term.Rwt{c, P, f}, ds, K.and.i(Bool.and(Th.Term.is_closed(c, 0n), t43), t45, K.and.i(Th.Term.is_closed(c, 0n), t43, good.c(c, ds, gy), K.and.r(t44, t43, K.and.l(Bool.and(t44, t43), t45, cc))), K.and.r(Bool.and(t44, t43), t45, cc)), K.and.i(A.Term.alive(c, ds, Nil{}), t46, good.a(c, ds, gy), K.and.r(t48, t46, aa)))
    case St.Step.cast{+P, +f, +et0, +eu}:
      +t49: Bk.Term = Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}
      +et = {Equal.trans(Bk.Term, t, t0, t49, st, et0) : {t == t49 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t49, ds))}
      +cc = {good.c(t49, ds, gl) : K.Yes(Bool.and(Bool.and(Th.Term.is_closed(Bk.Term.Rfl{}, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n)))}
      +aa = {good.a(t49, ds, gl) : K.Yes(Bool.and(A.Term.alive(Bk.Term.Rfl{}, ds, Nil{}), A.Term.alive(f, ds, Nil{})))}
      %Equal.sym(Bk.Term, u, f, eu) : K.Yes(Term.good(_, ds))
      good.of(f, ds, K.and.r(Bool.and(Th.Term.is_closed(Bk.Term.Rfl{}, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), cc), K.and.r(A.Term.alive(Bk.Term.Rfl{}, ds, Nil{}), A.Term.alive(f, ds, Nil{}), aa))
    case St.Step.min_a{+a, +c, +b, s, +et0, +eu}:
      -t53 = Th.Term.is_closed(b, 0n)
      +t52 = A.Term.alive(a, ds, Nil{})
      +t51: Bk.Term = Bk.Term.Min{a, b}
      -t50 = A.Term.alive(b, ds, Nil{})
      +et = {Equal.trans(Bk.Term, t, t0, t51, st, et0) : {t == t51 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t51, ds))}
      +cc = {good.c(t51, ds, gl) : K.Yes(and.is_closed(a, b))}
      +aa = {good.a(t51, ds, gl) : K.Yes(Bool.and(t52, t50))}
      +gy = {step.keeps(ds, book, a, c, s, a, {==}, good.of(a, ds, K.and.l(Th.Term.is_closed(a, 0n), t53, cc), K.and.l(t52, t50, aa))) : K.Yes(Term.good(c, ds))}
      %Equal.sym(Bk.Term, u, Bk.Term.Min{c, b}, eu) : K.Yes(Term.good(_, ds))
      good.of(Bk.Term.Min{c, b}, ds, K.and.i(Th.Term.is_closed(c, 0n), t53, good.c(c, ds, gy), K.and.r(Th.Term.is_closed(a, 0n), t53, cc)), K.and.i(A.Term.alive(c, ds, Nil{}), t50, good.a(c, ds, gy), K.and.r(t52, t50, aa)))
    case St.Step.min_b{+a, +b, +c, _, s, +et0, +eu}:
      +t57 = Th.Term.is_closed(a, 0n)
      -t56 = A.Term.alive(b, ds, Nil{})
      +t55: Bk.Term = Bk.Term.Min{a, b}
      +t54 = A.Term.alive(a, ds, Nil{})
      +et = {Equal.trans(Bk.Term, t, t0, t55, st, et0) : {t == t55 : Bk.Term}}
      +gl = {(%et : K.Yes(Term.good(_, ds)); gt) : K.Yes(Term.good(t55, ds))}
      +cc = {good.c(t55, ds, gl) : K.Yes(and.is_closed(a, b))}
      +aa = {good.a(t55, ds, gl) : K.Yes(Bool.and(t54, t56))}
      +gy = {step.keeps(ds, book, b, c, s, b, {==}, good.of(b, ds, K.and.r(t57, Th.Term.is_closed(b, 0n), cc), K.and.r(t54, t56, aa))) : K.Yes(Term.good(c, ds))}
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a, c}, eu) : K.Yes(Term.good(_, ds))
      good.of(Bk.Term.Min{a, c}, ds, K.and.i(t57, Th.Term.is_closed(c, 0n), K.and.l(t57, Th.Term.is_closed(b, 0n), cc), good.c(c, ds, gy)), K.and.i(t54, A.Term.alive(c, ds, Nil{}), K.and.l(t54, t56, aa), good.a(c, ds, gy)))
    case St.Step.meet{_, _, +p, +q, _, _, _, +eu}:
      %Equal.sym(Bk.Term, u, Te.Lab.name(p, q), eu) : K.Yes(Term.good(_, ds))
      {==}

# The claim
# ---------

def live.good(+ds: List<&2, Bk.Def>, +t: Bk.Term, +h: K.Yes(Cl.Term.is_live(ds, t))) -> K.Yes(Term.good(t, ds)):
  -t1 = Lv.Term.live(t, Lv.Guard{ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}}, True{})
  +l = {K.and.r(Th.Term.is_closed(t, 0n), t1, h) : K.Yes(t1)}
  good.of(t, ds, K.and.l(Th.Term.is_closed(t, 0n), t1, h),
    live.alive(t, ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}, True{}, Nil{}, {==}, live.headed(t, ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}, l), l))

def good.live(+ds: List<&2, Bk.Def>, +t: Bk.Term, +h: K.Yes(Term.good(t, ds))) -> K.Yes(Cl.Term.is_live(ds, t)):
  K.and.i(Th.Term.is_closed(t, 0n), Lv.Term.live(t, Lv.Guard{ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}}, True{}), good.c(t, ds, h), alive.live(t, ds, Nil{}, Nil{}, Nil{}, True{}, Nil{}, good.a(t, ds, h)))

def keeps_live() -> Cl.Claim.keeps_live():
  +ds => book => +t => +u => live => step => good.live(ds, u, step.keeps(ds, book, t, u, St.step_rel(ds, t, u, step), t, {==}, live.good(ds, t, live)))
