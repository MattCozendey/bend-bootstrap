import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Book/proofs/view_term.bend as Vt
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ./subst.bend as S
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_live_steps.bend as St

# A step keeps a closed live term closed and live
# ===============================================
#
# Lean: ev and pars_closed (bend/bend2/bendtt.lean). The live check is turned into alive
# (src/Theory/proofs/run_live_alive.bend), a step keeps alive, and alive is turned back.

# The live check gives alive
# --------------------------

# a term whose head is a def names one of the book
def Head.has(h: Bk.Term, +ds: List<&2, Bk.Def>) -> Bool:
  match h:
    case Bk.Term.Ref{k}: A.Book.has(ds, k)
    case _: True{}

def Term.headed(t: Bk.Term, +ds: List<&2, Bk.Def>) -> Bool:
  Head.has(Ev.Term.head(t), ds)

def Guard.book(g: Lv.Guard) -> List<&2, Bk.Def>:
  match g:
    case Lv.Guard{ds, _, _, _, _}: ds

def called.some(m: Maybe<&2, Nat>, -self: Nat, -f: Unit -> Cmp, h: {Lv.Term.called.at(m, self, f) == True{} : Bool}) -> {K.Maybe.is(Nat, m) == True{} : Bool}:
  match m:
    case Some{_}: {==}
    case None{}: h

def called.has(hd: Bk.Term, +ds: List<&2, Bk.Def>, -self: Nat, -cols: List<&2, Bool>, -tags: List<&2, Maybe<&2, Lv.Piece>>, -hits: List<&2, Lv.Hit>, -xs: List<&2, Ev.Arg>, h: {Lv.Term.called.head(hd, xs, Lv.Guard{ds, self, cols, tags, hits}) == True{} : Bool}) -> {Head.has(hd, ds) == True{} : Bool}:
  Vt.term.at.f(1n, Bool, hd, u => Head.has(u, ds), _ => True{}, u => r => @h0: {Lv.Term.called.head(u, xs, Lv.Guard{ds, self, cols, tags, hits}) == True{} : Bool} -> {r == True{} : Bool}, _ => _ => {==}, {==}, k => h0 => called.some(Lv.Book.index(ds, k), self, u => Lv.Arg.descend(xs, Lv.Guard{ds, self, cols, tags, hits}, 0n), h0))(h)

def live.headed(t: Bk.Term, +ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +h: {Lv.Term.live(t, Lv.Guard{ds, self, cols, tags, hits}, True{}) == True{} : Bool}) -> {Term.headed(t, ds) == True{} : Bool}:
  Vt.term.at.f2(1n, 8n, Bool, t, u => Term.headed(u, ds), _ => True{}, u => r => @+h0: {Lv.Term.live(u, Lv.Guard{ds, self, cols, tags, hits}, True{}) == True{} : Bool} -> {r == True{} : Bool}, _ => _ => {==}, {==}, z0 => h0 => called.has(Bk.Term.Ref{z0}, ds, self, cols, tags, hits, Nil{}, h0), z0 => z1 => z2 => h0 => called.has(Ev.Term.head(z1), ds, self, cols, tags, hits, Ev.Term.args(Bk.Term.App{z0, z1, z2}, Nil{}), K.and.l(Lv.Bool.or_else(Bool.not(True{}), u => Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, Bk.Term.App{z0, z1, z2})), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{}), K.and.l(Bool.and(Lv.Bool.or_else(Bool.not(True{}), u => Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, Bk.Term.App{z0, z1, z2})), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})), h0))))(h)

def when.of(q: Bk.Quan, -a: Bool, -b: Bool, h: {Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => a) == True{} : Bool}, f: @+y: {a == True{} : Bool} -> {b == True{} : Bool}) -> {A.Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: f(h)
    case Bk.Quan.Q2{}: f(h)

def when.to(q: Bk.Quan, -a: Bool, -b: Bool, h: {A.Quan.when(q, a) == True{} : Bool}, f: @y: {a == True{} : Bool} -> {b == True{} : Bool}) -> {Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: f(h)
    case Bk.Quan.Q2{}: f(h)

# a term that passes the live check is alive
def live.alive(+t: Bk.Term, +ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +top: Bool, +G: List<&2, Bool>, +a: {A.Flags.all(G) == True{} : Bool}, +hd: {Term.headed(t, ds) == True{} : Bool}, +h: {Lv.Term.live(t, Lv.Guard{ds, self, cols, tags, hits}, top) == True{} : Bool}) -> {A.Term.alive(t, ds, G) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}: A.all.at(G, z0, a)
    case Bk.Term.Ref{+z0}: hd
    case Bk.Term.Ann{+z0, +z1}: live.alive(z0, ds, self, cols, tags, hits, True{}, G, a, live.headed(z0, ds, self, cols, tags, hits, h), h)
    case Bk.Term.Let{+z0, +z1, +z2}: K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(A.Quan.when(z0, A.Term.alive(z1, ds, G)), A.Term.alive(z2, ds, Con{True{}, G})), K.and.l(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{})), K.and.l(Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}))), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Con{None{}, tags}, hits}, True{}), h)), K.and.i(A.Quan.when(z0, A.Term.alive(z1, ds, G)), A.Term.alive(z2, ds, Con{True{}, G}), when.of(z0, Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}), A.Term.alive(z1, ds, G), K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{})), K.and.l(Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}))), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Con{None{}, tags}, hits}, True{}), h)), +y => live.alive(z1, ds, self, cols, tags, hits, True{}, G, a, live.headed(z1, ds, self, cols, tags, hits, y), y)), live.alive(z2, ds, self, cols, Con{None{}, tags}, hits, True{}, Con{True{}, G}, a, live.headed(z2, ds, self, cols, Con{None{}, tags}, hits, K.and.r(Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}))), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Con{None{}, tags}, hits}, True{}), h)), K.and.r(Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}))), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Con{None{}, tags}, hits}, True{}), h))))
    case Bk.Term.Typ{+z0}: {==}
    case Bk.Term.Min{+z0, +z1}: K.and.i(A.Term.alive(z0, ds, G), A.Term.alive(z1, ds, G), live.alive(z0, ds, self, cols, tags, hits, True{}, G, a, live.headed(z0, ds, self, cols, tags, hits, K.and.l(Lv.Term.live(z0, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)), K.and.l(Lv.Term.live(z0, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)), live.alive(z1, ds, self, cols, tags, hits, True{}, G, a, live.headed(z1, ds, self, cols, tags, hits, K.and.r(Lv.Term.live(z0, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)), K.and.r(Lv.Term.live(z0, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)))
    case Bk.Term.All{+z0, +z1, +z2}: {==}
    case Bk.Term.Lam{+z0, +z1}: K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), A.Term.alive(z1, ds, Con{True{}, G}), K.and.l(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Lv.Term.live(z1, Lv.Guard{ds, self, cols, Con{None{}, tags}, hits}, True{}), h), live.alive(z1, ds, self, cols, Con{None{}, tags}, hits, True{}, Con{True{}, G}, a, live.headed(z1, ds, self, cols, Con{None{}, tags}, hits, K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Lv.Term.live(z1, Lv.Guard{ds, self, cols, Con{None{}, tags}, hits}, True{}), h)), K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Lv.Term.live(z1, Lv.Guard{ds, self, cols, Con{None{}, tags}, hits}, True{}), h)))
    case Bk.Term.App{+z0, +z1, +z2}: K.and.i(A.Term.alive(z1, ds, G), A.Quan.when(z0, A.Term.alive(z2, ds, G)), live.alive(z1, ds, self, cols, tags, hits, False{}, G, a, hd, K.and.r(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, Bk.Term.App{z0, z1, z2})), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{}), K.and.l(Bool.and(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, Bk.Term.App{z0, z1, z2})), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})), h))), when.of(z0, Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), A.Term.alive(z2, ds, G), K.and.r(Bool.and(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, Bk.Term.App{z0, z1, z2})), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})), h), +y => live.alive(z2, ds, self, cols, tags, hits, True{}, G, a, live.headed(z2, ds, self, cols, tags, hits, y), y)))
    case Bk.Term.Sig{+z0, +z1, +z2}: {==}
    case Bk.Term.Tup{+z0, +z1, +z2}: K.and.i(A.Quan.when(z0, A.Term.alive(z1, ds, G)), A.Term.alive(z2, ds, G), when.of(z0, Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}), A.Term.alive(z1, ds, G), K.and.l(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{})), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h), +y => live.alive(z1, ds, self, cols, tags, hits, True{}, G, a, live.headed(z1, ds, self, cols, tags, hits, y), y)), live.alive(z2, ds, self, cols, tags, hits, True{}, G, a, live.headed(z2, ds, self, cols, tags, hits, K.and.r(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{})), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)), K.and.r(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{})), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)))
    case Bk.Term.Prj{+z0}: live.alive(z0, ds, self, cols, tags, hits, True{}, G, a, live.headed(z0, ds, self, cols, tags, hits, h), h)
    case Bk.Term.Enu{+z0}: {==}
    case Bk.Term.Lab{+z0}: {==}
    case Bk.Term.Mat{+z0, +z1, +z2}: K.and.i(A.Term.alive(z1, ds, G), A.Term.alive(z2, ds, G), live.alive(z1, ds, self, cols, tags, hits, True{}, G, a, live.headed(z1, ds, self, cols, tags, hits, K.and.l(Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)), K.and.l(Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)), live.alive(z2, ds, self, cols, tags, hits, True{}, G, a, live.headed(z2, ds, self, cols, tags, hits, K.and.r(Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)), K.and.r(Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)))
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{+z0, +z1, +z2}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}: K.and.i(A.Term.alive(z0, ds, G), A.Term.alive(z2, ds, G), live.alive(z0, ds, self, cols, tags, hits, True{}, G, a, live.headed(z0, ds, self, cols, tags, hits, K.and.l(Lv.Term.live(z0, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)), K.and.l(Lv.Term.live(z0, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)), live.alive(z2, ds, self, cols, tags, hits, True{}, G, a, live.headed(z2, ds, self, cols, tags, hits, K.and.r(Lv.Term.live(z0, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)), K.and.r(Lv.Term.live(z0, Lv.Guard{ds, self, cols, tags, hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{}), h)))

def live.alive.at(+t: Bk.Term, g: Lv.Guard, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, a: {A.Flags.all(G) == True{} : Bool}, e: {Guard.book(g) == ds : List<&2, Bk.Def>}, +h: {Lv.Term.live(t, g, True{}) == True{} : Bool}) -> {A.Term.alive(t, ds, G) == True{} : Bool}:
  match g:
    case Lv.Guard{+es, +self, +cols, +tags, +hits}: (%e : {A.Term.alive(t, _, G) == True{} : Bool}; live.alive(t, es, self, cols, tags, hits, True{}, G, a, live.headed(t, es, self, cols, tags, hits, h), h))

# Case trees
# ----------

def book.next(g: Lv.Guard, ps: List<&2, Maybe<&2, Lv.Piece>>, -l: Bool, -ds: List<&2, Bk.Def>, e: {Guard.book(g) == ds : List<&2, Bk.Def>}) -> {Guard.book(Lv.Next.guard(Lv.Guard.next(g, ps, l))) == ds : List<&2, Bk.Def>}:
  match g ps:
    case Lv.Guard{_, _, _, _, _} Nil{}: e
    case Lv.Guard{_, _, _, _, _} Con{_, _}: e

def book.bind(g: Lv.Guard, -p: Maybe<&2, Lv.Piece>, -ds: List<&2, Bk.Def>, e: {Guard.book(g) == ds : List<&2, Bk.Def>}) -> {Guard.book(Lv.Guard.bind(g, p)) == ds : List<&2, Bk.Def>}:
  match g:
    case Lv.Guard{_, _, _, _, _}: e

def book.hit(g: Lv.Guard, p: Maybe<&2, Lv.Piece>, -k: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>, e: {Guard.book(g) == ds : List<&2, Bk.Def>}) -> {Guard.book(Lv.Guard.hit(g, p, k)) == ds : List<&2, Bk.Def>}:
  match g p:
    case Lv.Guard{_, _, _, _, _} None{}: e
    case Lv.Guard{_, _, _, _, _} Some{Lv.Piece{_, _}}: e

def when.in(q: Bk.Quan, -b: Bool, h: {b == True{} : Bool}) -> {A.Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: h
    case Bk.Quan.Q2{}: h

def tree.app(b: Bool, +q: Bk.Quan, +f: Bk.Term, +v: Nat, +g: Lv.Guard, +ps: List<&2, Maybe<&2, Lv.Piece>>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, a: {A.Flags.all(G) == True{} : Bool}, e: {Guard.book(g) == ds : List<&2, Bk.Def>}, h: {Lv.Term.tree.app(b, u => Lv.Term.tree(f, g, Con{Lv.Tags.at(Lv.Guard.tags(g), v), ps}), u => Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{v}}, g, True{})) == True{} : Bool}, av: {A.Flags.at(G, v) == True{} : Bool}, r: @y: {Lv.Term.tree(f, g, Con{Lv.Tags.at(Lv.Guard.tags(g), v), ps}) == True{} : Bool} -> {A.Term.alive(f, ds, G) == True{} : Bool}) -> {A.Term.alive(Bk.Term.App{q, f, Bk.Term.Var{v}}, ds, G) == True{} : Bool}:
  match b:
    case True{}: K.and.i(A.Term.alive(f, ds, G), A.Quan.when(q, A.Flags.at(G, v)), r(h), when.in(q, A.Flags.at(G, v), av))
    case False{}: live.alive.at(Bk.Term.App{q, f, Bk.Term.Var{v}}, g, ds, G, a, e, h)

def tree.alive.lam(+q: Bk.Quan, +f: Bk.Term, +g: Lv.Guard, +ps: List<&2, Maybe<&2, Lv.Piece>>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +a: {A.Flags.all(G) == True{} : Bool}, +e: {Guard.book(g) == ds : List<&2, Bk.Def>}, +h: {Lv.Term.tree(Bk.Term.Lam{q, f}, g, ps) == True{} : Bool}, ih: @+g0: Lv.Guard -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> @+ds0: List<&2, Bk.Def> -> @+G0: List<&2, Bool> -> @+a0: {A.Flags.all(G0) == True{} : Bool} -> @+e0: {Guard.book(g0) == ds0 : List<&2, Bk.Def>} -> @+h0: {Lv.Term.tree(f, g0, ps0) == True{} : Bool} -> {A.Term.alive(f, ds0, G0) == True{} : Bool}) -> {A.Term.alive(Bk.Term.Lam{q, f}, ds, G) == True{} : Bool}:
  +n = {Lv.Guard.next(g, ps, Ev.Quan.live(q)) : Lv.Next}
  +al = {Lv.Quan.allows(q, Lv.Term.uses(f, 0n)) : Bool}
  +tr = {Lv.Term.tree(f, Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n)), Lv.Next.rest(n)) : Bool}
  K.and.i(al, A.Term.alive(f, ds, Con{True{}, G}), K.and.l(al, tr, h), ih(Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n)), Lv.Next.rest(n), ds, Con{True{}, G}, a, book.bind(Lv.Next.guard(n), Lv.Next.tag(n), ds, book.next(g, ps, Ev.Quan.live(q), ds, e)), K.and.r(al, tr, h)))

def tree.alive.app(+q: Bk.Quan, +f: Bk.Term, x: Bk.Term, +g: Lv.Guard, +ps: List<&2, Maybe<&2, Lv.Piece>>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +a: {A.Flags.all(G) == True{} : Bool}, +e: {Guard.book(g) == ds : List<&2, Bk.Def>}, +h: {Lv.Term.tree(Bk.Term.App{q, f, x}, g, ps) == True{} : Bool}, ih: @+g0: Lv.Guard -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> @+ds0: List<&2, Bk.Def> -> @+G0: List<&2, Bool> -> @+a0: {A.Flags.all(G0) == True{} : Bool} -> @+e0: {Guard.book(g0) == ds0 : List<&2, Bk.Def>} -> @+h0: {Lv.Term.tree(f, g0, ps0) == True{} : Bool} -> {A.Term.alive(f, ds0, G0) == True{} : Bool}) -> {A.Term.alive(Bk.Term.App{q, f, x}, ds, G) == True{} : Bool}:
  Vt.term.at.f(0n, Bool, x, v => Lv.Term.tree(Bk.Term.App{q, f, v}, g, ps), v => Lv.Term.live(Bk.Term.App{q, f, v}, g, True{}), v => r => @+h0: {r == True{} : Bool} -> {A.Term.alive(Bk.Term.App{q, f, v}, ds, G) == True{} : Bool}, v => h0 => live.alive.at(Bk.Term.App{q, f, v}, g, ds, G, a, e, h0), {==}, w0 => h0 => tree.app(Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{w0}}), q, f, w0, g, ps, ds, G, a, e, h0, A.all.at(G, w0, a), y => ih(g, Con{Lv.Tags.at(Lv.Guard.tags(g), w0), ps}, ds, G, a, e, y)))(h)

def tree.alive.prj(+f: Bk.Term, +g: Lv.Guard, +ps: List<&2, Maybe<&2, Lv.Piece>>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +a: {A.Flags.all(G) == True{} : Bool}, +e: {Guard.book(g) == ds : List<&2, Bk.Def>}, +h: {Lv.Term.tree(Bk.Term.Prj{f}, g, ps) == True{} : Bool}, ih: @+g0: Lv.Guard -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> @+ds0: List<&2, Bk.Def> -> @+G0: List<&2, Bool> -> @+a0: {A.Flags.all(G0) == True{} : Bool} -> @+e0: {Guard.book(g0) == ds0 : List<&2, Bk.Def>} -> @+h0: {Lv.Term.tree(f, g0, ps0) == True{} : Bool} -> {A.Term.alive(f, ds0, G0) == True{} : Bool}) -> {A.Term.alive(Bk.Term.Prj{f}, ds, G) == True{} : Bool}:
  +n = {Lv.Guard.next(g, ps, True{}) : Lv.Next}
  ih(Lv.Next.guard(n), Con{Lv.Piece.field(Lv.Next.tag(n), False{}), Con{Lv.Piece.field(Lv.Next.tag(n), True{}), Lv.Next.rest(n)}}, ds, G, a, book.next(g, ps, True{}, ds, e), h)

def tree.alive.mat(+k: List<&2, Word(8n)>, +f: Bk.Term, +m: Bk.Term, +g: Lv.Guard, +ps: List<&2, Maybe<&2, Lv.Piece>>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +a: {A.Flags.all(G) == True{} : Bool}, +e: {Guard.book(g) == ds : List<&2, Bk.Def>}, +h: {Lv.Term.tree(Bk.Term.Mat{k, f, m}, g, ps) == True{} : Bool}, ihf: @+g0: Lv.Guard -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> @+ds0: List<&2, Bk.Def> -> @+G0: List<&2, Bool> -> @+a0: {A.Flags.all(G0) == True{} : Bool} -> @+e0: {Guard.book(g0) == ds0 : List<&2, Bk.Def>} -> @+h0: {Lv.Term.tree(f, g0, ps0) == True{} : Bool} -> {A.Term.alive(f, ds0, G0) == True{} : Bool}, ihm: @+g0: Lv.Guard -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> @+ds0: List<&2, Bk.Def> -> @+G0: List<&2, Bool> -> @+a0: {A.Flags.all(G0) == True{} : Bool} -> @+e0: {Guard.book(g0) == ds0 : List<&2, Bk.Def>} -> @+h0: {Lv.Term.tree(m, g0, ps0) == True{} : Bool} -> {A.Term.alive(m, ds0, G0) == True{} : Bool}) -> {A.Term.alive(Bk.Term.Mat{k, f, m}, ds, G) == True{} : Bool}:
  +n = {Lv.Guard.next(g, ps, True{}) : Lv.Next}
  +t1 = {Lv.Term.tree(f, Lv.Guard.hit(Lv.Next.guard(n), Lv.Next.tag(n), k), Lv.Next.rest(n)) : Bool}
  +t2 = {Lv.Term.tree(m, Lv.Next.guard(n), Con{Lv.Next.tag(n), Lv.Next.rest(n)}) : Bool}
  +en = {book.next(g, ps, True{}, ds, e) : {Guard.book(Lv.Next.guard(n)) == ds : List<&2, Bk.Def>}}
  K.and.i(A.Term.alive(f, ds, G), A.Term.alive(m, ds, G), ihf(Lv.Guard.hit(Lv.Next.guard(n), Lv.Next.tag(n), k), Lv.Next.rest(n), ds, G, a, book.hit(Lv.Next.guard(n), Lv.Next.tag(n), k, ds, en), K.and.l(t1, t2, h)), ihm(Lv.Next.guard(n), Con{Lv.Next.tag(n), Lv.Next.rest(n)}, ds, G, a, en, K.and.r(t1, t2, h)))

# a case tree that passes the live check is alive
def tree.alive(+t: Bk.Term, +g: Lv.Guard, +ps: List<&2, Maybe<&2, Lv.Piece>>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +a: {A.Flags.all(G) == True{} : Bool}, +e: {Guard.book(g) == ds : List<&2, Bk.Def>}, +h: {Lv.Term.tree(t, g, ps) == True{} : Bool}) -> {A.Term.alive(t, ds, G) == True{} : Bool}:
  Vt.term.walk_ind(~Lv.Guard -> List<&2, Maybe<&2, Lv.Piece>> -> Bool, ~(u => g0 => ps0 => Lv.Term.tree(u, g0, ps0)), ~(u => g0 => _ => Lv.Term.live(u, g0, True{})), ~(u => r => @+g0: Lv.Guard -> @+ps0: List<&2, Maybe<&2, Lv.Piece>> -> @+ds0: List<&2, Bk.Def> -> @+G0: List<&2, Bool> -> @+a0: {A.Flags.all(G0) == True{} : Bool} -> @+e0: {Guard.book(g0) == ds0 : List<&2, Bk.Def>} -> @+h0: {r(g0, ps0) == True{} : Bool} -> {A.Term.alive(u, ds0, G0) == True{} : Bool}), ~(u => g0 => _ => ds0 => G0 => a0 => e0 => h0 => live.alive.at(u, g0, ds0, G0, a0, e0, h0)), ~{==}, ~(z0 => z1 => ih => g0 => ps0 => ds0 => G0 => a0 => e0 => h0 => tree.alive.lam(z0, z1, g0, ps0, ds0, G0, a0, e0, h0, ih)), ~(z0 => z1 => z2 => ih => g0 => ps0 => ds0 => G0 => a0 => e0 => h0 => tree.alive.app(z0, z1, z2, g0, ps0, ds0, G0, a0, e0, h0, ih)), ~(z0 => ih => g0 => ps0 => ds0 => G0 => a0 => e0 => h0 => tree.alive.prj(z0, g0, ps0, ds0, G0, a0, e0, h0, ih)), ~(z0 => z1 => z2 => ihf => ihm => g0 => ps0 => ds0 => G0 => a0 => e0 => h0 => tree.alive.mat(z0, z1, z2, g0, ps0, ds0, G0, a0, e0, h0, ihf, ihm)), ~(_ => _ => _ => _ => _ => _ => _ => {==}), t)(g, ps, ds, G, a, e, h)

# Alive gives the live check
# --------------------------

def index.below(m: Maybe<&2, Nat>, n: Nat) -> Bool:
  match m:
    case None{}: False{}
    case Some{i}: Nat.is_lt(i, n)

def index.if(b: Bool, m: Maybe<&2, Nat>, -n: Nat, h: {K.Maybe.is(Nat, Lv.Book.index.if(b, m)) == True{} : Bool}, r: @y: {K.Maybe.is(Nat, m) == True{} : Bool} -> {index.below(m, n) == True{} : Bool}) -> {index.below(Lv.Book.index.if(b, m), 1n+n) == True{} : Bool}:
  match b m:
    case True{} None{}: {==}
    case True{} Some{_}: {==}
    case False{} None{}: h
    case False{} Some{i}: r({==})

# the index of a name is below the length of the book
def index.lt(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: {A.Book.has(ds, k) == True{} : Bool}) -> {index.below(Lv.Book.index(ds, k), List.length(&2, Bk.Def, ds)) == True{} : Bool}:
  match ds:
    case Nil{}: h
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}: index.if(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k), List.length(&2, Bk.Def, rest), h, y => index.lt(rest, k, y))

def called.lt(m: Maybe<&2, Nat>, +n: Nat, -f: Unit -> Cmp, h: {index.below(m, n) == True{} : Bool}) -> {Lv.Term.called.at(m, n, f) == True{} : Bool}:
  match m:
    case None{}: h
    case Some{+i}: (%Equal.sym(Bool, Nat.is_lt(i, n), True{}, h) : {Lv.Bool.or_else(_, u => Lv.Term.called.own(Nat.is_eq(i, n), f)) == True{} : Bool}; {==})

def called.out(hd: Bk.Term, +ds: List<&2, Bk.Def>, -cols: List<&2, Bool>, -tags: List<&2, Maybe<&2, Lv.Piece>>, -hits: List<&2, Lv.Hit>, -xs: List<&2, Ev.Arg>, h: {Head.has(hd, ds) == True{} : Bool}) -> {Lv.Term.called.head(hd, xs, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}) == True{} : Bool}:
  Vt.term.at.f(1n, Bool, hd, u => Lv.Term.called.head(u, xs, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}), _ => True{}, u => r => @h0: {Head.has(u, ds) == True{} : Bool} -> {r == True{} : Bool}, _ => _ => {==}, {==}, k => h0 => called.lt(Lv.Book.index(ds, k), List.length(&2, Bk.Def, ds), u => Lv.Arg.descend(xs, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, 0n), index.lt(ds, k, h0)))(h)

def top.or(top: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Lv.Bool.or_else(Bool.not(top), u => b) == True{} : Bool}:
  match top:
    case True{}: h
    case False{}: {==}

def alive.headed.view(u: Bk.Term) -> List<&2, Bk.Def> -> Bool:
  ds0 =>
    Term.headed(u, ds0)

def alive.headed.Goal(u: Bk.Term, r: List<&2, Bk.Def> -> Bool) -> Type:
  @+ds0: List<&2, Bk.Def> -> @+G0: List<&2, Bool> -> @h0: {A.Term.alive(u, ds0, G0) == True{} : Bool} -> {r(ds0) == True{} : Bool}

def alive.headed.app(+z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  ih1: alive.headed.Goal(z1, alive.headed.view(z1)), ih2: alive.headed.Goal(z2, alive.headed.view(z2))) -> alive.headed.Goal(Bk.Term.App{z0, z1, z2}, alive.headed.view(Bk.Term.App{z0, z1, z2})):
  +ds0 => +G0 => h0 =>
    ih1(ds0, G0, K.and.l(A.Term.alive(z1, ds0, G0), A.Quan.when(z0, A.Term.alive(z2, ds0, G0)), h0))

def alive.headed(t: Bk.Term, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, h: {A.Term.alive(t, ds, G) == True{} : Bool}) -> {Term.headed(t, ds) == True{} : Bool}:
  Vt.term.vals_ind(~(List<&2, Bk.Def> -> Bool), ~alive.headed.view,
    ~(_ => _ => True{}), ~alive.headed.Goal,
    ~(_ => _ => _ => _ => {==}), ~{==},
    ~(_ => _ => _ => h0 => h0),
    ~alive.headed.app,
    ~(_ => _ => _ => _ => _ => _ => _ => _ => {==}), t)(ds, G, h)

def al.ds(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>))) -> List<&2, Bk.Def>: K.p2.fst(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>), p)
def al.cols(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>))) -> List<&2, Bool>: K.p2.fst(List<&2, Bool>, List<&2, Lv.Hit>, K.p2.snd(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>), p))
def al.hits(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>))) -> List<&2, Lv.Hit>: K.p2.snd(List<&2, Bool>, List<&2, Lv.Hit>, K.p2.snd(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>), p))
def al.tags(+q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>))) -> List<&2, Maybe<&2, Lv.Piece>>: K.p2.fst(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>), q)
def al.top(+q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>))) -> Bool: K.p2.fst(Bool, List<&2, Bool>, K.p2.snd(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>), q))
def al.g(+q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>))) -> List<&2, Bool>: K.p2.snd(Bool, List<&2, Bool>, K.p2.snd(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>), q))
def al.gd(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)), +ts: List<&2, Maybe<&2, Lv.Piece>>) -> Lv.Guard: Lv.Guard{al.ds(p), List.length(&2, Bk.Def, al.ds(p)), al.cols(p), ts, al.hits(p)}
def alive.live.Goal(p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)),
  q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)), s: Bk.Term) -> Type:
  @+h0: {A.Term.alive(s, al.ds(p), al.g(q)) == True{} : Bool} -> {Lv.Term.live(s, al.gd(p, al.tags(q)), al.top(q)) == True{} : Bool}

def alive.live.One(p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)),
  q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)), x: Bk.Term) -> Type:
  @+h0: {A.Term.alive(x, al.ds(p), al.g(q)) == True{} : Bool} -> {Lv.Term.live(x, al.gd(p, al.tags(q)), True{}) == True{} : Bool}

def alive.live.Both(p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)),
  q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)), x: Bk.Term, y: Bk.Term) -> Type:
  @+h0: {Bool.and(A.Term.alive(x, al.ds(p), al.g(q)), A.Term.alive(y, al.ds(p), al.g(q))) == True{} : Bool} -> {Bool.and(Lv.Term.live(x, al.gd(p, al.tags(q)), True{}), Lv.Term.live(y, al.gd(p, al.tags(q)), True{})) == True{} : Bool}

def alive.live.one(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)),
  +q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)), +x: Bk.Term,
  iha: @+env: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)) -> alive.live.Goal(p, env, x)) -> alive.live.One(p, q, x):
  +h0 =>
    iha((al.tags(q), (True{}, al.g(q))), h0)

def alive.live.both(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)),
  +q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)), +x: Bk.Term, +y: Bk.Term,
  iha: @+env: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)) -> alive.live.Goal(p, env, x),
  ihb: @+env: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)) -> alive.live.Goal(p, env, y)) -> alive.live.Both(p, q, x, y):
  +h0 =>
    A.and.map(A.Term.alive(x, al.ds(p), al.g(q)), A.Term.alive(y, al.ds(p), al.g(q)), Lv.Term.live(x, al.gd(p, al.tags(q)), True{}), Lv.Term.live(y, al.gd(p, al.tags(q)), True{}), h0, l => iha((al.tags(q), (True{}, al.g(q))), l), r => ihb((al.tags(q), (True{}, al.g(q))), r))

def alive.live.let(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)),
  +q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)), +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)) -> alive.live.Goal(p, env, z1),
  ihb: @+env: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)) -> alive.live.Goal(p, env, z2)) -> alive.live.Goal(p, q, Bk.Term.Let{z0, z1, z2}):
  +h0 =>
    +hr = K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(A.Quan.when(z0, A.Term.alive(z1, al.ds(p), al.g(q))), A.Term.alive(z2, al.ds(p), Con{True{}, al.g(q)})), h0)
    K.and.i(Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, al.gd(p, al.tags(q)), True{}))), Lv.Term.live(z2, al.gd(p, Con{None{}, al.tags(q)}), True{}), K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, al.gd(p, al.tags(q)), True{})), K.and.l(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(A.Quan.when(z0, A.Term.alive(z1, al.ds(p), al.g(q))), A.Term.alive(z2, al.ds(p), Con{True{}, al.g(q)})), h0), when.to(z0, A.Term.alive(z1, al.ds(p), al.g(q)), Lv.Term.live(z1, al.gd(p, al.tags(q)), True{}), K.and.l(A.Quan.when(z0, A.Term.alive(z1, al.ds(p), al.g(q))), A.Term.alive(z2, al.ds(p), Con{True{}, al.g(q)}), hr), y => iha((al.tags(q), (True{}, al.g(q))), y))), ihb((Con{None{}, al.tags(q)}, (True{}, Con{True{}, al.g(q)})), K.and.r(A.Quan.when(z0, A.Term.alive(z1, al.ds(p), al.g(q))), A.Term.alive(z2, al.ds(p), Con{True{}, al.g(q)}), hr)))

def alive.live.lam(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)),
  +q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)), +z0: Bk.Quan, +z1: Bk.Term,
  iha: @+env: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)) -> alive.live.Goal(p, env, z1)) -> alive.live.Goal(p, q, Bk.Term.Lam{z0, z1}):
  +h0 =>
    A.and.map(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), A.Term.alive(z1, al.ds(p), Con{True{}, al.g(q)}), Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Lv.Term.live(z1, al.gd(p, Con{None{}, al.tags(q)}), True{}), h0, l => l, r => iha((Con{None{}, al.tags(q)}, (True{}, Con{True{}, al.g(q)})), r))

def alive.live.app(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)),
  +q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)), +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)) -> alive.live.Goal(p, env, z1),
  ihb: @+env: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)) -> alive.live.Goal(p, env, z2)) -> alive.live.Goal(p, q, Bk.Term.App{z0, z1, z2}):
  +h0 =>
    A.and.map(A.Term.alive(z1, al.ds(p), al.g(q)), A.Quan.when(z0, A.Term.alive(z2, al.ds(p), al.g(q))), Bool.and(Lv.Bool.or_else(Bool.not(al.top(q)), u => Lv.Term.called(al.gd(p, al.tags(q)), Bk.Term.App{z0, z1, z2})), Lv.Term.live(z1, al.gd(p, al.tags(q)), False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, al.gd(p, al.tags(q)), True{})), h0, l => K.and.i(Lv.Bool.or_else(Bool.not(al.top(q)), u => Lv.Term.called(al.gd(p, al.tags(q)), Bk.Term.App{z0, z1, z2})), Lv.Term.live(z1, al.gd(p, al.tags(q)), False{}), top.or(al.top(q), Lv.Term.called(al.gd(p, al.tags(q)), Bk.Term.App{z0, z1, z2}), called.out(Ev.Term.head(z1), al.ds(p), al.cols(p), al.tags(q), al.hits(p), Ev.Term.args(Bk.Term.App{z0, z1, z2}, Nil{}), alive.headed(z1, al.ds(p), al.g(q), l))), iha((al.tags(q), (False{}, al.g(q))), l)), r => when.to(z0, A.Term.alive(z2, al.ds(p), al.g(q)), Lv.Term.live(z2, al.gd(p, al.tags(q)), True{}), r, y => ihb((al.tags(q), (True{}, al.g(q))), y)))

def alive.live.tup(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)),
  +q: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)), +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)) -> alive.live.Goal(p, env, z1),
  ihb: @+env: K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)) -> alive.live.Goal(p, env, z2)) -> alive.live.Goal(p, q, Bk.Term.Tup{z0, z1, z2}):
  +h0 =>
    A.and.map(A.Quan.when(z0, A.Term.alive(z1, al.ds(p), al.g(q))), A.Term.alive(z2, al.ds(p), al.g(q)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, al.gd(p, al.tags(q)), True{})), Lv.Term.live(z2, al.gd(p, al.tags(q)), True{}), h0, l => when.to(z0, A.Term.alive(z1, al.ds(p), al.g(q)), Lv.Term.live(z1, al.gd(p, al.tags(q)), True{}), l, y => iha((al.tags(q), (True{}, al.g(q))), y)), r => ihb((al.tags(q), (True{}, al.g(q))), r))

# an alive term passes the live check outside of the book
def alive.live(+t: Bk.Term, +ds: List<&2, Bk.Def>, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +top: Bool, +G: List<&2, Bool>, +h: {A.Term.alive(t, ds, G) == True{} : Bool}) -> {Lv.Term.live(t, Lv.Guard{ds, List.length(&2, Bk.Def, ds), cols, tags, hits}, top) == True{} : Bool}:
  Vt.term.live_ind(~K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bool>, List<&2, Lv.Hit>)), ~K.P2(List<&2, Maybe<&2, Lv.Piece>>, K.P2(Bool, List<&2, Bool>)),
    ~alive.live.Goal, ~(_ => _ => @+h0: {True{} == True{} : Bool} -> {True{} == True{} : Bool}), ~alive.live.One, ~alive.live.Both,
    ~(_ => _ => _ => {==}),
    ~(_ => _ => _ => _ => {==}),
    ~(p => q => z0 => h0 => top.or(al.top(q), Lv.Term.called(al.gd(p, al.tags(q)), Bk.Term.Ref{z0}), called.out(Bk.Term.Ref{z0}, al.ds(p), al.cols(p), al.tags(q), al.hits(p), Nil{}, h0))),
    ~alive.live.one, ~alive.live.both, ~alive.live.let, ~alive.live.lam, ~alive.live.app, ~alive.live.tup,
    t, (ds, (cols, hits)), (tags, (top, G)), {==}, h)

# Arguments
# ---------

# each argument is closed, and each live one is alive
def Args.good(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Ev.Arg{q, +x}, rest}: Bool.and(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))), Args.good(rest, ds))

# t is closed and alive
def Term.good(+t: Bk.Term, +ds: List<&2, Bk.Def>) -> Bool:
  Bool.and(Th.Term.is_closed(t, 0n), A.Term.alive(t, ds, Nil{}))

def good.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +h: {Term.good(f, ds) == True{} : Bool}, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, ax: {A.Quan.when(q, A.Term.alive(x, ds, Nil{})) == True{} : Bool}) -> {Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}:
  K.and.i(Bool.and(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n)), Bool.and(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))), K.and.i(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), K.and.l(Th.Term.is_closed(f, 0n), A.Term.alive(f, ds, Nil{}), h), cx), K.and.i(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), K.and.r(Th.Term.is_closed(f, 0n), A.Term.alive(f, ds, Nil{}), h), ax))

def good.spine(xs: List<&2, Ev.Arg>, +t: Bk.Term, +ds: List<&2, Bk.Def>, +h: {Term.good(t, ds) == True{} : Bool}, +g: {Args.good(xs, ds) == True{} : Bool}) -> {Term.good(Ev.Term.spine(xs, t), ds) == True{} : Bool}:
  match xs:
    case Nil{}: h
    case Con{Ev.Arg{+q, +x}, +rest}:
      +gx = {K.and.l(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))), Args.good(rest, ds), g) : {Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))) == True{} : Bool}}
      good.spine(rest, Bk.Term.App{q, t, x}, ds, good.app(q, t, x, ds, h, K.and.l(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), gx), K.and.r(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), gx)), K.and.r(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))), Args.good(rest, ds), g))

def good.args.Goal(u: Bk.Term, r: List<&2, Ev.Arg> -> List<&2, Ev.Arg>) -> Type:
  @+xs0: List<&2, Ev.Arg> -> @+ds0: List<&2, Bk.Def> -> @+c0: {Th.Term.is_closed(u, 0n) == True{} : Bool} -> @+a0: {A.Term.alive(u, ds0, Nil{}) == True{} : Bool} -> @+g0: {Args.good(xs0, ds0) == True{} : Bool} -> {Args.good(r(xs0), ds0) == True{} : Bool}

def good.args.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  ih: good.args.Goal(f, Ev.Term.args(f))) -> good.args.Goal(Bk.Term.App{q, f, x}, Ev.Term.args(Bk.Term.App{q, f, x})):
  +xs0 => +ds0 => +c0 => +a0 => +g0 =>
    ih(Con{Ev.Arg{q, x}, xs0}, ds0, K.and.l(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), c0), K.and.l(A.Term.alive(f, ds0, Nil{}), A.Quan.when(q, A.Term.alive(x, ds0, Nil{})), a0), K.and.i(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds0, Nil{}))), Args.good(xs0, ds0), K.and.i(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds0, Nil{})), K.and.r(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), c0), K.and.r(A.Term.alive(f, ds0, Nil{}), A.Quan.when(q, A.Term.alive(x, ds0, Nil{})), a0)), g0))

def good.args(t: Bk.Term, +xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +c: {Th.Term.is_closed(t, 0n) == True{} : Bool}, +a: {A.Term.alive(t, ds, Nil{}) == True{} : Bool}, +g: {Args.good(xs, ds) == True{} : Bool}) -> {Args.good(Ev.Term.args(t, xs), ds) == True{} : Bool}:
  Vt.term.app_ind(~(List<&2, Ev.Arg> -> List<&2, Ev.Arg>), ~Ev.Term.args,
    ~(_ => xs0 => xs0), ~good.args.Goal,
    ~(_ => _ => _ => _ => _ => g0 => g0), ~{==},
    ~good.args.app, t)(xs, ds, c, a, g)

# Walks
# -----

def binds.live(p: Bk.Quan, q: Bk.Quan, -x: Bk.Term, h: {Ev.Quan.binds(p, q, x) == True{} : Bool}) -> {Ev.Quan.live(p) == Ev.Quan.live(q) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}: h
    case Bk.Quan.Q0{} Bk.Quan.Q2{}: h
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: K.ff({True{} == False{} : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}: K.ff({True{} == False{} : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: {==}

def zero.is(n: Nat, h: {Nat.is_eq(n, 0n) == True{} : Bool}) -> {n == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: K.ff({1n+p == 0n : Nat}, h)

# the body of a binder is alive with its variable on only when the binder is live
def body.alive(p: Bk.Quan, +f: Bk.Term, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +u: {Lv.Quan.allows(p, Lv.Term.uses(f, 0n)) == True{} : Bool}, +h: {A.Term.alive(f, ds, Con{True{}, G}) == True{} : Bool}) -> {A.Term.alive(f, ds, Con{Ev.Quan.live(p), G}) == True{} : Bool}:
  match p:
    case Bk.Quan.Q0{}: A.alive_off(f, ds, Con{True{}, G}, 0n, zero.is(Lv.Term.uses(f, 0n), u), h)
    case Bk.Quan.Q1{}: h
    case Bk.Quan.Q2{}: h

def flag.when(q: Bk.Quan, -b: Bool, h: {A.Quan.when(q, b) == True{} : Bool}) -> {Sb.Flag.when(Ev.Quan.live(q), b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: h
    case Bk.Quan.Q2{}: h

def field.when(r: Bk.Quan, q: Bk.Quan, -b: Bool, hq: {Ev.Quan.live(q) == True{} : Bool}, h: {A.Quan.when(r, b) == True{} : Bool}) -> {A.Quan.when(Ev.Quan.fld(r, q), b) == True{} : Bool}:
  match r q:
    case Bk.Quan.Q0{} _: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: h
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: h
    case Bk.Quan.Q2{} _: h

# an entry whose flag is on is alive
def entry.alive(+e: List<&2, Bk.Term>, +i: Nat, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +c: {Sb.Env.closed(e) == True{} : Bool}, a: {Sb.Env.alive(e, ds, G) == True{} : Bool}, h: {A.Flags.at(G, i) == True{} : Bool}) -> {A.Term.alive(Ev.Env.sub(e, i), ds, Nil{}) == True{} : Bool}:
  %Equal.sym(Bk.Term, Ev.Env.sub(e, i), Ev.Term.shift(Ev.Env.sub(e, i), 0n, 0n), S.shift_zero(Ev.Env.sub(e, i), 0n)) : {A.Term.alive(_, ds, Nil{}) == True{} : Bool}
  Sb.shift.alive(e, ds, G, i, 0n, 0n, c, a, h)

# a walk from a closed alive case tree, on good arguments, ends at a good leaf
def walk.keeps(-t0: Bk.Term, -e0: List<&2, Bk.Term>, -xs0: List<&2, Ev.Arg>, -u: Bk.Term, w: St.Walk<t0, e0, xs0, u>, +t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +st: {t == t0 : Bk.Term}, +se: {e == e0 : List<&2, Bk.Term>}, +sx: {xs == xs0 : List<&2, Ev.Arg>}, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +ce: {Sb.Env.closed(e) == True{} : Bool}, +ae: {Sb.Env.alive(e, ds, G) == True{} : Bool}, +ct: {Th.Term.is_closed(t, List.length(&2, Bk.Term, e)) == True{} : Bool}, +at: {A.Term.alive(t, ds, G) == True{} : Bool}, +g: {Args.good(xs, ds) == True{} : Bool}) -> {Term.good(u, ds) == True{} : Bool}:
  match w:
    case St.Walk.lam{+p, +f, +q, +x, +rest, +hb, w, +et0, +ex0}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Lam{p, f}, st, et0) : {t == Bk.Term.Lam{p, f} : Bk.Term}}
      +ex = {Equal.trans(List<&2, Ev.Arg>, xs, xs0, Con{Ev.Arg{q, x}, rest}, sx, ex0) : {xs == Con{Ev.Arg{q, x}, rest} : List<&2, Ev.Arg>}}
      +hc = {(%et : {Th.Term.is_closed(_, List.length(&2, Bk.Term, e)) == True{} : Bool}; ct) : {Th.Term.is_closed(f, 1n+List.length(&2, Bk.Term, e)) == True{} : Bool}}
      +ha = {(%et : {A.Term.alive(_, ds, G) == True{} : Bool}; at) : {Bool.and(Lv.Quan.allows(p, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, G})) == True{} : Bool}}
      +hg = {(%ex : {Args.good(_, ds) == True{} : Bool}; g) : {Bool.and(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))), Args.good(rest, ds)) == True{} : Bool}}
      +gx = {K.and.l(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))), Args.good(rest, ds), hg) : {Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))) == True{} : Bool}}
      walk.keeps(f, Con{x, e0}, rest, u, w, f, Con{x, e}, rest, {==}, (%se : {Con{x, e} == Con{x, _} : List<&2, Bk.Term>}; {==}), {==}, ds, Con{Ev.Quan.live(p), G}, K.and.i(Th.Term.is_closed(x, 0n), Sb.Env.closed(e), K.and.l(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), gx), ce), K.and.i(Sb.Flag.when(Ev.Quan.live(p), A.Term.alive(x, ds, Nil{})), Sb.Env.alive(e, ds, G), (%Equal.sym(Bool, Ev.Quan.live(p), Ev.Quan.live(q), binds.live(p, q, x, hb)) : {Sb.Flag.when(_, A.Term.alive(x, ds, Nil{})) == True{} : Bool}; flag.when(q, A.Term.alive(x, ds, Nil{}), K.and.r(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), gx))), ae), hc, body.alive(p, f, ds, G, K.and.l(Lv.Quan.allows(p, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, G}), ha), K.and.r(Lv.Quan.allows(p, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, G}), ha)), K.and.r(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))), Args.good(rest, ds), hg))
    case St.Walk.prj{+h, +q, +r, +a, +b, +rest, +hq, w, +et0, +ex0}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Prj{h}, st, et0) : {t == Bk.Term.Prj{h} : Bk.Term}}
      +ex = {Equal.trans(List<&2, Ev.Arg>, xs, xs0, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, sx, ex0) : {xs == Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest} : List<&2, Ev.Arg>}}
      +hg = {(%ex : {Args.good(_, ds) == True{} : Bool}; g) : {Bool.and(Bool.and(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), A.Quan.when(q, Bool.and(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{})))), Args.good(rest, ds)) == True{} : Bool}}
      +gp = {K.and.l(Bool.and(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), A.Quan.when(q, Bool.and(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{})))), Args.good(rest, ds), hg) : {Bool.and(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), A.Quan.when(q, Bool.and(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{})))) == True{} : Bool}}
      +cp = {K.and.l(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), A.Quan.when(q, Bool.and(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}))), gp) : {Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)) == True{} : Bool}}
      +ap = {St.when.on(q, Bool.and(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{})), hq, K.and.r(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), A.Quan.when(q, Bool.and(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}))), gp)) : {Bool.and(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{})) == True{} : Bool}}
      walk.keeps(h, e0, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, u, w, h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, {==}, se, {==}, ds, G, ce, ae, (%et : {Th.Term.is_closed(_, List.length(&2, Bk.Term, e)) == True{} : Bool}; ct), (%et : {A.Term.alive(_, ds, G) == True{} : Bool}; at), K.and.i(Bool.and(Th.Term.is_closed(a, 0n), A.Quan.when(Ev.Quan.fld(r, q), A.Term.alive(a, ds, Nil{}))), Bool.and(Bool.and(Th.Term.is_closed(b, 0n), A.Quan.when(q, A.Term.alive(b, ds, Nil{}))), Args.good(rest, ds)), K.and.i(Th.Term.is_closed(a, 0n), A.Quan.when(Ev.Quan.fld(r, q), A.Term.alive(a, ds, Nil{})), K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cp), field.when(r, q, A.Term.alive(a, ds, Nil{}), hq, K.and.l(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), ap))), K.and.i(Bool.and(Th.Term.is_closed(b, 0n), A.Quan.when(q, A.Term.alive(b, ds, Nil{}))), Args.good(rest, ds), K.and.i(Th.Term.is_closed(b, 0n), A.Quan.when(q, A.Term.alive(b, ds, Nil{})), K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cp), when.in(q, A.Term.alive(b, ds, Nil{}), K.and.r(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), ap))), K.and.r(Bool.and(Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)), A.Quan.when(q, Bool.and(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{})))), Args.good(rest, ds), hg))))
    case St.Walk.hit{+k, +h, +m, +q, +rest, +hq, w, +et0, +ex0}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Mat{k, h, m}, st, et0) : {t == Bk.Term.Mat{k, h, m} : Bk.Term}}
      +ex = {Equal.trans(List<&2, Ev.Arg>, xs, xs0, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}, sx, ex0) : {xs == Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest} : List<&2, Ev.Arg>}}
      +hc = {(%et : {Th.Term.is_closed(_, List.length(&2, Bk.Term, e)) == True{} : Bool}; ct) : {Bool.and(Th.Term.is_closed(h, List.length(&2, Bk.Term, e)), Th.Term.is_closed(m, List.length(&2, Bk.Term, e))) == True{} : Bool}}
      +ha = {(%et : {A.Term.alive(_, ds, G) == True{} : Bool}; at) : {Bool.and(A.Term.alive(h, ds, G), A.Term.alive(m, ds, G)) == True{} : Bool}}
      +hg = {(%ex : {Args.good(_, ds) == True{} : Bool}; g) : {Bool.and(A.Quan.when(q, True{}), Args.good(rest, ds)) == True{} : Bool}}
      walk.keeps(h, e0, rest, u, w, h, e, rest, {==}, se, {==}, ds, G, ce, ae, K.and.l(Th.Term.is_closed(h, List.length(&2, Bk.Term, e)), Th.Term.is_closed(m, List.length(&2, Bk.Term, e)), hc), K.and.l(A.Term.alive(h, ds, G), A.Term.alive(m, ds, G), ha), K.and.r(A.Quan.when(q, True{}), Args.good(rest, ds), hg))
    case St.Walk.miss{+k, +h, +m, +q, +j, +rest, +hj, +hq, w, +et0, +ex0}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Mat{k, h, m}, st, et0) : {t == Bk.Term.Mat{k, h, m} : Bk.Term}}
      +ex = {Equal.trans(List<&2, Ev.Arg>, xs, xs0, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, sx, ex0) : {xs == Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest} : List<&2, Ev.Arg>}}
      +hc = {(%et : {Th.Term.is_closed(_, List.length(&2, Bk.Term, e)) == True{} : Bool}; ct) : {Bool.and(Th.Term.is_closed(h, List.length(&2, Bk.Term, e)), Th.Term.is_closed(m, List.length(&2, Bk.Term, e))) == True{} : Bool}}
      +ha = {(%et : {A.Term.alive(_, ds, G) == True{} : Bool}; at) : {Bool.and(A.Term.alive(h, ds, G), A.Term.alive(m, ds, G)) == True{} : Bool}}
      walk.keeps(m, e0, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u, w, m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, {==}, se, {==}, ds, G, ce, ae, K.and.r(Th.Term.is_closed(h, List.length(&2, Bk.Term, e)), Th.Term.is_closed(m, List.length(&2, Bk.Term, e)), hc), K.and.r(A.Term.alive(h, ds, G), A.Term.alive(m, ds, G), ha), (%ex : {Args.good(_, ds) == True{} : Bool}; g))
    case St.Walk.app{+q, +f, +v, +hn, w, +et0}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, f, Bk.Term.Var{v}}, st, et0) : {t == Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}}
      +hc = {(%et : {Th.Term.is_closed(_, List.length(&2, Bk.Term, e)) == True{} : Bool}; ct) : {Bool.and(Th.Term.is_closed(f, List.length(&2, Bk.Term, e)), Nat.is_lt(v, List.length(&2, Bk.Term, e))) == True{} : Bool}}
      +ha = {(%et : {A.Term.alive(_, ds, G) == True{} : Bool}; at) : {Bool.and(A.Term.alive(f, ds, G), A.Quan.when(q, A.Flags.at(G, v))) == True{} : Bool}}
      +rv = {K.and.r(Th.Term.is_closed(f, List.length(&2, Bk.Term, e)), Nat.is_lt(v, List.length(&2, Bk.Term, e)), hc) : {Nat.is_lt(v, List.length(&2, Bk.Term, e)) == True{} : Bool}}
      walk.keeps(f, e0, Con{Ev.Arg{q, Ev.Env.sub(e0, v)}, xs0}, u, w, f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}, {==}, se, (%se : {Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs} == Con{Ev.Arg{q, Ev.Env.sub(_, v)}, xs0} : List<&2, Ev.Arg>}; %sx : {Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs} == Con{Ev.Arg{q, Ev.Env.sub(e, v)}, _} : List<&2, Ev.Arg>}; {==}), ds, G, ce, ae, K.and.l(Th.Term.is_closed(f, List.length(&2, Bk.Term, e)), Nat.is_lt(v, List.length(&2, Bk.Term, e)), hc), K.and.l(A.Term.alive(f, ds, G), A.Quan.when(q, A.Flags.at(G, v)), ha), K.and.i(Bool.and(Th.Term.is_closed(Ev.Env.sub(e, v), 0n), A.Quan.when(q, A.Term.alive(Ev.Env.sub(e, v), ds, Nil{}))), Args.good(xs, ds), K.and.i(Th.Term.is_closed(Ev.Env.sub(e, v), 0n), A.Quan.when(q, A.Term.alive(Ev.Env.sub(e, v), ds, Nil{})), Sb.closed.at(e, v, ce, rv), A.when.map(q, A.Flags.at(G, v), A.Term.alive(Ev.Env.sub(e, v), ds, Nil{}), K.and.r(A.Term.alive(f, ds, G), A.Quan.when(q, A.Flags.at(G, v)), ha), y => entry.alive(e, v, ds, G, ce, ae, y))), g))
    case St.Walk.done{+hn, +eu}:
      %Equal.sym(Bk.Term, u, Ev.Term.spine(xs0, Ev.Term.subst(t0, e0, 0n)), eu) : {Term.good(_, ds) == True{} : Bool}
      %st : {Term.good(Ev.Term.spine(xs0, Ev.Term.subst(_, e0, 0n)), ds) == True{} : Bool}
      %se : {Term.good(Ev.Term.spine(xs0, Ev.Term.subst(t, _, 0n)), ds) == True{} : Bool}
      %sx : {Term.good(Ev.Term.spine(_, Ev.Term.subst(t, e, 0n)), ds) == True{} : Bool}
      good.spine(xs, Ev.Term.subst(t, e, 0n), ds, K.and.i(Th.Term.is_closed(Ev.Term.subst(t, e, 0n), 0n), A.Term.alive(Ev.Term.subst(t, e, 0n), ds, Nil{}), Sb.closed_subst(t, e, 0n, ce, ct), Sb.alive_subst(t, e, ds, G, 0n, ce, ae, at)), g)

# Books
# -----

def Got(m: Maybe<Bk.Def>) -> Type:
  match m:
    case Some{_}: Empty
    case None{}: Unit

def get.none(-G: Type, -d: Bk.Def, h: {None{} == Some{d} : Maybe<Bk.Def>}) -> G:
  Empty.absurd(G, (%h : Got(_); Unit{}))

def got.body(m: Maybe<Bk.Def>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{Bk.Def{_, _, v, _}}: v
    case None{}: d

def body.good(+v: Bk.Term, +i: Nat, +ds: List<&2, Bk.Def>, +h: {Bool.and(Th.Term.is_closed(v, 0n), Lv.Def.is_live(ds, i, v)) == True{} : Bool}) -> {Term.good(v, ds) == True{} : Bool}:
  K.and.i(Th.Term.is_closed(v, 0n), A.Term.alive(v, ds, Nil{}), K.and.l(Th.Term.is_closed(v, 0n), Lv.Def.is_live(ds, i, v), h), tree.alive(v, Lv.Guard{ds, i, Nil{}, Nil{}, Nil{}}, Nil{}, ds, Nil{}, {==}, {==}, K.and.r(Th.Term.is_closed(v, 0n), Lv.Def.is_live(ds, i, v), h)))

def defs.good.at(b: Bool, +n1: List<&2, Word(8n)>, +T1: Bk.Term, +v1: Bk.Term, +o1: Bool, +tail: List<&2, Bk.Def>, +i: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, h: {Bool.and(Bool.and(Th.Term.is_closed(v1, 0n), Lv.Def.is_live(ds, i, v1)), Cl.Defs.are_live(tail, 1n+i, ds)) == True{} : Bool}, e: {Ev.Book.get.if(b, Bk.Def{n1, T1, v1, o1}, Ev.Book.get(tail, k)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, r: @y: {Cl.Defs.are_live(tail, 1n+i, ds) == True{} : Bool} -> @z: {Ev.Book.get(tail, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> {Term.good(v, ds) == True{} : Bool}) -> {Term.good(v, ds) == True{} : Bool}:
  match b:
    case True{}: (%{(%e : {v1 == got.body(_, v1) : Bk.Term}; {==}) : {v1 == v : Bk.Term}} : {Term.good(_, ds) == True{} : Bool}; body.good(v1, i, ds, K.and.l(Bool.and(Th.Term.is_closed(v1, 0n), Lv.Def.is_live(ds, i, v1)), Cl.Defs.are_live(tail, 1n+i, ds), h)))
    case False{}: r(K.and.r(Bool.and(Th.Term.is_closed(v1, 0n), Lv.Def.is_live(ds, i, v1)), Cl.Defs.are_live(tail, 1n+i, ds), h), e)

# the body of each def of the book is closed and alive
def defs.good(rest: List<&2, Bk.Def>, +i: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, h: {Cl.Defs.are_live(rest, i, ds) == True{} : Bool}, e: {Ev.Book.get(rest, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> {Term.good(v, ds) == True{} : Bool}:
  match rest:
    case Nil{}: get.none({Term.good(v, ds) == True{} : Bool}, Bk.Def{n, T, v, o}, e)
    case Con{Bk.Def{+n1, +T1, +v1, +o1}, +tail}: defs.good.at(Sd.Name.is_eq(n1, k), n1, T1, v1, o1, tail, i, ds, k, n, T, v, o, h, e, y => z => defs.good(tail, 1n+i, ds, k, n, T, v, o, y, z))

# Steps
# -----

def good.of(+t: Bk.Term, +ds: List<&2, Bk.Def>, c: {Th.Term.is_closed(t, 0n) == True{} : Bool}, a: {A.Term.alive(t, ds, Nil{}) == True{} : Bool}) -> {Term.good(t, ds) == True{} : Bool}:
  K.and.i(Th.Term.is_closed(t, 0n), A.Term.alive(t, ds, Nil{}), c, a)

def good.c(+t: Bk.Term, +ds: List<&2, Bk.Def>, h: {Term.good(t, ds) == True{} : Bool}) -> {Th.Term.is_closed(t, 0n) == True{} : Bool}:
  K.and.l(Th.Term.is_closed(t, 0n), A.Term.alive(t, ds, Nil{}), h)

def good.a(+t: Bk.Term, +ds: List<&2, Bk.Def>, h: {Term.good(t, ds) == True{} : Bool}) -> {A.Term.alive(t, ds, Nil{}) == True{} : Bool}:
  K.and.r(Th.Term.is_closed(t, 0n), A.Term.alive(t, ds, Nil{}), h)

# the body f of a binder of the quantity q, with x put in
def good.inst(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +cf: {Th.Term.is_closed(f, 1n) == True{} : Bool}, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}, +u: {Lv.Quan.allows(q, Lv.Term.uses(f, 0n)) == True{} : Bool}, +af: {A.Term.alive(f, ds, Con{True{}, Nil{}}) == True{} : Bool}, +ax: {A.Quan.when(q, A.Term.alive(x, ds, Nil{})) == True{} : Bool}) -> {Term.good(Ev.Term.inst(f, x), ds) == True{} : Bool}:
  +ce = {K.and.i(Th.Term.is_closed(x, 0n), True{}, cx, {==}) : {Sb.Env.closed(Con{x, Nil{}}) == True{} : Bool}}
  good.of(Ev.Term.inst(f, x), ds, Sb.closed_subst(f, Con{x, Nil{}}, 0n, ce, cf), Sb.alive_subst(f, Con{x, Nil{}}, ds, Con{Ev.Quan.live(q), Nil{}}, 0n, ce, K.and.i(Sb.Flag.when(Ev.Quan.live(q), A.Term.alive(x, ds, Nil{})), True{}, flag.when(q, A.Term.alive(x, ds, Nil{}), ax), {==}), body.alive(q, f, ds, Nil{}, u, af)))

def when.same(p: Bk.Quan, q: Bk.Quan, -x: Bk.Term, -b: Bool, hb: {Ev.Quan.binds(p, q, x) == True{} : Bool}, h: {A.Quan.when(q, b) == True{} : Bool}) -> {A.Quan.when(p, b) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} _: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: K.ff({b == True{} : Bool}, hb)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: h
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: h
    case Bk.Quan.Q2{} Bk.Quan.Q0{}: K.ff({b == True{} : Bool}, hb)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}: h
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: h

# a step of a good term gives a good term
def step.keeps(+ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, -t0: Bk.Term, -u: Bk.Term, s: St.Step<ds, t0, u>, +t: Bk.Term, +st: {t == t0 : Bk.Term}, +gt: {Term.good(t, ds) == True{} : Bool}) -> {Term.good(u, ds) == True{} : Bool}:
  match s:
    case St.Step.ann{+x, +T, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Ann{x, T}, st, et0) : {t == Bk.Term.Ann{x, T} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.Ann{x, T}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.Ann{x, T}, ds, gl) : {Bool.and(Th.Term.is_closed(x, 0n), Th.Term.is_closed(T, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.Ann{x, T}, ds, gl) : {A.Term.alive(x, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, x, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(x, ds, K.and.l(Th.Term.is_closed(x, 0n), Th.Term.is_closed(T, 0n), cc), aa)
    case St.Step.app_f{+q, +f, +g, +x, s, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, f, x}, st, et0) : {t == Bk.Term.App{q, f, x} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.App{q, f, x}, ds, gl) : {Bool.and(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.App{q, f, x}, ds, gl) : {Bool.and(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))) == True{} : Bool}}
      +gy = {step.keeps(ds, book, f, g, s, f, {==}, good.of(f, ds, K.and.l(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), cc), K.and.l(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), aa))) : {Term.good(g, ds) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, g, x}, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(Bk.Term.App{q, g, x}, ds, K.and.i(Th.Term.is_closed(g, 0n), Th.Term.is_closed(x, 0n), good.c(g, ds, gy), K.and.r(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), cc)), K.and.i(A.Term.alive(g, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), good.a(g, ds, gy), K.and.r(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), aa)))
    case St.Step.app_x{+q, +f, +x, +y, +vf, +hq, s, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, f, x}, st, et0) : {t == Bk.Term.App{q, f, x} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.App{q, f, x}, ds, gl) : {Bool.and(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.App{q, f, x}, ds, gl) : {Bool.and(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))) == True{} : Bool}}
      +gy = {step.keeps(ds, book, x, y, s, x, {==}, good.of(x, ds, K.and.r(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), cc), St.when.on(q, A.Term.alive(x, ds, Nil{}), hq, K.and.r(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), aa)))) : {Term.good(y, ds) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f, y}, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(Bk.Term.App{q, f, y}, ds, K.and.i(Th.Term.is_closed(f, 0n), Th.Term.is_closed(y, 0n), K.and.l(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), cc), good.c(y, ds, gy)), K.and.i(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(y, ds, Nil{})), K.and.l(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), aa), when.in(q, A.Term.alive(y, ds, Nil{}), good.a(y, ds, gy))))
    case St.Step.beta{+p, +f, +q, +x, +vx, +hb, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, st, et0) : {t == Bk.Term.App{q, Bk.Term.Lam{p, f}, x} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, ds, gl) : {Bool.and(Th.Term.is_closed(Bk.Term.Lam{p, f}, 0n), Th.Term.is_closed(x, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, ds, gl) : {Bool.and(A.Term.alive(Bk.Term.Lam{p, f}, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, x), eu) : {Term.good(_, ds) == True{} : Bool}
      good.inst(p, f, x, ds, K.and.l(Th.Term.is_closed(Bk.Term.Lam{p, f}, 0n), Th.Term.is_closed(x, 0n), cc), K.and.r(Th.Term.is_closed(Bk.Term.Lam{p, f}, 0n), Th.Term.is_closed(x, 0n), cc), K.and.l(Lv.Quan.allows(p, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, Nil{}}), K.and.l(A.Term.alive(Bk.Term.Lam{p, f}, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), aa)), K.and.r(Lv.Quan.allows(p, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, Nil{}}), K.and.l(A.Term.alive(Bk.Term.Lam{p, f}, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), aa)), when.same(p, q, x, A.Term.alive(x, ds, Nil{}), hb, K.and.r(A.Term.alive(Bk.Term.Lam{p, f}, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), aa)))
    case St.Step.split{+h, +q, +r, +a, +b, +vx, +hq, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, st, et0) : {t == Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, ds, gl) : {Bool.and(Th.Term.is_closed(Bk.Term.Prj{h}, 0n), Th.Term.is_closed(Bk.Term.Tup{r, a, b}, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, ds, gl) : {Bool.and(A.Term.alive(Bk.Term.Prj{h}, ds, Nil{}), A.Quan.when(q, A.Term.alive(Bk.Term.Tup{r, a, b}, ds, Nil{}))) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, eu) : {Term.good(_, ds) == True{} : Bool}
      good.app(q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b, ds, good.app(Ev.Quan.fld(r, q), h, a, ds, good.of(h, ds, K.and.l(Th.Term.is_closed(Bk.Term.Prj{h}, 0n), Th.Term.is_closed(Bk.Term.Tup{r, a, b}, 0n), cc), K.and.l(A.Term.alive(Bk.Term.Prj{h}, ds, Nil{}), A.Quan.when(q, A.Term.alive(Bk.Term.Tup{r, a, b}, ds, Nil{})), aa)), K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), K.and.r(Th.Term.is_closed(Bk.Term.Prj{h}, 0n), Th.Term.is_closed(Bk.Term.Tup{r, a, b}, 0n), cc)), field.when(r, q, A.Term.alive(a, ds, Nil{}), hq, K.and.l(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), St.when.on(q, Bool.and(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{})), hq, K.and.r(A.Term.alive(Bk.Term.Prj{h}, ds, Nil{}), A.Quan.when(q, A.Term.alive(Bk.Term.Tup{r, a, b}, ds, Nil{})), aa))))), K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), K.and.r(Th.Term.is_closed(Bk.Term.Prj{h}, 0n), Th.Term.is_closed(Bk.Term.Tup{r, a, b}, 0n), cc)), when.in(q, A.Term.alive(b, ds, Nil{}), K.and.r(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), St.when.on(q, Bool.and(A.Quan.when(r, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{})), hq, K.and.r(A.Term.alive(Bk.Term.Prj{h}, ds, Nil{}), A.Quan.when(q, A.Term.alive(Bk.Term.Tup{r, a, b}, ds, Nil{})), aa)))))
    case St.Step.hit{+k, +h, +m, +q, +hq, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, st, et0) : {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, ds, gl) : {Bool.and(Th.Term.is_closed(Bk.Term.Mat{k, h, m}, 0n), Th.Term.is_closed(Bk.Term.Lab{k}, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, ds, gl) : {Bool.and(A.Term.alive(Bk.Term.Mat{k, h, m}, ds, Nil{}), A.Quan.when(q, A.Term.alive(Bk.Term.Lab{k}, ds, Nil{}))) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, h, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(h, ds, K.and.l(Th.Term.is_closed(h, 0n), Th.Term.is_closed(m, 0n), K.and.l(Th.Term.is_closed(Bk.Term.Mat{k, h, m}, 0n), Th.Term.is_closed(Bk.Term.Lab{k}, 0n), cc)), K.and.l(A.Term.alive(h, ds, Nil{}), A.Term.alive(m, ds, Nil{}), K.and.l(A.Term.alive(Bk.Term.Mat{k, h, m}, ds, Nil{}), A.Quan.when(q, A.Term.alive(Bk.Term.Lab{k}, ds, Nil{})), aa)))
    case St.Step.miss{+k, +h, +m, +q, +j, +hj, +hq, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, st, et0) : {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, ds, gl) : {Bool.and(Th.Term.is_closed(Bk.Term.Mat{k, h, m}, 0n), Th.Term.is_closed(Bk.Term.Lab{j}, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, ds, gl) : {Bool.and(A.Term.alive(Bk.Term.Mat{k, h, m}, ds, Nil{}), A.Quan.when(q, A.Term.alive(Bk.Term.Lab{j}, ds, Nil{}))) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m, Bk.Term.Lab{j}}, eu) : {Term.good(_, ds) == True{} : Bool}
      good.app(q, m, Bk.Term.Lab{j}, ds, good.of(m, ds, K.and.r(Th.Term.is_closed(h, 0n), Th.Term.is_closed(m, 0n), K.and.l(Th.Term.is_closed(Bk.Term.Mat{k, h, m}, 0n), Th.Term.is_closed(Bk.Term.Lab{j}, 0n), cc)), K.and.r(A.Term.alive(h, ds, Nil{}), A.Term.alive(m, ds, Nil{}), K.and.l(A.Term.alive(Bk.Term.Mat{k, h, m}, ds, Nil{}), A.Quan.when(q, A.Term.alive(Bk.Term.Lab{j}, ds, Nil{})), aa))), {==}, when.in(q, True{}, {==}))
    case St.Step.call{+k, +n, +T, +v, +o, +hh, +hd, +va, w}:
      +gv = {defs.good(ds, 0n, ds, k, n, T, v, o, book, hd) : {Term.good(v, ds) == True{} : Bool}}
      walk.keeps(v, Nil{}, Ev.Term.args(t0, Nil{}), u, w, v, Nil{}, Ev.Term.args(t, Nil{}), {==}, {==}, (%st : {Ev.Term.args(t, Nil{}) == Ev.Term.args(_, Nil{}) : List<&2, Ev.Arg>}; {==}), ds, Nil{}, {==}, {==}, good.c(v, ds, gv), good.a(v, ds, gv), good.args(t, Nil{}, ds, good.c(t, ds, gt), good.a(t, ds, gt), {==}))
    case St.Step.let_v{+q, +v, +w, +f, +hq, s, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Let{q, v, f}, st, et0) : {t == Bk.Term.Let{q, v, f} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.Let{q, v, f}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.Let{q, v, f}, ds, gl) : {Bool.and(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.Let{q, v, f}, ds, gl) : {Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}))) == True{} : Bool}}
      +gy = {step.keeps(ds, book, v, w, s, v, {==}, good.of(v, ds, K.and.l(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n), cc), St.when.on(q, A.Term.alive(v, ds, Nil{}), hq, K.and.l(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}), K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), aa))))) : {Term.good(w, ds) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, w, f}, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(Bk.Term.Let{q, w, f}, ds, K.and.i(Th.Term.is_closed(w, 0n), Th.Term.is_closed(f, 1n), good.c(w, ds, gy), K.and.r(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n), cc)), K.and.i(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(w, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), K.and.l(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), aa), K.and.i(A.Quan.when(q, A.Term.alive(w, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}), when.in(q, A.Term.alive(w, ds, Nil{}), good.a(w, ds, gy)), K.and.r(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}), K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), aa)))))
    case St.Step.unlet{+q, +v, +f, +vv, +hf, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Let{q, v, f}, st, et0) : {t == Bk.Term.Let{q, v, f} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.Let{q, v, f}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.Let{q, v, f}, ds, gl) : {Bool.and(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.Let{q, v, f}, ds, gl) : {Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}))) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, v), eu) : {Term.good(_, ds) == True{} : Bool}
      good.inst(q, f, v, ds, K.and.r(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n), cc), K.and.l(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n), cc), K.and.l(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), aa), K.and.r(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}), K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), aa)), K.and.l(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}), K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), aa)))
    case St.Step.tup_a{+q, +a, +c, +b, +hq, s, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Tup{q, a, b}, st, et0) : {t == Bk.Term.Tup{q, a, b} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.Tup{q, a, b}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.Tup{q, a, b}, ds, gl) : {Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.Tup{q, a, b}, ds, gl) : {Bool.and(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{})) == True{} : Bool}}
      +gy = {step.keeps(ds, book, a, c, s, a, {==}, good.of(a, ds, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc), St.when.on(q, A.Term.alive(a, ds, Nil{}), hq, K.and.l(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), aa)))) : {Term.good(c, ds) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, c, b}, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(Bk.Term.Tup{q, c, b}, ds, K.and.i(Th.Term.is_closed(c, 0n), Th.Term.is_closed(b, 0n), good.c(c, ds, gy), K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc)), K.and.i(A.Quan.when(q, A.Term.alive(c, ds, Nil{})), A.Term.alive(b, ds, Nil{}), when.in(q, A.Term.alive(c, ds, Nil{}), good.a(c, ds, gy)), K.and.r(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), aa)))
    case St.Step.tup_b{+q, +a, +b, +c, +va, s, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Tup{q, a, b}, st, et0) : {t == Bk.Term.Tup{q, a, b} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.Tup{q, a, b}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.Tup{q, a, b}, ds, gl) : {Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.Tup{q, a, b}, ds, gl) : {Bool.and(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{})) == True{} : Bool}}
      +gy = {step.keeps(ds, book, b, c, s, b, {==}, good.of(b, ds, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc), K.and.r(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), aa))) : {Term.good(c, ds) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a, c}, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(Bk.Term.Tup{q, a, c}, ds, K.and.i(Th.Term.is_closed(a, 0n), Th.Term.is_closed(c, 0n), K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc), good.c(c, ds, gy)), K.and.i(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(c, ds, Nil{}), K.and.l(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), aa), good.a(c, ds, gy)))
    case St.Step.rwt{+e, +c, +P, +f, s, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Rwt{e, P, f}, st, et0) : {t == Bk.Term.Rwt{e, P, f} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.Rwt{e, P, f}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.Rwt{e, P, f}, ds, gl) : {Bool.and(Bool.and(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.Rwt{e, P, f}, ds, gl) : {Bool.and(A.Term.alive(e, ds, Nil{}), A.Term.alive(f, ds, Nil{})) == True{} : Bool}}
      +gy = {step.keeps(ds, book, e, c, s, e, {==}, good.of(e, ds, K.and.l(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n), K.and.l(Bool.and(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), cc)), K.and.l(A.Term.alive(e, ds, Nil{}), A.Term.alive(f, ds, Nil{}), aa))) : {Term.good(c, ds) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{c, P, f}, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(Bk.Term.Rwt{c, P, f}, ds, K.and.i(Bool.and(Th.Term.is_closed(c, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), K.and.i(Th.Term.is_closed(c, 0n), Th.Term.is_closed(P, 2n), good.c(c, ds, gy), K.and.r(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n), K.and.l(Bool.and(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), cc))), K.and.r(Bool.and(Th.Term.is_closed(e, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), cc)), K.and.i(A.Term.alive(c, ds, Nil{}), A.Term.alive(f, ds, Nil{}), good.a(c, ds, gy), K.and.r(A.Term.alive(e, ds, Nil{}), A.Term.alive(f, ds, Nil{}), aa)))
    case St.Step.cast{+P, +f, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, st, et0) : {t == Bk.Term.Rwt{Bk.Term.Rfl{}, P, f} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, ds, gl) : {Bool.and(Bool.and(Th.Term.is_closed(Bk.Term.Rfl{}, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, ds, gl) : {Bool.and(A.Term.alive(Bk.Term.Rfl{}, ds, Nil{}), A.Term.alive(f, ds, Nil{})) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, f, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(f, ds, K.and.r(Bool.and(Th.Term.is_closed(Bk.Term.Rfl{}, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), cc), K.and.r(A.Term.alive(Bk.Term.Rfl{}, ds, Nil{}), A.Term.alive(f, ds, Nil{}), aa))
    case St.Step.min_a{+a, +c, +b, s, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Min{a, b}, st, et0) : {t == Bk.Term.Min{a, b} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.Min{a, b}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.Min{a, b}, ds, gl) : {Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.Min{a, b}, ds, gl) : {Bool.and(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{})) == True{} : Bool}}
      +gy = {step.keeps(ds, book, a, c, s, a, {==}, good.of(a, ds, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc), K.and.l(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), aa))) : {Term.good(c, ds) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Min{c, b}, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(Bk.Term.Min{c, b}, ds, K.and.i(Th.Term.is_closed(c, 0n), Th.Term.is_closed(b, 0n), good.c(c, ds, gy), K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc)), K.and.i(A.Term.alive(c, ds, Nil{}), A.Term.alive(b, ds, Nil{}), good.a(c, ds, gy), K.and.r(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), aa)))
    case St.Step.min_b{+a, +b, +c, +va, s, +et0, +eu}:
      +et = {Equal.trans(Bk.Term, t, t0, Bk.Term.Min{a, b}, st, et0) : {t == Bk.Term.Min{a, b} : Bk.Term}}
      +gl = {(%et : {Term.good(_, ds) == True{} : Bool}; gt) : {Term.good(Bk.Term.Min{a, b}, ds) == True{} : Bool}}
      +cc = {good.c(Bk.Term.Min{a, b}, ds, gl) : {Bool.and(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n)) == True{} : Bool}}
      +aa = {good.a(Bk.Term.Min{a, b}, ds, gl) : {Bool.and(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{})) == True{} : Bool}}
      +gy = {step.keeps(ds, book, b, c, s, b, {==}, good.of(b, ds, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc), K.and.r(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), aa))) : {Term.good(c, ds) == True{} : Bool}}
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a, c}, eu) : {Term.good(_, ds) == True{} : Bool}
      good.of(Bk.Term.Min{a, c}, ds, K.and.i(Th.Term.is_closed(a, 0n), Th.Term.is_closed(c, 0n), K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc), good.c(c, ds, gy)), K.and.i(A.Term.alive(a, ds, Nil{}), A.Term.alive(c, ds, Nil{}), K.and.l(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), aa), good.a(c, ds, gy)))
    case St.Step.meet{+i, +j, +p, +q, +hi, +hj, +et0, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, eu) : {Term.good(_, ds) == True{} : Bool}; {==})

# The claim
# ---------

def live.good(+ds: List<&2, Bk.Def>, +t: Bk.Term, +h: {Cl.Term.is_live(ds, t) == True{} : Bool}) -> {Term.good(t, ds) == True{} : Bool}:
  +l = {K.and.r(Th.Term.is_closed(t, 0n), Lv.Term.live(t, Lv.Guard{ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}}, True{}), h) : {Lv.Term.live(t, Lv.Guard{ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}}, True{}) == True{} : Bool}}
  good.of(t, ds, K.and.l(Th.Term.is_closed(t, 0n), Lv.Term.live(t, Lv.Guard{ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}}, True{}), h), live.alive(t, ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}, True{}, Nil{}, {==}, live.headed(t, ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}, l), l))

def good.live(+ds: List<&2, Bk.Def>, +t: Bk.Term, +h: {Term.good(t, ds) == True{} : Bool}) -> {Cl.Term.is_live(ds, t) == True{} : Bool}:
  K.and.i(Th.Term.is_closed(t, 0n), Lv.Term.live(t, Lv.Guard{ds, List.length(&2, Bk.Def, ds), Nil{}, Nil{}, Nil{}}, True{}), good.c(t, ds, h), alive.live(t, ds, Nil{}, Nil{}, Nil{}, True{}, Nil{}, good.a(t, ds, h)))

def keeps_live() -> Cl.Claim.keeps_live():
  +ds => +book => +t => +u => live => step => good.live(ds, u, step.keeps(ds, book, t, u, St.step_rel(ds, t, u, step), t, {==}, live.good(ds, t, live)))
