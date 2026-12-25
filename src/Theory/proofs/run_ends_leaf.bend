import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../ends.bend as En
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ./run_ends_call.bend as Ca
import ./run_ends_order.bend as O
import ./run_ends_labels.bend as L

# The labels of a leaf
# ====================
#
# Lean: gsl, the part on own labels. Each call of a leaf of a def's case tree has a label below
# that of the call of the def.

# a call that the live check allows, and the check of its parts
def live.top(t: Bk.Term, +ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +h: {Lv.Term.live(t, Lv.Guard{ds, self, cols, tags, hits}, True{}) == True{} : Bool}) -> K.P2({Lv.Term.called.head(Ev.Term.head(t), Ev.Term.args(t, Nil{}), Lv.Guard{ds, self, cols, tags, hits}) == True{} : Bool}, {Lv.Term.live(t, Lv.Guard{ds, self, cols, tags, hits}, False{}) == True{} : Bool}):
  match t:
    case Bk.Term.Var{+z0}:
      ({==}, h)
    case Bk.Term.Ref{+z0}:
      (h, {==})
    case Bk.Term.Ann{+z0, +z1}:
      ({==}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      ({==}, h)
    case Bk.Term.Typ{+z0}:
      ({==}, h)
    case Bk.Term.Min{+z0, +z1}:
      ({==}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      ({==}, h)
    case Bk.Term.Lam{+z0, +z1}:
      ({==}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      (K.and.l(Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, Bk.Term.App{z0, z1, z2}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{}), K.and.l(Bool.and(Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, Bk.Term.App{z0, z1, z2}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})), h)), K.and.i(Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{}), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})), K.and.r(Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, Bk.Term.App{z0, z1, z2}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{}), K.and.l(Bool.and(Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, Bk.Term.App{z0, z1, z2}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})), h)), K.and.r(Bool.and(Lv.Term.called(Lv.Guard{ds, self, cols, tags, hits}, Bk.Term.App{z0, z1, z2}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, tags, hits}, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, tags, hits}, True{})), h)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      ({==}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      ({==}, h)
    case Bk.Term.Prj{+z0}:
      ({==}, h)
    case Bk.Term.Enu{+z0}:
      ({==}, h)
    case Bk.Term.Lab{+z0}:
      ({==}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      ({==}, h)
    case Bk.Term.Efq{}:
      ({==}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      ({==}, h)
    case Bk.Term.Rfl{}:
      ({==}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      ({==}, h)

def part.below(q: Bk.Quan, -m: List<&2, List<&2, Nat>>, -x: List<&2, Nat>, f: @+z: {Ev.Quan.live(q) == True{} : Bool} -> O.Below(m, x)) -> O.Below(L.Quan.part(q, m), x):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      f({==})
    case Bk.Quan.Q2{}:
      f({==})

def or.on(-q: Bk.Quan, -b: Bool, z: {Ev.Quan.live(q) == True{} : Bool}, h: {Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => b) == True{} : Bool}) -> {b == True{} : Bool}:
  (%z : {Lv.Bool.or_else(Bool.not(_), u => b) == True{} : Bool}; h)

def when.on(q: Bk.Quan, -b: Bool, z: {Ev.Quan.live(q) == True{} : Bool}, h: {A.Quan.when(q, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({b == True{} : Bool}, z)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def ref.below(m: Maybe<&2, Nat>, +ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +xs: List<&2, Ev.Arg>, +s: Z.Seen(ts, e, G, xs), +t: Z.Hits(hits, xs), +c: Z.Columns(cols, xs, ds), +le: {Nat.is_le(List.length(&2, Bool, cols), 8n) == True{} : Bool}, +ys: List<&2, Ev.Arg>, +es: List<&2, Maybe<&2, Nat>>, az: {Z.Args.alive(ys, ds, Sb.Flags.under(d, G)) == True{} : Bool}, h: {Lv.Term.called.at(m, self, u => Lv.Arg.descend(ys, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, 0n)) == True{} : Bool}) -> O.Below(L.Ref.labels(m, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Label.of(self, Z.Args.sizes(ds, xs))):
  match m:
    case None{}:
      Unit{}
    case Some{+i}:
      (Ca.called.below(i, ds, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, ys, es, az, le, h), Unit{})

# the calls of a live term, with the pieces of the arguments xs put in, are below the call of the
# def at the index self on xs. ys are the arguments that wait, es the sizes of more
def own.below(+b: Bk.Term, +ds: List<&2, Bk.Def>, +self: Nat, +cols: List<&2, Bool>, +hits: List<&2, Lv.Hit>, +ts: List<&2, Maybe<&2, Lv.Piece>>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +d: Nat, +xs: List<&2, Ev.Arg>, +s: Z.Seen(ts, e, G, xs), +t: Z.Hits(hits, xs), +c: Z.Columns(cols, xs, ds), +le: {Nat.is_le(List.length(&2, Bool, cols), 8n) == True{} : Bool}, +ys: List<&2, Ev.Arg>, +es: List<&2, Maybe<&2, Nat>>, +a: {A.Term.alive(b, ds, Sb.Flags.under(d, G)) == True{} : Bool}, +az: {Z.Args.alive(ys, ds, Sb.Flags.under(d, G)) == True{} : Bool}, +hl: {Lv.Term.live(b, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, +hc: {Lv.Term.called.head(Ev.Term.head(b), Ev.Term.args(b, ys), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}) -> O.Below(L.Term.own(b, ds, e, d, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(ys, e, d)), es)), Z.Label.of(self, Z.Args.sizes(ds, xs))):
  match b:
    case Bk.Term.Var{+z0}:
      Unit{}
    case Bk.Term.Ref{+z0}:
      ref.below(Lv.Book.index(ds, z0), ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, ys, es, az, hc)
    case Bk.Term.Ann{+z0, +z1}:
      ({==}, own.below(z0, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, a, {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z0), Ev.Term.args(z0, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z0, ds, self, cols, Z.Tags.under(d, ts), hits, hl)), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z0), Ev.Term.args(z0, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z0, ds, self, cols, Z.Tags.under(d, ts), hits, hl))))
    case Bk.Term.Let{+z0, +z1, +z2}:
      ({==}, O.below.app(L.Quan.part(z0, L.Term.own(z1, ds, e, d, Nil{})), L.Term.own(z2, ds, e, 1n+d, Nil{}), Z.Label.of(self, Z.Args.sizes(ds, xs)), part.below(z0, L.Term.own(z1, ds, e, d, Nil{}), Z.Label.of(self, Z.Args.sizes(ds, xs)), +z => own.below(z1, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, when.on(z0, A.Term.alive(z1, ds, Sb.Flags.under(d, G)), z, K.and.l(A.Quan.when(z0, A.Term.alive(z1, ds, Sb.Flags.under(d, G))), A.Term.alive(z2, ds, Sb.Flags.under(1n+d, G)), K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(A.Quan.when(z0, A.Term.alive(z1, ds, Sb.Flags.under(d, G))), A.Term.alive(z2, ds, Sb.Flags.under(1n+d, G))), a))), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z1), Ev.Term.args(z1, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z1, ds, self, cols, Z.Tags.under(d, ts), hits, or.on(z0, Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), z, K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{})), K.and.l(Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}))), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}, True{}), hl))))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z1), Ev.Term.args(z1, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z1, ds, self, cols, Z.Tags.under(d, ts), hits, or.on(z0, Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), z, K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{})), K.and.l(Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}))), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}, True{}), hl))))))), own.below(z2, ds, self, cols, hits, ts, e, G, 1n+d, xs, s, t, c, le, Nil{}, Nil{}, K.and.r(A.Quan.when(z0, A.Term.alive(z1, ds, Sb.Flags.under(d, G))), A.Term.alive(z2, ds, Sb.Flags.under(1n+d, G)), K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(A.Quan.when(z0, A.Term.alive(z1, ds, Sb.Flags.under(d, G))), A.Term.alive(z2, ds, Sb.Flags.under(1n+d, G))), a)), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z2), Ev.Term.args(z2, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}, False{}) == True{} : Bool}, live.top(z2, ds, self, cols, Z.Tags.under(1n+d, ts), hits, K.and.r(Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}))), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}, True{}), hl))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z2), Ev.Term.args(z2, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}, False{}) == True{} : Bool}, live.top(z2, ds, self, cols, Z.Tags.under(1n+d, ts), hits, K.and.r(Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}))), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}, True{}), hl))))))
    case Bk.Term.Typ{+z0}:
      Unit{}
    case Bk.Term.Min{+z0, +z1}:
      ({==}, O.below.app(L.Term.own(z0, ds, e, d, Nil{}), L.Term.own(z1, ds, e, d, Nil{}), Z.Label.of(self, Z.Args.sizes(ds, xs)), own.below(z0, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, K.and.l(A.Term.alive(z0, ds, Sb.Flags.under(d, G)), A.Term.alive(z1, ds, Sb.Flags.under(d, G)), a), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z0), Ev.Term.args(z0, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z0, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.l(Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z0), Ev.Term.args(z0, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z0, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.l(Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl)))), own.below(z1, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, K.and.r(A.Term.alive(z0, ds, Sb.Flags.under(d, G)), A.Term.alive(z1, ds, Sb.Flags.under(d, G)), a), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z1), Ev.Term.args(z1, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z1, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.r(Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z1), Ev.Term.args(z1, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z1, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.r(Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl))))))
    case Bk.Term.All{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Lam{+z0, +z1}:
      ({==}, own.below(z1, ds, self, cols, hits, ts, e, G, 1n+d, xs, s, t, c, le, Nil{}, Nil{}, K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), A.Term.alive(z1, ds, Sb.Flags.under(1n+d, G)), a), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z1), Ev.Term.args(z1, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}, False{}) == True{} : Bool}, live.top(z1, ds, self, cols, Z.Tags.under(1n+d, ts), hits, K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}, True{}), hl))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z1), Ev.Term.args(z1, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}, False{}) == True{} : Bool}, live.top(z1, ds, self, cols, Z.Tags.under(1n+d, ts), hits, K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(1n+d, ts), hits}, True{}), hl)))))
    case Bk.Term.App{+z0, +z1, +z2}:
      O.below.app(L.Term.own(z1, ds, e, d, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Z.Args.subst(Con{Ev.Arg{z0, z2}, ys}, e, d)), es)), L.Quan.part(z0, L.Term.own(z2, ds, e, d, Nil{})), Z.Label.of(self, Z.Args.sizes(ds, xs)), own.below(z1, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Con{Ev.Arg{z0, z2}, ys}, es, K.and.l(A.Term.alive(z1, ds, Sb.Flags.under(d, G)), A.Quan.when(z0, A.Term.alive(z2, ds, Sb.Flags.under(d, G))), a), K.and.i(A.Quan.when(z0, A.Term.alive(z2, ds, Sb.Flags.under(d, G))), Z.Args.alive(ys, ds, Sb.Flags.under(d, G)), K.and.r(A.Term.alive(z1, ds, Sb.Flags.under(d, G)), A.Quan.when(z0, A.Term.alive(z2, ds, Sb.Flags.under(d, G))), a), az), K.and.l(Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{})), hl), hc), part.below(z0, L.Term.own(z2, ds, e, d, Nil{}), Z.Label.of(self, Z.Args.sizes(ds, xs)), +z => own.below(z2, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, when.on(z0, A.Term.alive(z2, ds, Sb.Flags.under(d, G)), z, K.and.r(A.Term.alive(z1, ds, Sb.Flags.under(d, G)), A.Quan.when(z0, A.Term.alive(z2, ds, Sb.Flags.under(d, G))), a)), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z2), Ev.Term.args(z2, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z2, ds, self, cols, Z.Tags.under(d, ts), hits, or.on(z0, Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), z, K.and.r(Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{})), hl)))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z2), Ev.Term.args(z2, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z2, ds, self, cols, Z.Tags.under(d, ts), hits, or.on(z0, Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), z, K.and.r(Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}), Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{})), hl)))))))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      O.below.app(L.Quan.part(z0, L.Term.own(z1, ds, e, d, Nil{})), L.Term.own(z2, ds, e, d, Nil{}), Z.Label.of(self, Z.Args.sizes(ds, xs)), part.below(z0, L.Term.own(z1, ds, e, d, Nil{}), Z.Label.of(self, Z.Args.sizes(ds, xs)), +z => own.below(z1, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, when.on(z0, A.Term.alive(z1, ds, Sb.Flags.under(d, G)), z, K.and.l(A.Quan.when(z0, A.Term.alive(z1, ds, Sb.Flags.under(d, G))), A.Term.alive(z2, ds, Sb.Flags.under(d, G)), a)), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z1), Ev.Term.args(z1, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z1, ds, self, cols, Z.Tags.under(d, ts), hits, or.on(z0, Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), z, K.and.l(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{})), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl)))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z1), Ev.Term.args(z1, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z1, ds, self, cols, Z.Tags.under(d, ts), hits, or.on(z0, Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), z, K.and.l(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{})), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl)))))), own.below(z2, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, K.and.r(A.Quan.when(z0, A.Term.alive(z1, ds, Sb.Flags.under(d, G))), A.Term.alive(z2, ds, Sb.Flags.under(d, G)), a), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z2), Ev.Term.args(z2, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z2, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.r(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{})), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z2), Ev.Term.args(z2, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z2, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.r(Lv.Bool.or_else(Bool.not(Ev.Quan.live(z0)), u => Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{})), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl)))))
    case Bk.Term.Prj{+z0}:
      ({==}, own.below(z0, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, a, {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z0), Ev.Term.args(z0, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z0, ds, self, cols, Z.Tags.under(d, ts), hits, hl)), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z0), Ev.Term.args(z0, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z0, ds, self, cols, Z.Tags.under(d, ts), hits, hl))))
    case Bk.Term.Enu{+z0}:
      Unit{}
    case Bk.Term.Lab{+z0}:
      Unit{}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      ({==}, O.below.app(L.Term.own(z1, ds, e, d, Nil{}), L.Term.own(z2, ds, e, d, Nil{}), Z.Label.of(self, Z.Args.sizes(ds, xs)), own.below(z1, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, K.and.l(A.Term.alive(z1, ds, Sb.Flags.under(d, G)), A.Term.alive(z2, ds, Sb.Flags.under(d, G)), a), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z1), Ev.Term.args(z1, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z1, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.l(Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z1), Ev.Term.args(z1, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z1, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.l(Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl)))), own.below(z2, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, K.and.r(A.Term.alive(z1, ds, Sb.Flags.under(d, G)), A.Term.alive(z2, ds, Sb.Flags.under(d, G)), a), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z2), Ev.Term.args(z2, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z2, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.r(Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z2), Ev.Term.args(z2, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z2, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.r(Lv.Term.live(z1, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl))))))
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      ({==}, O.below.app(L.Term.own(z0, ds, e, d, Nil{}), L.Term.own(z2, ds, e, d, Nil{}), Z.Label.of(self, Z.Args.sizes(ds, xs)), own.below(z0, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, K.and.l(A.Term.alive(z0, ds, Sb.Flags.under(d, G)), A.Term.alive(z2, ds, Sb.Flags.under(d, G)), a), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z0), Ev.Term.args(z0, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z0, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.l(Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z0), Ev.Term.args(z0, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z0, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.l(Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl)))), own.below(z2, ds, self, cols, hits, ts, e, G, d, xs, s, t, c, le, Nil{}, Nil{}, K.and.r(A.Term.alive(z0, ds, Sb.Flags.under(d, G)), A.Term.alive(z2, ds, Sb.Flags.under(d, G)), a), {==}, K.p2.snd({Lv.Term.called.head(Ev.Term.head(z2), Ev.Term.args(z2, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z2, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.r(Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl))), K.p2.fst({Lv.Term.called.head(Ev.Term.head(z2), Ev.Term.args(z2, Nil{}), Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}) == True{} : Bool}, {Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, False{}) == True{} : Bool}, live.top(z2, ds, self, cols, Z.Tags.under(d, ts), hits, K.and.r(Lv.Term.live(z0, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), Lv.Term.live(z2, Lv.Guard{ds, self, cols, Z.Tags.under(d, ts), hits}, True{}), hl))))))
