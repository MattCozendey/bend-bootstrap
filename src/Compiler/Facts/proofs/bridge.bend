import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/claims.bend as Cl
import ../../../Theory/proofs/typed_data.bend as TD
import ../../Names/impl.bend as Nm
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/laws.bend as La
import ../../../Solver/Core/small.bend as Sb
import ../../../Solver/Core/solver_laws.bend as Sl
import ../../../Solver/Core/proofs/impl.bend as I
import ../../../Solver/Core/proofs/laws.bend as Lp
import ../../../Solver/Core/proofs/heads.bend as He
import ../../../Solver/Core/proofs/heads_typed.bend as Hd
import ../../../Solver/Core/proofs/small.bend as Ps
import ../../../Solver/Core/proofs/small_made.bend as Md
import ../../../Solver/Core/proofs/shelf_tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as F
import ./ask.bend as As
import ./groups.bend as G
import ../../../Solver/Core/proofs/terms.bend as Te

# Facts: a found book is typed as the theory states it
# ====================================================
#
# found.good (./ask.bend) says that each def of a found book is good (D.Def.Good): its typing is Th.Typed, a Type,
# which a proof can not copy. The laws of rewrites (src/Theory/swaps.bend) take the typing as Data (Cl.Defs.Typed, of
# TD.TypedD). The solver's proof builds TypedD and turns it into Th.Typed only at its end (Lp.good_of). So this is
# the walk of found.good once more, with each def's fact kept as it was built (I.Good), and no new rule of typing.

# From the small book to the book
# -------------------------------

# the first def of the name k in ds is good, as the solver's proof built it
def HeldD(-ds: Tr.Defs(), -k: Tr.Name()) -> Data:
  Sigma<&2, &2, Nat, i => Sigma<&2, &2, {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, _ => I.Good<ds, i>>>

# The groups
# ----------

def AllD(ks: Tr.Names(), -ds: Tr.Defs()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<&2, &2, HeldD(ds, k), _ => AllD(rest, ds)>

def all.join(js: Tr.Names(), -ks: Tr.Names(), -ds: Tr.Defs(), a: AllD(js, ds), b: AllD(ks, ds)) -> AllD(List.append(&2, Tr.Name(), js, ks), ds):
  match js:
    case Nil{}:
      b
    case Con{_, rest}:
      (x, a) = a
      (x, all.join(rest, ks, ds, a, b))

def held(js: Tr.Names(), +ds: Tr.Defs(), +ks: Tr.Names(), +real: Nm.Trie<Bool>, p: As.Placed(js, As.Kept(ds, ks, real))) -> AllD(js, ds):
  match js:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (x, p) = p
      (+i, x) = x
      (f, at) = x
      -t3 = Te.index.keep(ds, ks, k)
      +t1 = D.Defs.keep(ds, ks)
      +t4 = Md.made_heads(t1, real, Sb.Defs.is_open(t1, real))
      +t2 = Sb.Defs.made(t1, real)
      ((+e = {Equal.trans(Maybe<&2, Nat>, t3, Lv.Book.index(t2, k), Some{i}, Equal.sym(Maybe<&2, Nat>, Lv.Book.index(t2, k), t3, Ps.heads_index(t2, t1, k, t4)), at) : {t3 == Some{i} : Maybe<&2, Nat>}}; {\{Ps.Place: +i2 => fi => ek => ej => (i2, fi, Ps.part_fact(ds, i2, ks, ek, (%ej : I.Good<t1, _>; He.fact(t2, t1, t4, i, Lp.found_fact(t2, i, f))))); \{}} : @p2: Ps.Place<ds, ks, k, i> -> HeldD(ds, k)}(Ps.place(ds, ks, k, Ps.index_has(ds, ks, k, (%e : {Ps.Maybe.is(t3) == Ps.Maybe.is(_) : Bool}; {==})), i, e))), held(rest, ds, ks, real, p))

def widths.good(ws: List<&2, F.Width>, +js: Tr.Names(), +k: U32, +ds: Tr.Defs(), +ls: F.Links, h: K.Yes(F.Widths.are_found(ws, k, F.Defs.shelf(ds), js, ls))) -> AllD(js, ds):
  match ws:
    case Nil{}:
      K.ff(AllD(js, ds), h)
    case Con{+w, +rest}:
      +n = F.Need.group(js, ls, w)
      G.or.else(F.Need.is_found(k, F.Defs.shelf(ds), js, n), u => F.Widths.are_found(rest, k, F.Defs.shelf(ds), js, ls), AllD(js, ds), y => {\{F.Need: +ks => +real => _ => h2 => held(js, ds, ks, real, As.asked(F.Defs.at(As.Kept(ds, ks, real), js, 0n), k, As.Kept(ds, ks, real), js, {==}, (%Md.book_is(ds, ks, real) : K.Yes(F.Small.is_found(k, js, _)); h2))); \{}} : @need2: F.Need -> @h2: K.Yes(F.Need.is_found(k, F.Defs.shelf(ds), js, need2)) -> AllD(js, ds)}(n, y), z => widths.good(rest, js, k, ds, ls, z), h)

def groups.good(gs: List<&2, F.Group>, +k: U32, +ds: Tr.Defs(), +ls: F.Links, h: K.Yes(F.Groups.are_found(k, gs, F.Defs.shelf(ds), ls))) -> AllD(G.Named(gs), ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{F.Group{_, +js}, +rest}:
      G.and.then(F.Group.is_found(k, F.Defs.shelf(ds), js, ls), u => F.Groups.are_found(k, rest, F.Defs.shelf(ds), ls), AllD(List.append(&2, Tr.Name(), js, G.Named(rest)), ds),
        g => r => all.join(js, G.Named(rest), ds, widths.good(F.Widths.for(js), js, k, ds, ls, g), groups.good(rest, k, ds, ls, r)), h)

# the defs rest, from the index p of ds on, are typed and live as the theory states it
def Typed(-ds: Tr.Defs(), rest: Tr.Defs(), +p: Nat) -> Data:
  Sigma<&2, &2, Cl.Defs.Typed(ds, rest), _ => K.Yes(Cl.Defs.are_live(rest, p, ds))>

# the def at p is the one that the fact x is of
def def.typed(+ds: Tr.Defs(), +p: Nat, +k: Tr.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, g: {List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, x: I.Good<ds, p>, -t: Tr.Defs(), r: Typed(ds, t, 1n+p)) ->
  Typed(ds, Con{Bk.Def{k, T, v, o}, t}, p):
  match x:
    case I.Good{k2, T2, v2, o2, at, fi, pT, pv, ec, lv}:
      (tl, lt) = r
      -t2 = Lv.Def.is_live(ds, p, v)
      -t1 = Cl.Defs.are_live(t, 1n+p, ds)
      {\{Lp.Known: _ => pT2 => pv2 => ec2 => lv2 => (+l2 = {(%Equal.sym(Bool, t2, True{}, lv2) : K.Yes(((True{} && _) && t1)); lt) : K.Yes(((True{} && t2) && t1))}; ((pT2, pv2, tl), (%Equal.sym(Bool, Th.Term.is_closed(v, 0n), True{}, ec2) : K.Yes(((_ && t2) && t1)); l2))); \{}} : @x2: Lp.Known<ds, p, Bk.Def{k, T, v, o}> -> Typed(ds, Con{Bk.Def{k, T, v, o}, t}, p)}((%Equal.sym(Bk.Def, Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, K.some.inj(Bk.Def, Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, (%g : {_ == Some{Bk.Def{k2, T2, v2, o2}} : Maybe<&2, Bk.Def>}; at))) : Lp.Known<ds, p, _>; Lp.Known{fi, pT, pv, ec, lv}))

def good.go(rest: Tr.Defs(), +ds: Tr.Defs(), +p: Nat, +n: K.Yes(F.Defs.are_new(ds, Nm.Trie.empty{})), +e: {Lp.drop(p, ds) == rest : Tr.Defs()}, a: AllD(Sl.Defs.names(rest), ds)) -> Typed(ds, rest, p):
  match rest:
    case Nil{}:
      (Unit{}, {==})
    case Con{Bk.Def{+k, +T, +v, +o}, +t}:
      (h, a) = a
      +z = G.get.drop(p, ds, Bk.Def{k, T, v, o}, t, e)
      +g = K.p2.fst({List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Tr.Defs()}, z)
      +et = K.p2.snd({List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Tr.Defs()}, z)
      def.typed(ds, p, k, T, v, o, g, {\{Tuple: i => \{Tuple: ei => g2 => (%K.some.inj(Nat, i, p, (%ei : {_ == Some{p} : Maybe<&2, Nat>}; G.distinct(ds, n)(p, Bk.Def{k, T, v, o}, g))) : I.Good<ds, _>; g2); \{}}; \{}} : @h3: HeldD(ds, k) -> I.Good<ds, p>}(h), t, good.go(t, ds, 1n+p, n, et, a))
