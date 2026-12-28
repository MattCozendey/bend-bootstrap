import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/claims.bend as Cl
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/Names/impl.bend as Nm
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
import ../../shared/wasm/kit.bend as K
import ../impl.bend as F
import ./ask.bend as As
import ./groups.bend as G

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

def kept.at(+S: Tr.Defs(), +j: Nat, +ds: Tr.Defs(), +ks: Tr.Names(), +k: Tr.Name(), f: La.Found<S, j>, hd: Hd.Heads(S, D.Defs.keep(ds, ks)), p: Ps.Place<ds, ks, k, j>) -> HeldD(ds, k):
  match p:
    case Ps.Place{+i, fi, ek, ej}:
      (i, fi, Ps.part_fact(ds, i, ks, ek, (%ej : I.Good<D.Defs.keep(ds, ks), _>; He.fact(S, D.Defs.keep(ds, ks), hd, j, Lp.found_fact(S, j, f)))))

def kept.go(+S: Tr.Defs(), +j: Nat, +ds: Tr.Defs(), +ks: Tr.Names(), +k: Tr.Name(), f: La.Found<S, j>, +hd: Hd.Heads(S, D.Defs.keep(ds, ks)), at: {Lv.Book.index(S, k) == Some{j} : Maybe<&2, Nat>}) -> HeldD(ds, k):
  +e = {Equal.trans(Maybe<&2, Nat>, Lv.Book.index(D.Defs.keep(ds, ks), k), Lv.Book.index(S, k), Some{j}, Equal.sym(Maybe<&2, Nat>, Lv.Book.index(S, k), Lv.Book.index(D.Defs.keep(ds, ks), k), Ps.heads_index(S, D.Defs.keep(ds, ks), k, hd)), at) : {Lv.Book.index(D.Defs.keep(ds, ks), k) == Some{j} : Maybe<&2, Nat>}}
  kept.at(S, j, ds, ks, k, f, hd, Ps.place(ds, ks, k, Ps.index_has(ds, ks, k, Equal.cong(Maybe<&2, Nat>, Bool, m => Ps.Maybe.is(m), Lv.Book.index(D.Defs.keep(ds, ks), k), Some{j}, e)), j, e))

# Law.Made, with the fact as Data
def made(+ds: Tr.Defs(), +ks: Tr.Names(), +real: Nm.Trie<Bool>, +k: Tr.Name(), +j: Nat, f: La.Found<Sb.Defs.made(D.Defs.keep(ds, ks), real), j>,
  at: {Sb.Small.at(Sb.Defs.made(D.Defs.keep(ds, ks), real), k) == Some{j} : Maybe<&2, Nat>}) -> HeldD(ds, k):
  kept.go(Sb.Defs.made(D.Defs.keep(ds, ks), real), j, ds, ks, k, f, Md.made_heads(D.Defs.keep(ds, ks), real, Sb.Defs.is_open(D.Defs.keep(ds, ks), real)), at)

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
      (made(ds, ks, real, k, i, f, at), held(rest, ds, ks, real, p))

def need.good(need: F.Need, +k: U32, +ds: Tr.Defs(), +js: Tr.Names(), h: {F.Need.is_found(k, F.Defs.shelf(ds), js, need) == True{} : Bool}) -> AllD(js, ds):
  match need:
    case F.Need{+ks, +real, _}:
      held(js, ds, ks, real, As.asked(F.Defs.at(As.Kept(ds, ks, real), js, 0n), k, As.Kept(ds, ks, real), js, {==},
        (%Md.book_is(ds, ks, real) : {F.Small.is_found(k, js, _) == True{} : Bool}; h)))

def widths.good(ws: List<&2, F.Width>, +js: Tr.Names(), +k: U32, +ds: Tr.Defs(), +ls: F.Links, h: {F.Widths.are_found(ws, k, F.Defs.shelf(ds), js, ls) == True{} : Bool}) -> AllD(js, ds):
  match ws:
    case Nil{}:
      K.ff(AllD(js, ds), h)
    case Con{+w, +rest}:
      +n = F.Need.group(js, ls, w)
      G.or.else(F.Need.is_found(k, F.Defs.shelf(ds), js, n), u => F.Widths.are_found(rest, k, F.Defs.shelf(ds), js, ls), AllD(js, ds), y => need.good(n, k, ds, js, y), z => widths.good(rest, js, k, ds, ls, z), h)

def groups.good(gs: List<&2, F.Group>, +k: U32, +ds: Tr.Defs(), +ls: F.Links, h: {F.Groups.are_found(k, gs, F.Defs.shelf(ds), ls) == True{} : Bool}) -> AllD(G.Named(gs), ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{F.Group{_, +js}, +rest}:
      G.and.then(F.Group.is_found(k, F.Defs.shelf(ds), js, ls), u => F.Groups.are_found(k, rest, F.Defs.shelf(ds), ls), AllD(List.append(&2, Tr.Name(), js, G.Named(rest)), ds),
        g => r => all.join(js, G.Named(rest), ds, widths.good(F.Widths.for(js), js, k, ds, ls, g), groups.good(rest, k, ds, ls, r)), h)

# The book
# --------

def held.at(+ds: Tr.Defs(), +p: Nat, -k: Tr.Name(), e: {Lv.Book.index(ds, k) == Some{p} : Maybe<&2, Nat>}, h: HeldD(ds, k)) -> I.Good<ds, p>:
  (+i, h) = h
  (ei, g) = h
  %K.some.inj(Nat, i, p, Equal.trans(Maybe<&2, Nat>, Some{i}, Lv.Book.index(ds, k), Some{p}, Equal.sym(Maybe<&2, Nat>, Lv.Book.index(ds, k), Some{i}, ei), e)) : I.Good<ds, _>
  g

# the defs rest, from the index p of ds on, are typed and live as the theory states it
def Typed(-ds: Tr.Defs(), rest: Tr.Defs(), +p: Nat) -> Data:
  Sigma<&2, &2, Cl.Defs.Typed(ds, rest), _ => {Cl.Defs.are_live(rest, p, ds) == True{} : Bool}>

# the fact k of the def at p, as Theory states it
def def.known(+ds: Tr.Defs(), +p: Nat, -k: Tr.Name(), -T: Bk.Term, +v: Bk.Term, -o: Bool, x: Lp.Known<ds, p, Bk.Def{k, T, v, o}>, -t: Tr.Defs(), tl: Cl.Defs.Typed(ds, t), lt: {Cl.Defs.are_live(t, 1n+p, ds) == True{} : Bool}) ->
  Typed(ds, Con{Bk.Def{k, T, v, o}, t}, p):
  match x:
    case Lp.Known{_, pT, pv, ec, lv}:
      +l2 = {(%Equal.sym(Bool, Lv.Def.is_live(ds, p, v), True{}, lv) : {((True{} && _) && Cl.Defs.are_live(t, 1n+p, ds)) == True{} : Bool}; lt) : {((True{} && Lv.Def.is_live(ds, p, v)) && Cl.Defs.are_live(t, 1n+p, ds)) == True{} : Bool}}
      ((pT, pv, tl), (%Equal.sym(Bool, Th.Term.is_closed(v, 0n), True{}, ec) : {((_ && Lv.Def.is_live(ds, p, v)) && Cl.Defs.are_live(t, 1n+p, ds)) == True{} : Bool}; l2))

# the def at p is the one that the fact x is of
def def.typed(+ds: Tr.Defs(), +p: Nat, +k: Tr.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, g: {List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, x: I.Good<ds, p>, -t: Tr.Defs(), r: Typed(ds, t, 1n+p)) ->
  Typed(ds, Con{Bk.Def{k, T, v, o}, t}, p):
  match x:
    case I.Good{k2, T2, v2, o2, at, fi, pT, pv, ec, lv}:
      (tl, lt) = r
      def.known(ds, p, k, T, v, o,
        (%Equal.sym(Bk.Def, Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, K.some.inj(Bk.Def, Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2},
            Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{k, T, v, o}}, List.get(&2, Bk.Def, ds, p), Some{Bk.Def{k2, T2, v2, o2}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, p), Some{Bk.Def{k, T, v, o}}, g), at))) : Lp.Known<ds, p, _>;
          Lp.Known{fi, pT, pv, ec, lv}), t, tl, lt)

def good.go(rest: Tr.Defs(), +ds: Tr.Defs(), +p: Nat, +n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}, +e: {Lp.drop(p, ds) == rest : Tr.Defs()}, a: AllD(Sl.Defs.names(rest), ds)) -> Typed(ds, rest, p):
  match rest:
    case Nil{}:
      (Unit{}, {==})
    case Con{Bk.Def{+k, +T, +v, +o}, +t}:
      (h, a) = a
      +z = G.get.drop(p, ds, Bk.Def{k, T, v, o}, t, e)
      +g = K.p2.fst({List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Tr.Defs()}, z)
      +et = K.p2.snd({List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Tr.Defs()}, z)
      def.typed(ds, p, k, T, v, o, g, held.at(ds, p, k, G.distinct(ds, n)(p, Bk.Def{k, T, v, o}, g), h), t, good.go(t, ds, 1n+p, n, et, a))

# FACT: when the solver finds each def of es, es is typed and live as the theory states it
def found.typed(+k: U32, +es: List<&2, Bk.Def>, +ls: F.Links, h: {F.Defs.are_found(k, es, ls) == True{} : Bool}) ->
  Sigma<&2, &2, Cl.Defs.Typed(es, es), _ => {Cl.Book.is_live(es) == True{} : Bool}>:
  G.and.then(F.Defs.are_new(es, Nm.Trie.empty{}), u => F.Groups.are_found(k, F.Groups.of(es), F.Defs.shelf(es), ls), Typed(es, es, 0n),
    n => s => good.go(es, es, 0n, n, {==}, (%G.named(es) : AllD(_, es); groups.good(F.Groups.of(es), k, es, ls, s))), h)
