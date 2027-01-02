# Drive: the names of a book
# ==========================
#
# A name has a def in the book, or no template. What the book's def takes is what its code
# says: only a function has arguments.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Build/impl.bend as Bd
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./tab_kit.bend as K
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_homes.bend as H
import ./run_look.bend as Lo
import ./call_defs.bend as Cf
import ./made_names.bend as Mn
import ../../Flow/spec.bend as Fs
import ../../../Shared/proofs/split.bend as By

# the book has no def k, or it has d
def book.case(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -G: Type,
  a: @+g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>} -> @+f: {Cd.Def.find(Bw.Book.made(ds), k) == None{} : Maybe<&2, Cd.Def>} -> G, b: @+d: Bk.Def -> @+at: S.Def.at(ds, k, d) -> G) -> G:
  {\{Some: +v => +g2 => +f2 => a2 => b(Cf.core(k, v), g2); \{None: +g2 => +f2 => a2 => a2(g2, f2); \{}}} : @m2: Maybe<Bk.Term> -> @+g2: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(m2, k) : Maybe<&2, Bk.Def>} -> @+f2: {Cd.Def.find(Bw.Book.made(ds), k) == Bw.Maybe.with(Bw.Book.found(ds), Sg.dfm(m2, Nv.Sigs.of(ds), k)) : Maybe<&2, Cd.Def>} -> @a2: (@+g2: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>} -> @+f2: {Cd.Def.find(Bw.Book.made(ds), k) == None{} : Maybe<&2, Cd.Def>} -> G) -> G}(Gh.bod(El.Book.get(ds, k)), Cf.get(ds, k), Cf.find.dfm(ds, k), a)

def entries.none(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, e: {Cd.Def.find(kd, k) == None{} : Maybe<&2, Cd.Def>}) -> Lo.Lacks(B.Entries.specs(kd, ds), Nt.Fn.def{s, k, u}):
  match kd:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      {\{True: q2 => e3 => ih2 => K.none.some(Cd.Def, Lo.Lacks(B.Entries.specs(Con{d, rest}, ds), Nt.Fn.def{s, k, u}), d, Equal.sym(Maybe<&2, Cd.Def>, Some{d}, None{}, e3)); \{False: q2 => e3 => ih2 => (By.bool(Nt.Side.is_eq(Nt.Side.call{}, s), a => {Bool.and(Bool.and(a, Sd.Name.is_eq(Cd.Def.name(d), k)), Nat.is_eq(0n, u)) == False{} : Bool}, (%Equal.sym(Bool, Sd.Name.is_eq(Cd.Def.name(d), k), False{}, q2) : {Bool.and(_, Nat.is_eq(0n, u)) == False{} : Bool}; {==}), {==}), ih2(e3)); \{}}} : @b2: Bool -> @q2: {Sd.Name.is_eq(Cd.Def.name(d), k) == b2 : Bool} -> @e3: {Cd.Def.find.if(b2, d, x => Cd.Def.find(rest, k)) == None{} : Maybe<&2, Cd.Def>} -> @ih2: (@e3: {Cd.Def.find(rest, k) == None{} : Maybe<&2, Cd.Def>} -> Lo.Lacks(B.Entries.specs(rest, ds), Nt.Fn.def{s, k, u})) -> Lo.Lacks(B.Entries.specs(Con{d, rest}, ds), Nt.Fn.def{s, k, u})}(Sd.Name.is_eq(Cd.Def.name(d), k), {==}, e, e2 => entries.none(rest, ds, s, k, u, e2))

# no template has its name
def unknown(-G: Type, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}, +f: {Cd.Def.find(Bw.Book.made(ds), k) == None{} : Maybe<&2, Cd.Def>},
  e: Lo.Found(H.Tpls(n, ds, hs), Nt.Fn.def{s, k, u}, t)) -> G:
  +j = {Nt.Fn.def{s, k, u} : Nt.Fn}
  +a = List.append(&2, D.Spec, B.Start.specs(ds), B.Homes.specs(hs, n, ds))
  K.none.some(Dr.Tpl, G, t, (%g : {D.Spec.find(B.Home.specs.of(_, s, n, ds), j) == Some{t} : Maybe<&2, Dr.Tpl>};
    Lo.homes.find(hs, n, ds, Nt.Home.def{s, k}, u, t,
      (%Lo.find.skip(B.Start.specs(ds), B.Homes.specs(hs, n, ds), j, Lo.lacks.home(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, H.fine.named(B.Start.specs(ds), Nt.Home.rt{}, Fs.Prog.start(), H.start.fine(ds)))) : {_ == Some{t} : Maybe<&2, Dr.Tpl>};
        (%Lo.find.skip(B.Entries.specs(Bw.Book.made(ds), ds), a, j, entries.none(Bw.Book.made(ds), ds, s, k, u, f)) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e)))))

# the arguments of the def d are those of its name
def args(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d)) -> {Fc.Info.args(D.Info.of(ds, k)) == Dr.Info.ds(S.Def.info(ds, d)) : List<&2, Bool>}:
  {\{Tuple: _ => \{Tuple: i => _ => (%Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{S.Def.info(ds, d)}, i) : {Fc.Info.args(_) == Dr.Info.ds(S.Def.info(ds, d)) : List<&2, Bool>}; {\{Fc.Info: _ => _ => _ => _ => _ => {==}; \{}} : @i2: Fc.Info -> {Fc.Info.args(Some{i2}) == Dr.Info.ds(i2) : List<&2, Bool>}}(S.Def.info(ds, d))); \{}}; \{}} : @h2: Mn.Known(ds, k, d) -> {Fc.Info.args(D.Info.of(ds, k)) == Dr.Info.ds(S.Def.info(ds, d)) : List<&2, Bool>}}(Mn.known(ds, k, d, at))

def code(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d)) -> {Cd.Def.find(Bw.Book.made(ds), k) == Some{S.Def.code(ds, d)} : Maybe<&2, Cd.Def>}:
  {\{Tuple: _ => \{Tuple: _ => f => f; \{}}; \{}} : @h2: Mn.Known(ds, k, d) -> {Cd.Def.find(Bw.Book.made(ds), k) == Some{S.Def.code(ds, d)} : Maybe<&2, Cd.Def>}}(Mn.known(ds, k, d, at))

def name(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d)) -> {k == Cd.Def.name(S.Def.code(ds, d)) : List<&2, Word(8n)>}:
  {\{Tuple: e => _ => e; \{}} : @h2: Mn.Known(ds, k, d) -> {k == Cd.Def.name(S.Def.code(ds, d)) : List<&2, Word(8n)>}}(Mn.known(ds, k, d, at))

def info(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d)) -> {D.Info.of(ds, k) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}:
  {\{Tuple: _ => \{Tuple: i => _ => i; \{}}; \{}} : @h2: Mn.Known(ds, k, d) -> {D.Info.of(ds, k) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}}(Mn.known(ds, k, d, at))
