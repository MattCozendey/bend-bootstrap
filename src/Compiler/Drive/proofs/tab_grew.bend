# Drive: how a template grows
# ===========================
#
# While the optimizer visits more symbols, a template keeps the values that it captured
# first, and the names of these.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./tab_view.bend as Tv
import ./tab_ix.bend as Ti
import ../../../Shared/proofs/kit.bend as Wk
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as W
import ./tab_fuel.bend as Fu
import ../../../Shared/proofs/split.bend as By

def atoms(b: Dr.Abs) -> List<&2, Fl.Atom>:
  match b:
    case Dr.Abs{_, as, _, _, _}:
      as

def vals(b: Dr.Abs) -> Nat:
  Dr.Tab.vals(Dr.Abs.tab(b))

# the names of the values from lo to hi
def Names(t: Dr.Tab, lo: Nat, hi: Nat) -> List<&2, Dr.Sym>:
  match t:
    case Dr.Tab{es, m, _}:
      Dr.Ents.first(es, m, lo, hi)

# c has what b has, and perhaps more; hi is at most how many values b gets
def Grew(-b: Dr.Abs, -c: Dr.Abs, -lo: Nat, -hi: Nat) -> Data:
  R.P3(Sigma<&2, &2, List<&2, Fl.Atom>, bs => {atoms(c) == List.append(&2, Fl.Atom, bs, atoms(b)) : List<&2, Fl.Atom>}>, W.Le(vals(b), vals(c)),
    {Names(Dr.Abs.tab(c), lo, hi) == Names(Dr.Abs.tab(b), lo, hi) : List<&2, Dr.Sym>})

def grew.refl(+b: Dr.Abs, -lo: Nat, -hi: Nat) -> Grew(b, b, lo, hi):
  ((Nil{}, {==}), (W.le.refl(vals(b)), {==}))

def append.assoc(xs: List<&2, Fl.Atom>, +ys: List<&2, Fl.Atom>, +zs: List<&2, Fl.Atom>) -> {List.append(&2, Fl.Atom, List.append(&2, Fl.Atom, xs, ys), zs) == List.append(&2, Fl.Atom, xs, List.append(&2, Fl.Atom, ys, zs)) : List<&2, Fl.Atom>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, i => Con{a, i}, List.append(&2, Fl.Atom, List.append(&2, Fl.Atom, rest, ys), zs), List.append(&2, Fl.Atom, rest, List.append(&2, Fl.Atom, ys, zs)), append.assoc(rest, ys, zs))

def grew.trans(+b: Dr.Abs, +c: Dr.Abs, +d: Dr.Abs, -lo: Nat, -hi: Nat, h: Grew(b, c, lo, hi), g: Grew(c, d, lo, hi)) -> Grew(b, d, lo, hi):
  ((+xs, e), (l, n)) = h
  ((+ys, f), (m, o)) = g
  ((List.append(&2, Fl.Atom, ys, xs), Equal.trans(List<&2, Fl.Atom>, atoms(d), List.append(&2, Fl.Atom, ys, atoms(c)), List.append(&2, Fl.Atom, List.append(&2, Fl.Atom, ys, xs), atoms(b)), f,
      (%Equal.sym(List<&2, Fl.Atom>, atoms(c), List.append(&2, Fl.Atom, xs, atoms(b)), e) : {List.append(&2, Fl.Atom, ys, _) == List.append(&2, Fl.Atom, List.append(&2, Fl.Atom, ys, xs), atoms(b)) : List<&2, Fl.Atom>};
        Equal.sym(List<&2, Fl.Atom>, List.append(&2, Fl.Atom, List.append(&2, Fl.Atom, ys, xs), atoms(b)), List.append(&2, Fl.Atom, ys, List.append(&2, Fl.Atom, xs, atoms(b))), append.assoc(ys, xs, atoms(b)))))),
    (W.le.trans(vals(b), vals(c), vals(d), l, m), Equal.trans(List<&2, Dr.Sym>, Names(Dr.Abs.tab(d), lo, hi), Names(Dr.Abs.tab(c), lo, hi), Names(Dr.Abs.tab(b), lo, hi), o, n)))

# One more name
# -------------

def lt.no(n: Nat, hi: Nat, h: W.Le(hi, n)) -> {Nat.is_lt(n, hi) == False{} : Bool}:
  match n hi:
    case 0n 0n:
      {==}
    case 0n 1n+i:
      K.ff({Nat.is_lt(0n, 1n+i) == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+m 1n+i:
      lt.no(m, i, h)

def names.add(t: Dr.Tab, -nd: Dr.Node, -so: Dr.Sort, -up: Maybe<&2, Nat>, -lo: Nat, -hi: Nat) -> {Names(Dr.Tab.add(t, Dr.Ent{None{}, nd, so, up}), lo, hi) == Names(t, lo, hi) : List<&2, Dr.Sym>}:
  match t:
    case Dr.Tab{+es, +m, _}:
      %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(Dr.Ix.set(es, m, Dr.Ent{None{}, nd, so, up}), m), Some{Dr.Ent{None{}, nd, so, up}}, Ti.set.at(es, m, Dr.Ent{None{}, nd, so, up})) :
        {Dr.First.con(Dr.Ent.place.of(_), m, lo, hi, Dr.Ents.first.go(m, Dr.Ix.set(es, m, Dr.Ent{None{}, nd, so, up}), lo, hi)) == Dr.Ents.first.go(m, es, lo, hi) : List<&2, Dr.Sym>}
      Tv.first.agree(Dr.Ix.set(es, m, Dr.Ent{None{}, nd, so, up}), es, m, lo, hi, Tv.agree.set(es, m, Dr.Ent{None{}, nd, so, up}, m, Wk.le.refl(m)))

# a name for the next value
def names.new(t: Dr.Tab, -so: Dr.Sort, +lo: Nat, +hi: Nat, h: W.Le(hi, Dr.Tab.vals(t))) -> {Names(Dr.Tab.new(t, Dr.Node.any{}, so, None{}), lo, hi) == Names(t, lo, hi) : List<&2, Dr.Sym>}:
  match t:
    case Dr.Tab{+es, +m, +n}:
      %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(Dr.Ix.set(es, m, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}}), m), Some{Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}}}, Ti.set.at(es, m, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}})) :
        {Dr.First.con(Dr.Ent.place.of(_), m, lo, hi, Dr.Ents.first.go(m, Dr.Ix.set(es, m, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}}), lo, hi)) == Dr.Ents.first.go(m, es, lo, hi) : List<&2, Dr.Sym>}
      %Equal.sym(Bool, Nat.is_lt(n, hi), False{}, lt.no(n, hi, h)) : {Dr.First.if(Bool.and(Nat.is_le(lo, n), _), m, Dr.Ents.first.go(m, Dr.Ix.set(es, m, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}}), lo, hi)) == Dr.Ents.first.go(m, es, lo, hi) : List<&2, Dr.Sym>}
      %Equal.sym(Bool, Bool.and(Nat.is_le(lo, n), False{}), False{}, By.bool(Nat.is_le(lo, n), a => {Bool.and(a, False{}) == False{} : Bool}, {==}, {==})) : {Dr.First.if(_, m, Dr.Ents.first.go(m, Dr.Ix.set(es, m, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}}), lo, hi)) == Dr.Ents.first.go(m, es, lo, hi) : List<&2, Dr.Sym>}
      Tv.first.agree(Dr.Ix.set(es, m, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}}), es, m, lo, hi, Tv.agree.set(es, m, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}}, m, Wk.le.refl(m)))

def vals.new(t: Dr.Tab, -so: Dr.Sort) -> W.Le(Dr.Tab.vals(t), Dr.Tab.vals(Dr.Tab.new(t, Dr.Node.any{}, so, None{}))):
  match t:
    case Dr.Tab{_, _, +n}:
      W.le.s(n, n, W.le.refl(n))

# a visit that is done
def Visits(v: Dr.Visit, -b: Dr.Abs, -lo: Nat, -hi: Nat) -> Data:
  match v:
    case Dr.Visit.done{_, c}:
      Grew(b, c, lo, hi)
    case Dr.Visit.con{_, _}:
      Unit
    case Dr.Visit.node{_, _, _}:
      Unit

def miss.grew(b: Dr.Abs, -i: Nat, -so: Dr.Sort, +lo: Nat, +hi: Nat, h: W.Le(hi, vals(b))) -> Visits(Dr.Abs.miss(b, i, so), b, lo, hi):
  match b:
    case Dr.Abs{_, _, +t, _, _}:
      ((Nil{}, {==}), (vals.new(t, so), names.new(t, so, lo, hi, h)))

def fail.grew(b: Dr.Abs, -lo: Nat, -hi: Nat) -> Visits(Dr.Abs.fail(b), b, lo, hi):
  match b:
    case Dr.Abs{_, _, +t, _, _}:
      ((Nil{}, {==}), (W.le.refl(Dr.Tab.vals(t)), {==}))

def data.grew(bd: Bool, +b: Dr.Abs, -i: Nat, -nd: Dr.Node, -so: Dr.Sort, +lo: Nat, +hi: Nat, h: W.Le(hi, vals(b))) -> Visits(Dr.Abs.data(bd, b, i, nd, so), b, lo, hi):
  match bd:
    case True{}:
      miss.grew(b, i, so, lo, hi, h)
    case False{}:
      Unit{}

# Lists of symbols, and frames
# ----------------------------

def Syms(a: Dr.AbsSyms, -b: Dr.Abs, -lo: Nat, -hi: Nat) -> Data:
  match a:
    case Dr.AbsSyms{_, c}:
      Grew(b, c, lo, hi)

def Frs(a: Dr.AbsFrs, -b: Dr.Abs, -lo: Nat, -hi: Nat) -> Data:
  match a:
    case Dr.AbsFrs{_, c}:
      Grew(b, c, lo, hi)

def le.grew(+b: Dr.Abs, +c: Dr.Abs, -lo: Nat, +hi: Nat, h: W.Le(hi, vals(b)), g: Grew(b, c, lo, hi)) -> W.Le(hi, vals(c)):
  (_, (l, _)) = g
  W.le.trans(hi, vals(b), vals(c), h, l)

def syms.con(a: Dr.AbsSyms, -s: Dr.Sym, +b: Dr.Abs, +c: Dr.Abs, -lo: Nat, -hi: Nat, h: Grew(b, c, lo, hi), g: Syms(a, c, lo, hi)) -> Syms(Dr.AbsSyms.con(s, a), b, lo, hi):
  match a:
    case Dr.AbsSyms{_, +d}:
      grew.trans(b, c, d, lo, hi, h, g)

def syms.next(a: Dr.AbsSyms, +b: Dr.Abs, +c: Dr.Abs, -lo: Nat, -hi: Nat, h: Grew(b, c, lo, hi), g: Syms(a, c, lo, hi)) -> Syms(a, b, lo, hi):
  match a:
    case Dr.AbsSyms{_, +d}:
      grew.trans(b, c, d, lo, hi, h, g)

def After(-next: Dr.Abs -> Dr.AbsSyms, -lo: Nat, -hi: Nat) -> Type:
  @+c: Dr.Abs -> W.Le(hi, vals(c)) -> Syms(next(c), c, lo, hi)

def con.grew(a: Dr.AbsSyms, next: Dr.Abs -> Dr.AbsSyms, +b: Dr.Abs, -lo: Nat, +hi: Nat, h: W.Le(hi, vals(b)), +g: Syms(a, b, lo, hi), f: After(next, lo, hi)) -> Syms(Dr.Visit.con.end(a, next), b, lo, hi):
  match a:
    case Dr.AbsSyms{Con{s, Con{t, Nil{}}}, +c}:
      syms.con(next(c), Dr.Sym.con{s, t}, b, c, lo, hi, g, f(c, le.grew(b, c, lo, hi, h, g)))
    case Dr.AbsSyms{Nil{}, +c}:
      syms.next(next(c), b, c, lo, hi, g, f(c, le.grew(b, c, lo, hi, h, g)))
    case Dr.AbsSyms{Con{_, Nil{}}, +c}:
      syms.next(next(c), b, c, lo, hi, g, f(c, le.grew(b, c, lo, hi, h, g)))
    case Dr.AbsSyms{Con{_, Con{_, Con{_, _}}}, +c}:
      syms.next(next(c), b, c, lo, hi, g, f(c, le.grew(b, c, lo, hi, h, g)))

def then.grew(v: Dr.Visit, +b: Dr.Abs, kids: List<&2, Dr.Sym> -> Dr.Abs -> Dr.AbsSyms, next: Dr.Abs -> Dr.AbsSyms, -lo: Nat, +hi: Nat, +h: W.Le(hi, vals(b)), +k: Visits(v, b, lo, hi), g: @+ks: List<&2, Dr.Sym> -> Syms(kids(ks, b), b, lo, hi), f: After(next, lo, hi)) ->
  Syms(Dr.Visit.then(v, b, kids, next), b, lo, hi):
  match v:
    case Dr.Visit.done{s, +c}:
      syms.con(next(c), s, b, c, lo, hi, k, f(c, le.grew(b, c, lo, hi, h, k)))
    case Dr.Visit.con{+x, +y}:
      con.grew(kids([x, y], b), next, b, lo, hi, h, g([x, y]), f)
    case Dr.Visit.node{+i, +nd, +so}:
      {\{Dr.AbsSyms: +ss => \{Dr.Abs: +sn => +as => +t => +ms => +ok => g2 => (+c2 = {Dr.Abs{Con{Dr.Seen{i, Dr.Tab.next(t)}, sn}, as, Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.with(nd, ss), Dr.Node.sort(Dr.Node.with(nd, ss), so, t), None{}}), ms, ok} : Dr.Abs}; +k2 = {grew.trans(b, Dr.Abs{sn, as, t, ms, ok}, c2, lo, hi, g2, ((Nil{}, {==}), ({\{Dr.Tab: _ => _ => n => W.le.refl(n); \{}} : @t2: Dr.Tab -> W.Le(Dr.Tab.vals(t2), Dr.Tab.vals(Dr.Tab.add(t2, Dr.Ent{None{}, Dr.Node.with(nd, ss), Dr.Node.sort(Dr.Node.with(nd, ss), so, t), None{}})))}(t), names.add(t, Dr.Node.with(nd, ss), Dr.Node.sort(Dr.Node.with(nd, ss), so, t), None{}, lo, hi)))) : Grew(b, Dr.Abs{Con{Dr.Seen{i, Dr.Tab.next(t)}, sn}, as, Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.with(nd, ss), Dr.Node.sort(Dr.Node.with(nd, ss), so, t), None{}}), ms, ok}, lo, hi)}; syms.con(next(c2), Dr.Tab.next(t), b, c2, lo, hi, k2, f(c2, le.grew(b, c2, lo, hi, h, k2)))); \{}}; \{}} : @a2: Dr.AbsSyms -> @g2: Syms(a2, b, lo, hi) -> Syms(Dr.Visit.node.end(a2, i, nd, so, next), b, lo, hi)}(kids(Dr.Node.kids(nd), b), g(Dr.Node.kids(nd)))

def syms.grew(n: Nat, +t: Dr.Tab, +bd: Bool, ss: List<&2, Dr.Sym>, +b: Dr.Abs, +lo: Nat, +hi: Nat, +h: W.Le(hi, vals(b))) -> Syms(Dr.Abs.syms(n, t, bd, ss, b), b, lo, hi):
  match n ss:
    case 0n Nil{}:
      grew.refl(b, lo, hi)
    case 1n+_ Nil{}:
      grew.refl(b, lo, hi)
    case 0n Con{_, _}:
      match b:
        case Dr.Abs{_, _, +t3, _, _}:
          ((Nil{}, {==}), (W.le.refl(Dr.Tab.vals(t3)), {==}))
    case 1n+(+m) Con{+s, +rest}:
      then.grew(Dr.Abs.visit(s, t, bd, b), b, ks => c => Dr.Abs.syms(m, t, bd, ks, c), c => Dr.Abs.syms(m, t, bd, rest, c), lo, hi, h, {\{Dr.Sym.imm: _ => grew.refl(b, lo, hi); \{Dr.Sym.con: _ => _ => Unit{}; \{Dr.Sym.nam: +i => By.maybe(Dr.Sym, Dr.Abs.seen(b, i), hit => Visits(Dr.Abs.nam(hit, t, bd, b, i), b, lo, hi), By.bool(Dr.Abs.has_room(b), room => Visits(Dr.Abs.new(room, t, bd, b, i), b, lo, hi), {\{Dr.Ent: \{Some: \{Fl.Atom.imm: _ => \{Dr.Node.fun: _ => _ => _ => _ => _ => +b2 => h2 => Unit{}; \{Dr.Node.pap: _ => _ => _ => _ => _ => +b2 => h2 => Unit{}; \{Dr.Node.exp: _ => _ => _ => _ => +b2 => h2 => Unit{}; \{Dr.Node.tup: _ => _ => _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.row: _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.ctor: _ => _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.part: _ => _ => _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.tail: _ => _ => _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.prim: _ => _ => _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.pick: _ => _ => _ => _ => _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.any: _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.norm: _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.view: _ => _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.two: _ => _ => _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.rest: _ => _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{Dr.Node.open: _ => _ => _ => +b2 => h2 => grew.refl(b2, lo, hi); \{}}}}}}}}}}}}}}}}}; \{Fl.Atom.loc: +j => _ => so => _ => \{Dr.Abs: _ => _ => +t2 => _ => _ => h2 => (([Fl.Atom.loc{j}], {==}), (vals.new(t2, so), names.new(t2, so, lo, hi, h2))); \{}}; \{}}}; \{None: \{Dr.Node.fun: _ => _ => _ => _ => _ => +b2 => h2 => Unit{}; \{Dr.Node.pap: _ => _ => _ => _ => _ => +b2 => h2 => Unit{}; \{Dr.Node.exp: _ => _ => _ => _ => +b2 => h2 => Unit{}; \{Dr.Node.tup: q => x => y => so => _ => +b2 => h2 => data.grew(bd, b2, i, Dr.Node.tup{q, x, y}, so, lo, hi, h2); \{Dr.Node.row: as => so => _ => +b2 => h2 => data.grew(bd, b2, i, Dr.Node.row{as}, so, lo, hi, h2); \{Dr.Node.ctor: k => as => so => _ => +b2 => h2 => data.grew(bd, b2, i, Dr.Node.ctor{k, as}, so, lo, hi, h2); \{Dr.Node.part: _ => _ => _ => so => _ => +b2 => h2 => miss.grew(b2, i, so, lo, hi, h2); \{Dr.Node.tail: _ => _ => _ => so => _ => +b2 => h2 => miss.grew(b2, i, so, lo, hi, h2); \{Dr.Node.prim: _ => _ => _ => so => _ => +b2 => h2 => miss.grew(b2, i, so, lo, hi, h2); \{Dr.Node.pick: _ => _ => _ => _ => _ => so => _ => +b2 => h2 => miss.grew(b2, i, so, lo, hi, h2); \{Dr.Node.any: _ => _ => +b2 => h2 => fail.grew(b2, lo, hi); \{Dr.Node.norm: _ => _ => _ => +b2 => h2 => fail.grew(b2, lo, hi); \{Dr.Node.view: _ => _ => _ => _ => +b2 => h2 => fail.grew(b2, lo, hi); \{Dr.Node.two: _ => _ => _ => _ => _ => +b2 => h2 => fail.grew(b2, lo, hi); \{Dr.Node.rest: _ => _ => _ => _ => +b2 => h2 => fail.grew(b2, lo, hi); \{Dr.Node.open: _ => _ => _ => +b2 => h2 => fail.grew(b2, lo, hi); \{}}}}}}}}}}}}}}}}}; \{}}}; \{}} : @e2: Dr.Ent -> @+b2: Dr.Abs -> @h2: W.Le(hi, vals(b2)) -> Visits(Dr.Abs.ent(e2, bd, b2, i), b2, lo, hi)}(Dr.Tab.at(t, i), b, h), fail.grew(b, lo, hi)), _ => grew.refl(b, lo, hi)); \{}}}} : @s2: Dr.Sym -> Visits(Dr.Abs.visit(s2, t, bd, b), b, lo, hi)}(s),
        ks => syms.grew(m, t, bd, ks, b, lo, hi, h), c => l => syms.grew(m, t, bd, rest, c, lo, hi, l))

def frs.grew(fs: List<&2, Dr.Fr>, +t: Dr.Tab, +mk: Dr.Mark, +b: Dr.Abs, +lo: Nat, +hi: Nat, +h: W.Le(hi, vals(b))) -> Frs(Dr.Abs.frs(t, fs, mk, b), b, lo, hi):
  match fs:
    case Nil{}:
      grew.refl(b, lo, hi)
    case Con{Dr.Fr{+f, +vs, +mk0}, +rest}:
      %Equal.sym(Dr.AbsFrs, Dr.Abs.frs(t, fs, mk, b), Dr.AbsFrs.then(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, vs, b), f, mk, b2 => Dr.Abs.frs(t, rest, Dr.Mark.some{}, b2)), Fu.frs.is(t, f, vs, mk0, rest, mk, b)) : Frs(_, b, lo, hi)
      {\{Dr.AbsSyms: vs2 => +c2 => +g3 => {\{Dr.AbsFrs: _ => +d => g2 => grew.trans(b, c2, d, lo, hi, g3, g2); \{}} : @a2: Dr.AbsFrs -> @g2: Frs(a2, c2, lo, hi) -> Frs(Dr.AbsFrs.con(Dr.Fr{f, vs2, mk}, a2), b, lo, hi)}(Dr.Abs.frs(t, rest, Dr.Mark.some{}, c2), frs.grew(rest, t, Dr.Mark.some{}, c2, lo, hi, le.grew(b, c2, lo, hi, h, g3))); \{}} : @a3: Dr.AbsSyms -> @+g3: Syms(a3, b, lo, hi) -> Frs(Dr.AbsFrs.then(a3, f, mk, c => Dr.Abs.frs(t, rest, Dr.Mark.some{}, c)), b, lo, hi)}(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, vs, b), syms.grew(Dr.Abs.fuel(), t, False{}, vs, b, lo, hi, h))
