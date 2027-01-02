# flat: Flat writes the plain code and its blocks
# ===============================================
#
# Flat goes through a code of K with its levels in trees, and puts each block that it made
# in front of the others. What it gives is the code of run_code.bend and the blocks of
# run_sites.bend.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Levels/impl.bend as Ls
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_nat.bend as W
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_code.bend as C
import ./run_sites.bend as St
import ./run_levels.bend as L
import ./run_shapes.bend as F
import ./run_kind.bend as K
import ../../../Shared/proofs/split.bend as By

# Levels
# ------

# how Flat has the level l
def Lv.sym(l: Ps.Lv) -> Fa.Sym:
  match l:
    case Ps.Lv.term{a}:
      Fa.Sym.atom{a}
    case Ps.Lv.list{a, _}:
      Fa.Sym.atom{a}
    case Ps.Lv.con{i, a, b}:
      Fa.Sym.list{i, Lv.sym(a), Lv.sym(b)}

def Lvs.syms(ls: List<&2, Ps.Lv>) -> List<&2, Fa.Sym>:
  match ls:
    case Nil{}:
      ls
    case Con{l, rest}:
      Con{Lv.sym(l), Lvs.syms(rest)}

# its environment, for the levels ls
def Env.is(ls: List<&2, Ps.Lv>) -> Fa.Env():
  L.pushes(Fa.Sym, Lvs.syms(ls), Ls.Levels.none(Fa.Sym))

def sym.at(l: Ps.Lv) -> {Fa.Sym.at(Lv.sym(l)) == Ps.Lv.at(l) : Fl.Atom}:
  match l:
    case Ps.Lv.term{_}:
      {==}
    case Ps.Lv.list{_, _}:
      {==}
    case Ps.Lv.con{_, _, _}:
      {==}

def syms.get(ls: List<&2, Ps.Lv>, i: Nat) -> {L.get(Fa.Sym, Lvs.syms(ls), i, Fa.Sym.imm(Fl.Val.nil{})) == Lv.sym(Ps.Lvs.at(ls, i)) : Fa.Sym}:
  match ls i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      syms.get(rest, p)

def syms.app(ls: List<&2, Ps.Lv>, -ms: List<&2, Ps.Lv>) -> {Lvs.syms(Ps.Lvs.append(ls, ms)) == List.append(&2, Fa.Sym, Lvs.syms(ls), Lvs.syms(ms)) : List<&2, Fa.Sym>}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, rest}:
      Equal.cong(List<&2, Fa.Sym>, List<&2, Fa.Sym>, xs => Con{Lv.sym(l), xs}, Lvs.syms(Ps.Lvs.append(rest, ms)), List.append(&2, Fa.Sym, Lvs.syms(rest), Lvs.syms(ms)), syms.app(rest, ms))

# more levels are more pushes
def env.app(+ls: List<&2, Ps.Lv>, +ms: List<&2, Ps.Lv>) -> {Env.is(Ps.Lvs.append(ls, ms)) == L.pushes(Fa.Sym, Lvs.syms(ms), Env.is(ls)) : Fa.Env()}:
  %Equal.sym(List<&2, Fa.Sym>, Lvs.syms(Ps.Lvs.append(ls, ms)), List.append(&2, Fa.Sym, Lvs.syms(ls), Lvs.syms(ms)), syms.app(ls, ms)) : {L.pushes(Fa.Sym, _, Ls.Levels.none(Fa.Sym)) == L.pushes(Fa.Sym, Lvs.syms(ms), Env.is(ls)) : Fa.Env()}
  L.pushes.app(Fa.Sym, Lvs.syms(ls), Lvs.syms(ms), Ls.Levels.none(Fa.Sym))

def syms.fill(ls: List<&2, Ps.Lv>, i: Nat) -> {Lvs.syms(Ps.Lvs.fill(ls, i)) == Lvs.syms(ls) : List<&2, Fa.Sym>}:
  match ls i:
    case Nil{} _:
      {==}
    case Con{+l, +rest} 0n:
      Equal.cong(Fa.Sym, List<&2, Fa.Sym>, x => Con{x, Lvs.syms(rest)}, Lv.sym(Ps.Lv.fill(l)), Lv.sym(l), {\{Ps.Lv.term: _ => {==}; \{Ps.Lv.list: _ => \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Ps.Lv.con: _ => _ => _ => {==}; \{}}}} : @l2: Ps.Lv -> {Lv.sym(Ps.Lv.fill(l2)) == Lv.sym(l2) : Fa.Sym}}(l))
    case Con{+l, +rest} 1n+(+p):
      Equal.cong(List<&2, Fa.Sym>, List<&2, Fa.Sym>, xs => Con{Lv.sym(l), xs}, Lvs.syms(Ps.Lvs.fill(rest, p)), Lvs.syms(rest), syms.fill(rest, p))

# Atoms
# -----

# what an atom of K is
def env.sym(+ls: List<&2, Ps.Lv>, a: Cd.Atom) -> {Fa.Env.sym(Env.is(ls), a) == Lv.sym(Ps.Atom.lv(ls, a)) : Fa.Sym}:
  match a:
    case Cd.Atom.loc{+i}:
      Equal.trans(Fa.Sym, Fa.Env.sym(Env.is(ls), a), L.get(Fa.Sym, Lvs.syms(ls), i, Fa.Sym.imm(Fl.Val.nil{})), Lv.sym(Ps.Lvs.at(ls, i)), L.list.at(Fa.Sym, Lvs.syms(ls), i, Fa.Sym.imm(Fl.Val.nil{})), syms.get(ls, i))
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

def atom.is(+ls: List<&2, Ps.Lv>, +a: Cd.Atom) -> {Fa.Atom.flat(Env.is(ls), a) == C.Atom.at(ls, a) : Fl.Atom}:
  %Equal.sym(Fa.Sym, Fa.Env.sym(Env.is(ls), a), Lv.sym(Ps.Atom.lv(ls, a)), env.sym(ls, a)) : {Fa.Sym.at(_) == C.Atom.at(ls, a) : Fl.Atom}
  sym.at(Ps.Atom.lv(ls, a))

def atoms.is(+ls: List<&2, Ps.Lv>, as: List<&2, Cd.Atom>) -> {Fa.Atoms.flat(Env.is(ls), as) == C.Atoms.at(ls, as) : List<&2, Fl.Atom>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(List<&2, Fl.Atom>, Con{Fa.Atom.flat(Env.is(ls), a), Fa.Atoms.flat(Env.is(ls), rest)}, Con{C.Atom.at(ls, a), Fa.Atoms.flat(Env.is(ls), rest)}, Con{C.Atom.at(ls, a), C.Atoms.at(ls, rest)},
        Equal.cong(Fl.Atom, List<&2, Fl.Atom>, x => Con{x, Fa.Atoms.flat(Env.is(ls), rest)}, Fa.Atom.flat(Env.is(ls), a), C.Atom.at(ls, a), atom.is(ls, a)),
        Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, xs => Con{C.Atom.at(ls, a), xs}, Fa.Atoms.flat(Env.is(ls), rest), C.Atoms.at(ls, rest), atoms.is(ls, rest)))

# the levels of a cut
def cut.go(as: List<&2, Cd.Atom>, +ls: List<&2, Ps.Lv>, +new: Fa.Env()) -> {Fa.Env.cut(as, Env.is(ls), new) == L.pushes(Fa.Sym, Lvs.syms(Ps.Atoms.lvs(ls, as)), new) : Fa.Env()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      %Equal.sym(Fa.Sym, Fa.Env.sym(Env.is(ls), a), Lv.sym(Ps.Atom.lv(ls, a)), env.sym(ls, a)) :
        {Fa.Env.cut(rest, Env.is(ls), Fa.Env.push(new, _)) == L.pushes(Fa.Sym, Lvs.syms(Ps.Atoms.lvs(ls, rest)), Fa.Env.push(new, Lv.sym(Ps.Atom.lv(ls, a)))) : Fa.Env()}
      cut.go(rest, ls, Fa.Env.push(new, Lv.sym(Ps.Atom.lv(ls, a))))

# the levels of n new values
def env.levels(n: Nat, +i: Nat, +env: Fa.Env()) -> {Fa.Env.levels(n, i, env) == L.pushes(Fa.Sym, Lvs.syms(Ps.Lvs.terms(n, i)), env) : Fa.Env()}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      env.levels(p, 1n+i, Fa.Env.level(env, i))

def env.terms(+ls: List<&2, Ps.Lv>, +n: Nat, +i: Nat) -> {Fa.Env.levels(n, i, Env.is(ls)) == Env.is(Ps.Lvs.append(ls, Ps.Lvs.terms(n, i))) : Fa.Env()}:
  Equal.trans(Fa.Env(), Fa.Env.levels(n, i, Env.is(ls)), L.pushes(Fa.Sym, Lvs.syms(Ps.Lvs.terms(n, i)), Env.is(ls)), Env.is(Ps.Lvs.append(ls, Ps.Lvs.terms(n, i))), env.levels(n, i, Env.is(ls)),
    Equal.sym(Fa.Env(), Env.is(Ps.Lvs.append(ls, Ps.Lvs.terms(n, i))), L.pushes(Fa.Sym, Lvs.syms(Ps.Lvs.terms(n, i)), Env.is(ls)), env.app(ls, Ps.Lvs.terms(n, i))))

# Captured values
# ---------------

def Lvs.ats(ms: List<&2, Ps.Lv>) -> List<&2, Fl.Atom>:
  match ms:
    case Nil{}:
      ms
    case Con{l, rest}:
      Con{Ps.Lv.at(l), Lvs.ats(rest)}

def ats.is(+ls: List<&2, Ps.Lv>, as: List<&2, Cd.Atom>) -> {C.Atoms.at(ls, as) == Lvs.ats(Ps.Atoms.lvs(ls, as)) : List<&2, Fl.Atom>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, xs => Con{C.Atom.at(ls, a), xs}, C.Atoms.at(ls, rest), Lvs.ats(Ps.Atoms.lvs(ls, rest)), ats.is(ls, rest))

def move.at(l: Ps.Lv, -i: Nat) -> {Ps.Lv.at(Ps.Lv.move(l, i)) == Fl.Atom.loc{i} : Fl.Atom}:
  match l:
    case Ps.Lv.term{_}:
      {==}
    case Ps.Lv.list{_, _}:
      {==}
    case Ps.Lv.con{_, _, _}:
      {==}

# what Flat finds in the levels ms, for a block that has them from its value i on
def Caps.is(-ms: List<&2, Ps.Lv>, -i: Nat, -last: List<&2, Fl.Atom>) -> Data:
  {Fa.Caps.of(Lvs.ats(ms), i, last) == Fa.Caps{C.Held.atoms(ms), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms, i)), last)} : Fa.Caps}

def caps.is(ms: List<&2, Ps.Lv>, +i: Nat, +last: List<&2, Fl.Atom>) -> Caps.is(ms, i, last):
  match ms:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      {\{Fl.Atom.imm: +v => e2 => (%Equal.sym(Fa.Caps, Fa.Caps.of(Lvs.ats(rest), i, last), Fa.Caps{C.Held.atoms(rest), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, i)), last)}, caps.is(rest, i, last)) : {Fa.Caps.known(Fl.Atom.imm{v}, _) == Fa.Caps{C.Held.atoms(rest), Con{Ps.Lv.at(l), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, i)), last)}} : Fa.Caps}; %Equal.sym(Fl.Atom, Ps.Lv.at(l), Fl.Atom.imm{v}, e2) : {Fa.Caps{C.Held.atoms(rest), Con{Fl.Atom.imm{v}, List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, i)), last)}} == Fa.Caps{C.Held.atoms(rest), Con{_, List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, i)), last)}} : Fa.Caps}; {==}); \{Fl.Atom.loc: +j => e2 => (%Equal.sym(Fa.Caps, Fa.Caps.of(Lvs.ats(rest), 1n+i, last), Fa.Caps{C.Held.atoms(rest), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, 1n+i)), last)}, caps.is(rest, 1n+i, last)) : {Fa.Caps.con(Fl.Atom.loc{j}, Fl.Atom.loc{i}, _) == Fa.Caps{Con{Fl.Atom.loc{j}, C.Held.atoms(rest)}, Con{Ps.Lv.at(Ps.Lv.move(l, i)), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, 1n+i)), last)}} : Fa.Caps}; %Equal.sym(Fl.Atom, Ps.Lv.at(Ps.Lv.move(l, i)), Fl.Atom.loc{i}, move.at(l, i)) : {Fa.Caps{Con{Fl.Atom.loc{j}, C.Held.atoms(rest)}, Con{Fl.Atom.loc{i}, List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, 1n+i)), last)}} == Fa.Caps{Con{Fl.Atom.loc{j}, C.Held.atoms(rest)}, Con{_, List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, 1n+i)), last)}} : Fa.Caps}; {==}); \{}}} : @a2: Fl.Atom -> @e2: {Ps.Lv.at(l) == a2 : Fl.Atom} -> {Fa.Caps.of(Con{a2, Lvs.ats(rest)}, i, last) == Fa.Caps{C.Held.atoms.con(a2, C.Held.atoms(rest)), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.con(a2, l, i, j2 => Ps.Held.levels(rest, j2))), last)} : Fa.Caps}}(Ps.Lv.at(l), {==})

def count.is(ms: List<&2, Ps.Lv>, +i: Nat) -> {List.length(&2, Fl.Atom, C.Held.atoms(ms)) == Ps.Held.count(Ps.Held.levels(ms, i)) : Nat}:
  match ms:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      {\{Fl.Atom.imm: +v => e2 => (%Equal.sym(Fl.Atom, Ps.Lv.at(l), Fl.Atom.imm{v}, e2) : {List.length(&2, Fl.Atom, C.Held.atoms(rest)) == List.length(&2, Nat, Ps.Held.sizes.con(_, Ps.Lv.size(l), Ps.Held.sizes(Ps.Held.levels(rest, i)))) : Nat}; count.is(rest, i)); \{Fl.Atom.loc: _ => e2 => (%Equal.sym(Fl.Atom, Ps.Lv.at(Ps.Lv.move(l, i)), Fl.Atom.loc{i}, move.at(l, i)) : {1n+List.length(&2, Fl.Atom, C.Held.atoms(rest)) == List.length(&2, Nat, Ps.Held.sizes.con(_, Ps.Lv.size(Ps.Lv.move(l, i)), Ps.Held.sizes(Ps.Held.levels(rest, 1n+i)))) : Nat}; Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Fl.Atom, C.Held.atoms(rest)), Ps.Held.count(Ps.Held.levels(rest, 1n+i)), count.is(rest, 1n+i))); \{}}} : @a2: Fl.Atom -> @e2: {Ps.Lv.at(l) == a2 : Fl.Atom} -> {List.length(&2, Fl.Atom, C.Held.atoms.con(a2, C.Held.atoms(rest))) == Ps.Held.count(Ps.Held.con(a2, l, i, j => Ps.Held.levels(rest, j))) : Nat}}(Ps.Lv.at(l), {==})

def Atoms.syms(as: List<&2, Fl.Atom>) -> List<&2, Fa.Sym>:
  match as:
    case Nil{}:
      as
    case Con{a, rest}:
      Con{Fa.Sym.atom{a}, Atoms.syms(rest)}

def Held.is(-ms: List<&2, Ps.Lv>, -i: Nat) -> Data:
  {Atoms.syms(Lvs.ats(Ps.Held.levels(ms, i))) == Lvs.syms(Ps.Held.levels(ms, i)) : List<&2, Fa.Sym>}

def held.is(ms: List<&2, Ps.Lv>, +i: Nat) -> Held.is(ms, i):
  match ms:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      {\{Fl.Atom.imm: +v => e3 => (%{\{Ps.Lv.term: _ => e2 => {==}; \{Ps.Lv.list: _ => _ => e2 => {==}; \{Ps.Lv.con: +i2 => +a4 => +b => e2 => B.ff({Fa.Sym.atom{Fl.Atom.loc{i2}} == Fa.Sym.list{i2, Lv.sym(a4), Lv.sym(b)} : Fa.Sym}, Equal.cong(Fl.Atom, Bool, a3 => {\{Fl.Atom.imm: _ => True{}; \{Fl.Atom.loc: _ => False{}; \{}}} : @a2: Fl.Atom -> Bool}(a3), Fl.Atom.loc{i2}, Fl.Atom.imm{v}, e2)); \{}}}} : @l2: Ps.Lv -> @e2: {Ps.Lv.at(l2) == Fl.Atom.imm{v} : Fl.Atom} -> {Fa.Sym.atom{Ps.Lv.at(l2)} == Lv.sym(l2) : Fa.Sym}}(l, e3) : {Con{Fa.Sym.atom{Ps.Lv.at(l)}, Atoms.syms(Lvs.ats(Ps.Held.levels(rest, i)))} == Con{_, Lvs.syms(Ps.Held.levels(rest, i))} : List<&2, Fa.Sym>}; Equal.cong(List<&2, Fa.Sym>, List<&2, Fa.Sym>, xs => Con{Fa.Sym.atom{Ps.Lv.at(l)}, xs}, Atoms.syms(Lvs.ats(Ps.Held.levels(rest, i))), Lvs.syms(Ps.Held.levels(rest, i)), held.is(rest, i))); \{Fl.Atom.loc: _ => e3 => (%Equal.sym(Fl.Atom, Ps.Lv.at(Ps.Lv.move(l, i)), Fl.Atom.loc{i}, move.at(l, i)) : {Con{Fa.Sym.atom{_}, Atoms.syms(Lvs.ats(Ps.Held.levels(rest, 1n+i)))} == Con{Lv.sym(Ps.Lv.move(l, i)), Lvs.syms(Ps.Held.levels(rest, 1n+i))} : List<&2, Fa.Sym>}; %Equal.sym(Fa.Sym, Lv.sym(Ps.Lv.move(l, i)), Fa.Sym.atom{Fl.Atom.loc{i}}, {\{Ps.Lv.term: _ => {==}; \{Ps.Lv.list: _ => _ => {==}; \{Ps.Lv.con: _ => _ => _ => {==}; \{}}}} : @l3: Ps.Lv -> {Lv.sym(Ps.Lv.move(l3, i)) == Fa.Sym.atom{Fl.Atom.loc{i}} : Fa.Sym}}(l)) : {Con{Fa.Sym.atom{Fl.Atom.loc{i}}, Atoms.syms(Lvs.ats(Ps.Held.levels(rest, 1n+i)))} == Con{_, Lvs.syms(Ps.Held.levels(rest, 1n+i))} : List<&2, Fa.Sym>}; Equal.cong(List<&2, Fa.Sym>, List<&2, Fa.Sym>, xs => Con{Fa.Sym.atom{Fl.Atom.loc{i}}, xs}, Atoms.syms(Lvs.ats(Ps.Held.levels(rest, 1n+i))), Lvs.syms(Ps.Held.levels(rest, 1n+i)), held.is(rest, 1n+i))); \{}}} : @a5: Fl.Atom -> @e3: {Ps.Lv.at(l) == a5 : Fl.Atom} -> {Atoms.syms(Lvs.ats(Ps.Held.con(a5, l, i, j => Ps.Held.levels(rest, j)))) == Lvs.syms(Ps.Held.con(a5, l, i, j => Ps.Held.levels(rest, j))) : List<&2, Fa.Sym>}}(Ps.Lv.at(l), {==})

def with.is(as: List<&2, Fl.Atom>, +env: Fa.Env()) -> {Fa.Env.with(as, env) == L.pushes(Fa.Sym, Atoms.syms(as), env) : Fa.Env()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      with.is(rest, Fa.Env.push(env, Fa.Sym.atom{a}))

def atoms.app(as: List<&2, Fl.Atom>, -bs: List<&2, Fl.Atom>) -> {Atoms.syms(List.append(&2, Fl.Atom, as, bs)) == List.append(&2, Fa.Sym, Atoms.syms(as), Atoms.syms(bs)) : List<&2, Fa.Sym>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      Equal.cong(List<&2, Fa.Sym>, List<&2, Fa.Sym>, xs => Con{Fa.Sym.atom{a}, xs}, Atoms.syms(List.append(&2, Fl.Atom, rest, bs)), List.append(&2, Fa.Sym, Atoms.syms(rest), Atoms.syms(bs)), atoms.app(rest, bs))

def first.is(l: Bool) -> {Atoms.syms([Fl.Atom.loc{0n}]) == Lvs.syms([Ps.Lv.first(l)]) : List<&2, Fa.Sym>}:
  match l:
    case True{}:
      {==}
    case False{}:
      {==}

# Blocks
# ------

def rev.app(as: List<&2, Fl.Block>, -bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>) -> {Fa.Blocks.rev(List.append(&2, Fl.Block, as, bs), r) == Fa.Blocks.rev(bs, Fa.Blocks.rev(as, r)) : List<&2, Fl.Block>}:
  match as:
    case Nil{}:
      {==}
    case Con{+b, rest}:
      rev.app(rest, bs, Con{b, r})

def rev.rev(as: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, -q: List<&2, Fl.Block>) -> {Fa.Blocks.rev(Fa.Blocks.rev(as, r), q) == Fa.Blocks.rev(r, List.append(&2, Fl.Block, as, q)) : List<&2, Fl.Block>}:
  match as:
    case Nil{}:
      {==}
    case Con{+b, rest}:
      rev.rev(rest, Con{b, r}, q)

def app.nil(as: List<&2, Fl.Block>) -> {List.append(&2, Fl.Block, as, Nil{}) == as : List<&2, Fl.Block>}:
  match as:
    case Nil{}:
      {==}
    case Con{+b, rest}:
      Equal.cong(List<&2, Fl.Block>, List<&2, Fl.Block>, xs => Con{b, xs}, List.append(&2, Fl.Block, rest, Nil{}), rest, app.nil(rest))

# the blocks in the order of the program again
def rev.back(+as: List<&2, Fl.Block>) -> {Fa.Blocks.rev(Fa.Blocks.rev(as, Nil{}), Nil{}) == as : List<&2, Fl.Block>}:
  Equal.trans(List<&2, Fl.Block>, Fa.Blocks.rev(Fa.Blocks.rev(as, Nil{}), Nil{}), List.append(&2, Fl.Block, as, Nil{}), as, rev.rev(as, Nil{}, Nil{}), app.nil(as))

def sites.app(as: List<&2, Ps.Site>, -bs: List<&2, Ps.Site>) -> {List.length(&2, Ps.Site, List.append(&2, Ps.Site, as, bs)) == Nat.add(List.length(&2, Ps.Site, as), List.length(&2, Ps.Site, bs)) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Ps.Site, List.append(&2, Ps.Site, rest, bs)), Nat.add(List.length(&2, Ps.Site, rest), List.length(&2, Ps.Site, bs)), sites.app(rest, bs))

# the code after a function or a thunk gives its value a
def hold.of(as: List<&2, Fl.Atom>, +w: Fl.Val, +op: Fl.Op, +n: Nat, -rest: Fl.Atom -> Nat -> Fa.Flat, +bs: List<&2, Fl.Block>, +u: Nat, q: @+a: Fl.Atom -> @+m: Nat -> {rest(a, m) == Fa.Flat{Fl.Code.ret{a}, bs, u} : Fa.Flat}) ->
  {Fa.Flat.hold(as, w, op, n, rest) == Fa.Flat{C.Hold.code(as, w, op, n), bs, u} : Fa.Flat}:
  match as:
    case Nil{}:
      q(Fl.Atom.imm{w}, n)
    case Con{_, _}:
      %Equal.sym(Fa.Flat, rest(Fl.Atom.loc{n}, 1n+n), Fa.Flat{Fl.Code.ret{Fl.Atom.loc{n}}, bs, u}, q(Fl.Atom.loc{n}, 1n+n)) : {Fa.Flat.with(_, c => Fl.Code.op{op, c}) == Fa.Flat{Fl.Code.op{op, Fl.Code.ret{Fl.Atom.loc{n}}}, bs, u} : Fa.Flat}
      {==}

# What Flat gives
# ---------------

def Out(+c: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, bs: List<&2, Fl.Block>, +u: Nat) -> Fa.Flat:
  Fa.Flat{C.Code.plain(c, o, ls, n, u), Fa.Blocks.rev(St.Code.blocks(c, o, ls, n, u), bs), Nat.add(C.Sites.count(c, ls, n), u)}

# for each list of blocks before it, and each next number
def Gives(-c: Cd.Code, -o: Fa.Place, -ls: List<&2, Ps.Lv>, -n: Nat) -> Type:
  @+bs: List<&2, Fl.Block> -> @+u: Nat -> {Fa.Code.flat(c, o, Env.is(ls), n, bs, u) == Out(c, o, ls, n, bs, u) : Fa.Flat}

# an instruction f in front of the code r
def with.of(+r: Fa.Flat, -f: Fl.Code -> Fl.Code, +c: Fl.Code, +bs: List<&2, Fl.Block>, +u: Nat, e: {r == Fa.Flat{c, bs, u} : Fa.Flat}) -> {Fa.Flat.with(r, f) == Fa.Flat{Fa.Code.with(c, f), bs, u} : Fa.Flat}:
  %Equal.sym(Fa.Flat, r, Fa.Flat{c, bs, u}, e) : {Fa.Flat.with(_, f) == Fa.Flat{Fa.Code.with(c, f), bs, u} : Fa.Flat}
  {==}

# the captured values of a frame, a function or a thunk
def caps.at(+ls: List<&2, Ps.Lv>, +as: List<&2, Cd.Atom>, +i: Nat, +last: List<&2, Fl.Atom>) ->
  {Fa.Caps.of(Fa.Atoms.flat(Env.is(ls), as), i, last) == Fa.Caps{C.Held.atoms(Ps.Atoms.lvs(ls, as)), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(Ps.Atoms.lvs(ls, as), i)), last)} : Fa.Caps}:
  %Equal.sym(List<&2, Fl.Atom>, Fa.Atoms.flat(Env.is(ls), as), Lvs.ats(Ps.Atoms.lvs(ls, as)), Equal.trans(List<&2, Fl.Atom>, Fa.Atoms.flat(Env.is(ls), as), C.Atoms.at(ls, as), Lvs.ats(Ps.Atoms.lvs(ls, as)), atoms.is(ls, as), ats.is(ls, as))) :
    {Fa.Caps.of(_, i, last) == Fa.Caps{C.Held.atoms(Ps.Atoms.lvs(ls, as)), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(Ps.Atoms.lvs(ls, as), i)), last)} : Fa.Caps}
  caps.is(Ps.Atoms.lvs(ls, as), i, last)

# the code f of a block: ms are the levels that it captured, zs those after them
def body.of(+f: Cd.Code, +o: Fa.Place, +ms: List<&2, Ps.Lv>, +i: Nat, +last: List<&2, Fl.Atom>, +zs: List<&2, Ps.Lv>, +m: Nat, +k: Nat, +bs: List<&2, Fl.Block>, +u: Nat, e: {Atoms.syms(last) == Lvs.syms(zs) : List<&2, Fa.Sym>}, g: {k == m : Nat},
  h: Gives(f, o, Ps.Lvs.append(Ps.Held.levels(ms, i), zs), m)) ->
  {Fa.Code.flat(f, o, Fa.Env.of(List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms, i)), last)), k, bs, u) == Out(f, o, Ps.Lvs.append(Ps.Held.levels(ms, i), zs), m, bs, u) : Fa.Flat}:
  +ys = Ps.Lvs.append(Ps.Held.levels(ms, i), zs)
  %Equal.sym(Fa.Env(), Fa.Env.of(List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms, i)), last)), Env.is(ys), (+hs = Ps.Held.levels(ms, i); +xs = List.append(&2, Fl.Atom, Lvs.ats(hs), last); Equal.trans(Fa.Env(), Fa.Env.of(xs), L.pushes(Fa.Sym, Atoms.syms(xs), Ls.Levels.none(Fa.Sym)), Env.is(Ps.Lvs.append(hs, zs)), with.is(xs, Ls.Levels.none(Fa.Sym)), Equal.cong(List<&2, Fa.Sym>, Fa.Env(), ys2 => L.pushes(Fa.Sym, ys2, Ls.Levels.none(Fa.Sym)), Atoms.syms(xs), Lvs.syms(Ps.Lvs.append(hs, zs)), Equal.trans(List<&2, Fa.Sym>, Atoms.syms(xs), List.append(&2, Fa.Sym, Atoms.syms(Lvs.ats(hs)), Atoms.syms(last)), Lvs.syms(Ps.Lvs.append(hs, zs)), atoms.app(Lvs.ats(hs), last), Equal.trans(List<&2, Fa.Sym>, List.append(&2, Fa.Sym, Atoms.syms(Lvs.ats(hs)), Atoms.syms(last)), List.append(&2, Fa.Sym, Lvs.syms(hs), Lvs.syms(zs)), Lvs.syms(Ps.Lvs.append(hs, zs)), (%held.is(ms, i) : {List.append(&2, Fa.Sym, Atoms.syms(Lvs.ats(hs)), Atoms.syms(last)) == List.append(&2, Fa.Sym, _, Lvs.syms(zs)) : List<&2, Fa.Sym>}; (%e : {List.append(&2, Fa.Sym, Atoms.syms(Lvs.ats(hs)), Atoms.syms(last)) == List.append(&2, Fa.Sym, Atoms.syms(Lvs.ats(hs)), _) : List<&2, Fa.Sym>}; {==})), Equal.sym(List<&2, Fa.Sym>, Lvs.syms(Ps.Lvs.append(hs, zs)), List.append(&2, Fa.Sym, Lvs.syms(hs), Lvs.syms(zs)), syms.app(hs, zs)))))))) : {Fa.Code.flat(f, o, _, k, bs, u) == Out(f, o, ys, m, bs, u) : Fa.Flat}
  %Equal.sym(Nat, k, m, g) : {Fa.Code.flat(f, o, Env.is(ys), _, bs, u) == Out(f, o, ys, m, bs, u) : Fa.Flat}
  h(bs, u)

# Numbers
# -------

def num.one(a: Nat, +u: Nat) -> {Nat.add(Nat.add(a, 1n), u) == 1n+Nat.add(a, u) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, 1n), u), 1n+Nat.add(p, u), num.one(p, u))

def num.two(+a: Nat, +b: Nat, +u: Nat) -> {Nat.add(Nat.add(a, b), u) == Nat.add(b, Nat.add(a, u)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), u), Nat.add(a, Nat.add(b, u)), Nat.add(b, Nat.add(a, u)), W.add.assoc(a, b, u), W.add.swap(a, b, u))

# the levels of a frame, or of a function, whose block waits for a list (l) or a term
def Lvs.of(+ls: List<&2, Ps.Lv>, as: List<&2, Cd.Atom>, l: Bool) -> List<&2, Ps.Lv>:
  Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(l)])

def Lvs.count(+ls: List<&2, Ps.Lv>, as: List<&2, Cd.Atom>, i: Nat) -> Nat:
  Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), i))

# Functions and thunks
# --------------------

def last.lv(ls: List<&2, Ps.Lv>, -a: Fl.Atom) -> {C.Atom.at(Ps.Lvs.append(ls, [Ps.Lv.term{a}]), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}) == a : Fl.Atom}:
  match ls:
    case Nil{}:
      {==}
    case Con{_, rest}:
      last.lv(rest, a)

def ret.is(+ls: List<&2, Ps.Lv>, +o: Fa.Place, +c: Cd.Code, +e: {c == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, +bs: List<&2, Fl.Block>, +u: Nat, +a: Fl.Atom, +m: Nat) ->
  {Fa.Code.flat(c, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{a}), m, bs, u) == Fa.Flat{Fl.Code.ret{a}, bs, u} : Fa.Flat}:
  %Equal.sym(Cd.Code, c, Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}, e) : {Fa.Code.flat(_, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{a}), m, bs, u) == Fa.Flat{Fl.Code.ret{a}, bs, u} : Fa.Flat}
  Equal.cong(Fl.Atom, Fa.Flat, x => Fa.Flat{Fl.Code.ret{x}, bs, u}, Fa.Atom.flat(Fa.Env.push(Env.is(ls), Fa.Sym.atom{a}), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}), a, (%env.app(ls, [Ps.Lv.term{a}]) : {Fa.Atom.flat(_, Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}) == a : Fl.Atom}; Equal.trans(Fl.Atom, Fa.Atom.flat(Env.is(Ps.Lvs.append(ls, [Ps.Lv.term{a}])), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}), C.Atom.at(Ps.Lvs.append(ls, [Ps.Lv.term{a}]), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}), a, atom.is(Ps.Lvs.append(ls, [Ps.Lv.term{a}]), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}), last.lv(ls, a))))

# the block and the number after a function or a thunk
def hold.end(+c: Fl.Code, +f: Nt.Fn, +w: Fl.Way, +cf: Fl.Code, +bf: List<&2, Fl.Block>, +a: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +m: Nat, +k: Nat, g: {k == m : Nat}) ->
  {Fa.Flat{c, Con{Fl.Block{f, w, k, cf}, Fa.Blocks.rev(bf, bs)}, 1n+Nat.add(a, u)} == Fa.Flat{c, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, [Fl.Block{f, w, m, cf}]), bs), Nat.add(Nat.add(a, 1n), u)} : Fa.Flat}:
  +b = {Fl.Block{f, w, m, cf} : Fl.Block}
  +r = {Con{b, Fa.Blocks.rev(bf, bs)} : List<&2, Fl.Block>}
  %Equal.sym(Nat, k, m, g) : {Fa.Flat{c, Con{Fl.Block{f, w, _, cf}, Fa.Blocks.rev(bf, bs)}, 1n+Nat.add(a, u)} == Fa.Flat{c, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, [b]), bs), Nat.add(Nat.add(a, 1n), u)} : Fa.Flat}
  %Equal.sym(List<&2, Fl.Block>, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, [b]), bs), r, rev.app(bf, [b], bs)) : {Fa.Flat{c, r, 1n+Nat.add(a, u)} == Fa.Flat{c, _, Nat.add(Nat.add(a, 1n), u)} : Fa.Flat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, 1n), u), 1n+Nat.add(a, u), num.one(a, u)) : {Fa.Flat{c, r, 1n+Nat.add(a, u)} == Fa.Flat{c, r, _} : Fa.Flat}
  {==}

def nil.app(ls: List<&2, Ps.Lv>) -> {Ps.Lvs.append(ls, Nil{}) == ls : List<&2, Ps.Lv>}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, rest}:
      Equal.cong(List<&2, Ps.Lv>, List<&2, Ps.Lv>, xs => Con{l, xs}, Ps.Lvs.append(rest, Nil{}), rest, nil.app(rest))

# New values
# ----------

def env.one(+ls: List<&2, Ps.Lv>, +n: Nat) -> {Fa.Env.level(Env.is(ls), n) == Env.is(Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n))) : Fa.Env()}:
  env.terms(ls, 1n, n)

# the code h with the levels hs and p values, then the code m with ls and n values
def both.of(+h: Cd.Code, +m: Cd.Code, +o: Fa.Place, +hs: List<&2, Ps.Lv>, +p: Nat, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, -f: Fl.Code -> Fl.Code -> Fl.Code, hh: Gives(h, o, hs, p), hm: Gives(m, o, ls, n)) ->
  {Fa.Flat.or(Fa.Code.flat(h, o, Env.is(hs), p, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), f) ==
    Fa.Flat{Fa.Code.or(C.Code.plain(h, o, hs, p, u), C.Code.plain(m, o, ls, n, Nat.add(C.Sites.count(h, hs, p), u)), f),
      Fa.Blocks.rev(List.append(&2, Fl.Block, St.Code.blocks(h, o, hs, p, u), St.Code.blocks(m, o, ls, n, Nat.add(C.Sites.count(h, hs, p), u))), bs),
      Nat.add(List.length(&2, Ps.Site, List.append(&2, Ps.Site, Ps.Code.sites(h, hs, p), Ps.Code.sites(m, ls, n))), u)} : Fa.Flat}:
  +v = Nat.add(C.Sites.count(h, hs, p), u)
  +ch = C.Code.plain(h, o, hs, p, u)
  +cm = C.Code.plain(m, o, ls, n, v)
  +b1 = Fa.Blocks.rev(St.Code.blocks(h, o, hs, p, u), bs)
  +b2 = Fa.Blocks.rev(St.Code.blocks(m, o, ls, n, v), b1)
  Equal.trans(Fa.Flat, Fa.Flat.or(Fa.Code.flat(h, o, Env.is(hs), p, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), f), Fa.Flat{Fa.Code.or(ch, cm, f), b2, Nat.add(C.Sites.count(m, ls, n), v)},
    Fa.Flat{Fa.Code.or(ch, cm, f), Fa.Blocks.rev(List.append(&2, Fl.Block, St.Code.blocks(h, o, hs, p, u), St.Code.blocks(m, o, ls, n, v)), bs), Nat.add(List.length(&2, Ps.Site, List.append(&2, Ps.Site, Ps.Code.sites(h, hs, p), Ps.Code.sites(m, ls, n))), u)},
    (%Equal.sym(Fa.Flat, Fa.Code.flat(h, o, Env.is(hs), p, bs, u), Fa.Flat{ch, b1, v}, hh(bs, u)) : {Fa.Flat.or(_, bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), f) == Fa.Flat{Fa.Code.or(ch, cm, f), b2, Nat.add(C.Sites.count(m, ls, n), v)} : Fa.Flat}; %Equal.sym(Fa.Flat, Fa.Code.flat(m, o, Env.is(ls), n, b1, v), Fa.Flat{cm, b2, Nat.add(C.Sites.count(m, ls, n), v)}, hm(b1, v)) : {Fa.Flat.or.of(_, ch, f) == Fa.Flat{Fa.Code.or(ch, cm, f), b2, Nat.add(C.Sites.count(m, ls, n), v)} : Fa.Flat}; {==}),
    (+a = List.length(&2, Ps.Site, Ps.Code.sites(h, hs, p)); +z = List.length(&2, Ps.Site, Ps.Code.sites(m, ls, n)); +r = Fa.Blocks.rev(St.Code.blocks(m, o, ls, n, v), Fa.Blocks.rev(St.Code.blocks(h, o, hs, p, u), bs)); %Equal.sym(List<&2, Fl.Block>, Fa.Blocks.rev(List.append(&2, Fl.Block, St.Code.blocks(h, o, hs, p, u), St.Code.blocks(m, o, ls, n, v)), bs), r, rev.app(St.Code.blocks(h, o, hs, p, u), St.Code.blocks(m, o, ls, n, v), bs)) : {Fa.Flat{Fa.Code.or(ch, cm, f), r, Nat.add(z, Nat.add(a, u))} == Fa.Flat{Fa.Code.or(ch, cm, f), _, Nat.add(List.length(&2, Ps.Site, List.append(&2, Ps.Site, Ps.Code.sites(h, hs, p), Ps.Code.sites(m, ls, n))), u)} : Fa.Flat}; %Equal.sym(Nat, List.length(&2, Ps.Site, List.append(&2, Ps.Site, Ps.Code.sites(h, hs, p), Ps.Code.sites(m, ls, n))), Nat.add(a, z), sites.app(Ps.Code.sites(h, hs, p), Ps.Code.sites(m, ls, n))) : {Fa.Flat{Fa.Code.or(ch, cm, f), r, Nat.add(z, Nat.add(a, u))} == Fa.Flat{Fa.Code.or(ch, cm, f), r, Nat.add(_, u)} : Fa.Flat}; Equal.cong(Nat, Fa.Flat, w => Fa.Flat{Fa.Code.or(ch, cm, f), r, w}, Nat.add(z, Nat.add(a, u)), Nat.add(Nat.add(a, z), u), Equal.sym(Nat, Nat.add(Nat.add(a, z), u), Nat.add(z, Nat.add(a, u)), num.two(a, z, u)))))

# Tests
# -----
#
# A constant decides a test. So what a part gives is needed only when the code goes there.

# x, which is l, is taken apart; f: the instruction
def apart.of(x: Fl.Atom, -f: Fl.Atom -> Fl.Code -> Fl.Code, +c2: Cd.Code, +o: Fa.Place, +ys: List<&2, Ps.Lv>, +m: Nat, +bs: List<&2, Fl.Block>, +u: Nat, -l: Fl.Atom, e: {l == x : Fl.Atom}, hc: @+i: Nat -> @e: {l == Fl.Atom.loc{i} : Fl.Atom} -> Gives(c2, o, ys, m)) ->
  {Fa.Flat.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(c2, o, Env.is(ys), m, bs, u), f(x))) ==
    Fa.Flat{C.Apart.code(x, z => Fa.Code.with(C.Code.plain(c2, o, ys, m, u), f(x))), Fa.Blocks.rev(St.Apart.blocks(x, z => St.Code.blocks(c2, o, ys, m, u)), bs), Nat.add(List.length(&2, Ps.Site, Ps.Apart.sites(x, z => Ps.Code.sites(c2, ys, m))), u)} : Fa.Flat}:
  match x:
    case Fl.Atom.loc{+i}:
      with.of(Fa.Code.flat(c2, o, Env.is(ys), m, bs, u), f(x), C.Code.plain(c2, o, ys, m, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ys, m, u), bs), Nat.add(C.Sites.count(c2, ys, m), u), hc(i, e, bs, u))
    case Fl.Atom.imm{_}:
      {==}

def test.of(x: Fl.Atom, -f: Fl.Atom -> Fl.Code -> Fl.Code, ok: Fl.Val -> Bool, -ok2: Fl.Val -> Bool, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, -l: Fl.Atom, +e: {l == x : Fl.Atom}, g: @+v: Fl.Val -> {ok2(v) == ok(v) : Bool},
  h1: @+i: Nat -> @e: {l == Fl.Atom.loc{i} : Fl.Atom} -> Gives(c2, o, ls, n), h2: @+v: Fl.Val -> @e: {l == Fl.Atom.imm{v} : Fl.Atom} -> @k: {ok(v) == True{} : Bool} -> Gives(c2, o, ls, n)) ->
  {Fa.Flat.test(x, ok, bs, u, z => Fa.Code.flat(c2, o, Env.is(ls), n, bs, u), f(x)) ==
    Fa.Flat{C.Test.code(x, ok, z => C.Code.plain(c2, o, ls, n, u), f(x)), Fa.Blocks.rev(St.Test.blocks(x, ok, z => St.Code.blocks(c2, o, ls, n, u)), bs), Nat.add(List.length(&2, Ps.Site, Ps.Test.sites(x, ok2, z => Ps.Code.sites(c2, ls, n))), u)} : Fa.Flat}:
  match x:
    case Fl.Atom.loc{+i}:
      with.of(Fa.Code.flat(c2, o, Env.is(ls), n, bs, u), f(x), C.Code.plain(c2, o, ls, n, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ls, n, u), bs), Nat.add(C.Sites.count(c2, ls, n), u), h1(i, e, bs, u))
    case Fl.Atom.imm{+v}:
      {\{True: +e2 => hc2 => (%Equal.sym(Bool, ok2(v), True{}, Equal.trans(Bool, ok2(v), ok(v), True{}, g(v), e2)) : {Fa.Code.flat(c2, o, Env.is(ls), n, bs, u) == Fa.Flat{C.Code.plain(c2, o, ls, n, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ls, n, u), bs), Nat.add(List.length(&2, Ps.Site, Ps.Sites.if(_, z2 => Ps.Code.sites(c2, ls, n), z2 => Nil{})), u)} : Fa.Flat}; hc2(e2, bs, u)); \{False: +e2 => hc2 => (%Equal.sym(Bool, ok2(v), False{}, Equal.trans(Bool, ok2(v), ok(v), False{}, g(v), e2)) : {Fa.Flat.stuck(bs, u) == Fa.Flat{Fl.Code.stuck{}, bs, Nat.add(List.length(&2, Ps.Site, Ps.Sites.if(_, z2 => Ps.Code.sites(c2, ls, n), z2 => Nil{})), u)} : Fa.Flat}; {==}); \{}}} : @b2: Bool -> @+e2: {ok(v) == b2 : Bool} -> @hc2: (@e2: {ok(v) == True{} : Bool} -> Gives(c2, o, ls, n)) -> {Fa.Flat.if(b2, z3 => Fa.Code.flat(c2, o, Env.is(ls), n, bs, u), z3 => Fa.Flat.stuck(bs, u)) == Fa.Flat{C.Code.if(b2, z3 => C.Code.plain(c2, o, ls, n, u), z3 => Fl.Code.stuck{}), Fa.Blocks.rev(St.Blocks.if(b2, z3 => St.Code.blocks(c2, o, ls, n, u), z3 => Nil{}), bs), Nat.add(List.length(&2, Ps.Site, Ps.Sites.if(ok2(v), z3 => Ps.Code.sites(c2, ls, n), z3 => Nil{})), u)} : Fa.Flat}}(ok(v), {==}, h2(v, e))

def rfl.same(v: Fl.Val) -> {Ps.Val.is_rfl(v) == Fa.Val.is_rfl(v) : Bool}:
  match v:
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

# the number of values after Code.open
def Open.count(l: Ps.Lv, +n: Nat) -> Nat:
  match l:
    case Ps.Lv.con{_, _, _}:
      n
    case _:
      2n+n

def p2.a(-A: Data, -B: Data, p: K.P2(A, B)) -> A:
  (a, _) = p
  a

def p2.b(-A: Data, -B: Data, p: K.P2(A, B)) -> B:
  (_, b) = p
  b

def more.is(+a: Cd.Atom, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +f: F.Fit(Cd.Code.more{a, h, m}, kd, ls, g),
  hh: @h0: F.Fit(h, kd, Ps.Atom.fill(ls, a), g) -> Gives(h, o, Ps.Atom.fill(ls, a), n), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, n)) -> Gives(Cd.Code.more{a, h, m}, o, ls, n):
  +bs => +u => (+l = Ps.Atom.lv(ls, a); +hs = Ps.Atom.fill(ls, a); %Equal.sym(Fa.Sym, Fa.Env.sym(Env.is(ls), a), Lv.sym(l), env.sym(ls, a)) : {Fa.Flat.more(_, z => Fa.Code.flat(h, o, Env.is(ls), n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u), z => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(ls), n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(_), ch, cm})) == Out(Cd.Code.more{a, h, m}, o, ls, n, bs, u) : Fa.Flat}; %{\{Cd.Atom.loc: +i => Equal.cong(List<&2, Fa.Sym>, Fa.Env(), xs => L.pushes(Fa.Sym, xs, Ls.Levels.none(Fa.Sym)), Lvs.syms(Ps.Lvs.fill(ls, i)), Lvs.syms(ls), syms.fill(ls, i)); \{Cd.Atom.lab: _ => {==}; \{Cd.Atom.rfl: {==}; \{Cd.Atom.opq: {==}; \{Cd.Atom.nil: {==}; \{Cd.Atom.glo: _ => {==}; \{Cd.Atom.bad: {==}; \{}}}}}}}} : @a2: Cd.Atom -> {Env.is(Ps.Atom.fill(ls, a2)) == Env.is(ls) : Fa.Env()}}(a) : {Fa.Flat.more(Lv.sym(l), z => Fa.Code.flat(h, o, _, n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u), z => Fa.Flat.or(Fa.Code.flat(h, o, _, n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Lv.sym(l)), ch, cm})) == Out(Cd.Code.more{a, h, m}, o, ls, n, bs, u) : Fa.Flat}; {\{Ps.Lv.con: _ => _ => _ => gd2 => f3 => hh(f3, bs, u); \{Ps.Lv.list: \{Fl.Atom.imm: +v => _ => \{Tuple: e => _ => f3 => (%Equal.sym(Fl.Val, v, Fl.Val.nil{}, e) : {Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{_}}, z2 => Fa.Code.flat(h, o, Env.is(hs), n, bs, u), z2 => Fa.Code.flat(m, o, Env.is(ls), n, bs, u), z2 => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(hs), n, bs, u), bs22 => u22 => Fa.Code.flat(m, o, Env.is(ls), n, bs22, u22), ch2 => cm2 => Fl.Code.more{Fl.Atom.imm{_}, ch2, cm2})) == Out(m, o, ls, n, bs, u) : Fa.Flat}; hm(f3, bs, u)); \{}}; \{Fl.Atom.loc: +i2 => _ => gd2 => \{Tuple: f1 => f2 => both.of(h, m, o, hs, n, ls, n, bs, u, ch2 => cm2 => Fl.Code.more{Fl.Atom.loc{i2}, ch2, cm2}, hh(f1), hm(f2)); \{}}; \{}}}; \{Ps.Lv.term: +a3 => gd2 => f3 => Empty.absurd({Fa.Flat.more(Fa.Sym.atom{a3}, z2 => Fa.Code.flat(h, o, Env.is(hs), n, bs, u), z2 => Fa.Code.flat(m, o, Env.is(ls), n, bs, u), z2 => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(hs), n, bs, u), bs22 => u22 => Fa.Code.flat(m, o, Env.is(ls), n, bs22, u22), ch2 => cm2 => Fl.Code.more{a3, ch2, cm2})) == Fa.Flat{C.More.code(Ps.Lv.term{a3}, z2 => C.Code.plain(h, o, hs, n, u), z2 => C.Code.plain(m, o, ls, n, C.More.next(Ps.Lv.term{a3}, C.Sites.count(h, hs, n), u))), Fa.Blocks.rev(St.More.blocks(Ps.Lv.term{a3}, z2 => St.Code.blocks(h, o, hs, n, u), z2 => St.Code.blocks(m, o, ls, n, C.More.next(Ps.Lv.term{a3}, C.Sites.count(h, hs, n), u))), bs), Nat.add(List.length(&2, Ps.Site, Ps.More.sites(Ps.Lv.term{a3}, z2 => Ps.Code.sites(h, hs, n), z2 => Ps.Code.sites(m, ls, n))), u)} : Fa.Flat}, f3); \{}}}} : @l2: Ps.Lv -> @gd2: F.Good(l2) -> @f3: F.More.of(l2, F.Fit(h, kd, hs, g), F.Fit(m, kd, ls, g)) -> {Fa.Flat.more(Lv.sym(l2), z3 => Fa.Code.flat(h, o, Env.is(hs), n, bs, u), z3 => Fa.Code.flat(m, o, Env.is(ls), n, bs, u), z3 => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(hs), n, bs, u), bs23 => u23 => Fa.Code.flat(m, o, Env.is(ls), n, bs23, u23), ch3 => cm3 => Fl.Code.more{Fa.Sym.at(Lv.sym(l2)), ch3, cm3})) == Fa.Flat{C.More.code(l2, z3 => C.Code.plain(h, o, hs, n, u), z3 => C.Code.plain(m, o, ls, n, C.More.next(l2, C.Sites.count(h, hs, n), u))), Fa.Blocks.rev(St.More.blocks(l2, z3 => St.Code.blocks(h, o, hs, n, u), z3 => St.Code.blocks(m, o, ls, n, C.More.next(l2, C.Sites.count(h, hs, n), u))), bs), Nat.add(List.length(&2, Ps.Site, Ps.More.sites(l2, z3 => Ps.Code.sites(h, hs, n), z3 => Ps.Code.sites(m, ls, n))), u)} : Fa.Flat}}(l, F.lv.good(a, ls, {\{Tuple: a4 => _ => a4; \{}} : @h2: F.Fit(Cd.Code.more{a, h, m}, kd, ls, g) -> F.Sized(ls)}(f)), F.test.fit(a, h, m, kd, ls, g, f)))

def Mat.out(x: Fl.Atom, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, bs: List<&2, Fl.Block>, +u: Nat) -> Fa.Flat:
  +y = x
  Fa.Flat{C.Mat.code(y, k, z => C.Code.plain(h, o, ls, n, u), z => C.Code.plain(m, o, ls, n, C.Mat.next(y, C.Sites.count(h, ls, n), u))),
    Fa.Blocks.rev(St.Mat.blocks(y, k, z => St.Code.blocks(h, o, ls, n, u), z => St.Code.blocks(m, o, ls, n, C.Mat.next(y, C.Sites.count(h, ls, n), u))), bs),
    Nat.add(List.length(&2, Ps.Site, Ps.Mat.sites(y, k, z => Ps.Code.sites(h, ls, n), z => Ps.Code.sites(m, ls, n))), u)}

def mat.is(+a: Cd.Atom, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +f: F.Fit(Cd.Code.mat{a, k, h, m}, kd, ls, g),
  hh: @h0: F.Fit(h, kd, ls, g) -> Gives(h, o, ls, n), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, n)) -> Gives(Cd.Code.mat{a, k, h, m}, o, ls, n):
  +bs => +u => (+x = C.Atom.at(ls, a); %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x, atom.is(ls, a)) : {Fa.Flat.mat(_, k, bs, u, z => Fa.Code.flat(h, o, Env.is(ls), n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u), z => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(ls), n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), ch => cm => Fl.Code.mat{_, k, ch, cm})) == Out(Cd.Code.mat{a, k, h, m}, o, ls, n, bs, u) : Fa.Flat}; {\{Fl.Atom.loc: +i => +e2 => (+p = {F.mat.loc(a, k, h, m, kd, ls, i, g, e2, f) : K.P2(F.Fit(h, kd, ls, g), F.Fit(m, kd, ls, g))}; both.of(h, m, o, ls, n, ls, n, bs, u, ch2 => cm2 => Fl.Code.mat{Fl.Atom.loc{i}, k, ch2, cm2}, hh(p2.a(F.Fit(h, kd, ls, g), F.Fit(m, kd, ls, g), p)), hm(p2.b(F.Fit(h, kd, ls, g), F.Fit(m, kd, ls, g), p)))); \{Fl.Atom.imm: \{Fl.Val.lab: +j => +e2 => By.bool(Sd.Name.is_eq(j, k), hit => @f2: K.Data.if(hit, F.Fit(h, kd, ls, g), F.Fit(m, kd, ls, g)) -> {Fa.Flat.if(hit, z2 => Fa.Code.flat(h, o, Env.is(ls), n, bs, u), z2 => Fa.Code.flat(m, o, Env.is(ls), n, bs, u)) == Fa.Flat{C.Code.if(hit, z2 => C.Code.plain(h, o, ls, n, u), z2 => C.Code.plain(m, o, ls, n, u)), Fa.Blocks.rev(St.Blocks.if(hit, z2 => St.Code.blocks(h, o, ls, n, u), z2 => St.Code.blocks(m, o, ls, n, u)), bs), Nat.add(List.length(&2, Ps.Site, Ps.Sites.if(hit, z2 => Ps.Code.sites(h, ls, n), z2 => Ps.Code.sites(m, ls, n))), u)} : Fa.Flat}, f2 => hh(f2, bs, u), f2 => hm(f2, bs, u))(F.mat.lab(a, k, h, m, kd, ls, j, g, e2, f)); \{Fl.Val.rfl: +e2 => {==}; \{Fl.Val.opq: +e2 => {==}; \{Fl.Val.tup: _ => _ => _ => +e2 => {==}; \{Fl.Val.ctor: _ => _ => +e2 => {==}; \{Fl.Val.nat: _ => +e2 => {==}; \{Fl.Val.u32: _ => +e2 => {==}; \{Fl.Val.word: _ => _ => +e2 => {==}; \{Fl.Val.odd: _ => +e2 => {==}; \{Fl.Val.fun: _ => _ => +e2 => {==}; \{Fl.Val.exp: _ => _ => +e2 => {==}; \{Fl.Val.nil: +e2 => {==}; \{Fl.Val.con: _ => _ => +e2 => {==}; \{}}}}}}}}}}}}}}; \{}}} : @x2: Fl.Atom -> @+e2: {C.Atom.at(ls, a) == x2 : Fl.Atom} -> {Fa.Flat.mat(x2, k, bs, u, z4 => Fa.Code.flat(h, o, Env.is(ls), n, bs, u), z4 => Fa.Code.flat(m, o, Env.is(ls), n, bs, u), z4 => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(ls), n, bs, u), bs23 => u23 => Fa.Code.flat(m, o, Env.is(ls), n, bs23, u23), ch3 => cm3 => Fl.Code.mat{x2, k, ch3, cm3})) == Mat.out(x2, k, h, m, o, ls, n, bs, u) : Fa.Flat}}(x, {==}))

def case.is(+a: Cd.Atom, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +f: F.Fit(Cd.Code.case{a, k, r, h, m}, kd, ls, g),
  hh: @h0: F.Fit(h, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), g) -> Gives(h, o, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), Nat.add(r, 1n+n)), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, 1n+n)) -> Gives(Cd.Code.case{a, k, r, h, m}, o, ls, n):
  +bs => +u => (+x = C.Atom.at(ls, a); +hs = Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)); +p = Nat.add(r, 1n+n); %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x, atom.is(ls, a)) : {Fa.Flat.apart(_, bs, u, z => Fa.Flat.or(Fa.Code.flat(h, o, Fa.Env.levels(r, 1n+n, Env.is(ls)), p, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), 1n+n, bs2, u2), ch => cm => Fl.Code.norm{_, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}})) == Out(Cd.Code.case{a, k, r, h, m}, o, ls, n, bs, u) : Fa.Flat}; %Equal.sym(Fa.Env(), Fa.Env.levels(r, 1n+n, Env.is(ls)), Env.is(hs), env.terms(ls, r, 1n+n)) : {Fa.Flat.apart(x, bs, u, z => Fa.Flat.or(Fa.Code.flat(h, o, _, p, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), 1n+n, bs2, u2), ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}})) == Out(Cd.Code.case{a, k, r, h, m}, o, ls, n, bs, u) : Fa.Flat}; {\{Fl.Atom.loc: +i2 => +e2 => hh2 => hm2 => both.of(h, m, o, hs, p, ls, 1n+n, bs, u, ch2 => cm2 => Fl.Code.norm{Fl.Atom.loc{i2}, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch2, Fl.Code.stuck{}, cm2}}, hh2(i2, e2), hm2(i2, e2)); \{Fl.Atom.imm: _ => +e2 => hh2 => hm2 => {==}; \{}}} : @x2: Fl.Atom -> @+e2: {x == x2 : Fl.Atom} -> @hh2: (@+i3: Nat -> @e2: {x == Fl.Atom.loc{i3} : Fl.Atom} -> Gives(h, o, hs, p)) -> @hm2: (@+i3: Nat -> @e2: {x == Fl.Atom.loc{i3} : Fl.Atom} -> Gives(m, o, ls, 1n+n)) -> {Fa.Flat.apart(x2, bs, u, z3 => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(hs), p, bs, u), bs23 => u23 => Fa.Code.flat(m, o, Env.is(ls), 1n+n, bs23, u23), ch3 => cm3 => Fl.Code.norm{x2, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch3, Fl.Code.stuck{}, cm3}})) == Fa.Flat{C.Apart.code(x2, z3 => Fa.Code.or(C.Code.plain(h, o, hs, p, u), C.Code.plain(m, o, ls, 1n+n, Nat.add(C.Sites.count(h, hs, p), u)), ch3 => cm3 => Fl.Code.norm{x2, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch3, Fl.Code.stuck{}, cm3}})), Fa.Blocks.rev(St.Apart.blocks(x2, z3 => St.Blocks.app(St.Code.blocks(h, o, hs, p, u), St.Code.blocks(m, o, ls, 1n+n, Nat.add(C.Sites.count(h, hs, p), u)))), bs), Nat.add(List.length(&2, Ps.Site, Ps.Apart.sites(x2, z3 => List.append(&2, Ps.Site, Ps.Code.sites(h, hs, p), Ps.Code.sites(m, ls, 1n+n)))), u)} : Fa.Flat}}(x, {==}, i => e => hh(p2.a(F.Fit(h, kd, hs, g), F.Fit(m, kd, ls, g), F.case.fit(a, k, r, h, m, kd, ls, 1n+n, i, g, e, f))), i => e => hm(p2.b(F.Fit(h, kd, hs, g), F.Fit(m, kd, ls, g), F.case.fit(a, k, r, h, m, kd, ls, 1n+n, i, g, e, f)))))

# Codes without parts
# -------------------

# an instruction with one atom, two atoms, or a list of them
def one.is(-f: Fl.Atom -> Fl.Code, +ls: List<&2, Ps.Lv>, +a: Cd.Atom, -bs: List<&2, Fl.Block>, -u: Nat) -> {Fa.Flat{f(Fa.Atom.flat(Env.is(ls), a)), bs, u} == Fa.Flat{f(C.Atom.at(ls, a)), bs, u} : Fa.Flat}:
  Equal.cong(Fl.Atom, Fa.Flat, x => Fa.Flat{f(x), bs, u}, Fa.Atom.flat(Env.is(ls), a), C.Atom.at(ls, a), atom.is(ls, a))

def two.is(-f: Fl.Atom -> Fl.Atom -> Fl.Code, +ls: List<&2, Ps.Lv>, +a: Cd.Atom, +b: Cd.Atom, -bs: List<&2, Fl.Block>, -u: Nat) ->
  {Fa.Flat{f(Fa.Atom.flat(Env.is(ls), a), Fa.Atom.flat(Env.is(ls), b)), bs, u} == Fa.Flat{f(C.Atom.at(ls, a), C.Atom.at(ls, b)), bs, u} : Fa.Flat}:
  Equal.trans(Fa.Flat, Fa.Flat{f(Fa.Atom.flat(Env.is(ls), a), Fa.Atom.flat(Env.is(ls), b)), bs, u}, Fa.Flat{f(C.Atom.at(ls, a), Fa.Atom.flat(Env.is(ls), b)), bs, u}, Fa.Flat{f(C.Atom.at(ls, a), C.Atom.at(ls, b)), bs, u},
    one.is(x => f(x, Fa.Atom.flat(Env.is(ls), b)), ls, a, bs, u), one.is(y => f(C.Atom.at(ls, a), y), ls, b, bs, u))

def p4.b(-A: Data, -B: Data, -C: Data, -D: Data, p: K.P4(A, B, C, D)) -> B:
  (_, (b, _)) = p
  b

def p4.d(-A: Data, -B: Data, -C: Data, -D: Data, p: K.P4(A, B, C, D)) -> D:
  (_, (_, (_, d))) = p
  d

# only the new level comes after a function or a thunk
def Ends(-c: Cd.Code, -ls: List<&2, Ps.Lv>) -> Data:
  {c == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}

def flat.is(c: Cd.Code, +o: Fa.Place, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +h: F.Fit(c, kd, ls, g)) -> Gives(c, o, ls, n):
  match c:
    case Cd.Code.ret{+a}:
      bs => u => one.is(x => Fl.Code.ret{x}, ls, a, bs, u)
    case Cd.Code.lit{_}:
      bs => u => {==}
    case Cd.Code.eval{+a}:
      bs => u => one.is(x => Fl.Code.eval{x}, ls, a, bs, u)
    case Cd.Code.app{+d, +a, +b}:
      bs => u => two.is(x => y => Fl.Code.app{d, x, y}, ls, a, b, bs, u)
    case Cd.Code.apply{+t, +a, +b}:
      bs => u => two.is(x => y => Fl.Code.apply{t, x, y}, ls, a, b, bs, u)
    case Cd.Code.min{+a, +b}:
      bs => u => two.is(x => y => Fl.Code.min{x, y}, ls, a, b, bs, u)
    case Cd.Code.call{+k, +as}:
      bs => u => Equal.cong(List<&2, Fl.Atom>, Fa.Flat, xs2 => Fa.Flat{Fa.Call.code(Fa.Atoms.fit(Fa.Place.args(o, k), xs2), k, xs2, n), bs, u}, Fa.Atoms.flat(Env.is(ls), as), C.Atoms.at(ls, as), atoms.is(ls, as))
    case Cd.Code.jump{_}:
      bs => u => {==}
    case Cd.Code.stuck{}:
      bs => u => {==}
    case Cd.Code.push{+f, +as, +c2}:
      +w = Ps.Code.gives(c2)
      +ys = Lvs.of(ls, as, w)
      +p = {F.push.fit(f, as, c2, kd, ls, g, h) : K.P3({Ps.Code.gives(f) == g : Bool}, F.Fit(f, kd, ys, g), F.Fit(c2, kd, ls, w))}
      +bs4 => +u4 => (+ms = Ps.Atoms.lvs(ls, as); +ys2 = Lvs.of(ls, as, Ps.Code.gives(c2)); +m = {1n+Lvs.count(ls, as, 1n) : Nat}; +hs = C.Held.atoms(ms); +k2 = {1n+List.length(&2, Fl.Atom, hs) : Nat}; +es = List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms, 1n)), [Fl.Atom.loc{0n}]); +a2 = C.Sites.count(f, ys2, m); +v = Nat.add(a2, u4); +cf = C.Code.plain(f, o, ys2, m, u4); +bf = St.Code.blocks(f, o, ys2, m, u4); +b2 = {Fl.Block{Fa.Place.fn(o, v), Fl.Way.frame{}, k2, cf} : Fl.Block}; +g2 = {Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Fl.Atom, hs), Lvs.count(ls, as, 1n), count.is(ms, 1n)) : {k2 == m : Nat}}; +c3 = C.Code.plain(c2, o, ls, n, 1n+v); +b3 = St.Code.blocks(c2, o, ls, n, 1n+v); +z = C.Sites.count(c2, ls, n); %Equal.sym(Fa.Caps, Fa.Caps.of(Fa.Atoms.flat(Env.is(ls), as), 1n, [Fl.Atom.loc{0n}]), Fa.Caps{hs, es}, caps.at(ls, as, 1n, [Fl.Atom.loc{0n}])) : {Fa.Flat.push(_, o, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs4, u4), bs2 => u2 => Fa.Code.flat(c2, o, Env.is(ls), n, bs2, u2)) == Out(Cd.Code.push{f, as, c2}, o, ls, n, bs4, u4) : Fa.Flat}; Equal.trans(Fa.Flat, Fa.Flat.push(Fa.Caps{hs, es}, o, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs4, u4), bs2 => u2 => Fa.Code.flat(c2, o, Env.is(ls), n, bs2, u2)), Fa.Flat{Fa.Code.with(c3, c6 => Fl.Code.push{Fa.Place.fn(o, v), hs, c6}), Fa.Blocks.rev(b3, Con{b2, Fa.Blocks.rev(bf, bs4)}), Nat.add(z, 1n+v)}, Out(Cd.Code.push{f, as, c2}, o, ls, n, bs4, u4), (%Equal.sym(Fa.Flat, Fa.Code.flat(f, o, Fa.Env.of(es), 1n+List.length(&2, Fl.Atom, hs), bs4, u4), Fa.Flat{cf, Fa.Blocks.rev(bf, bs4), v}, body.of(f, o, ms, 1n, [Fl.Atom.loc{0n}], [Ps.Lv.first(Ps.Code.gives(c2))], m, k2, bs4, u4, first.is(Ps.Code.gives(c2)), g2, flat.is(f, o, kd, ys, 1n+Lvs.count(ls, as, 1n), g, {\{Tuple: _ => \{Tuple: b8 => _ => b8; \{}}; \{}} : @p2: K.P3({Ps.Code.gives(f) == g : Bool}, F.Fit(f, kd, ys, g), F.Fit(c2, kd, ls, w)) -> F.Fit(f, kd, ys, g)}(p)))) : {Fa.Flat.block(_, o, Fl.Way.frame{}, 1n+List.length(&2, Fl.Atom, hs), f2 => bs3 => u3 => Fa.Flat.with(Fa.Code.flat(c2, o, Env.is(ls), n, bs3, u3), c4 => Fl.Code.push{f2, hs, c4})) == Fa.Flat{Fa.Code.with(c3, c4 => Fl.Code.push{Fa.Place.fn(o, v), hs, c4}), Fa.Blocks.rev(b3, Con{b2, Fa.Blocks.rev(bf, bs4)}), Nat.add(z, 1n+v)} : Fa.Flat}; %Equal.sym(Fa.Flat, Fa.Code.flat(c2, o, Env.is(ls), n, Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.frame{}, 1n+List.length(&2, Fl.Atom, hs), cf}, Fa.Blocks.rev(bf, bs4)}, 1n+v), Fa.Flat{c3, Fa.Blocks.rev(b3, Con{b2, Fa.Blocks.rev(bf, bs4)}), Nat.add(z, 1n+v)}, flat.is(c2, o, kd, ls, n, w, {\{Tuple: _ => \{Tuple: _ => c7 => c7; \{}}; \{}} : @p3: K.P3({Ps.Code.gives(f) == g : Bool}, F.Fit(f, kd, ys, g), F.Fit(c2, kd, ls, w)) -> F.Fit(c2, kd, ls, w)}(p))(Con{b2, Fa.Blocks.rev(bf, bs4)}, 1n+v)) : {Fa.Flat.with(_, c4 => Fl.Code.push{Fa.Place.fn(o, v), hs, c4}) == Fa.Flat{Fa.Code.with(c3, c4 => Fl.Code.push{Fa.Place.fn(o, v), hs, c4}), Fa.Blocks.rev(b3, Con{b2, Fa.Blocks.rev(bf, bs4)}), Nat.add(z, 1n+v)} : Fa.Flat}; {==}), (%Equal.sym(Nat, C.Sites.count(Cd.Code.push{f, as, c2}, ls, n), Nat.add(a2, 1n+z), sites.app(Ps.Code.sites(f, ys2, m), Con{Ps.Site{Fl.Way.frame{}, f, Ps.Held.levels(ms, 1n), Ps.Code.gives(c2), Ps.Code.gives(f)}, Ps.Code.sites(c2, ls, n)})) : {Fa.Flat{Fa.Code.with(c3, c6 => Fl.Code.push{Fa.Place.fn(o, v), hs, c6}), Fa.Blocks.rev(b3, Con{b2, Fa.Blocks.rev(bf, bs4)}), Nat.add(z, 1n+v)} == Fa.Flat{Fa.Code.with(c3, c6 => Fl.Code.push{Fa.Place.fn(o, v), hs, c6}), Fa.Blocks.rev(List.append(&2, Fl.Block, bf, Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.frame{}, m, cf}, b3}), bs4), Nat.add(_, u4)} : Fa.Flat}; (+v2 = Nat.add(a2, u4); +c5 = Fa.Code.with(c3, c5 => Fl.Code.push{Fa.Place.fn(o, v2), hs, c5}); +b4 = {Fl.Block{Fa.Place.fn(o, v2), Fl.Way.frame{}, m, cf} : Fl.Block}; +r2 = Fa.Blocks.rev(b3, Con{b4, Fa.Blocks.rev(bf, bs4)}); %Equal.sym(Nat, k2, m, g2) : {Fa.Flat{c5, Fa.Blocks.rev(b3, Con{Fl.Block{Fa.Place.fn(o, v2), Fl.Way.frame{}, _, cf}, Fa.Blocks.rev(bf, bs4)}), Nat.add(z, 1n+v2)} == Fa.Flat{c5, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, Con{b4, b3}), bs4), Nat.add(Nat.add(a2, 1n+z), u4)} : Fa.Flat}; %Equal.sym(List<&2, Fl.Block>, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, Con{b4, b3}), bs4), r2, rev.app(bf, Con{b4, b3}, bs4)) : {Fa.Flat{c5, r2, Nat.add(z, 1n+v2)} == Fa.Flat{c5, _, Nat.add(Nat.add(a2, 1n+z), u4)} : Fa.Flat}; %Equal.sym(Nat, Nat.add(Nat.add(a2, 1n+z), u4), Nat.add(z, 1n+v2), Equal.trans(Nat, Nat.add(Nat.add(a2, 1n+z), u4), 1n+Nat.add(z, Nat.add(a2, u4)), Nat.add(z, 1n+Nat.add(a2, u4)), num.two(a2, 1n+z, u4), Equal.sym(Nat, Nat.add(z, 1n+Nat.add(a2, u4)), 1n+Nat.add(z, Nat.add(a2, u4)), W.add.succ(z, Nat.add(a2, u4))))) : {Fa.Flat{c5, r2, Nat.add(z, 1n+v2)} == Fa.Flat{c5, r2, _} : Fa.Flat}; {==}))))
    case Cd.Code.clo{+d, +f, +as, +c2}:
      +ys = Lvs.of(ls, as, False{})
      +p = {F.clo.fit(d, f, as, c2, kd, ls, g, h) : K.P4(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}))}
      +bs5 => +u5 => (+ms2 = Ps.Atoms.lvs(ls, as); +ys3 = Lvs.of(ls, as, False{}); +m2 = {1n+Lvs.count(ls, as, 1n) : Nat}; +hs2 = C.Held.atoms(ms2); +k3 = {1n+List.length(&2, Fl.Atom, hs2) : Nat}; +es2 = List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms2, 1n)), [Fl.Atom.loc{0n}]); +a3 = C.Sites.count(f, ys3, m2); +v3 = Nat.add(a3, u5); +cf2 = C.Code.plain(f, o, ys3, m2, u5); +bf2 = St.Code.blocks(f, o, ys3, m2, u5); +w2 = {Fl.Way.fun{d} : Fl.Way}; +b5 = {Fl.Block{Fa.Place.fn(o, v3), w2, k3, cf2} : Fl.Block}; +h2 = C.Hold.code(hs2, Fl.Val.fun{Fa.Place.fn(o, v3), Fl.Val.nil{}}, Fl.Op.fun{Fa.Place.fn(o, v3), hs2}, n); +g3 = {Equal.cong(Nat, Nat, z2 => 1n+z2, List.length(&2, Fl.Atom, hs2), Lvs.count(ls, as, 1n), count.is(ms2, 1n)) : {k3 == m2 : Nat}}; %Equal.sym(Fa.Caps, Fa.Caps.of(Fa.Atoms.flat(Env.is(ls), as), 1n, [Fl.Atom.loc{0n}]), Fa.Caps{hs2, es2}, caps.at(ls, as, 1n, [Fl.Atom.loc{0n}])) : {Fa.Flat.clo(_, o, d, n, as22 => n22 => Fa.Code.flat(f, o, Fa.Env.of(as22), n22, bs5, u5), bs22 => u22 => x2 => n22 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x2}), n22, bs22, u22)) == Out(Cd.Code.clo{d, f, as, c2}, o, ls, n, bs5, u5) : Fa.Flat}; Equal.trans(Fa.Flat, Fa.Flat.clo(Fa.Caps{hs2, es2}, o, d, n, as22 => n22 => Fa.Code.flat(f, o, Fa.Env.of(as22), n22, bs5, u5), bs22 => u22 => x2 => n22 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x2}), n22, bs22, u22)), Fa.Flat{h2, Con{b5, Fa.Blocks.rev(bf2, bs5)}, 1n+v3}, Out(Cd.Code.clo{d, f, as, c2}, o, ls, n, bs5, u5), (+b22 = {Fl.Block{Fa.Place.fn(o, v3), Fl.Way.fun{d}, 1n+List.length(&2, Fl.Atom, hs2), cf2} : Fl.Block}; %Equal.sym(Fa.Flat, Fa.Code.flat(f, o, Fa.Env.of(es2), 1n+List.length(&2, Fl.Atom, hs2), bs5, u5), Fa.Flat{cf2, Fa.Blocks.rev(bf2, bs5), v3}, body.of(f, o, ms2, 1n, [Fl.Atom.loc{0n}], [Ps.Lv.first(False{})], m2, k3, bs5, u5, first.is(False{}), g3, flat.is(f, o, kd, ys, 1n+Lvs.count(ls, as, 1n), False{}, p4.d(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}), p)))) : {Fa.Flat.block(_, o, Fl.Way.fun{d}, 1n+List.length(&2, Fl.Atom, hs2), +f22 => bs32 => u32 => Fa.Flat.hold(hs2, Fl.Val.fun{f22, Fl.Val.nil{}}, Fl.Op.fun{f22, hs2}, n, (x2 => n22 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x2}), n22, bs32, u32)))) == Fa.Flat{C.Hold.code(hs2, Fl.Val.fun{Fa.Place.fn(o, v3), Fl.Val.nil{}}, Fl.Op.fun{Fa.Place.fn(o, v3), hs2}, n), Con{b22, Fa.Blocks.rev(bf2, bs5)}, 1n+v3} : Fa.Flat}; hold.of(hs2, Fl.Val.fun{Fa.Place.fn(o, v3), Fl.Val.nil{}}, Fl.Op.fun{Fa.Place.fn(o, v3), hs2}, n, (x2 => n22 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x2}), n22, Con{b22, Fa.Blocks.rev(bf2, bs5)}, 1n+v3)), Con{b22, Fa.Blocks.rev(bf2, bs5)}, 1n+v3, x2 => j => ret.is(ls, o, c2, p4.b(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}), p), Con{b5, Fa.Blocks.rev(bf2, bs5)}, 1n+v3, x2, j))), (%Equal.sym(Nat, C.Sites.count(Cd.Code.clo{d, f, as, c2}, ls, n), Nat.add(a3, 1n), sites.app(Ps.Code.sites(f, ys3, m2), [Ps.Site{w2, f, Ps.Held.levels(ms2, 1n), False{}, False{}}])) : {Fa.Flat{h2, Con{b5, Fa.Blocks.rev(bf2, bs5)}, 1n+v3} == Fa.Flat{h2, Fa.Blocks.rev(List.append(&2, Fl.Block, bf2, [Fl.Block{Fa.Place.fn(o, v3), w2, m2, cf2}]), bs5), Nat.add(_, u5)} : Fa.Flat}; hold.end(h2, Fa.Place.fn(o, v3), w2, cf2, bf2, a3, bs5, u5, m2, k3, g3))))
    case Cd.Code.exp{+f, +as, +c2}:
      +ys = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n)
      +p = {F.exp.fit(f, as, c2, kd, ls, g, h) : K.P4(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}))}
      +bs6 => +u6 => (+ms3 = Ps.Atoms.lvs(ls, as); +ys4 = Ps.Held.levels(ms3, 0n); +m3 = Lvs.count(ls, as, 0n); +hs3 = C.Held.atoms(ms3); +k4 = List.length(&2, Fl.Atom, hs3); +es3 = List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms3, 0n)), Nil{}); +a4 = C.Sites.count(f, ys4, m3); +v4 = Nat.add(a4, u6); +cf3 = C.Code.plain(f, o, ys4, m3, u6); +bf3 = St.Code.blocks(f, o, ys4, m3, u6); +w3 = {Fl.Way.exp{} : Fl.Way}; +b6 = {Fl.Block{Fa.Place.fn(o, v4), w3, k4, cf3} : Fl.Block}; +h3 = C.Hold.code(hs3, Fl.Val.exp{Fa.Place.fn(o, v4), Fl.Val.nil{}}, Fl.Op.exp{Fa.Place.fn(o, v4), hs3}, n); +g4 = {count.is(ms3, 0n) : {k4 == m3 : Nat}}; %Equal.sym(Fa.Caps, Fa.Caps.of(Fa.Atoms.flat(Env.is(ls), as), 0n, Nil{}), Fa.Caps{hs3, es3}, caps.at(ls, as, 0n, Nil{})) : {Fa.Flat.exp(_, o, n, as23 => n23 => Fa.Code.flat(f, o, Fa.Env.of(as23), n23, bs6, u6), bs23 => u23 => x3 => n23 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x3}), n23, bs23, u23)) == Out(Cd.Code.exp{f, as, c2}, o, ls, n, bs6, u6) : Fa.Flat}; Equal.trans(Fa.Flat, Fa.Flat.exp(Fa.Caps{hs3, es3}, o, n, as23 => n23 => Fa.Code.flat(f, o, Fa.Env.of(as23), n23, bs6, u6), bs23 => u23 => x3 => n23 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x3}), n23, bs23, u23)), Fa.Flat{h3, Con{b6, Fa.Blocks.rev(bf3, bs6)}, 1n+v4}, Out(Cd.Code.exp{f, as, c2}, o, ls, n, bs6, u6), (+b23 = {Fl.Block{Fa.Place.fn(o, v4), Fl.Way.exp{}, List.length(&2, Fl.Atom, hs3), cf3} : Fl.Block}; %Equal.sym(Fa.Flat, Fa.Code.flat(f, o, Fa.Env.of(es3), List.length(&2, Fl.Atom, hs3), bs6, u6), Fa.Flat{cf3, Fa.Blocks.rev(bf3, bs6), v4}, (%nil.app(ys4) : {Fa.Code.flat(f, o, Fa.Env.of(es3), k4, bs6, u6) == Out(f, o, _, m3, bs6, u6) : Fa.Flat}; body.of(f, o, ms3, 0n, Nil{}, Nil{}, m3, k4, bs6, u6, {==}, g4, (%Equal.sym(List<&2, Ps.Lv>, Ps.Lvs.append(ys4, Nil{}), ys4, nil.app(ys4)) : Gives(f, o, _, m3); flat.is(f, o, kd, ys, Lvs.count(ls, as, 0n), False{}, p4.d(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}), p)))))) : {Fa.Flat.block(_, o, Fl.Way.exp{}, List.length(&2, Fl.Atom, hs3), +f23 => bs33 => u33 => Fa.Flat.hold(hs3, Fl.Val.exp{f23, Fl.Val.nil{}}, Fl.Op.exp{f23, hs3}, n, (x3 => n23 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x3}), n23, bs33, u33)))) == Fa.Flat{C.Hold.code(hs3, Fl.Val.exp{Fa.Place.fn(o, v4), Fl.Val.nil{}}, Fl.Op.exp{Fa.Place.fn(o, v4), hs3}, n), Con{b23, Fa.Blocks.rev(bf3, bs6)}, 1n+v4} : Fa.Flat}; hold.of(hs3, Fl.Val.exp{Fa.Place.fn(o, v4), Fl.Val.nil{}}, Fl.Op.exp{Fa.Place.fn(o, v4), hs3}, n, (x3 => n23 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x3}), n23, Con{b23, Fa.Blocks.rev(bf3, bs6)}, 1n+v4)), Con{b23, Fa.Blocks.rev(bf3, bs6)}, 1n+v4, x3 => j2 => ret.is(ls, o, c2, p4.b(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}), p), Con{b6, Fa.Blocks.rev(bf3, bs6)}, 1n+v4, x3, j2))), (%Equal.sym(Nat, C.Sites.count(Cd.Code.exp{f, as, c2}, ls, n), Nat.add(a4, 1n), sites.app(Ps.Code.sites(f, ys4, m3), [Ps.Site{w3, f, ys4, False{}, False{}}])) : {Fa.Flat{h3, Con{b6, Fa.Blocks.rev(bf3, bs6)}, 1n+v4} == Fa.Flat{h3, Fa.Blocks.rev(List.append(&2, Fl.Block, bf3, [Fl.Block{Fa.Place.fn(o, v4), w3, m3, cf3}]), bs6), Nat.add(_, u6)} : Fa.Flat}; hold.end(h3, Fa.Place.fn(o, v4), w3, cf3, bf3, a4, bs6, u6, m3, k4, g4))))
    case Cd.Code.tup{+q, +a, +b, +c2}:
      +bs7 => +u7 => (+ys5 = Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)); +out = Out(Cd.Code.tup{q, a, b, c2}, o, ls, n, bs7, u7); %Equal.sym(Fa.Env(), Fa.Env.level(Env.is(ls), n), Env.is(ys5), env.one(ls, n)) : {Fa.Flat.with(Fa.Code.flat(c2, o, _, 1n+n, bs7, u7), d2 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(Env.is(ls), a), Fa.Atom.flat(Env.is(ls), b)}, d2}) == out : Fa.Flat}; %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), C.Atom.at(ls, a), atom.is(ls, a)) : {Fa.Flat.with(Fa.Code.flat(c2, o, Env.is(ys5), 1n+n, bs7, u7), d2 => Fl.Code.op{Fl.Op.tup{q, _, Fa.Atom.flat(Env.is(ls), b)}, d2}) == out : Fa.Flat}; %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), b), C.Atom.at(ls, b), atom.is(ls, b)) : {Fa.Flat.with(Fa.Code.flat(c2, o, Env.is(ys5), 1n+n, bs7, u7), d2 => Fl.Code.op{Fl.Op.tup{q, C.Atom.at(ls, a), _}, d2}) == out : Fa.Flat}; with.of(Fa.Code.flat(c2, o, Env.is(ys5), 1n+n, bs7, u7), d2 => Fl.Code.op{Fl.Op.tup{q, C.Atom.at(ls, a), C.Atom.at(ls, b)}, d2}, C.Code.plain(c2, o, ys5, 1n+n, u7), Fa.Blocks.rev(St.Code.blocks(c2, o, ys5, 1n+n, u7), bs7), Nat.add(C.Sites.count(c2, ys5, 1n+n), u7), flat.is(c2, o, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, F.tup.fit(q, a, b, c2, kd, ls, n, g, h))(bs7, u7)))
    case Cd.Code.con{+a, +b, +c2}:
      +bs9 => +u9 => (+a5 = Ps.Atom.lv(ls, a); +b7 = Ps.Atom.lv(ls, b); +ys7 = Ps.Lvs.append(ls, [Ps.Lv.con{n, a5, b7}]); +out3 = Out(Cd.Code.con{a, b, c2}, o, ls, n, bs9, u9); %Equal.sym(Fa.Sym, Fa.Env.sym(Env.is(ls), a), Lv.sym(a5), env.sym(ls, a)) : {Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.list{n, _, Fa.Env.sym(Env.is(ls), b)}), 1n+n, bs9, u9), d4 => Fl.Code.op{Fl.Op.con{Fa.Sym.at(_), Fa.Sym.at(Fa.Env.sym(Env.is(ls), b))}, d4}) == out3 : Fa.Flat}; %Equal.sym(Fa.Sym, Fa.Env.sym(Env.is(ls), b), Lv.sym(b7), env.sym(ls, b)) : {Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.list{n, Lv.sym(a5), _}), 1n+n, bs9, u9), d4 => Fl.Code.op{Fl.Op.con{Fa.Sym.at(Lv.sym(a5)), Fa.Sym.at(_)}, d4}) == out3 : Fa.Flat}; %Equal.sym(Fl.Atom, Fa.Sym.at(Lv.sym(a5)), Ps.Lv.at(a5), sym.at(a5)) : {Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.list{n, Lv.sym(a5), Lv.sym(b7)}), 1n+n, bs9, u9), d4 => Fl.Code.op{Fl.Op.con{_, Fa.Sym.at(Lv.sym(b7))}, d4}) == out3 : Fa.Flat}; %Equal.sym(Fl.Atom, Fa.Sym.at(Lv.sym(b7)), Ps.Lv.at(b7), sym.at(b7)) : {Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.list{n, Lv.sym(a5), Lv.sym(b7)}), 1n+n, bs9, u9), d4 => Fl.Code.op{Fl.Op.con{Ps.Lv.at(a5), _}, d4}) == out3 : Fa.Flat}; %env.app(ls, [Ps.Lv.con{n, a5, b7}]) : {Fa.Flat.with(Fa.Code.flat(c2, o, _, 1n+n, bs9, u9), d4 => Fl.Code.op{Fl.Op.con{Ps.Lv.at(a5), Ps.Lv.at(b7)}, d4}) == out3 : Fa.Flat}; with.of(Fa.Code.flat(c2, o, Env.is(ys7), 1n+n, bs9, u9), d4 => Fl.Code.op{Fl.Op.con{Ps.Lv.at(a5), Ps.Lv.at(b7)}, d4}, C.Code.plain(c2, o, ys7, 1n+n, u9), Fa.Blocks.rev(St.Code.blocks(c2, o, ys7, 1n+n, u9), bs9), Nat.add(C.Sites.count(c2, ys7, 1n+n), u9), flat.is(c2, o, kd, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, g, F.con.fit(a, b, c2, kd, ls, n, g, h))(bs9, u9)))
    case Cd.Code.pap{+k, +q, +a, +c2}:
      +bs8 => +u8 => (+ys6 = Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)); +out2 = Out(Cd.Code.pap{k, q, a, c2}, o, ls, n, bs8, u8); %Equal.sym(Fa.Env(), Fa.Env.level(Env.is(ls), n), Env.is(ys6), env.one(ls, n)) : {Fa.Flat.with(Fa.Code.flat(c2, o, _, 1n+n, bs8, u8), d3 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q), [Fa.Atom.flat(Env.is(ls), a)]}, d3}) == out2 : Fa.Flat}; %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), C.Atom.at(ls, a), atom.is(ls, a)) : {Fa.Flat.with(Fa.Code.flat(c2, o, Env.is(ys6), 1n+n, bs8, u8), d3 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q), [_]}, d3}) == out2 : Fa.Flat}; with.of(Fa.Code.flat(c2, o, Env.is(ys6), 1n+n, bs8, u8), d3 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q), [C.Atom.at(ls, a)]}, d3}, C.Code.plain(c2, o, ys6, 1n+n, u8), Fa.Blocks.rev(St.Code.blocks(c2, o, ys6, 1n+n, u8), bs8), Nat.add(C.Sites.count(c2, ys6, 1n+n), u8), flat.is(c2, o, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, F.pap.fit(k, q, a, c2, kd, ls, n, g, h))(bs8, u8)))
    case Cd.Code.more{+a, +c1, +c2}:
      more.is(a, c1, c2, kd, g, o, ls, n, h, h0 => flat.is(c1, o, kd, Ps.Atom.fill(ls, a), n, g, h0), h0 => flat.is(c2, o, kd, ls, n, g, h0))
    case Cd.Code.open{+a, +c2}:
      +bs15 => +u15 => (%Equal.sym(Fa.Sym, Fa.Env.sym(Env.is(ls), a), Lv.sym(Ps.Atom.lv(ls, a)), env.sym(ls, a)) : {Fa.Flat.open(_, n, x8 => y6 => m4 => Fa.Code.flat(c2, o, Fa.Env.push(Fa.Env.push(Env.is(ls), x8), y6), m4, bs15, u15)) == Out(Cd.Code.open{a, c2}, o, ls, n, bs15, u15) : Fa.Flat}; {\{Ps.Lv.con: _ => +x22 => +y22 => hc2 => (%env.app(ls, [x22, y22]) : {Fa.Code.flat(c2, o, _, n, bs15, u15) == Out(c2, o, Ps.Lvs.append(ls, [x22, y22]), n, bs15, u15) : Fa.Flat}; hc2(bs15, u15)); \{Ps.Lv.list: +a22 => +j3 => hc2 => (+es4 = {[Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(j3)}] : List<&2, Ps.Lv>}; +ys10 = Ps.Lvs.append(ls, es4); %env.app(ls, es4) : {Fa.Flat.with(Fa.Code.flat(c2, o, _, 2n+n, bs15, u15), d9 => Fl.Code.open{a22, d9}) == Fa.Flat{Fa.Code.with(C.Code.plain(c2, o, ys10, 2n+n, u15), d9 => Fl.Code.open{a22, d9}), Fa.Blocks.rev(St.Code.blocks(c2, o, ys10, 2n+n, u15), bs15), Nat.add(C.Sites.count(c2, ys10, 2n+n), u15)} : Fa.Flat}; with.of(Fa.Code.flat(c2, o, Env.is(ys10), 2n+n, bs15, u15), d9 => Fl.Code.open{a22, d9}, C.Code.plain(c2, o, ys10, 2n+n, u15), Fa.Blocks.rev(St.Code.blocks(c2, o, ys10, 2n+n, u15), bs15), Nat.add(C.Sites.count(c2, ys10, 2n+n), u15), hc2(bs15, u15))); \{Ps.Lv.term: +a22 => hc2 => (+es4 = {[Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, 0n}] : List<&2, Ps.Lv>}; +ys10 = Ps.Lvs.append(ls, es4); %env.app(ls, es4) : {Fa.Flat.with(Fa.Code.flat(c2, o, _, 2n+n, bs15, u15), d9 => Fl.Code.open{a22, d9}) == Fa.Flat{Fa.Code.with(C.Code.plain(c2, o, ys10, 2n+n, u15), d9 => Fl.Code.open{a22, d9}), Fa.Blocks.rev(St.Code.blocks(c2, o, ys10, 2n+n, u15), bs15), Nat.add(C.Sites.count(c2, ys10, 2n+n), u15)} : Fa.Flat}; with.of(Fa.Code.flat(c2, o, Env.is(ys10), 2n+n, bs15, u15), d9 => Fl.Code.open{a22, d9}, C.Code.plain(c2, o, ys10, 2n+n, u15), Fa.Blocks.rev(St.Code.blocks(c2, o, ys10, 2n+n, u15), bs15), Nat.add(C.Sites.count(c2, ys10, 2n+n), u15), hc2(bs15, u15))); \{}}}} : @l2: Ps.Lv -> @hc2: Gives(c2, o, Ps.Lvs.append(ls, F.Open.levels(l2, n)), Open.count(l2, n)) -> {Fa.Flat.open(Lv.sym(l2), n, x32 => y32 => m32 => Fa.Code.flat(c2, o, Fa.Env.push(Fa.Env.push(Env.is(ls), x32), y32), m32, bs15, u15)) == Fa.Flat{C.Open.code(l2, n, es22 => m32 => C.Code.plain(c2, o, Ps.Lvs.append(ls, es22), m32, u15)), Fa.Blocks.rev(St.Open.blocks(l2, n, es22 => m32 => St.Code.blocks(c2, o, Ps.Lvs.append(ls, es22), m32, u15)), bs15), Nat.add(List.length(&2, Ps.Site, Ps.Open.sites(l2, n, es22 => m32 => Ps.Code.sites(c2, Ps.Lvs.append(ls, es22), m32))), u15)} : Fa.Flat}}(Ps.Atom.lv(ls, a), flat.is(c2, o, kd, Ps.Lvs.append(ls, F.Open.levels(Ps.Atom.lv(ls, a), n)), Open.count(Ps.Atom.lv(ls, a), n), g, F.open.fit(a, c2, kd, ls, n, g, h))))
    case Cd.Code.split{+q, +a, +c2}:
      +bs11 => +u11 => (+x4 = C.Atom.at(ls, a); +ys8 = Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)); %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x4, atom.is(ls, a)) : {Fa.Flat.apart(_, bs11, u11, z3 => Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.levels(2n, n, Env.is(ls)), 2n+n, bs11, u11), d5 => Fa.Split.code(q, _, n, d5))) == Out(Cd.Code.split{q, a, c2}, o, ls, n, bs11, u11) : Fa.Flat}; %Equal.sym(Fa.Env(), Fa.Env.levels(2n, n, Env.is(ls)), Env.is(ys8), env.terms(ls, 2n, n)) : {Fa.Flat.apart(x4, bs11, u11, z3 => Fa.Flat.with(Fa.Code.flat(c2, o, _, 2n+n, bs11, u11), d5 => Fa.Split.code(q, x4, n, d5))) == Out(Cd.Code.split{q, a, c2}, o, ls, n, bs11, u11) : Fa.Flat}; apart.of(x4, y2 => d5 => Fa.Split.code(q, y2, n, d5), c2, o, ys8, 2n+n, bs11, u11, x4, {==}, i => e => flat.is(c2, o, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, g, F.split.fit(q, a, c2, kd, ls, n, i, g, e, h))))
    case Cd.Code.unpair{+a, +c2}:
      +bs12 => +u12 => (+x5 = C.Atom.at(ls, a); +ys9 = Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)); %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x5, atom.is(ls, a)) : {Fa.Flat.apart(_, bs12, u12, z4 => Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.levels(3n, n, Env.is(ls)), 3n+n, bs12, u12), d6 => Fl.Code.unpair{_, d6})) == Out(Cd.Code.unpair{a, c2}, o, ls, n, bs12, u12) : Fa.Flat}; %Equal.sym(Fa.Env(), Fa.Env.levels(3n, n, Env.is(ls)), Env.is(ys9), env.terms(ls, 3n, n)) : {Fa.Flat.apart(x5, bs12, u12, z4 => Fa.Flat.with(Fa.Code.flat(c2, o, _, 3n+n, bs12, u12), d6 => Fl.Code.unpair{x5, d6})) == Out(Cd.Code.unpair{a, c2}, o, ls, n, bs12, u12) : Fa.Flat}; apart.of(x5, y3 => d6 => Fl.Code.unpair{y3, d6}, c2, o, ys9, 3n+n, bs12, u12, x5, {==}, i2 => e2 => flat.is(c2, o, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, g, F.unpair.fit(a, c2, kd, ls, n, i2, g, e2, h))))
    case Cd.Code.data{+a, +c2}:
      +bs13 => +u13 => (+x6 = C.Atom.at(ls, a); %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x6, atom.is(ls, a)) : {Fa.Flat.test(_, v22 => Fl.Val.is_data(v22), bs13, u13, z5 => Fa.Code.flat(c2, o, Env.is(ls), n, bs13, u13), d7 => Fl.Code.data{_, d7}) == Out(Cd.Code.data{a, c2}, o, ls, n, bs13, u13) : Fa.Flat}; test.of(x6, y4 => d7 => Fl.Code.data{y4, d7}, v22 => Fl.Val.is_data(v22), v22 => Fl.Val.is_data(v22), c2, o, ls, n, bs13, u13, x6, {==}, v22 => {==}, i3 => e3 => flat.is(c2, o, kd, ls, n, g, F.data.loc(a, c2, kd, ls, i3, g, e3, h)), v5 => e3 => k5 => flat.is(c2, o, kd, ls, n, g, F.data.imm(a, c2, kd, ls, v5, g, e3, k5, h))))
    case Cd.Code.rfl{+a, +c2}:
      +bs14 => +u14 => (+x7 = C.Atom.at(ls, a); %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x7, atom.is(ls, a)) : {Fa.Flat.test(_, v23 => Fa.Val.is_rfl(v23), bs14, u14, z6 => Fa.Code.flat(c2, o, Env.is(ls), n, bs14, u14), d8 => Fl.Code.rfl{_, d8}) == Out(Cd.Code.rfl{a, c2}, o, ls, n, bs14, u14) : Fa.Flat}; test.of(x7, y5 => d8 => Fl.Code.rfl{y5, d8}, v23 => Fa.Val.is_rfl(v23), v23 => Ps.Val.is_rfl(v23), c2, o, ls, n, bs14, u14, x7, {==}, v23 => rfl.same(v23), i4 => e4 => flat.is(c2, o, kd, ls, n, g, F.rfl.loc(a, c2, kd, ls, i4, g, e4, h)), v6 => e4 => k6 => flat.is(c2, o, kd, ls, n, g, F.rfl.imm(a, c2, kd, ls, v6, g, e4, k6, h))))
    case Cd.Code.mat{+a, +k, +c1, +c2}:
      mat.is(a, k, c1, c2, kd, g, o, ls, n, h, h0 => flat.is(c1, o, kd, ls, n, g, h0), h0 => flat.is(c2, o, kd, ls, n, g, h0))
    case Cd.Code.case{+a, +k, +r, +c1, +c2}:
      case.is(a, k, r, c1, c2, kd, g, o, ls, n, h, h0 => flat.is(c1, o, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), Nat.add(r, 1n+n), g, h0), h0 => flat.is(c2, o, kd, ls, 1n+n, g, h0))
    case Cd.Code.cut{+as, +c2}:
      bs10 => u10 => (%Equal.sym(Fa.Env(), Fa.Env.cut(as, Env.is(ls), Ls.Levels.none(Fa.Sym)), Env.is(Ps.Atoms.lvs(ls, as)), cut.go(as, ls, Ls.Levels.none(Fa.Sym))) : {Fa.Code.flat(c2, o, _, n, bs10, u10) == Out(c2, o, Ps.Atoms.lvs(ls, as), n, bs10, u10) : Fa.Flat}; flat.is(c2, o, kd, Ps.Atoms.lvs(ls, as), n, g, F.cut.fit(as, c2, kd, ls, g, h))(bs10, u10))
