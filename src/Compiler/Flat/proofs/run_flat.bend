# flat: Flat writes the plain code and its blocks
# ===============================================
#
# Flat goes through a code of K with its levels in trees, and puts each block that it made
# in front of the others. What it gives is the code of run_code.bend and the blocks of
# run_sites.bend.

import Base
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
      Nil{}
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

# a level that a test found to have a value is where it was
def sym.fill(l: Ps.Lv) -> {Lv.sym(Ps.Lv.fill(l)) == Lv.sym(l) : Fa.Sym}:
  match l:
    case Ps.Lv.term{_}:
      {==}
    case Ps.Lv.list{_, 0n}:
      {==}
    case Ps.Lv.list{_, 1n+_}:
      {==}
    case Ps.Lv.con{_, _, _}:
      {==}

def syms.fill(ls: List<&2, Ps.Lv>, i: Nat) -> {Lvs.syms(Ps.Lvs.fill(ls, i)) == Lvs.syms(ls) : List<&2, Fa.Sym>}:
  match ls i:
    case Nil{} _:
      {==}
    case Con{+l, +rest} 0n:
      Equal.cong(Fa.Sym, List<&2, Fa.Sym>, x => Con{x, Lvs.syms(rest)}, Lv.sym(Ps.Lv.fill(l)), Lv.sym(l), sym.fill(l))
    case Con{+l, +rest} 1n+(+p):
      Equal.cong(List<&2, Fa.Sym>, List<&2, Fa.Sym>, xs => Con{Lv.sym(l), xs}, Lvs.syms(Ps.Lvs.fill(rest, p)), Lvs.syms(rest), syms.fill(rest, p))

def env.fill(+ls: List<&2, Ps.Lv>, a: Cd.Atom) -> {Env.is(Ps.Atom.fill(ls, a)) == Env.is(ls) : Fa.Env()}:
  match a:
    case Cd.Atom.loc{+i}:
      Equal.cong(List<&2, Fa.Sym>, Fa.Env(), xs => L.pushes(Fa.Sym, xs, Ls.Levels.none(Fa.Sym)), Lvs.syms(Ps.Lvs.fill(ls, i)), Lvs.syms(ls), syms.fill(ls, i))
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

# Atoms
# -----

# what an atom of K is
def env.sym(+ls: List<&2, Ps.Lv>, a: Cd.Atom) -> {Fa.Env.sym(Env.is(ls), a) == Lv.sym(Ps.Atom.lv(ls, a)) : Fa.Sym}:
  match a:
    case Cd.Atom.loc{+i}:
      Equal.trans(Fa.Sym, Fa.Env.sym(Env.is(ls), Cd.Atom.loc{i}), L.get(Fa.Sym, Lvs.syms(ls), i, Fa.Sym.imm(Fl.Val.nil{})), Lv.sym(Ps.Lvs.at(ls, i)), L.list.at(Fa.Sym, Lvs.syms(ls), i, Fa.Sym.imm(Fl.Val.nil{})), syms.get(ls, i))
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

def env.cut(+ls: List<&2, Ps.Lv>, as: List<&2, Cd.Atom>) -> {Fa.Env.cut(as, Env.is(ls), Ls.Levels.none(Fa.Sym)) == Env.is(Ps.Atoms.lvs(ls, as)) : Fa.Env()}:
  cut.go(as, ls, Ls.Levels.none(Fa.Sym))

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
      Nil{}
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

def caps.con(a: Fl.Atom, +l: Ps.Lv, +rest: List<&2, Ps.Lv>, +i: Nat, +last: List<&2, Fl.Atom>, e: {Ps.Lv.at(l) == a : Fl.Atom}, h: Caps.is(rest, i, last), g: Caps.is(rest, 1n+i, last)) ->
  {Fa.Caps.of(Con{a, Lvs.ats(rest)}, i, last) == Fa.Caps{C.Held.atoms.con(a, C.Held.atoms(rest)), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.con(a, l, i, j => Ps.Held.levels(rest, j))), last)} : Fa.Caps}:
  match a:
    case Fl.Atom.imm{+v}:
      %Equal.sym(Fa.Caps, Fa.Caps.of(Lvs.ats(rest), i, last), Fa.Caps{C.Held.atoms(rest), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, i)), last)}, h) :
        {Fa.Caps.known(Fl.Atom.imm{v}, _) == Fa.Caps{C.Held.atoms(rest), Con{Ps.Lv.at(l), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, i)), last)}} : Fa.Caps}
      %Equal.sym(Fl.Atom, Ps.Lv.at(l), Fl.Atom.imm{v}, e) : {Fa.Caps{C.Held.atoms(rest), Con{Fl.Atom.imm{v}, List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, i)), last)}} == Fa.Caps{C.Held.atoms(rest), Con{_, List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, i)), last)}} : Fa.Caps}
      {==}
    case Fl.Atom.loc{+j}:
      %Equal.sym(Fa.Caps, Fa.Caps.of(Lvs.ats(rest), 1n+i, last), Fa.Caps{C.Held.atoms(rest), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, 1n+i)), last)}, g) :
        {Fa.Caps.con(Fl.Atom.loc{j}, Fl.Atom.loc{i}, _) == Fa.Caps{Con{Fl.Atom.loc{j}, C.Held.atoms(rest)}, Con{Ps.Lv.at(Ps.Lv.move(l, i)), List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, 1n+i)), last)}} : Fa.Caps}
      %Equal.sym(Fl.Atom, Ps.Lv.at(Ps.Lv.move(l, i)), Fl.Atom.loc{i}, move.at(l, i)) :
        {Fa.Caps{Con{Fl.Atom.loc{j}, C.Held.atoms(rest)}, Con{Fl.Atom.loc{i}, List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, 1n+i)), last)}} == Fa.Caps{Con{Fl.Atom.loc{j}, C.Held.atoms(rest)}, Con{_, List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(rest, 1n+i)), last)}} : Fa.Caps}
      {==}

def caps.is(ms: List<&2, Ps.Lv>, +i: Nat, +last: List<&2, Fl.Atom>) -> Caps.is(ms, i, last):
  match ms:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      caps.con(Ps.Lv.at(l), l, rest, i, last, {==}, caps.is(rest, i, last), caps.is(rest, 1n+i, last))

# their number
def count.con(a: Fl.Atom, +l: Ps.Lv, +rest: List<&2, Ps.Lv>, +i: Nat, e: {Ps.Lv.at(l) == a : Fl.Atom}, h: {List.length(&2, Fl.Atom, C.Held.atoms(rest)) == Ps.Held.count(Ps.Held.levels(rest, i)) : Nat}, g: {List.length(&2, Fl.Atom, C.Held.atoms(rest)) == Ps.Held.count(Ps.Held.levels(rest, 1n+i)) : Nat}) ->
  {List.length(&2, Fl.Atom, C.Held.atoms.con(a, C.Held.atoms(rest))) == Ps.Held.count(Ps.Held.con(a, l, i, j => Ps.Held.levels(rest, j))) : Nat}:
  match a:
    case Fl.Atom.imm{+v}:
      %Equal.sym(Fl.Atom, Ps.Lv.at(l), Fl.Atom.imm{v}, e) : {List.length(&2, Fl.Atom, C.Held.atoms(rest)) == List.length(&2, Nat, Ps.Held.sizes.con(_, Ps.Lv.size(l), Ps.Held.sizes(Ps.Held.levels(rest, i)))) : Nat}
      h
    case Fl.Atom.loc{+j}:
      %Equal.sym(Fl.Atom, Ps.Lv.at(Ps.Lv.move(l, i)), Fl.Atom.loc{i}, move.at(l, i)) :
        {1n+List.length(&2, Fl.Atom, C.Held.atoms(rest)) == List.length(&2, Nat, Ps.Held.sizes.con(_, Ps.Lv.size(Ps.Lv.move(l, i)), Ps.Held.sizes(Ps.Held.levels(rest, 1n+i)))) : Nat}
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Fl.Atom, C.Held.atoms(rest)), Ps.Held.count(Ps.Held.levels(rest, 1n+i)), g)

def count.is(ms: List<&2, Ps.Lv>, +i: Nat) -> {List.length(&2, Fl.Atom, C.Held.atoms(ms)) == Ps.Held.count(Ps.Held.levels(ms, i)) : Nat}:
  match ms:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      count.con(Ps.Lv.at(l), l, rest, i, {==}, count.is(rest, i), count.is(rest, 1n+i))

def is_imm(a: Fl.Atom) -> Bool:
  match a:
    case Fl.Atom.imm{_}:
      True{}
    case Fl.Atom.loc{_}:
      False{}

def loc.imm(-G: Type, -i: Nat, -v: Fl.Val, e: {Fl.Atom.loc{i} == Fl.Atom.imm{v} : Fl.Atom}) -> G:
  B.ff(G, Equal.cong(Fl.Atom, Bool, a => is_imm(a), Fl.Atom.loc{i}, Fl.Atom.imm{v}, e))

# a block makes none of its captured levels itself
def one.sym(l: Ps.Lv, -v: Fl.Val, e: {Ps.Lv.at(l) == Fl.Atom.imm{v} : Fl.Atom}) -> {Fa.Sym.atom{Ps.Lv.at(l)} == Lv.sym(l) : Fa.Sym}:
  match l:
    case Ps.Lv.term{_}:
      {==}
    case Ps.Lv.list{_, _}:
      {==}
    case Ps.Lv.con{+i, +a, +b}:
      loc.imm({Fa.Sym.atom{Fl.Atom.loc{i}} == Fa.Sym.list{i, Lv.sym(a), Lv.sym(b)} : Fa.Sym}, i, v, e)

def move.sym(l: Ps.Lv, -i: Nat) -> {Lv.sym(Ps.Lv.move(l, i)) == Fa.Sym.atom{Fl.Atom.loc{i}} : Fa.Sym}:
  match l:
    case Ps.Lv.term{_}:
      {==}
    case Ps.Lv.list{_, _}:
      {==}
    case Ps.Lv.con{_, _, _}:
      {==}

def Atoms.syms(as: List<&2, Fl.Atom>) -> List<&2, Fa.Sym>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Fa.Sym.atom{a}, Atoms.syms(rest)}

def Held.is(-ms: List<&2, Ps.Lv>, -i: Nat) -> Data:
  {Atoms.syms(Lvs.ats(Ps.Held.levels(ms, i))) == Lvs.syms(Ps.Held.levels(ms, i)) : List<&2, Fa.Sym>}

# the levels that a block captured are values or constants
def held.con(a: Fl.Atom, +l: Ps.Lv, +rest: List<&2, Ps.Lv>, +i: Nat, e: {Ps.Lv.at(l) == a : Fl.Atom}, h: Held.is(rest, i), g: Held.is(rest, 1n+i)) ->
  {Atoms.syms(Lvs.ats(Ps.Held.con(a, l, i, j => Ps.Held.levels(rest, j)))) == Lvs.syms(Ps.Held.con(a, l, i, j => Ps.Held.levels(rest, j))) : List<&2, Fa.Sym>}:
  match a:
    case Fl.Atom.imm{+v}:
      %one.sym(l, v, e) : {Con{Fa.Sym.atom{Ps.Lv.at(l)}, Atoms.syms(Lvs.ats(Ps.Held.levels(rest, i)))} == Con{_, Lvs.syms(Ps.Held.levels(rest, i))} : List<&2, Fa.Sym>}
      Equal.cong(List<&2, Fa.Sym>, List<&2, Fa.Sym>, xs => Con{Fa.Sym.atom{Ps.Lv.at(l)}, xs}, Atoms.syms(Lvs.ats(Ps.Held.levels(rest, i))), Lvs.syms(Ps.Held.levels(rest, i)), h)
    case Fl.Atom.loc{_}:
      %Equal.sym(Fl.Atom, Ps.Lv.at(Ps.Lv.move(l, i)), Fl.Atom.loc{i}, move.at(l, i)) :
        {Con{Fa.Sym.atom{_}, Atoms.syms(Lvs.ats(Ps.Held.levels(rest, 1n+i)))} == Con{Lv.sym(Ps.Lv.move(l, i)), Lvs.syms(Ps.Held.levels(rest, 1n+i))} : List<&2, Fa.Sym>}
      %Equal.sym(Fa.Sym, Lv.sym(Ps.Lv.move(l, i)), Fa.Sym.atom{Fl.Atom.loc{i}}, move.sym(l, i)) :
        {Con{Fa.Sym.atom{Fl.Atom.loc{i}}, Atoms.syms(Lvs.ats(Ps.Held.levels(rest, 1n+i)))} == Con{_, Lvs.syms(Ps.Held.levels(rest, 1n+i))} : List<&2, Fa.Sym>}
      Equal.cong(List<&2, Fa.Sym>, List<&2, Fa.Sym>, xs => Con{Fa.Sym.atom{Fl.Atom.loc{i}}, xs}, Atoms.syms(Lvs.ats(Ps.Held.levels(rest, 1n+i))), Lvs.syms(Ps.Held.levels(rest, 1n+i)), g)

def held.is(ms: List<&2, Ps.Lv>, +i: Nat) -> Held.is(ms, i):
  match ms:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      held.con(Ps.Lv.at(l), l, rest, i, {==}, held.is(rest, i), held.is(rest, 1n+i))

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

# the environment of a block that captured the levels ms, then zs, which it has as the atoms as
def block.env(+ms: List<&2, Ps.Lv>, +i: Nat, +as: List<&2, Fl.Atom>, +zs: List<&2, Ps.Lv>, e: {Atoms.syms(as) == Lvs.syms(zs) : List<&2, Fa.Sym>}) ->
  {Fa.Env.of(List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms, i)), as)) == Env.is(Ps.Lvs.append(Ps.Held.levels(ms, i), zs)) : Fa.Env()}:
  +hs = Ps.Held.levels(ms, i)
  +xs = List.append(&2, Fl.Atom, Lvs.ats(hs), as)
  Equal.trans(Fa.Env(), Fa.Env.of(xs), L.pushes(Fa.Sym, Atoms.syms(xs), Ls.Levels.none(Fa.Sym)), Env.is(Ps.Lvs.append(hs, zs)), with.is(xs, Ls.Levels.none(Fa.Sym)),
    Equal.cong(List<&2, Fa.Sym>, Fa.Env(), ys => L.pushes(Fa.Sym, ys, Ls.Levels.none(Fa.Sym)), Atoms.syms(xs), Lvs.syms(Ps.Lvs.append(hs, zs)),
      Equal.trans(List<&2, Fa.Sym>, Atoms.syms(xs), List.append(&2, Fa.Sym, Atoms.syms(Lvs.ats(hs)), Atoms.syms(as)), Lvs.syms(Ps.Lvs.append(hs, zs)), atoms.app(Lvs.ats(hs), as),
        Equal.trans(List<&2, Fa.Sym>, List.append(&2, Fa.Sym, Atoms.syms(Lvs.ats(hs)), Atoms.syms(as)), List.append(&2, Fa.Sym, Lvs.syms(hs), Lvs.syms(zs)), Lvs.syms(Ps.Lvs.append(hs, zs)),
          (%held.is(ms, i) : {List.append(&2, Fa.Sym, Atoms.syms(Lvs.ats(hs)), Atoms.syms(as)) == List.append(&2, Fa.Sym, _, Lvs.syms(zs)) : List<&2, Fa.Sym>}; (%e : {List.append(&2, Fa.Sym, Atoms.syms(Lvs.ats(hs)), Atoms.syms(as)) == List.append(&2, Fa.Sym, Atoms.syms(Lvs.ats(hs)), _) : List<&2, Fa.Sym>}; {==})),
          Equal.sym(List<&2, Fa.Sym>, Lvs.syms(Ps.Lvs.append(hs, zs)), List.append(&2, Fa.Sym, Lvs.syms(hs), Lvs.syms(zs)), syms.app(hs, zs))))))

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

# Instructions that make a block
# ------------------------------

# r and q: what Flat makes of the code of the block and of the rest
def push.of(-body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, -rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +as: List<&2, Fl.Atom>, +env: List<&2, Fl.Atom>, +o: Fa.Place, +cf: Fl.Code, +bf: List<&2, Fl.Block>, +v: Nat, +c2: Fl.Code, +b2: List<&2, Fl.Block>, +w: Nat,
  r: {body(env, 1n+List.length(&2, Fl.Atom, as)) == Fa.Flat{cf, bf, v} : Fa.Flat}, q: {rest(Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.frame{}, 1n+List.length(&2, Fl.Atom, as), cf}, bf}, 1n+v) == Fa.Flat{c2, b2, w} : Fa.Flat}) ->
  {Fa.Flat.push(Fa.Caps{as, env}, o, body, rest) == Fa.Flat{Fa.Code.with(c2, c => Fl.Code.push{Fa.Place.fn(o, v), as, c}), b2, w} : Fa.Flat}:
  %Equal.sym(Fa.Flat, body(env, 1n+List.length(&2, Fl.Atom, as)), Fa.Flat{cf, bf, v}, r) :
    {Fa.Flat.block(_, o, Fl.Way.frame{}, 1n+List.length(&2, Fl.Atom, as), f => bs => u => Fa.Flat.with(rest(bs, u), c => Fl.Code.push{f, as, c})) == Fa.Flat{Fa.Code.with(c2, c => Fl.Code.push{Fa.Place.fn(o, v), as, c}), b2, w} : Fa.Flat}
  %Equal.sym(Fa.Flat, rest(Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.frame{}, 1n+List.length(&2, Fl.Atom, as), cf}, bf}, 1n+v), Fa.Flat{c2, b2, w}, q) :
    {Fa.Flat.with(_, c => Fl.Code.push{Fa.Place.fn(o, v), as, c}) == Fa.Flat{Fa.Code.with(c2, c => Fl.Code.push{Fa.Place.fn(o, v), as, c}), b2, w} : Fa.Flat}
  {==}

# the code after a function or a thunk gives its value a
def hold.of(as: List<&2, Fl.Atom>, +w: Fl.Val, +op: Fl.Op, +n: Nat, -rest: Fl.Atom -> Nat -> Fa.Flat, +bs: List<&2, Fl.Block>, +u: Nat, q: @+a: Fl.Atom -> @+m: Nat -> {rest(a, m) == Fa.Flat{Fl.Code.ret{a}, bs, u} : Fa.Flat}) ->
  {Fa.Flat.hold(as, w, op, n, rest) == Fa.Flat{C.Hold.code(as, w, op, n), bs, u} : Fa.Flat}:
  match as:
    case Nil{}:
      q(Fl.Atom.imm{w}, n)
    case Con{_, _}:
      %Equal.sym(Fa.Flat, rest(Fl.Atom.loc{n}, 1n+n), Fa.Flat{Fl.Code.ret{Fl.Atom.loc{n}}, bs, u}, q(Fl.Atom.loc{n}, 1n+n)) : {Fa.Flat.with(_, c => Fl.Code.op{op, c}) == Fa.Flat{Fl.Code.op{op, Fl.Code.ret{Fl.Atom.loc{n}}}, bs, u} : Fa.Flat}
      {==}

def clo.of(-body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, -rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +as: List<&2, Fl.Atom>, +env: List<&2, Fl.Atom>, +o: Fa.Place, +d: Bool, +n: Nat, +cf: Fl.Code, +bf: List<&2, Fl.Block>, +v: Nat,
  r: {body(env, 1n+List.length(&2, Fl.Atom, as)) == Fa.Flat{cf, bf, v} : Fa.Flat},
  q: @+a: Fl.Atom -> @+m: Nat -> {rest(Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.fun{d}, 1n+List.length(&2, Fl.Atom, as), cf}, bf}, 1n+v, a, m) == Fa.Flat{Fl.Code.ret{a}, Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.fun{d}, 1n+List.length(&2, Fl.Atom, as), cf}, bf}, 1n+v} : Fa.Flat}) ->
  {Fa.Flat.clo(Fa.Caps{as, env}, o, d, n, body, rest) == Fa.Flat{C.Hold.code(as, Fl.Val.fun{Fa.Place.fn(o, v), Fl.Val.nil{}}, Fl.Op.fun{Fa.Place.fn(o, v), as}, n), Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.fun{d}, 1n+List.length(&2, Fl.Atom, as), cf}, bf}, 1n+v} : Fa.Flat}:
  +b = {Fl.Block{Fa.Place.fn(o, v), Fl.Way.fun{d}, 1n+List.length(&2, Fl.Atom, as), cf} : Fl.Block}
  %Equal.sym(Fa.Flat, body(env, 1n+List.length(&2, Fl.Atom, as)), Fa.Flat{cf, bf, v}, r) :
    {Fa.Flat.block(_, o, Fl.Way.fun{d}, 1n+List.length(&2, Fl.Atom, as), +f => bs => u => Fa.Flat.hold(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(bs, u))) == Fa.Flat{C.Hold.code(as, Fl.Val.fun{Fa.Place.fn(o, v), Fl.Val.nil{}}, Fl.Op.fun{Fa.Place.fn(o, v), as}, n), Con{b, bf}, 1n+v} : Fa.Flat}
  hold.of(as, Fl.Val.fun{Fa.Place.fn(o, v), Fl.Val.nil{}}, Fl.Op.fun{Fa.Place.fn(o, v), as}, n, rest(Con{b, bf}, 1n+v), Con{b, bf}, 1n+v, q)

def exp.of(-body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, -rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +as: List<&2, Fl.Atom>, +env: List<&2, Fl.Atom>, +o: Fa.Place, +n: Nat, +cf: Fl.Code, +bf: List<&2, Fl.Block>, +v: Nat,
  r: {body(env, List.length(&2, Fl.Atom, as)) == Fa.Flat{cf, bf, v} : Fa.Flat},
  q: @+a: Fl.Atom -> @+m: Nat -> {rest(Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.exp{}, List.length(&2, Fl.Atom, as), cf}, bf}, 1n+v, a, m) == Fa.Flat{Fl.Code.ret{a}, Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.exp{}, List.length(&2, Fl.Atom, as), cf}, bf}, 1n+v} : Fa.Flat}) ->
  {Fa.Flat.exp(Fa.Caps{as, env}, o, n, body, rest) == Fa.Flat{C.Hold.code(as, Fl.Val.exp{Fa.Place.fn(o, v), Fl.Val.nil{}}, Fl.Op.exp{Fa.Place.fn(o, v), as}, n), Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.exp{}, List.length(&2, Fl.Atom, as), cf}, bf}, 1n+v} : Fa.Flat}:
  +b = {Fl.Block{Fa.Place.fn(o, v), Fl.Way.exp{}, List.length(&2, Fl.Atom, as), cf} : Fl.Block}
  %Equal.sym(Fa.Flat, body(env, List.length(&2, Fl.Atom, as)), Fa.Flat{cf, bf, v}, r) :
    {Fa.Flat.block(_, o, Fl.Way.exp{}, List.length(&2, Fl.Atom, as), +f => bs => u => Fa.Flat.hold(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u))) == Fa.Flat{C.Hold.code(as, Fl.Val.exp{Fa.Place.fn(o, v), Fl.Val.nil{}}, Fl.Op.exp{Fa.Place.fn(o, v), as}, n), Con{b, bf}, 1n+v} : Fa.Flat}
  hold.of(as, Fl.Val.exp{Fa.Place.fn(o, v), Fl.Val.nil{}}, Fl.Op.exp{Fa.Place.fn(o, v), as}, n, rest(Con{b, bf}, 1n+v), Con{b, bf}, 1n+v, q)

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
  %Equal.sym(Fa.Env(), Fa.Env.of(List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms, i)), last)), Env.is(ys), block.env(ms, i, last, zs, e)) : {Fa.Code.flat(f, o, _, k, bs, u) == Out(f, o, ys, m, bs, u) : Fa.Flat}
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

def num.push(+a: Nat, +b: Nat, +u: Nat) -> {Nat.add(Nat.add(a, 1n+b), u) == Nat.add(b, 1n+Nat.add(a, u)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, 1n+b), u), 1n+Nat.add(b, Nat.add(a, u)), Nat.add(b, 1n+Nat.add(a, u)), num.two(a, 1n+b, u), Equal.sym(Nat, Nat.add(b, 1n+Nat.add(a, u)), 1n+Nat.add(b, Nat.add(a, u)), W.add.succ(b, Nat.add(a, u))))

# Frames
# ------

# the blocks and the number after a frame, in the way of Flat and in that of Code.blocks. cf, bf, a: the code f of the
# frame, its blocks and their number; c2, b2, z: those of the rest
def push.end(+c2: Fl.Code, +o: Fa.Place, +as: List<&2, Fl.Atom>, +cf: Fl.Code, +bf: List<&2, Fl.Block>, +a: Nat, +b2: List<&2, Fl.Block>, +z: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +m: Nat, +k: Nat, g: {k == m : Nat}) ->
  {Fa.Flat{Fa.Code.with(c2, c => Fl.Code.push{Fa.Place.fn(o, Nat.add(a, u)), as, c}), Fa.Blocks.rev(b2, Con{Fl.Block{Fa.Place.fn(o, Nat.add(a, u)), Fl.Way.frame{}, k, cf}, Fa.Blocks.rev(bf, bs)}), Nat.add(z, 1n+Nat.add(a, u))} ==
    Fa.Flat{Fa.Code.with(c2, c => Fl.Code.push{Fa.Place.fn(o, Nat.add(a, u)), as, c}), Fa.Blocks.rev(List.append(&2, Fl.Block, bf, Con{Fl.Block{Fa.Place.fn(o, Nat.add(a, u)), Fl.Way.frame{}, m, cf}, b2}), bs), Nat.add(Nat.add(a, 1n+z), u)} : Fa.Flat}:
  +v = Nat.add(a, u)
  +c = Fa.Code.with(c2, c => Fl.Code.push{Fa.Place.fn(o, v), as, c})
  +b = {Fl.Block{Fa.Place.fn(o, v), Fl.Way.frame{}, m, cf} : Fl.Block}
  +r = Fa.Blocks.rev(b2, Con{b, Fa.Blocks.rev(bf, bs)})
  %Equal.sym(Nat, k, m, g) : {Fa.Flat{c, Fa.Blocks.rev(b2, Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.frame{}, _, cf}, Fa.Blocks.rev(bf, bs)}), Nat.add(z, 1n+v)} == Fa.Flat{c, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, Con{b, b2}), bs), Nat.add(Nat.add(a, 1n+z), u)} : Fa.Flat}
  %Equal.sym(List<&2, Fl.Block>, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, Con{b, b2}), bs), r, rev.app(bf, Con{b, b2}, bs)) : {Fa.Flat{c, r, Nat.add(z, 1n+v)} == Fa.Flat{c, _, Nat.add(Nat.add(a, 1n+z), u)} : Fa.Flat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, 1n+z), u), Nat.add(z, 1n+v), num.push(a, z, u)) : {Fa.Flat{c, r, Nat.add(z, 1n+v)} == Fa.Flat{c, r, _} : Fa.Flat}
  {==}

# the levels of a frame, or of a function, whose block waits for a list (l) or a term
def Lvs.of(+ls: List<&2, Ps.Lv>, as: List<&2, Cd.Atom>, l: Bool) -> List<&2, Ps.Lv>:
  Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(l)])

def Lvs.count(+ls: List<&2, Ps.Lv>, as: List<&2, Cd.Atom>, i: Nat) -> Nat:
  Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), i))

def push.go(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, hf: Gives(f, o, Lvs.of(ls, as, Ps.Code.gives(c2)), 1n+Lvs.count(ls, as, 1n)), hc: Gives(c2, o, ls, n)) ->
  {Fa.Code.flat(Cd.Code.push{f, as, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.push{f, as, c2}, o, ls, n, bs, u) : Fa.Flat}:
  +ms = Ps.Atoms.lvs(ls, as)
  +ys = Lvs.of(ls, as, Ps.Code.gives(c2))
  +m = {1n+Lvs.count(ls, as, 1n) : Nat}
  +hs = C.Held.atoms(ms)
  +k = {1n+List.length(&2, Fl.Atom, hs) : Nat}
  +es = List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms, 1n)), [Fl.Atom.loc{0n}])
  +a = C.Sites.count(f, ys, m)
  +v = Nat.add(a, u)
  +cf = C.Code.plain(f, o, ys, m, u)
  +bf = St.Code.blocks(f, o, ys, m, u)
  +b = {Fl.Block{Fa.Place.fn(o, v), Fl.Way.frame{}, k, cf} : Fl.Block}
  +g = {Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Fl.Atom, hs), Lvs.count(ls, as, 1n), count.is(ms, 1n)) : {k == m : Nat}}
  +c3 = C.Code.plain(c2, o, ls, n, 1n+v)
  +b3 = St.Code.blocks(c2, o, ls, n, 1n+v)
  +z = C.Sites.count(c2, ls, n)
  %Equal.sym(Fa.Caps, Fa.Caps.of(Fa.Atoms.flat(Env.is(ls), as), 1n, [Fl.Atom.loc{0n}]), Fa.Caps{hs, es}, caps.at(ls, as, 1n, [Fl.Atom.loc{0n}])) :
    {Fa.Flat.push(_, o, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => Fa.Code.flat(c2, o, Env.is(ls), n, bs2, u2)) == Out(Cd.Code.push{f, as, c2}, o, ls, n, bs, u) : Fa.Flat}
  Equal.trans(Fa.Flat, Fa.Flat.push(Fa.Caps{hs, es}, o, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => Fa.Code.flat(c2, o, Env.is(ls), n, bs2, u2)),
    Fa.Flat{Fa.Code.with(c3, c => Fl.Code.push{Fa.Place.fn(o, v), hs, c}), Fa.Blocks.rev(b3, Con{b, Fa.Blocks.rev(bf, bs)}), Nat.add(z, 1n+v)}, Out(Cd.Code.push{f, as, c2}, o, ls, n, bs, u),
    push.of(as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => Fa.Code.flat(c2, o, Env.is(ls), n, bs2, u2), hs, es, o, cf, Fa.Blocks.rev(bf, bs), v, c3, Fa.Blocks.rev(b3, Con{b, Fa.Blocks.rev(bf, bs)}), Nat.add(z, 1n+v),
      body.of(f, o, ms, 1n, [Fl.Atom.loc{0n}], [Ps.Lv.first(Ps.Code.gives(c2))], m, k, bs, u, first.is(Ps.Code.gives(c2)), g, hf), hc(Con{b, Fa.Blocks.rev(bf, bs)}, 1n+v)),
    (%Equal.sym(Nat, C.Sites.count(Cd.Code.push{f, as, c2}, ls, n), Nat.add(a, 1n+z), sites.app(Ps.Code.sites(f, ys, m), Con{Ps.Site{Fl.Way.frame{}, f, Ps.Held.levels(ms, 1n), Ps.Code.gives(c2), Ps.Code.gives(f)}, Ps.Code.sites(c2, ls, n)})) :
      {Fa.Flat{Fa.Code.with(c3, c => Fl.Code.push{Fa.Place.fn(o, v), hs, c}), Fa.Blocks.rev(b3, Con{b, Fa.Blocks.rev(bf, bs)}), Nat.add(z, 1n+v)} ==
        Fa.Flat{Fa.Code.with(c3, c => Fl.Code.push{Fa.Place.fn(o, v), hs, c}), Fa.Blocks.rev(List.append(&2, Fl.Block, bf, Con{Fl.Block{Fa.Place.fn(o, v), Fl.Way.frame{}, m, cf}, b3}), bs), Nat.add(_, u)} : Fa.Flat};
      push.end(c3, o, hs, cf, bf, a, b3, z, bs, u, m, k, g)))

def push.is(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, hf: Gives(f, o, Lvs.of(ls, as, Ps.Code.gives(c2)), 1n+Lvs.count(ls, as, 1n)), hc: Gives(c2, o, ls, n)) -> Gives(Cd.Code.push{f, as, c2}, o, ls, n):
  bs => u => push.go(f, as, c2, o, ls, n, bs, u, hf, hc)

# Functions and thunks
# --------------------

def last.lv(ls: List<&2, Ps.Lv>, -a: Fl.Atom) -> {C.Atom.at(Ps.Lvs.append(ls, [Ps.Lv.term{a}]), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}) == a : Fl.Atom}:
  match ls:
    case Nil{}:
      {==}
    case Con{_, rest}:
      last.lv(rest, a)

# only the new level comes after them
def last.at(+ls: List<&2, Ps.Lv>, +a: Fl.Atom) -> {Fa.Atom.flat(Fa.Env.push(Env.is(ls), Fa.Sym.atom{a}), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}) == a : Fl.Atom}:
  %env.app(ls, [Ps.Lv.term{a}]) : {Fa.Atom.flat(_, Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}) == a : Fl.Atom}
  Equal.trans(Fl.Atom, Fa.Atom.flat(Env.is(Ps.Lvs.append(ls, [Ps.Lv.term{a}])), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}), C.Atom.at(Ps.Lvs.append(ls, [Ps.Lv.term{a}]), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}), a,
    atom.is(Ps.Lvs.append(ls, [Ps.Lv.term{a}]), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}), last.lv(ls, a))

def ret.is(+ls: List<&2, Ps.Lv>, +o: Fa.Place, +c: Cd.Code, +e: {c == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, +bs: List<&2, Fl.Block>, +u: Nat, +a: Fl.Atom, +m: Nat) ->
  {Fa.Code.flat(c, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{a}), m, bs, u) == Fa.Flat{Fl.Code.ret{a}, bs, u} : Fa.Flat}:
  %Equal.sym(Cd.Code, c, Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}, e) : {Fa.Code.flat(_, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{a}), m, bs, u) == Fa.Flat{Fl.Code.ret{a}, bs, u} : Fa.Flat}
  Equal.cong(Fl.Atom, Fa.Flat, x => Fa.Flat{Fl.Code.ret{x}, bs, u}, Fa.Atom.flat(Fa.Env.push(Env.is(ls), Fa.Sym.atom{a}), Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}), a, last.at(ls, a))

# the block and the number after a function or a thunk
def hold.end(+c: Fl.Code, +f: Nt.Fn, +w: Fl.Way, +cf: Fl.Code, +bf: List<&2, Fl.Block>, +a: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +m: Nat, +k: Nat, g: {k == m : Nat}) ->
  {Fa.Flat{c, Con{Fl.Block{f, w, k, cf}, Fa.Blocks.rev(bf, bs)}, 1n+Nat.add(a, u)} == Fa.Flat{c, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, [Fl.Block{f, w, m, cf}]), bs), Nat.add(Nat.add(a, 1n), u)} : Fa.Flat}:
  +b = {Fl.Block{f, w, m, cf} : Fl.Block}
  +r = {Con{b, Fa.Blocks.rev(bf, bs)} : List<&2, Fl.Block>}
  %Equal.sym(Nat, k, m, g) : {Fa.Flat{c, Con{Fl.Block{f, w, _, cf}, Fa.Blocks.rev(bf, bs)}, 1n+Nat.add(a, u)} == Fa.Flat{c, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, [b]), bs), Nat.add(Nat.add(a, 1n), u)} : Fa.Flat}
  %Equal.sym(List<&2, Fl.Block>, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, [b]), bs), r, rev.app(bf, [b], bs)) : {Fa.Flat{c, r, 1n+Nat.add(a, u)} == Fa.Flat{c, _, Nat.add(Nat.add(a, 1n), u)} : Fa.Flat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, 1n), u), 1n+Nat.add(a, u), num.one(a, u)) : {Fa.Flat{c, r, 1n+Nat.add(a, u)} == Fa.Flat{c, r, _} : Fa.Flat}
  {==}

def clo.go(+d: Bool, +f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +e: {c2 == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, hf: Gives(f, o, Lvs.of(ls, as, False{}), 1n+Lvs.count(ls, as, 1n))) ->
  {Fa.Code.flat(Cd.Code.clo{d, f, as, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.clo{d, f, as, c2}, o, ls, n, bs, u) : Fa.Flat}:
  +ms = Ps.Atoms.lvs(ls, as)
  +ys = Lvs.of(ls, as, False{})
  +m = {1n+Lvs.count(ls, as, 1n) : Nat}
  +hs = C.Held.atoms(ms)
  +k = {1n+List.length(&2, Fl.Atom, hs) : Nat}
  +es = List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms, 1n)), [Fl.Atom.loc{0n}])
  +a = C.Sites.count(f, ys, m)
  +v = Nat.add(a, u)
  +cf = C.Code.plain(f, o, ys, m, u)
  +bf = St.Code.blocks(f, o, ys, m, u)
  +w = {Fl.Way.fun{d} : Fl.Way}
  +b = {Fl.Block{Fa.Place.fn(o, v), w, k, cf} : Fl.Block}
  +h = C.Hold.code(hs, Fl.Val.fun{Fa.Place.fn(o, v), Fl.Val.nil{}}, Fl.Op.fun{Fa.Place.fn(o, v), hs}, n)
  +g = {Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Fl.Atom, hs), Lvs.count(ls, as, 1n), count.is(ms, 1n)) : {k == m : Nat}}
  %Equal.sym(Fa.Caps, Fa.Caps.of(Fa.Atoms.flat(Env.is(ls), as), 1n, [Fl.Atom.loc{0n}]), Fa.Caps{hs, es}, caps.at(ls, as, 1n, [Fl.Atom.loc{0n}])) :
    {Fa.Flat.clo(_, o, d, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => x => n2 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x}), n2, bs2, u2)) == Out(Cd.Code.clo{d, f, as, c2}, o, ls, n, bs, u) : Fa.Flat}
  Equal.trans(Fa.Flat, Fa.Flat.clo(Fa.Caps{hs, es}, o, d, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => x => n2 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x}), n2, bs2, u2)),
    Fa.Flat{h, Con{b, Fa.Blocks.rev(bf, bs)}, 1n+v}, Out(Cd.Code.clo{d, f, as, c2}, o, ls, n, bs, u),
    clo.of(as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => x => n2 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x}), n2, bs2, u2), hs, es, o, d, n, cf, Fa.Blocks.rev(bf, bs), v,
      body.of(f, o, ms, 1n, [Fl.Atom.loc{0n}], [Ps.Lv.first(False{})], m, k, bs, u, first.is(False{}), g, hf), x => j => ret.is(ls, o, c2, e, Con{b, Fa.Blocks.rev(bf, bs)}, 1n+v, x, j)),
    (%Equal.sym(Nat, C.Sites.count(Cd.Code.clo{d, f, as, c2}, ls, n), Nat.add(a, 1n), sites.app(Ps.Code.sites(f, ys, m), [Ps.Site{w, f, Ps.Held.levels(ms, 1n), False{}, False{}}])) :
      {Fa.Flat{h, Con{b, Fa.Blocks.rev(bf, bs)}, 1n+v} == Fa.Flat{h, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, [Fl.Block{Fa.Place.fn(o, v), w, m, cf}]), bs), Nat.add(_, u)} : Fa.Flat};
      hold.end(h, Fa.Place.fn(o, v), w, cf, bf, a, bs, u, m, k, g)))

def clo.is(+d: Bool, +f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +e: {c2 == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, hf: Gives(f, o, Lvs.of(ls, as, False{}), 1n+Lvs.count(ls, as, 1n))) -> Gives(Cd.Code.clo{d, f, as, c2}, o, ls, n):
  bs => u => clo.go(d, f, as, c2, o, ls, n, bs, u, e, hf)

def nil.app(ls: List<&2, Ps.Lv>) -> {Ps.Lvs.append(ls, Nil{}) == ls : List<&2, Ps.Lv>}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, rest}:
      Equal.cong(List<&2, Ps.Lv>, List<&2, Ps.Lv>, xs => Con{l, xs}, Ps.Lvs.append(rest, Nil{}), rest, nil.app(rest))

def exp.go(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +e: {c2 == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, hf: Gives(f, o, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), Lvs.count(ls, as, 0n))) ->
  {Fa.Code.flat(Cd.Code.exp{f, as, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.exp{f, as, c2}, o, ls, n, bs, u) : Fa.Flat}:
  +ms = Ps.Atoms.lvs(ls, as)
  +ys = Ps.Held.levels(ms, 0n)
  +m = Lvs.count(ls, as, 0n)
  +hs = C.Held.atoms(ms)
  +k = List.length(&2, Fl.Atom, hs)
  +es = List.append(&2, Fl.Atom, Lvs.ats(Ps.Held.levels(ms, 0n)), Nil{})
  +a = C.Sites.count(f, ys, m)
  +v = Nat.add(a, u)
  +cf = C.Code.plain(f, o, ys, m, u)
  +bf = St.Code.blocks(f, o, ys, m, u)
  +w = {Fl.Way.exp{} : Fl.Way}
  +b = {Fl.Block{Fa.Place.fn(o, v), w, k, cf} : Fl.Block}
  +h = C.Hold.code(hs, Fl.Val.exp{Fa.Place.fn(o, v), Fl.Val.nil{}}, Fl.Op.exp{Fa.Place.fn(o, v), hs}, n)
  +g = {count.is(ms, 0n) : {k == m : Nat}}
  %Equal.sym(Fa.Caps, Fa.Caps.of(Fa.Atoms.flat(Env.is(ls), as), 0n, Nil{}), Fa.Caps{hs, es}, caps.at(ls, as, 0n, Nil{})) :
    {Fa.Flat.exp(_, o, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => x => n2 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x}), n2, bs2, u2)) == Out(Cd.Code.exp{f, as, c2}, o, ls, n, bs, u) : Fa.Flat}
  Equal.trans(Fa.Flat, Fa.Flat.exp(Fa.Caps{hs, es}, o, n, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => x => n2 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x}), n2, bs2, u2)),
    Fa.Flat{h, Con{b, Fa.Blocks.rev(bf, bs)}, 1n+v}, Out(Cd.Code.exp{f, as, c2}, o, ls, n, bs, u),
    exp.of(as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => x => n2 => Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.atom{x}), n2, bs2, u2), hs, es, o, n, cf, Fa.Blocks.rev(bf, bs), v,
      (%nil.app(ys) : {Fa.Code.flat(f, o, Fa.Env.of(es), k, bs, u) == Out(f, o, _, m, bs, u) : Fa.Flat};
        body.of(f, o, ms, 0n, Nil{}, Nil{}, m, k, bs, u, {==}, g, (%Equal.sym(List<&2, Ps.Lv>, Ps.Lvs.append(ys, Nil{}), ys, nil.app(ys)) : Gives(f, o, _, m); hf))), x => j => ret.is(ls, o, c2, e, Con{b, Fa.Blocks.rev(bf, bs)}, 1n+v, x, j)),
    (%Equal.sym(Nat, C.Sites.count(Cd.Code.exp{f, as, c2}, ls, n), Nat.add(a, 1n), sites.app(Ps.Code.sites(f, ys, m), [Ps.Site{w, f, ys, False{}, False{}}])) :
      {Fa.Flat{h, Con{b, Fa.Blocks.rev(bf, bs)}, 1n+v} == Fa.Flat{h, Fa.Blocks.rev(List.append(&2, Fl.Block, bf, [Fl.Block{Fa.Place.fn(o, v), w, m, cf}]), bs), Nat.add(_, u)} : Fa.Flat};
      hold.end(h, Fa.Place.fn(o, v), w, cf, bf, a, bs, u, m, k, g)))

def exp.is(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +e: {c2 == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, hf: Gives(f, o, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), Lvs.count(ls, as, 0n))) -> Gives(Cd.Code.exp{f, as, c2}, o, ls, n):
  bs => u => exp.go(f, as, c2, o, ls, n, bs, u, e, hf)
