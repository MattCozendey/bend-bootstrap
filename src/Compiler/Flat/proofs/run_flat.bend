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

# New values
# ----------

def env.one(+ls: List<&2, Ps.Lv>, +n: Nat) -> {Fa.Env.level(Env.is(ls), n) == Env.is(Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n))) : Fa.Env()}:
  env.terms(ls, 1n, n)

def tup.go(+q: Bk.Quan, +x: Cd.Atom, +y: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, hc: Gives(c2, o, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n)) ->
  {Fa.Code.flat(Cd.Code.tup{q, x, y, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.tup{q, x, y, c2}, o, ls, n, bs, u) : Fa.Flat}:
  +ys = Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n))
  +out = Out(Cd.Code.tup{q, x, y, c2}, o, ls, n, bs, u)
  %Equal.sym(Fa.Env(), Fa.Env.level(Env.is(ls), n), Env.is(ys), env.one(ls, n)) :
    {Fa.Flat.with(Fa.Code.flat(c2, o, _, 1n+n, bs, u), d => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(Env.is(ls), x), Fa.Atom.flat(Env.is(ls), y)}, d}) == out : Fa.Flat}
  %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), x), C.Atom.at(ls, x), atom.is(ls, x)) : {Fa.Flat.with(Fa.Code.flat(c2, o, Env.is(ys), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.tup{q, _, Fa.Atom.flat(Env.is(ls), y)}, d}) == out : Fa.Flat}
  %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), y), C.Atom.at(ls, y), atom.is(ls, y)) : {Fa.Flat.with(Fa.Code.flat(c2, o, Env.is(ys), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.tup{q, C.Atom.at(ls, x), _}, d}) == out : Fa.Flat}
  with.of(Fa.Code.flat(c2, o, Env.is(ys), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.tup{q, C.Atom.at(ls, x), C.Atom.at(ls, y)}, d}, C.Code.plain(c2, o, ys, 1n+n, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ys, 1n+n, u), bs), Nat.add(C.Sites.count(c2, ys, 1n+n), u), hc(bs, u))

def tup.is(+q: Bk.Quan, +x: Cd.Atom, +y: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, hc: Gives(c2, o, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n)) -> Gives(Cd.Code.tup{q, x, y, c2}, o, ls, n):
  bs => u => tup.go(q, x, y, c2, o, ls, n, bs, u, hc)

def pap.go(+k: List<&2, Word(8n)>, +q: Bool, +x: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, hc: Gives(c2, o, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n)) ->
  {Fa.Code.flat(Cd.Code.pap{k, q, x, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.pap{k, q, x, c2}, o, ls, n, bs, u) : Fa.Flat}:
  +ys = Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n))
  +out = Out(Cd.Code.pap{k, q, x, c2}, o, ls, n, bs, u)
  %Equal.sym(Fa.Env(), Fa.Env.level(Env.is(ls), n), Env.is(ys), env.one(ls, n)) :
    {Fa.Flat.with(Fa.Code.flat(c2, o, _, 1n+n, bs, u), d => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q), [Fa.Atom.flat(Env.is(ls), x)]}, d}) == out : Fa.Flat}
  %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), x), C.Atom.at(ls, x), atom.is(ls, x)) : {Fa.Flat.with(Fa.Code.flat(c2, o, Env.is(ys), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q), [_]}, d}) == out : Fa.Flat}
  with.of(Fa.Code.flat(c2, o, Env.is(ys), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q), [C.Atom.at(ls, x)]}, d}, C.Code.plain(c2, o, ys, 1n+n, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ys, 1n+n, u), bs), Nat.add(C.Sites.count(c2, ys, 1n+n), u), hc(bs, u))

def pap.is(+k: List<&2, Word(8n)>, +q: Bool, +x: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, hc: Gives(c2, o, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n)) -> Gives(Cd.Code.pap{k, q, x, c2}, o, ls, n):
  bs => u => pap.go(k, q, x, c2, o, ls, n, bs, u, hc)

def con.go(+x: Cd.Atom, +y: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, hc: Gives(c2, o, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, x), Ps.Atom.lv(ls, y)}]), 1n+n)) ->
  {Fa.Code.flat(Cd.Code.con{x, y, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.con{x, y, c2}, o, ls, n, bs, u) : Fa.Flat}:
  +a = Ps.Atom.lv(ls, x)
  +b = Ps.Atom.lv(ls, y)
  +ys = Ps.Lvs.append(ls, [Ps.Lv.con{n, a, b}])
  +out = Out(Cd.Code.con{x, y, c2}, o, ls, n, bs, u)
  %Equal.sym(Fa.Sym, Fa.Env.sym(Env.is(ls), x), Lv.sym(a), env.sym(ls, x)) :
    {Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.list{n, _, Fa.Env.sym(Env.is(ls), y)}), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.con{Fa.Sym.at(_), Fa.Sym.at(Fa.Env.sym(Env.is(ls), y))}, d}) == out : Fa.Flat}
  %Equal.sym(Fa.Sym, Fa.Env.sym(Env.is(ls), y), Lv.sym(b), env.sym(ls, y)) :
    {Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.list{n, Lv.sym(a), _}), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.con{Fa.Sym.at(Lv.sym(a)), Fa.Sym.at(_)}, d}) == out : Fa.Flat}
  %Equal.sym(Fl.Atom, Fa.Sym.at(Lv.sym(a)), Ps.Lv.at(a), sym.at(a)) :
    {Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.list{n, Lv.sym(a), Lv.sym(b)}), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.con{_, Fa.Sym.at(Lv.sym(b))}, d}) == out : Fa.Flat}
  %Equal.sym(Fl.Atom, Fa.Sym.at(Lv.sym(b)), Ps.Lv.at(b), sym.at(b)) :
    {Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.push(Env.is(ls), Fa.Sym.list{n, Lv.sym(a), Lv.sym(b)}), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.con{Ps.Lv.at(a), _}, d}) == out : Fa.Flat}
  %env.app(ls, [Ps.Lv.con{n, a, b}]) : {Fa.Flat.with(Fa.Code.flat(c2, o, _, 1n+n, bs, u), d => Fl.Code.op{Fl.Op.con{Ps.Lv.at(a), Ps.Lv.at(b)}, d}) == out : Fa.Flat}
  with.of(Fa.Code.flat(c2, o, Env.is(ys), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.con{Ps.Lv.at(a), Ps.Lv.at(b)}, d}, C.Code.plain(c2, o, ys, 1n+n, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ys, 1n+n, u), bs), Nat.add(C.Sites.count(c2, ys, 1n+n), u), hc(bs, u))

def con.is(+x: Cd.Atom, +y: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, hc: Gives(c2, o, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, x), Ps.Atom.lv(ls, y)}]), 1n+n)) -> Gives(Cd.Code.con{x, y, c2}, o, ls, n):
  bs => u => con.go(x, y, c2, o, ls, n, bs, u, hc)

def cut.is(+as: List<&2, Cd.Atom>, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, hc: Gives(c2, o, Ps.Atoms.lvs(ls, as), n)) -> Gives(Cd.Code.cut{as, c2}, o, ls, n):
  bs => u => (%Equal.sym(Fa.Env(), Fa.Env.cut(as, Env.is(ls), Ls.Levels.none(Fa.Sym)), Env.is(Ps.Atoms.lvs(ls, as)), env.cut(ls, as)) : {Fa.Code.flat(c2, o, _, n, bs, u) == Out(c2, o, Ps.Atoms.lvs(ls, as), n, bs, u) : Fa.Flat}; hc(bs, u))

# Two ways
# --------

# both the code r and the one after it
def or.of(+r: Fa.Flat, -next: List<&2, Fl.Block> -> Nat -> Fa.Flat, -f: Fl.Code -> Fl.Code -> Fl.Code, +ch: Fl.Code, +b1: List<&2, Fl.Block>, +u1: Nat, +cm: Fl.Code, +b2: List<&2, Fl.Block>, +u2: Nat, e: {r == Fa.Flat{ch, b1, u1} : Fa.Flat}, g: {next(b1, u1) == Fa.Flat{cm, b2, u2} : Fa.Flat}) ->
  {Fa.Flat.or(r, next, f) == Fa.Flat{Fa.Code.or(ch, cm, f), b2, u2} : Fa.Flat}:
  %Equal.sym(Fa.Flat, r, Fa.Flat{ch, b1, u1}, e) : {Fa.Flat.or(_, next, f) == Fa.Flat{Fa.Code.or(ch, cm, f), b2, u2} : Fa.Flat}
  %Equal.sym(Fa.Flat, next(b1, u1), Fa.Flat{cm, b2, u2}, g) : {Fa.Flat.or.of(_, ch, f) == Fa.Flat{Fa.Code.or(ch, cm, f), b2, u2} : Fa.Flat}
  {==}

# the blocks and the numbers of both ways: ss, bh and ts, bm
def both.end(-c: Fl.Code, +ss: List<&2, Ps.Site>, +bh: List<&2, Fl.Block>, +ts: List<&2, Ps.Site>, +bm: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +u: Nat) ->
  {Fa.Flat{c, Fa.Blocks.rev(bm, Fa.Blocks.rev(bh, bs)), Nat.add(List.length(&2, Ps.Site, ts), Nat.add(List.length(&2, Ps.Site, ss), u))} ==
    Fa.Flat{c, Fa.Blocks.rev(List.append(&2, Fl.Block, bh, bm), bs), Nat.add(List.length(&2, Ps.Site, List.append(&2, Ps.Site, ss, ts)), u)} : Fa.Flat}:
  +a = List.length(&2, Ps.Site, ss)
  +z = List.length(&2, Ps.Site, ts)
  +r = Fa.Blocks.rev(bm, Fa.Blocks.rev(bh, bs))
  %Equal.sym(List<&2, Fl.Block>, Fa.Blocks.rev(List.append(&2, Fl.Block, bh, bm), bs), r, rev.app(bh, bm, bs)) : {Fa.Flat{c, r, Nat.add(z, Nat.add(a, u))} == Fa.Flat{c, _, Nat.add(List.length(&2, Ps.Site, List.append(&2, Ps.Site, ss, ts)), u)} : Fa.Flat}
  %Equal.sym(Nat, List.length(&2, Ps.Site, List.append(&2, Ps.Site, ss, ts)), Nat.add(a, z), sites.app(ss, ts)) : {Fa.Flat{c, r, Nat.add(z, Nat.add(a, u))} == Fa.Flat{c, r, Nat.add(_, u)} : Fa.Flat}
  Equal.cong(Nat, Fa.Flat, w => Fa.Flat{c, r, w}, Nat.add(z, Nat.add(a, u)), Nat.add(Nat.add(a, z), u), Equal.sym(Nat, Nat.add(Nat.add(a, z), u), Nat.add(z, Nat.add(a, u)), num.two(a, z, u)))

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
    or.of(Fa.Code.flat(h, o, Env.is(hs), p, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), f, ch, b1, v, cm, b2, Nat.add(C.Sites.count(m, ls, n), v), hh(bs, u), hm(b1, v)),
    both.end(Fa.Code.or(ch, cm, f), Ps.Code.sites(h, hs, p), St.Code.blocks(h, o, hs, p, u), Ps.Code.sites(m, ls, n), St.Code.blocks(m, o, ls, n, v), bs, u))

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
      with.of(Fa.Code.flat(c2, o, Env.is(ys), m, bs, u), f(Fl.Atom.loc{i}), C.Code.plain(c2, o, ys, m, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ys, m, u), bs), Nat.add(C.Sites.count(c2, ys, m), u), hc(i, e, bs, u))
    case Fl.Atom.imm{_}:
      {==}

def split.go(+q: Bool, +a: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, hc: @+i: Nat -> @e: {C.Atom.at(ls, a) == Fl.Atom.loc{i} : Fl.Atom} -> Gives(c2, o, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n)) ->
  {Fa.Code.flat(Cd.Code.split{q, a, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.split{q, a, c2}, o, ls, n, bs, u) : Fa.Flat}:
  +x = C.Atom.at(ls, a)
  +ys = Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n))
  %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x, atom.is(ls, a)) :
    {Fa.Flat.apart(_, bs, u, z => Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.levels(2n, n, Env.is(ls)), 2n+n, bs, u), d => Fa.Split.code(q, _, n, d))) == Out(Cd.Code.split{q, a, c2}, o, ls, n, bs, u) : Fa.Flat}
  %Equal.sym(Fa.Env(), Fa.Env.levels(2n, n, Env.is(ls)), Env.is(ys), env.terms(ls, 2n, n)) :
    {Fa.Flat.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(c2, o, _, 2n+n, bs, u), d => Fa.Split.code(q, x, n, d))) == Out(Cd.Code.split{q, a, c2}, o, ls, n, bs, u) : Fa.Flat}
  apart.of(x, y => d => Fa.Split.code(q, y, n, d), c2, o, ys, 2n+n, bs, u, x, {==}, hc)

def split.is(+q: Bool, +a: Cd.Atom, +c2: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +h: F.Fit(Cd.Code.split{q, a, c2}, kd, ls, g), hc: @h: F.Fit(c2, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), g) -> Gives(c2, o, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n)) ->
  Gives(Cd.Code.split{q, a, c2}, o, ls, n):
  bs => u => split.go(q, a, c2, o, ls, n, bs, u, i => e => hc(F.split.fit(q, a, c2, kd, ls, n, i, g, e, h)))

def unpair.go(+a: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, hc: @+i: Nat -> @e: {C.Atom.at(ls, a) == Fl.Atom.loc{i} : Fl.Atom} -> Gives(c2, o, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n)) ->
  {Fa.Code.flat(Cd.Code.unpair{a, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.unpair{a, c2}, o, ls, n, bs, u) : Fa.Flat}:
  +x = C.Atom.at(ls, a)
  +ys = Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n))
  %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x, atom.is(ls, a)) :
    {Fa.Flat.apart(_, bs, u, z => Fa.Flat.with(Fa.Code.flat(c2, o, Fa.Env.levels(3n, n, Env.is(ls)), 3n+n, bs, u), d => Fl.Code.unpair{_, d})) == Out(Cd.Code.unpair{a, c2}, o, ls, n, bs, u) : Fa.Flat}
  %Equal.sym(Fa.Env(), Fa.Env.levels(3n, n, Env.is(ls)), Env.is(ys), env.terms(ls, 3n, n)) :
    {Fa.Flat.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(c2, o, _, 3n+n, bs, u), d => Fl.Code.unpair{x, d})) == Out(Cd.Code.unpair{a, c2}, o, ls, n, bs, u) : Fa.Flat}
  apart.of(x, y => d => Fl.Code.unpair{y, d}, c2, o, ys, 3n+n, bs, u, x, {==}, hc)

def unpair.is(+a: Cd.Atom, +c2: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +h: F.Fit(Cd.Code.unpair{a, c2}, kd, ls, g), hc: @h: F.Fit(c2, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), g) -> Gives(c2, o, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n)) ->
  Gives(Cd.Code.unpair{a, c2}, o, ls, n):
  bs => u => unpair.go(a, c2, o, ls, n, bs, u, i => e => hc(F.unpair.fit(a, c2, kd, ls, n, i, g, e, h)))

# ok: the test that x, which is l, must pass
def test.if(b: Bool, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, -ok: Bool, -ok2: Bool, +e: {ok == b : Bool}, g: {ok2 == ok : Bool}, hc: @e: {ok == True{} : Bool} -> Gives(c2, o, ls, n)) ->
  {Fa.Flat.if(b, z => Fa.Code.flat(c2, o, Env.is(ls), n, bs, u), z => Fa.Flat.stuck(bs, u)) ==
    Fa.Flat{C.Code.if(b, z => C.Code.plain(c2, o, ls, n, u), z => Fl.Code.stuck{}), Fa.Blocks.rev(St.Blocks.if(b, z => St.Code.blocks(c2, o, ls, n, u), z => Nil{}), bs), Nat.add(List.length(&2, Ps.Site, Ps.Sites.if(ok2, z => Ps.Code.sites(c2, ls, n), z => Nil{})), u)} : Fa.Flat}:
  match b:
    case True{}:
      %Equal.sym(Bool, ok2, True{}, Equal.trans(Bool, ok2, ok, True{}, g, e)) :
        {Fa.Code.flat(c2, o, Env.is(ls), n, bs, u) == Fa.Flat{C.Code.plain(c2, o, ls, n, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ls, n, u), bs), Nat.add(List.length(&2, Ps.Site, Ps.Sites.if(_, z => Ps.Code.sites(c2, ls, n), z => Nil{})), u)} : Fa.Flat}
      hc(e, bs, u)
    case False{}:
      %Equal.sym(Bool, ok2, False{}, Equal.trans(Bool, ok2, ok, False{}, g, e)) :
        {Fa.Flat.stuck(bs, u) == Fa.Flat{Fl.Code.stuck{}, bs, Nat.add(List.length(&2, Ps.Site, Ps.Sites.if(_, z => Ps.Code.sites(c2, ls, n), z => Nil{})), u)} : Fa.Flat}
      {==}

def test.of(x: Fl.Atom, -f: Fl.Atom -> Fl.Code -> Fl.Code, ok: Fl.Val -> Bool, -ok2: Fl.Val -> Bool, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, -l: Fl.Atom, +e: {l == x : Fl.Atom}, g: @+v: Fl.Val -> {ok2(v) == ok(v) : Bool},
  h1: @+i: Nat -> @e: {l == Fl.Atom.loc{i} : Fl.Atom} -> Gives(c2, o, ls, n), h2: @+v: Fl.Val -> @e: {l == Fl.Atom.imm{v} : Fl.Atom} -> @k: {ok(v) == True{} : Bool} -> Gives(c2, o, ls, n)) ->
  {Fa.Flat.test(x, ok, bs, u, z => Fa.Code.flat(c2, o, Env.is(ls), n, bs, u), f(x)) ==
    Fa.Flat{C.Test.code(x, ok, z => C.Code.plain(c2, o, ls, n, u), f(x)), Fa.Blocks.rev(St.Test.blocks(x, ok, z => St.Code.blocks(c2, o, ls, n, u)), bs), Nat.add(List.length(&2, Ps.Site, Ps.Test.sites(x, ok2, z => Ps.Code.sites(c2, ls, n))), u)} : Fa.Flat}:
  match x:
    case Fl.Atom.loc{+i}:
      with.of(Fa.Code.flat(c2, o, Env.is(ls), n, bs, u), f(Fl.Atom.loc{i}), C.Code.plain(c2, o, ls, n, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ls, n, u), bs), Nat.add(C.Sites.count(c2, ls, n), u), h1(i, e, bs, u))
    case Fl.Atom.imm{+v}:
      test.if(ok(v), c2, o, ls, n, bs, u, ok(v), ok2(v), {==}, g(v), h2(v, e))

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

def data.go(+a: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, h1: @+i: Nat -> @e: {C.Atom.at(ls, a) == Fl.Atom.loc{i} : Fl.Atom} -> Gives(c2, o, ls, n),
  h2: @+v: Fl.Val -> @e: {C.Atom.at(ls, a) == Fl.Atom.imm{v} : Fl.Atom} -> @k: {Fl.Val.is_data(v) == True{} : Bool} -> Gives(c2, o, ls, n)) -> {Fa.Code.flat(Cd.Code.data{a, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.data{a, c2}, o, ls, n, bs, u) : Fa.Flat}:
  +x = C.Atom.at(ls, a)
  %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x, atom.is(ls, a)) :
    {Fa.Flat.test(_, v => Fl.Val.is_data(v), bs, u, z => Fa.Code.flat(c2, o, Env.is(ls), n, bs, u), d => Fl.Code.data{_, d}) == Out(Cd.Code.data{a, c2}, o, ls, n, bs, u) : Fa.Flat}
  test.of(x, y => d => Fl.Code.data{y, d}, v => Fl.Val.is_data(v), v => Fl.Val.is_data(v), c2, o, ls, n, bs, u, x, {==}, v => {==}, h1, h2)

def data.is(+a: Cd.Atom, +c2: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +h: F.Fit(Cd.Code.data{a, c2}, kd, ls, g), h1: @h: F.Fit(c2, kd, ls, g) -> Gives(c2, o, ls, n), h2: @h: F.Fit(c2, kd, ls, g) -> Gives(c2, o, ls, n)) -> Gives(Cd.Code.data{a, c2}, o, ls, n):
  bs => u => data.go(a, c2, o, ls, n, bs, u, i => e => h1(F.data.loc(a, c2, kd, ls, i, g, e, h)), v => e => k => h2(F.data.imm(a, c2, kd, ls, v, g, e, k, h)))

def rfl.go(+a: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, h1: @+i: Nat -> @e: {C.Atom.at(ls, a) == Fl.Atom.loc{i} : Fl.Atom} -> Gives(c2, o, ls, n),
  h2: @+v: Fl.Val -> @e: {C.Atom.at(ls, a) == Fl.Atom.imm{v} : Fl.Atom} -> @k: {Fa.Val.is_rfl(v) == True{} : Bool} -> Gives(c2, o, ls, n)) -> {Fa.Code.flat(Cd.Code.rfl{a, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.rfl{a, c2}, o, ls, n, bs, u) : Fa.Flat}:
  +x = C.Atom.at(ls, a)
  %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x, atom.is(ls, a)) :
    {Fa.Flat.test(_, v => Fa.Val.is_rfl(v), bs, u, z => Fa.Code.flat(c2, o, Env.is(ls), n, bs, u), d => Fl.Code.rfl{_, d}) == Out(Cd.Code.rfl{a, c2}, o, ls, n, bs, u) : Fa.Flat}
  test.of(x, y => d => Fl.Code.rfl{y, d}, v => Fa.Val.is_rfl(v), v => Ps.Val.is_rfl(v), c2, o, ls, n, bs, u, x, {==}, v => rfl.same(v), h1, h2)

def rfl.is(+a: Cd.Atom, +c2: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +h: F.Fit(Cd.Code.rfl{a, c2}, kd, ls, g), h1: @h: F.Fit(c2, kd, ls, g) -> Gives(c2, o, ls, n), h2: @h: F.Fit(c2, kd, ls, g) -> Gives(c2, o, ls, n)) -> Gives(Cd.Code.rfl{a, c2}, o, ls, n):
  bs => u => rfl.go(a, c2, o, ls, n, bs, u, i => e => h1(F.rfl.loc(a, c2, kd, ls, i, g, e, h)), v => e => k => h2(F.rfl.imm(a, c2, kd, ls, v, g, e, k, h)))

# the number of values after Code.open
def Open.count(l: Ps.Lv, +n: Nat) -> Nat:
  match l:
    case Ps.Lv.con{_, _, _}:
      n
    case _:
      2n+n

def open.at(l: Ps.Lv, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, hc: Gives(c2, o, Ps.Lvs.append(ls, F.Open.levels(l, n)), Open.count(l, n))) ->
  {Fa.Flat.open(Lv.sym(l), n, x => y => m => Fa.Code.flat(c2, o, Fa.Env.push(Fa.Env.push(Env.is(ls), x), y), m, bs, u)) ==
    Fa.Flat{C.Open.code(l, n, es => m => C.Code.plain(c2, o, Ps.Lvs.append(ls, es), m, u)), Fa.Blocks.rev(St.Open.blocks(l, n, es => m => St.Code.blocks(c2, o, Ps.Lvs.append(ls, es), m, u)), bs),
      Nat.add(List.length(&2, Ps.Site, Ps.Open.sites(l, n, es => m => Ps.Code.sites(c2, Ps.Lvs.append(ls, es), m))), u)} : Fa.Flat}:
  match l:
    case Ps.Lv.con{+i, +x, +y}:
      %env.app(ls, [x, y]) : {Fa.Code.flat(c2, o, _, n, bs, u) == Out(c2, o, Ps.Lvs.append(ls, [x, y]), n, bs, u) : Fa.Flat}
      hc(bs, u)
    case Ps.Lv.list{+a, +j}:
      +es = {[Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(j)}] : List<&2, Ps.Lv>}
      +ys = Ps.Lvs.append(ls, es)
      %env.app(ls, es) : {Fa.Flat.with(Fa.Code.flat(c2, o, _, 2n+n, bs, u), d => Fl.Code.open{a, d}) == Fa.Flat{Fa.Code.with(C.Code.plain(c2, o, ys, 2n+n, u), d => Fl.Code.open{a, d}), Fa.Blocks.rev(St.Code.blocks(c2, o, ys, 2n+n, u), bs), Nat.add(C.Sites.count(c2, ys, 2n+n), u)} : Fa.Flat}
      with.of(Fa.Code.flat(c2, o, Env.is(ys), 2n+n, bs, u), d => Fl.Code.open{a, d}, C.Code.plain(c2, o, ys, 2n+n, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ys, 2n+n, u), bs), Nat.add(C.Sites.count(c2, ys, 2n+n), u), hc(bs, u))
    case Ps.Lv.term{+a}:
      +es = {[Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, 0n}] : List<&2, Ps.Lv>}
      +ys = Ps.Lvs.append(ls, es)
      %env.app(ls, es) : {Fa.Flat.with(Fa.Code.flat(c2, o, _, 2n+n, bs, u), d => Fl.Code.open{a, d}) == Fa.Flat{Fa.Code.with(C.Code.plain(c2, o, ys, 2n+n, u), d => Fl.Code.open{a, d}), Fa.Blocks.rev(St.Code.blocks(c2, o, ys, 2n+n, u), bs), Nat.add(C.Sites.count(c2, ys, 2n+n), u)} : Fa.Flat}
      with.of(Fa.Code.flat(c2, o, Env.is(ys), 2n+n, bs, u), d => Fl.Code.open{a, d}, C.Code.plain(c2, o, ys, 2n+n, u), Fa.Blocks.rev(St.Code.blocks(c2, o, ys, 2n+n, u), bs), Nat.add(C.Sites.count(c2, ys, 2n+n), u), hc(bs, u))

def open.go(+a: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, hc: Gives(c2, o, Ps.Lvs.append(ls, F.Open.levels(Ps.Atom.lv(ls, a), n)), Open.count(Ps.Atom.lv(ls, a), n))) ->
  {Fa.Code.flat(Cd.Code.open{a, c2}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.open{a, c2}, o, ls, n, bs, u) : Fa.Flat}:
  %Equal.sym(Fa.Sym, Fa.Env.sym(Env.is(ls), a), Lv.sym(Ps.Atom.lv(ls, a)), env.sym(ls, a)) :
    {Fa.Flat.open(_, n, x => y => m => Fa.Code.flat(c2, o, Fa.Env.push(Fa.Env.push(Env.is(ls), x), y), m, bs, u)) == Out(Cd.Code.open{a, c2}, o, ls, n, bs, u) : Fa.Flat}
  open.at(Ps.Atom.lv(ls, a), c2, o, ls, n, bs, u, hc)

def open.is(+a: Cd.Atom, +c2: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, hc: Gives(c2, o, Ps.Lvs.append(ls, F.Open.levels(Ps.Atom.lv(ls, a), n)), Open.count(Ps.Atom.lv(ls, a), n))) -> Gives(Cd.Code.open{a, c2}, o, ls, n):
  bs => u => open.go(a, c2, o, ls, n, bs, u, hc)

def p2.a(-A: Data, -B: Data, p: K.P2(A, B)) -> A:
  (a, _) = p
  a

def p2.b(-A: Data, -B: Data, p: K.P2(A, B)) -> B:
  (_, b) = p
  b

# hs: the levels ls after the test, which Flat has in the same way
def more.at(l: Ps.Lv, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +hs: List<&2, Ps.Lv>, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, gd: F.Good(l), f: F.More.of(l, F.Fit(h, kd, hs, g), F.Fit(m, kd, ls, g)),
  hh: @h0: F.Fit(h, kd, hs, g) -> Gives(h, o, hs, n), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, n)) ->
  {Fa.Flat.more(Lv.sym(l), z => Fa.Code.flat(h, o, Env.is(hs), n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u),
      z => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(hs), n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Lv.sym(l)), ch, cm})) ==
    Fa.Flat{C.More.code(l, z => C.Code.plain(h, o, hs, n, u), z => C.Code.plain(m, o, ls, n, C.More.next(l, C.Sites.count(h, hs, n), u))),
      Fa.Blocks.rev(St.More.blocks(l, z => St.Code.blocks(h, o, hs, n, u), z => St.Code.blocks(m, o, ls, n, C.More.next(l, C.Sites.count(h, hs, n), u))), bs),
      Nat.add(List.length(&2, Ps.Site, Ps.More.sites(l, z => Ps.Code.sites(h, hs, n), z => Ps.Code.sites(m, ls, n))), u)} : Fa.Flat}:
  match l:
    case Ps.Lv.con{_, _, _}:
      hh(f, bs, u)
    case Ps.Lv.list{Fl.Atom.imm{+v}, +j}:
      (e, _) = gd
      %Equal.sym(Fl.Val, v, Fl.Val.nil{}, e) : {Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{_}}, z => Fa.Code.flat(h, o, Env.is(hs), n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(hs), n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.imm{_}, ch, cm})) == Out(m, o, ls, n, bs, u) : Fa.Flat}
      hm(f, bs, u)
    case Ps.Lv.list{Fl.Atom.loc{+i}, +j}:
      (f1, f2) = f
      both.of(h, m, o, hs, n, ls, n, bs, u, ch => cm => Fl.Code.more{Fl.Atom.loc{i}, ch, cm}, hh(f1), hm(f2))
    case Ps.Lv.term{+a}:
      Empty.absurd({Fa.Flat.more(Fa.Sym.atom{a}, z => Fa.Code.flat(h, o, Env.is(hs), n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u),
          z => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(hs), n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), ch => cm => Fl.Code.more{a, ch, cm})) ==
        Fa.Flat{C.More.code(Ps.Lv.term{a}, z => C.Code.plain(h, o, hs, n, u), z => C.Code.plain(m, o, ls, n, C.More.next(Ps.Lv.term{a}, C.Sites.count(h, hs, n), u))),
          Fa.Blocks.rev(St.More.blocks(Ps.Lv.term{a}, z => St.Code.blocks(h, o, hs, n, u), z => St.Code.blocks(m, o, ls, n, C.More.next(Ps.Lv.term{a}, C.Sites.count(h, hs, n), u))), bs),
          Nat.add(List.length(&2, Ps.Site, Ps.More.sites(Ps.Lv.term{a}, z => Ps.Code.sites(h, hs, n), z => Ps.Code.sites(m, ls, n))), u)} : Fa.Flat}, f)

def fit.sized(-c: Cd.Code, -kd: List<&2, Cd.Def>, -ls: List<&2, Ps.Lv>, -g: Bool, h: F.Fit(c, kd, ls, g)) -> F.Sized(ls):
  (a, _) = h
  a

def more.go(+a: Cd.Atom, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +f: F.Fit(Cd.Code.more{a, h, m}, kd, ls, g),
  hh: @h0: F.Fit(h, kd, Ps.Atom.fill(ls, a), g) -> Gives(h, o, Ps.Atom.fill(ls, a), n), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, n)) -> {Fa.Code.flat(Cd.Code.more{a, h, m}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.more{a, h, m}, o, ls, n, bs, u) : Fa.Flat}:
  +l = Ps.Atom.lv(ls, a)
  +hs = Ps.Atom.fill(ls, a)
  %Equal.sym(Fa.Sym, Fa.Env.sym(Env.is(ls), a), Lv.sym(l), env.sym(ls, a)) :
    {Fa.Flat.more(_, z => Fa.Code.flat(h, o, Env.is(ls), n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(ls), n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(_), ch, cm})) == Out(Cd.Code.more{a, h, m}, o, ls, n, bs, u) : Fa.Flat}
  %env.fill(ls, a) :
    {Fa.Flat.more(Lv.sym(l), z => Fa.Code.flat(h, o, _, n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, _, n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Lv.sym(l)), ch, cm})) == Out(Cd.Code.more{a, h, m}, o, ls, n, bs, u) : Fa.Flat}
  more.at(l, h, m, kd, g, o, hs, ls, n, bs, u, F.lv.good(a, ls, fit.sized(Cd.Code.more{a, h, m}, kd, ls, g, f)), F.test.fit(a, h, m, kd, ls, g, f), hh, hm)

def more.is(+a: Cd.Atom, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +f: F.Fit(Cd.Code.more{a, h, m}, kd, ls, g),
  hh: @h0: F.Fit(h, kd, Ps.Atom.fill(ls, a), g) -> Gives(h, o, Ps.Atom.fill(ls, a), n), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, n)) -> Gives(Cd.Code.more{a, h, m}, o, ls, n):
  bs => u => more.go(a, h, m, kd, g, o, ls, n, bs, u, f, hh, hm)

# hit: the constant is the label of the test
def mat.if(hit: Bool, +h: Cd.Code, +m: Cd.Code, -kd: List<&2, Cd.Def>, -g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, f: K.Data.if(hit, F.Fit(h, kd, ls, g), F.Fit(m, kd, ls, g)),
  hh: @h0: F.Fit(h, kd, ls, g) -> Gives(h, o, ls, n), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, n)) ->
  {Fa.Flat.if(hit, z => Fa.Code.flat(h, o, Env.is(ls), n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u)) ==
    Fa.Flat{C.Code.if(hit, z => C.Code.plain(h, o, ls, n, u), z => C.Code.plain(m, o, ls, n, u)), Fa.Blocks.rev(St.Blocks.if(hit, z => St.Code.blocks(h, o, ls, n, u), z => St.Code.blocks(m, o, ls, n, u)), bs),
      Nat.add(List.length(&2, Ps.Site, Ps.Sites.if(hit, z => Ps.Code.sites(h, ls, n), z => Ps.Code.sites(m, ls, n))), u)} : Fa.Flat}:
  match hit:
    case True{}:
      hh(f, bs, u)
    case False{}:
      hm(f, bs, u)

def Mat.out(x: Fl.Atom, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, bs: List<&2, Fl.Block>, +u: Nat) -> Fa.Flat:
  +y = x
  Fa.Flat{C.Mat.code(y, k, z => C.Code.plain(h, o, ls, n, u), z => C.Code.plain(m, o, ls, n, C.Mat.next(y, C.Sites.count(h, ls, n), u))),
    Fa.Blocks.rev(St.Mat.blocks(y, k, z => St.Code.blocks(h, o, ls, n, u), z => St.Code.blocks(m, o, ls, n, C.Mat.next(y, C.Sites.count(h, ls, n), u))), bs),
    Nat.add(List.length(&2, Ps.Site, Ps.Mat.sites(y, k, z => Ps.Code.sites(h, ls, n), z => Ps.Code.sites(m, ls, n))), u)}

def mat.at(x: Fl.Atom, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +e: {C.Atom.at(ls, a) == x : Fl.Atom}, +f: F.Fit(Cd.Code.mat{a, k, h, m}, kd, ls, g),
  hh: @h0: F.Fit(h, kd, ls, g) -> Gives(h, o, ls, n), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, n)) ->
  {Fa.Flat.mat(x, k, bs, u, z => Fa.Code.flat(h, o, Env.is(ls), n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u),
      z => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(ls), n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), ch => cm => Fl.Code.mat{x, k, ch, cm})) == Mat.out(x, k, h, m, o, ls, n, bs, u) : Fa.Flat}:
  match x:
    case Fl.Atom.loc{+i}:
      +p = {F.mat.loc(a, k, h, m, kd, ls, i, g, e, f) : K.P2(F.Fit(h, kd, ls, g), F.Fit(m, kd, ls, g))}
      both.of(h, m, o, ls, n, ls, n, bs, u, ch => cm => Fl.Code.mat{Fl.Atom.loc{i}, k, ch, cm}, hh(p2.a(F.Fit(h, kd, ls, g), F.Fit(m, kd, ls, g), p)), hm(p2.b(F.Fit(h, kd, ls, g), F.Fit(m, kd, ls, g), p)))
    case Fl.Atom.imm{Fl.Val.lab{+j}}:
      mat.if(Sd.Name.is_eq(j, k), h, m, kd, g, o, ls, n, bs, u, F.mat.lab(a, k, h, m, kd, ls, j, g, e, f), hh, hm)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      {==}
    case Fl.Atom.imm{Fl.Val.opq{}}:
      {==}
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      {==}
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      {==}
    case Fl.Atom.imm{Fl.Val.nil{}}:
      {==}
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      {==}

def mat.go(+a: Cd.Atom, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +f: F.Fit(Cd.Code.mat{a, k, h, m}, kd, ls, g),
  hh: @h0: F.Fit(h, kd, ls, g) -> Gives(h, o, ls, n), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, n)) -> {Fa.Code.flat(Cd.Code.mat{a, k, h, m}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.mat{a, k, h, m}, o, ls, n, bs, u) : Fa.Flat}:
  +x = C.Atom.at(ls, a)
  %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x, atom.is(ls, a)) :
    {Fa.Flat.mat(_, k, bs, u, z => Fa.Code.flat(h, o, Env.is(ls), n, bs, u), z => Fa.Code.flat(m, o, Env.is(ls), n, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(ls), n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), n, bs2, u2), ch => cm => Fl.Code.mat{_, k, ch, cm})) == Out(Cd.Code.mat{a, k, h, m}, o, ls, n, bs, u) : Fa.Flat}
  mat.at(x, a, k, h, m, kd, g, o, ls, n, bs, u, {==}, f, hh, hm)

def mat.is(+a: Cd.Atom, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +f: F.Fit(Cd.Code.mat{a, k, h, m}, kd, ls, g),
  hh: @h0: F.Fit(h, kd, ls, g) -> Gives(h, o, ls, n), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, n)) -> Gives(Cd.Code.mat{a, k, h, m}, o, ls, n):
  bs => u => mat.go(a, k, h, m, kd, g, o, ls, n, bs, u, f, hh, hm)

# x, which a is, is taken apart; hs: the levels with the fields, after p values
def case.at(x: Fl.Atom, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +o: Fa.Place, +hs: List<&2, Ps.Lv>, +p: Nat, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, -l: Fl.Atom, +e: {l == x : Fl.Atom},
  hh: @+i: Nat -> @e: {l == Fl.Atom.loc{i} : Fl.Atom} -> Gives(h, o, hs, p), hm: @+i: Nat -> @e: {l == Fl.Atom.loc{i} : Fl.Atom} -> Gives(m, o, ls, 1n+n)) ->
  {Fa.Flat.apart(x, bs, u, z => Fa.Flat.or(Fa.Code.flat(h, o, Env.is(hs), p, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), 1n+n, bs2, u2), ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}})) ==
    Fa.Flat{C.Apart.code(x, z => Fa.Code.or(C.Code.plain(h, o, hs, p, u), C.Code.plain(m, o, ls, 1n+n, Nat.add(C.Sites.count(h, hs, p), u)), ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}})),
      Fa.Blocks.rev(St.Apart.blocks(x, z => St.Blocks.app(St.Code.blocks(h, o, hs, p, u), St.Code.blocks(m, o, ls, 1n+n, Nat.add(C.Sites.count(h, hs, p), u)))), bs),
      Nat.add(List.length(&2, Ps.Site, Ps.Apart.sites(x, z => List.append(&2, Ps.Site, Ps.Code.sites(h, hs, p), Ps.Code.sites(m, ls, 1n+n)))), u)} : Fa.Flat}:
  match x:
    case Fl.Atom.loc{+i}:
      both.of(h, m, o, hs, p, ls, 1n+n, bs, u, ch => cm => Fl.Code.norm{Fl.Atom.loc{i}, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}}, hh(i, e), hm(i, e))
    case Fl.Atom.imm{_}:
      {==}

def case.go(+a: Cd.Atom, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +f: F.Fit(Cd.Code.case{a, k, r, h, m}, kd, ls, g),
  hh: @h0: F.Fit(h, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), g) -> Gives(h, o, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), Nat.add(r, 1n+n)), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, 1n+n)) ->
  {Fa.Code.flat(Cd.Code.case{a, k, r, h, m}, o, Env.is(ls), n, bs, u) == Out(Cd.Code.case{a, k, r, h, m}, o, ls, n, bs, u) : Fa.Flat}:
  +x = C.Atom.at(ls, a)
  +hs = Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n))
  +p = Nat.add(r, 1n+n)
  %Equal.sym(Fl.Atom, Fa.Atom.flat(Env.is(ls), a), x, atom.is(ls, a)) :
    {Fa.Flat.apart(_, bs, u, z => Fa.Flat.or(Fa.Code.flat(h, o, Fa.Env.levels(r, 1n+n, Env.is(ls)), p, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), 1n+n, bs2, u2),
        ch => cm => Fl.Code.norm{_, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}})) == Out(Cd.Code.case{a, k, r, h, m}, o, ls, n, bs, u) : Fa.Flat}
  %Equal.sym(Fa.Env(), Fa.Env.levels(r, 1n+n, Env.is(ls)), Env.is(hs), env.terms(ls, r, 1n+n)) :
    {Fa.Flat.apart(x, bs, u, z => Fa.Flat.or(Fa.Code.flat(h, o, _, p, bs, u), bs2 => u2 => Fa.Code.flat(m, o, Env.is(ls), 1n+n, bs2, u2),
        ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}})) == Out(Cd.Code.case{a, k, r, h, m}, o, ls, n, bs, u) : Fa.Flat}
  case.at(x, k, r, h, m, o, hs, p, ls, n, bs, u, x, {==}, i => e => hh(p2.a(F.Fit(h, kd, hs, g), F.Fit(m, kd, ls, g), F.case.fit(a, k, r, h, m, kd, ls, 1n+n, i, g, e, f))),
    i => e => hm(p2.b(F.Fit(h, kd, hs, g), F.Fit(m, kd, ls, g), F.case.fit(a, k, r, h, m, kd, ls, 1n+n, i, g, e, f))))

def case.is(+a: Cd.Atom, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +f: F.Fit(Cd.Code.case{a, k, r, h, m}, kd, ls, g),
  hh: @h0: F.Fit(h, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), g) -> Gives(h, o, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), Nat.add(r, 1n+n)), hm: @h0: F.Fit(m, kd, ls, g) -> Gives(m, o, ls, 1n+n)) -> Gives(Cd.Code.case{a, k, r, h, m}, o, ls, n):
  bs => u => case.go(a, k, r, h, m, kd, g, o, ls, n, bs, u, f, hh, hm)

# Codes without parts
# -------------------

# an instruction with one atom, two atoms, or a list of them
def one.is(-f: Fl.Atom -> Fl.Code, +ls: List<&2, Ps.Lv>, +a: Cd.Atom, -bs: List<&2, Fl.Block>, -u: Nat) -> {Fa.Flat{f(Fa.Atom.flat(Env.is(ls), a)), bs, u} == Fa.Flat{f(C.Atom.at(ls, a)), bs, u} : Fa.Flat}:
  Equal.cong(Fl.Atom, Fa.Flat, x => Fa.Flat{f(x), bs, u}, Fa.Atom.flat(Env.is(ls), a), C.Atom.at(ls, a), atom.is(ls, a))

def two.is(-f: Fl.Atom -> Fl.Atom -> Fl.Code, +ls: List<&2, Ps.Lv>, +a: Cd.Atom, +b: Cd.Atom, -bs: List<&2, Fl.Block>, -u: Nat) ->
  {Fa.Flat{f(Fa.Atom.flat(Env.is(ls), a), Fa.Atom.flat(Env.is(ls), b)), bs, u} == Fa.Flat{f(C.Atom.at(ls, a), C.Atom.at(ls, b)), bs, u} : Fa.Flat}:
  Equal.trans(Fa.Flat, Fa.Flat{f(Fa.Atom.flat(Env.is(ls), a), Fa.Atom.flat(Env.is(ls), b)), bs, u}, Fa.Flat{f(C.Atom.at(ls, a), Fa.Atom.flat(Env.is(ls), b)), bs, u}, Fa.Flat{f(C.Atom.at(ls, a), C.Atom.at(ls, b)), bs, u},
    one.is(x => f(x, Fa.Atom.flat(Env.is(ls), b)), ls, a, bs, u), one.is(y => f(C.Atom.at(ls, a), y), ls, b, bs, u))

def all.is(-f: List<&2, Fl.Atom> -> Fl.Code, +ls: List<&2, Ps.Lv>, +as: List<&2, Cd.Atom>, -bs: List<&2, Fl.Block>, -u: Nat) -> {Fa.Flat{f(Fa.Atoms.flat(Env.is(ls), as)), bs, u} == Fa.Flat{f(C.Atoms.at(ls, as)), bs, u} : Fa.Flat}:
  Equal.cong(List<&2, Fl.Atom>, Fa.Flat, xs => Fa.Flat{f(xs), bs, u}, Fa.Atoms.flat(Env.is(ls), as), C.Atoms.at(ls, as), atoms.is(ls, as))

# LEMMA: a code that fits its levels
# ----------------------------------

def p3.b(-A: Data, -B: Data, -C: Data, p: K.P3(A, B, C)) -> B:
  (_, (b, _)) = p
  b

def p3.c(-A: Data, -B: Data, -C: Data, p: K.P3(A, B, C)) -> C:
  (_, (_, c)) = p
  c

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
    case Cd.Code.lit{+v}:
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
      bs => u => all.is(+xs => Fa.Call.code(Fa.Atoms.fit(Fa.Place.args(o, k), xs), k, xs, n), ls, as, bs, u)
    case Cd.Code.jump{+k}:
      bs => u => {==}
    case Cd.Code.stuck{}:
      bs => u => {==}
    case Cd.Code.push{+f, +as, +c2}:
      +w = Ps.Code.gives(c2)
      +ys = Lvs.of(ls, as, w)
      +p = {F.push.fit(f, as, c2, kd, ls, g, h) : K.P3({Ps.Code.gives(f) == g : Bool}, F.Fit(f, kd, ys, g), F.Fit(c2, kd, ls, w))}
      push.is(f, as, c2, o, ls, n, flat.is(f, o, kd, ys, 1n+Lvs.count(ls, as, 1n), g, p3.b({Ps.Code.gives(f) == g : Bool}, F.Fit(f, kd, ys, g), F.Fit(c2, kd, ls, w), p)), flat.is(c2, o, kd, ls, n, w, p3.c({Ps.Code.gives(f) == g : Bool}, F.Fit(f, kd, ys, g), F.Fit(c2, kd, ls, w), p)))
    case Cd.Code.clo{+d, +f, +as, +c2}:
      +ys = Lvs.of(ls, as, False{})
      +p = {F.clo.fit(d, f, as, c2, kd, ls, g, h) : K.P4(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}))}
      clo.is(d, f, as, c2, o, ls, n, p4.b(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}), p), flat.is(f, o, kd, ys, 1n+Lvs.count(ls, as, 1n), False{}, p4.d(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}), p)))
    case Cd.Code.exp{+f, +as, +c2}:
      +ys = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n)
      +p = {F.exp.fit(f, as, c2, kd, ls, g, h) : K.P4(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}))}
      exp.is(f, as, c2, o, ls, n, p4.b(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}), p), flat.is(f, o, kd, ys, Lvs.count(ls, as, 0n), False{}, p4.d(K.False(g), Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}), p)))
    case Cd.Code.tup{+q, +a, +b, +c2}:
      tup.is(q, a, b, c2, o, ls, n, flat.is(c2, o, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, F.tup.fit(q, a, b, c2, kd, ls, n, g, h)))
    case Cd.Code.con{+a, +b, +c2}:
      con.is(a, b, c2, o, ls, n, flat.is(c2, o, kd, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, g, F.con.fit(a, b, c2, kd, ls, n, g, h)))
    case Cd.Code.pap{+k, +q, +a, +c2}:
      pap.is(k, q, a, c2, o, ls, n, flat.is(c2, o, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, F.pap.fit(k, q, a, c2, kd, ls, n, g, h)))
    case Cd.Code.more{+a, +c1, +c2}:
      more.is(a, c1, c2, kd, g, o, ls, n, h, h0 => flat.is(c1, o, kd, Ps.Atom.fill(ls, a), n, g, h0), h0 => flat.is(c2, o, kd, ls, n, g, h0))
    case Cd.Code.open{+a, +c2}:
      open.is(a, c2, o, ls, n, flat.is(c2, o, kd, Ps.Lvs.append(ls, F.Open.levels(Ps.Atom.lv(ls, a), n)), Open.count(Ps.Atom.lv(ls, a), n), g, F.open.fit(a, c2, kd, ls, n, g, h)))
    case Cd.Code.split{+q, +a, +c2}:
      split.is(q, a, c2, kd, g, o, ls, n, h, h0 => flat.is(c2, o, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, g, h0))
    case Cd.Code.unpair{+a, +c2}:
      unpair.is(a, c2, kd, g, o, ls, n, h, h0 => flat.is(c2, o, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, g, h0))
    case Cd.Code.data{+a, +c2}:
      data.is(a, c2, kd, g, o, ls, n, h, h0 => flat.is(c2, o, kd, ls, n, g, h0), h0 => flat.is(c2, o, kd, ls, n, g, h0))
    case Cd.Code.rfl{+a, +c2}:
      rfl.is(a, c2, kd, g, o, ls, n, h, h0 => flat.is(c2, o, kd, ls, n, g, h0), h0 => flat.is(c2, o, kd, ls, n, g, h0))
    case Cd.Code.mat{+a, +k, +c1, +c2}:
      mat.is(a, k, c1, c2, kd, g, o, ls, n, h, h0 => flat.is(c1, o, kd, ls, n, g, h0), h0 => flat.is(c2, o, kd, ls, n, g, h0))
    case Cd.Code.case{+a, +k, +r, +c1, +c2}:
      case.is(a, k, r, c1, c2, kd, g, o, ls, n, h, h0 => flat.is(c1, o, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), Nat.add(r, 1n+n), g, h0), h0 => flat.is(c2, o, kd, ls, 1n+n, g, h0))
    case Cd.Code.cut{+as, +c2}:
      cut.is(as, c2, o, ls, n, flat.is(c2, o, kd, Ps.Atoms.lvs(ls, as), n, g, F.cut.fit(as, c2, kd, ls, g, h)))
