# link: the laws of the numbers
# =============================
#
# The code of a module has the numbers of its functions in it, and those of its labels.
# How the linker chooses them is its own business. These laws say all that one needs to
# know of the choice: each function is in the module at its number, two functions or two
# labels never share one, and the module is its functions in the order of the numbers.

import Base
import ../shared/bytes.bend as By
import ../../../Shared/proofs/num.bend as N
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../Object/impl.bend as Ob
import ../Module/impl.bend as Md
import ./impl.bend as Lk
import ../../shared/homes.bend as Hm
import ../../shared/label.bend as Lb
import ../../shared/parts.bend as Pt
import ../../shared/backend.bend as Be

# Programs
# --------

# a home of a program, with its object
def Part() -> Data:
  Pt.Part<Ob.Obj>

def Home.is_eq(h: Nt.Home, i: Nt.Home) -> Bool:
  Cmp.is_eq(Hm.Home.cmp(h, i))

def Parts.find.if(it: Bool, o: Ob.Obj, rest: Unit -> Maybe<&2, Ob.Obj>) -> Maybe<&2, Ob.Obj>:
  match it:
    case True{}:
      Some{o}
    case False{}:
      rest(Unit{})

# the object of the home h
def Parts.find(ps: List<&2, Part>, +h: Nt.Home) -> Maybe<&2, Ob.Obj>:
  match ps:
    case Nil{}:
      None{}
    case Con{Pt.Part{i, o}, rest}:
      Parts.find.if(Home.is_eq(h, i), o, u => Parts.find(rest, h))

# whether each home is there once, and none is the runtime
def Parts.are_new(ps: List<&2, Part>, qs: List<&2, Part>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Pt.Part{+h, o}, +rest}:
      +rs = qs
      Bool.and(Bool.not(Maybe.is_some(&2, Ob.Obj, Parts.find(rs, h))), Parts.are_new(rest, Con{Pt.Part{h, o}, rs}))

def Parts.edits(ps: List<&2, Part>) -> List<&2, Be.Edit<Ob.Obj>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Pt.Part{h, o}, rest}:
      Con{Be.Edit{h, None{}, Some{o}}, Parts.edits(rest)}

# the program of the homes ps. rt: the object of the runtime
def Parts.linked(rt: Ob.Obj, ps: List<&2, Part>) -> Lk.Linked:
  Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Parts.edits(ps)))

# Numbers
# -------

# the number of the function u of h: for the runtime, u itself
def Num.fn(l: Lk.Linked, h: Nt.Home, u: Nat) -> U32:
  match h:
    case Nt.Home.rt{}:
      U32.from_nat(u)
    case Nt.Home.def{s, k}:
      Ob.Fns.at(Lk.Member.fns(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l))), u)

# the number of the label k; 0 when the program does not have it
def Num.label(l: Lk.Linked, +k: List<&2, Word(8n)>) -> U32:
  Lb.Label.number(Nm.Name.hash(k), k, Lk.Linked.labels(l))

# Functions by their numbers
# --------------------------

type Slot is Data:
  # the function u of the home h, which is b
  Slot.fn{h: Nt.Home, u: Nat, b: Ob.Body}
  # no function has this number: a function that does nothing is there
  Slot.empty{}

def Slot.of(s: Lk.Slot) -> Slot:
  match s:
    case Lk.Slot.fn{Lk.Func{_, h, u, _, _, _, _, b}}:
      Slot.fn{h, u, b}
    case Lk.Slot.free{}:
      Slot.empty{}

def Slots.of(ss: List<&2, Lk.Slot>, r: List<&2, Slot>) -> List<&2, Slot>:
  match ss:
    case Nil{}:
      r
    case Con{s, rest}:
      Con{Slot.of(s), Slots.of(rest, r)}

def Parts.slots(ps: List<&2, Lk.Part>) -> List<&2, Slot>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Lk.Part{_, _, ss}, rest}:
      Slots.of(ss, Parts.slots(rest))

# the functions of the program l in the order of their numbers
def Linked.slots(l: Lk.Linked) -> List<&2, Slot>:
  Parts.slots(Lk.Linked.parts(l))

# The bytes of these functions
# ----------------------------

def Slot.body(s: Slot) -> Ob.Body:
  match s:
    case Slot.fn{_, _, b}:
      b
    case Slot.empty{}:
      Ob.Body.filler()

def Body.type(b: Ob.Body) -> U32:
  match b:
    case Ob.Body{t, _, _}:
      t

def Slots.top(ss: List<&2, Slot>, r: U32) -> U32:
  match ss:
    case Nil{}:
      r
    case Con{s, rest}:
      Slots.top(rest, U32.max(Body.type(Slot.body(s)), r))

def Slots.types(ss: List<&2, Slot>) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      By.Uleb(Body.type(Slot.body(s)), Slots.types(rest))

def Slots.size(ss: List<&2, Slot>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{s, rest}:
      Nat.add(Ob.Body.room(Slot.body(s)), Slots.size(rest))

# what the names in the code of a function stand for: the names are in the table of the
# object of its home
def Slot.rows(s: Slot, +rt: Ob.Obj, ps: List<&2, Part>, +l: Lk.Linked) -> Ob.Rows:
  match s:
    case Slot.fn{h, _, _}:
      Lk.Linked.rows(Maybe.default(&2, Ob.Obj, Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, h), rt), l)
    case Slot.empty{}:
      Lk.Rows.none()

def Slots.code(ss: List<&2, Slot>, +rt: Ob.Obj, +ps: List<&2, Part>, +l: Lk.Linked, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      r
    case Con{+s, rest}:
      Ob.Body.bytes(Slot.body(s), Slot.rows(s, rt, ps, l), Slots.code(rest, rt, ps, l, r))

# the digits of n, the lowest one first
def Digits.of(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      [48]
    case 1n+p:
      Lk.Digits.next(Digits.of(p))

# the name of the function u of h with its size, then r
def Name.bytes(+h: Nt.Home, +ds: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Uleb.nat(Nat.add(List.length(&2, U32, ds), Lk.Home.length(h)), Lk.Home.name(h, ds, r))

# the number and the name of each function, from the number i on
def Slots.names(ss: List<&2, Slot>, +i: U32) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Slot.fn{h, u, _}, rest}:
      By.Uleb(i, Name.bytes(h, Digits.of(u), Slots.names(rest, U32.inc(i))))
    case Con{Slot.empty{}, rest}:
      Slots.names(rest, U32.inc(i))

# the short name of the function u of h with its size, then r: the number of the function 0
# of h in the program l. This one has its full name, and so have the runtime's functions
def Name.short(h: Nt.Home, u: Nat, l: Lk.Linked, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match h u:
    case Nt.Home.def{s, k} 1n+_:
      +ds = Digits.of(U32.to_nat(Num.fn(l, Nt.Home.def{s, k}, 0n)))
      By.Uleb.nat(List.length(&2, U32, ds), Lk.Digits.put(ds, r))
    case i v:
      Name.bytes(i, Digits.of(v), r)

# as Slots.names, with short names
def Slots.short(ss: List<&2, Slot>, +i: U32, +l: Lk.Linked) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Slot.fn{h, u, _}, rest}:
      By.Uleb(i, Name.short(h, u, l, Slots.short(rest, U32.inc(i), l)))
    case Con{Slot.empty{}, rest}:
      Slots.short(rest, U32.inc(i), l)

def Slots.named.if(full: Bool, ss: List<&2, Slot>, l: Lk.Linked) -> List<&2, Word(8n)>:
  match full:
    case True{}:
      Slots.names(ss, 0)
    case False{}:
      Slots.short(ss, 0, l)

# the names of all functions of the program l
def Slots.named(ss: List<&2, Slot>, +l: Lk.Linked) -> List<&2, Word(8n)>:
  Slots.named.if(Lk.Linked.is_full(l), ss, l)

def Slots.count(ss: List<&2, Slot>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Slot.fn{_, _, _}, rest}:
      1n+Slots.count(rest)
    case Con{Slot.empty{}, rest}:
      Slots.count(rest)

# the module of the functions ss. The last four of the runtime's object are the exports
def Slots.module(+ss: List<&2, Slot>, +rt: Ob.Obj, ps: List<&2, Part>, +l: Lk.Linked) -> List<&2, Word(8n)>:
  +a = Nat.sub(Lk.Obj.count(rt), 4n)
  Md.Module.bytes(U32.to_nat(Slots.top(ss, 0)), List.length(&2, Slot, ss), Slots.types(ss), a, 1n+a, Slots.size(ss),
    Slots.code(ss, rt, ps, l, Md.Names.section(By.Uleb.nat(Slots.count(ss), Slots.named(ss, l)))))

# Laws
# ----

# LAW, a number for each function: the function u of the home h, which is b, is in the
# module at its number. So it has one, and this is less than how many functions there are
law a_function_is_at_its_number:
  for +rt: Ob.Obj
  for +ps: List<&2, Part>
  for new: {Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}
  for fits: {Lk.Linked.fits(Parts.linked(rt, ps)) == True{} : Bool}
  for +h: Nt.Home
  for +o: Ob.Obj
  for +u: Nat
  for +b: Ob.Body
  for there: {Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, h) == Some{o} : Maybe<&2, Ob.Obj>}
  for fn: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>}
  {List.get(&2, Slot, Linked.slots(Parts.linked(rt, ps)), U32.to_nat(Num.fn(Parts.linked(rt, ps), h, u))) == Some{Slot.fn{h, u, b}} : Maybe<&2, Slot>}

# LAW, no number twice: when two functions of the program have the same number, they are
# one function
law two_functions_have_two_numbers:
  for +rt: Ob.Obj
  for +ps: List<&2, Part>
  for new: {Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}
  for fits: {Lk.Linked.fits(Parts.linked(rt, ps)) == True{} : Bool}
  for +h: Nt.Home
  for +i: Nt.Home
  for +o: Ob.Obj
  for +p: Ob.Obj
  for +u: Nat
  for +v: Nat
  for +b: Ob.Body
  for +c: Ob.Body
  for has_h: {Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, h) == Some{o} : Maybe<&2, Ob.Obj>}
  for has_i: {Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, i) == Some{p} : Maybe<&2, Ob.Obj>}
  for has_u: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>}
  for has_v: {List.get(&2, Ob.Body, Lk.Obj.bodies(p), v) == Some{c} : Maybe<&2, Ob.Body>}
  for same: {Num.fn(Parts.linked(rt, ps), h, u) == Num.fn(Parts.linked(rt, ps), i, v) : U32}
  {h == i : Nt.Home} & {u == v : Nat}

# whether the object o uses the label k
def Obj.uses(o: Ob.Obj, k: List<&2, Word(8n)>) -> Bool:
  Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, k, Lk.Obj.labels(o)))

# LAW, labels: a number is less than 2^25 - 1, for each name: the kind of the word none{}
# is 2^25 - 1. When some object of the program uses the label, its number is not one of the
# 64 that the runtime keeps for itself
law a_label_has_a_small_number:
  for +rt: Ob.Obj
  for +ps: List<&2, Part>
  for new: {Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}
  for fits: {Lk.Linked.fits(Parts.linked(rt, ps)) == True{} : Bool}
  for +k: List<&2, Word(8n)>
  {U32.is_lt(Num.label(Parts.linked(rt, ps), k), 33554431) == True{} : Bool}

law a_used_label_has_its_number:
  for +rt: Ob.Obj
  for +ps: List<&2, Part>
  for new: {Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}
  for fits: {Lk.Linked.fits(Parts.linked(rt, ps)) == True{} : Bool}
  for +h: Nt.Home
  for +o: Ob.Obj
  for +k: List<&2, Word(8n)>
  for there: {Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, h) == Some{o} : Maybe<&2, Ob.Obj>}
  for uses: {Obj.uses(o, k) == True{} : Bool}
  {U32.is_le(64, Num.label(Parts.linked(rt, ps), k)) == True{} : Bool}

# LAW: two labels that objects of the program use never have the same number
law two_labels_have_two_numbers:
  for +rt: Ob.Obj
  for +ps: List<&2, Part>
  for new: {Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}
  for fits: {Lk.Linked.fits(Parts.linked(rt, ps)) == True{} : Bool}
  for +h: Nt.Home
  for +i: Nt.Home
  for +o: Ob.Obj
  for +p: Ob.Obj
  for +j: List<&2, Word(8n)>
  for +k: List<&2, Word(8n)>
  for has_h: {Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, h) == Some{o} : Maybe<&2, Ob.Obj>}
  for has_i: {Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, i) == Some{p} : Maybe<&2, Ob.Obj>}
  for uses_j: {Obj.uses(o, j) == True{} : Bool}
  for uses_k: {Obj.uses(p, k) == True{} : Bool}
  for same: {Num.label(Parts.linked(rt, ps), j) == Num.label(Parts.linked(rt, ps), k) : U32}
  {j == k : List<&2, Word(8n)>}

# LAW, nothing else is there: the module is these functions in the order of their
# numbers, with one that does nothing at each free number
law the_module_is_its_functions:
  for +rt: Ob.Obj
  for +ps: List<&2, Part>
  for new: {Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}
  for fits: {Lk.Linked.fits(Parts.linked(rt, ps)) == True{} : Bool}
  {Lk.Linked.bytes(Parts.linked(rt, ps)) == Slots.module(Linked.slots(Parts.linked(rt, ps)), rt, ps, Parts.linked(rt, ps)) : List<&2, Word(8n)>}

# LAW, what Linked.fits says: there are at most 2^27 numbers, and the sections of the
# code and of the names have fewer than 2^32 bytes, each with its head; and no function
# takes 2^15 words
law a_module_that_fits_is_small:
  for +rt: Ob.Obj
  for +ps: List<&2, Part>
  for new: {Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}
  for fits: {Lk.Linked.fits(Parts.linked(rt, ps)) == True{} : Bool}
  {N.fits(27n, List.length(&2, Slot, Linked.slots(Parts.linked(rt, ps)))) == True{} : Bool} &
    {N.fits(32n, Nat.add(5n, Slots.size(Linked.slots(Parts.linked(rt, ps))))) == True{} : Bool} &
    {N.fits(32n, Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Slots.count(Linked.slots(Parts.linked(rt, ps))), Slots.named(Linked.slots(Parts.linked(rt, ps)), Parts.linked(rt, ps)))))) == True{} : Bool} &
    {U32.is_lt(Slots.top(Linked.slots(Parts.linked(rt, ps)), 0), 32768) == True{} : Bool}
