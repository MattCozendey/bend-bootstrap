# Link: a program from nothing
# ============================
#
# Parts.linked is one step from the empty program. What it is, one field after the other,
# without ever going through its tree of pages.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/proofs/limits.bend as L
import ../impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../numbers.bend as Nb
import ../../../shared/proofs/label_cells.bend as La
import ../../../shared/parts.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nu

# What Linked.fits says
# ---------------------

def Others(l: Lk.Linked) -> Nat:
  List.length(&2, List<&2, Word(8n)>, Lb.Labels.others(Lk.Linked.labels(l)))

# n * 2^k fits into 32 bits: so n fits into the others
def twice.is(k: Nat, +n: Nat) -> {Lk.Nat.twice(k, n) == Q.times2(k, n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      twice.is(p, Nat.double(n))

def fits.less(k: Nat, +w: Nat, +n: Nat, h: {N.fits(Nat.add(k, w), Q.times2(k, n)) == True{} : Bool}) -> {N.fits(w, n) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      Q.fits.unbit(False{}, n, w, fits.less(p, 1n+w, Nat.double(n), (%Equal.sym(Nat, Nat.add(p, 1n+w), 1n+Nat.add(p, w), K.add.succ(p, w)) : {N.fits(_, Q.times2(p, Nat.double(n))) == True{} : Bool}; h)))

# n is less than 2^w when n * 2^k is less than 2^32
def small(+k: Nat, +w: Nat, +n: Nat, e: {Nat.add(k, w) == Nu.n32() : Nat}, h: {Nt.Nat.fits(Lk.Nat.twice(k, n)) == True{} : Bool}) -> {N.fits(w, n) == True{} : Bool}:
  fits.less(k, w, n, (%Equal.sym(Nat, Nat.add(k, w), Nu.n32(), e) : {N.fits(_, Q.times2(k, n)) == True{} : Bool};
    (%twice.is(k, n) : {N.fits(Nu.n32(), _) == True{} : Bool}; L.fits(Lk.Nat.twice(k, n), h))))

def Fits.others(+l: Lk.Linked) -> Bool:
  Bool.and(Nt.Nat.fits(Lk.Nat.twice(9n, Others(l))), Lk.Total.fits(Lk.Linked.total(l)))

def Fits.pages(+l: Lk.Linked) -> Bool:
  Bool.and(Nt.Nat.fits(Lk.Nat.twice(11n, U32.to_nat(Lk.Linked.width(l)))), Fits.others(l))

def Fits.sizes(+l: Lk.Linked) -> Bool:
  Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.size(l))), Fits.pages(l))

# FACT: there are fewer than 2^27 functions
def fits.count(+l: Lk.Linked, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {N.fits(Nu.n27(), Lk.Linked.count(l)) == True{} : Bool}:
  small(5n, Nu.n27(), Lk.Linked.count(l), {==}, K.and.l(Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.count(l))), Fits.sizes(l), h))

def fits.sizes(+l: Lk.Linked, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {Fits.sizes(l) == True{} : Bool}:
  K.and.r(Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.count(l))), Fits.sizes(l), h)

# FACT: and 2^27 numbers
def fits.size(+l: Lk.Linked, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {N.fits(Nu.n27(), Lk.Linked.size(l)) == True{} : Bool}:
  small(5n, Nu.n27(), Lk.Linked.size(l), {==}, K.and.l(Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.size(l))), Fits.pages(l), fits.sizes(l, h)))

def fits.pages(+l: Lk.Linked, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {Fits.pages(l) == True{} : Bool}:
  K.and.r(Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.size(l))), Fits.pages(l), fits.sizes(l, h))

# FACT: and 2^21 pages
def fits.width(+l: Lk.Linked, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {N.fits(Nu.n21(), U32.to_nat(Lk.Linked.width(l))) == True{} : Bool}:
  small(11n, Nu.n21(), U32.to_nat(Lk.Linked.width(l)), {==}, K.and.l(Nt.Nat.fits(Lk.Nat.twice(11n, U32.to_nat(Lk.Linked.width(l)))), Fits.others(l), fits.pages(l, h)))

def fits.rest(+l: Lk.Linked, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {Fits.others(l) == True{} : Bool}:
  K.and.r(Nt.Nat.fits(Lk.Nat.twice(11n, U32.to_nat(Lk.Linked.width(l)))), Fits.others(l), fits.pages(l, h))

# FACT: and 2^23 labels that are not the first ones with their bits
def fits.others(+l: Lk.Linked, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {N.fits(Nu.n23(), Others(l)) == True{} : Bool}:
  small(9n, Nu.n23(), Others(l), {==}, K.and.l(Nt.Nat.fits(Lk.Nat.twice(9n, Others(l))), Lk.Total.fits(Lk.Linked.total(l)), fits.rest(l, h)))

# FACT: and the sections are small
def fits.sum(+l: Lk.Linked, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {Lk.Total.fits(Lk.Linked.total(l)) == True{} : Bool}:
  K.and.r(Nt.Nat.fits(Lk.Nat.twice(9n, Others(l))), Lk.Total.fits(Lk.Linked.total(l)), fits.rest(l, h))

# Labels
# ------

# the operations of the parts ps, then r
def Parts.ops(ps: List<&2, Nb.Part>, r: La.Ops()) -> La.Ops():
  match ps:
    case Nil{}:
      r
    case Con{Pt.Part{_, o}, rest}:
      Parts.ops(rest, La.More(Ob.Place, Lk.Obj.labels(o), r))

# those of the program
def Program.ops(rt: Ob.Obj, ps: List<&2, Nb.Part>) -> La.Ops():
  La.More(Ob.Place, Lk.Obj.labels(rt), Parts.ops(ps, Nil{}))

def parts.ops(ps: List<&2, Nb.Part>, +r: La.Ops()) -> {Lk.Edits.labels(Nb.Parts.edits(ps), La.Run(r)) == La.Run(Parts.ops(ps, r)) : Lb.Labels}:
  match ps:
    case Nil{}:
      {==}
    case Con{Pt.Part{_, +o}, +rest}:
      %La.run.more(Ob.Place, Lk.Obj.labels(o), r) : {Lk.Edits.labels(Nb.Parts.edits(rest), _) == La.Run(Parts.ops(rest, La.More(Ob.Place, Lk.Obj.labels(o), r))) : Lb.Labels}
      parts.ops(rest, La.More(Ob.Place, Lk.Obj.labels(o), r))

# FACT: the labels of a program are those after its operations
def first.labels(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Lk.Linked.labels(Nb.Parts.linked(rt, ps)) == La.Run(Program.ops(rt, ps)) : Lb.Labels}:
  %Equal.sym(Lb.Labels, La.Run(Program.ops(rt, ps)), Lb.Labels.more(Ob.Place, Lk.Obj.labels(rt), La.Run(Parts.ops(ps, Nil{}))), La.run.more(Ob.Place, Lk.Obj.labels(rt), Parts.ops(ps, Nil{}))) : {Lk.Linked.labels(Nb.Parts.linked(rt, ps)) == _ : Lb.Labels}
  %parts.ops(ps, Nil{}) : {Lk.Linked.labels(Nb.Parts.linked(rt, ps)) == Lb.Labels.more(Ob.Place, Lk.Obj.labels(rt), _) : Lb.Labels}
  {==}
