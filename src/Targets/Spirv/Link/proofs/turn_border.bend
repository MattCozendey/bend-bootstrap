# A scan goes over the border of a dispatch
# =========================================
#
# The lane is at the marked instruction of Rt.scan when its last turn in a dispatch is over (Here of ./turn_next.bend). Then come Group.end, other lanes and
# the host, Group.start, some passes, and in the last one of these Group.decide. After it the lane is at the same instruction with the same work left. Which
# words of control stay is in ../../Machine/proofs/border.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32_group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./tests.bend as Te
import ./cells.bend as Ce
import ./slide_spec.bend as Ss
import ./slide_means.bend as Sm
import ./slide_cells.bend as Sc
import ./scan_spec.bend as Sp
import ./scan_look.bend as Lo
import ./turn_spec.bend as Ts
import ./turn_vars.bend as Tv
import ./turn_mem.bend as Tm
import ./turn_ctl.bend as Tc
import ./turn_copy.bend as Ty
import ../../Machine/proofs/floats/common.bend as Fc

import ./turn_rest.bend as Tr
import ./state.bend as St
import ./refs.bend as Rf
import ./slide_word.bend as Sw
import ./scan_word.bend as Wv
import ./scan_cases.bend as Ca
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as Ta
import ../../../shared/word.bend as Wo
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../Compiler/Runtime/proofs/scan_code.bend as Co

import ./turn_words.bend as Tw

import ./turn_move.bend as Tq
import ./scan_means.bend as Se
import ./turn_find.bend as Tf
import ./turn_bulk.bend as Tb
import ../../Machine/proofs/marked_turn.bend as Mt
import ./turn_row.bend as Rw
import ../../Model/shared/shared/tree.bend as Tree
import ./turn_next.bend as Tn
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/border.bend as Bo
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_facts.bend as Kf
import ../../Machine/proofs/known_law.bend as Kl
import ../../Machine/proofs/known_leads.bend as Le

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the symbol k is the word x
def Name(+ss: Us(), +k: U32, +x: U32) -> Data:
  {Kn.Sum([k], ss) == x : U32}

# the symbols of border.bend that a scan gives a value. y and z: from where and to where words are copied
def Names(+ss: Us(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +y: U32, +z: U32, s: Ts.Kept) -> Data:
  match s:
    case Ts.Kept{_, +top, +x, +last, +k, _, _}:
      K.P2(K.P2(K.P2(Name(ss, 1, rel), Name(ss, 2, B.Local(fp, 0))), K.P2(Name(ss, 3, pc), Name(ss, 4, fp))), K.P2(K.P2(Name(ss, 8, Cd.Low8(lo)), K.P2(Name(ss, 9, Cd.Low8(hi)), Name(ss, 10, Cd.Low8(top)))),
        K.P2(Name(ss, 11, Cd.Low8(x)), K.P2(K.P2(Name(ss, 12, Me.Bit(last)), Name(ss, 13, U32.from_nat(k))), K.P2(Name(ss, 14, y), Name(ss, 15, z))))))

# what is known of the lane besides the scan, when its last turn is over
def More.vars(+w: Bo.Who) -> List<&2, Kn.Var>:
  [Kn.Var{Ma.Alt(), Bo.Sym(5)}, Kn.Var{Ma.Sp(), Bo.Sym(6)}, Kn.Var{Ma.Acc(), Bo.Sym(7)}, Kn.Var{Ma.Two(), Bo.Sym(18)}, Kn.Var{Gr.Fail(), Bo.Num([0])}, Kn.Var{Gr.Bank(), Bo.Num([0, 1])}, Kn.Var{Gr.Me(), Bo.Who.me(w)}, Kn.Var{Gr.Base(), Bo.Who.base(w)}, Kn.Var{Gr.Fc(), Bo.Num([0, 1, 2, 3, 4, 5, 6, 7, 8])},
    Kn.Var{Gr.J(), Bo.None()}, Kn.Var{Gr.T(), Bo.None()}, Kn.Var{Gr.T2(), Bo.None()}, Kn.Var{Gr.U0(), Bo.None()}]

def More.cells(+w: Bo.Who) -> List<&2, Kn.Cell>:
  Bo.Joined(Bo.Stop(w), Bo.Joined([Bo.At(6, Bo.None()), Bo.At(7, Bo.None()), Bo.At(8, Bo.None()), Bo.At(9, Bo.None()), Bo.At(10, Bo.None()), Bo.Rel(44, Bo.None()), Bo.Rel(48, Bo.Num([0, 1]))], Bo.Work(w)))

# Facts
# -----

def sym(+ss: Us(), +k: U32, +x: U32, +h: Name(ss, k, x)) -> Kn.Is(Bo.Sym(k), x, ss):
  Inl{Equal.trans(U32, x, Kn.Sum([k], ss), U32.add(Kn.Sum([k], ss), 0), Equal.sym(U32, Kn.Sum([k], ss), x, h), Equal.sym(U32, U32.add(Kn.Sum([k], ss), 0), Kn.Sum([k], ss), G.zero(Kn.Sum([k], ss))))}

def sym.val(+ss: Us(), +k: U32, +x: U32, +y: U32, +h: Name(ss, k, x), g: Kn.Is(Bo.Sym(k), y, ss)) -> {y == x : U32}:
  match g:
    case Inl{+e}:
      K.trans3(U32, y, U32.add(Kn.Sum([k], ss), 0), Kn.Sum([k], ss), x, e, G.zero(Kn.Sum([k], ss)), h)
    case Inr{m}:
      Empty.absurd({y == x : U32}, m)

def zero.is(+x: U32, +ss: Us(), +e: {x == 0 : U32}) -> Kn.Is(Bo.Num([0]), x, ss):
  Inl{e}

def num.val(+d: U32, +y: U32, +ss: Us(), g: Kn.Is(Bo.Num([d]), y, ss)) -> {y == d : U32}:
  match g:
    case Inl{+e}:
      Kf.zero.at(y, d, e)
    case Inr{m}:
      Empty.absurd({y == d : U32}, m)

# a variable, and a word of control, as they are known
def var.of(+vs: Tv.Vs(), +ss: Us(), +i: U32, +k: U32, +x: U32, +h: Name(ss, k, x), +g: B.V(vs, i, x)) -> Kl.Slot(i, Bo.Sym(k), vs, ss):
  (x, (g, sym(ss, k, x, h)))

def var.val(+vs: Tv.Vs(), +ss: Us(), +i: U32, +k: U32, +x: U32, +h: Name(ss, k, x), g: Kl.Slot(i, Bo.Sym(k), vs, ss)) -> B.V(vs, i, x):
  (+y, g1) = g
  (+a, b) = g1
  (%sym.val(ss, k, x, y, h, b) : {Me.At(U32, vs, i, 0) == Some{_} : Maybe<&2, U32>}; a)

def var.num(+vs: Tv.Vs(), +ss: Us(), +i: U32, +d: U32, g: Kl.Slot(i, Bo.Num([d]), vs, ss)) -> B.V(vs, i, d):
  (+y, g1) = g
  (+a, b) = g1
  (%num.val(d, y, ss, b) : {Me.At(U32, vs, i, 0) == Some{_} : Maybe<&2, U32>}; a)

# the word i is at d after ks
def cell.any(+m: Mm.Buffers, +ss: Us(), +ks: Us(), +d: U32, +i: U32, +p: {i == U32.add(Kn.Sum(ks, ss), d) : U32}, h: Tn.There(m, i)) -> Kl.Word.at(ks, d, Kn.Fact.none{}, m, ss):
  (+x, +g) = h
  (x, ((%p : {Me.Read(m, 0, _) == Some{x} : Maybe<&2, U32>}; g), Unit{}))

def cell.of(+m: Mm.Buffers, +ss: Us(), +ks: Us(), +d: U32, +i: U32, +k: U32, +x: U32, +p: {i == U32.add(Kn.Sum(ks, ss), d) : U32}, +h: Name(ss, k, x), +g: Ts.Holds(m, i, x)) -> Kl.Word.at(ks, d, Bo.Sym(k), m, ss):
  (x, ((%p : {Me.Read(m, 0, _) == Some{x} : Maybe<&2, U32>}; g), sym(ss, k, x, h)))

def cell.val(+m: Mm.Buffers, +ss: Us(), +ks: Us(), +d: U32, +i: U32, +k: U32, +x: U32, +p: {i == U32.add(Kn.Sum(ks, ss), d) : U32}, +h: Name(ss, k, x), g: Kl.Word.at(ks, d, Bo.Sym(k), m, ss)) -> Ts.Holds(m, i, x):
  (+y, g1) = g
  (+a, b) = g1
  %sym.val(ss, k, x, y, h, b) : {Me.Read(m, 0, i) == Some{_} : Maybe<&2, U32>}
  %Equal.sym(U32, i, U32.add(Kn.Sum(ks, ss), d), p) : {Me.Read(m, 0, _) == Some{y} : Maybe<&2, U32>}
  a

def cell.there(+m: Mm.Buffers, +ss: Us(), +ks: Us(), +d: U32, +i: U32, +f: Kn.Fact, +p: {i == U32.add(Kn.Sum(ks, ss), d) : U32}, g: Kl.Word.at(ks, d, f, m, ss)) -> Tn.There(m, i):
  (+y, g1) = g
  (+a, _) = g1
  (y, (%Equal.sym(U32, i, U32.add(Kn.Sum(ks, ss), d), p) : {Me.Read(m, 0, _) == Some{y} : Maybe<&2, U32>}; a))

# Places
# ------

def place(+ss: Us(), +k: U32, +x: U32, +d: U32, +h: Name(ss, k, x)) -> {U32.add(x, d) == U32.add(Kn.Sum([k], ss), d) : U32}:
  Equal.cong(U32, U32, z => U32.add(z, d), x, Kn.Sum([k], ss), Equal.sym(U32, Kn.Sum([k], ss), x, h))

def u32.to(a: U32) -> {G.U(U32.to_nat(a)) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(Nms.n32()), U32, x => U32{x}, N.from(Nms.n32(), N.to(Nms.n32(), w)), w, Q.inc.to(Nms.n32(), w))

def twice.nat(+n: Nat) -> {O.Left(G.U(n), 1n) == U32.add(G.U(n), G.U(n)) : U32}:
  Equal.trans(U32, O.Left(G.U(n), 1n), G.U(Nat.double(n)), U32.add(G.U(n), G.U(n)), Nu.left(1n, n), (%Equal.sym(Nat, Nat.double(n), Nat.add(n, n), Q.twice(n)) : {G.U(_) == U32.add(G.U(n), G.U(n)) : U32}; G.nat(n, n)))

def twice(+a: U32) -> {O.Left(a, 1n) == U32.add(a, a) : U32}:
  %u32.to(a) : {O.Left(_, 1n) == U32.add(_, _) : U32}
  twice.nat(U32.to_nat(a))

def shl.add(+a: U32, +b: U32) -> {O.Left(U32.add(a, b), 1n) == U32.add(O.Left(a, 1n), O.Left(b, 1n)) : U32}:
  Equal.trans(U32, O.Left(U32.add(a, b), 1n), U32.add(U32.add(a, b), U32.add(a, b)), U32.add(O.Left(a, 1n), O.Left(b, 1n)), twice(U32.add(a, b)), (%Equal.sym(U32, O.Left(a, 1n), U32.add(a, a), twice(a)) : {U32.add(U32.add(a, b), U32.add(a, b)) == U32.add(_, O.Left(b, 1n)) : U32}; %Equal.sym(U32, O.Left(b, 1n), U32.add(b, b), twice(b)) : {U32.add(U32.add(a, b), U32.add(a, b)) == U32.add(U32.add(a, a), _) : U32}; G.four(a, b, a, b)))

# the local 2 is 4 words after the local 0
def local.two(+fp: U32) -> {B.Local(fp, 2) == U32.add(B.Local(fp, 0), 4) : U32}:
  Equal.trans(U32, O.Left(U32.add(fp, 2), 1n), U32.add(O.Left(fp, 1n), 4), U32.add(O.Left(U32.add(fp, 0), 1n), 4), shl.add(fp, 2), Equal.cong(U32, U32, z => U32.add(O.Left(z, 1n), 4), fp, U32.add(fp, 0), Equal.sym(U32, U32.add(fp, 0), fp, G.zero(fp))))

def two.at(+ss: Us(), +fp: U32, +h: Name(ss, 2, B.Local(fp, 0))) -> {B.Local(fp, 2) == U32.add(Kn.Sum([2], ss), 4) : U32}:
  Equal.trans(U32, B.Local(fp, 2), U32.add(B.Local(fp, 0), 4), U32.add(Kn.Sum([2], ss), 4), local.two(fp), place(ss, 2, B.Local(fp, 0), 4, h))

def three.at(+ss: Us(), +fp: U32, +h: Name(ss, 2, B.Local(fp, 0))) -> {U32.add(B.Local(fp, 2), 1) == U32.add(Kn.Sum([2], ss), 5) : U32}:
  Equal.trans(U32, U32.add(B.Local(fp, 2), 1), U32.add(U32.add(Kn.Sum([2], ss), 4), 1), U32.add(Kn.Sum([2], ss), 5), Equal.cong(U32, U32, z => U32.add(z, 1), B.Local(fp, 2), U32.add(Kn.Sum([2], ss), 4), two.at(ss, fp, h)), G.assoc(Kn.Sum([2], ss), 4, 1))

def zero.at(+ss: Us(), +fp: U32, +h: Name(ss, 2, B.Local(fp, 0))) -> {B.Local(fp, 0) == U32.add(Kn.Sum([2], ss), 0) : U32}:
  Equal.trans(U32, B.Local(fp, 0), Kn.Sum([2], ss), U32.add(Kn.Sum([2], ss), 0), Equal.sym(U32, Kn.Sum([2], ss), B.Local(fp, 0), h), Equal.sym(U32, U32.add(Kn.Sum([2], ss), 0), Kn.Sum([2], ss), G.zero(Kn.Sum([2], ss))))

# The words of the scan
# ---------------------

def cells.of(s: Ts.Kept, +ss: Us(), +m: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +y: U32, +z: U32, nm: Names(ss, fp, rel, pc, lo, hi, y, z, s), h: Ts.Control(m, fp, rel, lo, hi, s), hy: Ts.Holds(m, Ts.From(rel), y), hz: Ts.Holds(m, Ts.Into(rel), z), r: Tn.Reads(m, fp)) -> Kn.Cells.hold(Bo.Kept(), m, ss):
  match s nm h r:
    case Ts.Kept{_, +top, +x, +last, +k0, _, _} Tuple{Tuple{Tuple{+n1, +n2}, Tuple{+n3, +n4}}, Tuple{Tuple{+n8, Tuple{+n9, +n10}}, Tuple{+n11, Tuple{Tuple{+n12, +n13}, Tuple{+n14, +n15}}}}} Tuple{Tuple{+h20, +h22}, Tuple{Tuple{+h24, +hx}, Tuple{Tuple{+hf, +hm}, _}}} Tuple{+r2, Tuple{+r3, +r1}}:
      (cell.of(m, ss, Nil{}, 20, 20, 8, Cd.Low8(lo), Equal.sym(U32, U32.add(0, 20), 20, G.zero.l(20)), n8, h20), (cell.of(m, ss, Nil{}, 22, 22, 9, Cd.Low8(hi), Equal.sym(U32, U32.add(0, 22), 22, G.zero.l(22)), n9, h22), (cell.of(m, ss, Nil{}, 24, 24, 10, Cd.Low8(top), Equal.sym(U32, U32.add(0, 24), 24, G.zero.l(24)), n10, h24),
        (cell.of(m, ss, [2], 0, B.Local(fp, 0), 11, Cd.Low8(x), zero.at(ss, fp, n2), n11, hx), (cell.any(m, ss, [2], 1, U32.add(B.Local(fp, 0), 1), place(ss, 2, B.Local(fp, 0), 1, n2), r1), (cell.any(m, ss, [2], 4, B.Local(fp, 2), two.at(ss, fp, n2), r2), (cell.any(m, ss, [2], 5, U32.add(B.Local(fp, 2), 1), three.at(ss, fp, n2), r3),
          (cell.of(m, ss, [1], 96, Ts.Follow(rel), 12, Me.Bit(last), place(ss, 1, rel, 96, n1), n12, hf), (cell.of(m, ss, [1], 97, Ts.Many(rel), 13, U32.from_nat(k0), place(ss, 1, rel, 97, n1), n13, hm), (cell.of(m, ss, [1], 98, Ts.From(rel), 14, y, place(ss, 1, rel, 98, n1), n14, hy), (cell.of(m, ss, [1], 99, Ts.Into(rel), 15, z, place(ss, 1, rel, 99, n1), n15, hz), Unit{})))))))))))

# and back. i: what Control says of y and z
def If.words(s: Ts.Kept, +y: U32, +z: U32) -> Data:
  match s:
    case Ts.Kept{_, _, _, _, +k0, +a, +c}:
      S.If(Nat.is_lt(0n, k0), K.P2({y == Cd.Low8(a) : U32}, {z == Cd.Low8(c) : U32}))

def cells.back(s: Ts.Kept, +ss: Us(), +m: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +y: U32, +z: U32, nm: Names(ss, fp, rel, pc, lo, hi, y, z, s), i: If.words(s, y, z), h: Kn.Cells.hold(Bo.Kept(), m, ss)) -> K.P2(Ts.Control(m, fp, rel, lo, hi, s), Tn.Reads(m, fp)):
  match s nm i h:
    case Ts.Kept{_, +top, +x, +last, +k0, _, _} Tuple{Tuple{Tuple{+n1, +n2}, Tuple{+n3, +n4}}, Tuple{Tuple{+n8, Tuple{+n9, +n10}}, Tuple{+n11, Tuple{Tuple{+n12, +n13}, Tuple{+n14, +n15}}}}} j Tuple{+c1, Tuple{+c2, Tuple{+c3, Tuple{+c4, Tuple{+c5, Tuple{+c6, Tuple{+c7, Tuple{+c8, Tuple{+c9, Tuple{+c10, Tuple{+c11, _}}}}}}}}}}}:
      (((cell.val(m, ss, Nil{}, 20, 20, 8, Cd.Low8(lo), Equal.sym(U32, U32.add(0, 20), 20, G.zero.l(20)), n8, c1), cell.val(m, ss, Nil{}, 22, 22, 9, Cd.Low8(hi), Equal.sym(U32, U32.add(0, 22), 22, G.zero.l(22)), n9, c2)), ((cell.val(m, ss, Nil{}, 24, 24, 10, Cd.Low8(top), Equal.sym(U32, U32.add(0, 24), 24, G.zero.l(24)), n10, c3), cell.val(m, ss, [2], 0, B.Local(fp, 0), 11, Cd.Low8(x), zero.at(ss, fp, n2), n11, c4)),
        ((cell.val(m, ss, [1], 96, Ts.Follow(rel), 12, Me.Bit(last), place(ss, 1, rel, 96, n1), n12, c8), cell.val(m, ss, [1], 97, Ts.Many(rel), 13, U32.from_nat(k0), place(ss, 1, rel, 97, n1), n13, c9)), (y, (z, ((cell.val(m, ss, [1], 98, Ts.From(rel), 14, y, place(ss, 1, rel, 98, n1), n14, c10), cell.val(m, ss, [1], 99, Ts.Into(rel), 15, z, place(ss, 1, rel, 99, n1), n15, c11)), j)))))),
        (cell.there(m, ss, [2], 4, B.Local(fp, 2), Kn.Fact.none{}, two.at(ss, fp, n2), c6), (cell.there(m, ss, [2], 5, U32.add(B.Local(fp, 2), 1), Kn.Fact.none{}, three.at(ss, fp, n2), c7), cell.there(m, ss, [2], 1, U32.add(B.Local(fp, 0), 1), Kn.Fact.none{}, place(ss, 2, B.Local(fp, 0), 1, n2), c5))))

def names.four(s: Ts.Kept, +ss: Us(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +y: U32, +z: U32, nm: Names(ss, fp, rel, pc, lo, hi, y, z, s)) -> K.P2(Name(ss, 1, rel), K.P2(Name(ss, 3, pc), Name(ss, 4, fp))):
  match s nm:
    case Ts.Kept{_, _, _, _, _, _, _} Tuple{Tuple{Tuple{+n1, +n2}, Tuple{+n3, +n4}}, Tuple{Tuple{+n8, Tuple{+n9, +n10}}, Tuple{+n11, Tuple{Tuple{+n12, +n13}, Tuple{+n14, +n15}}}}}:
      (n1, (n3, n4))

# The end of a dispatch
# ---------------------

def joined(xs: List<&2, Kn.Cell>, +ys: List<&2, Kn.Cell>, +m: Mm.Buffers, +ss: Us(), h: Kn.Cells.hold(xs, m, ss), g: Kn.Cells.hold(ys, m, ss)) -> Kn.Cells.hold(List.append(&2, Kn.Cell, xs, ys), m, ss):
  match xs h:
    case Nil{} _:
      g
    case Con{Kn.Cell{+ks, +d, +f}, +rest} Tuple{a, more}:
      (a, joined(rest, ys, m, ss, more, g))

# the parts of a list that is joined
def joined.r(xs: List<&2, Kn.Cell>, +ys: List<&2, Kn.Cell>, +m: Mm.Buffers, +ss: Us(), h: Kn.Cells.hold(List.append(&2, Kn.Cell, xs, ys), m, ss)) -> Kn.Cells.hold(ys, m, ss):
  match xs h:
    case Nil{} g:
      g
    case Con{Kn.Cell{+ks, +d, +f}, +rest} Tuple{_, more}:
      joined.r(rest, ys, m, ss, more)

def cells.last(w: Bo.Who, +m: Mm.Buffers, +ss: Us(), h: Kn.Cells.hold(More.cells(w), m, ss), g: Kn.Cells.hold(Bo.Kept(), m, ss)) -> Kn.Cells.hold(Bo.Joined(Bo.Stop(w), Bo.Joined([Bo.At(6, Bo.None()), Bo.At(7, Bo.None()), Bo.At(8, Bo.None()), Bo.At(9, Bo.None()), Bo.At(10, Bo.None()), Bo.Rel(44, Bo.None()), Bo.Rel(48, Bo.Num([0, 1]))], Bo.Joined(Bo.Work(w), Bo.Kept()))), m, ss):
  match w:
    case Bo.Who.first{}:
      joined(More.cells(Bo.Who.first{}), Bo.Kept(), m, ss, h, g)
    case Bo.Who.aside{}:
      joined(More.cells(Bo.Who.aside{}), Bo.Kept(), m, ss, h, g)
    case Bo.Who.helper{}:
      joined(More.cells(Bo.Who.helper{}), Bo.Kept(), m, ss, h, g)

def vars.last(+w: Bo.Who, +vs: Tv.Vs(), +ss: Us(), +fp: U32, +rel: U32, +pc: U32, +hp: B.V(vs, Ma.Pc(), pc), +hf: B.V(vs, Ma.Fp(), fp), +ho: B.V(vs, Gr.On(), 1), +hr: B.V(vs, Gr.Rel(), rel), nm: K.P2(Name(ss, 1, rel), K.P2(Name(ss, 3, pc), Name(ss, 4, fp))), h: Kn.Vars.hold(More.vars(w), vs, ss)) ->
  Kn.Vars.hold(Bo.Joined.vars(Bo.Machine(), [Kn.Var{Ma.Two(), Bo.Sym(18)}, Kn.Var{Gr.Fail(), Bo.Num([0])}, Kn.Var{Gr.Bank(), Bo.Num([0, 1])}, Kn.Var{Gr.Me(), Bo.Who.me(w)}, Kn.Var{Gr.Base(), Bo.Who.base(w)}, Kn.Var{Gr.Fc(), Bo.Num([0, 1, 2, 3, 4, 5, 6, 7, 8])}, Kn.Var{Gr.J(), Bo.None()}, Kn.Var{Gr.T(), Bo.None()}, Kn.Var{Gr.T2(), Bo.None()}, Kn.Var{Gr.U0(), Bo.None()}]), vs, ss):
  match nm h:
    case Tuple{+n1, Tuple{+n3, +n4}} Tuple{alt, Tuple{sp, Tuple{acc, more}}}:
      (var.of(vs, ss, Ma.Pc(), 3, pc, n3, hp), (var.of(vs, ss, Ma.Fp(), 4, fp, n4, hf), (alt, (sp, (acc, (var.of(vs, ss, Gr.Rel(), 1, rel, n1, hr), ((1, (ho, Inl{{==}})), more)))))))

# LAW: Group.end keeps the scan, and saves where the lane is
def Border.over() -> Type:
  @+n: Re.Nums -> @+q: Nat -> @+fp: U32 -> @+rel: U32 -> @+pc: U32 -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+e: S.Pass -> @+w: Bo.Who -> @+vs: Tv.Vs() -> @+m: Mm.Buffers -> @+left: U32 -> @+run: U32 -> @+s: Ts.Kept -> @+k: Nat -> @+ss: Us() -> @+y: U32 -> @+z: U32 -> @+o: Me.St ->
  @here: Tn.Here(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k) -> @+names: Names(ss, fp, rel, pc, lo, hi, y, z, s) -> @from: Ts.Holds(m, Ts.From(rel), y) -> @into: Ts.Holds(m, Ts.Into(rel), z) -> @more: Kn.Vars.hold(More.vars(w), vs, ss) -> @cells: Kn.Cells.hold(More.cells(w), m, ss) ->
  @fars: Kn.Fars.hold(Bo.Fars(w), ss) -> @side: Kn.Side.holds(Bo.Side.end(w), m, ss) -> @+n1: U32 -> @runs: {Me.Code.run(Gr.Group.end(), n1, 0, 0, vs, m) == Some{o} : R.End()} -> Kl.Ends(Kn.Env{Nil{}, Bo.Cells.over(w)}, m, o, ss)

# the parts of Here that the border needs
def Of.scan(+m: Mm.Buffers, +vs: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +s: Ts.Kept) -> Data:
  K.P2(K.P2(K.P2(B.V(vs, Ma.Pc(), pc), B.V(vs, Ma.Fp(), fp)), K.P2(B.V(vs, Gr.On(), 1), B.V(vs, Gr.Rel(), rel))), K.P2(Ts.Control(m, fp, rel, lo, hi, s), Tn.Reads(m, fp)))

def of.scan(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, here: Tn.Here(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k)) -> Of.scan(m, vs, fp, rel, pc, lo, hi, s):
  match here:
    case Tuple{Tuple{Tuple{Tuple{Tuple{hp, hf}, Tuple{_, Tuple{ho, _}}}, Tuple{Tuple{hr, _}, _}}, Tuple{_, reads}}, Tuple{Tuple{_, ctl}, _}}:
      (((hp, hf), (ho, hr)), (ctl, reads))

def over.of(+w: Bo.Who, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +s: Ts.Kept, +ss: Us(), +y: U32, +z: U32, +o: Me.St, h: Of.scan(m, vs, fp, rel, pc, lo, hi, s), +names: Names(ss, fp, rel, pc, lo, hi, y, z, s), +from: Ts.Holds(m, Ts.From(rel), y), +into: Ts.Holds(m, Ts.Into(rel), z), +more: Kn.Vars.hold(More.vars(w), vs, ss), +cells: Kn.Cells.hold(More.cells(w), m, ss),
  +fars: Kn.Fars.hold(Bo.Fars(w), ss), +side: Kn.Side.holds(Bo.Side.end(w), m, ss), +n1: U32, +runs: {Me.Code.run(Gr.Group.end(), n1, 0, 0, vs, m) == Some{o} : R.End()}) -> Kl.Ends(Kn.Env{Nil{}, Bo.Cells.over(w)}, m, o, ss):
  match h:
    case Tuple{Tuple{Tuple{+hp, +hf}, Tuple{+ho, +hr}}, Tuple{+ctl, +reads}}:
      Le.leads(Gr.Group.end(), Bo.Env.last(w), Kn.Env{Nil{}, Bo.Cells.over(w)}, Bo.Fars(w), Bo.Side.end(w), n1, vs, m, ss, o, Bo.end(w), runs,
        (vars.last(w, vs, ss, fp, rel, pc, hp, hf, ho, hr, names.four(s, ss, fp, rel, pc, lo, hi, y, z, names), more),
          cells.last(w, m, ss, cells, cells.of(s, ss, m, fp, rel, pc, lo, hi, y, z, names, ctl, from, into, reads))), fars, side)

def border.over() -> Border.over():
  n => q => fp => rel => pc => lo => hi => base => end => e => w => vs => m => left => run => s => k => ss => y => z => o => here => names => from => into => more => cells => fars => side => n1 => runs =>
    over.of(w, fp, rel, pc, lo, hi, vs, m, s, ss, y, z, o, of.scan(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, here), names, from, into, more, cells, fars, side, n1, runs)

# Other lanes, and the host
# -------------------------

# they leave the words of a list alone
def Alone(xs: List<&2, Kn.Cell>, +m: Mm.Buffers, +m2: Mm.Buffers, +ss: Us()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Kn.Cell{+ks, +d, _}, rest}:
      K.P2({Me.Read(m2, 0, U32.add(Kn.Sum(ks, ss), d)) == Me.Read(m, 0, U32.add(Kn.Sum(ks, ss), d)) : Maybe<&2, U32>}, Alone(rest, m, m2, ss))

def alone(xs: List<&2, Kn.Cell>, +m: Mm.Buffers, +m2: Mm.Buffers, +ss: Us(), a: Alone(xs, m, m2, ss), h: Kn.Cells.hold(xs, m, ss)) -> Kn.Cells.hold(xs, m2, ss):
  match xs a h:
    case Nil{} _ _:
      Unit{}
    case Con{Kn.Cell{+ks, +d, +f}, +rest} Tuple{+e, a2} Tuple{Tuple{+x, Tuple{+g, i}}, more}:
      ((x, (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, U32.add(Kn.Sum(ks, ss), d)), Me.Read(m, 0, U32.add(Kn.Sum(ks, ss), d)), Some{x}, e, g), i)), alone(rest, m, m2, ss, a2, more))

# The start of a dispatch
# -----------------------

# the variables are those of a new dispatch, and the words are still there
def New(+w: Bo.Who, +b: Bool, +p: Bool, +c: Nat) -> Kn.Env:
  Bo.Env.new(w, Me.Bit(b), Me.Bit(p), U32.from_nat(c))

def Side.start(+w: Bo.Who, +b: Bool, +c: Nat) -> Kn.Side:
  Bo.Side.start(w, Me.Bit(b), U32.from_nat(c))

def Stages.all() -> Us():
  [1, 2, 3, 4, 5, 6, 7, 8, 9]

def loop.vars(+vs: Tv.Vs(), +ss: Us(), h: Kl.Slot(Gr.Stage(), Bo.Num([1, 9]), vs, ss)) -> Kl.Slot(Gr.Stage(), Bo.Num(Stages.all()), vs, ss):
  (+x, h1) = h
  (+a, i) = h1
  (x, (a, Le.fact(Bo.Num([1, 9]), Bo.Num(Stages.all()), x, ss, {==}, i)))

def loop.more(s: Me.St, +w: Bo.Who, +m: Mm.Buffers, +ss: Us(), h: Kl.Ends(Bo.Env.loop(w, [1, 9]), m, s, ss)) -> Kl.Ends(Bo.Env.loop(w, Stages.all()), m, s, ss):
  match s h:
    case Me.St{+vs, +bs} Tuple{Tuple{Tuple{x, r}, c}, e}:
      (((loop.vars(vs, ss, x), r), c), e)

# LAW: Group.start reads what Group.end saved
def Border.start() -> Type:
  @+w: Bo.Who -> @+b: Bool -> @+p: Bool -> @+c: Nat -> @+vs: Tv.Vs() -> @+m: Mm.Buffers -> @+ss: Us() -> @+o: Me.St -> @+n: U32 -> @few: Yes(Nat.is_lt(c, 7n)) -> @new: Kn.Env.holds(New(w, b, p, c), vs, m, ss) ->
  @fars: Kn.Fars.hold(Bo.Fars(w), ss) -> @side: Kn.Side.holds(Side.start(w, b, c), m, ss) -> @runs: {Me.Code.run(Gr.Group.start(), n, 0, 0, vs, m) == Some{o} : R.End()} -> Kl.Ends(Bo.Env.loop(w, Stages.all()), m, o, ss)

def Starts(+w: Bo.Who, +b: Bool, +p: Bool, +c: Nat) -> Data:
  Yes(Le.Code.leads(Gr.Group.start(), New(w, b, p, c), Bo.Env.loop(w, [1, 9]), Bo.Fars(w), Side.start(w, b, c)))

def starts(w: Bo.Who, +b: Bool, +p: Bool, +c: Nat, +h: Yes(Nat.is_lt(c, 7n))) -> Starts(w, b, p, c):
  match w:
    case Bo.Who.first{}:
      {==}
    case Bo.Who.aside{}:
      {==}
    case Bo.Who.helper{}:
      Bo.start.helper(b, p, c, h)

def border.start() -> Border.start():
  w => b => p => c => vs => m => ss => o => n => few => new => fars => side => runs =>
    loop.more(o, w, m, ss, Le.leads(Gr.Group.start(), New(w, b, p, c), Bo.Env.loop(w, [1, 9]), Bo.Fars(w), Side.start(w, b, c), n, vs, m, ss, o, starts(w, b, p, c, few), runs, new, fars, side))

# LAW: a pass over the board that does not decide, and one that does
def Border.pass() -> Type:
  @+w: Bo.Who -> @+low: Bool -> @+vs: Tv.Vs() -> @+m: Mm.Buffers -> @+ss: Us() -> @+o: Me.St -> @+n: U32 -> @loop: Kn.Env.holds(Bo.Env.loop(w, [1, 2, 3, 4, 5, 6, 7, 8]), vs, m, ss) ->
  @fars: Kn.Fars.hold(Bo.Fars(w), ss) -> @side: Kn.Side.holds(Bo.Side.pass(w, low), m, ss) -> @runs: {Me.Code.run(Gr.Group.pass(), n, 0, 0, vs, m) == Some{o} : R.End()} -> Kl.Ends(Bo.Env.loop(w, Stages.all()), m, o, ss)

def border.pass() -> Border.pass():
  w => low => vs => m => ss => o => n => loop => fars => side => runs =>
    Le.leads(Gr.Group.pass(), Bo.Env.loop(w, [1, 2, 3, 4, 5, 6, 7, 8]), Bo.Env.loop(w, Stages.all()), Bo.Fars(w), Bo.Side.pass(w, low), n, vs, m, ss, o, Bo.passes(w, low), runs, loop, fars, side)

def Border.decide() -> Type:
  @+w: Bo.Who -> @+low: Bool -> @+vs: Tv.Vs() -> @+m: Mm.Buffers -> @+ss: Us() -> @+o: Me.St -> @+n: U32 -> @loop: Kn.Env.holds(Bo.Env.decide(w), vs, m, ss) ->
  @fars: Kn.Fars.hold(Bo.Fars(w), ss) -> @side: Kn.Side.holds(Bo.Side.pass(w, low), m, ss) -> @runs: {Me.Code.run(Gr.Group.pass(), n, 0, 0, vs, m) == Some{o} : R.End()} -> Kl.Ends(Bo.Env.turn(w), m, o, ss)

def border.decide() -> Border.decide():
  w => low => vs => m => ss => o => n => loop => fars => side => runs =>
    Le.leads(Gr.Group.pass(), Bo.Env.decide(w), Bo.Env.turn(w), Bo.Fars(w), Bo.Side.pass(w, low), n, vs, m, ss, o, Bo.decides(w, low), runs, loop, fars, side)

# The first turn
# --------------

def One.of(+x: U32) -> Data:
  Either<&2, &2, {x == 0 : U32}, {x == 1 : U32}>

def one.of(+x: U32, +ss: Us(), h: Kn.Is(Bo.Num([0, 1]), x, ss)) -> One.of(x):
  match h:
    case Inl{+e}:
      Inl{Kf.zero.at(x, 0, e)}
    case Inr{Inl{+e}}:
      Inr{Kf.zero.at(x, 1, e)}
    case Inr{Inr{n}}:
      Empty.absurd(One.of(x), n)

def Again(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +turns: U32, +s: Ts.Kept, +k: Nat) -> Data:
  Sigma<&2, &2, U32, +run => K.P2(One.of(run), Tn.Here(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, turns, run, s, k))>

# LAW: at the first turn of the next dispatch the lane is at the same instruction of the same scan, with the same work left
def Border.again() -> Type:
  @+n: Re.Nums -> @+q: Nat -> @+fp: U32 -> @+rel: U32 -> @+pc: U32 -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+e: S.Pass -> @+w: Bo.Who -> @+vs: Tv.Vs() -> @+m: Mm.Buffers -> @+left: U32 -> @+run: U32 -> @+s: Ts.Kept -> @+k: Nat -> @+ss: Us() -> @+y: U32 -> @+z: U32 -> @+turns: U32 -> @+vs2: Tv.Vs() -> @+m2: Mm.Buffers ->
  @here: Tn.Here(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k) -> @names: Names(ss, fp, rel, pc, lo, hi, y, z, s) -> @from: Ts.Holds(m, Ts.From(rel), y) -> @into: Ts.Holds(m, Ts.Into(rel), z) -> @name: Name(ss, 28, turns) ->
  @turn: Kn.Env.holds(Bo.Env.turn(w), vs2, m2, ss) -> @size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs2)) == True{} : Bool} -> @code: Tm.Same(m, m2, 3) -> @good: Sp.Good(n, q, Ts.Kept.words(s), m2) ->
  Again(n, q, fp, rel, pc, lo, hi, base, end, e, vs2, m2, turns, s, k)

def word.same(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +x: U32, +c: Tm.Same(m, m2, 3), +h: {Me.Read(m, 3, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(m2, 3, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, i), Me.Read(m, 3, i), Some{x}, Tm.same.read(m, m2, 3, i, c), h)

def marked.same(+m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +k: U32, +c: Tm.Same(m, m2, 3), h: Mt.Marked(m, pc, k)) -> Mt.Marked(m2, pc, k):
  match h:
    case Tuple{Tuple{+a, +b}, Tuple{+d, +e}}:
      ((word.same(m, m2, pc, 189, c, a), word.same(m, m2, U32.add(pc, 1), k, c, b)), (word.same(m, m2, U32.add(pc, 2), 0, c, d), word.same(m, m2, U32.add(pc, 3), 4, c, e)))

# what Control says of the two words does not change
def ifs(s: Ts.Kept, +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +y: U32, +z: U32, +hy: Ts.Holds(m, Ts.From(rel), y), +hz: Ts.Holds(m, Ts.Into(rel), z), h: Ts.Control(m, fp, rel, lo, hi, s)) -> If.words(s, y, z):
  match s h:
    case Ts.Kept{_, _, _, _, +k0, +a, +c} Tuple{_, Tuple{_, Tuple{_, Tuple{+y2, Tuple{+z2, Tuple{Tuple{+gy, +gz}, i}}}}}}:
      (%Kl.same.some(Me.Read(m, 0, Ts.From(rel)), y2, y, gy, hy) : S.If(Nat.is_lt(0n, k0), K.P2({_ == Cd.Low8(a) : U32}, {z == Cd.Low8(c) : U32}));
        %Kl.same.some(Me.Read(m, 0, Ts.Into(rel)), z2, z, gz, hz) : S.If(Nat.is_lt(0n, k0), K.P2({y2 == Cd.Low8(a) : U32}, {_ == Cd.Low8(c) : U32}));
        i)

def again.of(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +m: Mm.Buffers, +s: Ts.Kept, +k: Nat, +ss: Us(), +y: U32, +z: U32, +turns: U32, +vs2: Tv.Vs(), +m2: Mm.Buffers, +stages: Us(),
  +names: Names(ss, fp, rel, pc, lo, hi, y, z, s), four: K.P2(Name(ss, 1, rel), K.P2(Name(ss, 3, pc), Name(ss, 4, fp))), +i: If.words(s, y, z), +name: Name(ss, 28, turns), +mark: Mt.Marked(m2, pc, 2), +good: Sp.Good(n, q, Ts.Kept.words(s), m2),
  +rest: K.P2(K.P2(Ts.Rest(lo, hi, base, s), Sp.Inv(Ts.Kept.pass(s), base, end)), Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e)), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs2)) == True{} : Bool},
  turn: Kn.Vars.hold(Bo.Joined.vars(Bo.Machine(), [Kn.Var{Gr.Stage(), Bo.Num(stages)}, Kn.Var{Gr.Goes(), Bo.Num([0])}, Kn.Var{Gr.Again(), Bo.Num([0])}, Kn.Var{Gr.Fail(), Bo.Num([0, 1])}, Kn.Var{Ma.Left(), Bo.Sym(28)}, Kn.Var{Ma.Run(), Bo.Num([0, 1])}]), vs2, ss),
  words: K.P2(Ts.Control(m2, fp, rel, lo, hi, s), Tn.Reads(m2, fp))) -> Again(n, q, fp, rel, pc, lo, hi, base, end, e, vs2, m2, turns, s, k):
  match four turn words:
    case Tuple{+n1, Tuple{+n3, +n4}} Tuple{vpc, Tuple{vfp, Tuple{_, Tuple{_, Tuple{_, Tuple{vrel, Tuple{von, Tuple{_, Tuple{vg, Tuple{va, Tuple{_, Tuple{vl, Tuple{Tuple{+r, Tuple{+gr, ir}}, _}}}}}}}}}}}}} Tuple{ctl, reads}:
      (r, (one.of(r, ss, ir), (((((var.val(vs2, ss, Ma.Pc(), 3, pc, n3, vpc), var.val(vs2, ss, Ma.Fp(), 4, fp, n4, vfp)), (var.val(vs2, ss, Ma.Left(), 28, turns, name, vl), (var.num(vs2, ss, Gr.On(), 1, von), (var.num(vs2, ss, Gr.Goes(), 0, vg), var.num(vs2, ss, Gr.Again(), 0, va))))), ((var.val(vs2, ss, Gr.Rel(), 1, rel, n1, vrel), gr), size)), (mark, reads)), ((good, ctl), rest))))

def border.again.of(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +w: Bo.Who, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +ss: Us(), +y: U32, +z: U32, +turns: U32, +vs2: Tv.Vs(), +m2: Mm.Buffers,
  here: Tn.Here(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k), +names: Names(ss, fp, rel, pc, lo, hi, y, z, s), +from: Ts.Holds(m, Ts.From(rel), y), +into: Ts.Holds(m, Ts.Into(rel), z), +name: Name(ss, 28, turns),
  turn: Kn.Env.holds(Bo.Env.turn(w), vs2, m2, ss), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs2)) == True{} : Bool}, +code: Tm.Same(m, m2, 3), +good: Sp.Good(n, q, Ts.Kept.words(s), m2)) -> Again(n, q, fp, rel, pc, lo, hi, base, end, e, vs2, m2, turns, s, k):
  match here turn:
    case Tuple{Tuple{_, Tuple{+mark, _}}, Tuple{Tuple{_, +ctl}, +rest}} Tuple{tv, tc}:
      +i : If.words(s, y, z) = ifs(s, m, fp, rel, lo, hi, y, z, from, into, ctl)
      again.of(n, q, fp, rel, pc, lo, hi, base, end, e, m, s, k, ss, y, z, turns, vs2, m2, Bo.Stages(w), names, names.four(s, ss, fp, rel, pc, lo, hi, y, z, names), i, name, marked.same(m, m2, pc, 2, code, mark), good, rest, size, tv,
        cells.back(s, ss, m2, fp, rel, pc, lo, hi, y, z, names, i, joined.r(Bo.Saved(), Bo.Kept(), m2, ss, tc)))

def border.again() -> Border.again():
  n => q => fp => rel => pc => lo => hi => base => end => e => w => vs => m => left => run => s => k => ss => y => z => turns => vs2 => m2 => here => names => from => into => name => turn => size => code => good =>
    border.again.of(n, q, fp, rel, pc, lo, hi, base, end, e, w, vs, m, left, run, s, k, ss, y, z, turns, vs2, m2, here, names, from, into, name, turn, size, code, good)
