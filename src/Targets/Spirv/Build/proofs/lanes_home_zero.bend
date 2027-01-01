import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Vi
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/proofs/code_kept.bend as Ck
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/together_same.bend as Sm
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/areas_then.bend as T
import ../../Link/proofs/cells.bend as Ce
import ./lanes_links.bend as Ln
import ./lanes_home_turn.bend as H
import ./lanes_home_kept.bend as Hk

# The way back: the words that were 0 stay 0
# ==========================================
#
# The turn writes only 0 in the buffer of the arrays. So behind the last word that Native has, all stays 0. LEMMA zeros.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mst() -> Data:
  Maybe<&2, Me.St>

def Mw() -> Data:
  Maybe<&2, Mm.Buffers>

def Zero32() -> Word(32n):
  Word.zero(32n)

def Exp.nil(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{x}:
      U32.is_eq(x, 0)
    case _:
      False{}

# each word that c writes in the buffer of the arrays is the number 0
def Code.nils(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Code.nils(d)
    case Sh.Code.put{b, _, e, d}:
      Bool.or(Bool.not(U32.is_eq(2, b)), Exp.nil(e)) && Code.nils(d)
    case Sh.Code.if{_, a, b, d}:
      Code.nils(a) && (Code.nils(b) && Code.nils(d))
    case Sh.Code.switch{_, a, d}:
      Code.nils(a) && Code.nils(d)
    case Sh.Code.case{a, d}:
      Code.nils(a) && Code.nils(d)

def pick(b: Bool) -> Bool.pick(Data, b, {Zero32() == Zero32() : Word(32n)}, Unit):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def tree(d: Nat, k: Word(d), +acc: Nat, +stride: Nat, +b: Nat, t: Tr.Tree<Word(32n)>, h: Ce.TreeZero(t, d, acc, stride, b)) -> Ce.TreeZero(Tr.Tree.set.go(Word(32n), d, k, Zero32(), t), d, acc, stride, b):
  match d k:
    case 0n WNil{}:
      pick(Nat.is_le(b, acc))
    case 1n++p WCon{bit, +r}:
      match bit t h:
        case False{} Tr.Tree.node{lo, hi} Tuple{hl, hh}:
          (tree(p, r, acc, Nat.double(stride), b, lo, hl), hh)
        case True{} Tr.Tree.node{lo, hi} Tuple{hl, hh}:
          (hl, tree(p, r, Nat.add(acc, stride), Nat.double(stride), b, hi, hh))
        case False{} Tr.Tree.none{} _:
          (tree(p, r, acc, Nat.double(stride), b, Tr.Tree.none{}, Unit{}), Unit{})
        case True{} Tr.Tree.none{} _:
          (Unit{}, tree(p, r, Nat.add(acc, stride), Nat.double(stride), b, Tr.Tree.none{}, Unit{}))
        case False{} Tr.Tree.leaf{_} _:
          (tree(p, r, acc, Nat.double(stride), b, Tr.Tree.none{}, Unit{}), Unit{})
        case True{} Tr.Tree.leaf{_} _:
          (Unit{}, tree(p, r, Nat.add(acc, stride), Nat.double(stride), b, Tr.Tree.none{}, Unit{}))

def buffer(d: Mm.Buffer, i: U32, +b: Nat, h: Ce.BufTreeZero(Some{d}, b)) -> Ce.BufTreeZero(Some{Mm.Buffer.with_word(d, i, Me.Word.of(0))}, b):
  match d i h:
    case Mm.Buffer{_, ws, _} U32{w} h:
      tree(32n, w, 0n, 1n, b, ws, h)

def At2(+m: Mm.Buffers, +b: Nat) -> Data:
  Ce.BufTreeZero(Mm.Buffers.at(m, 2), b)

def wrote.of(+m: Mm.Buffers, +i: U32, +x: U32, +m2: Mm.Buffers, +b: Nat, +e: {x == 0 : U32}, z: At2(m, b), h: W.Changed(m, 2, i, x, m2)) -> At2(m2, b):
  match h:
    case (+d, (+hat, (_, +em))):
      %em : At2(_, b)
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(W.Written(m, 2, i, x, d), 2), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, W.with.same(m, 2, Mm.Buffer.with_word(d, i, Me.Word.of(x)))) : Ce.BufTreeZero(_, b)
      %Equal.sym(U32, x, 0, e) : Ce.BufTreeZero(Some{Mm.Buffer.with_word(d, i, Me.Word.of(_))}, b)
      buffer(d, i, b, (%hat : Ce.BufTreeZero(_, b); z))

def nil.zero(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: Yes(Exp.nil(e)), p: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}) -> {x == 0 : U32}:
  match e h p:
    case Sh.Exp.k{+y} h p:
      Equal.trans(U32, x, y, 0, Equal.sym(U32, y, x, K.some.inj(U32, y, x, p)), Q.eq.of(y, 0, h))
    case Sh.Exp.var{_} h _:
      K.ft({x == 0 : U32}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Exp.at{_, _} h _:
      K.ft({x == 0 : U32}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Exp.op{_, _, _} h _:
      K.ft({x == 0 : U32}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Exp.ones{_} h _:
      K.ft({x == 0 : U32}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Exp.pick{_, _, _} h _:
      K.ft({x == 0 : U32}, Equal.sym(Bool, False{}, True{}, h))
    case Sh.Exp.lane{} h _:
      K.ft({x == 0 : U32}, Equal.sym(Bool, False{}, True{}, h))

def write.of(t: Bool, +m: Mm.Buffers, +b: U32, +j: U32, +e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +x: U32, +cs: Mm.Buffers, +k: Nat, +q: {U32.is_eq(2, b) == t : Bool}, +y: Yes(Bool.or(Bool.not(t), Exp.nil(e))), +p: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}, h: {Me.Write(m, b, j, x) == Some{cs} : Mw()}, z: At2(m, k)) -> At2(cs, k):
  match t:
    case False{}:
      (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 2), Mm.Buffers.at(m, 2), Ck.write(m, b, j, x, cs, 2, (%Equal.sym(Bool, U32.is_eq(2, b), False{}, q) : Yes(Bool.not(_)); {==}), h)) : Ce.BufTreeZero(_, k); z)
    case True{}:
      +eb = {Q.eq.of(2, b, q) : {2 == b : U32}}
      wrote.of(m, j, x, cs, k, nil.zero(e, n, vs, m, x, y, p), z, W.changed(m, 2, j, x, cs, (%Equal.sym(U32, 2, b, eb) : {Me.Write(m, _, j, x) == Some{cs} : Mw()}; h)))

def Held(+k: Nat, s: Me.St) -> Data:
  match s:
    case Me.St{_, u}:
      At2(u, k)

# LEMMA
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +q: Nat, +s: Me.St, +y: Yes(Code.nils(c)), h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Mst()}, +z: At2(m, q)) -> Held(q, s):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, m}, s, h) : Held(q, _)
      z
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Held(q, s), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h, x => p => g => code(d, n, k, i, Me.With(U32, vs, v, 0, x), m, q, s, y, g, z))
    case Sh.Code.put{+b, +a, +e, +d}:
      +y1 = {K.and.l(Bool.or(Bool.not(U32.is_eq(2, b)), Exp.nil(e)), Code.nils(d), y) : Yes(Bool.or(Bool.not(U32.is_eq(2, b)), Exp.nil(e)))}
      +y2 = {K.and.r(Bool.or(Bool.not(U32.is_eq(2, b)), Exp.nil(e)), Code.nils(d), y) : Yes(Code.nils(d))}
      X.given(U32, Me.St, Held(q, s), Me.Exp.eval(a, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs))), s, h, v => p => g =>
        X.given(U32, Me.St, Held(q, s), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs)), s, g, x => p2 => g2 =>
          X.given(Mm.Buffers, Me.St, Held(q, s), Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs), s, g2, cs => p3 => g3 => code(d, n, k, i, vs, cs, q, s, y2, g3, write.of(U32.is_eq(2, b), m, b, v, e, n, vs, x, cs, q, {==}, y1, p2, p3, z)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +ya = {K.and.l(Code.nils(a), Code.nils(b) && Code.nils(d), y) : Yes(Code.nils(a))}
      +yr = {K.and.r(Code.nils(a), Code.nils(b) && Code.nils(d), y) : Yes(Code.nils(b) && Code.nils(d))}
      +yb = {K.and.l(Code.nils(b), Code.nils(d), yr) : Yes(Code.nils(b))}
      +yd = {K.and.r(Code.nils(b), Code.nils(d), yr) : Yes(Code.nils(d))}
      X.given(U32, Me.St, Held(q, s), Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => g =>
        C.ran(Held(q, s), Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, g, us => cs => p2 => g2 =>
          code(d, n, k, i, us, cs, q, s, yd, g2, To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Held(q, Me.St{us, cs}), Me.St{us, cs}, p2, f => code(a, n, k, i, vs, m, q, Me.St{us, cs}, ya, f, z), f => code(b, n, k, i, vs, m, q, Me.St{us, cs}, yb, f, z)))))
    case Sh.Code.switch{+e, +a, +d}:
      +ya = {K.and.l(Code.nils(a), Code.nils(d), y) : Yes(Code.nils(a))}
      +yd = {K.and.r(Code.nils(a), Code.nils(d), y) : Yes(Code.nils(d))}
      X.given(U32, Me.St, Held(q, s), Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => g =>
        C.ran(Held(q, s), Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, g, us => cs => p2 => g2 => code(d, n, k, i, us, cs, q, s, yd, g2, code(a, n, x, 0, vs, m, q, Me.St{us, cs}, ya, p2, z))))
    case Sh.Code.case{+a, +d}:
      +ya = {K.and.l(Code.nils(a), Code.nils(d), y) : Yes(Code.nils(a))}
      +yd = {K.and.r(Code.nils(a), Code.nils(d), y) : Yes(Code.nils(d))}
      To.pick.runs(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(d, n, k, U32.inc(i), vs, m), Held(q, s), s, h, f => code(a, n, k, i, vs, m, q, s, ya, f, z), f => code(d, n, k, U32.inc(i), vs, m, q, s, yd, f, z))

def turn.nils() -> Yes(Code.nils(G.Group.slice(H.Turn.code()))):
  {==}

# LEMMA
def zeros(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +q: Nat, +e: {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), +fz: Ce.FlatZero(bs, q)) -> Ce.FlatZero(ds, q):
  match r:
    case (ra, _):
      Ce.flat.zero.move(cs, ds, q, e, code(G.Group.slice(H.Turn.code()), n, 0, 0, vs, bs, Nat.double(q), Me.St{H.Vars(flat, Ln.Halves(two), two, z, Hk.link(bs, two, U32.add(G.At.back(), 1)), le, vs), cs}, turn.nils(), ra, fz))
