import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/limits.bend as Lm
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as R
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ./ops_base.bend as Ob
import ./ops_prim.bend as Op
import ./ops_arr.bend as Oa
import ./ops_tag.bend as Ot

# Pure word-level soundness for Nt.Op.run (all 35 ops) and Cd.Special.field (all 4 cases)
# =======================================================================================

# Per-op dispatchers
# ------------------

def d.q1(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.q1{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.q1(ps, ls, rx, ry, xl, xh, yl, yh, q, d, a, u, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.succ(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.succ{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.nat{+a}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.nat{1n+a}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.succ(ps, ls, rx, ry, xl, xh, yl, yh, a, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.nat{1n+a}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.cons(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, y: Nt.Wd, +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls}),
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.cons{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.word{+c, +w0}:
      Ot.o.cons(ps, ls, rx, ry, xl, xh, yl, yh, x, c, w0, r, hb, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.snoc(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, y: Nt.Wd, +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls}),
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.snoc{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.word{+c, +w0}:
      Ot.o.snoc(ps, ls, rx, ry, xl, xh, yl, yh, x, c, w0, r, hb, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.to_u32(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.to_u32{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.word{+c, +w0}:
      Ot.o.to_u32(ps, ls, rx, ry, xl, xh, yl, yh, c, w0, r, irx, ec)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.label(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.label{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +m}, +d, +a, +u}:
      %K.some.inj(Nt.Wd, Nt.Wd.lab{k}, r, ec) : Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.label.ptr(ps, ls, rx, ry, xl, xh, yl, yh, k, m, d, a, u, irx)
    case Nt.Wd.ctor{+k}:
      %K.some.inj(Nt.Wd, Nt.Wd.lab{k}, r, ec) : Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.label.ctor(ps, ls, rx, ry, xl, xh, yl, yh, k, irx)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.build.y(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +k: Re.Bs(), y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.lab{k}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.build{}, Nt.Wd.lab{k}, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.num{+m}:
      Ot.o.build(ps, ls, rx, ry, xl, xh, yl, yh, k, m, r, irx, iry, ec)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.build(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.build{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.lab{+k}:
      d.build.y(ps, ls, rx, ry, xl, xh, yl, yh, k, y, r, irx, iry, ec)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.odd(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.odd{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.lab{+k}:
      %K.some.inj(Nt.Wd, Nt.Wd.odd{k}, r, ec) : Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.odd(ps, ls, rx, ry, xl, xh, yl, yh, k, irx)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.data(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.data{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.ptr{t, True{}, a, u}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.data(ps, ls, rx, ry, xl, xh, yl, yh, t, d, a, u, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.ptr{t, True{}, a, u}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.move.ptr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +t: Nt.Cell, +d: Bool, +a0: Nat, +u: Bool, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.ptr{t, d, a0, u}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.move{}, Nt.Wd.ptr{t, d, a0, u}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.adr{+a}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.ptr{t, d, a, u}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.move.ptr(ps, ls, rx, ry, xl, xh, yl, yh, t, d, a0, u, a, irx, iry,
        (%Equal.sym(Nt.Wd, Nt.Wd.ptr{t, d, a, u}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.move.arr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a0: Nat, +s: Nat, +k: Nat, +u: Bool, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a0, s, k, u}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.move{}, Nt.Wd.arr{a0, s, k, u}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.adr{+a}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.arr{a, s, k, u}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.move.arr(ps, ls, rx, ry, xl, xh, yl, yh, a0, s, k, u, a, irx, iry,
        (%Equal.sym(Nt.Wd, Nt.Wd.arr{a, s, k, u}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.move(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.move{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.ptr{+t, +d, +a0, +u}: d.move.ptr(ps, ls, rx, ry, xl, xh, yl, yh, t, d, a0, u, y, r, irx, iry, ec, ef)
    case Nt.Wd.arr{+a0, +s, +k, +u}: d.move.arr(ps, ls, rx, ry, xl, xh, yl, yh, a0, s, k, u, y, r, irx, iry, ec, ef)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.adr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.adr{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.adr{a}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.adr.ptr(ps, ls, rx, ry, xl, xh, yl, yh, t, d, a, u, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.adr{a}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.fwd{+a}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.adr{a}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.adr.fwd(ps, ls, rx, ry, xl, xh, yl, yh, a, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.adr{a}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.arr{+a, +s, +k, +u}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.adr{a}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.adr.arr(ps, ls, rx, ry, xl, xh, yl, yh, a, s, k, u, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.adr{a}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.fwd(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.fwd{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.adr{+a}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.fwd{a}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.fwd(ps, ls, rx, ry, xl, xh, yl, yh, a, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.fwd{a}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.size(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.size{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      Ot.o.size(ps, ls, rx, ry, xl, xh, yl, yh, t, x, d, a, u, r, irx, iry, ec, ef)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.plus.y(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.plus{}, Nt.Wd.adr{a}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.num{+m}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.adr{Nat.add(m, a)}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Oa.o.plus(ps, ls, rx, ry, xl, xh, yl, yh, a, m, irx, iry,
        (%Equal.sym(Nt.Wd, Nt.Wd.adr{Nat.add(m, a)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.plus(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.plus{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.adr{+a}: d.plus.y(ps, ls, rx, ry, xl, xh, yl, yh, a, y, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.minus.y(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.minus{}, Nt.Wd.adr{a}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.num{+m}:
      Oa.o.minus(ps, ls, rx, ry, xl, xh, yl, yh, a, m, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.minus(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.minus{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.adr{+a}: d.minus.y(ps, ls, rx, ry, xl, xh, yl, yh, a, y, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.at.y(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.at{}, Nt.Wd.adr{a}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.num{+m}:
      Oa.o.at(ps, ls, rx, ry, xl, xh, yl, yh, a, m, r, irx, iry, K.some.inj(Nt.Wd, Nt.Place.adr(Nt.Place.of(m, a)), r, ec), ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.at(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.at{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.adr{+a}: d.at.y(ps, ls, rx, ry, xl, xh, yl, yh, a, y, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.span.y(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.span{}, Nt.Wd.adr{a}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.adr{+b}:
      Oa.o.span(ps, ls, rx, ry, xl, xh, yl, yh, a, b, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.span(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.span{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.adr{+a}: d.span.y(ps, ls, rx, ry, xl, xh, yl, yh, a, y, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.add.y(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.add{}, Nt.Wd.num{a}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.num{+m}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.num{Nat.add(m, a)}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.add(ps, ls, rx, ry, xl, xh, yl, yh, a, m, irx, iry,
        (%Equal.sym(Nt.Wd, Nt.Wd.num{Nat.add(m, a)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.add(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.add{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.num{+a}: d.add.y(ps, ls, rx, ry, xl, xh, yl, yh, a, y, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.mul.y(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.mul{}, Nt.Wd.num{a}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.num{+m}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.num{Nat.mul(m, a)}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.mul(ps, ls, rx, ry, xl, xh, yl, yh, a, m, irx, iry,
        (%Equal.sym(Nt.Wd, Nt.Wd.num{Nat.mul(m, a)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.mul(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.mul{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.num{+a}: d.mul.y(ps, ls, rx, ry, xl, xh, yl, yh, a, y, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.sub.y(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.sub{}, Nt.Wd.num{a}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.num{+m}: Ot.o.sub(ps, ls, rx, ry, xl, xh, yl, yh, a, m, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.sub(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.sub{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.num{+a}: d.sub.y(ps, ls, rx, ry, xl, xh, yl, yh, a, y, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.half(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.half{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.num{+a}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.num{Nt.Nat.half(a)}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.half(ps, ls, rx, ry, xl, xh, yl, yh, a, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.num{Nt.Nat.half(a)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.words(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.words{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.num{+a}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.num{Nt.Byte.words(a)}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Oa.o.words(ps, ls, rx, ry, xl, xh, yl, yh, a, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.num{Nt.Byte.words(a)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.slot.y(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.slot{}, Nt.Wd.adr{a}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.num{+m}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.slot{a, m}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.slot(ps, ls, rx, ry, xl, xh, yl, yh, a, m, irx, iry,
        (%Equal.sym(Nt.Wd, Nt.Wd.slot{a, m}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.slot(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.slot{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.adr{+a}: d.slot.y(ps, ls, rx, ry, xl, xh, yl, yh, a, y, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.left(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.left{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.arr{+a, +s, 1n++k, +u}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.arr{a, s, k, False{}}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Oa.o.left(ps, ls, rx, ry, xl, xh, yl, yh, a, s, k, u, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.arr{a, s, k, False{}}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.arr{_, _, 0n, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.right(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.right{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.arr{+a, +s, 1n++k, +u}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.arr{a, Nat.add(Nt.Flat.size(k), s), k, False{}}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Oa.o.right(ps, ls, rx, ry, xl, xh, yl, yh, a, s, k, u, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.arr{a, Nat.add(Nt.Flat.size(k), s), k, False{}}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.arr{_, _, 0n, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.from(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.from{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.arr{+a, +s, +k, +u}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.num{s}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Oa.o.from(ps, ls, rx, ry, xl, xh, yl, yh, a, s, k, u, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.num{s}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.count(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.count{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.arr{+a, +s, +k, +u}:
      %K.some.inj(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U.U(Nt.Flat.size(k))}), r, ec) : Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Oa.o.count(ps, ls, rx, ry, xl, xh, yl, yh, a, s, k, u, irx)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.arr.y(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.arr{}, Nt.Wd.adr{a}, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match y:
    case Nt.Wd.num{+m}: Oa.o.arr(ps, ls, rx, ry, xl, xh, yl, yh, a, m, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.arr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(Nt.Op.arr{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.adr{+a}: d.arr.y(ps, ls, rx, ry, xl, xh, yl, yh, a, y, r, irx, iry, ec, ef)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.num(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.num{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.u32{+w}:
      +er = K.some.inj(Nt.Wd, Nt.Wd.num{U32.to_nat(U32{w})}, r, ec)
      %er : Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      Ot.o.num(ps, ls, rx, ry, xl, xh, yl, yh, w, irx,
        (%Equal.sym(Nt.Wd, Nt.Wd.num{U32.to_nat(U32{w})}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

def d.u32_of_num(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.u32_of_num{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.num{+m}: Ot.o.u32_of_num(ps, ls, rx, ry, xl, xh, yl, yh, m, r, irx, ec)
    case Nt.Wd.ptr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fwd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.arr{_, _, _, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), r, ec)

# Master Nt.Op.run soundness theorem (all 35 constructors)
# --------------------------------------------------------

def op.calc(o: Nt.Op, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls}),
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ec: {Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(o, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match o:
    case Nt.Op.q1{}: d.q1(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.succ{}: d.succ(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.cons{}: d.cons(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, hb, irx, iry, ec, ef)
    case Nt.Op.snoc{}: d.snoc(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, hb, irx, iry, ec, ef)
    case Nt.Op.to_u32{}: d.to_u32(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec)
    case Nt.Op.label{}: d.label(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec)
    case Nt.Op.build{}: d.build(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec)
    case Nt.Op.odd{}: d.odd(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec)
    case Nt.Op.data{}: d.data(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.prim{+p}: Op.prim.maybe(p, Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec)
    case Nt.Op.move{}: d.move(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.adr{}: d.adr(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.fwd{}: d.fwd(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.size{}: d.size(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.plus{}: d.plus(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.minus{}: d.minus(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.at{}: d.at(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.span{}: d.span(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.add{}: d.add(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.sub{}: d.sub(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.half{}: d.half(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.words{}: d.words(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.slot{}: d.slot(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.left{}: d.left(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.right{}: d.right(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.from{}: d.from(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.count{}: d.count(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec)
    case Nt.Op.arr{}: d.arr(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.num{}: d.num(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.mul{}: d.mul(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec, ef)
    case Nt.Op.u32_of_num{}: d.u32_of_num(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec)
    case Nt.Op.share{}: Ot.o.share(ps, ls, rx, ry, xl, xh, yl, yh, x, r, irx, ec)
    case Nt.Op.keep{}: Ot.o.keep(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec)
    case Nt.Op.own{}: Ot.o.own(ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec)
    case Nt.Op.fresh{}: Ot.o.fresh(ps, ls, rx, ry, xl, xh, yl, yh, x, r, irx, ec)

def op(+o: Nt.Op, n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  +hb: Ob.BoolLabels(n),
  irx: Re.Is(n, x, xl, xh),
  iry: Re.Is(n, y, yl, yh),
  +erun: {Nt.Op.run(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(o, rx, ry), n, rx, ry, xl, xh, yl, yh, r):
  match n:
    case Re.Nums{+ps, +ls}:
      +p = Ob.run.of(o, x, y, r, erun)
      +ec = K.p2.fst({Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}, p)
      +ef = K.p2.snd({Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}, p)
      op.calc(o, ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, hb, irx, iry, ec, ef)

# Cd.Special.field soundness (all 4 cases: succ, wcon field 0, wcon field 1, u32)
# -------------------------------------------------------------------------------

def special.succ(n: Re.Nums, +i: Nat, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +irx: Re.Is(n, Nt.Wd.nat{1n+a}, xl, xh)) ->
  Ob.CalcOk(Cd.Special.field(Nt.Special.succ{}, i, rx), n, rx, ry, xl, xh, yl, yh, Nt.Wd.nat{a}):
  match n:
    case Re.Nums{+ps, +ls}:
      +ha1 = Ob.nat.fits.of(Re.Nums{ps, ls}, 1n+a, xl, xh, irx)
      +ha = Lm.fits.back(a, N.fits.le(32n, a, 1n+a, K.le.succ(a, a, K.le.refl(a)), ha1))
      +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{1n+a}, xl, xh, irx)
      +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{1n+a}, xl, xh, irx)
      +rl = U.U(a)
      +rh = Wo.High(Wo.Kind.nat(), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{a}, rl, rh) = ((Ob.ok.nat(a, ha), Unit{}), ({==}, {==}))
      turn : Ob.OpTurn(Ma.Op.sub{}, xl, xh, 1, 0, rl, rh) =
        (%Equal.sym(U32, xl, U.U(1n+a), exl) : Ob.OpTurn(Ma.Op.sub{}, _, xh, 1, 0, rl, rh);
         %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.sub{}, U.U(1n+a), _, 1, 0, rl, rh);
         %U321.succ.pred(a) : Ob.OpTurn(Ma.Op.sub{}, U.U(1n+a), rh, 1, 0, _, rh);
         Ob.plain.turn(Ma.Op.sub{}, U.U(1n+a), rh, 1, 0, U32.sub(U.U(1n+a), 1), rh, ({==}, {==}), +mb => V.sub(U.U(1n+a), rh, 1, 0, mb)))
      (Ob.Src.x{}, (Ob.Src.k{1, 0}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def bool.pick.hi(b: Bool) -> {Me.Pick(Bool.to_u32(b), Wo.Word.true(), Wo.Word.false()) == Bool.pick(U32, b, Wo.Word.true(), Wo.Word.false()) : U32}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bool.ctor.is(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, b: Bool, hb: Ob.BoolLabels(Re.Nums{ps, ls})) ->
  Re.Is(Re.Nums{ps, ls}, Nt.Wd.ctor{Nt.Name.bool(b)}, 0, Bool.pick(U32, b, Wo.Word.true(), Wo.Word.false())):
  match b hb:
    case True{} Tuple{_, +ht}:
      (({==}, (65, (ht, ({==}, {==})))), ({==},
        (%Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Pg.Program.name.true(), ls), Some{65}, ht) : {Wo.Word.true() == Wo.High(Lk.Found(_), 16) : U32}; {==})))
    case False{} Tuple{+hf, _}:
      (({==}, (64, (hf, ({==}, {==})))), ({==},
        (%Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Pg.Program.name.false(), ls), Some{64}, hf) : {Wo.Word.false() == Wo.High(Lk.Found(_), 16) : U32}; {==})))

def special.wcon0(n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Nat, +b: Bool, +t: Word(c),
  +hb: Ob.BoolLabels(n),
  +irx: Re.Is(n, Nt.Wd.word{1n+c, WCon{b, t}}, xl, xh)) ->
  Ob.CalcOk(Cd.Special.field(Nt.Special.wcon{}, 0n, rx), n, rx, ry, xl, xh, yl, yh, Nt.Wd.ctor{Nt.Name.bool(b)}):
  match n:
    case Re.Nums{+ps, +ls}:
      +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{1n+c, WCon{b, t}}, xl, xh, irx)
      +xlo : U32 = U32{WCon{b, Sd.Word.resize(c, 31n, t)}}
      +rh = Bool.pick(U32, b, Wo.Word.true(), Wo.Word.false())
      +erh : {Me.Pick(U32.and(xlo, 1), Wo.Word.true(), Wo.Word.false()) == rh : U32} =
        (%Equal.sym(U32, U32.and(xlo, 1), Bool.to_u32(b), U321.and.one(xlo)) : {Me.Pick(_, Wo.Word.true(), Wo.Word.false()) == rh : U32};
         bool.pick.hi(b))
      +ris = bool.ctor.is(ps, ls, b, hb)
      turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.bool{}, xl, xh, al, ah, 0, rh) =
        +al => +ah =>
          (%Equal.sym(U32, xl, xlo, exl) : Ob.OpTurn(Ma.Op.bool{}, _, xh, al, ah, 0, rh);
           %erh : Ob.OpTurn(Ma.Op.bool{}, xlo, xh, al, ah, 0, _);
           Ob.plain.turn(Ma.Op.bool{}, xlo, xh, al, ah, 0, Me.Pick(U32.and(xlo, 1), Wo.Word.true(), Wo.Word.false()), ({==}, {==}), +mb => R.bool(xlo, xh, al, ah, mb)))
      (Ob.Src.x{}, (Ob.Src.any{}, (0, (rh, (({==}, ({==}, ris)), turn)))))

def special.wcon1(n: Re.Nums, +i: Nat, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Nat, +b: Bool, +t: Word(c),
  +irx: Re.Is(n, Nt.Wd.word{1n+c, WCon{b, t}}, xl, xh)) ->
  Ob.CalcOk(Cd.Special.field(Nt.Special.wcon{}, 1n+i, rx), n, rx, ry, xl, xh, yl, yh, Nt.Wd.word{c, t}):
  match n:
    case Re.Nums{+ps, +ls}:
      +hc1 = Ob.word.le.of(Re.Nums{ps, ls}, 1n+c, WCon{b, t}, xl, xh, irx)
      +hc = K.le.trans(c, 1n+c, 32n, K.le.succ(c, c, K.le.refl(c)), hc1)
      +hlt = K.le.lt(c, 32n, hc1)
      +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{1n+c, WCon{b, t}}, xl, xh, irx)
      +exh = Oa.whole.hi(Re.Nums{ps, ls}, Nt.Wd.word{1n+c, WCon{b, t}}, xl, xh, irx)
      +xlo : U32 = U32{Sd.Word.resize(1n+c, 32n, WCon{b, t})}
      +xhi = Wo.High(Wo.Kind.word(1n+c), 16)
      +rl : U32 = U32{Sd.Word.resize(c, 32n, t)}
      +rh = Wo.High(Wo.Kind.word(c), 16)
      +erl : {O.Right(xlo, 1n) == rl : U32} =
        Equal.cong(Word(32n), U32, v => U32{v}, Word.shr(32n, Sd.Word.resize(1n+c, 32n, WCon{b, t})), Sd.Word.resize(c, 32n, t), Ob.resize.shr1(c, b, t, hc1))
      +erh : {U32.add(U32.and(xhi, 4294967295), 4294967168) == rh : U32} =
        (%Equal.sym(U32, U32.and(xhi, 4294967295), xhi, H.u32.and.ones(xhi)) : {U32.add(_, 4294967168) == rh : U32};
         Ob.high.word.pred(c, hlt))
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{c, t}, rl, rh) = ((Ob.ok.word(c, t, hc), Unit{}), ({==}, {==}))
      turn : Ob.OpTurn(Ma.Op.half{}, xl, xh, 4294967295, 4294967168, rl, rh) =
        (%Equal.sym(U32, xl, xlo, exl) : Ob.OpTurn(Ma.Op.half{}, _, xh, 4294967295, 4294967168, rl, rh);
         %Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.half{}, xlo, _, 4294967295, 4294967168, rl, rh);
         %erl : Ob.OpTurn(Ma.Op.half{}, xlo, xhi, 4294967295, 4294967168, _, rh);
         %erh : Ob.OpTurn(Ma.Op.half{}, xlo, xhi, 4294967295, 4294967168, O.Right(xlo, 1n), _);
         Ob.plain.turn(Ma.Op.half{}, xlo, xhi, 4294967295, 4294967168, O.Right(xlo, 1n), U32.add(U32.and(xhi, 4294967295), 4294967168), ({==}, {==}), +mb => V.half(xlo, xhi, 4294967295, 4294967168, mb)))
      (Ob.Src.x{}, (Ob.Src.k{4294967295, 4294967168}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def special.u32(n: Re.Nums, +i: Nat, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +w: Word(32n), +irx: Re.Is(n, Nt.Wd.u32{w}, xl, xh)) ->
  Ob.CalcOk(Cd.Special.field(Nt.Special.u32{}, i, rx), n, rx, ry, xl, xh, yl, yh, Nt.Wd.word{32n, w}):
  match n:
    case Re.Nums{+ps, +ls}:
      +exl = Oa.whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{w}, xl, xh, irx)
      +rh = Wo.High(Wo.Kind.word(32n), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{32n, w}, xl, rh) =
        (({==}, Unit{}), (Equal.trans(U32, xl, U32{w}, U32{Sd.Word.resize(32n, 32n, w)}, exl,
          Equal.cong(Word(32n), U32, v => U32{v}, w, Sd.Word.resize(32n, 32n, w), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, w), w, Ob.resize.same(32n, w)))), {==}))
      turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
        (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
         Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb)))
      (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))

# Which Nt.Special tag corresponds to a non-cell constructor word
def SpecialOf(w: Nt.Wd) -> Nt.Special:
  match w:
    case Nt.Wd.nat{1n+_}:
      Nt.Special.succ{}
    case Nt.Wd.word{1n+_, _}:
      Nt.Special.wcon{}
    case Nt.Wd.u32{_}:
      Nt.Special.u32{}
    case _:
      Nt.Special.none{}

# Unified Cd.Special.field soundness against Nt.Wd.part
def special.field(+n: Re.Nums, w: Nt.Wd, i: Nat, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +r: Nt.Wd,
  +hb: Ob.BoolLabels(n),
  irx: Re.Is(n, w, xl, xh),
  +ep: {Nt.Wd.part(w, i) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Special.field(SpecialOf(w), i, rx), n, rx, ry, xl, xh, yl, yh, r):
  match w i:
    case Nt.Wd.nat{1n++a} 0n:
      %K.some.inj(Nt.Wd, Nt.Wd.nat{a}, r, ep) : Ob.CalcOk(Cd.Special.field(Nt.Special.succ{}, 0n, rx), n, rx, ry, xl, xh, yl, yh, _)
      special.succ(n, 0n, rx, ry, xl, xh, yl, yh, a, irx)
    case Nt.Wd.word{1n++c, WCon{+b, +t}} 0n:
      %K.some.inj(Nt.Wd, Nt.Wd.ctor{Nt.Name.bool(b)}, r, ep) : Ob.CalcOk(Cd.Special.field(Nt.Special.wcon{}, 0n, rx), n, rx, ry, xl, xh, yl, yh, _)
      special.wcon0(n, rx, ry, xl, xh, yl, yh, c, b, t, hb, irx)
    case Nt.Wd.word{1n++c, WCon{+b, +t}} 1n:
      %K.some.inj(Nt.Wd, Nt.Wd.word{c, t}, r, ep) : Ob.CalcOk(Cd.Special.field(Nt.Special.wcon{}, 1n, rx), n, rx, ry, xl, xh, yl, yh, _)
      special.wcon1(n, 0n, rx, ry, xl, xh, yl, yh, c, b, t, irx)
    case Nt.Wd.u32{+w0} 0n:
      %K.some.inj(Nt.Wd, Nt.Wd.word{32n, w0}, r, ep) : Ob.CalcOk(Cd.Special.field(Nt.Special.u32{}, 0n, rx), n, rx, ry, xl, xh, yl, yh, _)
      special.u32(n, 0n, rx, ry, xl, xh, yl, yh, w0, irx)
    case Nt.Wd.nat{0n} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.nat{1n+_} 1n++j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.succ{}, 1n+j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.word{0n, _} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.word{1n+_, WCon{_, _}} 2n++j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.wcon{}, 2n+j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.u32{_} 1n++j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.u32{}, 1n+j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.ptr{_, _, _, _} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.ctor{_} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.odd{_} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.lab{_} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.rfl{} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.opq{} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.nil{} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.fun{_} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.exp{_} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.none{} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.hdr{_, _} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.fwd{_} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.adr{_} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.num{_} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.slot{_, _} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.arr{_, _, _, _} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.raw{_} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
    case Nt.Wd.flat{_, _} j: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Special.field(Nt.Special.none{}, j, rx), n, rx, ry, xl, xh, yl, yh, r), r, ep)
