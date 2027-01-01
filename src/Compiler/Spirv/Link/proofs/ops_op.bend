import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Book/impl.bend as Bk
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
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
