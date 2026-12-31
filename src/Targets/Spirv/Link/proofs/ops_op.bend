import Base
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ./rel.bend as Re
import ./ops_base.bend as Ob
import ./ops_prim.bend as Op
import ./ops_arr.bend as Oa
import ./ops_tag.bend as Ot
import ../../../../Shared/proofs/nums.bend as Nu

# Pure word-level soundness for Nt.Op.run (all 35 ops)
# ====================================================

def on.wd(+idx: Nat, w: Nt.Wd, -f: Nt.Wd -> Maybe<&2, Nt.Wd>, -G: Nt.Wd -> Type, +r: Nt.Wd,
  +ec: {f(w) == Some{r} : Maybe<&2, Nt.Wd>},
  em: {Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.mask_f(idx, Maybe<&2, Nt.Wd>, f, _ => None{})) == Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.def_f(Maybe<&2, Nt.Wd>, _ => None{})) : Nt.Wd -> Maybe<&2, Nt.Wd> -> Type},
  hit: Nv.Wd.HitF(idx, Maybe<&2, Nt.Wd>, f, u => m => @+e: {m == Some{r} : Maybe<&2, Nt.Wd>} -> G(u))) -> G(w):
  Nv.wd.at.f(idx, Maybe<&2, Nt.Wd>, w, f, _ => None{}, u => m => @+e: {m == Some{r} : Maybe<&2, Nt.Wd>} -> G(u),
    u => e0 => K.none.some(Nt.Wd, G(u), r, e0), em, hit)(ec)

def on.wd2(+i0: Nat, +i1: Nat, w: Nt.Wd, -f: Nt.Wd -> Maybe<&2, Nt.Wd>, -G: Nt.Wd -> Type, +r: Nt.Wd,
  +ec: {f(w) == Some{r} : Maybe<&2, Nt.Wd>},
  em: {Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.mask_f2(i0, i1, Maybe<&2, Nt.Wd>, f, _ => None{})) == Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.def_f(Maybe<&2, Nt.Wd>, _ => None{})) : Nt.Wd -> Maybe<&2, Nt.Wd> -> Type},
  h0: Nv.Wd.HitF(i0, Maybe<&2, Nt.Wd>, f, u => m => @+e: {m == Some{r} : Maybe<&2, Nt.Wd>} -> G(u)),
  h1: Nv.Wd.HitF(i1, Maybe<&2, Nt.Wd>, f, u => m => @+e: {m == Some{r} : Maybe<&2, Nt.Wd>} -> G(u))) -> G(w):
  Nv.wd.at.f2(i0, i1, Maybe<&2, Nt.Wd>, w, f, _ => None{}, u => m => @+e: {m == Some{r} : Maybe<&2, Nt.Wd>} -> G(u),
    u => e0 => K.none.some(Nt.Wd, G(u), r, e0), em, h0, h1)(ec)

def on.cell(+idx: Nat, t: Nt.Cell, -f: Nt.Cell -> Maybe<&2, Nt.Wd>, -G: Nt.Cell -> Type, +r: Nt.Wd,
  +ec: {f(t) == Some{r} : Maybe<&2, Nt.Wd>},
  em: {Nv.cell.sees(Maybe<&2, Nt.Wd>, Nv.cell.mask_f(idx, Maybe<&2, Nt.Wd>, f, _ => None{})) == Nv.cell.sees(Maybe<&2, Nt.Wd>, Nv.cell.def_f(Maybe<&2, Nt.Wd>, _ => None{})) : Nt.Cell -> Maybe<&2, Nt.Wd> -> Type},
  hit: Nv.Cell.HitF(idx, Maybe<&2, Nt.Wd>, f, u => m => @+e: {m == Some{r} : Maybe<&2, Nt.Wd>} -> G(u))) -> G(t):
  Nv.cell.at.f(idx, Maybe<&2, Nt.Wd>, t, f, _ => None{}, u => m => @+e: {m == Some{r} : Maybe<&2, Nt.Wd>} -> G(u),
    u => e0 => K.none.some(Nt.Wd, G(u), r, e0), em, hit)(ec)

def with.fit(+o: Nt.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +w: Nt.Wd, +r: Nt.Wd, +ec: {Some{w} == Some{r} : Maybe<&2, Nt.Wd>}, +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>},
  k: @+ef0: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>} -> Ob.CalcOk(Cd.Op.calc(o, rx, ry), n, rx, ry, xl, xh, yl, yh, w)) ->
  Ob.CalcOk(Cd.Op.calc(o, rx, ry), n, rx, ry, xl, xh, yl, yh, r):
  +er = K.some.inj(Nt.Wd, w, r, ec)
  %er : Ob.CalcOk(Cd.Op.calc(o, rx, ry), n, rx, ry, xl, xh, yl, yh, _)
  k((%Equal.sym(Nt.Wd, w, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef))

def with.eq(+o: Nt.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +w: Nt.Wd, +r: Nt.Wd, +ec: {Some{w} == Some{r} : Maybe<&2, Nt.Wd>},
  k: Ob.CalcOk(Cd.Op.calc(o, rx, ry), n, rx, ry, xl, xh, yl, yh, w)) ->
  Ob.CalcOk(Cd.Op.calc(o, rx, ry), n, rx, ry, xl, xh, yl, yh, r):
  %K.some.inj(Nt.Wd, w, r, ec) : Ob.CalcOk(Cd.Op.calc(o, rx, ry), n, rx, ry, xl, xh, yl, yh, _)
  k

def on.succ.nat(k: Nat, +r: Nt.Wd,
  -G: Nat -> Type, -f: Nat -> Maybe<&2, Nt.Wd>,
  +ec: {f(k) == Some{r} : Maybe<&2, Nt.Wd>}, e0: {f(0n) == None{} : Maybe<&2, Nt.Wd>},
  h: @+p: Nat -> @+ep: {f(1n+p) == Some{r} : Maybe<&2, Nt.Wd>} -> G(1n+p)) -> G(k):
  match k ec:
    case 0n ec0: K.none.some(Nt.Wd, G(0n), r, Equal.trans(Maybe<&2, Nt.Wd>, None{}, f(0n), Some{r}, Equal.sym(Maybe<&2, Nt.Wd>, f(0n), None{}, e0), ec0))
    case 1n++p ec0: h(p, ec0)

def d.adr(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd, irx: Re.Is(Re.Nums{ps, ls, ms}, x, xl, xh),
  +ec: {Nt.Op.calc(Nt.Op.adr{}, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +u}: with.fit(Nt.Op.adr{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}, r, ec, ef, ef0 => Ot.o.adr.ptr(ps, ls, ms, rx, ry, xl, xh, yl, yh, t, d, a, u, irx, ef0))
    case Nt.Wd.fwd{+a}: with.fit(Nt.Op.adr{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}, r, ec, ef, ef0 => Ot.o.adr.fwd(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, irx, ef0))
    case Nt.Wd.arr{+a, +s, +k, +u}: with.fit(Nt.Op.adr{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{a}, r, ec, ef, ef0 => Ot.o.adr.arr(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, s, k, u, irx, ef0))
    case Nt.Wd.ctor{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.odd{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.lab{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.rfl{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.opq{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nil{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.nat{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.word{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.u32{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.fun{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.exp{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.none{}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.hdr{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.adr{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.num{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.slot{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.raw{_}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)
    case Nt.Wd.flat{_, _}: K.none.some(Nt.Wd, Ob.CalcOk(Cd.Op.calc(Nt.Op.adr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec)

# Master Nt.Op.run soundness theorem (all 35 constructors)
# --------------------------------------------------------

def op.calc(o: Nt.Op, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  +hb: Ob.BoolLabels(Re.Nums{ps, ls, ms}),
  irx: Re.Is(Re.Nums{ps, ls, ms}, x, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls, ms}, y, yl, yh),
  +ec: {Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(o, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r):
  match o:
    case Nt.Op.q1{}:
      on.wd(0n, x, u => Nt.Op.calc(Nt.Op.q1{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        t => d => a => u => e0 => ir0 =>
          on.cell(1n, t, c => Nt.Op.calc(Nt.Op.q1{}, Nt.Wd.ptr{c, d, a, u}, y), c => Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{c, d, a, u}, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.q1{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            q => e1 => ir1 => with.fit(Nt.Op.q1{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}, r, e1, ef, ef0 => Ot.o.q1(ps, ls, ms, rx, ry, xl, xh, yl, yh, q, d, a, u, ir1, ef0)))(ir0))(irx)
    case Nt.Op.succ{}:
      on.wd(7n, x, u => Nt.Op.calc(Nt.Op.succ{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.succ{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 => with.fit(Nt.Op.succ{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat{1n+a}, r, e0, ef, ef0 => Ot.o.succ(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, ir0, ef0)))(irx)
    case Nt.Op.cons{}:
      on.wd(8n, y, u => Nt.Op.calc(Nt.Op.cons{}, x, u), u => Re.Is(Re.Nums{ps, ls, ms}, u, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.cons{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        c => w0 => e0 => ir0 => Ot.o.cons(ps, ls, ms, rx, ry, xl, xh, yl, yh, x, c, w0, r, hb, irx, ir0, e0, ef))(iry)
    case Nt.Op.snoc{}:
      on.wd(8n, y, u => Nt.Op.calc(Nt.Op.snoc{}, x, u), u => Re.Is(Re.Nums{ps, ls, ms}, u, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.snoc{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        c => w0 => e0 => ir0 => Ot.o.snoc(ps, ls, ms, rx, ry, xl, xh, yl, yh, x, c, w0, r, hb, irx, ir0, e0, ef))(iry)
    case Nt.Op.to_u32{}:
      on.wd(8n, x, u => Nt.Op.calc(Nt.Op.to_u32{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.to_u32{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        c => w0 => e0 => ir0 => Ot.o.to_u32(ps, ls, ms, rx, ry, xl, xh, yl, yh, c, w0, r, ir0, e0))(irx)
    case Nt.Op.label{}:
      on.wd2(0n, 1n, x, u => Nt.Op.calc(Nt.Op.label{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        t => d => a => u => e0 => ir0 =>
          on.cell(0n, t, c => Nt.Op.calc(Nt.Op.label{}, Nt.Wd.ptr{c, d, a, u}, y), c => Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.ptr{c, d, a, u}, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.label{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            k => m => e1 => ir1 => with.eq(Nt.Op.label{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.lab{k}, r, e1, Ot.o.label.ptr(ps, ls, ms, rx, ry, xl, xh, yl, yh, k, m, d, a, u, ir1)))(ir0),
        k => e0 => ir0 => with.eq(Nt.Op.label{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.lab{k}, r, e0, Ot.o.label.ctor(ps, ls, ms, rx, ry, xl, xh, yl, yh, k, ir0)))(irx)
    case Nt.Op.build{}:
      on.wd(3n, x, u => Nt.Op.calc(Nt.Op.build{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        k => e0 => ir0 =>
          on.wd(Nu.n16(), y, v => Nt.Op.calc(Nt.Op.build{}, Nt.Wd.lab{k}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.build{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            m => e1 => ir1 => Ot.o.build(ps, ls, ms, rx, ry, xl, xh, yl, yh, k, m, r, ir0, ir1, e1))(iry))(irx)
    case Nt.Op.odd{}:
      on.wd(3n, x, u => Nt.Op.calc(Nt.Op.odd{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.odd{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        k => e0 => ir0 => with.eq(Nt.Op.odd{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.odd{k}, r, e0, Ot.o.odd(ps, ls, ms, rx, ry, xl, xh, yl, yh, k, ir0)))(irx)
    case Nt.Op.data{}:
      on.wd(0n, x, u => Nt.Op.calc(Nt.Op.data{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.data{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        t => d => a => u => e0 => ir0 => with.fit(Nt.Op.data{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.ptr{t, True{}, a, u}, r, e0, ef, ef0 => Ot.o.data(ps, ls, ms, rx, ry, xl, xh, yl, yh, t, d, a, u, ir0, ef0)))(irx)
    case Nt.Op.prim{+p}: Op.prim.maybe(p, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec)
    case Nt.Op.move{}:
      on.wd2(0n, Nu.n17(), x, u => Nt.Op.calc(Nt.Op.move{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        t => d => a0 => u => e0 => ir0 =>
          on.wd(15n, y, v => Nt.Op.calc(Nt.Op.move{}, Nt.Wd.ptr{t, d, a0, u}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            a => e1 => ir1 => with.fit(Nt.Op.move{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.ptr{t, d, a, u}, r, e1, ef, ef0 => Ot.o.move.ptr(ps, ls, ms, rx, ry, xl, xh, yl, yh, t, d, a0, u, a, ir0, ir1, ef0)))(iry),
        a0 => s => k => u => e0 => ir0 =>
          on.wd(15n, y, v => Nt.Op.calc(Nt.Op.move{}, Nt.Wd.arr{a0, s, k, u}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.move{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            a => e1 => ir1 => with.fit(Nt.Op.move{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.arr{a, s, k, u}, r, e1, ef, ef0 => Ot.o.move.arr(ps, ls, ms, rx, ry, xl, xh, yl, yh, a0, s, k, u, a, ir0, ir1, ef0)))(iry))(irx)
    case Nt.Op.adr{}: d.adr(ps, ls, ms, rx, ry, xl, xh, yl, yh, x, y, r, irx, ec, ef)
    case Nt.Op.fwd{}:
      on.wd(15n, x, u => Nt.Op.calc(Nt.Op.fwd{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.fwd{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 => with.fit(Nt.Op.fwd{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.fwd{a}, r, e0, ef, ef0 => Ot.o.fwd(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, ir0, ef0)))(irx)
    case Nt.Op.size{}:
      on.wd(0n, y, u => Nt.Op.calc(Nt.Op.size{}, x, u), u => Re.Is(Re.Nums{ps, ls, ms}, u, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.size{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        t => d => a => u => e0 => ir0 => Ot.o.size(ps, ls, ms, rx, ry, xl, xh, yl, yh, t, x, d, a, u, r, irx, ir0, e0, ef))(iry)
    case Nt.Op.plus{}:
      on.wd(15n, x, u => Nt.Op.calc(Nt.Op.plus{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 =>
          on.wd(Nu.n16(), y, v => Nt.Op.calc(Nt.Op.plus{}, Nt.Wd.adr{a}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            m => e1 => ir1 => with.fit(Nt.Op.plus{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{Nat.add(m, a)}, r, e1, ef, ef0 => Oa.o.plus(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, m, ir0, ir1, ef0)))(iry))(irx)
    case Nt.Op.minus{}:
      on.wd(15n, x, u => Nt.Op.calc(Nt.Op.minus{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 =>
          on.wd(Nu.n16(), y, v => Nt.Op.calc(Nt.Op.minus{}, Nt.Wd.adr{a}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            m => e1 => ir1 => Oa.o.minus(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, m, r, ir0, ir1, e1, ef))(iry))(irx)
    case Nt.Op.at{}:
      on.wd(15n, x, u => Nt.Op.calc(Nt.Op.at{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 =>
          on.wd(Nu.n16(), y, v => Nt.Op.calc(Nt.Op.at{}, Nt.Wd.adr{a}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            m => e1 => ir1 => Oa.o.at(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, m, r, ir0, ir1, K.some.inj(Nt.Wd, Nt.Place.adr(Nt.Place.of(m, a)), r, e1), ef))(iry))(irx)
    case Nt.Op.span{}:
      on.wd(15n, x, u => Nt.Op.calc(Nt.Op.span{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 =>
          on.wd(15n, y, v => Nt.Op.calc(Nt.Op.span{}, Nt.Wd.adr{a}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            b => e1 => ir1 => Oa.o.span(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, b, r, ir0, ir1, e1, ef))(iry))(irx)
    case Nt.Op.add{}:
      on.wd(Nu.n16(), x, u => Nt.Op.calc(Nt.Op.add{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 =>
          on.wd(Nu.n16(), y, v => Nt.Op.calc(Nt.Op.add{}, Nt.Wd.num{a}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.add{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            m => e1 => ir1 => with.fit(Nt.Op.add{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nat.add(m, a)}, r, e1, ef, ef0 => Ot.o.add(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, m, ir0, ir1, ef0)))(iry))(irx)
    case Nt.Op.sub{}:
      on.wd(Nu.n16(), x, u => Nt.Op.calc(Nt.Op.sub{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 =>
          on.wd(Nu.n16(), y, v => Nt.Op.calc(Nt.Op.sub{}, Nt.Wd.num{a}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.sub{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            m => e1 => ir1 => Ot.o.sub(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, m, r, ir0, ir1, e1, ef))(iry))(irx)
    case Nt.Op.half{}:
      on.wd(Nu.n16(), x, u => Nt.Op.calc(Nt.Op.half{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.half{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 => with.fit(Nt.Op.half{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nt.Nat.half(a)}, r, e0, ef, ef0 => Ot.o.half(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, ir0, ef0)))(irx)
    case Nt.Op.words{}:
      on.wd(Nu.n16(), x, u => Nt.Op.calc(Nt.Op.words{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 => with.fit(Nt.Op.words{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nt.Byte.words(a)}, r, e0, ef, ef0 => Oa.o.words(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, ir0, ef0)))(irx)
    case Nt.Op.slot{}:
      on.wd(15n, x, u => Nt.Op.calc(Nt.Op.slot{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 =>
          on.wd(Nu.n16(), y, v => Nt.Op.calc(Nt.Op.slot{}, Nt.Wd.adr{a}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.slot{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            m => e1 => ir1 => with.fit(Nt.Op.slot{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.slot{a, m}, r, e1, ef, ef0 => Ot.o.slot(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, m, ir0, ir1, ef0)))(iry))(irx)
    case Nt.Op.left{}:
      on.wd(Nu.n17(), x, u => Nt.Op.calc(Nt.Op.left{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => s => k => u => e0 => ir0 =>
          on.succ.nat(k, r, k0 => Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k0, u}, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), k0 => Nt.Op.calc(Nt.Op.left{}, Nt.Wd.arr{a, s, k0, u}, y), e0, {==},
            p => ep => ir1 => with.fit(Nt.Op.left{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.arr{a, s, p, False{}}, r, ep, ef, ef0 => Oa.o.left(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, s, p, u, ir1, ef0)))(ir0))(irx)
    case Nt.Op.right{}:
      on.wd(Nu.n17(), x, u => Nt.Op.calc(Nt.Op.right{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => s => k => u => e0 => ir0 =>
          on.succ.nat(k, r, k0 => Re.Is(Re.Nums{ps, ls, ms}, Nt.Wd.arr{a, s, k0, u}, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), k0 => Nt.Op.calc(Nt.Op.right{}, Nt.Wd.arr{a, s, k0, u}, y), e0, {==},
            p => ep => ir1 => with.fit(Nt.Op.right{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.arr{a, Nat.add(Nt.Flat.size(p), s), p, False{}}, r, ep, ef, ef0 => Oa.o.right(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, s, p, u, ir1, ef0)))(ir0))(irx)
    case Nt.Op.from{}:
      on.wd(Nu.n17(), x, u => Nt.Op.calc(Nt.Op.from{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => s => k => u => e0 => ir0 => with.fit(Nt.Op.from{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{s}, r, e0, ef, ef0 => Oa.o.from(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, s, k, u, ir0, ef0)))(irx)
    case Nt.Op.count{}:
      on.wd(Nu.n17(), x, u => Nt.Op.calc(Nt.Op.count{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => s => k => u => e0 => ir0 => with.eq(Nt.Op.count{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Number.wd(Nt.Number.u32{U.U(Nt.Flat.size(k))}), r, e0, Oa.o.count(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, s, k, u, ir0)))(irx)
    case Nt.Op.arr{}:
      on.wd(15n, x, u => Nt.Op.calc(Nt.Op.arr{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 =>
          on.wd(Nu.n16(), y, v => Nt.Op.calc(Nt.Op.arr{}, Nt.Wd.adr{a}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            m => e1 => ir1 => Oa.o.arr(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, m, r, ir0, ir1, e1, ef))(iry))(irx)
    case Nt.Op.num{}:
      on.wd(9n, x, u => Nt.Op.calc(Nt.Op.num{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.num{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        w => e0 => ir0 => with.fit(Nt.Op.num{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{U32.to_nat(U32{w})}, r, e0, ef, ef0 => Ot.o.num(ps, ls, ms, rx, ry, xl, xh, yl, yh, w, ir0, ef0)))(irx)
    case Nt.Op.mul{}:
      on.wd(Nu.n16(), x, u => Nt.Op.calc(Nt.Op.mul{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        a => e0 => ir0 =>
          on.wd(Nu.n16(), y, v => Nt.Op.calc(Nt.Op.mul{}, Nt.Wd.num{a}, v), v => Re.Is(Re.Nums{ps, ls, ms}, v, yl, yh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.mul{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, e0, {==},
            m => e1 => ir1 => with.fit(Nt.Op.mul{}, Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nat.mul(m, a)}, r, e1, ef, ef0 => Ot.o.mul(ps, ls, ms, rx, ry, xl, xh, yl, yh, a, m, ir0, ir1, ef0)))(iry))(irx)
    case Nt.Op.u32_of_num{}:
      on.wd(Nu.n16(), x, u => Nt.Op.calc(Nt.Op.u32_of_num{}, u, y), u => Re.Is(Re.Nums{ps, ls, ms}, u, xl, xh) -> Ob.CalcOk(Cd.Op.calc(Nt.Op.u32_of_num{}, rx, ry), Re.Nums{ps, ls, ms}, rx, ry, xl, xh, yl, yh, r), r, ec, {==},
        m => e0 => ir0 => Ot.o.u32_of_num(ps, ls, ms, rx, ry, xl, xh, yl, yh, m, r, ir0, e0))(irx)
    case Nt.Op.share{}: Ot.o.share(ps, ls, ms, rx, ry, xl, xh, yl, yh, x, r, irx, ec)
    case Nt.Op.keep{}: Ot.o.keep(ps, ls, ms, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec)
    case Nt.Op.own{}: Ot.o.own(ps, ls, ms, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec)
    case Nt.Op.fresh{}: Ot.o.fresh(ps, ls, ms, rx, ry, xl, xh, yl, yh, x, r, irx, ec)

def op(+o: Nt.Op, n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  +hb: Ob.BoolLabels(n),
  irx: Re.Is(n, x, xl, xh),
  iry: Re.Is(n, y, yl, yh),
  +erun: {Nt.Op.run(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(o, rx, ry), n, rx, ry, xl, xh, yl, yh, r):
  match n:
    case Re.Nums{+ps, +ls, +ms}:
      +p = Fit.calc(o, x, y, r, erun)
      +ec = K.p2.fst({Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}, p)
      +ef = K.p2.snd({Nt.Op.calc(o, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}, p)
      op.calc(o, ps, ls, ms, rx, ry, xl, xh, yl, yh, x, y, r, hb, irx, iry, ec, ef)
