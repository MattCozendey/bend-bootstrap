# arr_shape.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/arr_shape.bend as Me0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ./plain_arr_row.bend as Aw0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ./plain_gc_spec.bend as Sp0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M

def Scalar.test(+own9: Ow.Own, +x: Nt.Wd) -> Maybe<&2, Bool>:
  Gv9.State.test(own9, Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(0n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), [x])

def scalar.test(+own9: Ow.Own, x: Nt.Wd, h: Me0.Value(x)) -> {Scalar.test(own9, x) == Some{Bool.not(A.Wd.is_scalar(x))} : Maybe<&2, Bool>}:
  Nv.wd.at.f2(0n, Nu.n17(), K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), x,
    u => Bool.pick(K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), Me0.Sort.is_value(Nt.Wd.sort(u)), (Scalar.test(own9, u), Some{Bool.not(A.Wd.is_scalar(u))}), (None{}, None{})),
    u => +v = Bool.pick(Maybe<&2, Bool>, Me0.Sort.is_value(Nt.Wd.sort(u)), Some{Bool.not(A.Wd.is_scalar(u))}, None{}); (v, v),
    u => r => Me0.Value(u) -> {Bool.pick(K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), Me0.Sort.is_value(Nt.Wd.sort(u)), (Scalar.test(own9, u), Some{Bool.not(A.Wd.is_scalar(u))}), (None{}, None{})) == r : K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>)} -> {Scalar.test(own9, u) == Some{Bool.not(A.Wd.is_scalar(u))} : Maybe<&2, Bool>},
    +u => hv => eq =>
      +iv = {Equal.cong(Nt.Sort, Bool, s => Me0.Sort.is_value(s), Nt.Wd.sort(u), Nt.Sort.value{}, hv) : {Me0.Sort.is_value(Nt.Wd.sort(u)) == True{} : Bool}}
      +e = {(%iv : {Bool.pick(K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), _, (Scalar.test(own9, u), Some{Bool.not(A.Wd.is_scalar(u))}), (None{}, None{})) == (Bool.pick(Maybe<&2, Bool>, _, Some{Bool.not(A.Wd.is_scalar(u))}, None{}), Bool.pick(Maybe<&2, Bool>, _, Some{Bool.not(A.Wd.is_scalar(u))}, None{})) : K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>)}; eq) : {(Scalar.test(own9, u), Some{Bool.not(A.Wd.is_scalar(u))}) == (Some{Bool.not(A.Wd.is_scalar(u))}, Some{Bool.not(A.Wd.is_scalar(u))}) : K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>)}}
      Equal.cong(K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), Maybe<&2, Bool>, p => K.p2.fst(Maybe<&2, Bool>, Maybe<&2, Bool>, p), (Scalar.test(own9, u), Some{Bool.not(A.Wd.is_scalar(u))}), (Some{Bool.not(A.Wd.is_scalar(u))}, Some{Bool.not(A.Wd.is_scalar(u))}), e),
    {==},
    +_ => \{True: +_ => +_ => _ => _ => {==}; False: +_ => +_ => _ => _ => {==}},
    +a => +_ => +_ => +_ => _ => _ =>
      (%Equal.sym(Bool, Nt.Nat.fits8(a) && False{}, False{}, Me0.and.false(Nt.Nat.fits8(a))) : {Some{True{}} == Some{Bool.not(_)} : Maybe<&2, Bool>}; {==}))(h, {==})

def Inside(+own9: Ow.Own, +s: Nt.State, t: Nt.Cell, +a: Nat) -> Data:
  match t:
    case Nt.Cell.ctor{_, +r}:
      Hp.Ex(List<&2, Nt.Wd>, w => Sp.And(Sp.And(Sp.Le(1n, r), {Nt.Nat.fits(r) == True{} : Bool}), Sp.And({Nv.Wds.length(w) == r : Nat}, Sp.And(Sp.And(Sp.Le(2n, a), {Nt.Nat.fits(a) == True{} : Bool}), Sp.And(Aw0.Cells(own9, s, w, a), Me0.Values(w))))))
    case _:
      Unit

def Known(+own9: Ow.Own, +s: Nt.State, +v: Nt.Wd) -> Data:
  Sp.Alt({A.Wd.is_scalar(v) == True{} : Bool}, Hp.Ex(Nt.Cell, t => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({v == Nt.Wd.ptr{t, True{}, a, o} : Nt.Wd}, Inside(own9, s, t, a))))))

def Elem(+own9: Ow.Own, +s: Nt.State, +v: Nt.Wd, +t: A.Sh, +w: List<&2, Nt.Wd>) -> Data:
  Sp.Alt(Sp.And({t == A.Sh.one() : A.Sh}, {w == [v] : List<&2, Nt.Wd>}), Hp.Ex(List<&2, Word(8n)>, k => Hp.Ex(Nat, r => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({t == A.Sh{k, r, True{}} : A.Sh}, Sp.And({v == Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, o} : Nt.Wd}, Aw0.Cells(own9, s, w, a))))))))

def Element(+own9: Ow.Own, +s: Nt.State, +v: Nt.Wd, +t: A.Sh, +w: List<&2, Nt.Wd>) -> Data:
  Sp.And(Elem(own9, s, v, t, w), Sp.And(Aw0.Val(own9, s, v, w), Sp.And(A.Sh.fine(t), A.Row.is(A.Sh.r(t), w))))

def Fine.run(+own9: Ow.Own, +k: Nat, +v: Nt.Wd, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.fine()}, [v, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs)

def fine.end(+own9: Ow.Own, s: Nt.State, +q: Nat, +v: Nt.Wd, +r: Nat, +fs: List<&2, Nt.Fun>, +found: Me0.Fine.found(fs)) -> {Fine.run(own9, 1n+q, v, r, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.fine(), q, [v, Nt.Wd.num{r}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(r, r), True{}, K.eq.refl(r)), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def Load(+own9: Ow.Own, +s: Nt.State, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +x: Nt.Wd) -> Data:
  {Gv9.State.exp(own9, s, Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.L(1n)), 0n}, [Nt.Wd.ptr{t, True{}, a, ou}, Nt.Wd.num{i}, Nt.Wd.num{r}]) == Some{x} : Maybe<&2, Nt.Wd>}

def load(+own9: Ow.Own, s: Nt.State, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +x: Nt.Wd, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fi: {Nt.Nat.fits(Nat.add(i, a)) == True{} : Bool}, h: {Gv9.State.at(own9, s, Nat.add(i, a)) == Some{x} : Maybe<&2, Nt.Wd>}) -> Load(own9, s, t, a, ou, i, r, x):
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, True{}, a, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{i}}), Some{Nt.Wd.adr{Nat.add(i, a)}},
        Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, True{}, a, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{i}}, Nt.Wd.adr{a}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, a)}}, O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa), {==}, Ao.plus(a, i, Nat.add(i, a), {==}, fi))) :
        {Gv9.Exp.load.run(own9, m, pages, _, 0n) == Some{x} : Maybe<&2, Nt.Wd>}
      h

def not.yes(+own9: Ow.Own, -b: Bool, +x: Nt.Wd, e: {A.Wd.is_scalar(x) == b : Bool}, h: Me0.Value(x)) -> {Scalar.test(own9, x) == Some{Bool.not(b)} : Maybe<&2, Bool>}:
  %e : {Scalar.test(own9, x) == Some{Bool.not(_)} : Maybe<&2, Bool>}
  scalar.test(own9, x, h)

def fine.no(+own9: Ow.Own, s: Nt.State, +q: Nat, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +x: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Fine.found(fs), +ne: {Nat.is_eq(i, r) == False{} : Bool}, +l: Load(own9, s, t, a, ou, i, r, x), +h: {Scalar.test(own9, x) == Some{True{}} : Maybe<&2, Bool>}) ->
  {Fine.run(own9, 1n+q, Nt.Wd.ptr{t, True{}, a, ou}, i, r, s, fs) == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.fine(), q, [Nt.Wd.ptr{t, True{}, a, ou}, Nt.Wd.num{i}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.none{}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, r), False{}, ne), (x, (l, Inl{(h, (Nt.Wd.none{}, ({==}, {==})))})))}, {==})

def fine.yes(+own9: Ow.Own, s: Nt.State, +q: Nat, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +x: Nt.Wd, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: Me0.Fine.found(fs), +ne: {Nat.is_eq(i, r) == False{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +l: Load(own9, s, t, a, ou, i, r, x),
  +h: {Scalar.test(own9, x) == Some{False{}} : Maybe<&2, Bool>}, g: {Fine.run(own9, q, Nt.Wd.ptr{t, True{}, a, ou}, 1n+i, r, s, fs) == u : Nt.Res}) -> {Fine.run(own9, 1n+q, Nt.Wd.ptr{t, True{}, a, ou}, i, r, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +v = {Nt.Wd.ptr{t, True{}, a, ou} : Nt.Wd}
      D0.fun.run(own9, Rt.Fun.array.fine(), q, [v, Nt.Wd.num{i}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, r), False{}, ne), (x, (l, Inr{(h, ([v, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], (Ao.cons(Some{v}, v, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]}), [Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
            Ao.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Nt.Wd.num{1n+i}, Some{[Nt.Wd.num{r}]}, [Nt.Wd.num{r}], Ao.add(i, 1n, 1n+i, {==}, fi), {==})), g)))})))}, {==})

def fine.next(+own9: Ow.Own, +q: Nat, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +x: Nt.Wd, +rest: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Fine.found(fs), +ne: {Nat.is_eq(i, r) == False{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +l: Load(own9, s, t, a, ou, i, r, x), +val: Me0.Value(x),
  h: Me0.Fined(rest, s, Fine.run(own9, q, Nt.Wd.ptr{t, True{}, a, ou}, 1n+i, r, s, fs)), k: Ae.Known(A.Wd.is_scalar(x))) -> Me0.Fined(Con{x, rest}, s, Fine.run(own9, 1n+q, Nt.Wd.ptr{t, True{}, a, ou}, i, r, s, fs)):
  match h k:
    case _ Inr{e}:
      Inr{fine.no(own9, s, q, t, a, ou, i, r, x, fs, found, ne, l, not.yes(own9, False{}, x, e, val))}
    case Inl{Tuple{g, f}} Inl{+e}:
      Inl{(fine.yes(own9, s, q, t, a, ou, i, r, x, fs, Nt.Res.ret{Nt.Wd.num{0n}, s}, found, ne, fi, l, not.yes(own9, True{}, x, e, val), g), (e, f))}
    case Inr{g} Inl{+e}:
      Inr{fine.yes(own9, s, q, t, a, ou, i, r, x, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, ne, fi, l, not.yes(own9, True{}, x, e, val), g)}

def fine.run(+own9: Ow.Own, k: Nat, w: List<&2, Nt.Wd>, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Fine.found(fs), +fa: {Nt.Nat.fits(a) == True{} : Bool}, +sum: {Nat.add(Nv.Wds.length(w), i) == r : Nat}, +most: Sp.Le(r, Sl.Row.most()),
  +cells: Aw0.Cells(own9, s, w, Nat.add(i, a)), +vals: Me0.Values(w), +steps: Sp.Le(1n+Nv.Wds.length(w), k)) -> Me0.Fined(w, s, Fine.run(own9, k, Nt.Wd.ptr{t, True{}, a, ou}, i, r, s, fs)):
  match k w cells vals:
    case 0n +w0 _ _:
      K.ff(Me0.Fined(w0, s, Fine.run(own9, 0n, Nt.Wd.ptr{t, True{}, a, ou}, i, r, s, fs)), steps)
    case 1n+(+q) Nil{} _ _:
      %sum : Me0.Fined(Nil{}, s, Fine.run(own9, 1n+q, Nt.Wd.ptr{t, True{}, a, ou}, i, _, s, fs))
      Inl{(fine.end(own9, s, q, Nt.Wd.ptr{t, True{}, a, ou}, i, fs, found), Unit{})}
    case 1n+(+q) Con{+x, +rest} Tuple{Tuple{+fi, +has}, +more} Tuple{+val, vs}:
      +n = Nv.Wds.length(rest)
      +le = {L.le.eq(1n+Nat.add(n, i), r, sum) : Sp.Le(1n+Nat.add(n, i), r)}
      +ir = {L.lin([i, r, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (le, Unit{}), {==}) : Sp.Le(1n+i, r)}
      fine.next(own9, q, t, a, ou, i, r, x, rest, s, fs, found, M.ne.lt(i, r, ir), Ft.fits.le(1n+i, 8, K.le.trans(1n+i, r, 8n, ir, most)), load(own9, s, t, a, ou, i, r, x, fa, fi, has), val,
        fine.run(own9, q, rest, t, a, ou, 1n+i, r, s, fs, found, fa, Equal.trans(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), r, K.add.succ(n, i), sum), most, more, vs, steps), Ae.known(A.Wd.is_scalar(x)))

def Shape.run(+own9: Ow.Own, +k: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.shape()}, [v], s, fs)

def Shaped(+own9: Ow.Own, +s: Nt.State, +v: Nt.Wd, +u: Nt.Res) -> Data:
  Sp.Alt({u == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}, Hp.Ex(A.Sh, t => Hp.Ex(Nat, b => Hp.Ex(List<&2, Nt.Wd>, w => Sp.And({u == Nt.Res.ret{A.Sh.word(t, b, Nt.Wd.u(v)), s} : Nt.Res}, Element(own9, s, v, t, w))))))

def shape.one(+own9: Ow.Own, s: Nt.State, +q: Nat, +v: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, +np: Me0.Ptr.no(v)) -> {Shape.run(own9, 1n+q, v, s, fs) == Nt.Res.ret{Rt.Shape.one(), s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.shape(), q, [v], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Rt.Shape.one(), Nt.State{m, gs, pages, max, oks}}, found, {==}, Inr{(np, (Rt.Shape.one(), ({==}, {==})))}, {==})

def shape.no(+own9: Ow.Own, s: Nt.State, +q: Nat, +t: Nt.Cell, +a: Nat, +ou: Bool, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, +nc: {Nt.Test.run(Nt.Test.is_ctor{}, Nt.Wd.ptr{t, True{}, a, ou}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Shape.run(own9, 1n+q, Nt.Wd.ptr{t, True{}, a, ou}, s, fs) == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.shape(), q, [Nt.Wd.ptr{t, True{}, a, ou}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.none{}, Nt.State{m, gs, pages, max, oks}}, found, {==}, Inl{({==}, Inr{(nc, (Nt.Wd.none{}, ({==}, {==})))})}, {==})

def shape.ctor(+own9: Ow.Own, s: Nt.State, +q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, h: D0.Does(own9, Me0.Shape.rest(), q, [Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}], s, fs, u)) ->
  {Shape.run(own9, 1n+q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D0.fun.run(own9, Rt.Fun.array.shape(), q, [Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}], Nt.State{m, gs, pages, max, oks}, fs, u, found, {==}, Inl{({==}, Inl{({==}, h)})}, {==})

def rest.more(+own9: Ow.Own, s: Nt.State, +q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool, +fs: List<&2, Nt.Fun>, +fr: {Nt.Nat.fits(r) == True{} : Bool}, +gt: Sp.Le(9n, r)) -> D0.Does(own9, Me0.Shape.rest(), q, [Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}], s, fs, Nt.Res.ret{Nt.Wd.none{}, s}):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{(Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.num{Sl.Row.most()}}, Me0.Width(k, r, a, ou), Nt.Wd.num{Sl.Row.most()}, Nt.Wd.num{r}, Some{True{}}, {==}, O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), fr), O.some(Bool, Nat.is_lt(8n, r), True{}, K.le.lt(8n, r, gt))), (Nt.Wd.none{}, ({==}, {==})))}

def rest.few(+own9: Ow.Own, s: Nt.State, +q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +x: Nt.Wd, +fr: {Nt.Nat.fits(r) == True{} : Bool}, +le: Sp.Le(r, 8n), +run: {Fine.run(own9, q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, 0n, r, s, fs) == Nt.Res.ret{x, s} : Nt.Res},
  h: D0.Does(own9, Rt.If1(Nt.Test.none{}, Rt.L(1n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.ret{Rt.L(0n)}), q, [Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, x], s, fs, u)) -> D0.Does(own9, Me0.Shape.rest(), q, [Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}], s, fs, u):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +v = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou} : Nt.Wd}
      +w = {O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), fr) : {Me0.Width(k, r, a, ou) == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}}
      Inr{(Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.num{Sl.Row.most()}}, Me0.Width(k, r, a, ou), Nt.Wd.num{Sl.Row.most()}, Nt.Wd.num{r}, Some{False{}}, {==}, w, O.some(Bool, Nat.is_lt(8n, r), False{}, O.not.lt(8n, r, le))),
        ([v, Nt.Wd.num{0n}, Nt.Wd.num{r}], (x, (Nt.State{m, gs, pages, max, oks}, (Ao.cons(Some{v}, v, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Me0.Width(k, r, a, ou), Some{Nil{}})), [Nt.Wd.num{0n}, Nt.Wd.num{r}], {==},
            Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Me0.Width(k, r, a, ou), Some{Nil{}}), [Nt.Wd.num{r}], {==}, Ao.cons(Me0.Width(k, r, a, ou), Nt.Wd.num{r}, Some{Nil{}}, Nil{}, w, {==}))), (run, h))))))}

def last.none(+own9: Ow.Own, s: Nt.State, +q: Nat, +v: Nt.Wd, +fs: List<&2, Nt.Fun>) -> D0.Does(own9, Rt.If1(Nt.Test.none{}, Rt.L(1n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.ret{Rt.L(0n)}), q, [v, Nt.Wd.none{}], s, fs, Nt.Res.ret{Nt.Wd.none{}, s}):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}

def last.some(+own9: Ow.Own, s: Nt.State, +q: Nat, +v: Nt.Wd, +fs: List<&2, Nt.Fun>) -> D0.Does(own9, Rt.If1(Nt.Test.none{}, Rt.L(1n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.ret{Rt.L(0n)}), q, [v, Nt.Wd.num{0n}], s, fs, Nt.Res.ret{v, s}):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inr{({==}, (v, ({==}, {==})))}

def shape.fine(+own9: Ow.Own, +q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, +fr: {Nt.Nat.fits(r) == True{} : Bool}, +one: Sp.Le(1n, r), +le: Sp.Le(r, 8n),
  +len: {Nv.Wds.length(w) == r : Nat}, +lo: Sp.And(Sp.Le(2n, a), {Nt.Nat.fits(a) == True{} : Bool}), +cells: Aw0.Cells(own9, s, w, a), h: Me0.Fined(w, s, Fine.run(own9, q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, 0n, r, s, fs))) -> Shaped(own9, s, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, Shape.run(own9, 1n+q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, s, fs)):
  match h:
    case Inr{+g}:
      Inl{shape.ctor(own9, s, q, k, r, a, ou, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, rest.few(own9, s, q, k, r, a, ou, fs, Nt.Res.ret{Nt.Wd.none{}, s}, Nt.Wd.none{}, fr, le, g, last.none(own9, s, q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, fs)))}
    case Inl{Tuple{+g, f}}:
      +v = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou} : Nt.Wd}
      Inr{(A.Sh{k, r, True{}}, (a, (w, ((%Me0.word.ptr(k, r, a, ou) : {Shape.run(own9, 1n+q, v, s, fs) == Nt.Res.ret{_, s} : Nt.Res}; shape.ctor(own9, s, q, k, r, a, ou, fs, Nt.Res.ret{v, s}, found, rest.few(own9, s, q, k, r, a, ou, fs, Nt.Res.ret{v, s}, Nt.Wd.num{0n}, fr, le, g, last.some(own9, s, q, v, fs)))),
        (Inr{(k, (r, (a, (ou, ({==}, ({==}, cells))))))}, (Inr{(Nt.Cell.ctor{k, r}, (True{}, (a, (ou, ({==}, (lo, cells))))))}, (Inr{({==}, (one, le))}, (len, f))))))))}

def shape.few(+own9: Ow.Own, +q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Me0.Shape.found(fs), +fr: {Nt.Nat.fits(r) == True{} : Bool}, +one: Sp.Le(1n, r), +len: {Nv.Wds.length(w) == r : Nat}, +lo: Sp.And(Sp.Le(2n, a), {Nt.Nat.fits(a) == True{} : Bool}),
  +cells: Aw0.Cells(own9, s, w, a), vals: Me0.Values(w), +steps: Sp.Le(9n, q), h: Sp.Alt(Sp.Le(r, 8n), Sp.Le(9n, r))) -> Shaped(own9, s, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, Shape.run(own9, 1n+q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, s, fs)):
  match found h:
    case Tuple{+f1, _} Inr{+gt}:
      Inl{shape.ctor(own9, s, q, k, r, a, ou, fs, Nt.Res.ret{Nt.Wd.none{}, s}, f1, rest.more(own9, s, q, k, r, a, ou, fs, fr, gt))}
    case Tuple{+f1, f2} Inl{+le}:
      +n = Nv.Wds.length(w)
      shape.fine(own9, q, k, r, a, ou, w, s, fs, f1, fr, one, le, len, lo, cells, fine.run(own9, q, w, Nt.Cell.ctor{k, r}, a, ou, 0n, r, s, fs, f2, L.snd(Sp.Le(2n, a), {Nt.Nat.fits(a) == True{} : Bool}, lo), Equal.trans(Nat, Nat.add(n, 0n), n, r, K.add.zero(n), len), le, cells, vals,
        (%Equal.sym(Nat, n, r, len) : Sp.Le(1n+_, q); L.lin([r, q], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.V{0n}, L.C{8n}}, L.F{L.C{9n}, L.V{1n}}], (le, (steps, Unit{})), {==}))))

def shape.cell(+own9: Ow.Own, +q: Nat, t: Nt.Cell, +a: Nat, +ou: Bool, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Me0.Shape.found(fs), +steps: Sp.Le(9n, q), +h: Inside(own9, s, t, a)) -> Shaped(own9, s, Nt.Wd.ptr{t, True{}, a, ou}, Shape.run(own9, 1n+q, Nt.Wd.ptr{t, True{}, a, ou}, s, fs)):
  match t found h:
    case Nt.Cell.ctor{+k, +r} fo Tuple{+w, Tuple{Tuple{+one, +fr}, Tuple{+len, Tuple{+lo, Tuple{+cells, +vals}}}}}:
      shape.few(own9, q, k, r, a, ou, w, s, fs, fo, fr, one, len, lo, cells, vals, steps, M.le.or(r, 8n))
    case Nt.Cell.pair{+z} Tuple{+f1, _} _:
      Inl{shape.no(own9, s, q, Nt.Cell.pair{z}, a, ou, fs, f1, {==})}
    case Nt.Cell.con{} Tuple{+f1, _} _:
      Inl{shape.no(own9, s, q, Nt.Cell.con{}, a, ou, fs, f1, {==})}
    case Nt.Cell.fun{} Tuple{+f1, _} _:
      Inl{shape.no(own9, s, q, Nt.Cell.fun{}, a, ou, fs, f1, {==})}
    case Nt.Cell.exp{} Tuple{+f1, _} _:
      Inl{shape.no(own9, s, q, Nt.Cell.exp{}, a, ou, fs, f1, {==})}
    case Nt.Cell.frame{} Tuple{+f1, _} _:
      Inl{shape.no(own9, s, q, Nt.Cell.frame{}, a, ou, fs, f1, {==})}

def shape.run(+own9: Ow.Own, k: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Me0.Shape.found(fs), +steps: Sp.Le(10n, k), +h: Known(own9, s, v)) -> Shaped(own9, s, v, Shape.run(own9, k, v, s, fs)):
  match k h:
    case 0n _:
      K.ff(Shaped(own9, s, v, Shape.run(own9, 0n, v, s, fs)), steps)
    case 1n+(+q) Inl{+sc}:
      Inr{(A.Sh.one(), (0n, ([v], ((%Equal.sym(Bool, Nt.Wd.u(v), False{}, Me0.scalar.u(v, sc)) : {Shape.run(own9, 1n+q, v, s, fs) == Nt.Res.ret{A.Sh.word(A.Sh.one(), 0n, _), s} : Nt.Res}; shape.one(own9, s, q, v, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, Me0.Fine.found(fs), found), Me0.scalar.ptr(v, sc))), (Inl{({==}, {==})}, (Inl{(Me0.scalar.ptr(v, sc), {==})}, (Inl{{==}}, ({==}, (sc, Unit{})))))))))}
    case 1n+(+q) Inr{Tuple{+t, Tuple{+a, Tuple{+ou, Tuple{+e, +i}}}}}:
      %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, True{}, a, ou}, e) : Shaped(own9, s, _, Shape.run(own9, 1n+q, _, s, fs))
      shape.cell(own9, q, t, a, ou, s, fs, found, steps, i)
