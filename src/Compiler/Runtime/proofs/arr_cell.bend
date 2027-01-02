# arrays: Rt.array.cell and Rt.array.get
# ======================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_shape.bend as Ash

# Rt.array.cell
# -------------

def Cell.run(+k: Nat, +t: Nt.Wd, +e: Nat, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.cell()}, [t, Nt.Wd.adr{e}, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs)

def Cell.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.cell()}) == Some{Rt.Fun.array.cell()} : Maybe<&2, Nt.Fun>}

# the state whose next cell is at h
def St(m: List<&2, Nt.Wd>, h: Nat, gs: List<&2, Nt.Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>) -> Nt.State:
  Nt.State{m, Con{Nt.Wd.adr{h}, gs}, pages, max, oks}

def Words(+pages: Nat) -> Nat:
  Nat.mul(pages, Nt.Page.words())

def place.to(-x: Maybe<&2, Nt.Wd>, +y: Nat, h: {x == Some{Nt.Wd.adr{y}} : Maybe<&2, Nt.Wd>}) -> {Nt.Wd.plus(x, 0n) == Some{y} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.adr{y}}, h) : {Nt.Wd.plus(_, 0n) == Some{y} : Maybe<&2, Nat>}
  {==}

def store.to(-b: Bool, -c: Bool, +y: Nat, +v: Nt.Wd, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, e: {b == True{} : Bool}, g: {c == False{} : Bool}) ->
  {Nt.State.store.if(b && Bool.not(c), y, v, m, Con{Nt.Wd.adr{h}, gs}, pages, max, oks) == Some{St(Nt.Wds.set(m, y, v), h, gs, pages, max, oks)} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, b, True{}, e) : {Nt.State.store.if(_ && Bool.not(c), y, v, m, Con{Nt.Wd.adr{h}, gs}, pages, max, oks) == Some{St(Nt.Wds.set(m, y, v), h, gs, pages, max, oks)} : Maybe<&2, Nt.State>}
  %Equal.sym(Bool, c, False{}, g) : {Nt.State.store.if(Bool.not(_), y, v, m, Con{Nt.Wd.adr{h}, gs}, pages, max, oks) == Some{St(Nt.Wds.set(m, y, v), h, gs, pages, max, oks)} : Maybe<&2, Nt.State>}
  {==}

# LAW: the loop puts the words w, which are at e from i on, in a cell at h
def cell.run(k: Nat, w: List<&2, Nt.Wd>, +u: List<&2, Word(8n)>, +d: Bool, +o: Bool, +b: Nat, +e: Nat, +i: Nat, +r: Nat, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Cell.found(fs),
  +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +cm: Ft.Cap(Sp.Pages.most(), Words(pages)), +sum: {Nat.add(List.length(&2, Nt.Wd, w), i) == r : Nat}, +hi: Sp.Le(Nat.add(r, e), A.Flat.end(f)), +lo: Sp.Le(2n, h),
  +some: Sp.Le(1n, r), +room: Sp.Le(Nat.add(r, h), Words(pages)), +in: A.Row.in(w, Nt.Flat.ws(f), Nat.add(i, e)), +steps: Sp.Le(1n+List.length(&2, Nt.Wd, w), k)) ->
  {Cell.run(k, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, e, i, r, St(m, h, gs, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, St(Nt.Mem.put(w, m, Nat.add(i, h)), Nat.add(r, h), gs, pages, max, oks)} : Nt.Res}:
  match k w in:
    case 0n +w0 _:
      K.ff({Cell.run(0n, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, e, i, r, St(m, h, gs, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, St(Nt.Mem.put(w0, m, Nat.add(i, h)), Nat.add(r, h), gs, pages, max, oks)} : Nt.Res}, steps)
    case 1n+(+q) Nil{} _:
      %Equal.sym(Nat, i, r, sum) : {Cell.run(1n+q, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, e, _, r, St(m, h, gs, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, St(m, Nat.add(r, h), gs, pages, max, oks)} : Nt.Res}
      D.fun.run(Rt.Fun.array.cell(), q, [Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, Nt.Wd.adr{e}, Nt.Wd.num{r}, Nt.Wd.num{r}], St(m, h, gs, pages, max, oks), fs, Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, St(m, Nat.add(r, h), gs, pages, max, oks)}, found, {==}, Inl{(O.some(Bool, Nat.is_eq(r, r), True{}, K.eq.refl(r)), (Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, (Ao.op.at(Nt.Op.fresh{}, Nt.Exp.op.run(Nt.Op.move{}, Some{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}}, Some{Nt.Wd.adr{h}}), Some{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}}, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, o}, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, Some{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}}, O.fit.yes(Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, o}, Nt.Nat.fits8(h), Ft.eight(h, Words(pages), cm, K.le.trans(1n+h, Nat.add(r, h), Words(pages), L.le([r, h], [L.F{L.C{1n}, L.V{0n}}], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, (some, {==})), room))), {==}, O.fit.yes(Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, Nt.Nat.fits8(h), Ft.eight(h, Words(pages), cm, K.le.trans(1n+h, Nat.add(r, h), Words(pages), L.le([r, h], [L.F{L.C{1n}, L.V{0n}}], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, (some, {==})), room)))), (Nt.Wd.adr{Nat.add(r, h)}, (Ao.plus(h, r, Nat.add(r, h), {==}, Ft.below(Nat.add(r, h), Words(pages), cm, room)), (Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, ({==}, {==})))))))})
    case 1n+(+q) Con{+v, +rest} Tuple{+has, +more}:
      +n = List.length(&2, Nt.Wd, rest)
      +end = A.Flat.end(f)
      +y = Nat.add(i, h)
      +m2 = Nt.Wds.set(m, y, v)
      +le = {L.eq.le(1n+Nat.add(n, i), r, sum) : Sp.Le(1n+Nat.add(n, i), r)}
      +ir = {L.le([i, r, n], [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (le, {==})) : Sp.Le(1n+i, r)}
      +s = {St(m, h, gs, pages, max, oks) : Nt.State}
      +end2 = A.Flat.end(f)
      +y2 = Nat.add(i, h)
      +ae = {Ao.plus(e, i, Nat.add(i, e), {==}, Ft.below(Nat.add(i, e), end2, c, K.le.trans(Nat.add(i, e), 1n+Nat.add(i, e), end2, L.le.up(1n, Nat.add(i, e)), L.le([i, e, r, end], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, (ir, (hi, {==})))))) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{e}, Nt.Wd.num{i}) == Some{Nt.Wd.adr{Nat.add(i, e)}} : Maybe<&2, Nt.Wd>}}
      +ah = {Ao.plus(h, i, y2, {==}, Ft.below(y2, Words(pages), cm, K.le.trans(y2, 1n+y2, Words(pages), L.le.up(1n, y2), L.le([i, h, r, Words(pages)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, (ir, (room, {==})))))) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{h}, Nt.Wd.num{i}) == Some{Nt.Wd.adr{y2}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.array.cell(), q, [Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, Nt.Wd.adr{e}, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs, Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, St(Nt.Mem.put(rest, m2, 1n+y), Nat.add(r, h), gs, pages, max, oks)}, found, {==}, Inr{(O.some(Bool, Nat.is_eq(i, r), False{}, M.ne.lt(i, r, ir)), (v, (Ao.fetch(s, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{e}, Nt.Wd.num{i}), Nat.add(i, e), v, hf, ae, L.le([i, e, r, end], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, (ir, (hi, {==}))), has), (y2, (v, (St(Nt.Wds.set(m, y2, v), h, gs, pages, max, oks), (place.to(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{h}, Nt.Wd.num{i}), y2, ah), ({==}, (store.to(Nt.Mem.has(y2, pages), Nat.is_eq(y2, Nt.Flat.at()), y2, v, h, m, gs, pages, max, oks, K.le.lt(y2, Words(pages), L.le([i, h, r, Words(pages)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, (ir, (room, {==})))), M.ne.gt(y2, 1n, L.le([h, i], [L.F{L.C{2n}, L.V{0n}}], L.C{2n}, L.P{L.V{1n}, L.V{0n}}, (lo, {==})))), ([Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, Nt.Wd.adr{e}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], (Ao.cons(Some{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}}, Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, b, o}, Nt.Wds.cons(Some{Nt.Wd.adr{e}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]})), [Nt.Wd.adr{e}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==}, Ao.cons(Some{Nt.Wd.adr{e}}, Nt.Wd.adr{e}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]}), [Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==}, Ao.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Nt.Wd.num{1n+i}, Some{[Nt.Wd.num{r}]}, [Nt.Wd.num{r}], Ao.add(i, 1n, 1n+i, {==}, Ft.below(1n+i, end2, c, L.le([i, e, r, end], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, (ir, (hi, {==}))))), {==}))), cell.run(q, rest, u, d, o, b, e, 1n+i, r, h, m2, gs, pages, max, oks, f, fs, found, Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), f, M.get.other(m, y, Nt.Flat.at(), v, M.ne.gt(y, 1n, L.le([h, i], [L.F{L.C{2n}, L.V{0n}}], L.C{2n}, L.P{L.V{1n}, L.V{0n}}, (lo, {==})))), hf), c, cm, Equal.trans(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), r, K.add.succ(n, i), sum), hi, lo, some, room, more, steps))))))))))))})

# A new cell
# ----------

# the state has room for the cell of any row
def Roomy(s: Nt.State) -> Data:
  match s:
    case Nt.State{_, +gs, +pages, _, _}:
      Sp.And(Ft.Cap(Sp.Pages.most(), Words(pages)), Hp.Ex(Nat, h => Hp.Ex(List<&2, Nt.Wd>, rest => Sp.And({gs == Con{Nt.Wd.adr{h}, rest} : List<&2, Nt.Wd>}, Sp.And(Sp.Le(2n, h), Sp.Le(Nat.add(Sl.Row.most(), h), Words(pages)))))))

def Good(+w: Nt.Wd) -> Data:
  Sp.And({Nt.Wd.is_data(w) == True{} : Bool}, {Nt.Wd.is_flagged(w) == True{} : Bool})

def fine.good(w: Nt.Wd, h: {A.Wd.is_scalar(w) == True{} : Bool}) -> Good(w):
  match w:
    case Nt.Wd.ctor{_}:
      ({==}, {==})
    case Nt.Wd.lab{_}:
      ({==}, {==})
    case Nt.Wd.rfl{}:
      ({==}, {==})
    case Nt.Wd.nat{_}:
      ({==}, {==})
    case Nt.Wd.word{_, _}:
      ({==}, {==})
    case Nt.Wd.u32{_}:
      ({==}, {==})
    case Nt.Wd.arr{+a, +s, +k, +uw1696}:
      Ash.arr.no(Good(w), Nt.Nat.fits8(a), h)
    case Nt.Wd.ptr{_, True{}, _, _}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.ptr{_, False{}, _, _}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.odd{_}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.opq{}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.nil{}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.fun{_}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.exp{_}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.none{}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.hdr{_, _}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.fwd{_}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.adr{_}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.num{_}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.flat{_, _}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.slot{_, _}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.raw{_}:
      K.ft(Good(w), Equal.sym(Bool, False{}, True{}, h))

def and.yes(-a: Bool, -b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {(_ && b) == True{} : Bool}
  g

def All(+w: List<&2, Nt.Wd>) -> Data:
  Sp.And({Nt.Wd.all_data(w) == True{} : Bool}, {Nt.Wd.all_flagged(w) == True{} : Bool})

def row.all(w: List<&2, Nt.Wd>, h: A.Row.fine(w)) -> All(w):
  match w h:
    case Nil{} _:
      ({==}, {==})
    case Con{+v, +rest} Tuple{a, more}:
      {\{Tuple: a1 => a2 => \{Tuple: b1 => b2 => (and.yes(Nt.Wd.is_data(v), Nt.Wd.all_data(rest), a1, b1), and.yes(Nt.Wd.is_flagged(v), Nt.Wd.all_flagged(rest), a2, b2)); \{}}; \{}} : @a3: Good(v) -> @b3: All(rest) -> All(Con{v, rest})}(fine.good(v, a), row.all(rest, more))

def data.ctor(+u: List<&2, Word(8n)>, +r: Nat, w: List<&2, Nt.Wd>) -> {Nt.Cell.is_data(Nt.Cell.ctor{u, r}, w) == Nt.Wd.all_data(w) : Bool}:
  match w:
    case Nil{}:
      {==}
    case Con{Nt.Wd.ptr{_, _, _, _}, _}:
      {==}
    case Con{Nt.Wd.ctor{_}, _}:
      {==}
    case Con{Nt.Wd.odd{_}, _}:
      {==}
    case Con{Nt.Wd.lab{_}, _}:
      {==}
    case Con{Nt.Wd.rfl{}, _}:
      {==}
    case Con{Nt.Wd.opq{}, _}:
      {==}
    case Con{Nt.Wd.nil{}, _}:
      {==}
    case Con{Nt.Wd.nat{_}, _}:
      {==}
    case Con{Nt.Wd.word{_, _}, _}:
      {==}
    case Con{Nt.Wd.u32{_}, _}:
      {==}
    case Con{Nt.Wd.fun{_}, _}:
      {==}
    case Con{Nt.Wd.exp{_}, _}:
      {==}
    case Con{Nt.Wd.none{}, _}:
      {==}
    case Con{Nt.Wd.hdr{_, _}, _}:
      {==}
    case Con{Nt.Wd.fwd{_}, _}:
      {==}
    case Con{Nt.Wd.adr{_}, _}:
      {==}
    case Con{Nt.Wd.num{_}, _}:
      {==}
    case Con{Nt.Wd.arr{_, _, _, _}, _}:
      {==}
    case Con{Nt.Wd.flat{_, _}, _}:
      {==}
    case Con{Nt.Wd.slot{_, _}, _}:
      {==}
    case Con{Nt.Wd.raw{_}, _}:
      {==}

# the cell that the program would make of the same words
def cell.made(+u: List<&2, Word(8n)>, +w: List<&2, Nt.Wd>, +r: Nat, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +all: All(w), +one: Sp.Le(1n, r), +most: Sp.Le(r, Sl.Row.most()), +lo: Sp.Le(2n, h), +room: Sp.Le(Nat.add(r, h), Words(pages))) ->
  {Nt.State.cell(St(m, h, gs, pages, max, oks), Nt.Cell.ctor{u, r}, w) == Nt.Made{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, True{}, h, True{}}, St(Nt.Mem.put(w, m, h), Nat.add(r, h), gs, pages, max, oks)} : Nt.Made}:
  +n = List.length(&2, Nt.Wd, w)
  +back = {Equal.sym(Nat, n, r, len) : {r == n : Nat}}
  %Equal.sym(Bool, Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Words(pages)) && Nt.Cell.fits(Nt.Cell.ctor{u, r}, n, w), True{}, and.yes(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Words(pages)), Nt.Cell.fits(Nt.Cell.ctor{u, r}, n, w), and.yes(Nat.is_lt(Nt.Flat.at(), h), Nat.is_le(Nat.add(n, h), Words(pages)), K.le.lt(1n, h, lo), (%back : Sp.Le(Nat.add(_, h), Words(pages)); room)), (%{\{Nil: {==}; \{Con: \{Nt.Wd.ptr: _ => _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => _ => {==}; \{Nt.Wd.odd: _ => _ => {==}; \{Nt.Wd.lab: _ => _ => {==}; \{Nt.Wd.rfl: _ => {==}; \{Nt.Wd.opq: _ => {==}; \{Nt.Wd.nil: _ => {==}; \{Nt.Wd.nat: _ => _ => {==}; \{Nt.Wd.word: _ => _ => _ => {==}; \{Nt.Wd.u32: _ => _ => {==}; \{Nt.Wd.fun: _ => _ => {==}; \{Nt.Wd.exp: _ => _ => {==}; \{Nt.Wd.none: _ => {==}; \{Nt.Wd.hdr: _ => _ => _ => {==}; \{Nt.Wd.fwd: _ => _ => {==}; \{Nt.Wd.adr: _ => _ => {==}; \{Nt.Wd.num: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => _ => {==}; \{Nt.Wd.slot: _ => _ => _ => {==}; \{Nt.Wd.raw: _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{}}} : @w2: List<&2, Nt.Wd> -> {(Nat.is_eq(r, n) && Nat.is_lt(0n, n) && Nat.is_lt(n, 16n) && Nt.Wd.all_flagged(w2)) == Nt.Cell.fits(Nt.Cell.ctor{u, r}, n, w2) : Bool}}(w) : {_ == True{} : Bool}; and.yes(Nat.is_eq(r, n) && Nat.is_lt(0n, n) && Nat.is_lt(n, 16n), Nt.Wd.all_flagged(w), and.yes(Nat.is_eq(r, n) && Nat.is_lt(0n, n), Nat.is_lt(n, 16n), and.yes(Nat.is_eq(r, n), Nat.is_lt(0n, n), (%back : {Nat.is_eq(r, _) == True{} : Bool}; K.eq.refl(r)), (%back : {Nat.is_lt(0n, _) == True{} : Bool}; K.le.lt(0n, r, one))), (%back : {Nat.is_lt(_, 16n) == True{} : Bool}; K.le.lt(r, 16n, L.le([r], [L.F{L.V{0n}, L.C{8n}}], L.P{L.C{1n}, L.V{0n}}, L.C{16n}, (most, {==}))))), K.p2.snd({Nt.Wd.all_data(w) == True{} : Bool}, {Nt.Wd.all_flagged(w) == True{} : Bool}, all))))) : {Nt.State.cell.if(_, Nt.Cell.ctor{u, r}, w, h, m, gs, pages, max, oks) == Nt.Made{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, True{}, h, True{}}, St(Nt.Mem.put(w, m, h), Nat.add(r, h), gs, pages, max, oks)} : Nt.Made}
  %len : {Nt.Made{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, Nt.Cell.is_data(Nt.Cell.ctor{u, r}, w), h, True{}}, St(Nt.Mem.put(w, m, h), Nat.add(List.length(&2, Nt.Wd, w), h), gs, pages, max, oks)} == Nt.Made{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, True{}, h, True{}}, St(Nt.Mem.put(w, m, h), Nat.add(_, h), gs, pages, max, oks)} : Nt.Made}
  %Equal.sym(Bool, Nt.Cell.is_data(Nt.Cell.ctor{u, r}, w), True{}, Equal.trans(Bool, Nt.Cell.is_data(Nt.Cell.ctor{u, r}, w), Nt.Wd.all_data(w), True{}, data.ctor(u, r, w), K.p2.fst({Nt.Wd.all_data(w) == True{} : Bool}, {Nt.Wd.all_flagged(w) == True{} : Bool}, all))) : {Nt.Made{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, _, h, True{}}, St(Nt.Mem.put(w, m, h), Nat.add(List.length(&2, Nt.Wd, w), h), gs, pages, max, oks)} == Nt.Made{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, True{}, h, True{}}, St(Nt.Mem.put(w, m, h), Nat.add(List.length(&2, Nt.Wd, w), h), gs, pages, max, oks)} : Nt.Made}
  {==}

# What the directory says of a version
# ------------------------------------

def blk.fine(x: A.Blk, +t: A.Sh, +b: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, +ea: List<&2, A.Row()>, +end: Nat, h: Al.Block.is(x, b, ws, end), sh: {A.Blk.sh(x) == t : A.Sh}, at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea)):
  match x h:
    case A.Blk{+u, _, +es, +us} Tuple{Tuple{Tuple{Tuple{ft, _}, Tuple{fe, fu}}, _}, _}:
      %sh : Sp.And(A.Sh.fine(_), A.Els.fine(A.Sh.r(_), ea))
      (ft, Ae.vers.fine(A.Sh.r(u), us, es, 2n+b, a, ea, fe, fu, at))
    case A.Gap{_} _:
      K.none.some(List<&2, A.Row()>, Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea)), ea, at)
    case A.Log{_, _} _:
      K.none.some(List<&2, A.Row()>, Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea)), ea, at)

def dir.fine(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, in: A.Dir.in(ds, ws), sees: A.Dir.sees(ds, a, t, ea)) -> Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea)):
  (+b, (+x, (has, (sh, at)))) = sees
  blk.fine(x, t, b, ws, a, ea, A.Dir.end(ds), Al.dir.block(ds, ws, b, x, in, has), sh, at)

# Rt.array.get
# ------------

# the run u reads the element v: a scalar is there, and a row gets a cell
def Reads(t: A.Sh, +v: List<&2, Nt.Wd>, +s: Nt.State, +u: Nt.Res) -> Data:
  match t:
    case A.Sh{_, _, False{}}:
      {u == Nt.Res.ret{A.Row.head(v), s} : Nt.Res}
    case A.Sh{+k, +r, True{}}:
      Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, z => Sp.And({Nt.State.cell(s, Nt.Cell.ctor{k, r}, v) == Nt.Made{w, z} : Nt.Made}, {u == Nt.Res.ret{w, z} : Nt.Res})))

def Get.run(+k: Nat, +w: Nt.Wd, +i: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.array.get()}, [w, Nt.Wd.num{i}], s, fs)

def Get.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.get()}) == Some{Rt.Fun.array.get()} : Maybe<&2, Nt.Fun>}, Sp.And(Ag.Find.found(fs), Cell.found(fs)))

# the element j of the version a, which has the shape t: how a run gives it
def Got(+t: A.Sh, +ea: List<&2, A.Row()>, +j: Nat, +s: Nt.State, +u: Nt.Res) -> Data:
  Hp.Ex(A.Row(), v => Sp.And({A.Els.get(ea, j) == Some{v} : Maybe<&2, A.Row()>}, Reads(t, v, s, u)))

# the code of Shape.read, in a run with the locals w, i, a, t, e
def Read.does(+q: Nat, +t: A.Sh, +b: Nat, +z: Nat, +w: Nt.Wd, +i: Nat, +a: Nat, +v: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Res, u => Sp.And(D.Does(Rt.Shape.read(Rt.L(3n), Rt.L(4n), 5n), q, [w, Nt.Wd.num{i}, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.adr{z}], s, fs, u), Reads(t, v, s, u)))

def sh.row(+k: List<&2, Word(8n)>, +r: Nat, h: A.Sh.fine(A.Sh{k, r, True{}})) -> Sp.And(Sp.Le(1n, r), Sp.Le(r, Sl.Row.most())):
  match h:
    case Inl{e}:
      K.ft(Sp.And(Sp.Le(1n, r), Sp.Le(r, Sl.Row.most())), Equal.cong(A.Sh, Bool, x2 => A.Sh.d(x2), A.Sh{k, r, True{}}, A.Sh.one(), e))
    case Inr{Tuple{_, x}}:
      x

def sh.one(+k: List<&2, Word(8n)>, +r: Nat, h: A.Sh.fine(A.Sh{k, r, False{}})) -> {A.Sh{k, r, False{}} == A.Sh.one() : A.Sh}:
  match h:
    case Inl{e}:
      e
    case Inr{Tuple{e, _}}:
      K.ft({A.Sh{k, r, False{}} == A.Sh.one() : A.Sh}, Equal.sym(Bool, False{}, True{}, e))

# the fields v of an element are at z, inside the memory
def Row.here(+r: Nat, +v: A.Row(), +f: Nt.Wd, +z: Nat) -> Data:
  Sp.And(A.Row.in(v, Nt.Flat.ws(f), z), Sp.Le(Nat.add(r, z), A.Flat.end(f)))

def get.of(+q: Nat, +a: Nat, +o: Nat, +k0: Nat, +ou: Bool, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Get.found(fs), +m: Al.Memory(ds, Nt.State.flat(s)),
  word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b)), fine: Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea)), room: Roomy(s), +steps: Sp.Le(9n, q), +nf: Sp.Le(Nat.add(i, o), A.Flat.end(Nt.State.flat(s))),
  h: Al.Found(ds, A.Sh.r(t), ea, Nat.add(i, o), s, Ag.Find.run(q, a, t, b, Nat.add(i, o), s, fs))) -> Got(t, ea, Nat.add(i, o), s, Get.run(1n+q, Nt.Wd.arr{a, o, k0, ou}, i, s, fs)):
  (f1, (_, f3)) = found
  (is0, +held) = word
  (+ft, +fe) = fine
  (+v, (+get, (+z, (at, find)))) = h
  (row, hz0) = at
  +hz = {hz0 : Al.Held(ds, z, A.Sh.r(t))}
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +c = {Ag.memory.cap(ds, f, m) : Ft.Cap(Sp.Pages.most(), end)}
  +ina = {Al.held.in(ds, f, a, 1n, 1n+a, m, held, K.le.refl(1n+a)) : Sp.Le(1n+a, end)}
  {\{Tuple: +u => \{Tuple: does => reads => (v, (get, (%Equal.sym(Nt.Res, Get.run(1n+q, Nt.Wd.arr{a, o, k0, ou}, i, s, fs), u, {\{Nt.State: +m4 => +gs3 => +pages3 => +max3 => +oks3 => +in2 => +has2 => +find2 => h22 => (+s12 = {Nt.State{m4, gs3, pages3, max3, oks3} : Nt.State}; +w = {Nt.Wd.arr{a, o, k0, ou} : Nt.Wd}; +tw = A.Sh.wd(t, b); +j = {Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{i}}) : Maybe<&2, Nt.Wd>}; D.fun.run(Rt.Fun.array.get(), q, [w, Nt.Wd.num{i}], s12, fs, u, f1, {==}, (Nt.Wd.adr{a}, (O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), Ft.below(a, end, c, K.le.trans(a, 1n+a, end, L.le.up(1n, a), ina))), (tw, (Ao.fetch(s12, Nt.State.flat(s12), Some{Nt.Wd.adr{a}}, a, tw, {==}, {==}, in2, has2), ([Nt.Wd.adr{a}, tw, Nt.Wd.num{Nat.add(i, o)}], (Nt.Wd.adr{z}, (s12, (Ao.cons(Some{Nt.Wd.adr{a}}, Nt.Wd.adr{a}, Nt.Wds.cons(Some{tw}, Nt.Wds.cons(j, Some{Nil{}})), [tw, Nt.Wd.num{Nat.add(i, o)}], {==}, Ao.cons(Some{tw}, tw, Nt.Wds.cons(j, Some{Nil{}}), [Nt.Wd.num{Nat.add(i, o)}], {==}, Ao.cons(j, Nt.Wd.num{Nat.add(i, o)}, Some{Nil{}}, Nil{}, Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{i}}, Nt.Wd.num{o}, Nt.Wd.num{i}, Some{Nt.Wd.num{Nat.add(i, o)}}, O.fit.yes(Nt.Wd.num{o}, Nt.Nat.fits(o), Ft.below(o, end, c, L.le([o, i, end], [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}], L.V{0n}, L.V{2n}, (nf, {==})))), {==}, Ao.add(o, i, Nat.add(i, o), {==}, Ft.below(Nat.add(i, o), end, c, nf))), {==}))), (find2, h22))))))))))); \{}} : @s23: Nt.State -> @+in2: Ao.In(Nt.State.flat(s23), a) -> @+has2: A.Is(Nt.Flat.ws(Nt.State.flat(s23)), a, A.Sh.wd(t, b)) -> @+find2: {Ag.Find.run(q, a, t, b, Nat.add(i, o), s23, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s23} : Nt.Res} -> @h22: D.Does(Rt.Shape.read(Rt.L(3n), Rt.L(4n), 5n), q, [Nt.Wd.arr{a, o, k0, ou}, Nt.Wd.num{i}, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.adr{z}], s23, fs, u) -> {Get.run(1n+q, Nt.Wd.arr{a, o, k0, ou}, i, s23, fs) == u : Nt.Res}}(s, ina, is0, find, does)) : Reads(t, v, s, _); reads))); \{}}; \{}} : @h3: Read.does(q, t, b, z, Nt.Wd.arr{a, o, k0, ou}, i, a, v, s, fs) -> Got(t, ea, Nat.add(i, o), s, Get.run(1n+q, Nt.Wd.arr{a, o, k0, ou}, i, s, fs))}({\{A.Sh: +k => +r => \{True: +sh3 => +fine3 => at4 => {\{Nt.State: +m2 => +gs2 => +pages2 => +max2 => +oks2 => +c2 => \{Tuple: +one => +most => \{Tuple: +len => fv => \{Tuple: +cm => \{Tuple: +h2 => \{Tuple: +rest => \{Tuple: +eg => \{Tuple: +lo => +ro => \{Tuple: in => +hi2 => (%Equal.sym(List<&2, Nt.Wd>, gs2, Con{Nt.Wd.adr{h2}, rest}, eg) : Read.does(q, A.Sh{k, r, True{}}, b, z, Nt.Wd.arr{a, o, k0, ou}, i, a, v, Nt.State{m2, _, pages2, max2, oks2}, fs); +f2 = Nt.State.flat(Nt.State{m2, gs2, pages2, max2, oks2}); +n = List.length(&2, Nt.Wd, v); +t2 = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, b, False{}} : Nt.Wd}; +w2 = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, h2, True{}} : Nt.Wd}; +s22 = {St(Nt.Mem.put(v, m2, h2), Nat.add(r, h2), rest, pages2, max2, oks2) : Nt.State}; +rr = {L.le([r, h2, Words(pages2)], [L.F{L.V{0n}, L.C{8n}}, L.F{L.P{L.C{8n}, L.V{1n}}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (most, (ro, {==}))) : Sp.Le(Nat.add(r, h2), Words(pages2))}; (Nt.Res.ret{w2, s22}, (Inl{({==}, ([t2, Nt.Wd.adr{z}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Ao.cons(Some{t2}, t2, Nt.Wds.cons(Some{Nt.Wd.adr{z}}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t2), Some{Nil{}}))), [Nt.Wd.adr{z}, Nt.Wd.num{0n}, Nt.Wd.num{r}], {==}, Ao.cons(Some{Nt.Wd.adr{z}}, Nt.Wd.adr{z}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t2), Some{Nil{}})), [Nt.Wd.num{0n}, Nt.Wd.num{r}], {==}, Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t2), Some{Nil{}}), [Nt.Wd.num{r}], {==}, Ao.cons(Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t2), Nt.Wd.num{r}, Some{Nil{}}, Nil{}, O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), Ft.below(r, Words(pages2), cm, K.le.trans(r, Nat.add(r, h2), Words(pages2), K.le.add(r, h2), rr))), {==})))), cell.run(q, v, k, True{}, False{}, b, z, 0n, r, h2, m2, rest, pages2, max2, oks2, f2, fs, f3, {==}, c2, cm, Equal.trans(Nat, Nat.add(n, 0n), n, r, K.add.zero(n), len), hi2, lo, one, rr, in, (%Equal.sym(Nat, n, r, len) : Sp.Le(1n+_, q); L.le([r, q], [L.F{L.V{0n}, L.C{8n}}, L.F{L.C{9n}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (most, (steps, {==}))))))))}, (w2, (s22, (cell.made(k, v, r, h2, m2, rest, pages2, max2, oks2, len, row.all(v, fv), one, most, lo, rr), {==})))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @s3: Nt.State -> @+c2: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s3))) -> @+sh2: Sp.And(Sp.Le(1n, r), Sp.Le(r, Sl.Row.most())) -> @+fine2: A.Row.is(r, v) -> @+room2: Roomy(s3) -> @+at3: Row.here(r, v, Nt.State.flat(s3), z) -> Read.does(q, A.Sh{k, r, True{}}, b, z, Nt.Wd.arr{a, o, k0, ou}, i, a, v, s3, fs)}(s, c, sh.row(k, r, sh3), fine3, room, at4); \{False: +sh3 => +fine3 => at4 => {\{Nil: +s0 => len2 => _ => K.zero.succ(Read.does(q, A.Sh{k, r, False{}}, b, z, Nt.Wd.arr{a, o, k0, ou}, i, a, Nil{}, s0, fs), 0n, Equal.trans(Nat, 0n, r, 1n, len2, Equal.sym(Nat, 1n, r, Equal.cong(A.Sh, Nat, x => A.Sh.r(x), A.Sh.one(), A.Sh{k, r, False{}}, Equal.sym(A.Sh, A.Sh{k, r, False{}}, A.Sh.one(), sh.one(k, r, sh3)))))); \{Con: +x2 => _ => \{Nt.State: +m3 => +gs => +pages => +max => +oks => len2 => \{Tuple: \{Tuple: has => _ => hi => (+s1 = {Nt.State{m3, gs, pages, max, oks} : Nt.State}; +f4 = Nt.State.flat(s1); (Nt.Res.ret{x2, s1}, (Inr{({==}, (x2, (Ao.fetch(s1, f4, Some{Nt.Wd.adr{z}}, z, x2, {==}, {==}, (%Equal.sym(Nat, 1n, r, Equal.cong(A.Sh, Nat, x => A.Sh.r(x), A.Sh.one(), A.Sh{k, r, False{}}, Equal.sym(A.Sh, A.Sh{k, r, False{}}, A.Sh.one(), sh.one(k, r, sh3)))) : Sp.Le(Nat.add(_, z), A.Flat.end(f4)); hi), has), (x2, ({==}, {==})))))}, {==}))); \{}}; \{}}; \{}}; \{}}} : @v2: List<&2, Nt.Wd> -> @s2: Nt.State -> @len2: {List.length(&2, Nt.Wd, v2) == r : Nat} -> @at2: Row.here(r, v2, Nt.State.flat(s2), z) -> Read.does(q, A.Sh{k, r, False{}}, b, z, Nt.Wd.arr{a, o, k0, ou}, i, a, v2, s2, fs)}(v, s, K.p2.fst({List.length(&2, Nt.Wd, v) == r : Nat}, A.Row.fine(v), fine3), at4); \{}}}; \{}} : @+t3: A.Sh -> @+sh3: A.Sh.fine(t3) -> @+fine3: A.Row.is(A.Sh.r(t3), v) -> @at4: Row.here(A.Sh.r(t3), v, Nt.State.flat(s), z) -> Read.does(q, t3, b, z, Nt.Wd.arr{a, o, k0, ou}, i, a, v, s, fs)}(t, ft, Ae.fine.get(A.Sh.r(t), ea, Nat.add(i, o), v, fe, get), (row, Al.held.in(ds, f, z, A.Sh.r(t), Nat.add(A.Sh.r(t), z), m, hz, K.le.refl(Nat.add(A.Sh.r(t), z))))))

def flat.in(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  (in, _) = h
  in

def mul.up(n: Nat, +r: Nat, +one: Sp.Le(1n, r)) -> Sp.Le(n, Nat.mul(n, r)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      L.le([p, r, Nat.mul(p, r)], [L.F{L.V{0n}, L.V{2n}}, L.F{L.C{1n}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}, (mul.up(p, r, one), (one, {==})))

# a version has fewer elements than there are words
def blk.small(x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, +ea: List<&2, A.Row()>, +end: Nat, +h: Al.Block.is(x, b, ws, end), at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> Sp.Le(A.Els.len(ea), end):
  match x h:
    case A.Blk{+u, +k, +es, +us} Tuple{Tuple{Tuple{Tuple{+ft, Tuple{_, +len}}, _}, _}, Tuple{_, +hi}}:
      +r = A.Sh.r(u)
      +n = Nt.Flat.size(k)
      %Equal.sym(Nat, A.Els.len(ea), n, Equal.trans(Nat, A.Els.len(ea), A.Els.len(es), n, Ae.vers.len(us, es, 2n+b, a, ea, at), len)) : Sp.Le(_, end)
      L.le([n, end, b, Nat.mul(n, r)], [L.F{L.V{0n}, L.V{3n}}, L.F{L.P{L.P{L.C{3n}, L.V{3n}}, L.V{2n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (mul.up(n, r, {\{Inl: e => (%Equal.sym(A.Sh, u, A.Sh.one(), e) : Sp.Le(1n, A.Sh.r(_)); {==}); \{Inr: \{Tuple: _ => \{Tuple: p => _ => p; \{}}; \{}}; \{}}} : @h2: A.Sh.fine(u) -> Sp.Le(1n, A.Sh.r(u))}(ft)), (hi, {==})))
    case A.Gap{_} _:
      K.none.some(List<&2, A.Row()>, Sp.Le(A.Els.len(ea), end), ea, at)
    case A.Log{_, _} _:
      K.none.some(List<&2, A.Row()>, Sp.Le(A.Els.len(ea), end), ea, at)

# LAW: a run gives the element i of an array
def get.run(k: Nat, +a: Nat, +o: Nat, +k0: Nat, +ou: Bool, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Get.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +flat: A.Flat.is(Nt.State.flat(s), ds, max),
  +sees: A.Dir.sees(ds, a, t, ea), +lt: Sp.Le(1n+Nat.add(i, o), A.Els.len(ea)), room: Roomy(s), +steps: Sp.Le(10n+A.Flat.end(Nt.State.flat(s)), k)) -> Got(t, ea, Nat.add(i, o), s, Get.run(k, Nt.Wd.arr{a, o, k0, ou}, i, s, fs)):
  match k:
    case 0n:
      K.ff(Got(t, ea, Nat.add(i, o), s, Get.run(0n, Nt.Wd.arr{a, o, k0, ou}, i, s, fs)), steps)
    case 1n+(+q):
      (+b, (+x, (+has, (+sh, +at)))) = sees
      +f = Nt.State.flat(s)
      +end = A.Flat.end(f)
      +ws = Nt.Flat.ws(f)
      +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
      +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
      +in = {Al.memory.in(ds, f, mm) : A.Dir.in(ds, ws)}
      +is0 = {Ag.dir.is(ds, f, max, b, x, flat, has) : Al.Block.is(x, b, ws, end)}
      get.of(q, a, o, k0, ou, i, ds, t, b, ea, s, fs, found, mm, Ag.blk.word(x, ds, ws, in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, in, has), sh, at), blk.fine(x, t, b, ws, a, ea, end, is0, sh, at), room, L.le([end, q], [L.F{L.P{L.C{9n}, L.V{0n}}, L.V{1n}}], L.C{9n}, L.V{1n}, (steps, {==})), L.le([i, o, end, A.Els.len(ea)], [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}, L.F{L.V{3n}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (lt, (blk.small(x, b, ws, a, ea, end, is0, at), {==}))), Ag.find.run(q, ds, a, t, Nat.add(i, o), b, x, ea, s, fs, {\{Tuple: _ => \{Tuple: a2 => _ => a2; \{}}; \{}} : @h2: Get.found(fs) -> Ag.Find.found(fs)}(found), rd, L.le([end, q], [L.F{L.P{L.C{9n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (steps, {==})), has, sh, at, lt))
