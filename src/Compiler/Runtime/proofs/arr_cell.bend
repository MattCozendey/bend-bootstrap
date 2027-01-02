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
import ./gc_room.bend as Sgc_roo
import ../../Spirv/Link/proofs/terms.bend as Te
import ../../Select/proofs/terms.bend as Te2
import ./terms.bend as Te3

# Rt.array.cell
# -------------

def Cell.run(+k: Nat, +t: Nt.Wd, +e: Nat, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.cell()}, [t, Nt.Wd.adr{e}, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs)

def Cell.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.cell()}) == Some{Rt.Fun.array.cell()} : Maybe<&2, Nt.Fun>}

# the state whose next cell is at h
def St(m: List<&2, Nt.Wd>, h: Nat, gs: List<&2, Nt.Wd>, pages: Nat, max: Nat, oks: List<&2, Bool>) -> Nt.State:
  Te.State.adr(m, h, gs, pages, max, oks)

def Words(+pages: Nat) -> Nat:
  Te3.mul.of2(pages)

def place.to(-x: Maybe<&2, Nt.Wd>, +y: Nat, h: {x == Some{Nt.Wd.adr{y}} : Maybe<&2, Nt.Wd>}) -> {Nt.Wd.plus(x, 0n) == Some{y} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.adr{y}}, h) : {Nt.Wd.plus(_, 0n) == Some{y} : Maybe<&2, Nat>}
  {==}

def store.to(-b: Bool, -c: Bool, +y: Nat, +v: Nt.Wd, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, e: K.Yes(b), g: K.No(c)) ->
  {Nt.State.store.if(b && Bool.not(c), y, v, m, Con{Nt.Wd.adr{h}, gs}, pages, max, oks) == Some{St(Nt.Wds.set(m, y, v), h, gs, pages, max, oks)} : Maybe<&2, Nt.State>}:
  -t1 = St(Nt.Wds.set(m, y, v), h, gs, pages, max, oks)
  %Equal.sym(Bool, b, True{}, e) : {Nt.State.store.if(_ && Bool.not(c), y, v, m, Con{Nt.Wd.adr{h}, gs}, pages, max, oks) == Some{t1} : Maybe<&2, Nt.State>}
  %Equal.sym(Bool, c, False{}, g) : {Nt.State.store.if(Bool.not(_), y, v, m, Con{Nt.Wd.adr{h}, gs}, pages, max, oks) == Some{t1} : Maybe<&2, Nt.State>}
  {==}

# LAW: the loop puts the words w, which are at e from i on, in a cell at h
def cell.run(k: Nat, w: List<&2, Nt.Wd>, +u: List<&2, Word(8n)>, +d: Bool, +o: Bool, +b: Nat, +e: Nat, +i: Nat, +r: Nat, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Cell.found(fs),
  +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +cm: Ft.Cap(Sp.Pages.most(), Words(pages)), +sum: {Te.add.of2(w, i) == r : Nat}, +hi: Sp.Le(Nat.add(r, e), A.Flat.end(f)), +lo: Sp.Le(2n, h),
  +some: Sp.Le(1n, r), +room: Sp.Le(Nat.add(r, h), Words(pages)), +in: A.Row.in(w, Nt.Flat.ws(f), Nat.add(i, e)), +steps: Sp.Le(1n+List.length(&2, Nt.Wd, w), k)) ->
  {Cell.run(k, Te2.ptr.ctor(u, r, d, b, o), e, i, r, St(m, h, gs, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, St(Nt.Mem.put(w, m, Nat.add(i, h)), Nat.add(r, h), gs, pages, max, oks)} : Nt.Res}:
  match k w in:
    case 0n +w0 _:
      K.ff({Cell.run(0n, Te2.ptr.ctor(u, r, d, b, o), e, i, r, St(m, h, gs, pages, max, oks), fs) == Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, St(Nt.Mem.put(w0, m, Nat.add(i, h)), Nat.add(r, h), gs, pages, max, oks)} : Nt.Res}, steps)
    case 1n+(+q) Nil{} _:
      +t3 = Te2.ptr.ctor(u, r, d, b, o)
      +t2 = Ft.eight(h, Words(pages), cm, K.le.trans(1n+h, Nat.add(r, h), Words(pages), L.le([r, h], [L.F{L.C{1n}, L.V{0n}}], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, (some, {==})), room))
      +t1: Nt.Wd = Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}
      +t4: Nt.Res = Nt.Res.ret{t1, St(m, Nat.add(r, h), gs, pages, max, oks)}
      %Equal.sym(Nat, i, r, sum) : {Cell.run(1n+q, t3, e, _, r, St(m, h, gs, pages, max, oks), fs) == t4 : Nt.Res}
      D.fun.run(Rt.Fun.array.cell(), q, [t3, Nt.Wd.adr{e}, Nt.Wd.num{r}, Nt.Wd.num{r}], St(m, h, gs, pages, max, oks), fs, t4, found, {==}, Inl{(K.eq.refl2(r), (t1, (Ao.op.at(Nt.Op.fresh{}, Nt.Exp.op.run(Nt.Op.move{}, Some{t3}, Some{Nt.Wd.adr{h}}), Some{t3}, Te2.ptr.ctor(u, r, d, h, o), t3, Some{t1}, O.fit.yes(Te2.ptr.ctor(u, r, d, h, o), Nt.Nat.fits8(h), t2), {==}, O.fit.yes(t1, Nt.Nat.fits8(h), t2)), (Nt.Wd.adr{Nat.add(r, h)}, (Ao.plus(h, r, Nat.add(r, h), {==}, Ft.below(Nat.add(r, h), Words(pages), cm, room)), (t1, ({==}, {==})))))))})
    case 1n+(+q) Con{+v, +rest} Tuple{+has, +more}:
      -t9 = Nt.Wds.cons(Te3.run.add(i), Some{[Nt.Wd.num{r}]})
      +t8 = Te2.ptr.ctor(u, r, d, b, o)
      +t7 = L.le([h, i], [L.F{L.C{2n}, L.V{0n}}], L.C{2n}, L.P{L.V{1n}, L.V{0n}}, (lo, {==}))
      +n = List.length(&2, Nt.Wd, rest)
      +end = A.Flat.end(f)
      +y = Nat.add(i, h)
      +m2 = Nt.Wds.set(m, y, v)
      +le = {L.eq.le(1n+Nat.add(n, i), r, sum) : Sp.Le(1n+Nat.add(n, i), r)}
      +ir = {L.le([i, r, n], [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (le, {==})) : Sp.Le(1n+i, r)}
      +t6 = L.le([i, e, r, end], [L.f.P8(), L.f.P10()], L.p.C(), L.V{3n}, (ir, (hi, {==})))
      +t5 = L.le([i, h, r, Words(pages)], [L.f.P8(), L.f.P10()], L.p.C(), L.V{3n}, (ir, (room, {==})))
      +s = {St(m, h, gs, pages, max, oks) : Nt.State}
      +end2 = A.Flat.end(f)
      +y2 = Nat.add(i, h)
      +ae = {Ao.plus(e, i, Nat.add(i, e), {==}, Ft.below(Nat.add(i, e), end2, c, K.le.trans(Nat.add(i, e), 1n+Nat.add(i, e), end2, L.le.up(1n, Nat.add(i, e)), t6))) : {Te3.run.adr(e, i) == Some{Nt.Wd.adr{Nat.add(i, e)}} : Maybe<&2, Nt.Wd>}}
      +ah = {Ao.plus(h, i, y2, {==}, Ft.below(y2, Words(pages), cm, K.le.trans(y2, 1n+y2, Words(pages), L.le.up(1n, y2), t5))) : {Te3.run.adr(h, i) == Some{Nt.Wd.adr{y2}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.array.cell(), q, [t8, Nt.Wd.adr{e}, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs, Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, d, h, True{}}, St(Nt.Mem.put(rest, m2, 1n+y), Nat.add(r, h), gs, pages, max, oks)}, found, {==}, Inr{(K.some.eq(Bool, Nat.is_eq(i, r), False{}, M.ne.lt(i, r, ir)), (v, (Ao.fetch(s, f, Te3.run.adr(e, i), Nat.add(i, e), v, hf, ae, t6, has), (y2, (v, (St(Nt.Wds.set(m, y2, v), h, gs, pages, max, oks), (place.to(Te3.run.adr(h, i), y2, ah), ({==}, (store.to(Nt.Mem.has(y2, pages), Nat.is_eq(y2, Nt.Flat.at()), y2, v, h, m, gs, pages, max, oks, K.le.lt(y2, Words(pages), t5), M.ne.gt(y2, 1n, t7)), ([t8, Nt.Wd.adr{e}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], (Ao.cons(Some{t8}, t8, Nt.Wds.cons(Some{Nt.Wd.adr{e}}, t9), [Nt.Wd.adr{e}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==}, Ao.cons(Some{Nt.Wd.adr{e}}, Nt.Wd.adr{e}, t9, [Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==}, Ao.cons(Te3.run.add(i), Nt.Wd.num{1n+i}, Some{[Nt.Wd.num{r}]}, [Nt.Wd.num{r}], Ao.add(i, 1n, 1n+i, {==}, Ft.below(1n+i, end2, c, L.le([i, e, r, end], [L.f.P8(), L.f.P10()], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, (ir, (hi, {==}))))), {==}))), cell.run(q, rest, u, d, o, b, e, 1n+i, r, h, m2, gs, pages, max, oks, f, fs, found, (%hf : {Nt.Mem.get(m2, Nt.Flat.at()) == _ : Nt.Wd}; M.get.other(m, y, Nt.Flat.at(), v, M.ne.gt(y, 1n, t7))), c, cm, (%sum : {Nat.add(n, 1n+i) == _ : Nat}; K.add.succ(n, i)), hi, lo, some, room, more, steps))))))))))))})

# A new cell
# ----------

# the state has room for the cell of any row
def Roomy(s: Nt.State) -> Data:
  match s:
    case Nt.State{_, +gs, +pages, _, _}:
      Sp.And(Ft.Cap(Sp.Pages.most(), Words(pages)), Hp.Ex(Nat, h => Hp.Ex(List<&2, Nt.Wd>, rest => Sp.And({gs == Con{Nt.Wd.adr{h}, rest} : List<&2, Nt.Wd>}, Sp.And(Sp.Le(2n, h), Sp.Le(Nat.add(Sl.Row.most(), h), Words(pages)))))))

def Good(+w: Nt.Wd) -> Data:
  Sp.And(K.Yes(Nt.Wd.is_data(w)), K.Yes(Nt.Wd.is_flagged(w)))

def fine.good(w: Nt.Wd, h: K.Yes(A.Wd.is_scalar(w))) -> Good(w):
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

def All(+w: List<&2, Nt.Wd>) -> Data:
  Sp.And(K.Yes(Nt.Wd.all_data(w)), K.Yes(Nt.Wd.all_flagged(w)))

def row.all(w: List<&2, Nt.Wd>, h: A.Row.fine(w)) -> All(w):
  match w h:
    case Nil{} _:
      ({==}, {==})
    case Con{+v, +rest} Tuple{a, more}:
      {\{Tuple: a1 => a2 => \{Tuple: b1 => b2 => (K.and.i(Nt.Wd.is_data(v), Nt.Wd.all_data(rest), a1, b1), K.and.i(Nt.Wd.is_flagged(v), Nt.Wd.all_flagged(rest), a2, b2)); \{}}; \{}} : @a3: Good(v) -> @b3: All(rest) -> All(Con{v, rest})}(fine.good(v, a), row.all(rest, more))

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
  -t5 = Nat.is_lt(Nt.Flat.at(), h)
  -t2 = St(Nt.Mem.put(w, m, h), Te.add.of2(w, h), gs, pages, max, oks)
  -t1: Nt.Cell = Nt.Cell.ctor{u, r}
  -t7 = Nt.Cell.is_data(t1, w)
  -t4: Nt.Wd = Nt.Wd.ptr{t1, True{}, h, True{}}
  +n = List.length(&2, Nt.Wd, w)
  -t8 = Nat.is_eq(r, n)
  -t6 = Nat.is_lt(0n, n)
  -t3 = Nat.is_le(Nat.add(n, h), Words(pages))
  +back = {Equal.sym(Nat, n, r, len) : {r == n : Nat}}
  %Equal.sym(Bool, t5 && t3 && Nt.Cell.fits(t1, n, w), True{}, K.and.i(t5 && t3, Nt.Cell.fits(t1, n, w), K.and.i(t5, t3, K.le.lt(1n, h, lo), (%back : Sp.Le(Nat.add(_, h), Words(pages)); room)), (%{\{Nil: {==}; \{Con: \{Nt.Wd.ptr: _ => _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => _ => {==}; \{Nt.Wd.odd: _ => _ => {==}; \{Nt.Wd.lab: _ => _ => {==}; \{Nt.Wd.rfl: _ => {==}; \{Nt.Wd.opq: _ => {==}; \{Nt.Wd.nil: _ => {==}; \{Nt.Wd.nat: _ => _ => {==}; \{Nt.Wd.word: _ => _ => _ => {==}; \{Nt.Wd.u32: _ => _ => {==}; \{Nt.Wd.fun: _ => _ => {==}; \{Nt.Wd.exp: _ => _ => {==}; \{Nt.Wd.none: _ => {==}; \{Nt.Wd.hdr: _ => _ => _ => {==}; \{Nt.Wd.fwd: _ => _ => {==}; \{Nt.Wd.adr: _ => _ => {==}; \{Nt.Wd.num: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => _ => {==}; \{Nt.Wd.slot: _ => _ => _ => {==}; \{Nt.Wd.raw: _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{}}} : @w2: List<&2, Nt.Wd> -> {(t8 && t6 && Nat.is_lt(n, 16n) && Nt.Wd.all_flagged(w2)) == Nt.Cell.fits(t1, n, w2) : Bool}}(w) : K.Yes(_); K.and.i(t8 && t6 && Nat.is_lt(n, 16n), Nt.Wd.all_flagged(w), K.and.i(t8 && t6, Nat.is_lt(n, 16n), K.and.i(t8, t6, (%back : K.Yes(Nat.is_eq(r, _)); K.eq.refl(r)), (%back : K.Yes(Nat.is_lt(0n, _)); K.le.lt(0n, r, one))), (%back : K.Yes(Nat.is_lt(_, 16n)); K.le.lt(r, 16n, L.le([r], [L.F{L.V{0n}, L.C{8n}}], L.P{L.C{1n}, L.V{0n}}, L.C{16n}, (most, {==}))))), K.p2.snd(K.Yes(Nt.Wd.all_data(w)), K.Yes(Nt.Wd.all_flagged(w)), all))))) : {Nt.State.cell.if(_, t1, w, h, m, gs, pages, max, oks) == Nt.Made{t4, St(Nt.Mem.put(w, m, h), Nat.add(r, h), gs, pages, max, oks)} : Nt.Made}
  %len : {Nt.Made{Nt.Wd.ptr{t1, t7, h, True{}}, t2} == Nt.Made{t4, St(Nt.Mem.put(w, m, h), Nat.add(_, h), gs, pages, max, oks)} : Nt.Made}
  %Equal.sym(Bool, t7, True{}, (%K.p2.fst(K.Yes(Nt.Wd.all_data(w)), K.Yes(Nt.Wd.all_flagged(w)), all) : {t7 == _ : Bool}; data.ctor(u, r, w))) : {Nt.Made{Nt.Wd.ptr{t1, _, h, True{}}, t2} == Nt.Made{t4, t2} : Nt.Made}
  {==}

# What the directory says of a version
# ------------------------------------

def blk.fine(x: A.Blk, +t: A.Sh, +b: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, +ea: List<&2, A.Row()>, +end: Nat, h: Al.Block.is(x, b, ws, end), sh: {A.Blk.sh(x) == t : A.Sh}, at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> A.And.fine(t, ea):
  match x h:
    case A.Blk{+u, _, +es, +us} Tuple{Tuple{Tuple{Tuple{ft, _}, Tuple{fe, fu}}, _}, _}:
      %sh : Sp.And(A.Sh.fine(_), A.Els.fine(A.Sh.r(_), ea))
      (ft, Ae.vers.fine(A.Sh.r(u), us, es, 2n+b, a, ea, fe, fu, at))
    case A.Gap{_} _:
      K.none.some(List<&2, A.Row()>, A.And.fine(t, ea), ea, at)
    case A.Log{_, _} _:
      K.none.some(List<&2, A.Row()>, A.And.fine(t, ea), ea, at)

def dir.fine(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, in: A.Dir.in(ds, ws), sees: A.Dir.sees(ds, a, t, ea)) -> A.And.fine(t, ea):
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
      K.ft(Sp.And(Sp.Le(1n, r), Sp.Le(r, Sl.Row.most())), (%e : {A.Sh.d(A.Sh{k, r, True{}}) == A.Sh.d(_) : Bool}; {==}))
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
  word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b)), fine: A.And.fine(t, ea), room: Roomy(s), +steps: Sp.Le(9n, q), +nf: Sp.Le(Nat.add(i, o), A.Flat.end(Nt.State.flat(s))),
  h: Al.Found(ds, A.Sh.r(t), ea, Nat.add(i, o), s, Ag.Find.run(q, a, t, b, Nat.add(i, o), s, fs))) -> Got(t, ea, Nat.add(i, o), s, Get.run(1n+q, Nt.Wd.arr{a, o, k0, ou}, i, s, fs)):
  (f1, (_, f3)) = found
  (is0, held) = word
  (+ft, fe) = fine
  (+v, (+get, (+z, (at, find)))) = h
  (row, hz0) = at
  +t5: Nt.Wd = Nt.Wd.num{Nat.add(i, o)}
  +t1: Nt.Wd = Nt.Wd.arr{a, o, k0, ou}
  +hz = {hz0 : Al.Held(ds, z, A.Sh.r(t))}
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +c = {Ag.memory.cap(ds, f, m) : Ft.Cap(Sp.Pages.most(), end)}
  +ina = {Al.held.in(ds, f, a, 1n, 1n+a, m, held, K.le.refl(1n+a)) : Sp.Le(1n+a, end)}
  {\{Tuple: +u => \{Tuple: does => reads => (v, (get, (%Equal.sym(Nt.Res, Get.run(1n+q, t1, i, s, fs), u, {\{Nt.State: m4 => gs3 => pages3 => max3 => oks3 => in2 => has2 => find2 => h22 => (+s12 = {Nt.State{m4, gs3, pages3, max3, oks3} : Nt.State}; +w = {t1 : Nt.Wd}; +t8 = Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}); +tw = A.Sh.wd(t, b); +j = {Nt.Exp.op.run(Nt.Op.add{}, t8, Some{Nt.Wd.num{i}}) : Maybe<&2, Nt.Wd>}; D.fun.run(Rt.Fun.array.get(), q, [w, Nt.Wd.num{i}], s12, fs, u, f1, {==}, (Nt.Wd.adr{a}, (O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), Ft.below(a, end, c, L.trans.up(a, end, ina))), (tw, (Ao.fetch(s12, Nt.State.flat(s12), Some{Nt.Wd.adr{a}}, a, tw, {==}, {==}, in2, has2), ([Nt.Wd.adr{a}, tw, t5], (Nt.Wd.adr{z}, (s12, (Ao.cons(Some{Nt.Wd.adr{a}}, Nt.Wd.adr{a}, Nt.Wds.cons(Some{tw}, Nt.Wds.cons(j, Some{Nil{}})), [tw, t5], {==}, Ao.cons(Some{tw}, tw, Nt.Wds.cons(j, Some{Nil{}}), [t5], {==}, Ao.cons(j, t5, Some{Nil{}}, Nil{}, Ao.op.at(Nt.Op.add{}, t8, Some{Nt.Wd.num{i}}, Nt.Wd.num{o}, Nt.Wd.num{i}, Some{t5}, O.fit.yes(Nt.Wd.num{o}, Nt.Nat.fits(o), Ft.below(o, end, c, L.le([o, i, end], [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}], L.V{0n}, L.V{2n}, (nf, {==})))), {==}, Ao.add(o, i, Nat.add(i, o), {==}, Ft.below(Nat.add(i, o), end, c, nf))), {==}))), (find2, h22))))))))))); \{}} : @s23: Nt.State -> @+in2: Ao.In(Nt.State.flat(s23), a) -> @+has2: A.Is(Nt.Flat.ws(Nt.State.flat(s23)), a, A.Sh.wd(t, b)) -> @+find2: {Ag.Find.run(q, a, t, b, Nat.add(i, o), s23, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s23} : Nt.Res} -> @h22: D.Does(Rt.Shape.read(Rt.L(3n), Rt.L(4n), 5n), q, [t1, Nt.Wd.num{i}, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.adr{z}], s23, fs, u) -> {Get.run(1n+q, t1, i, s23, fs) == u : Nt.Res}}(s, ina, is0, find, does)) : Reads(t, v, s, _); reads))); \{}}; \{}} : @h3: Read.does(q, t, b, z, t1, i, a, v, s, fs) -> Got(t, ea, Nat.add(i, o), s, Get.run(1n+q, t1, i, s, fs))}({\{A.Sh: +k => +r => (-t6: A.Sh = A.Sh{k, r, False{}}; \{True: sh3 => fine3 => at4 => {\{Nt.State: +m2 => +gs2 => +pages2 => +max2 => +oks2 => c2 => \{Tuple: +one => +most => \{Tuple: +len => fv => \{Tuple: +cm => \{Tuple: +h2 => \{Tuple: +rest => \{Tuple: eg => \{Tuple: +lo => ro => \{Tuple: in => hi2 => (%Equal.sym(List<&2, Nt.Wd>, gs2, Con{Nt.Wd.adr{h2}, rest}, eg) : Read.does(q, A.Sh{k, r, True{}}, b, z, t1, i, a, v, Nt.State{m2, _, pages2, max2, oks2}, fs); +f2 = Nt.State.flat(Nt.State{m2, gs2, pages2, max2, oks2}); +n = List.length(&2, Nt.Wd, v); +t2 = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, b, False{}} : Nt.Wd}; -t7 = Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t2); -t4 = Nt.Wds.cons(t7, Some{Nil{}}); +w2 = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, h2, True{}} : Nt.Wd}; +s22 = {St(Nt.Mem.put(v, m2, h2), Nat.add(r, h2), rest, pages2, max2, oks2) : Nt.State}; +rr = {L.le([r, h2, Words(pages2)], [L.F{L.V{0n}, L.C{8n}}, L.F{L.P{L.C{8n}, L.V{1n}}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (most, (ro, {==}))) : Sp.Le(Nat.add(r, h2), Words(pages2))}; (Nt.Res.ret{w2, s22}, (Inl{({==}, ([t2, Nt.Wd.adr{z}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Ao.cons(Some{t2}, t2, Nt.Wds.cons(Some{Nt.Wd.adr{z}}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, t4)), [Nt.Wd.adr{z}, Nt.Wd.num{0n}, Nt.Wd.num{r}], {==}, Ao.cons(Some{Nt.Wd.adr{z}}, Nt.Wd.adr{z}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, t4), [Nt.Wd.num{0n}, Nt.Wd.num{r}], {==}, Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, t4, [Nt.Wd.num{r}], {==}, Ao.cons(t7, Nt.Wd.num{r}, Some{Nil{}}, Nil{}, O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), Ft.below(r, Words(pages2), cm, K.le.trans(r, Nat.add(r, h2), Words(pages2), K.le.add(r, h2), rr))), {==})))), cell.run(q, v, k, True{}, False{}, b, z, 0n, r, h2, m2, rest, pages2, max2, oks2, f2, fs, f3, {==}, c2, cm, (%len : {Nat.add(n, 0n) == _ : Nat}; K.add.zero(n)), hi2, lo, one, rr, in, (%Equal.sym(Nat, n, r, len) : Sp.Le(1n+_, q); L.le([r, q], [L.F{L.V{0n}, L.C{8n}}, L.F{L.C{9n}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (most, (steps, {==}))))))))}, (w2, (s22, (cell.made(k, v, r, h2, m2, rest, pages2, max2, oks2, len, row.all(v, fv), one, most, lo, rr), {==})))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @s3: Nt.State -> @+c2: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s3))) -> @+sh2: Sp.And(Sp.Le(1n, r), Sp.Le(r, Sl.Row.most())) -> @+fine2: A.Row.is(r, v) -> @+room2: Roomy(s3) -> @+at3: Row.here(r, v, Nt.State.flat(s3), z) -> Read.does(q, A.Sh{k, r, True{}}, b, z, t1, i, a, v, s3, fs)}(s, c, sh.row(k, r, sh3), fine3, room, at4); \{False: +sh3 => fine3 => at4 => {\{Nil: s0 => len2 => _ => K.zero.succ(Read.does(q, t6, b, z, t1, i, a, Nil{}, s0, fs), 0n, (%Equal.sym(A.Sh, A.Sh.one(), t6, Equal.sym(A.Sh, t6, A.Sh.one(), sh.one(k, r, sh3))) : {0n == A.Sh.r(_) : Nat}; len2)); \{Con: +x2 => _ => \{Nt.State: m3 => gs => pages => max => oks => len2 => \{Tuple: \{Tuple: has => _ => hi => (+s1 = {Nt.State{m3, gs, pages, max, oks} : Nt.State}; +f4 = Nt.State.flat(s1); (Nt.Res.ret{x2, s1}, (Inr{({==}, (x2, (Ao.fetch(s1, f4, Some{Nt.Wd.adr{z}}, z, x2, {==}, {==}, (%Equal.sym(Nat, 1n, r, (%Equal.sym(A.Sh, t6, A.Sh.one(), sh.one(k, r, sh3)) : {A.Sh.r(A.Sh.one()) == A.Sh.r(_) : Nat}; {==})) : Sp.Le(Nat.add(_, z), A.Flat.end(f4)); hi), has), (x2, ({==}, {==})))))}, {==}))); \{}}; \{}}; \{}}; \{}}} : @v2: List<&2, Nt.Wd> -> @s2: Nt.State -> @len2: {List.length(&2, Nt.Wd, v2) == r : Nat} -> @at2: Row.here(r, v2, Nt.State.flat(s2), z) -> Read.does(q, t6, b, z, t1, i, a, v2, s2, fs)}(v, s, K.p2.fst({List.length(&2, Nt.Wd, v) == r : Nat}, A.Row.fine(v), fine3), at4); \{}}}); \{}} : @+t3: A.Sh -> @+sh3: A.Sh.fine(t3) -> @+fine3: A.Row.is(A.Sh.r(t3), v) -> @at4: Row.here(A.Sh.r(t3), v, Nt.State.flat(s), z) -> Read.does(q, t3, b, z, t1, i, a, v, s, fs)}(t, ft, Ae.fine.get(A.Sh.r(t), ea, Nat.add(i, o), v, fe, get), (row, Al.held.in(ds, f, z, A.Sh.r(t), Nat.add(A.Sh.r(t), z), m, hz, K.le.refl(Nat.add(A.Sh.r(t), z))))))

def flat.in(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  (in, _) = h
  in

# a version has fewer elements than there are words
def blk.small(x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, +ea: List<&2, A.Row()>, +end: Nat, +h: Al.Block.is(x, b, ws, end), at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> Sp.Le(A.Els.len(ea), end):
  match x h:
    case A.Blk{+u, +k, +es, +us} Tuple{Tuple{Tuple{Tuple{+ft, Tuple{_, +len}}, _}, _}, Tuple{_, +hi}}:
      +r = A.Sh.r(u)
      +n = Nt.Flat.size(k)
      %Equal.sym(Nat, A.Els.len(ea), n, (%len : {A.Els.len(ea) == _ : Nat}; Ae.vers.len(us, es, 2n+b, a, ea, at))) : Sp.Le(_, end)
      L.le([n, end, b, Nat.mul(n, r)], [L.F{L.V{0n}, L.V{3n}}, L.F{L.P{L.P{L.C{3n}, L.V{3n}}, L.V{2n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (Sgc_roo.le.times(n, r, {\{Inl: e => (%Equal.sym(A.Sh, u, A.Sh.one(), e) : Sp.Le(1n, A.Sh.r(_)); {==}); \{Inr: \{Tuple: _ => \{Tuple: p => _ => p; \{}}; \{}}; \{}}} : @h2: A.Sh.fine(u) -> Sp.Le(1n, A.Sh.r(u))}(ft)), (hi, {==})))
    case A.Gap{_} _:
      K.none.some(List<&2, A.Row()>, Sp.Le(A.Els.len(ea), end), ea, at)
    case A.Log{_, _} _:
      K.none.some(List<&2, A.Row()>, Sp.Le(A.Els.len(ea), end), ea, at)

# LAW: a run gives the element i of an array
def get.run(k: Nat, +a: Nat, +o: Nat, +k0: Nat, +ou: Bool, +i: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Get.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +flat: A.is.flat(s, ds, max),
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
      get.of(q, a, o, k0, ou, i, ds, t, b, ea, s, fs, found, mm, Ag.blk.word(x, ds, ws, in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, in, has), sh, at), blk.fine(x, t, b, ws, a, ea, end, is0, sh, at), room, L.le([end, q], [L.F{L.P{L.C{9n}, L.V{0n}}, L.V{1n}}], L.C{9n}, L.V{1n}, (steps, {==})), L.le([i, o, end, A.Els.len(ea)], [L.F{L.p.C(), L.V{3n}}, L.F{L.V{3n}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, (lt, (blk.small(x, b, ws, a, ea, end, is0, at), {==}))), Ag.find.run(q, ds, a, t, Nat.add(i, o), b, x, ea, s, fs, {\{Tuple: _ => \{Tuple: a2 => _ => a2; \{}}; \{}} : @h2: Get.found(fs) -> Ag.Find.found(fs)}(found), rd, L.le([end, q], [L.F{L.P{L.C{9n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (steps, {==})), has, sh, at, lt))
