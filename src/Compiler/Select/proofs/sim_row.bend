# selection: a run that reads an element of a flat array
# =====================================================
#
# A scalar is its own word. The fields of a row get a new cell.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_cell.bend as Ace
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh

# Room
# ----

def live.pages(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Gc.Le(Hp.Eng.pages(g), U32.to_nat(Gc.Pages.most())):
  (h, _) = live
  (_, (_, (_, (a, b)))) = h
  K.le.trans(Hp.Eng.pages(g), Hp.Eng.max(g), U32.to_nat(Gc.Pages.most()), a, Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), b))

# a heap with room for a row has it for the cell of any row
def roomy(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most())) -> Ace.Roomy(Ss.Here.state(h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +t1 = Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)
      +e = {{==} : {Hp.State.of(m, r, g) == Ss.Here.state(h) : Nt.State}}
      %e : Ace.Roomy(_)
      +fit = Wr.live.fit(y, q, max, r, g, new, old, t1)
      {\{Gc.Regs: hp => lim => from => to => top => full => end => next => lo2 => hi2 => ((+e2 = {{==} : {Hp.mul.words(g) == Ace.Words(Hp.Eng.pages(g)) : Nat}}; %e2 : Ft.Cap(Gc.Pages.most(), _); Ft.cap.of(Gc.Pages.most(), Hp.Eng.pages(g), live.pages(y, q, max, r, g, new, old, t1))), (hp, ([Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], ({==}, (lo2, hi2))))); \{}} : @r2: Gc.Regs -> @lo2: Gc.Le(2n, Gc.Regs.hp(r2)) -> @hi2: Gc.Le(Nat.add(Sl.Row.most(), Gc.Regs.hp(r2)), Ace.Words(Hp.Eng.pages(g))) -> Ace.Roomy(Hp.State.of(m, r2, g))}(r, K.le.trans(2n, 4n, Gc.Regs.hp(r), {==}, Ce.low.of(y, layout, r, new, old, fit)), (%Ce.ended(y, q, max, r, g, new, old, t1) : Gc.Le(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), _); {\{Tuple: _ => b => K.le.trans(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), Gc.Regs.end(r), Sh.cell.most(y, r, Sl.Row.most(), room), b); \{}} : @h2: Gc.And(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r))) -> Gc.Le(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Gc.Regs.end(r))}(Ce.end.of(y, layout, r, new, old, fit))))

# Words
# -----

def scalar.plain(+v: Nt.Wd, h: K.Yes(A.Wd.is_scalar(v))) -> K.Yes(Gc.Wd.is_plain(v)):
  K.and.l(Gc.Wd.is_plain(v), Bool.not(Gc.Wd.is_arr(v)), K.and.r(Nt.Wd.is_data(v), Gc.Wd.is_plain(v) && Bool.not(Gc.Wd.is_arr(v)), h))

def leaf.holds(h: Ss.Here, +v: Nt.Wd, plain: K.Yes(Gc.Wd.is_plain(v))) -> Ss.Here.holds(h, Gc.Tree.leaf{v}, v):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Inl{({==}, plain)}

def row.all(+h: Ss.Here, v: List<&2, Nt.Wd>, fine: A.Row.fine(v)) -> Ss.Here.all(h, A.Row.leaves(v), v):
  match v fine:
    case Nil{} _:
      {\{Ss.Here: _ => _ => _ => _ => _ => Unit{}; \{}} : @h2: Ss.Here -> Ss.Here.all(h2, Gc.Tree.nil{}, Nil{})}(h)
    case Con{+w, +rest} Tuple{one, more}:
      {\{Ss.Here: _ => _ => _ => _ => _ => a2 => b2 => (a2, b2); \{}} : @h3: Ss.Here -> @a2: Ss.Here.holds(h3, Gc.Tree.leaf{w}, w) -> @b2: Ss.Here.all(h3, A.Row.leaves(rest), rest) -> Ss.Here.all(h3, Gc.Tree.con{Gc.Tree.leaf{w}, A.Row.leaves(rest)}, Con{w, rest})}(h, leaf.holds(h, w, scalar.plain(w, one)), row.all(h, rest, more))

def row.data(v: List<&2, Nt.Wd>, fine: A.Row.fine(v)) -> K.Yes(Nt.Wd.all_data(v)):
  match v fine:
    case Nil{} _:
      {==}
    case Con{+w, +rest} Tuple{one, more}:
      K.and.i(Nt.Wd.is_data(w), Nt.Wd.all_data(rest), K.and.l(Nt.Wd.is_data(w), Gc.Wd.is_plain(w) && Bool.not(Gc.Wd.is_arr(w)), one), row.data(rest, more))

def after.up(+a: Nat, h: Ss.Here, k: Ss.Here, +b: Nat, +le: Gc.Le(b, a), one: Ss.Here.after(b, h, k)) -> Ss.Here.after(a, h, k):
  match h k one:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, _, _, _, _} Tuple{p, Tuple{c, Tuple{+d, Tuple{e, l}}}}:
      (p, (c, (d, (e, K.le.trans(d, Nat.add(b, Gc.Regs.hp(r)), Nat.add(a, Gc.Regs.hp(r)), l, L.le.right(b, a, Gc.Regs.hp(r), le))))))

def row.shape(+k: List<&2, Word(8n)>, +r: Nat, fine: A.Sh.fine(A.Sh{k, r, True{}})) -> Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())):
  match fine:
    case Inl{e}:
      K.ff(Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), Equal.sym(Bool, True{}, False{}, (%e : {A.Sh.d(A.Sh{k, r, True{}}) == A.Sh.d(_) : Bool}; {==})))
    case Inr{Tuple{_, p}}:
      p

# LAW: a run that reads the element v gives a word that holds its tree
def reads(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), t: A.Sh, +v: List<&2, Nt.Wd>, +sh: A.Sh.fine(t), +row: A.Row.is(A.Sh.r(t), v), +o: Nt.Res, r: Ace.Reads(t, v, Ss.Here.state(h), o)) -> Ss.Gives(x, Sl.Row.most(), h, A.Row.tree(t, v), o):
  match t:
    case A.Sh{+k, +n, False{}}:
      +w = A.Row.head(v)
      (w, (h, (r, (live, (after.up(Sl.Row.most(), h, h, 0n, {==}, Sh.after.refl(h)), leaf.holds(h, w, scalar.plain(w, {\{Nil: \{Tuple: len3 => _ => K.ff(K.Yes(False{}), (%Equal.sym(Nat, 0n, n, len3) : Gc.Le(1n, _); {\{Inl: e3 => (%Equal.sym(Nat, n, 1n, (%e3 : {A.Sh.r(A.Sh{k, n, False{}}) == A.Sh.r(_) : Nat}; {==})) : Gc.Le(1n, _); {==}); \{Inr: \{Tuple: _ => \{Tuple: lo2 => _ => lo2; \{}}; \{}}; \{}}} : @fine2: A.Sh.fine(A.Sh{k, n, False{}}) -> Gc.Le(1n, n)}(sh))); \{}}; \{Con: _ => _ => \{Tuple: _ => \{Tuple: one => _ => one; \{}}; \{}}; \{}}} : @v2: List<&2, Nt.Wd> -> @row4: A.Row.is(n, v2) -> K.Yes(A.Wd.is_scalar(A.Row.head(v2)))}(v, row))))))))
    case A.Sh{+k, +n, True{}}:
      -t4 = Gc.And(Gc.Le(1n, n), Gc.Le(n, Sl.Row.most()))
      +t2 = A.Row.leaves(v)
      +t1: Nt.Cell = Nt.Cell.ctor{k, n}
      {\{Tuple: w2143 => +hi => \{Tuple: +len => +each => \{Tuple: +w3 => \{Tuple: +u => \{Tuple: c => er => (%Equal.sym(Nt.Res, o, Nt.Res.ret{w3, u}, er) : Ss.Gives(x, Sl.Row.most(), h, Gc.Tree.cell{t1, True{}, t2}, _); {\{Tuple: +b => \{Tuple: +i => (-t3: Nt.Made = Nt.Made{b, Ss.Here.state(i)}; \{Tuple: e => \{Tuple: live2 => \{Tuple: after => holds => (+q = {Equal.trans(Nt.Made, Nt.Made{w3, u}, Nt.State.cell(Ss.Here.state(h), t1, v), t3, Equal.sym(Nt.Made, Nt.State.cell(Ss.Here.state(h), t1, v), Nt.Made{w3, u}, c), e) : {Nt.Made{w3, u} == t3 : Nt.Made}}; (b, (i, (Equal.cong(Nt.Made, Nt.Res, y => Nt.Res.ret{{\{Nt.Made: w2 => _ => w2; \{Nt.Made.wrong: Nt.Wd.none{}; \{}}} : @m2: Nt.Made -> Nt.Wd}(y), {\{Nt.Made: _ => s => s; \{Nt.Made.wrong: Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}; \{}}} : @m3: Nt.Made -> Nt.State}(y)}, Nt.Made{w3, u}, t3, q), (live2, (after.up(Sl.Row.most(), h, i, List.length(&2, Nt.Wd, v), (%Equal.sym(Nat, List.length(&2, Nt.Wd, v), n, len) : Gc.Le(_, Sl.Row.most()); hi), after), (%row.data(v, each) : Ss.Here.holds(i, Gc.Tree.cell{t1, _, t2}, b); %Ace.data.ctor(k, n, v) : Ss.Here.holds(i, Gc.Tree.cell{t1, _, t2}, b); holds))))))); \{}}; \{}}; \{}}); \{}}; \{}} : @m4: Sh.Made.here(x, h, t1, v, t2) -> Ss.Gives(x, Sl.Row.most(), h, Gc.Tree.cell{t1, True{}, t2}, Nt.Res.ret{w3, u})}({\{Tuple: lo => hi3 => \{Tuple: len2 => each2 => (+e2 = {Equal.sym(Nat, List.length(&2, Nt.Wd, v), n, len2) : {n == List.length(&2, Nt.Wd, v) : Nat}}; +n2 = List.length(&2, Nt.Wd, v); +hi2 = {(%e2 : Gc.Le(_, Sl.Row.most()); hi3) : Gc.Le(n2, Sl.Row.most())}; Sh.cell(x, fine, h, live, t1, v, t2, row.all(h, v, each2), (e2, ((%e2 : Gc.Le(1n, _); lo), K.le.trans(n2, Sl.Row.most(), 15n, hi2, {==}))), {\{Ss.Here: _ => \{Gc.Regs: +hp => lim => _ => _ => _ => _ => _ => _ => _ => _ => _ => room2 => K.le.trans(Nat.add(n2, hp), Nat.add(Sl.Row.most(), hp), lim, L.le.right(n2, Sl.Row.most(), hp, hi2), room2); \{}}; \{}} : @h2: Ss.Here -> @room2: Ss.Here.room(h2, Sl.Row.most()) -> Ss.Here.room(h2, n2)}(h, room))); \{}}; \{}} : @sh2: t4 -> @row2: A.Row.is(n, v) -> Sh.Made.here(x, h, t1, v, t2)}((w2143, hi), (len, each)))); \{}}; \{}}; \{}}; \{}}; \{}} : @+sh3: t4 -> @+row3: A.Row.is(n, v) -> @reads2: Ace.Reads(A.Sh{k, n, True{}}, v, Ss.Here.state(h), o) -> Ss.Gives(x, Sl.Row.most(), h, A.Row.tree(A.Sh{k, n, True{}}, v), o)}(row.shape(k, n, sh), row, r)
