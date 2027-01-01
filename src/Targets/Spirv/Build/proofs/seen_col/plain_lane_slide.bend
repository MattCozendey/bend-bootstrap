# lane_slide.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend)
# ======================================================================================================
#
# Rt.slide has a mark: its run is one proof (slide.run), from the plain run (Me0.slide.run) and what the mark does (bulk_mark.bend).

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as Lr
import ../../../../../Compiler/Runtime/proofs/lane_slide.bend as Me0
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./mark_call.bend as Mc
import ./plain_gc_spec.bend as Sp0
import ./plain_lane_regs.bend as Lr0

def Ws() -> Data:
  List<&2, Nt.Wd>

# the words that the mark moves one by one are those that the plain run puts
def down.put(n: Nat, +x: Nat, +to: Nat, +top: Nat, +m: Ws(), +i: Nat, +j: Nat, +ji: Sp.Le(j, i)) -> {Bm.Down(n, x, to, top, m, i, j) == Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j) : Ws()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +v = Me0.Shift.word(x, to, top, Nt.Mem.get(m, i))
      +m2 = Nt.Wds.set(m, j, v)
      %M.words.high(p, m, j, v, 1n+i, ji) : {Bm.Down(p, x, to, top, m2, 1n+i, 1n+j) == Nt.Mem.put(Me0.Shift.words(x, to, top, _), m2, 1n+j) : Ws()}
      down.put(p, x, to, top, m2, 1n+i, 1n+j, ji)

def ask.ok(+x: Nat, +to: Nat, +top: Nat, +w: Nt.Wd, h: Me0.Slides.word(x, to, top, w)) -> {Bm.Is.some(Bool, Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{})) == True{} : Bool}:
  match h:
    case Inl{((no, _), _)}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}), Some{False{}}, no) : {Bm.Is.some(Bool, _) == True{} : Bool}
      {==}
    case Inr{(+t, (+d, (+a, (+o, (e, _)))))}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {Bm.Is.some(Bool, Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{})) == True{} : Bool}
      {==}

def asks.ok(n: Nat, +x: Nat, +to: Nat, +top: Nat, +m: Ws(), +i: Nat, h: Me0.Slides(n, x, to, top, m, i)) -> {Bm.Asks.ok(n, m, i) == True{} : Bool}:
  match n h:
    case 0n _:
      {==}
    case 1n+(+p) Tuple{a, b}:
      K.and.i(Bm.Is.some(Bool, Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, i), Nt.Wd.none{})), Bm.Asks.ok(p, m, 1n+i), ask.ok(x, to, top, Nt.Mem.get(m, i), a), asks.ok(p, x, to, top, m, 1n+i, b))

# the heap is right for the mark
def right(+n: Nat, +x: Nat, +to: Nat, +top: Nat, +m: Ws(), +i: Nat, +j: Nat, +end: Nat, +two: Sp.Le(2n, j), +ji: Sp.Le(j, i), +it: Sp.Le(i, top), +te: Sp.Le(top, end), +one: Sp.Le(1n, to), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +to2: Sp.Le(to, top), +en: {Nat.sub(top, i) == n : Nat}, +h: Me0.Slides(n, x, to, top, m, i)) ->
  {Bm.Slide.right(m, i, j, to, top, end) == True{} : Bool}:
  +a3 = Bm.Asks.ok(Nat.sub(top, i), m, i)
  +e3 = {(%Equal.sym(Nat, Nat.sub(top, i), n, en) : {Bm.Asks.ok(_, m, i) == True{} : Bool}; asks.ok(n, x, to, top, m, i, h)) : {a3 == True{} : Bool}}
  +e2 = {(%Equal.sym(Nat, Nat.sub(i, j), x, dx) : Sp.Le(_, to); xt) : {Nat.is_le(Nat.sub(i, j), to) == True{} : Bool}}
  K.and.i(Nat.is_le(2n, j) && Nat.is_le(j, i), (Nat.is_le(i, top) && Nat.is_le(top, end)) && (((Nat.is_le(1n, to) && Nat.is_le(Nat.sub(i, j), to)) && Nat.is_le(to, top)) && a3), K.and.i(Nat.is_le(2n, j), Nat.is_le(j, i), two, ji),
    K.and.i(Nat.is_le(i, top) && Nat.is_le(top, end), ((Nat.is_le(1n, to) && Nat.is_le(Nat.sub(i, j), to)) && Nat.is_le(to, top)) && a3, K.and.i(Nat.is_le(i, top), Nat.is_le(top, end), it, te),
      K.and.i((Nat.is_le(1n, to) && Nat.is_le(Nat.sub(i, j), to)) && Nat.is_le(to, top), a3, K.and.i(Nat.is_le(1n, to) && Nat.is_le(Nat.sub(i, j), to), Nat.is_le(to, top), K.and.i(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to), one, e2), to2), e3)))

def slide.run(+own9: Gv9.Low, k: Nat, +n: Nat, +x: Nat, +i: Nat, +j: Nat, +m: Ws(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(Gv9.Lo(own9), j),
  +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +to2: Sp.Le(to, top), +sum: {Nat.add(n, i) == top : Nat}, +fuel: Sp.Le(1n+n, k), +h: Me0.Slides(n, x, to, top, m, i), +one9: Sp.Le(1n, to), +fr9: Gv9.Free(own9, j, Nat.sub(top, j))) ->
  {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), fs) ==
    Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}:
  match k:
    case 0n:
      K.ff({Sp0.Fn.run(own9, 0n, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), fs) ==
        Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}, fuel)
    case 1n+(+q):
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +it = {(%sum : Sp.Le(i, _); L.le.up(n, i)) : Sp.Le(i, top)}
      +cn = Nat.sub(top, i)
      +ecn = {(%sum : {Nat.sub(_, i) == n : Nat}; %K.add.comm(i, n) : {Nat.sub(_, i) == n : Nat}; K.sub.add(i, n)) : {cn == n : Nat}}
      +m1 = Bm.Down(cn, Nat.sub(i, j), to, top, m, i, j)
      +m2 = Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j)
      +em = {(%Equal.sym(Nat, cn, n, ecn) : {Bm.Down(_, Nat.sub(i, j), to, top, m, i, j) == m2 : Ws()}; %Equal.sym(Nat, Nat.sub(i, j), x, dx) : {Bm.Down(n, _, to, top, m, i, j) == m2 : Ws()}; down.put(n, x, to, top, m, i, j, ji)) : {m1 == m2 : Ws()}}
      +rt = {(%e : {Bm.Slide.right(m, i, j, to, top, _) == True{} : Bool}; right(n, x, to, top, m, i, j, end, Gv9.two(own9, j, two), ji, it, te, one9, dx, xt, to2, ecn, h)) : {Bm.Slide.right(m, i, j, to, top, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())) == True{} : Bool}}
      +ent = {Bm.Entry{[Nt.Wd.adr{Nat.add(cn, i)}, Nt.Wd.adr{Nat.add(cn, j)}], Hp.State.of(m1, r, g)} : Bm.Entry}
      Mc.fun.mark(own9, Nt.Fn.rt{Rt.Rt.slide()}, 2n, Rl.Slide.code(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, r, g), fs, [Nt.Wd.adr{Nat.add(cn, i)}, Nt.Wd.adr{Nat.add(cn, j)}], Hp.State.of(m1, r, g), Nt.Wd.num{0n}, Hp.State.of(m2, r, g), found, {==}, {==},
        (%Equal.sym(Bool, Bm.Slide.right(m, i, j, to, top, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), True{}, rt) : {Bool.pick(Maybe<&2, Bm.Entry>, _, Some{ent}, None{}) == Some{ent} : Maybe<&2, Bm.Entry>}; {==}),
        K.and.i(Ck.Puts.ok(Gv9.rule(own9), j, Nat.sub(top, j)), True{}, Mc.puts(own9, j, Nat.sub(top, j), two, fr9), {==}),
        Me0.slide.run(1n+q, n, x, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, Gv9.two(own9, j, two), te, ji, dx, xt, tt, to2, sum, fuel, h),
        Inr{(O.lt.no(Nat.add(cn, i), top, (%Equal.sym(Nat, cn, n, ecn) : Sp.Le(top, Nat.add(_, i)); L.eq.le(top, Nat.add(n, i), sum))), (Nt.Wd.num{0n}, ({==}, Equal.cong(Ws(), Nt.Res, z => Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(z, r, g)}, m1, m2, em))))})

def slide.lane(+own9: Gv9.Low, +k: Nat, +n: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +y: Rt.Layout, +ps: Lr.Places, +xs: List<&2, Nt.Wd>, +placed: Lr.Placed(xs, ps), +gs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(Gv9.Lo(own9), j),
  +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +to2: Sp.Le(to, top), +sum: {Nat.add(n, i) == top : Nat}, +fuel: Sp.Le(1n+n, k), +h: Me0.Slides(n, x, to, top, m, i), +one9: Sp.Le(1n, to), +fr9: Gv9.Free(own9, j, Nat.sub(top, j))) ->
  {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Lr.State.wide(Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), xs), gs) ==
    Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), xs)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)
  +t = Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)
  +ws = {[Nt.Wd.adr{i}, Nt.Wd.adr{j}] : List<&2, Nt.Wd>}
  +one = {[Me0.Slide.fun()] : List<&2, Nt.Fun>}
  Equal.trans(Nt.Res, Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, ws, Lr.State.wide(s, xs), gs), Lr.Res.wide(Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, ws, s, one), xs), Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(t, xs)},
    Lr0.same(own9, 12n, k, ws, s, {==}, y, ps, xs, placed, [12n], one, gs, Me0.Slide.entries(y, ps, gs, found), {==}),
    Equal.cong(Nt.Res, Nt.Res, r => Lr.Res.wide(r, xs), Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, ws, s, one), Nt.Res.ret{Nt.Wd.num{0n}, t},
      slide.run(own9, k, n, x, i, j, m, hp, lim, from, to, top, full, en, next, g, one, {==}, end, e, c, two, te, ji, dx, xt, tt, to2, sum, fuel, h, one9, fr9)))
