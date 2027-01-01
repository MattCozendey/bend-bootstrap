# The places of a lane where its turns store
# ==========================================
#
# ./lanes_own_rule.bend says of each touch that it is the lane's own, and its text speaks of loads and stores alike. Here is what holds of a store: it is in a zone of the lane (Zones of ./lanes_rest.bend). LEMMA touches: so each store of a turn that the track allows is there.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as Ts
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/stores_both.bend as Bo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_first.bend as Fi
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_block.bend as Bl
import ./lanes_host_starts.bend as Hs
import ./lanes_marked.bend as Ma
import ./kept_here.bend as Hk
import ./lanes_kept_rule.bend as Kr
import ./lanes_here_thin.bend as Ht
import ./lanes_known_on.bend as Ko
import ./lanes_own_rule.bend as Os
import ./lanes_own_zones.bend as Oz
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Ah
import ./lanes_saved.bend as Sa
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_like.bend as Il
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_owned.bend as Ow
import ./lanes_inside_touch.bend as To
import ./lanes_inside_save.bend as Sv
import ./lanes_apart.bend as Ap
import ./lanes_turn_reads.bend as Tr2
import ./lanes_control_zero.bend as Cz
import ./lanes_done_asks.bend as Da
import ./lanes_cap_stays.bend as Cs
import ./lanes_jump_rest.bend as Jr
import ./lanes_x2_lives.bend as Xl
import ./lanes_walk_turn.bend as Wt
import ./lanes_rest_view.bend as Rv

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Ps() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

# A store in a place
# ------------------

# the word x is in the place z, one of ps
def Has(ps: Ps(), +x: Nat) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.Alt(Gc.And(Gc.Le(a, x), Gc.Le(1n+x, Nat.add(n, a))), Has(rest, x))

def has.app(as: Ps(), +bs: Ps(), +x: Nat, h: Gc.Alt(Has(as, x), Has(bs, x))) -> Has(List.append(&2, Gc.Spot, as, bs), x):
  match as h:
    case Nil{} Inl{e}:
      Empty.absurd(Has(bs, x), e)
    case Nil{} Inr{b}:
      b
    case Con{Gc.Spot{_, _}, _} Inl{Inl{a}}:
      Inl{a}
    case Con{Gc.Spot{_, _}, +rest} Inl{Inr{a}}:
      Inr{has.app(rest, bs, x, Inl{a})}
    case Con{Gc.Spot{_, _}, +rest} Inr{b}:
      Inr{has.app(rest, bs, x, Inr{b})}

def one(+a: Nat, +n: Nat, +i: U32, +lo: Gc.Le(a, Mo.Word.of(i)), +hi: Gc.Le(1n+Mo.Word.of(i), Nat.add(n, a))) -> Yes(Zo.Zone.has(Zo.Zone{True{}, 1, Nat.double(a), Nat.double(n)}, T.Touch{True{}, 1, i})):
  +x = Mo.Word.of(i)
  +j = U32.to_nat(i)
  +l = {K.le.trans(Nat.double(a), Nat.double(x), j, Ma.double.le(a, x, lo), Os.low(i)) : Gc.Le(Nat.double(a), j)}
  +h = {K.le.trans(1n+j, 2n+Nat.double(x), Nat.add(Nat.double(n), Nat.double(a)), Os.high(i), Os.above(n, a, x, hi)) : Gc.Le(1n+j, Nat.add(Nat.double(n), Nat.double(a)))}
  K.and.i(Nat.is_le(Nat.double(a), j), Nat.is_lt(j, Nat.add(Nat.double(a), Nat.double(n))), l, K.le.lt(j, Nat.add(Nat.double(a), Nat.double(n)), (%K.add.comm(Nat.double(n), Nat.double(a)) : Gc.Le(1n+j, _); h)))

def spots.on(+a: Zo.Zone, +ps: Ps(), +i: U32, h: Hp.Ex(Zo.Zone, z => Gc.And(Oz.In(Sa.Spots(ps), z), Yes(Zo.Zone.has(z, T.Touch{True{}, 1, i}))))) -> Hp.Ex(Zo.Zone, z => Gc.And(Oz.In(Con{a, Sa.Spots(ps)}, z), Yes(Zo.Zone.has(z, T.Touch{True{}, 1, i})))):
  (+z, (m, q)) = h
  (z, (Inr{m}, q))

def spots(ps: Ps(), +i: U32, h: Has(ps, Mo.Word.of(i))) -> Hp.Ex(Zo.Zone, z => Gc.And(Oz.In(Sa.Spots(ps), z), Yes(Zo.Zone.has(z, T.Touch{True{}, 1, i})))):
  match ps h:
    case Nil{} e:
      Empty.absurd(Hp.Ex(Zo.Zone, z => Gc.And(Oz.In(Sa.Spots(Nil{}), z), Yes(Zo.Zone.has(z, T.Touch{True{}, 1, i})))), e)
    case Con{Gc.Spot{+a, +n}, _} Inl{Tuple{+lo, +hi}}:
      (Zo.Zone{True{}, 1, Nat.double(a), Nat.double(n)}, (Inl{{==}}, one(a, n, i, lo, hi)))
    case Con{Gc.Spot{+a, +n}, +rest} Inr{r}:
      spots.on(Zo.Zone{True{}, 1, Nat.double(a), Nat.double(n)}, rest, i, spots(rest, i, r))

# The places of the lane
# ----------------------

def Of(+ss: Lanes(), +l: Nat, +s: S.Space) -> Data:
  {S.Spaces.of(ss, l) == Some{s} : Maybe<&2, S.Space>}

def own.if(b: Bool, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +rest: Lanes(), h: {Bool.pick(Maybe<&2, S.Space>, b, Some{u}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}, i: Of(rest, l, s) -> Hp.Ex(Nat, j => {Re.Lanes.only(rest, l) == [S.Lane{j, s}] : Lanes()})) ->
  Hp.Ex(Nat, j => {Bool.pick(Lanes(), b, [S.Lane{k, u}], Re.Lanes.only(rest, l)) == [S.Lane{j, s}] : Lanes()}):
  match b:
    case True{}:
      (k, Equal.cong(S.Space, Lanes(), t => [S.Lane{k, t}], u, s, K.some.inj(S.Space, u, s, h)))
    case False{}:
      i(h)

def own(ss: Lanes(), +l: Nat, +s: S.Space, h: Of(ss, l, s)) -> Hp.Ex(Nat, j => {Re.Lanes.only(ss, l) == [S.Lane{j, s}] : Lanes()}):
  match ss h:
    case Nil{} h:
      K.none.some(S.Space, Hp.Ex(Nat, j => {Re.Lanes.only(Nil{}, l) == [S.Lane{j, s}] : Lanes()}), s, h)
    case Con{S.Lane{+k, +u}, +rest} h:
      own.if(Nat.is_eq(k, l), k, l, u, s, rest, h, e => own(rest, l, s, e))

def All(+j: Nat, +l: Nat, +y: Rt.Layout, +s: S.Space) -> Ps():
  List.append(&2, Gc.Spot, Re.Whole([S.Lane{j, s}], l), S.Spaces.spans([S.Lane{j, s}], y))

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def halves(+i: U32) -> Gc.Le(Mo.Word.of(i), U32.to_nat(i)):
  +x = Mo.Word.of(i)
  K.le.trans(x, Nat.double(x), U32.to_nat(i), Xl.double.le(x), Os.low(i))

# no buffer has more words
def few(+i: U32, +w: Mm.Buffers, +b: U32, h: W.In(w, b, i)) -> Gc.Le(1n+U32.to_nat(i), 1073741824n):
  (+n, (_, +q)) = h
  Cz.below(i, 1073741824, K.and.l(U32.is_lt(i, 1073741824), U32.is_lt(i, n), q))

def ahead(+old: Nat, +i: U32, +f: Gc.Le(1n+U32.to_nat(i), 1073741824n)) -> Gc.Le(1n+Mo.Word.of(i), Nat.add(Re.Ahead(), old)):
  +x = Mo.Word.of(i)
  K.le.trans(1n+x, 1n+U32.to_nat(i), Nat.add(Re.Ahead(), old), halves(i), K.le.trans(1n+U32.to_nat(i), 1073741824n, Nat.add(Re.Ahead(), old), f, K.le.trans(1073741824n, Re.Ahead(), Nat.add(Re.Ahead(), old), {==}, K.le.add(Re.Ahead(), old))))

def Room(l: Nat, +i: U32) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Gc.Le(1n, Mo.Word.of(i))

def last(l: Nat, +j: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +max: Nat, +i: U32, +f: Gc.Le(1n+U32.to_nat(i), 1073741824n), +lo: Gc.Le(old, Mo.Word.of(i)), +hi: Gc.Le(1n+Mo.Word.of(i), Nat.mul(max, Nt.Page.words())), pc: Os.Piece(l, max, S.Space{start, lim, base, old, r, ly})) -> Has(All(j, l, y, S.Space{start, lim, base, old, r, ly}), Mo.Word.of(i)):
  match l pc:
    case 0n _:
      Inr{Inl{(lo, ahead(old, i, f))}}
    case 1n+_ +pe:
      +end = Gc.Regs.end(r)
      +d = Nat.add(Nat.sub(end, old), old)
      Inr{Inr{Inl{(lo, K.le.trans(1n+Mo.Word.of(i), Nat.mul(max, Nt.Page.words()), d, hi, K.le.trans(Nat.mul(max, Nt.Page.words()), end, d, pe, Os.up(end, old))))}}}

def span(l: Nat, +j: Nat, +y: Rt.Layout, +s: S.Space, +x: Nat, h: Has(S.Spaces.spans([S.Lane{j, s}], y), x)) -> Has(All(j, l, y, s), x):
  has.app(Re.Whole([S.Lane{j, s}], l), S.Spaces.spans([S.Lane{j, s}], y), x, Inr{h})

def placed(+l: Nat, +j: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +max: Nat, +p: Nat, +i: U32, +f: Gc.Le(1n+U32.to_nat(i), 1073741824n), +eb: {Nat.add(p, S.Watch.words()) == base : Nat}, pc: Os.Piece(l, max, S.Space{start, lim, base, old, r, ly}), h: Os.Found(y, R.Places{start, lim, old}, p, max, Mo.Word.of(i))) ->
  Has(All(j, l, y, S.Space{start, lim, base, old, r, ly}), Mo.Word.of(i)):
  match h:
    case Tuple{_, Inl{Tuple{+lo, +up0}}}:
      span(l, j, y, S.Space{start, lim, base, old, r, ly}, Mo.Word.of(i), Inl{(%Equal.sym(Nat, Nat.sub(base, S.Watch.words()), p, Os.base.sub(p, base, eb)) : Gc.And(Gc.Le(_, Mo.Word.of(i)), Gc.Le(1n+Mo.Word.of(i), Nat.add(S.Watch.words(), _))); (lo, up0))})
    case Tuple{_, Inr{Inl{Tuple{+lo, +h1}}}}:
      +room = Nat.add(Rt.Layout.spare(y), lim)
      span(l, j, y, S.Space{start, lim, base, old, r, ly}, Mo.Word.of(i), Inr{Inl{(lo, K.le.trans(1n+Mo.Word.of(i), room, Nat.add(Nat.sub(room, start), start), h1, Os.up(room, start)))}})
    case Tuple{+hi, Inr{Inr{+lo}}}:
      last(l, j, y, start, lim, base, old, r, ly, max, i, f, lo, hi, pc)

# the word 0 is of the first lane
def low(l: Nat, +j: Nat, +y: Rt.Layout, +s: S.Space, +i: U32, a: Room(l, i), h: Gc.Alt(Gc.Le(1n, Mo.Word.of(i)), Gc.Le(1n+Mo.Word.of(i), 1n)), g: Gc.Le(1n, Mo.Word.of(i)) -> Has(All(j, l, y, s), Mo.Word.of(i))) -> Has(All(j, l, y, s), Mo.Word.of(i)):
  match l s a h:
    case _ _ _ Inl{e}:
      g(e)
    case 0n S.Space{_, _, _, _, _, _} _ Inr{z}:
      Inl{(K.le.of_zero(Mo.Word.of(i)), z)}
    case 1n+_ _ a Inr{_}:
      g(a)

# LEMMA. A store of the memory that the rule allows
def memory(+n9: Nat, +l: Nat, +j: Nat, +y: Rt.Layout, +m: Os.Words(), +ks: Ps(), x: Ss.Fix, p: Bl.Where, s: S.Space, +i: U32, +big: Gc.Le(Hs.Word.count(), n9), +e: {Jr.Fix.y(x) == y : Rt.Layout}, wh: Bl.Where.is(l, y, Ht.Thin(l, m, ks, s), s, p), pc: Os.Piece(l, Ss.Fix.max(x), s), +four: Gc.Le(4n, Os.Where.list(p)), a: Room(l, i), +f: Gc.Le(1n+U32.to_nat(i), 1073741824n),
  +may: Yes(Mo.Touch.may(Kr.Rule(n9, x, p), T.Touch{True{}, 1, i}))) -> Has(All(j, l, y, s), Mo.Word.of(i)):
  match x p s wh:
    case Ss.Fix{+y2, _, +max, _, _} Bl.Where{+q, _, +kk, +w, _, _} S.Space{+start, +lim, +base, +old, +r, +ly} Tuple{+eq, Tuple{_, Tuple{+eb, _}}}:
      +x0 = Mo.Word.of(i)
      +o = {Cs.put.out(Gv9.Off(Hk.Wd(y2, q, w, kk, max, n9)), x0, may) : No(Ck.In(Gv9.Off(Hk.Wd(y2, q, w, kk, max, n9)), x0))}
      +no = {(%e : No(Ck.In(Gv9.Off(Hk.Wd(_, R.Places{start, lim, old}, w, kk, max, n9)), x0)); (%eq : No(Ck.In(Gv9.Off(Hk.Wd(y2, _, w, kk, max, n9)), x0)); o)) : No(Ck.In(Gv9.Off(Hk.Wd(y, R.Places{start, lim, old}, w, kk, max, n9)), x0))}
      low(l, j, y, S.Space{start, lim, base, old, r, ly}, i, a, M.le.or(1n, x0), +one =>
        placed(l, j, y, start, lim, base, old, r, ly, max, w, i, f, eb, pc, Os.found(n9, y, start, lim, old, w, kk, max, x0, four, K.le.trans(x0, Hs.Word.count(), n9, Os.few(i), big), one, no)))

# In the zones
# ------------

def Ok(+g: N.Prog, +l: Nat, +cs: S.Cells, +b: U32, +i: U32) -> Data:
  Yes(Il.Ok(Is.Zones(g, l, cs), Ko.Start(l, N.Prog.two(g)), b, i))

def zones.in(+g: N.Prog, +l: Nat, +cs: S.Cells, +i: U32, h: Hp.Ex(Zo.Zone, z => Gc.And(Oz.In(Sa.Spots(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))), z), Yes(Zo.Zone.has(z, T.Touch{True{}, 1, i}))))) -> Ok(g, l, cs, 1, i):
  (+z, (m, q)) = h
  +qs = {Sa.Spots(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))) : Zo.Zones()}
  Oz.have(Is.Zones(g, l, cs), z, T.Touch{True{}, 1, i}, Oz.right(Sa.Control(Is.Start(l, N.Prog.two(g)), N.Prog.two(g)), List.append(&2, Zo.Zone, Sa.Arrays(l), qs), z, Oz.right(Sa.Arrays(l), qs, z, m)), q)

def has.all(+ss: Lanes(), +l: Nat, +y: Rt.Layout, +s: S.Space, +x: Nat, e: Hp.Ex(Nat, j => {Re.Lanes.only(ss, l) == [S.Lane{j, s}] : Lanes()}), h: @+j: Nat -> Has(All(j, l, y, s), x)) -> Has(Re.Own.all(ss, l, y), x):
  (+j, +e1) = e
  %Equal.sym(Lanes(), Re.Lanes.only(ss, l), [S.Lane{j, s}], e1) : Has(List.append(&2, Gc.Spot, Re.Whole(_, l), S.Spaces.spans(_, y)), x)
  h(j)

def memory.in(+g: N.Prog, +l: Nat, +cs: S.Cells, +s: S.Space, +i: U32, o: Of(N.Cells.lanes(cs), l, s), h: @+j: Nat -> Has(All(j, l, N.Prog.layout(g), s), Mo.Word.of(i))) -> Ok(g, l, cs, 1, i):
  +y = {N.Prog.layout(g) : Rt.Layout}
  +ss = {N.Cells.lanes(cs) : Lanes()}
  zones.in(g, l, cs, i, spots(Re.Own.all(ss, l, y), i, has.all(ss, l, y, s, Mo.Word.of(i), own(ss, l, s, o), h)))

def links.in(+a: Nat, +two: Nat, +j: Nat, +h: Gc.Le(1n+j, Sl.Slice.links(two))) -> Gc.Le(1n+Nat.add(a, j), Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n))):
  Li.lin([a, j, Nat.mul(32n, two)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{122n}, Li.Ex.v{2n}}}, {==}, (h, {==}))

def control.in(+g: N.Prog, +l: Nat, +cs: S.Cells, +i: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +lo: Gc.Le(16n, U32.to_nat(i)), +hi: Gc.Le(1n+U32.to_nat(i), Sl.Slice.links(N.Prog.two(g)))) -> Ok(g, l, cs, 0, i):
  +two = N.Prog.two(g)
  +a = Is.Start(l, two)
  +j = {U32.to_nat(i) : Nat}
  +z = {Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)} : Zo.Zone}
  +e = {(%(Ar.as.nat(i)) : {U32.to_nat(U32.add(Gr.U(a), _)) == Nat.add(a, j) : Nat}; Oz.place(l, two, j, hl, K.le.trans(1n+j, Sl.Slice.links(two), Sl.Slice.size(two), hi, K.le.right(128n, Sl.Slice.links(two))), ro)) : {U32.to_nat(U32.add(Gr.U(a), i)) == Nat.add(a, j) : Nat}}
  +f = {Li.lin([a, j], [Li.Hy{1n, Li.Ex.k{16n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, (lo, {==})) : Gc.Le(Nat.add(a, 6n), Nat.add(a, j))}
  +t = {K.le.lt(Nat.add(a, j), Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)), links.in(a, two, j, hi)) : Yes(Nat.is_lt(Nat.add(a, j), Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n))))}
  Oz.have(Is.Zones(g, l, cs), z, T.Touch{True{}, 0, U32.add(Gr.U(a), i)}, Inl{{==}}, (%Equal.sym(Nat, U32.to_nat(U32.add(Gr.U(a), i)), Nat.add(a, j), e) : Yes(Nat.is_le(Nat.add(a, 6n), _) && Nat.is_lt(_, Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n))));
    K.and.i(Nat.is_le(Nat.add(a, 6n), Nat.add(a, j)), Nat.is_lt(Nat.add(a, j), Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n))), f, t)))

def arrays.in(l: Nat, +g: N.Prog, +cs: S.Cells, +i: U32, +f: Gc.Le(1n+U32.to_nat(i), 1073741824n), e: {Ow.Helps(l) == False{} : Bool}) -> Ok(g, l, cs, 2, i):
  match l e:
    case 0n _:
      +two = N.Prog.two(g)
      +z = {Zo.Zone{True{}, 2, 0n, 1073741824n} : Zo.Zone}
      Oz.have(Is.Zones(g, 0n, cs), z, T.Touch{True{}, 2, i}, Oz.right(Sa.Control(Is.Start(0n, two), two), List.append(&2, Zo.Zone, Sa.Arrays(0n), Sa.Spots(Re.Own.all(N.Cells.lanes(cs), 0n, N.Prog.layout(g)))), z, Inl{{==}}), K.and.i(Nat.is_le(0n, U32.to_nat(i)), Nat.is_lt(U32.to_nat(i), 1073741824n), K.le.of_zero(U32.to_nat(i)), K.le.lt(U32.to_nat(i), 1073741824n, f)))
    case 1n++p e:
      K.ft(Ok(g, 1n+p, cs, 2, i), e)

# One store of the turn
# ---------------------

def calm.at(ts: T.Touches(), +hp: Bool, +t: T.Touch, +h: Yes(To.All.calm(hp, ts)), g: Ts.In(t, ts)) -> Yes(To.Touch.calm(hp, t)):
  match ts g:
    case Nil{} z:
      Empty.absurd(Yes(To.Touch.calm(hp, t)), z)
    case Con{+x, +rest} Inl{+e}:
      %Equal.sym(T.Touch, t, x, e) : Yes(To.Touch.calm(hp, _))
      K.and.l(To.Touch.calm(hp, x), To.All.calm(hp, rest), h)
    case Con{+x, +rest} Inr{z}:
      calm.at(rest, hp, t, K.and.r(To.Touch.calm(hp, x), To.All.calm(hp, rest), h), z)

def high.at(ts: T.Touches(), +t: T.Touch, h: Mr.High.all(ts), g: Ts.In(t, ts)) -> Mr.High.one(t):
  match ts h g:
    case Nil{} _ z:
      Empty.absurd(Mr.High.one(t), z)
    case Con{+x, _} Tuple{a, _} Inl{+e}:
      %Equal.sym(T.Touch, t, x, e) : Mr.High.one(_)
      a
    case Con{_, +rest} Tuple{_, b} Inr{z}:
      high.at(rest, t, b, z)

def first.one(+i: U32, h: Ow.First.one(T.Touch{True{}, 1, i})) -> Gc.Le(1n, Mo.Word.of(i)):
  match h:
    case Inl{e}:
      K.ft(Gc.Le(1n, Mo.Word.of(i)), e)
    case Inr{g}:
      g

def first.in(ts: T.Touches(), +t: T.Touch, h: Ow.First.all(ts), g: Ts.In(t, ts)) -> Ow.First.one(t):
  match ts h g:
    case Nil{} _ z:
      Empty.absurd(Ow.First.one(t), z)
    case Con{+x, _} Tuple{a, _} Inl{+e}:
      %Equal.sym(T.Touch, t, x, e) : Ow.First.one(_)
      a
    case Con{_, +rest} Tuple{_, b} Inr{z}:
      first.in(rest, t, b, z)

def first.at(l: Nat, +ts: T.Touches(), +i: U32, h: Ow.Firsts(l, ts), g: Ts.In(T.Touch{True{}, 1, i}, ts)) -> Room(l, i):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ h:
      first.one(i, first.in(ts, T.Touch{True{}, 1, i}, h, g))

# what holds of the touches of the turn
def Fine(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +p: Bl.Where, +ts: T.Touches()) -> Data:
  Gc.And(Gc.And(Yes(Mo.Touches.may(Kr.Rule(n9, x, p), ts)), Yes(Fi.Touches.may(Gr.U(N.Prog.two(g)), ts))), Gc.And(Yes(To.All.calm(Ow.Helps(l), ts)), Gc.And(Ow.Firsts(l, ts), Mr.High.all(ts))))

# where the lane is
def Stand(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Ps(), +s: S.Space, +p: Bl.Where) -> Data:
  Gc.And(Gc.And(Gc.And(Gc.Le(Hs.Word.count(), n9), {Jr.Fix.y(x) == N.Prog.layout(g) : Rt.Layout}), Gc.And(Bl.Where.is(l, N.Prog.layout(g), Ht.Thin(l, m, ks, s), s, p), Gc.And(Os.Piece(l, Ss.Fix.max(x), s), Gc.Le(4n, Os.Where.list(p))))), Gc.And(Of(N.Cells.lanes(cs), l, s), Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g)))))

def high.one(+i: U32, h: Mr.High.one(T.Touch{True{}, 0, i})) -> Gc.Le(16n, U32.to_nat(i)):
  match h:
    case Inl{e}:
      K.ft(Gc.Le(16n, U32.to_nat(i)), e)
    case Inr{g}:
      g

def under(+two: Nat, +i: U32, +f: Tr2.Fits(two), +h: Yes(Fi.Touch.may(Gr.U(two), T.Touch{True{}, 0, i}))) -> Gc.Le(1n+U32.to_nat(i), Sl.Slice.links(two)):
  Tr2.under(two, i, f, K.and.r(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5], i)), Ls.Under(Gr.U(two), i), h))

def two.fits(+two: Nat, +ro: Re.Room(two)) -> Tr2.Fits(two):
  Nu.fits.le(Nm.n32(), two, Nat.mul(64n, Sl.Slice.size(two)), Li.lin([two], [], Li.Ex.v{0n}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==}), Rv.fits(two, ro))

def store.zero(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Ps(), +s: S.Space, +p: Bl.Where, +ts: T.Touches(), +i: U32, st: Stand(n9, g, x, l, cs, m, ks, s, p), h: Fine(n9, g, x, l, p, ts), +q: Ts.In(T.Touch{True{}, 0, i}, ts)) -> Ok(g, l, cs, 0, i):
  (_, (_, (+hl, +ro))) = st
  ((_, +lo), (_, (_, +hi))) = h
  +two = N.Prog.two(g)
  control.in(g, l, cs, i, hl, ro, high.one(i, high.at(ts, T.Touch{True{}, 0, i}, hi, q)), under(two, i, two.fits(two, ro), Da.may.at(ts, Gr.U(two), T.Touch{True{}, 0, i}, q, lo)))

def store.one(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Ps(), +s: S.Space, +p: Bl.Where, +ts: T.Touches(), +i: U32, +f: Gc.Le(1n+U32.to_nat(i), 1073741824n), st: Stand(n9, g, x, l, cs, m, ks, s, p), h: Fine(n9, g, x, l, p, ts), +q: Ts.In(T.Touch{True{}, 1, i}, ts)) -> Ok(g, l, cs, 1, i):
  (((+big, +e), (+wh, (+pc, +four))), (+o, _)) = st
  ((+may, _), (_, (+fi, _))) = h
  memory.in(g, l, cs, s, i, o, +j => memory(n9, l, j, N.Prog.layout(g), m, ks, x, p, s, i, big, e, wh, pc, four, first.at(l, ts, i, fi, q), f, Cs.may.in(ts, Kr.Rule(n9, x, p), T.Touch{True{}, 1, i}, may, q)))

def as(+ts: T.Touches(), +i: U32, +b: U32, +k: U32, +e: {b == k : U32}, q: Ts.In(T.Touch{True{}, b, i}, ts)) -> Ts.In(T.Touch{True{}, k, i}, ts):
  %e : Ts.In(T.Touch{True{}, _, i}, ts)
  q

def store.is(hp: Bool, +n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Ps(), +s: S.Space, +p: Bl.Where, +ts: T.Touches(), +b: U32, +i: U32, +f: Gc.Le(1n+U32.to_nat(i), 1073741824n), +st: Stand(n9, g, x, l, cs, m, ks, s, p), +h: Fine(n9, g, x, l, p, ts), +q: Ts.In(T.Touch{True{}, b, i}, ts), +eh: {Ow.Helps(l) == hp : Bool}, +c: Yes(To.Place.calm(hp, True{}, b))) -> Ok(g, l, cs, b, i):
  match hp eh c:
    case True{} _ +c:
      Ow.or.case(Ok(g, l, cs, b, i), U32.is_eq(b, 0), U32.is_eq(b, 1), c,
        +k => (%Equal.sym(U32, b, 0, Ow.eq(b, 0, k)) : Ok(g, l, cs, _, i); store.zero(n9, g, x, l, cs, m, ks, s, p, ts, i, st, h, as(ts, i, b, 0, Ow.eq(b, 0, k), q))),
        +k => (%Equal.sym(U32, b, 1, Ow.eq(b, 1, k)) : Ok(g, l, cs, _, i); store.one(n9, g, x, l, cs, m, ks, s, p, ts, i, f, st, h, as(ts, i, b, 1, Ow.eq(b, 1, k), q))))
    case False{} +eh +c:
      Ow.or.case(Ok(g, l, cs, b, i), U32.is_eq(b, 0), U32.is_eq(b, 1) || U32.is_eq(b, 2), c,
        +k => (%Equal.sym(U32, b, 0, Ow.eq(b, 0, k)) : Ok(g, l, cs, _, i); store.zero(n9, g, x, l, cs, m, ks, s, p, ts, i, st, h, as(ts, i, b, 0, Ow.eq(b, 0, k), q))),
        r => Ow.or.case(Ok(g, l, cs, b, i), U32.is_eq(b, 1), U32.is_eq(b, 2), r,
          +k => (%Equal.sym(U32, b, 1, Ow.eq(b, 1, k)) : Ok(g, l, cs, _, i); store.one(n9, g, x, l, cs, m, ks, s, p, ts, i, f, st, h, as(ts, i, b, 1, Ow.eq(b, 1, k), q))),
          +k => (%Equal.sym(U32, b, 2, Ow.eq(b, 2, k)) : Ok(g, l, cs, _, i); arrays.in(l, g, cs, i, f, eh))))

# All stores
# ----------

def Puts(cs: St.Stores()) -> T.Touches():
  match cs:
    case Nil{}:
      Nil{}
    case Con{St.Store{b, i, _}, rest}:
      Con{T.Touch{True{}, b, i}, Puts(rest)}

def made.on(cs: St.Stores(), +t: T.Touch, +ts: T.Touches(), h: Il.Made(cs, ts)) -> Il.Made(cs, Con{t, ts}):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{_, _, _}, rest} Tuple{a, r}:
      (Inr{a}, made.on(rest, t, ts, r))

def made(cs: St.Stores()) -> Il.Made(cs, Puts(cs)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{St.Store{+b, +i, _}, +rest}:
      (Inl{{==}}, made.on(rest, T.Touch{True{}, b, i}, Puts(rest), made(rest)))

def all.ok(as: St.Stores(), +n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Ps(), +s: S.Space, +p: Bl.Where, +ts: T.Touches(), +v: Mm.Buffers, +st: Stand(n9, g, x, l, cs, m, ks, s, p), +h: Fine(n9, g, x, l, p, ts), t: St.There(as, v), d: Bo.Made(as, ts)) -> Il.Touches.ok(Puts(as), Is.Zones(g, l, cs), Ko.Start(l, N.Prog.two(g))):
  match as t d:
    case Nil{} _ _:
      Unit{}
    case Con{St.Store{+b, +i, _}, +rest} Tuple{t1, t2} Tuple{+d1, d2}:
      (store.is(Ow.Helps(l), n9, g, x, l, cs, m, ks, s, p, ts, b, i, few(i, v, b, t1), st, h, d1, {==}, calm.at(ts, Ow.Helps(l), T.Touch{True{}, b, i}, L.fst(Yes(To.All.calm(Ow.Helps(l), ts)), Gc.And(Ow.Firsts(l, ts), Mr.High.all(ts)), L.snd(Gc.And(Yes(Mo.Touches.may(Kr.Rule(n9, x, p), ts)), Yes(Fi.Touches.may(Gr.U(N.Prog.two(g)), ts))), Gc.And(Yes(To.All.calm(Ow.Helps(l), ts)), Gc.And(Ow.Firsts(l, ts), Mr.High.all(ts))), h)), d1)),
        all.ok(rest, n9, g, x, l, cs, m, ks, s, p, ts, v, st, h, t2, d2))

# LEMMA. Of the turn from t and v, which touches ts: it writes only what is of the lane
def writes(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Ps(), +s: S.Space, +p: Bl.Where, +ts: T.Touches(), +t: Mm.Buffers, +v: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, st: Stand(n9, g, x, l, cs, m, ks, s, p), h: Fine(n9, g, x, l, p, ts), d: Wt.Same(t, v, ts, t2, v2)) -> Sv.Writes(g, l, cs, v, v2):
  (+as, ((_, +e), ((_, +i), +q))) = d
  (Puts(as), (all.ok(as, n9, g, x, l, cs, m, ks, s, p, ts, v, st, h, i, q), (as, (e, (i, made(as))))))
