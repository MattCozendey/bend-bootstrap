# The engine: the host has the module
# ===================================
#
# LAW the_host_has_the_module (laws.bend). After any turns the host has each head, each part
# and each function of the program (host_turns), so what it joins is the module (host_join).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Compiler/Wasm/Link/proofs/num_new.bend as Nw
import ../../../Compiler/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Compiler/Wasm/Link/proofs/num_cells.bend as C
import ../../../Compiler/Wasm/Link/proofs/num_slots.bend as N
import ../../../Compiler/Wasm/Link/proofs/num_parts.bend as P
import ../../../Compiler/Wasm/Link/proofs/num_known.bend as Kn
import ../../../Compiler/Wasm/Link/proofs/num_rows.bend as Nr
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Compiler/Wasm/Link/proofs/fn_laws.bend as Fl
import ../spec.bend as Sp
import ./turns.bend as Tn
import ./laws.bend as Lw
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_fns.bend as Fn
import ./host_nums.bend as M
import ./host_join.bend as J
import ./host_places.bend as Pc
import ./host_turn.bend as T
import ./host_good.bend as Gd
import ./host_slot.bend as Sl
import ./host_sends.bend as Se
import ./host_turns.bend as Ts
# the proofs of the laws that are used here
import ./all_homes.bend as New
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/sums.bend as Su
import ./turn_homes.bend as Sturn_h
import ../../../Shared/proofs/kit.bend as Kit
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Num
import ../../../Compiler/Wasm/Link/proofs/num_func.bend as Num2
import ../../../Compiler/Wasm/Link/proofs/num_bytes.bend as Num3
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as Num4
import ../../../Compiler/Wasm/Link/proofs/num_at.bend as Num5
import ../../../Compiler/Wasm/Link/proofs/num_many.bend as Num6
import ../../../Compiler/Wasm/Link/proofs/num_tiles.bend as Num7
import ../../../Compiler/Wasm/Link/proofs/num_pages.bend as Num8
import ../../../Compiler/Wasm/Link/proofs/num_members.bend as Num9
import ./terms.bend as Te

# Parts
# -----

def parts.are(qs: L.Parts(), +t: Tn.Turn, +ts: Tn.Turns(), +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), s: M.Subs(qs, W.All(deep, Tn.Turns.linked(Con{t, ts})))) -> J.Parts.are(qs, Tn.Turns.pieces(Con{t, ts}, ps), Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+q, +rest}:
      (i, s2) = s
      (Ts.part(ts, t, ps, deep, ed, r, q, i), parts.are(rest, t, ts, ps, deep, ed, r, s2))

# The numbers in the code
# -----------------------

# the object of the home h in the list of the homes
def find.of(+t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), +h: Nt.Home) -> {G.Get(Tn.Turns.homes(Con{t, ts}), h) == Nb.Parts.find(Tn.Turns.homes(Con{t, ts}), h) : G.Obj()}:
  +t1 = Tn.Turns.homes(Con{t, ts})
  +c = Sturn_h.right.comes(t, ts, r)
  %Nw.get(t1, Tn.Turn.runtime(t), h, Lw.the_turns_new(t, ts, c)) : {G.Get(t1, h) == _ : G.Obj()}
  %Equal.sym(G.Reg(), Sa.Homes.of(t1), t1, Lw.the_turns_homes(t, ts, c)) : {G.Get(t1, h) == G.Get(_, h) : G.Obj()}
  {==}

def Tail(ns: M.Ns()) -> M.Ns():
  match ns:
    case Nil{}:
      ns
    case Con{_, rest}:
      rest

def First(ns: M.Ns()) -> Maybe<&2, Nb.Slot>:
  match ns:
    case Nil{}:
      None{}
    case Con{s, _}:
      Some{s}

# ns without its first k
def Past(ns: M.Ns(), k: Nat) -> M.Ns():
  match k:
    case 0n:
      ns
    case 1n+j:
      Tail(Past(ns, j))

def past.con(k: Nat, +s: Nb.Slot, +r: M.Ns()) -> {Past(Con{s, r}, 1n+k) == Past(r, k) : M.Ns()}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      %past.con(j, s, r) : {Tail(Past(Con{s, r}, 1n+j)) == Tail(_) : M.Ns()}
      {==}

def past.nil(k: Nat) -> {Past(Nil{}, k) == Nil{} : M.Ns()}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      %Equal.sym(M.Ns(), Past(Nil{}, j), Nil{}, past.nil(j)) : {Tail(_) == Nil{} : M.Ns()}
      {==}

def past.get(ns: M.Ns(), k: Nat) -> {M.At(ns, k) == First(Past(ns, k)) : Maybe<&2, Nb.Slot>}:
  match ns k:
    case Nil{} +j:
      %Equal.sym(M.Ns(), Past(ns, j), ns, past.nil(j)) : {M.At(ns, j) == First(_) : Maybe<&2, Nb.Slot>}
      %M.nil.at(j) : {_ == None{} : Maybe<&2, Nb.Slot>}
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+s, +rest} 1n++j:
      %Equal.sym(M.Ns(), Past(ns, 1n+j), Past(rest, j), past.con(j, s, rest)) : {M.At(rest, j) == First(_) : Maybe<&2, Nb.Slot>}
      past.get(rest, j)

# FACT: the host has all functions
def fns.are(+ns: M.Ns(), +t: Tn.Turn, +ts: Tn.Turns(), +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +k: Nat, +e: {Past(Gd.Slots(deep, Tn.Turns.linked(Con{t, ts})), k) == ns : M.Ns()}) -> J.Fns.are(ns, k, Tn.Turns.pieces(Con{t, ts}, ps), Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), Tn.Turns.linked(Con{t, ts})):
  match ns:
    case Nil{}:
      Unit{}
    case Con{+s, +rest}:
      -t7 = Tn.Turns.pieces(Con{t, ts}, ps)
      +t5 = Gd.good.of(t, ts, deep, ed, r)
      +t4 = Tn.Turn.runtime(t)
      +t3 = Tn.Turns.homes(Con{t, ts})
      +t1 = Tn.Turns.linked(Con{t, ts})
      +t13 = Lk.Linked.runtime(t1)
      +all = Gd.Slots(deep, t1)
      ({\{Nb.Slot.empty: g2 => Ts.free(ts, t, ps, deep, ed, r, Su.U(k), M.parts.frees(W.All(deep, t1), 0n, k, Gd.good.chain(deep, t1, t4, t3, t5), g2)); \{Nb.Slot.fn: +h => +u => +b => g2 => (-t11 = J.Slot.bytes(Nb.Slot.fn{h, u, b}, t4, t3, t1); (-t9 = Sl.Runs(t1, h, u, b, Su.U(k)); {\{Tuple: +i => en => (%en : {Sp.Host.at(t7, 70, _) == t11 : A.Bs()}; (%Equal.cong(Ob.Rows, A.Bs(), y => Ob.Body.bytes(b, y, Nil{}), Fn.Code.rows(Lk.Home.code(h, t1)), Nb.Slot.rows(Nb.Slot.fn{h, u, b}, t4, t3, t1), {\{Nt.Home.rt: i2 => Equal.cong(Ob.Obj, Ob.Rows, o => Lk.Linked.rows(o, t1), t13, t4, Lw.the_turns_runtime(t, ts)); \{Nt.Home.def: +s2 => +k2 => i2 => (+t12: Nt.Home = Nt.Home.def{s2, k2}; {\{Tuple: +p => \{Tuple: e2 => \{Tuple: _ => \{Tuple: _ => er => (+h2 = {t12 : Nt.Home}; Equal.trans(Ob.Rows, Fn.Code.rows(Lk.Home.code(h2, t1)), Lk.Linked.rows(p, t1), Nb.Slot.rows(Nb.Slot.fn{h2, u, b}, t4, t3, t1), er, (%Equal.sym(G.Obj(), Nb.Parts.find(Con{Nb.Part{Nt.Home.rt{}, t4}, t3}, h2), Some{p}, Kn.find.rest(h2, t4, t3, p, Lw.the_turns_new(t, ts, Sturn_h.right.comes(t, ts, r)), (%find.of(t, ts, r, h2) : {_ == Some{p} : G.Obj()}; e2))) : {Lk.Linked.rows(p, t1) == Lk.Linked.rows(Maybe.default(&2, Ob.Obj, _, t4), t1) : Ob.Rows}; {==}))); \{}}; \{}}; \{}}; \{}} : @o2: Gd.Obj.is(t1, t3, t12, u, b) -> {Fn.Code.rows(Lk.Home.code(t12, t1)) == Nb.Slot.rows(Nb.Slot.fn{t12, u, b}, t4, t3, t1) : Ob.Rows}}(Gd.its.obj(t, ts, r, s2, k2, u, b, i2))); \{}}} : @h3: Nt.Home -> @i2: Fn.Is(t1, h3, u, b) -> {Fn.Code.rows(Lk.Home.code(h3, t1)) == Nb.Slot.rows(Nb.Slot.fn{h3, u, b}, t4, t3, t1) : Ob.Rows}}(h, i)) : {Sp.Host.at(t7, 70, Fn.Num(t1, h, u)) == _ : A.Bs()}; Ts.fn(ts, t, ps, deep, ed, r, h, u, b, i))); \{}} : @w2: t9 -> {Sp.Host.at(t7, 70, Su.U(k)) == t11 : A.Bs()}}({\{Inl: lt => (+o = t13; +m = Lk.Runtime.free(Lk.Obj.count(o)); {\{Tuple: e1 => \{Tuple: e2 => e3 => (%e1 : Sl.Runs(t1, _, u, b, Su.U(k)); %e2 : Sl.Runs(t1, Nt.Home.rt{}, _, b, Su.U(k)); (e3, {==})); \{}}; \{}} : @i2: M.Runs(Lk.Obj.bodies(t13), 0n, k, h, u, b) -> t9}(M.runs.at(Lk.Obj.bodies(o), k, 0n, m, Nb.Parts.slots(W.Tail(deep, t1)), h, u, b, (%Sl.first.is(o) : Kit.Yes(Nat.is_lt(k, N.Len(_))); lt), (%Sl.first.is(o) : {M.At(Nb.Slots.of(_, Nb.Parts.slots(W.Tail(deep, t1))), k) == M.Fun(h, u, b) : Maybe<&2, Nb.Slot>}; g2)))); \{Inr: +e => (+l = t1; +t8 = M.past.get(Sl.First(l), Nb.Parts.slots(W.Tail(deep, l)), k, h, u, b, e, g2); +j = Nat.sub(k, N.Len(Sl.First(l))); %e : Sl.Runs(l, h, u, b, Su.U(_)); {\{Nt.Home.rt: \{Tuple: _ => \{Tuple: d2 => _ => Kit.ff(Sl.Runs(t1, Nt.Home.rt{}, u, b, Su.U(Nat.add(N.Len(Sl.First(t1)), j))), d2); \{}}; \{}}; \{Nt.Home.def: s => k2 => \{Tuple: \{Tuple: +o2 => \{Tuple: +e4 => +fn => \{Tuple: _ => w => (+l2 = t1; +t6 = Su.U(Nat.add(N.Len(Sl.First(l2)), j)); +h0 = {Nt.Home.def{s, k2} : Nt.Home}; -t10 = Sa.Parts.where(W.All(deep, l2), Num2.Fn(h0, u, b)); +ok = t5; Sl.member.of(Lk.Homes.get(Lk.Member, h0, Lk.Linked.members(l2)), l2, o2, u, b, t6, (%e4 : {Num.Its(Lk.Linked.members(l2), h0) == _ : G.Obj()}; Lw.the_turns_objects(t, ts, Sturn_h.right.comes(t, ts, r), h0, {==})), fn, Equal.trans(U32, Nb.Num.fn(l2, h0, u), Maybe.default(&2, U32, t10, 0), t6, Gd.number.of(t, ts, deep, ed, r, h0, {==}, u, b, Fl.number.small(deep, l2, t3, h0, o2, u, b, Gd.g.fits(deep, l2, t4, t3, ok), Gd.g.paged(deep, l2, t4, t3, ok), e4, fn)), (%Equal.sym(Maybe<&2, U32>, t10, Some{t6}, w) : {Maybe.default(&2, U32, _, 0) == t6 : U32}; {==})))); \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: Nt.Home -> @i3: Sl.Behind(deep, t1, t3, j, h2, u, b) -> Sl.Runs(t1, h2, u, b, Su.U(Nat.add(N.Len(Sl.First(t1)), j)))}(h, Sl.behind.of(deep, l, t4, t3, j, h, u, b, t5, t8, M.mine.has(t3, h, u, b, M.parts.holds(W.Tail(deep, l), j, f => M.Mine(t3, f), h, u, b, (+w = Lk.Linked.pages(l); +t2 = {M.tree.mine(deep, w, W.Wide(l), 0n, 0n, P.Lay(W.End(l), W.W(l)), deep, Lk.Linked.width(l), t3, Gd.g.good(deep, l, t4, t3, t5), Gd.g.sound(deep, l, t4, t3, t5)) : Kn.Tree.All(deep, w, f => M.Mine(t3, f))}; Kn.parts.all(deep, w, Su.U(0n), P.Lay(W.End(l), W.W(l)), [Lk.Linked.over(l)], f => M.Mine(t3, f), t2, (Kn.slots.all(Lk.Pages.over(w, Nil{}), Nil{}, f => M.Mine(t3, f), Kn.over.all(deep, w, Nil{}, f => M.Mine(t3, f), t2, Unit{}), Unit{}), Unit{}))), t8))))); \{}}} : @d3: Either<&2, &2, Kit.Yes(Nat.is_lt(k, N.Len(Sl.First(t1)))), {Nat.add(N.Len(Sl.First(t1)), Nat.sub(k, N.Len(Sl.First(t1)))) == k : Nat}> -> t9}(M.cut(Nat.is_lt(k, N.Len(Sl.First(t1))), k, N.Len(Sl.First(t1)), {==}))))); \{}}} : @s3: Nb.Slot -> @+g2: {M.At(Gd.Slots(deep, t1), k) == Some{s3} : Maybe<&2, Nb.Slot>} -> {Sp.Host.at(t7, 70, Su.U(k)) == J.Slot.bytes(s3, t4, t3, t1) : A.Bs()}}(s, (%e : {M.At(all, k) == First(_) : Maybe<&2, Nb.Slot>}; past.get(all, k))),
        fns.are(rest, t, ts, ps, deep, ed, r, 1n+k, (%e : {Tail(Past(all, k)) == Tail(_) : M.Ns()}; {==})))

# the numbers that the linker takes for a function
def Right(+rt: Ob.Obj, +g: G.Reg(), +l: Lk.Linked, +f: Lk.Func) -> Data:
  N.Rows(rt, g, l, Te.rows.members(l), Te.rows.runtime(l), f)

def slots.right(ss: L.Slots(), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), o: N.Owned(ss)) -> C.Slots.All(ss, f => Right(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), Tn.Turns.linked(Con{t, ts}), f)):
  match ss:
    case Nil{}:
      Unit{}
    case Con{Lk.Slot.free{}, +rest}:
      (_, b) = o
      (Unit{}, slots.right(rest, t, ts, r, b))
    case Con{Lk.Slot.fn{+f}, +rest}:
      (a, b) = o
      (Nr.rows.of(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), Tn.Turns.linked(Con{t, ts}), f, a, Lw.the_turns_runtime(t, ts), s => k => (%find.of(t, ts, r, Nt.Home.def{s, k}) : {Lk.Member.obj(Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(Tn.Turns.linked(Con{t, ts})))) == _ : G.Obj()}; Lw.the_turns_objects(t, ts, Sturn_h.right.comes(t, ts, r), Nt.Home.def{s, k}, {==}))), slots.right(rest, t, ts, r, b))

def parts.right(qs: L.Parts(), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), o: P.Owned(qs)) -> P.Each(qs, ss => C.Slots.All(ss, f => Right(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), Tn.Turns.linked(Con{t, ts}), f))):
  match qs:
    case Nil{}:
      Unit{}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      (a, b) = o
      (slots.right(ss, t, ts, r, a), parts.right(rest, t, ts, r, b))

# The module
# ----------

def Bytes(+deep: Nat, +l: Lk.Linked) -> A.Bs():
  Lk.Module.of(Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l), W.All(deep, l), Lk.Linked.naming(l), Te.rows.members(l), Te.rows.runtime(l))

def head(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +ps: A.Pieces(), +h: A.Head, e: {Se.Head.is_later(h) == True{} : Bool}) -> J.Head.is(Tn.Turns.pieces(Con{t, ts}, ps), h, Lk.Linked.total(Tn.Turns.linked(Con{t, ts})), Lk.Linked.size(Tn.Turns.linked(Con{t, ts})), Lk.Linked.alloc(Tn.Turns.linked(Con{t, ts})), Lk.Linked.funcs(Tn.Turns.linked(Con{t, ts}))):
  -t1 = Tn.Turns.linked(Con{t, ts})
  %Ts.pieces.is(t, ts, ps) : J.Head.is(_, h, Lk.Linked.total(t1), Lk.Linked.size(t1), Lk.Linked.alloc(t1), Lk.Linked.funcs(t1))
  Ts.later(deep, ed, t, ts, Tn.Turns.pieces(ts, ps), h, e, Ts.some.step(deep, t, ts, T.cases(deep, ed, t, ts)))

def count(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +ps: A.Pieces(), +fns: Bool) -> {Sp.Host.count(Tn.Turns.pieces(Con{t, ts}, ps), A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(Tn.Turns.linked(Con{t, ts}))), U32.inc(U32.inc(Lk.Linked.width(Tn.Turns.linked(Con{t, ts}))))) : U32}:
  %Ts.pieces.is(t, ts, ps) : {Sp.Host.count(_, A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(Tn.Turns.linked(Con{t, ts}))), U32.inc(U32.inc(Lk.Linked.width(Tn.Turns.linked(Con{t, ts}))))) : U32}
  Ts.count(deep, ed, t, ts, Tn.Turns.pieces(ts, ps), fns, Ts.some.step(deep, t, ts, T.cases(deep, ed, t, ts)))

def module(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), +ps: A.Pieces()) -> {Sp.Host.join(Tn.Turns.pieces(Con{t, ts}, ps)) == Lk.Linked.bytes(Tn.Turns.linked(Con{t, ts})) : A.Bs()}:
  +t4 = Tn.Turns.linked(Con{t, ts})
  +t2 = Tn.Turn.runtime(t)
  +t1 = Tn.Turns.homes(Con{t, ts})
  Equal.trans(A.Bs(), Sp.Host.join(Tn.Turns.pieces(Con{t, ts}, ps)), Bytes(deep, t4), Lk.Linked.bytes(t4), (+l = t4; +t5 = Gd.Slots(deep, l); +t3 = W.All(deep, l); +qs = Tn.Turns.pieces(Con{t, ts}, ps); +ok = Gd.good.of(t, ts, deep, ed, r); J.join(qs, Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l), t3, t5, Lk.Linked.naming(l), Te.rows.members(l), Te.rows.runtime(l), t2, t1, l, (+n = Lk.Linked.size(l); +es = {W.size(deep, l, Gd.g.deep(deep, l, t2, t1, ok), Gd.g.good(deep, l, t2, t1, ok), Gd.g.few(deep, l, t2, t1, ok)) : {n == P.Total(t3) : Nat}}; %Equal.sym(U32, Sp.Host.count(qs, 78), U32.from_nat(n), count(deep, ed, t, ts, ps, True{})) : {U32.to_nat(_) == List.length(&2, Nb.Slot, t5) : Nat}; (%Equal.sym(Nat, List.length(&2, Nb.Slot, t5), P.Total(t3), P.len(t3)) : {U32.to_nat(U32.from_nat(n)) == _ : Nat}; %es : {U32.to_nat(U32.from_nat(n)) == _ : Nat}; U321.to.from(n, Fl.fits.more(n, Fi.fits.size(l, Gd.g.fits(deep, l, t2, t1, ok)))))), (+w = Lk.Linked.width(l); %Equal.sym(U32, Sp.Host.count(qs, 80), U32.inc(U32.inc(w)), count(deep, ed, t, ts, ps, False{})) : {U32.to_nat(_) == List.length(&2, Lk.Part, t3) : Nat}; %Equal.sym(U32, U32.inc(U32.inc(w)), U32.from_nat(2n+U32.to_nat(w)), (%Equal.sym(U32, U32.from_nat(U32.to_nat(w)), w, U321.back(w)) : {U32.inc(U32.inc(w)) == U32.inc(U32.inc(_)) : U32}; {==})) : {U32.to_nat(_) == List.length(&2, Lk.Part, t3) : Nat}; (%Equal.sym(Nat, Pc.Len(t3), 2n+W.Wide(l), Pc.all.len(deep, l, Gd.g.deep(deep, l, t2, t1, ok), Gd.g.good(deep, l, t2, t1, ok), Gd.g.few(deep, l, t2, t1, ok))) : {U32.to_nat(U32.from_nat(2n+W.Wide(l))) == _ : Nat}; U321.to.from(2n+W.Wide(l), Ts.fits.two(W.Wide(l), Fi.fits.width(l, Gd.g.fits(deep, l, t2, t1, ok)))))), Ts.start(ts, t, ps, deep, ed, r), head(deep, ed, t, ts, ps, A.Head.table{}, {==}), head(deep, ed, t, ts, ps, A.Head.code{}, {==}), head(deep, ed, t, ts, ps, A.Head.names{}, {==}), Ts.places(deep, l, t2, t1, ok), parts.are(t3, t, ts, ps, deep, ed, r, M.subs.refl(t3)), fns.are(t5, t, ts, ps, deep, ed, r, 0n, {==}), x => P.code(t3, t2, t1, l, Te.rows.members(l), Te.rows.runtime(l), x, parts.right(t3, t, ts, r, Gd.good.owned(deep, l, t2, t1, ok))))), (%ed : {Bytes(_, t4) == Lk.Linked.bytes(t4) : A.Bs()}; {==}))

# LAW: after any turns the pieces of the host are the module
def Lw.the_host_has_the_module(t, ts, right, ps):
  module(Lk.Pages.depth(), {==}, t, ts, right, ps)
