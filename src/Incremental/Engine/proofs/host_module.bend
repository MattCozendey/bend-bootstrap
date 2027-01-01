# The engine: the host has the module
# ===================================
#
# LAW the_host_has_the_module (laws.bend). After any turns the host has each head, each part
# and each function of the program (host_turns), so what it joins is the module (host_join).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Shared/proofs/nat.bend as Na
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Targets/Wasm/Link/proofs/num_new.bend as Nw
import ../../../Targets/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Targets/Wasm/Link/proofs/num_cells.bend as C
import ../../../Targets/Wasm/Link/proofs/num_slots.bend as N
import ../../../Targets/Wasm/Link/proofs/num_parts.bend as P
import ../../../Targets/Wasm/Link/proofs/num_known.bend as Kn
import ../../../Targets/Wasm/Link/proofs/num_rows.bend as Nr
import ../../../Targets/Wasm/Link/proofs/num_whole.bend as W
import ../../../Targets/Wasm/Link/proofs/fn_laws.bend as Fl
import ../spec.bend as Sp
import ./turns.bend as Tn
import ./laws.bend as Lw
import ./link_laws.bend as Li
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
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

# Parts
# -----

def parts.are(qs: L.Parts(), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), s: M.Subs(qs, W.All(deep, Tn.Turns.linked(Con{t, ts})))) -> J.Parts.are(qs, Tn.Turns.pieces(Con{t, ts}, ps), Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+q, +rest}:
      (i, s2) = s
      (Ts.part(ts, t, ps, deep, ed, r, q, i), parts.are(rest, t, ts, ps, deep, ed, r, s2))

# The numbers in the code
# -----------------------

# the object of the home h in the list of the homes
def find.of(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +h: Nt.Home) -> {G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h) == Nb.Parts.find(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h) : Maybe<&2, Ob.Obj>}:
  +c = Gd.comes(t, ts, r)
  %Nw.get(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), h, Li.the_turns_new(t, ts, c)) : {G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h) == _ : Maybe<&2, Ob.Obj>}
  %Equal.sym(G.Reg(Ob.Obj), Sa.Homes.of(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Li.the_turns_homes(t, ts, c)) : {G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h) == G.Get(Ob.Obj, _, h) : Maybe<&2, Ob.Obj>}
  {==}

def def.rows(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +b: Ob.Body, o: Gd.Obj.is(Tn.Turns.linked(Con{t, ts}), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Nt.Home.def{s, k}, u, b)) ->
  {Fn.Code.rows(Lk.Home.code(Nt.Home.def{s, k}, Tn.Turns.linked(Con{t, ts}))) == Nb.Slot.rows(Nb.Slot.fn{Nt.Home.def{s, k}, u, b}, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})) : Ob.Rows}:
  match o:
    case Tuple{+p, Tuple{e, Tuple{_, Tuple{_, er}}}}:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      Equal.trans(Ob.Rows, Fn.Code.rows(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))), Lk.Linked.rows(p, Tn.Turns.linked(Con{t, ts})), Nb.Slot.rows(Nb.Slot.fn{h, u, b}, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})), er,
        (%Equal.sym(Maybe<&2, Ob.Obj>, Nb.Parts.find(Con{Pt.Part{Nt.Home.rt{}, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t)}, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})}, h), Some{p}, Kn.find.rest(h, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), p, Li.the_turns_new(t, ts, Gd.comes(t, ts, r)), (%find.of(t, ts, r, h) : {_ == Some{p} : Maybe<&2, Ob.Obj>}; e))) :
          {Lk.Linked.rows(p, Tn.Turns.linked(Con{t, ts})) == Lk.Linked.rows(Maybe.default(&2, Ob.Obj, _, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t)), Tn.Turns.linked(Con{t, ts})) : Ob.Rows}; {==}))

# FACT: the numbers for the names in a function of the program
def rows.is(h: Nt.Home, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +u: Nat, +b: Ob.Body, i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> {Fn.Code.rows(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))) == Nb.Slot.rows(Nb.Slot.fn{h, u, b}, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})) : Ob.Rows}:
  match h:
    case Nt.Home.rt{}:
      Equal.cong(Ob.Obj, Ob.Rows, o => Lk.Linked.rows(o, Tn.Turns.linked(Con{t, ts})), Lk.Linked.runtime(Tn.Turns.linked(Con{t, ts})), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Li.the_turns_runtime(t, ts))
    case Nt.Home.def{+s, +k}:
      def.rows(t, ts, r, s, k, u, b, Gd.its.obj(t, ts, r, s, k, u, b, i))

# Functions
# ---------

def fn.slot(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +x: U32, +h: Nt.Home, +u: Nat, +b: Ob.Body, w: Sl.Runs(Tn.Turns.linked(Con{t, ts}), h, u, b, x)) ->
  {Sp.Host.at(Tn.Turns.pieces(Con{t, ts}, ps), 70, x) == J.Slot.bytes(Nb.Slot.fn{h, u, b}, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})) : A.Bs()}:
  (+i, en) = w
  %en : {Sp.Host.at(Tn.Turns.pieces(Con{t, ts}, ps), 70, _) == J.Slot.bytes(Nb.Slot.fn{h, u, b}, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})) : A.Bs()}
  Equal.trans(A.Bs(), Sp.Host.at(Tn.Turns.pieces(Con{t, ts}, ps), 70, Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u)), Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b), J.Slot.bytes(Nb.Slot.fn{h, u, b}, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})), Ts.fn(ts, t, ps, deep, ed, r, h, u, b, i),
    Equal.cong(Ob.Rows, A.Bs(), y => Ob.Body.bytes(b, y, Nil{}), Fn.Code.rows(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))), Nb.Slot.rows(Nb.Slot.fn{h, u, b}, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})), rows.is(h, t, ts, r, u, b, i)))

# FACT: the host has what is in the slot k
def slot.at(s: Nb.Slot, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +k: Nat, +g: {M.At(Gd.Slots(deep, Tn.Turns.linked(Con{t, ts})), k) == Some{s} : Maybe<&2, Nb.Slot>}) ->
  {Sp.Host.at(Tn.Turns.pieces(Con{t, ts}, ps), 70, N.U(k)) == J.Slot.bytes(s, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})) : A.Bs()}:
  match s:
    case Nb.Slot.empty{}:
      Ts.free(ts, t, ps, deep, ed, r, N.U(k), M.parts.frees(W.All(deep, Tn.Turns.linked(Con{t, ts})), 0n, k, Gd.good.chain(deep, Tn.Turns.linked(Con{t, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Gd.good.of(t, ts, deep, ed, r)), g))
    case Nb.Slot.fn{+h, +u, +b}:
      fn.slot(t, ts, ps, deep, ed, r, N.U(k), h, u, b, Sl.slot.is(t, ts, deep, ed, r, k, h, u, b, g))

def Tail(ns: M.Ns()) -> M.Ns():
  match ns:
    case Nil{}:
      Nil{}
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
      Equal.cong(M.Ns(), M.Ns(), l => Tail(l), Past(Con{s, r}, 1n+j), Past(r, j), past.con(j, s, r))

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
      %Equal.sym(M.Ns(), Past(Nil{}, j), Nil{}, past.nil(j)) : {M.At(Nil{}, j) == First(_) : Maybe<&2, Nb.Slot>}
      %M.nil.at(j) : {_ == None{} : Maybe<&2, Nb.Slot>}
      {==}
    case Con{+s, +rest} 0n:
      {==}
    case Con{+s, +rest} 1n++j:
      %Equal.sym(M.Ns(), Past(Con{s, rest}, 1n+j), Past(rest, j), past.con(j, s, rest)) : {M.At(rest, j) == First(_) : Maybe<&2, Nb.Slot>}
      past.get(rest, j)

# FACT: the host has all functions
def fns.are(ns: M.Ns(), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +k: Nat, +e: {Past(Gd.Slots(deep, Tn.Turns.linked(Con{t, ts})), k) == ns : M.Ns()}) -> J.Fns.are(ns, k, Tn.Turns.pieces(Con{t, ts}, ps), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})):
  match ns:
    case Nil{}:
      Unit{}
    case Con{+s, +rest}:
      +all = Gd.Slots(deep, Tn.Turns.linked(Con{t, ts}))
      (slot.at(s, t, ts, ps, deep, ed, r, k, Equal.trans(Maybe<&2, Nb.Slot>, M.At(all, k), First(Past(all, k)), Some{s}, past.get(all, k), Equal.cong(M.Ns(), Maybe<&2, Nb.Slot>, l => First(l), Past(all, k), Con{s, rest}, e))),
        fns.are(rest, t, ts, ps, deep, ed, r, 1n+k, Equal.cong(M.Ns(), M.Ns(), l => Tail(l), Past(all, k), Con{s, rest}, e)))

# The code
# --------

def members(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts})) -> Nr.Members(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})):
  s => k => Equal.trans(Maybe<&2, Ob.Obj>, Lk.Member.obj(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(Tn.Turns.linked(Con{t, ts})))), G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Nt.Home.def{s, k}), Nb.Parts.find(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Nt.Home.def{s, k}), Li.the_turns_objects(t, ts, Gd.comes(t, ts, r), Nt.Home.def{s, k}, {==}), find.of(t, ts, r, Nt.Home.def{s, k}))

# the numbers that the linker takes for a function
def Right(+rt: Ob.Obj, +g: G.Reg(Ob.Obj), +l: Lk.Linked, +f: Lk.Func) -> Data:
  N.Rows(rt, g, l, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), f)

def slots.right(ss: L.Slots(), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), o: N.Owned(ss)) -> C.Slots.All(ss, f => Right(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts}), f)):
  match ss:
    case Nil{}:
      Unit{}
    case Con{Lk.Slot.free{}, +rest}:
      (_, b) = o
      (Unit{}, slots.right(rest, t, ts, r, b))
    case Con{Lk.Slot.fn{+f}, +rest}:
      (a, b) = o
      (Nr.rows.of(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts}), f, a, Li.the_turns_runtime(t, ts), members(t, ts, r)), slots.right(rest, t, ts, r, b))

def parts.right(qs: L.Parts(), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), o: P.Owned(qs)) -> P.Each(qs, ss => C.Slots.All(ss, f => Right(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts}), f))):
  match qs:
    case Nil{}:
      Unit{}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      (a, b) = o
      (slots.right(ss, t, ts, r, a), parts.right(rest, t, ts, r, b))

# Counts
# ------

def fns.count(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj), +ok: Gd.Good(deep, l, rt, g), +x: U32, e: {x == U32.from_nat(Lk.Linked.size(l)) : U32}) -> {U32.to_nat(x) == List.length(&2, Nb.Slot, Gd.Slots(deep, l)) : Nat}:
  +n = Lk.Linked.size(l)
  +es = {W.size(deep, l, Gd.g.deep(deep, l, rt, g, ok), Gd.g.good(deep, l, rt, g, ok), Gd.g.few(deep, l, rt, g, ok)) : {n == P.Total(W.All(deep, l)) : Nat}}
  %Equal.sym(U32, x, U32.from_nat(n), e) : {U32.to_nat(_) == List.length(&2, Nb.Slot, Gd.Slots(deep, l)) : Nat}
  Equal.trans(Nat, U32.to_nat(U32.from_nat(n)), n, List.length(&2, Nb.Slot, Gd.Slots(deep, l)), U321.to.from(n, Fl.fits.more(n, Fi.fits.size(l, Gd.g.fits(deep, l, rt, g, ok)))),
    Equal.trans(Nat, n, P.Total(W.All(deep, l)), List.length(&2, Nb.Slot, Gd.Slots(deep, l)), es, Equal.sym(Nat, List.length(&2, Nb.Slot, Gd.Slots(deep, l)), P.Total(W.All(deep, l)), P.len(W.All(deep, l)))))

def inc.two(+w: U32) -> {U32.inc(U32.inc(w)) == U32.from_nat(2n+U32.to_nat(w)) : U32}:
  %Equal.sym(U32, U32.from_nat(U32.to_nat(w)), w, Na.from.to(w)) : {U32.inc(U32.inc(w)) == U32.inc(U32.inc(_)) : U32}
  {==}

def parts.count(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj), +ok: Gd.Good(deep, l, rt, g), +x: U32, e: {x == U32.inc(U32.inc(Lk.Linked.width(l))) : U32}) -> {U32.to_nat(x) == List.length(&2, Lk.Part, W.All(deep, l)) : Nat}:
  +w = Lk.Linked.width(l)
  %Equal.sym(U32, x, U32.inc(U32.inc(w)), e) : {U32.to_nat(_) == List.length(&2, Lk.Part, W.All(deep, l)) : Nat}
  %Equal.sym(U32, U32.inc(U32.inc(w)), U32.from_nat(2n+U32.to_nat(w)), inc.two(w)) : {U32.to_nat(_) == List.length(&2, Lk.Part, W.All(deep, l)) : Nat}
  Equal.trans(Nat, U32.to_nat(U32.from_nat(2n+W.Wide(l))), 2n+W.Wide(l), Pc.Len(W.All(deep, l)), U321.to.from(2n+W.Wide(l), Ts.fits.two(W.Wide(l), Fi.fits.width(l, Gd.g.fits(deep, l, rt, g, ok)))),
    Equal.sym(Nat, Pc.Len(W.All(deep, l)), 2n+W.Wide(l), Pc.all.len(deep, l, Gd.g.deep(deep, l, rt, g, ok), Gd.g.good(deep, l, rt, g, ok), Gd.g.few(deep, l, rt, g, ok))))

# The module
# ----------

def Bytes(+deep: Nat, +l: Lk.Linked) -> A.Bs():
  Lk.Module.of(Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l), W.All(deep, l), Lk.Linked.naming(l), Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l))

def bytes.is(+l: Lk.Linked) -> {Bytes(Lk.Pages.depth(), l) == Lk.Linked.bytes(l) : A.Bs()}:
  {==}

def bytes.deep(+deep: Nat, +ed: T.Is(deep), +l: Lk.Linked) -> {Bytes(deep, l) == Lk.Linked.bytes(l) : A.Bs()}:
  %ed : {Bytes(_, l) == Lk.Linked.bytes(l) : A.Bs()}
  bytes.is(l)

def head(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +h: A.Head, e: {Se.Head.is_later(h) == True{} : Bool}) -> J.Head.is(Tn.Turns.pieces(Con{t, ts}, ps), h, Lk.Linked.total(Tn.Turns.linked(Con{t, ts})), Lk.Linked.size(Tn.Turns.linked(Con{t, ts})), Lk.Linked.alloc(Tn.Turns.linked(Con{t, ts})), Lk.Linked.funcs(Tn.Turns.linked(Con{t, ts}))):
  %Ts.pieces.is(t, ts, ps) : J.Head.is(_, h, Lk.Linked.total(Tn.Turns.linked(Con{t, ts})), Lk.Linked.size(Tn.Turns.linked(Con{t, ts})), Lk.Linked.alloc(Tn.Turns.linked(Con{t, ts})), Lk.Linked.funcs(Tn.Turns.linked(Con{t, ts})))
  Ts.later(deep, ed, t, ts, Tn.Turns.pieces(ts, ps), h, e, Ts.some.step(deep, t, ts, T.cases(deep, ed, t, ts)))

def count(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +fns: Bool) -> {Sp.Host.count(Tn.Turns.pieces(Con{t, ts}, ps), A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(Tn.Turns.linked(Con{t, ts}))), U32.inc(U32.inc(Lk.Linked.width(Tn.Turns.linked(Con{t, ts}))))) : U32}:
  %Ts.pieces.is(t, ts, ps) : {Sp.Host.count(_, A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(Tn.Turns.linked(Con{t, ts}))), U32.inc(U32.inc(Lk.Linked.width(Tn.Turns.linked(Con{t, ts}))))) : U32}
  Ts.count(deep, ed, t, ts, Tn.Turns.pieces(ts, ps), fns, Ts.some.step(deep, t, ts, T.cases(deep, ed, t, ts)))

def joined(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +ps: A.Pieces()) -> {Sp.Host.join(Tn.Turns.pieces(Con{t, ts}, ps)) == Bytes(deep, Tn.Turns.linked(Con{t, ts})) : A.Bs()}:
  +l = Tn.Turns.linked(Con{t, ts})
  +qs = Tn.Turns.pieces(Con{t, ts}, ps)
  +ok = Gd.good.of(t, ts, deep, ed, r)
  J.join(qs, Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l), W.All(deep, l), Gd.Slots(deep, l), Lk.Linked.naming(l), Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), l, fns.count(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), ok, Sp.Host.count(qs, 78), count(deep, ed, t, ts, ps, True{})), parts.count(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), ok, Sp.Host.count(qs, 80), count(deep, ed, t, ts, ps, False{})), Ts.start(ts, t, ps, deep, ed, r), head(deep, ed, t, ts, ps, A.Head.table{}, {==}), head(deep, ed, t, ts, ps, A.Head.code{}, {==}), head(deep, ed, t, ts, ps, A.Head.names{}, {==}), Ts.places(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), ok), parts.are(W.All(deep, l), t, ts, ps, deep, ed, r, M.subs.refl(W.All(deep, l))), fns.are(Gd.Slots(deep, l), t, ts, ps, deep, ed, r, 0n, {==}), x => P.code(W.All(deep, l), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), l, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), x, parts.right(W.All(deep, l), t, ts, r, Gd.good.owned(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), ok))))

def module(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +ps: A.Pieces()) -> {Sp.Host.join(Tn.Turns.pieces(Con{t, ts}, ps)) == Lk.Linked.bytes(Tn.Turns.linked(Con{t, ts})) : A.Bs()}:
  Equal.trans(A.Bs(), Sp.Host.join(Tn.Turns.pieces(Con{t, ts}, ps)), Bytes(deep, Tn.Turns.linked(Con{t, ts})), Lk.Linked.bytes(Tn.Turns.linked(Con{t, ts})), joined(deep, ed, t, ts, r, ps), bytes.deep(deep, ed, Tn.Turns.linked(Con{t, ts})))

# LAW: after any turns the pieces of the host are the module
def Li.the_host_has_the_module(t, ts, right, ps):
  module(Lk.Pages.depth(), {==}, t, ts, right, ps)
