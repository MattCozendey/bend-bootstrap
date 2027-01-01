# The offers that have no result yet
# ==================================
#
# Fresh.law of ./lanes_rest_records.bend: a turn of the lane l keeps the clause Fresh.now of ./lanes_now.bend. The halves 2 and 3 of a record stay, or the turn says why one of them is not 0 now.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_held.bend as He
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_half.bend as H
import ./lanes_rest_flags.bend as F
import ./lanes_rest_echo.bend as E
import ./lanes_rest_saids.bend as Sd
import ./lanes_rest_opens.bend as Op

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# the two parts of Marks
def marks(rs: Re.Recs(), +ids: Re.Nats(), +t: N.Turn, +o: Nat, +owns: Re.Nats(), +w: Mm.Buffers, h: Rr.Marks(rs, ids, t, o, owns, w)) -> Gc.And(Rr.Zeros(rs, ids), Rr.Freshes(rs, ids, t, o, owns, w)):
  match rs h:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{_, _} h:
      h

def New(+t: N.Turn, +o: Nat, +owns: Re.Nats(), +w: Mm.Buffers, +id: Nat, +x: U32) -> Data:
  Gc.Alt({x == 0 : U32}, N.Fresh.one(t, o, owns, w, id))

# the half i of the record id, against the half j of the record k that the turn writes
def one(q: Bool, +ids: Re.Nats(), +id: Nat, +i: U32, +k: Nat, +j: U32, +x: U32, +t: N.Turn, +o: Nat, +owns: Re.Nats(), +w: Mm.Buffers, +e: {Nat.is_eq(id, k) == q : Bool}, +h: S.Yes(S.Nats.has(ids, id)), +p: F.Either.half(2, 3, i), r: F.Right(ids, 2, 3, k, j, z => New(t, o, owns, w, k, z), x)) -> Gc.Alt(Gc.Alt(No(Nat.is_eq(id, k)), No(U32.is_eq(i, j))), New(t, o, owns, w, id, x)):
  match q:
    case False{}:
      Inl{Inl{e}}
    case True{}:
      +f = K.eq.nat(id, k, e)
      F.one(ids, 2, 3, id, i, k, j, z => New(t, o, owns, w, id, z), x, h, p, (%Equal.sym(Nat, id, k, f) : F.Right(ids, 2, 3, k, j, z => New(t, o, owns, w, _, z), x); r))

def goods(rs: Re.Recs(), +ids: Re.Nats(), +id: Nat, +i: U32, +t: N.Turn, +o: Nat, +owns: Re.Nats(), +w: Mm.Buffers, +h: S.Yes(S.Nats.has(ids, id)), +p: F.Either.half(2, 3, i), r: Rr.Freshes(rs, ids, t, o, owns, w)) -> H.Goods(rs, id, i, z => New(t, o, owns, w, id, z)):
  match rs r:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+k, +j, +x}, +rest} Tuple{a, r}:
      (one(Nat.is_eq(id, k), ids, id, i, k, j, x, t, o, owns, w, {==}, h, p, a), goods(rest, ids, id, i, t, o, owns, w, h, p, r))

def zero(+u: Mm.Buffers, +w: Mm.Buffers, +t: N.Turn, +o: Nat, +owns: Re.Nats(), +id: Nat, +i: U32, h: H.Half(u, w, id, i, z => New(t, o, owns, w, id, z)), q: S.Note.is(u, id, i, 0)) -> Gc.Alt(S.Note.is(w, id, i, 0), N.Fresh.one(t, o, owns, w, id)):
  match h:
    case Inl{+e}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(w, 1, U32.add(Ls.At(id), i)), Me.Read(u, 1, U32.add(Ls.At(id), i)), Some{0}, e, q)}
    case Inr{Tuple{+x, Tuple{a, Inl{b}}}}:
      Inl{(%b : S.Note.is(w, id, i, _); a)}
    case Inr{Tuple{+x, Tuple{_, Inr{b}}}}:
      Inr{b}

def both(t: N.Turn, +o: Nat, +owns: Re.Nats(), +w: Mm.Buffers, +id: Nat, a: Gc.Alt(S.Note.is(w, id, 2, 0), N.Fresh.one(t, o, owns, w, id)), b: Gc.Alt(S.Note.is(w, id, 3, 0), N.Fresh.one(t, o, owns, w, id))) -> N.Fresh.one(t, o, owns, w, id):
  match t a b:
    case N.Turn{_, _, _, _, _, _} Inl{x} Inl{y}:
      Inl{(x, y)}
    case N.Turn{_, _, _, _, _, _} Inr{x} _:
      x
    case N.Turn{_, _, _, _, _, _} Inl{_} Inr{y}:
      y

def shift(+i: U32, h: Gc.Alt({i == 2 : U32}, {i == 3 : U32})) -> E.Shift(i):
  match h:
    case Inl{e}:
      %Equal.sym(U32, i, 2, e) : E.Shift(_)
      (7n, ({==}, {==}))
    case Inr{e}:
      %Equal.sym(U32, i, 3, e) : E.Shift(_)
      (11n, ({==}, {==}))

def fresh(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ids: Re.Nats(), +owns: Re.Nats(), +o: Nat, +id: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls),
  +rl: N.Cells.real(N.Prog.layout(g), u, cs), +over: Re.Echo.over(g, l, rs, ls, u, w), +v: Rr.Freshes(rs, ids, N.Turn{g, q, s, r, e, wd}, o, owns, w), +h: S.Yes(S.Nats.has(ids, id)), +hm: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +hn: Gc.Spots.has(N.Cells.notes(cs2), id, 6n), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +f: E.Far(id),
  a: N.Fresh.one(N.Turn{g, q, s, r, e, wd}, o, owns, u, id)) -> N.Fresh.one(N.Turn{g, q, s, r, e, wd}, o, owns, w, id):
  match a:
    case Inl{Tuple{a, b}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      both(t, o, owns, w, id, zero(u, w, t, o, owns, id, 2, H.half(g, l, rs, ls, gone, cs, cs2, u, w, id, 2, z => New(t, o, owns, w, id, z), {==}, rl, hm, hn, goods(rs, ids, id, 2, t, o, owns, w, h, Inl{{==}}, v), st), a),
        zero(u, w, t, o, owns, id, 3, H.half(g, l, rs, ls, gone, cs, cs2, u, w, id, 3, z => New(t, o, owns, w, id, z), {==}, rl, hm, hn, goods(rs, ids, id, 3, t, o, owns, w, h, Inr{{==}}, v), st), b))
    case Inr{Inl{Tuple{n, c}}}:
      Inr{Inl{(n, Op.taken(g, q, s, r, e, wd, l, rs, ls, gone, cs, u, w, o, id, fine, room, ho, hw, hr, mb, k, c))}}
    case Inr{Inr{Tuple{+i, Tuple{+x, Tuple{+p, c}}}}}:
      Inr{Inr{(i, (x, (p, E.waits(g, l, rs, ls, gone, cs, u, w, e, 0n, id, i, x, f, shift(i, p), fine, room, Qu.sizes(Re.Zones(g, l, cs, rs, ls, gone), u, w, 0, k, {==}), k, over, c))))}}

def freshes(js: Re.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ids: Re.Nats(), +owns: Re.Nats(), +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls),
  +rl: N.Cells.real(N.Prog.layout(g), u, cs), +over: Re.Echo.over(g, l, rs, ls, u, w), +v: Rr.Freshes(rs, ids, N.Turn{g, q, s, r, e, wd}, o, owns, w), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +sm: Sd.Small(g, cs), b: F.Subs(js, ids), m: Rr.Noted(js, cs), n: Rr.Noted(js, cs2), h: N.Fresh.now(js, N.Turn{g, q, s, r, e, wd}, o, owns, u)) -> N.Fresh.now(js, N.Turn{g, q, s, r, e, wd}, o, owns, w):
  match js b m n h:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{+j, +rest} Tuple{+b1, b} Tuple{+m1, m} Tuple{+n1, n} Tuple{a, h}:
      (fresh(g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, st, ids, owns, o, j, ho, hw, hr, mb, rl, over, v, b1, m1, n1, fine, room, k, Sd.far.small(g, cs, j, m1, sm), a), freshes(rest, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, st, ids, owns, o, ho, hw, hr, mb, rl, over, v, fine, room, k, sm, b, m, n, h))

def told(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ids: Re.Nats(), +owns: Re.Nats(), +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls),
  +rl: N.Cells.real(N.Prog.layout(g), u, cs), m: Rr.Noted(ids, cs), n: Rr.Noted(ids, cs2), +over: Re.Echo.over(g, l, rs, ls, u, w), +v: Rr.Freshes(rs, ids, N.Turn{g, q, s, r, e, wd}, o, owns, w), t: Sd.Told(g, l, rs, ls, gone, cs, cs2, u, w), h: N.Fresh.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, u)) -> N.Fresh.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, w):
  match t:
    case Tuple{Tuple{+k, Tuple{+room, Tuple{+fine, _}}}, Tuple{_, Tuple{+f, _}}}:
      freshes(ids, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, st, ids, owns, o, ho, hw, hr, mb, rl, over, v, fine, room, k, f, F.subs.all(ids), m, n, h)

# LAW: the offers that have no result yet
def fresh.law() -> Rr.Fresh.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +ids => +owns => +o => +ho => +hw => +hr => +mb => +rl => m => n => +over => +v => h =>
    told(g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, st, ids, owns, o, ho, hw, hr, mb, rl, m, n, over, v, Sd.told.of(g, l, rs, ls, gone, cs, cs2, u, w, rl, st, He.known(g, l, rs, ls, gone, cs, cs2, u, w, st, rl)), h)
