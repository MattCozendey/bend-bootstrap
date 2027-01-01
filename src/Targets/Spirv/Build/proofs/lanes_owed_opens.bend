import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_half.bend as H
import ./lanes_rest_flags.bend as F
import ./lanes_rest_echo.bend as E
import ./lanes_rest_saids.bend as Sd
import ./lanes_owed_others.bend as Oo
import ./lanes_rest_fresh.bend as Of

# The first lane says what it owes: the offers
# ============================================
#
# As ./lanes_rest_opens.bend and ./lanes_rest_fresh.bend, for a turn of the first lane before which the lanes still have all of theirs (Two of ./lanes_owed_others.bend).

def opens(ids: Re.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +owns: Re.Nats(), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +ho: Oo.Two(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  h: N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, u)) -> N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, w):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{Inl{a}, h}:
      (Inl{a}, opens(rest, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, o, owns, fine, room, ho, hw, hr, mb, k, h))
    case Con{+id, +rest} Tuple{Inr{a}, h}:
      (Inr{Oo.taken(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ho, hw, hr, id, (k, (room, (fine, mb))), a)}, opens(rest, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, o, owns, fine, room, ho, hw, hr, mb, k, h))

def opens.of(+ids: Re.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +owns: Re.Nats(), +ho: Oo.Two(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w),
  h: N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, u)) -> N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, w):
  match st:
    case Tuple{Tuple{_, +room}, Tuple{+k, Tuple{_, Tuple{_, Tuple{+fine, _}}}}}:
      opens(ids, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, o, owns, fine, room, ho, hw, hr, mb, k, h)

def fresh(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ids: Re.Nats(), +owns: Re.Nats(), +o: Nat, +id: Nat, +ho: Oo.Two(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls),
  +rl: N.Cells.real(N.Prog.layout(g), u, cs), +over: Re.Echo.over(g, l, ls, u), +v: Rr.Freshes(rs, ids, N.Turn{g, q, s, r, e, wd}, o, owns, w), +h: S.Yes(S.Nats.has(ids, id)), +hm: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +hn: Gc.Spots.has(N.Cells.notes(cs2), id, 6n), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +f: E.Far(id),
  a: N.Fresh.one(N.Turn{g, q, s, r, e, wd}, o, owns, u, id)) -> N.Fresh.one(N.Turn{g, q, s, r, e, wd}, o, owns, w, id):
  match a:
    case Inl{Tuple{a, b}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      Of.both(t, o, owns, w, id, Of.zero(u, w, t, o, owns, id, 2, H.half(g, l, rs, ls, gone, cs, cs2, u, w, id, 2, z => Of.New(t, o, owns, w, id, z), {==}, rl, hm, hn, Of.goods(rs, ids, id, 2, t, o, owns, w, h, Inl{{==}}, v), st), a),
        Of.zero(u, w, t, o, owns, id, 3, H.half(g, l, rs, ls, gone, cs, cs2, u, w, id, 3, z => Of.New(t, o, owns, w, id, z), {==}, rl, hm, hn, Of.goods(rs, ids, id, 3, t, o, owns, w, h, Inr{{==}}, v), st), b))
    case Inr{Inl{Tuple{n, c}}}:
      Inr{Inl{(n, Oo.taken(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, o, ho, hw, hr, id, (k, (room, (fine, mb))), c))}}
    case Inr{Inr{Tuple{+i, Tuple{+x, Tuple{+p, c}}}}}:
      Inr{Inr{(i, (x, (p, E.waits(g, l, rs, ls, gone, cs, u, w, e, 0n, id, i, x, f, Of.shift(i, p), fine, room, Qu.sizes(Re.Zones(g, l, cs, rs, ls, gone), u, w, 0, k, {==}), k, over, c))))}}

def freshes(js: Re.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ids: Re.Nats(), +owns: Re.Nats(), +o: Nat, +ho: Oo.Two(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls),
  +rl: N.Cells.real(N.Prog.layout(g), u, cs), +over: Re.Echo.over(g, l, ls, u), +v: Rr.Freshes(rs, ids, N.Turn{g, q, s, r, e, wd}, o, owns, w), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +sm: Sd.Small(g, cs), b: F.Subs(js, ids), m: Rr.Noted(js, cs), n: Rr.Noted(js, cs2), h: N.Fresh.now(js, N.Turn{g, q, s, r, e, wd}, o, owns, u)) -> N.Fresh.now(js, N.Turn{g, q, s, r, e, wd}, o, owns, w):
  match js b m n h:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{+j, +rest} Tuple{+b1, b} Tuple{+m1, m} Tuple{+n1, n} Tuple{a, h}:
      (fresh(g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, st, ids, owns, o, j, ho, hw, hr, mb, rl, over, v, b1, m1, n1, fine, room, k, Sd.far.small(g, cs, j, m1, sm), a), freshes(rest, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, st, ids, owns, o, ho, hw, hr, mb, rl, over, v, fine, room, k, sm, b, m, n, h))

def told(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ids: Re.Nats(), +owns: Re.Nats(), +o: Nat, +ho: Oo.Two(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls),
  +rl: N.Cells.real(N.Prog.layout(g), u, cs), m: Rr.Noted(ids, cs), n: Rr.Noted(ids, cs2), +over: Re.Echo.over(g, l, ls, u), +v: Rr.Freshes(rs, ids, N.Turn{g, q, s, r, e, wd}, o, owns, w), t: Sd.Told(g, l, rs, ls, gone, cs, cs2, u, w), h: N.Fresh.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, u)) -> N.Fresh.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, w):
  match t:
    case Tuple{Tuple{+k, Tuple{+room, Tuple{+fine, _}}}, Tuple{_, Tuple{+f, _}}}:
      freshes(ids, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, st, ids, owns, o, ho, hw, hr, mb, rl, over, v, fine, room, k, f, F.subs.all(ids), m, n, h)
