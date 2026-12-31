# A run in the memory of a lane that stays in its places
# =====================================================
#
# These are the runs of ../../Native/impl.bend with one difference: a load has no word, and a store or a new cell is wrong, outside of the places of the lane. For a program (Own.all) every place is one of its own.
# So a run here that has a result is the same run there, and each word that it loads, stores or makes is in one of these places. They are said by the address alone:
#
#   LOADS (Ok)       the lane's own words, the shown cells ks, the bottom frame
#   STORES (Put.ok)  the lane's own words, and no shown cell
#
# The lane's own words (Mine) begin where its nursery does, and none is in the places ts: those are apart from the nursery with its spare words and from the old space (Kept of own_heap.bend). So ts can have
# the list of watched frames, the words of a checkpoint, and what lies between the nursery and the old space.
#
# LEMMAS load, store, cell, room: what own_heap.bend says of a load, a store and a new cell holds for these too.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_locals.bend as Ll
import ./arr_hold.bend as Ah
import ./arr_spec.bend as A
import ./gc_write.bend as Wr
import ./gc_new.bend as Hn
import ./gc_sim.bend as Cm
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_reserve.bend as Rv
import ./lane_collect.bend as Lc
import ./lane_heap.bend as Lh
import ./lane_own.bend as Lo
import ./own_heap.bend as Ow
import ../../Select/impl.bend as Sl
import ./gc_lin.bend as L

def Words() -> Data:
  List<&2, Nt.Wd>

# The places
# ----------

def In(ps: Ow.Spots(), +x: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{Sp.Spot{+a, +n}, rest}:
      (Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) || In(rest, x)

def Bottom() -> Ow.Spots():
  [Sp.Spot{Rt.Bottom.frame(), 2n}]

def Mine(+q: R.Places, +ts: Ow.Spots(), +x: Nat) -> Bool:
  Nat.is_le(Lm.Start(q), x) && Bool.not(In(ts, x))

# THE LANE MAY LOAD THE WORD x
def Ok(o: Ow.Own, +x: Nat) -> Bool:
  match o:
    case Ow.Own.all{}:
      True{}
    case Ow.Own.lane{+q, +ks, _, _, _, _, +ts, _}:
      Mine(q, ts, x) || (In(ks, x) || In(Bottom(), x))

# THE LANE MAY STORE THE WORD x
def Put.ok(o: Ow.Own, +x: Nat) -> Bool:
  match o:
    case Ow.Own.all{}:
      True{}
    case Ow.Own.lane{+q, +ks, _, _, _, _, +ts, _}:
      Mine(q, ts, x) && Bool.not(In(ks, x))

# n words from a on
def Puts.ok(+o: Ow.Own, +a: Nat, n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Put.ok(o, Nat.add(p, a)) && Puts.ok(o, a, p)

# the address of the word i of w
def Adr(w: Nt.Wd, +i: Nat) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      Nat.add(i, a)
    case Nt.Wd.adr{a}:
      Nat.add(i, a)
    case _:
      0n

# The runs
# --------

def Mem.load(+own9: Ow.Own, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> Maybe<&2, Nt.Wd>:
  Bool.pick(Maybe<&2, Nt.Wd>, Ok(own9, Adr(w, i)), Nt.Mem.load(m, pages, w, i), None{})

def Mem.byte(+own9: Ow.Own, m: List<&2, Nt.Wd>, pages: Nat, p: Nt.Place) -> Maybe<&2, Nt.Wd>:
  match p:
    case Nt.Place{a, i}:
      Nt.Raw.get(Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n), i)

def Exp.load.run(+own9: Ow.Own, m: List<&2, Nt.Wd>, pages: Nat, w: Maybe<&2, Nt.Wd>, i: Nat) -> Maybe<&2, Nt.Wd>:
  match w:
    case Some{x}:
      Mem.load(own9, m, pages, x, i)
    case None{}:
      None{}

def Exp.field.if(+own9: Ow.Own, ok: Bool, m: List<&2, Nt.Wd>, pages: Nat, w: Nt.Wd, i: Nat) -> Maybe<&2, Nt.Wd>:
  match ok w:
    case True{} Nt.Wd.ptr{t, d, a, u}:
      Mem.load(own9, m, pages, Nt.Wd.ptr{t, d, a, u}, i)
    case True{} w0:
      Nt.Wd.part(w0, i)
    case False{} _:
      None{}

def Exp.field.run(+own9: Ow.Own, m: List<&2, Nt.Wd>, pages: Nat, k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Maybe<&2, Nt.Wd>:
  match w:
    case Some{+x}:
      Exp.field.if(own9, Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, pages, x, i)
    case None{}:
      None{}

def Exp.byte.run(+own9: Ow.Own, m: List<&2, Nt.Wd>, pages: Nat, a: Maybe<&2, Nt.Wd>, x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  match a x:
    case Some{Nt.Wd.adr{b}} Some{Nt.Wd.num{n}}:
      Mem.byte(own9, m, pages, Nt.Place.of(n, b))
    case _ _:
      None{}

def Exp.run(+own9: Ow.Own, e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat) -> Maybe<&2, Nt.Wd>:
  match e:
    case Nt.Exp.loc{i}:
      Nt.Wds.get(ls, i)
    case Nt.Exp.imm{w}:
      Some{w}
    case Nt.Exp.reg{i}:
      Nt.Wds.get(gs, i)
    case Nt.Exp.load{x, i}:
      Exp.load.run(own9, m, pages, Exp.run(own9, x, ls, m, gs, pages), i)
    case Nt.Exp.field{k, x, i}:
      Exp.field.run(own9, m, pages, k, Exp.run(own9, x, ls, m, gs, pages), i)
    case Nt.Exp.byte{x, y}:
      Exp.byte.run(own9, m, pages, Exp.run(own9, x, ls, m, gs, pages), Exp.run(own9, y, ls, m, gs, pages))
    case Nt.Exp.op{o, x, y}:
      Nt.Exp.op.run(o, Exp.run(own9, x, ls, m, gs, pages), Exp.run(own9, y, ls, m, gs, pages))
    case Nt.Exp.if{o, x, y, a, b}:
      Nt.Exp.if.run(Nt.Exp.test.run(o, Exp.run(own9, x, ls, m, gs, pages), Exp.run(own9, y, ls, m, gs, pages)),
        Exp.run(own9, a, ls, m, gs, pages), Exp.run(own9, b, ls, m, gs, pages))

def Exp.runs(+own9: Ow.Own, es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat) -> Maybe<&2, List<&2, Nt.Wd>>:
  match es:
    case Nil{}:
      Some{Nil{}}
    case Con{e, rest}:
      Nt.Wds.cons(Exp.run(own9, e, ls, m, gs, pages), Exp.runs(own9, rest, ls, m, gs, pages))

def State.exp(+own9: Ow.Own, s: Nt.State, e: Nt.Exp, ls: List<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  match s:
    case Nt.State{m, gs, pages, _, _}:
      Exp.run(own9, e, ls, m, gs, pages)

def State.exps(+own9: Ow.Own, s: Nt.State, es: List<&2, Nt.Exp>, ls: List<&2, Nt.Wd>) -> Maybe<&2, List<&2, Nt.Wd>>:
  match s:
    case Nt.State{m, gs, pages, _, _}:
      Exp.runs(own9, es, ls, m, gs, pages)

def State.test(+own9: Ow.Own, +s: Nt.State, o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +ls: List<&2, Nt.Wd>) -> Maybe<&2, Bool>:
  Nt.Exp.test.run(o, State.exp(own9, s, x, ls), State.exp(own9, s, y, ls))

# the word at a gets w
def State.store(+own9: Ow.Own, +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.State>:
  Bool.pick(Maybe<&2, Nt.State>, Put.ok(own9, a), Nt.State.store(s, a, w), None{})

def State.put.of(+own9: Ow.Own, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> Maybe<&2, Nt.State>:
  match w:
    case Some{+x}:
      State.store(own9, s, a, x)
    case None{}:
      None{}

def State.put(+own9: Ow.Own, +s: Nt.State, p: Nt.Place, b: Word(8n)) -> Maybe<&2, Nt.State>:
  match p:
    case Nt.Place{+a, i}:
      State.put.of(own9, Nt.Raw.put(i, Nt.State.get(s, a), b), s, a)

# where the next cell goes
def State.next(s: Nt.State) -> Nat:
  match s:
    case Nt.State{_, Con{Nt.Wd.adr{h}, _}, _, _, _}:
      h
    case _:
      0n

def State.cell(+own9: Ow.Own, +s: Nt.State, +t: Nt.Cell, +ws: Words()) -> Nt.Made:
  Bool.pick(Nt.Made, Puts.ok(own9, State.next(s), Nv.Wds.length(ws)), Nt.State.cell(s, t, ws), Nt.Made.wrong{})

def Ins.run(+own9: Ow.Own, n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Nt.Res.word(State.exp(own9, s, e, ls), w => Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Nt.Res.if(State.test(own9, s, o, x, y, ls), u => Ins.run(own9, n0, h, ls, s, fs), u => Ins.run(own9, n0, m, ls, s, fs))
    case +n0 Nt.Ins.cell{t, es, d}:
      Nt.Res.words(State.exps(own9, s, es, ls), ws => Nt.Res.made(State.cell(own9, s, t, ws), w => s2 => Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      Nt.Res.adr(Nt.Wd.plus(State.exp(own9, s, a, ls), i), b => Nt.Res.word(State.exp(own9, s, e, ls), w =>
        Nt.Res.state(State.store(own9, s, b, w), s2 => Ins.run(own9, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{i, e, d}:
      Nt.Res.word(State.exp(own9, s, e, ls), w => Ins.run(own9, n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{a, x, e, d}:
      Nt.Res.place(Nt.Wd.place(State.exp(own9, s, a, ls), State.exp(own9, s, x, ls)), p => Nt.Res.byte(State.exp(own9, s, e, ls), b =>
        Nt.Res.state(State.put(own9, s, p, b), s2 => Ins.run(own9, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{e, d}:
      Nt.Res.num(State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{e, d}:
      Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), State.exp(own9, s, e, ls)), w => Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      Nt.Res.word(State.exp(own9, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), State.exp(own9, s, a, ls), w), s), s2 => Ins.run(own9, n0, d, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      Nt.Res.num(State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.call{f, es, +d}:
      Nt.Res.words(State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
        Nt.Res.then(Ins.run(own9, p, b, ws, s, fs), w => s2 => Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      Nt.Res.fix(State.test(own9, s, o, x, y, ls), State.exp(own9, s, a, ls), w => Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{})
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, f, es, +d}:
      Nt.Res.fix(State.test(own9, s, o, x, y, ls), State.exp(own9, s, a, ls), w => Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u =>
        Nt.Res.words(State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
          Nt.Res.need(Ins.run(own9, p, b, ws, s, fs), w => s2 => Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Nt.Res.more{}
    case 1n+p Nt.Ins.jump{f, es}:
      Nt.Res.words(State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Ins.run(own9, p, b, ws, s, fs)))
    case 0n Nt.Ins.goto{_, _}:
      Nt.Res.more{}
    case 1n+p Nt.Ins.goto{i, es}:
      Nt.Res.words(State.exps(own9, s, es, ls), +ws => Nt.Res.word(State.exp(own9, s, i, ls), x =>
        Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ins.run(own9, p, b, ws, s, fs))))
    case _ Nt.Ins.ret{e}:
      Nt.Res.word(State.exp(own9, s, e, ls), w => Nt.Res.ret{w, s})
    case _ Nt.Ins.trap{}:
      Nt.Res.trap{}

# arr_row.bend, State.at
def State.at(+own9: Ow.Own, s: Nt.State, +a: Nat) -> Maybe<&2, Nt.Wd>:
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n)

# A cell that the lane sees
# -------------------------

def or.l(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({(False{} || b) == True{} : Bool}, h)

def or.r(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.two(a: Bool, +b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  match a:
    case True{}:
      g
    case False{}:
      K.ff({(False{} && b) == True{} : Bool}, h)

def from(+a: Nat, +i: Nat) -> Sp.Le(a, Nat.add(i, a)):
  L.lin([a, i], L.V{0n}, L.P{L.V{1n}, L.V{0n}}, [], Unit{}, {==})

def up(+a: Nat, +i: Nat, +k: Nat, lt: Sp.Le(i, k)) -> Sp.Le(Nat.add(i, a), Nat.add(k, a)):
  L.lin([a, i, k], L.P{L.V{1n}, L.V{0n}}, L.P{L.V{2n}, L.V{0n}}, [L.F{L.V{1n}, L.V{2n}}], (lt, Unit{}), {==})

def under(+a: Nat, +k: Nat, +i: Nat, lt: Sp.Le(1n+i, k)) -> {Nat.is_lt(Nat.add(i, a), Nat.add(k, a)) == True{} : Bool}:
  K.le.lt(Nat.add(i, a), Nat.add(k, a), up(a, 1n+i, k, lt))

def and.false(a: Bool) -> {(a && False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def and.fst(a: Bool, +b: Bool, h: {(a && b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def le.no(x: Nat, b: Nat, h: Sp.Le(1n+x, b)) -> {Nat.is_le(b, x) == False{} : Bool}:
  match x b h:
    case _ 0n h0:
      K.ff({Nat.is_le(0n, 0n) == False{} : Bool}, h0)
    case 0n 1n+_ _:
      {==}
    case 1n+p 1n+q h0:
      le.no(p, q, h0)

def lt.no(x: Nat, e: Nat, h: Sp.Le(e, x)) -> {Nat.is_lt(x, e) == False{} : Bool}:
  match x e h:
    case 0n 0n _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 0n 1n+_ h0:
      K.ff({Nat.is_lt(0n, 1n) == False{} : Bool}, h0)
    case 1n+p 1n+q h0:
      lt.no(p, q, h0)

def side(+a: Nat, +n: Nat, +i: Nat, +b: Nat, +k: Nat, +lt: Sp.Le(1n+i, n), h: Sp.Alt(Sp.Le(Nat.add(n, a), b), Sp.Le(Nat.add(k, b), a))) -> Sp.Alt(Sp.Le(1n+Nat.add(i, a), b), Sp.Le(Nat.add(k, b), Nat.add(i, a))):
  match h:
    case Inl{l}:
      Inl{K.le.trans(1n+Nat.add(i, a), Nat.add(n, a), b, up(a, 1n+i, n, lt), l)}
    case Inr{l}:
      Inr{K.le.trans(Nat.add(k, b), a, Nat.add(i, a), l, from(a, i))}

def fifth(-A: Data, -B: Data, -C: Data, -D: Data, -E: Data, h: Sp.And(A, Sp.And(B, Sp.And(C, Sp.And(D, E))))) -> E:
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (_, e) = h3
  e

def last(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +new: Ow.Spots(), +old: Ow.Spots(), +ap: Lh.Apart(y, q, ks, ens), +le: Sp.Le(Sp.Regs.end(r), ens), +f: Lc.Fits(y, q, r, new, old), +n: Nat, +room: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Hp.Spots.apart(ks, Sp.Regs.hp(r), n):
  fifth(Sp.Le(4n, Sp.Regs.hp(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Hp.Spots.apart(new, Sp.Regs.hp(r), n), Hp.Spots.apart(old, Sp.Regs.hp(r), n), Hp.Spots.apart(ks, Sp.Regs.hp(r), n), Lh.free(y, q, r, new, old, ks, ens, ap, le, f, n, room))

def at.hp(r: Sp.Regs, +a: Nat) -> {Sp.Regs.hp(Hp.Regs.at(r, a)) == a : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def at.most(+y: Rt.Layout, r: Sp.Regs, +a: Nat) -> {Hp.Regs.most(y, Hp.Regs.at(r, a)) == Hp.Regs.most(y, r) : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# the word i of the k words from a on is one of them
def inner(+a: Nat, +k: Nat, +i: Nat, +lt: Sp.Le(1n+i, k)) -> {(Nat.is_le(a, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(k, a))) == True{} : Bool}:
  and.two(Nat.is_le(a, Nat.add(i, a)), Nat.is_lt(Nat.add(i, a), Nat.add(k, a)), from(a, i), under(a, k, i, lt))

def in.has(ps: Ow.Spots(), +a: Nat, +k: Nat, +i: Nat, +lt: Sp.Le(1n+i, k), h: Sp.Spots.has(ps, a, k)) -> {In(ps, Nat.add(i, a)) == True{} : Bool}:
  match ps h:
    case Nil{} z:
      Empty.absurd({In(Nil{}, Nat.add(i, a)) == True{} : Bool}, z)
    case Con{Sp.Spot{+b, +n}, +rest} Inl{Tuple{+eb, +en}}:
      %Equal.sym(Nat, b, a, eb) : {((Nat.is_le(_, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(n, _))) || In(rest, Nat.add(i, a))) == True{} : Bool}
      %Equal.sym(Nat, n, k, en) : {((Nat.is_le(a, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(_, a))) || In(rest, Nat.add(i, a))) == True{} : Bool}
      or.l(Nat.is_le(a, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(k, a)), In(rest, Nat.add(i, a)), inner(a, k, i, lt))
    case Con{Sp.Spot{+b, +n}, +rest} Inr{g}:
      or.r(Nat.is_le(b, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(n, b)), In(rest, Nat.add(i, a)), in.has(rest, a, k, i, lt, g))

def fit.from(ps: Ow.Spots(), +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi), +a: Nat, +k: Nat, g: Sp.Spots.has(ps, a, k)) -> Sp.Le(lo, a):
  match ps h g:
    case Nil{} _ z:
      Empty.absurd(Sp.Le(lo, a), z)
    case Con{Sp.Spot{+b, _}, +rest} Tuple{_, Tuple{_, f}} Inl{Tuple{+eb, _}}:
      %eb : Sp.Le(lo, _)
      Wr.fit.le(rest, lo, b, f)
    case Con{Sp.Spot{+b, _}, +rest} Tuple{_, Tuple{_, f}} Inr{g0}:
      fit.from(rest, lo, b, f, a, k, g0)

def not.true(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({Bool.not(True{}) == True{} : Bool}, h)
    case False{}:
      {==}

def or.no(a: Bool, +b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({(True{} || b) == False{} : Bool}, h)
    case False{}:
      g

# x is before b, or not before its end
def out(+b: Nat, +n: Nat, +x: Nat, h: Sp.Alt(Sp.Le(1n+x, b), Sp.Le(Nat.add(n, b), x))) -> {(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(n, b))) == False{} : Bool}:
  match h:
    case Inl{+l}:
      %Equal.sym(Bool, Nat.is_le(b, x), False{}, le.no(x, b, l)) : {(_ && Nat.is_lt(x, Nat.add(n, b))) == False{} : Bool}
      {==}
    case Inr{+l}:
      %Equal.sym(Bool, Nat.is_lt(x, Nat.add(n, b)), False{}, lt.no(x, Nat.add(n, b), l)) : {(Nat.is_le(b, x) && _) == False{} : Bool}
      and.false(Nat.is_le(b, x))

# a word of n words that are apart from ps
def apart.in(ps: Ow.Spots(), +a: Nat, +n: Nat, +i: Nat, +lt: Sp.Le(1n+i, n), h: Hp.Spots.apart(ps, a, n)) -> {In(ps, Nat.add(i, a)) == False{} : Bool}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{x, t}:
      or.no(Nat.is_le(b, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(k, b)), In(rest, Nat.add(i, a)), out(b, k, Nat.add(i, a), side(a, n, i, b, k, lt, x)), apart.in(rest, a, n, i, lt, t))

def Free(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +a: Nat, +n: Nat) -> Data:
  Sp.And(Sp.Le(Lm.Start(q), a), Sp.And(Hp.Spots.apart(ts, a, n), Hp.Spots.apart(ks, a, n)))

def mine(+q: R.Places, +ts: Ow.Spots(), +a: Nat, +n: Nat, +i: Nat, +lt: Sp.Le(1n+i, n), s: Sp.Le(Lm.Start(q), a), h: Hp.Spots.apart(ts, a, n)) -> {Mine(q, ts, Nat.add(i, a)) == True{} : Bool}:
  and.two(Nat.is_le(Lm.Start(q), Nat.add(i, a)), Bool.not(In(ts, Nat.add(i, a))), K.le.trans(Lm.Start(q), a, Nat.add(i, a), s, from(a, i)), not.true(In(ts, Nat.add(i, a)), apart.in(ts, a, n, i, lt, h)))

def free.put(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +a: Nat, +n: Nat, +i: Nat, +lt: Sp.Le(1n+i, n), h: Free(q, ks, ts, a, n)) -> {(Mine(q, ts, Nat.add(i, a)) && Bool.not(In(ks, Nat.add(i, a)))) == True{} : Bool}:
  match h:
    case Tuple{s, Tuple{t, k}}:
      and.two(Mine(q, ts, Nat.add(i, a)), Bool.not(In(ks, Nat.add(i, a))), mine(q, ts, a, n, i, lt, s, t), not.true(In(ks, Nat.add(i, a)), apart.in(ks, a, n, i, lt, k)))

# The words of a cell of the lane, and the free ones
# --------------------------------------------------

def start.old(+y: Rt.Layout, +q: R.Places, +be: Rv.Before(y, q), +s: Sp.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)))) -> Sp.Le(Lm.Start(q), Lm.Old(q)):
  K.le.trans(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), s, be)

# where the nursery begins is before where it ends
def start.lim(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, new: Ow.Spots(), +old: Ow.Spots(), fit: Lc.Fits(y, q, r, new, old)) -> Sp.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))):
  match r new fit:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} +new0 Inl{Tuple{_, Tuple{fn, Tuple{le, _}}}}:
      K.le.trans(Lm.Start(q), hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Wr.fit.le(new0, Lm.Start(q), hp, fn), le)
    case Sp.Regs{_, _, _, _, _, _, _, _} _ Inr{Tuple{_, Tuple{s, _}}}:
      s

def new.at(+y: Rt.Layout, +q: R.Places, +ts: Ow.Spots(), +ens: Nat, r: Sp.Regs, new: Ow.Spots(), +old: Ow.Spots(), +far: Cm.Spots.far(ts, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ens), fit: Lc.Fits(y, q, r, new, old), +a: Nat, +k: Nat, has: Sp.Spots.has(new, a, k)) ->
  Sp.And(Sp.Le(Lm.Start(q), a), Hp.Spots.apart(ts, a, k)):
  match r new fit has:
    case Sp.Regs{+hp, +l, _, _, _, _, _, _} +new0 Inl{Tuple{_, Tuple{+fn, Tuple{+le, _}}}} +g:
      +s = {fit.from(new0, Lm.Start(q), hp, fn, a, k, g) : Sp.Le(Lm.Start(q), a)}
      (s, Lh.far.young(ts, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ens, a, k, s, K.le.trans(Nat.add(k, a), hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Wr.has.end(new0, Lm.Start(q), hp, a, k, fn, g), le), far))
    case Sp.Regs{+hp, +l, _, _, _, _, _, _} Nil{} Inr{_} z:
      Empty.absurd(Sp.And(Sp.Le(Lm.Start(q), a), Hp.Spots.apart(ts, a, k)), z)
    case Sp.Regs{+hp, +l, _, _, _, _, _, _} Con{+p, +rest} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}} _:
      K.ff(Sp.And(Sp.Le(Lm.Start(q), a), Hp.Spots.apart(ts, a, k)), Equal.cong(Ow.Spots(), Bool, ps => Hn.is_none(ps), Con{p, rest}, Nil{}, e))

def old.from(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Ow.Spots(), +old: Ow.Spots(), fit: Lc.Fits(y, q, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), has: Sp.Spots.has(old, a, k)) -> Sp.Le(Lm.Old(q), a):
  match r fit:
    case Sp.Regs{_, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{fo, _}}}}}:
      L.fst(Sp.Le(Lm.Old(q), a), Sp.Le(Nat.add(k, a), top), Wr.aged.has(old, Lm.Old(q), top, Sp.Wd.place(from), a, k, some, Wr.old.aged(from, to, old, Lm.Old(q), top, fo), has))
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{fo, _}}}}}}:
      L.fst(Sp.Le(Lm.Old(q), a), Sp.Le(Nat.add(k, a), hp), Wr.aged.has(old, Lm.Old(q), hp, Sp.Wd.place(from), a, k, some, Wr.old.aged(from, to, old, Lm.Old(q), hp, fo), has))

# the state of a lane: its places are apart from ks and from ts, and end before ens
def Lane(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +new: Ow.Spots(), +old: Ow.Spots()) -> Data:
  Sp.And(Lc.Fits(y, q, r, new, old), Sp.And(Lh.Apart(y, q, ks, ens), Sp.And(Lh.Apart(y, q, ts, ens), Sp.Le(Sp.Regs.end(r), ens))))

def word.or(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +x: Nat, h: {Mine(q, ts, x) == True{} : Bool}) -> {(Mine(q, ts, x) || (In(ks, x) || In(Bottom(), x))) == True{} : Bool}:
  or.l(Mine(q, ts, x), In(ks, x) || In(Bottom(), x), h)

def Seen(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +x: Nat) -> Data:
  {(Mine(q, ts, x) || (In(ks, x) || In(Bottom(), x))) == True{} : Bool}

def pair.mine(+q: R.Places, +ts: Ow.Spots(), +a: Nat, +n: Nat, +i: Nat, +lt: Sp.Le(1n+i, n), h: Sp.And(Sp.Le(Lm.Start(q), a), Hp.Spots.apart(ts, a, n))) -> {Mine(q, ts, Nat.add(i, a)) == True{} : Bool}:
  match h:
    case Tuple{s, t}:
      mine(q, ts, a, n, i, lt, s, t)

def spot.ok(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +m: Words(), +new: Ow.Spots(), +old: Ow.Spots(), +ln: Lane(y, q, ks, ts, ens, r, new, old), +t: Nt.Cell, +xs: Sp.Tree, +a: Nat, +i: Nat, +lt: Sp.Le(1n+i, Sp.Tree.count(xs)), c: Sh.Cell.in(t, xs, m, new, old, ks, a)) ->
  Seen(q, ks, ts, Nat.add(i, a)):
  match ln c:
    case Tuple{+fit, Tuple{_, Tuple{Tuple{_, Tuple{+be, Tuple{_, +far}}}, +le}}} Tuple{_, Tuple{+some, Inl{Tuple{has, _}}}}:
      word.or(q, ks, ts, Nat.add(i, a), pair.mine(q, ts, a, Sp.Tree.count(xs), i, lt, new.at(y, q, ts, ens, r, new, old, far, fit, a, Sp.Tree.count(xs), has)))
    case Tuple{+fit, Tuple{_, Tuple{Tuple{_, Tuple{+be, Tuple{_, +far}}}, +le}}} Tuple{_, Tuple{+some, Inr{Inl{Tuple{+has, _}}}}}:
      +o = {old.from(y, q, r, new, old, fit, a, Sp.Tree.count(xs), some, has) : Sp.Le(Lm.Old(q), a)}
      word.or(q, ks, ts, Nat.add(i, a), mine(q, ts, a, Sp.Tree.count(xs), i, lt, K.le.trans(Lm.Start(q), Lm.Old(q), a, start.old(y, q, be, start.lim(y, q, r, new, old, fit)), o),
        Lh.far.aged(ts, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ens, a, Sp.Tree.count(xs), o, K.le.trans(Nat.add(Sp.Tree.count(xs), a), Sp.Regs.end(r), ens, Lh.old.end(y, q, r, new, old, fit, a, Sp.Tree.count(xs), some, has), le), far)))
    case _ Tuple{_, Tuple{_, Inr{Inr{Inl{Tuple{has, _}}}}}}:
      or.r(Mine(q, ts, Nat.add(i, a)), In(ks, Nat.add(i, a)) || In(Bottom(), Nat.add(i, a)), or.l(In(ks, Nat.add(i, a)), In(Bottom(), Nat.add(i, a)), in.has(ks, a, Sp.Tree.count(xs), i, lt, has)))
    case _ Tuple{_, Tuple{_, Inr{Inr{Inr{Tuple{_, Tuple{+g, Tuple{+n, _}}}}}}}}:
      or.r(Mine(q, ts, Nat.add(i, a)), In(ks, Nat.add(i, a)) || In(Bottom(), Nat.add(i, a)), or.r(In(ks, Nat.add(i, a)), In(Bottom(), Nat.add(i, a)),
        in.has(Bottom(), a, Sp.Tree.count(xs), i, lt, Inl{(Equal.sym(Nat, a, Rt.Bottom.frame(), g), Equal.sym(Nat, Sp.Tree.count(xs), 2n, n))})))

def raw.ok(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +m: Words(), +new: Ow.Spots(), +old: Ow.Spots(), +ln: Lane(y, q, ks, ts, ens, r, new, old), +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Sh.Cell.of(t, d, xs, m, new, old, ks, w),
  +i: Nat, +lt: Sp.Le(1n+i, Sp.Tree.count(xs))) -> Seen(q, ks, ts, Adr(w, i)):
  match h:
    case Tuple{+a, Tuple{+o, Tuple{+e, c}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Seen(q, ks, ts, Adr(_, i))
      spot.ok(y, q, ks, ts, ens, r, m, new, old, ln, t, xs, a, i, lt, c)

def cell.ok(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +m: Words(), +new: Ow.Spots(), +old: Ow.Spots(), +ln: Lane(y, q, ks, ts, ens, r, new, old), +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Lo.Cell(t, d, xs, m, new, old, ks, w),
  +i: Nat, +lt: Sp.Le(1n+i, Sp.Tree.count(xs))) -> Seen(q, ks, ts, Adr(w, i)):
  match h:
    case Inl{p}:
      raw.ok(y, q, ks, ts, ens, r, m, new, old, ln, t, d, xs, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, p), i, lt)
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{rep, p}}}}}:
      raw.ok(y, q, ks, ts, ens, r, m, new, old, ln, t, d, ys, w, Sh.cell.inv(t, d, ys, m, new, old, ks, w, p), i, (%Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), Ah.less.count(xs, ys, Ah.rep.less(ds, xs, ys, rep))) : Sp.Le(1n+i, _); lt))

# LEMMA. The lane may load each word of a cell that it sees
def ok(o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), live: Ow.Live(o, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Ow.Cell(o, t, d, xs, m, new, old, w),
  +i: Nat, +lt: Sp.Le(1n+i, Sp.Tree.count(xs))) -> {Ok(o, Adr(w, i)) == True{} : Bool}:
  match o live h:
    case Ow.Own.all{} _ _:
      {==}
    case Ow.Own.lane{+p, +ks, +ens, _, _, _, +ts, _} Tuple{f, Tuple{Tuple{Tuple{ak, Tuple{le, _}}, _}, Tuple{Tuple{at, _}, _}}} h0:
      cell.ok(y, p, ks, ts, ens, r, m, new, old, (f, (ak, (at, le))), t, d, xs, w, h0, i, lt)

# FACT: a load that the lane may do is a load
def plain.if(b: Bool, +x: Maybe<&2, Nt.Wd>, +v: Nt.Wd, e: {Bool.pick(Maybe<&2, Nt.Wd>, b, x, None{}) == Some{v} : Maybe<&2, Nt.Wd>}) -> {x == Some{v} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      e
    case False{}:
      K.none.some(Nt.Wd, {x == Some{v} : Maybe<&2, Nt.Wd>}, v, e)

def plain(+o: Ow.Own, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, e: {Mem.load(o, m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}:
  plain.if(Ok(o, Adr(w, i)), Nt.Mem.load(m, pages, w, i), v, e)

def load.with(+o: Ow.Own, +m: Words(), +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree, +k: {Ok(o, Adr(w, i)) == True{} : Bool},
  h: Hp.Ex(Nt.Wd, v => Sp.And({Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Ow.Holds(o, x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))))) ->
  Hp.Ex(Nt.Wd, v => Sp.And({Mem.load(o, m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Ow.Holds(o, x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree})))):
  match h:
    case Tuple{+v, Tuple{e, p}}:
      (v, ((%Equal.sym(Bool, Ok(o, Adr(w, i)), True{}, k) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, Hp.Eng.pages(g), w, i), None{}) == Some{v} : Maybe<&2, Nt.Wd>}; e), p))

# LEMMA
def load(+o: Ow.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), +live: Ow.Live(o, y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, +h: Ow.Cell(o, t, d, xs, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) ->
  Hp.Ex(Nt.Wd, v => Sp.And({Mem.load(o, m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Ow.Holds(o, x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree})))):
  load.with(o, m, g, new, old, t, w, i, x, ok(o, y, q, max, m, r, g, new, old, live, t, d, xs, w, h, i, Hn.at.lt(xs, i, x, at)), Ow.load(o, y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, h, i, x, at))

# The free words
# --------------

def start.hp(+y: Rt.Layout, +q: R.Places, +be: Rv.Before(y, q), r: Sp.Regs, new: Ow.Spots(), +old: Ow.Spots(), fit: Lc.Fits(y, q, r, new, old)) -> Sp.Le(Lm.Start(q), Sp.Regs.hp(r)):
  match r new fit:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} +new0 Inl{Tuple{_, Tuple{fn, _}}}:
      Wr.fit.le(new0, Lm.Start(q), hp, fn)
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} _ Inr{Tuple{_, Tuple{s, Tuple{_, Tuple{_, Tuple{fo, _}}}}}}:
      K.le.trans(Lm.Start(q), Lm.Old(q), hp, start.old(y, q, be, s), Wr.old.le(from, to, old, Lm.Old(q), hp, fo))

def lane.free(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +new: Ow.Spots(), +old: Ow.Spots(), ln: Lane(y, q, ks, ts, ens, r, new, old), +n: Nat, +room: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Free(q, ks, ts, Sp.Regs.hp(r), n):
  match ln:
    case Tuple{+f, Tuple{+ak, Tuple{+at, +le}}}:
      (start.hp(y, q, Ow.before.of(y, q, ts, ens, at), r, new, old, f), (last(y, q, ts, ens, r, new, old, at, le, f, n, room), last(y, q, ks, ens, r, new, old, ak, le, f, n, room)))

def all.free(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +pg: Nat, +a: Nat, n: Nat, +k: Nat, +le: Sp.Le(n, k), +h: Free(q, ks, ts, a, k)) -> {Puts.ok(Ow.Own.lane{q, ks, ens, r0, m0, us, ts, pg}, a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      and.two(Mine(q, ts, Nat.add(p, a)) && Bool.not(In(ks, Nat.add(p, a))), Puts.ok(Ow.Own.lane{q, ks, ens, r0, m0, us, ts, pg}, a, p), free.put(q, ks, ts, a, k, p, le, h),
        all.free(q, ks, ts, ens, r0, m0, us, pg, a, p, k, K.le.trans(p, 1n+p, k, K.le.succ(p, p, K.le.refl(p)), le), h))

def all.puts(+a: Nat, n: Nat) -> {Puts.ok(Ow.Own.all{}, a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      all.puts(a, p)

# LEMMA. The lane may store each of the free words from hp on
def room(o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), live: Ow.Live(o, y, q, max, r, g, new, old), +n: Nat, +room: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> {Puts.ok(o, Sp.Regs.hp(r), n) == True{} : Bool}:
  match o live:
    case Ow.Own.all{} _:
      all.puts(Sp.Regs.hp(r), n)
    case Ow.Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg} Tuple{f, Tuple{Tuple{Tuple{ak, Tuple{le, _}}, _}, Tuple{Tuple{at, _}, _}}}:
      all.free(p, ks, ts, ens, r0, m0, us, pg, Sp.Regs.hp(r), n, n, K.le.refl(n), lane.free(y, p, ks, ts, ens, r, new, old, (f, (ak, (at, le))), n, room))

def put.load(o: Ow.Own, +x: Nat, h: {Put.ok(o, x) == True{} : Bool}) -> {Ok(o, x) == True{} : Bool}:
  match o h:
    case Ow.Own.all{} _:
      {==}
    case Ow.Own.lane{+q, +ks, _, _, _, _, +ts, _} g:
      or.l(Mine(q, ts, x), In(ks, x) || In(Bottom(), x), and.fst(Mine(q, ts, x), Bool.not(In(ks, x)), g))

# LEMMA. One free word: from hp on, and before the end of the spare words
def word(+o: Ow.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), +live: Ow.Live(o, y, q, max, r, g, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +up: Sp.Le(1n+a, Hp.Regs.most(y, r))) -> {Put.ok(o, a) == True{} : Bool}:
  +le = K.le.trans(a, 1n+a, Hp.Regs.most(y, r), K.le.succ(a, a, K.le.refl(a)), up)
  +e = at.hp(r, a)
  +h = room(o, y, q, max, Hp.Regs.at(r, a), g, new, old, Ow.up(o, y, fine, q, max, r, g, new, old, live, a, past, le), 1n, (%Equal.sym(Nat, Sp.Regs.hp(Hp.Regs.at(r, a)), a, e) : Sp.Le(1n+_, Hp.Regs.most(y, Hp.Regs.at(r, a))); %Equal.sym(Nat, Hp.Regs.most(y, Hp.Regs.at(r, a)), Hp.Regs.most(y, r), at.most(y, r, a)) : Sp.Le(1n+a, _); up))
  and.fst(Put.ok(o, a), True{}, (%e : {Puts.ok(o, _, 1n) == True{} : Bool}; h))

# LEMMA: own_heap.bend, store. For a word that the lane may store
def store(+o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, -new: Ow.Spots(), -old: Ow.Spots(), -live: Ow.Live(o, y, q, max, r, g, new, old), +a: Nat, +w: Nt.Wd, +le: Sp.Lt(a, Ow.Top(g)), +no: {Nat.is_eq(a, Nt.Flat.at()) == False{} : Bool}, +k: {Put.ok(o, a) == True{} : Bool}) ->
  {State.store(o, Ow.state(o, m, r, g), a, w) == Some{Ow.state(o, Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Put.ok(o, a), True{}, k) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(Ow.state(o, m, r, g), a, w), None{}) == Some{Ow.state(o, Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}
  Ow.store(o, y, q, max, m, r, g, new, old, live, a, w, le, no)

# LEMMA: own_heap.bend, locs.run
def locs.run(+o: Ow.Own, vs: Words(), +i: Nat, +es: List<&2, Nt.Exp>, +vs2: Words(), +ls: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, h: Ll.Gets(ls, i, vs), +e: {State.exps(o, Ow.state(o, m, r, g), es, ls) == Some{vs2} : Maybe<&2, Words()>}) ->
  {State.exps(o, Ow.state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(vs), i, es), ls) == Some{Ll.app(vs, vs2)} : Maybe<&2, Words()>}:
  match vs h:
    case Nil{} _:
      e
    case Con{+w, +rest} Tuple{a, t}:
      Ll.cons.to(Nt.Wds.get(ls, i), State.exps(o, Ow.state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(rest), 1n+i, es), ls), w, Ll.app(rest, vs2), a, locs.run(o, rest, 1n+i, es, vs2, ls, m, r, g, t, e))
