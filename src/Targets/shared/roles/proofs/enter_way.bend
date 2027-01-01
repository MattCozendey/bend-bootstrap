# From the bytes of a row to Rt.run, for each role
# ================================================
#
# The host asks Rt.alloc for the row, writes its bytes there, and calls Rt.run. LEMMA way: with what Rt.alloc gives (Got), this is Enters of
# steps.bend. What a collection in Rt.alloc does is only in Got.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ../../target.bend as T
import ../../../Pair/role.bend as Ro
import ./closed.bend as Cl
import ./main_run.bend as Mr
import ./main_tell.bend as Mt
import ./main_row_spec.bend as Ms
import ./steps.bend as Sp

# What Rt.alloc gives
# -------------------

# h with the bytes bs from the address a on
def Here.row(h: Ss.Here, +a: Nat, +bs: T.Bytes()) -> Ss.Here:
  match h:
    case Ss.Here{m, r, g, new, old}:
      Ss.Here{Nt.Mem.put(Nt.Bytes.words(bs), m, a), r, g, new, old}

# n bytes at the address a: past the slots, in no cell, below the cells to come and the end of the memory, with the room that the commands count on
def Space(+y: Rt.Layout, h: Ss.Here, +a: Nat, +n: Nat) -> Data:
  match h:
    case Ss.Here{_, +r, +g, +new, +old}:
      +w = Nt.Byte.words(n)
      Gc.And(Gc.And(Gc.Le(4n, a), Gc.Le(Rt.Layout.start(y), a)), Gc.And(Gc.And(Hp.Spots.apart(new, a, w), Hp.Spots.apart(old, a, w)), Gc.And(Gc.Le(Nat.add(w, a), Gc.Regs.hp(r)), Gc.And(Gc.And(Gc.Regs.room(r, Nat.add(n, n)), Gc.Regs.room(r, 3n)),
        Gc.And(Gc.Le(1n+a, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), Gc.And(Gc.Le(Nat.add(w, a), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), Ft.Cap(Gc.Pages.most(), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))))))))

# res: the run of n steps of Rt.alloc for the bytes bs. at: what is true of the heap with the bytes in it. b: enough steps
def Got(+y: Rt.Layout, +bs: T.Bytes(), -at: Ss.Here -> Data, +b: Nat, +n: Nat, +res: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, t => {res == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}), Gc.Alt(Gc.And({res == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, b)),
    Hp.Ex(Ss.Here, h => Hp.Ex(Nat, a => Gc.And({res == Nt.Res.ret{Nt.Wd.adr{a}, Ss.Here.state(h)} : Nt.Res}, Gc.And(Space(y, h, a, By.len(bs)), at(Here.row(h, a, bs))))))))

# What the bytes leave alone
# --------------------------

# FACT: all cells and each range below the row, so the low words and the slots
def row.kept(+y: Rt.Layout, h: Ss.Here, +a: Nat, +bs: T.Bytes(), l: Mr.Lw, s: Space(y, h, a, By.len(bs)), un: Mr.Under(l, a)) -> Mr.Kept(h, Here.row(h, a, bs), l):
  match h l s:
    case Ss.Here{+m, _, _, +new, +old} Mr.Lw{+b, +k} Tuple{Tuple{+low, _}, Tuple{Tuple{+an, +ao}, _}}:
      +vs = Nt.Bytes.words(bs)
      +e = Mt.words.count(bs)
      (Ah.put(m, new, old, vs, a, low, (%Equal.sym(Nat, Nv.Wds.length(vs), Nt.Byte.words(By.len(bs)), e) : Hp.Spots.apart(new, a, _); an), (%Equal.sym(Nat, Nv.Wds.length(vs), Nt.Byte.words(By.len(bs)), e) : Hp.Spots.apart(old, a, _); ao)), M.put.low(vs, k, m, a, b, un))

def row.words(+bs: T.Bytes(), +m: List<&2, Nt.Wd>, +a: Nat) -> By.words(bs, Nt.Mem.put(Nt.Bytes.words(bs), m, a), a):
  %Mt.words.count(bs) : {Hp.Mem.words(_, Nt.Mem.put(Nt.Bytes.words(bs), m, a), a) == Nt.Bytes.words(bs) : List<&2, Nt.Wd>}
  Hp.put.words(Nt.Bytes.words(bs), m, a)

def row.there(+y: Rt.Layout, +ss: List<&2, Ro.Say<T.Bytes()>>, h: Ss.Here, +a: Nat, +fits: {Nt.Nat.fits(By.len(Ro.Says.bytes(ss))) == True{} : Bool}, s: Space(y, h, a, By.len(Ro.Says.bytes(ss)))) -> Ms.Row.there(y, ss, a, Here.row(h, a, Ro.Says.bytes(ss))):
  match h s:
    case Ss.Here{+m, _, _, _, _} Tuple{Tuple{_, start}, Tuple{_, Tuple{hp, Tuple{Tuple{two, three}, _}}}}:
      (row.words(Ro.Says.bytes(ss), m, a), ((fits, start), (hp, (two, three))))

# The host
# --------

def write.if(ok: Bool, +s: Nt.State, e: {ok == True{} : Bool}) -> {Nt.State.write.if(ok, s) == Some{s} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, ok, True{}, e) : {Nt.State.write.if(_, s) == Some{s} : Maybe<&2, Nt.State>}
  {==}

# FACT: the host can write the bytes
def row.write(+y: Rt.Layout, h: Ss.Here, +a: Nat, +bs: T.Bytes(), s: Space(y, h, a, By.len(bs))) -> {Nt.State.write(Ss.Here.state(h), a, bs) == Some{Ss.Here.state(Here.row(h, a, bs))} : Maybe<&2, Nt.State>}:
  match h s:
    case Ss.Here{+m, +r, +g, _, _} Tuple{Tuple{+low, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{+inside, Tuple{+le, +cap}}}}}}:
      +pages = Hp.Eng.pages(g)
      write.if(Nat.is_lt(Nt.Flat.at(), a) && Nt.Mem.has_bytes(a, By.len(bs), pages), Hp.State.of(Nt.Mem.put(Nt.Bytes.words(bs), m, a), r, g),
        K.and.i(Nat.is_lt(Nt.Flat.at(), a), Nt.Mem.has_bytes(a, By.len(bs), pages), K.le.lt(1n, a, K.le.trans(2n, 4n, a, {==}, low)), K.and.i(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(By.len(bs)), a), Nat.mul(pages, Nt.Page.words())), Ft.eight(a, Nat.mul(pages, Nt.Page.words()), cap, inside), le)))

def alloced(+gs: Cl.Funs(), +y: Rt.Layout, +ss: List<&2, Ro.Say<T.Bytes()>>, -at: Ss.Here -> Data, +b: Nat, +n: Nat, +res: Nt.Res, +fits: {Nt.Nat.fits(By.len(Ro.Says.bytes(ss))) == True{} : Bool}, got: Got(y, Ro.Says.bytes(ss), at, b, n, res)) -> Sp.Enters(gs, y, ss, at, b, n, Ri.Alloced(n, gs, Ro.Says.bytes(ss), res)):
  match got:
    case Inl{Tuple{+t, e}}:
      %Equal.sym(Nt.Res, res, Nt.Res.ret{Nt.Wd.none{}, t}, e) : Sp.Enters(gs, y, ss, at, b, n, Ri.Alloced(n, gs, Ro.Says.bytes(ss), _))
      Inl{{==}}
    case Inr{Inl{Tuple{e, lt}}}:
      %Equal.sym(Nt.Res, res, Nt.Res.more{}, e) : Sp.Enters(gs, y, ss, at, b, n, Ri.Alloced(n, gs, Ro.Says.bytes(ss), _))
      Inr{Inl{({==}, lt)}}
    case Inr{Inr{Tuple{+h, Tuple{+a, Tuple{e, Tuple{+space, said}}}}}}:
      +bs = Ro.Says.bytes(ss)
      +k = Here.row(h, a, bs)
      %Equal.sym(Nt.Res, res, Nt.Res.ret{Nt.Wd.adr{a}, Ss.Here.state(h)}, e) : Sp.Enters(gs, y, ss, at, b, n, Ri.Alloced(n, gs, bs, _))
      Inr{Inr{(k, (a, ((said, row.there(y, ss, h, a, fits, space)), Equal.cong(Maybe<&2, Nt.State>, Nt.Turn, s => Nt.Turn.state(s, t2 => Ri.Status(Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}], t2, gs))), Nt.State.write(Ss.Here.state(h), a, bs), Some{Ss.Here.state(k)}, row.write(y, h, a, bs, space)))))}}

def sized(ok: Bool, +gs: Cl.Funs(), +y: Rt.Layout, +ss: List<&2, Ro.Say<T.Bytes()>>, -at: Ss.Here -> Data, +b: Nat, +n: Nat, +res: Nt.Res, +e: {Nt.Nat.fits(By.len(Ro.Says.bytes(ss))) == ok : Bool}, got: @x: {ok == True{} : Bool} -> Got(y, Ro.Says.bytes(ss), at, b, n, res)) ->
  Sp.Enters(gs, y, ss, at, b, n, Nt.Turn.sized(ok, _ => Ri.Alloced(n, gs, Ro.Says.bytes(ss), res))):
  match ok:
    case True{}:
      alloced(gs, y, ss, at, b, n, res, e, got({==}))
    case False{}:
      Inl{{==}}

def Source.funs(c: Rup.Source) -> Cl.Funs():
  match c:
    case Rup.Source{rs, ss, ps}:
      Nt.Parts.funs(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})

def turn.of(~memory: Rt.Layout, +n: Nat, c: Rup.Source, +bs: T.Bytes(), +st: Nt.State) -> {Nt.Program.turn(n, Rup.Source.program(~memory, c), bs, st) == Ri.Turn.of(n, Source.funs(c), bs, st) : Nt.Turn}:
  match c:
    case Rup.Source{_, _, _}:
      {==}

# the run of Rt.alloc for the row bs
def Alloc(+gs: Cl.Funs(), +n: Nat, +bs: T.Bytes(), +st: Nt.State) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{By.len(bs)}], st, gs)

# LEMMA. src: the program of a role, whose functions are gs
def way(~memory: Rt.Layout, +src: Rup.Source, +gs: Cl.Funs(), +same: {Source.funs(src) == gs : Cl.Funs()}, +y: Rt.Layout, +ss: List<&2, Ro.Say<T.Bytes()>>, -at: Ss.Here -> Data, +b: Nat, +n: Nat, +st: Nt.State,
  got: @x: {Nt.Nat.fits(By.len(Ro.Says.bytes(ss))) == True{} : Bool} -> Got(y, Ro.Says.bytes(ss), at, b, n, Alloc(gs, n, Ro.Says.bytes(ss), st))) -> Sp.Enters(gs, y, ss, at, b, n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st)):
  +bs = Ro.Says.bytes(ss)
  %Equal.sym(Nt.Turn, Nt.Program.turn(n, Rup.Source.program(~memory, src), bs, st), Ri.Turn.of(n, gs, bs, st), (%same : {Nt.Program.turn(n, Rup.Source.program(~memory, src), bs, st) == Ri.Turn.of(n, _, bs, st) : Nt.Turn}; turn.of(~memory, n, src, bs, st))) : Sp.Enters(gs, y, ss, at, b, n, _)
  sized(Nt.Nat.fits(By.len(bs)), gs, y, ss, at, b, n, Alloc(gs, n, bs, st), {==}, got)
