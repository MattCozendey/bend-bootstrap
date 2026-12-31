import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Link/proofs/state.bend as Ls
import ./lanes_jumps.bend as J
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Rv
import ./lanes_turn_keeps.bend as Tk

# The words of a lane that are in the zones of its step
# =====================================================
#
# Zones of ./lanes_rest.bend are where a lane may write. For Control.in and Cells.in of ./lanes_turn_keeps.bend: a word of the machine, a link that a lane may always write, a link of ls, and a half of a record of rs.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Lists of zones
# --------------

def In(zs: Zo.Zones(), +z: Zo.Zone) -> Data:
  match zs:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Gc.Alt({x == z : Zo.Zone}, In(rest, z))

def or.left(a: Bool, b: Bool, h: Yes(a)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(b), h)

def or.right(a: Bool, +b: Bool, h: Yes(b)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# LEMMA
def have(zs: Zo.Zones(), +z: Zo.Zone, +t: T.Touch, i: In(zs, z), +h: Yes(Zo.Zone.has(z, t))) -> Yes(Zo.Zones.have(zs, t)):
  match zs i:
    case Nil{} e:
      Empty.absurd(Yes(Zo.Zones.have(Nil{}, t)), e)
    case Con{+x, +rest} Inl{e}:
      or.left(Zo.Zone.has(x, t), Zo.Zones.have(rest, t), (%Equal.sym(Zo.Zone, x, z, e) : Yes(Zo.Zone.has(_, t)); h))
    case Con{+x, +rest} Inr{i}:
      or.right(Zo.Zone.has(x, t), Zo.Zones.have(rest, t), have(rest, z, t, i, h))

def left(xs: Zo.Zones(), +ys: Zo.Zones(), +z: Zo.Zone, i: In(xs, z)) -> In(List.append(&2, Zo.Zone, xs, ys), z):
  match xs i:
    case Nil{} e:
      Empty.absurd(In(ys, z), e)
    case Con{+x, +rest} Inl{e}:
      Inl{e}
    case Con{+x, +rest} Inr{i}:
      Inr{left(rest, ys, z, i)}

def right(xs: Zo.Zones(), +ys: Zo.Zones(), +z: Zo.Zone, i: In(ys, z)) -> In(List.append(&2, Zo.Zone, xs, ys), z):
  match xs:
    case Nil{}:
      i
    case Con{+x, +rest}:
      Inr{right(rest, ys, z, i)}

def Start(+g: N.Prog, +l: Nat) -> Nat:
  Nat.mul(l, Sl.Slice.size(N.Prog.two(g)))

def Tail(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +gone: Re.Spots()) -> Zo.Zones():
  List.append(&2, Zo.Zone, Re.Rec.zones(rs), List.append(&2, Zo.Zone, Sa.Arrays(l), List.append(&2, Zo.Zone, Sa.Spots(gone), Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))))

def control(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +z: Zo.Zone, i: In(Sa.Control(Start(g, l), N.Prog.two(g)), z)) -> In(Re.Zones(g, l, cs, rs, ls, gone), z):
  left(Sa.Control(Start(g, l), N.Prog.two(g)), List.append(&2, Zo.Zone, Re.Link.zones(ls, Start(g, l), N.Prog.two(g)), Tail(g, l, cs, rs, gone)), z, i)

def links(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +z: Zo.Zone, i: In(Re.Link.zones(ls, Start(g, l), N.Prog.two(g)), z)) -> In(Re.Zones(g, l, cs, rs, ls, gone), z):
  +ts = Tail(g, l, cs, rs, gone)
  right(Sa.Control(Start(g, l), N.Prog.two(g)), List.append(&2, Zo.Zone, Re.Link.zones(ls, Start(g, l), N.Prog.two(g)), ts), z, left(Re.Link.zones(ls, Start(g, l), N.Prog.two(g)), ts, z, i))

def recs(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +z: Zo.Zone, i: In(Re.Rec.zones(rs), z)) -> In(Re.Zones(g, l, cs, rs, ls, gone), z):
  +ts = Tail(g, l, cs, rs, gone)
  +us = List.append(&2, Zo.Zone, Sa.Arrays(l), List.append(&2, Zo.Zone, Sa.Spots(gone), Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))))
  right(Sa.Control(Start(g, l), N.Prog.two(g)), List.append(&2, Zo.Zone, Re.Link.zones(ls, Start(g, l), N.Prog.two(g)), ts), z, right(Re.Link.zones(ls, Start(g, l), N.Prog.two(g)), ts, z, left(Re.Rec.zones(rs), us, z, i)))

# One word
# --------

def less(+a: Nat) -> Yes(Nat.is_lt(a, Nat.add(a, 1n))):
  %K.add.comm(1n, a) : Yes(Nat.is_lt(a, _))
  K.le.lt(a, 1n+a, K.le.refl(1n+a))

def one.in(+b: U32, +a: Nat, +i: U32, +k: Yes(U32.is_eq(b, b)), +e: {U32.to_nat(i) == a : Nat}) -> Yes(Zo.Zone.has(Zo.Zone{True{}, b, a, 1n}, T.Touch{True{}, b, i})):
  %Equal.sym(Nat, U32.to_nat(i), a, e) : Yes(U32.is_eq(b, b) && ((Bool.not(True{}) || True{}) && (Nat.is_le(a, _) && Nat.is_lt(_, Nat.add(a, 1n)))))
  K.and.i(U32.is_eq(b, b), (Bool.not(True{}) || True{}) && (Nat.is_le(a, a) && Nat.is_lt(a, Nat.add(a, 1n))), k, K.and.i(Nat.is_le(a, a), Nat.is_lt(a, Nat.add(a, 1n)), K.le.refl(a), less(a)))

# where the word p of the slice of l is
def place(+l: Nat, +two: Nat, +p: Nat, +hl: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +ro: Re.Room(two)) -> {U32.to_nat(U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(p))) == Nat.add(Nat.mul(l, Sl.Slice.size(two)), p) : Nat}:
  Rv.here(l, two, p, Rv.places.fit(l, two, p, hl, hp, Rv.fits(two, ro)))

# the link i. n: its number
def link.at(+l: Nat, +two: Nat, +i: U32, +n: Nat, +e: {Gr.U(n) == i : U32}, +hn: Gc.Le(1n+n, 128n), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> {U32.to_nat(U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), J.Link.word(two, i))) == Nat.add(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)), n) : Nat}:
  +a = Nat.mul(l, Sl.Slice.size(two))
  %e : {U32.to_nat(U32.add(Gr.U(a), U32.add(Gr.U(Sl.Slice.links(two)), _))) == Nat.add(Nat.add(a, Sl.Slice.links(two)), n) : Nat}
  %Gr.nat(Sl.Slice.links(two), n) : {U32.to_nat(U32.add(Gr.U(a), _)) == Nat.add(Nat.add(a, Sl.Slice.links(two)), n) : Nat}
  Equal.trans(Nat, U32.to_nat(U32.add(Gr.U(a), Gr.U(Nat.add(Sl.Slice.links(two), n)))), Nat.add(a, Nat.add(Sl.Slice.links(two), n)), Nat.add(Nat.add(a, Sl.Slice.links(two)), n), place(l, two, Nat.add(Sl.Slice.links(two), n), hl, Sl.link.word(two, n, hn), ro),
    Equal.sym(Nat, Nat.add(Nat.add(a, Sl.Slice.links(two)), n), Nat.add(a, Nat.add(Sl.Slice.links(two), n)), K.add.assoc(a, Sl.Slice.links(two), n)))

def Own.word(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +i: U32) -> Data:
  Yes(Tt.Writes(Re.Zones(g, l, cs, rs, ls, gone), 0, U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(N.Prog.two(g)))), i)))

def link(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +i: U32, +n: Nat, +e: {Gr.U(n) == i : U32}, +hn: Gc.Le(1n+n, 128n), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), z: In(Re.Zones(g, l, cs, rs, ls, gone), Sa.One.word(Nat.add(Nat.add(Start(g, l), Sl.Slice.links(N.Prog.two(g))), n)))) -> Own.word(g, l, cs, rs, ls, gone, J.Link.word(N.Prog.two(g), i)):
  +j = U32.add(Gr.U(Start(g, l)), J.Link.word(N.Prog.two(g), i))
  +a = Nat.add(Nat.add(Start(g, l), Sl.Slice.links(N.Prog.two(g))), n)
  have(Re.Zones(g, l, cs, rs, ls, gone), Sa.One.word(a), T.Touch{True{}, 0, j}, z, one.in(0, a, j, {==}, link.at(l, N.Prog.two(g), i, n, e, hn, hl, ro)))

# a link of ls
def Has(ls: List<&2, U32>, +i: U32) -> Data:
  J.Word.in(ls, i)

def ls.in(ls: List<&2, U32>, +a: Nat, +two: Nat, +i: U32, +n: Nat, +e: {U32.to_nat(i) == n : Nat}, h: Has(ls, i)) -> In(Re.Link.zones(ls, a, two), Sa.One.word(Nat.add(Nat.add(a, Sl.Slice.links(two)), n))):
  match ls h:
    case Nil{} e:
      Empty.absurd(In(Nil{}, Sa.One.word(Nat.add(Nat.add(a, Sl.Slice.links(two)), n))), e)
    case Con{+x, +rest} Inl{f}:
      %e : In(Re.Link.zones(Con{x, rest}, a, two), Sa.One.word(Nat.add(Nat.add(a, Sl.Slice.links(two)), _)))
      %Equal.sym(U32, i, x, f) : In(Re.Link.zones(Con{x, rest}, a, two), Sa.One.word(Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(_))))
      Inl{{==}}
    case Con{+x, +rest} Inr{h}:
      Inr{ls.in(rest, a, two, i, n, e, h)}

# LEMMA
def link.of(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +i: U32, +n: Nat, +e: {Gr.U(n) == i : U32}, +f: {U32.to_nat(i) == n : Nat}, +hn: Gc.Le(1n+n, 128n), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), h: Has(ls, i)) -> Own.word(g, l, cs, rs, ls, gone, J.Link.word(N.Prog.two(g), i)):
  link(g, l, cs, rs, ls, gone, i, n, e, hn, hl, ro, links(g, l, cs, rs, ls, gone, Sa.One.word(Nat.add(Nat.add(Start(g, l), Sl.Slice.links(N.Prog.two(g))), n)), ls.in(ls, Start(g, l), N.Prog.two(g), i, n, f, h)))

# LEMMA: what each lane saves behind its machine
def kept(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g))) ->
  Tk.Control.in([J.Link.word(N.Prog.two(g), 45), J.Link.word(N.Prog.two(g), 20), J.Link.word(N.Prog.two(g), 21), J.Link.word(N.Prog.two(g), 22), J.Link.word(N.Prog.two(g), 44), J.Link.word(N.Prog.two(g), G.At.ready())], Re.Zones(g, l, cs, rs, ls, gone), Gr.U(Start(g, l))):
  +k = Nat.add(Start(g, l), Sl.Slice.links(N.Prog.two(g)))
  (link(g, l, cs, rs, ls, gone, 45, 45n, {==}, {==}, hl, ro, control(g, l, cs, rs, ls, gone, Sa.One.word(Nat.add(k, 45n)), Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}})),
    (link(g, l, cs, rs, ls, gone, 20, 20n, {==}, {==}, hl, ro, control(g, l, cs, rs, ls, gone, Sa.One.word(Nat.add(k, 20n)), Inr{Inl{{==}}})),
      (link(g, l, cs, rs, ls, gone, 21, 21n, {==}, {==}, hl, ro, control(g, l, cs, rs, ls, gone, Sa.One.word(Nat.add(k, 21n)), Inr{Inr{Inl{{==}}}})),
        (link(g, l, cs, rs, ls, gone, 22, 22n, {==}, {==}, hl, ro, control(g, l, cs, rs, ls, gone, Sa.One.word(Nat.add(k, 22n)), Inr{Inr{Inr{Inl{{==}}}}})),
          (link(g, l, cs, rs, ls, gone, 44, 44n, {==}, {==}, hl, ro, control(g, l, cs, rs, ls, gone, Sa.One.word(Nat.add(k, 44n)), Inr{Inr{Inr{Inr{Inl{{==}}}}}})),
            (link(g, l, cs, rs, ls, gone, G.At.ready(), 103n, {==}, {==}, hl, ro, control(g, l, cs, rs, ls, gone, Sa.One.word(Nat.add(k, 103n)), Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}})), Unit{}))))))

# The machine
# -----------

def low.le(+a: Nat, +two: Nat, +n: Nat, +h: Gc.Le(1n+n, 11n)) -> Yes(Nat.is_lt(Nat.add(a, n), Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)))):
  K.le.lt(Nat.add(a, n), Nat.add(Nat.add(a, 6n), Nat.add(122n, Nat.mul(32n, two))), Li.lin([a, n, Nat.mul(32n, two)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{11n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{122n}, Li.Ex.v{2n}}}, {==}, (h, {==})))

# LEMMA: the words 6 to 10
def low(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +n: Nat, +h6: Gc.Le(6n, n), +h: Gc.Le(1n+n, 11n), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g))) -> Own.word(g, l, cs, rs, ls, gone, Gr.U(n)):
  +two = N.Prog.two(g)
  +a = Start(g, l)
  +z = {Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)} : Zo.Zone}
  +j = U32.add(Gr.U(a), Gr.U(n))
  +e = {place(l, two, n, hl, K.le.trans(1n+n, 11n, Sl.Slice.size(two), h, {==}), ro) : {U32.to_nat(j) == Nat.add(a, n) : Nat}}
  have(Re.Zones(g, l, cs, rs, ls, gone), z, T.Touch{True{}, 0, j}, control(g, l, cs, rs, ls, gone, z, Inl{{==}}),
    (%Equal.sym(Nat, U32.to_nat(j), Nat.add(a, n), e) : Yes(Nat.is_le(Nat.add(a, 6n), _) && Nat.is_lt(_, Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n))));
      K.and.i(Nat.is_le(Nat.add(a, 6n), Nat.add(a, n)), Nat.is_lt(Nat.add(a, n), Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n))), K.le.mono(a, 6n, n, h6), low.le(a, two, n, h))))

# Records
# -------

def Rec.in(rs: Re.Recs(), +id: Nat, +i: U32) -> Data:
  match rs:
    case Nil{}:
      Empty
    case Con{Re.Rec{+a, +j, _}, rest}:
      Gc.Alt(Gc.And({a == id : Nat}, {j == i : U32}), Rec.in(rest, id, i))

def rec.zone(rs: Re.Recs(), +id: Nat, +i: U32, h: Rec.in(rs, id, i)) -> In(Re.Rec.zones(rs), Zo.Zone{True{}, 1, U32.to_nat(U32.add(Ls.At(id), i)), 1n}):
  match rs h:
    case Nil{} e:
      Empty.absurd(In(Nil{}, Zo.Zone{True{}, 1, U32.to_nat(U32.add(Ls.At(id), i)), 1n}), e)
    case Con{Re.Rec{+a, +j, +x}, +rest} Inl{Tuple{+e, +f}}:
      %e : In(Re.Rec.zones(Con{Re.Rec{a, j, x}, rest}), Zo.Zone{True{}, 1, U32.to_nat(U32.add(Ls.At(_), i)), 1n})
      %f : In(Re.Rec.zones(Con{Re.Rec{a, j, x}, rest}), Zo.Zone{True{}, 1, U32.to_nat(U32.add(Ls.At(a), _)), 1n})
      Inl{{==}}
    case Con{Re.Rec{_, _, _}, +rest} Inr{h}:
      Inr{rec.zone(rest, id, i, h)}

# LEMMA
def rec(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +id: Nat, +i: U32, h: Rec.in(rs, id, i)) -> Yes(Tt.Writes(Re.Zones(g, l, cs, rs, ls, gone), 1, U32.add(Ls.At(id), i))):
  +j = U32.add(Ls.At(id), i)
  +z = {Zo.Zone{True{}, 1, U32.to_nat(j), 1n} : Zo.Zone}
  have(Re.Zones(g, l, cs, rs, ls, gone), z, T.Touch{True{}, 1, j}, recs(g, l, cs, rs, ls, gone, z, rec.zone(rs, id, i, h)), one.in(1, U32.to_nat(j), j, {==}, {==}))

# control has zones
def on(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots()) -> Yes(Sa.Zones.on(Re.Zones(g, l, cs, rs, ls, gone), 0)):
  {==}
