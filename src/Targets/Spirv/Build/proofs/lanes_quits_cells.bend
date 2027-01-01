# The two words that count the watched frames, when a turn that fails writes them
# ===============================================================================
#
# Behind a collection the turn writes the low halves of the two numbers of the lane's watched frames. Two: those halves.
# They are cells of the lane (own), no record of the notes has them (miss), and behind the turn and the save both words are numbers still (counts).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ins_step.bend as Is
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_holds.bend as H
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_apart.bend as Ap
import ./lanes_boots_act.bend as Ba
import ./lanes_enter_step.bend as Es2
import ./lanes_rest.bend as Re
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_quiet.bend as Rq
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_view.bend as Vi
import ./lanes_room.bend as Ro2
import ./lanes_room_rest.bend as Rr2
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_saved_places.bend as Ps2
import ./lanes_turn_keeps.bend as Tk
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_room.bend as Qo
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zones.bend as Qz

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Lanes() -> Data:
  List<&2, S.Lane>

def Es() -> Data:
  List<&2, S.Entry>

def Mu() -> Data:
  Maybe<&2, U32>

def Two(+s: S.Space) -> Wi.Ps():
  [Ls.At(Ro2.First(s)), Ls.At(Nat.add(959n, Ro2.First(s)))]

# nothing, or the two words of a helper
def Right(+l: Nat, +ps: Wi.Ps(), +ss: Lanes()) -> Data:
  Gc.Alt({ps == Nil{} : Wi.Ps()}, Gc.And(No(Nat.is_eq(l, 0n)), Hp.Ex(S.Space, s => Gc.And(Ap.Of(ss, l, s), {ps == Two(s) : Wi.Ps()}))))

# the two have their numbers
def Fits(+f: Nat) -> Data:
  Pc.Fits(Nat.add(Nat.double(f), Nat.double(960n)))

def low.at(+f: Nat, +k: Nat, +hk: Gc.Le(1n+k, 960n), +h: Fits(f)) -> {U32.to_nat(Ls.At(Nat.add(k, f))) == Nat.double(Nat.add(k, f)) : Nat}:
  %Equal.sym(U32, Ls.At(Nat.add(k, f)), Gr.U(Nat.double(Nat.add(k, f))), Ls.at.u(Nat.add(k, f))) : {U32.to_nat(_) == Nat.double(Nat.add(k, f)) : Nat}
  Pc.to.u(Nat.double(Nat.add(k, f)), Nm.fits.le(Nu.n32(), Nat.double(Nat.add(k, f)), Nat.add(Nat.double(f), Nat.double(960n)),
    Li.le([k, f], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{960n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{960n}}], Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.k{1920n}}, (hk, (hk, Unit{})), {==}), h))

# One cell
# --------

def no.cell(+x: U32, +a: Nat, +j: U32, +b: Nat, +ex: {U32.to_nat(x) == a : Nat}, +ej: {U32.to_nat(j) == b : Nat}, h: Gc.Alt(Gc.Le(1n+b, a), Gc.Le(1n+a, b))) -> No(Zo.Zone.has(Zo.Zone{True{}, 1, U32.to_nat(x), 1n}, T.Touch{True{}, 1, j})):
  %Equal.sym(Nat, U32.to_nat(x), a, ex) : No(Nat.is_le(_, U32.to_nat(j)) && Nat.is_lt(U32.to_nat(j), Nat.add(_, 1n)))
  %Equal.sym(Nat, U32.to_nat(j), b, ej) : No(Nat.is_le(a, _) && Nat.is_lt(_, Nat.add(a, 1n)))
  Pl.miss.one(a, b, h)

def no.two(+f: Nat, +j: U32, +b: Nat, +hf: Fits(f), +ej: {U32.to_nat(j) == b : Nat}, x: Gc.Alt(Gc.Le(1n+b, Nat.double(f)), Gc.Le(1n+Nat.double(f), b)), y: Gc.Alt(Gc.Le(1n+b, Nat.double(Nat.add(959n, f))), Gc.Le(1n+Nat.double(Nat.add(959n, f)), b))) ->
  No(Tt.Writes(Wi.Cells([Ls.At(f), Ls.At(Nat.add(959n, f))]), 1, j)):
  Me2.or.no(Zo.Zone.has(Zo.Zone{True{}, 1, U32.to_nat(Ls.At(f)), 1n}, T.Touch{True{}, 1, j}), Tt.Writes(Wi.Cells([Ls.At(Nat.add(959n, f))]), 1, j), no.cell(Ls.At(f), Nat.double(f), j, b, low.at(f, 0n, {==}, hf), ej, x),
    Me2.or.no(Zo.Zone.has(Zo.Zone{True{}, 1, U32.to_nat(Ls.At(Nat.add(959n, f))), 1n}, T.Touch{True{}, 1, j}), False{}, no.cell(Ls.At(Nat.add(959n, f)), Nat.double(Nat.add(959n, f)), j, b, low.at(f, 959n, {==}, hf), ej, y), {==}))

# The cells are the lane's own
# ----------------------------

def in.one(+x: U32, +a: Nat, +f: Nat, +xs: Zo.Zones(), +ex: {U32.to_nat(x) == a : Nat}, l: Gc.Le(Nat.double(f), a), h: Gc.Le(1n+a, Nat.add(Nat.double(f), Nat.double(960n)))) -> Yes(Tt.Writes(Con{Zo.Zone{True{}, 1, Nat.double(f), Nat.double(960n)}, xs}, 1, x)):
  Wi.or.l(Nat.is_le(Nat.double(f), U32.to_nat(x)) && Nat.is_lt(U32.to_nat(x), Nat.add(Nat.double(f), Nat.double(960n))), Tt.Writes(xs, 1, x),
    (%Equal.sym(Nat, U32.to_nat(x), a, ex) : Yes(Nat.is_le(Nat.double(f), _) && Nat.is_lt(_, Nat.add(Nat.double(f), Nat.double(960n)))); K.and.i(Nat.is_le(Nat.double(f), a), Nat.is_lt(a, Nat.add(Nat.double(f), Nat.double(960n))), l, K.le.lt(a, Nat.add(Nat.double(f), Nat.double(960n)), h))))

def in.two(+f: Nat, +xs: Zo.Zones(), +hf: Fits(f)) -> Tk.Cells.in([Ls.At(f), Ls.At(Nat.add(959n, f))], Con{Zo.Zone{True{}, 1, Nat.double(f), Nat.double(960n)}, xs}):
  (in.one(Ls.At(f), Nat.double(f), f, xs, low.at(f, 0n, {==}, hf), K.le.refl(Nat.double(f)), Li.le([f], [], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1920n}}, Unit{}, {==})),
    (in.one(Ls.At(Nat.add(959n, f)), Nat.double(Nat.add(959n, f)), f, xs, low.at(f, 959n, {==}, hf), Li.le([f], [], Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}, Unit{}, {==}),
      Li.le([f], [], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1920n}}, Unit{}, {==})), Unit{}))

def own.space(s: S.Space, +y: Rt.Layout, h: Fits(Ro2.First(s))) -> Tk.Cells.in(Two(s), Sa.Spots(Ap.app(S.Space.spans(y, s), Nil{}))):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, +lay} +h:
      in.two(Nat.sub(base, S.Watch.words()), Sa.Spots([Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}, Gc.Spot{old, Nat.sub(Gc.Regs.end(r), old)}]), h)

def parts.fit(+g: N.Prog, +cs: S.Cells, +l: Nat, +s: S.Space, +of: Ap.Of(N.Cells.lanes(cs), l, s), p: Sn.Parts(g, cs)) -> Fits(Ro2.First(s)):
  match p:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +fa}}}}}}:
      Qo.first.fit(s, N.Prog.layout(g), Sn.spans.fit(N.Cells.lanes(cs), N.Prog.layout(g), l, s, of, fa))

def parts.notes(+g: N.Prog, +cs: S.Cells, p: Sn.Parts(g, cs)) -> Me2.Fit(N.Cells.notes(cs)):
  match p:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{fn, _}}}}}}:
      fn

# LEMMA
def own(+g: N.Prog, +l: Nat, +ps: Wi.Ps(), +cs: S.Cells, +p: Sn.Parts(g, cs), h: Right(l, ps, N.Cells.lanes(cs))) -> Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))):
  match h:
    case Inl{e}:
      %Equal.sym(Wi.Ps(), ps, Nil{}, e) : Tk.Cells.in(_, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))
      Unit{}
    case Inr{Tuple{_, Tuple{+s, Tuple{+of, e}}}}:
      +y = N.Prog.layout(g)
      %Equal.sym(Wi.Ps(), ps, Two(s), e) : Tk.Cells.in(_, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, y)))
      %Equal.sym(H.Spots(), Re.Own.spans(N.Cells.lanes(cs), l, y), Ap.app(S.Space.spans(y, s), Nil{}), Es2.own(N.Cells.lanes(cs), y, l, s, of)) : Tk.Cells.in(Two(s), Sa.Spots(_))
      own.space(s, y, parts.fit(g, cs, l, s, of, p))

# No record has them
# ------------------

def far.fst(+f: Nat, +id: Nat, +i: Nat, +hi: Gc.Le(1n+i, 12n), h: Pl.Far(f, 960n, id, 6n)) -> Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(id), i), Nat.double(f)), Gc.Le(1n+Nat.double(f), Nat.add(Nat.double(id), i))):
  match h:
    case Inl{+e}:
      Inr{Li.le([f, id, i], [Li.Two{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}, (e, (e, Unit{})), {==})}
    case Inr{+e}:
      Inl{Li.le([f, id, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{12n}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}}, Li.E.d{Li.E.v{0n}}, (hi, (e, (e, Unit{}))), {==})}

def far.snd(+f: Nat, +id: Nat, +i: Nat, +hi: Gc.Le(1n+i, 12n), h: Pl.Far(f, 960n, id, 6n)) -> Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(id), i), Nat.double(Nat.add(959n, f))), Gc.Le(1n+Nat.double(Nat.add(959n, f)), Nat.add(Nat.double(id), i))):
  match h:
    case Inl{+e}:
      Inr{Li.le([f, id, i], [Li.Two{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}, (e, (e, Unit{})), {==})}
    case Inr{+e}:
      Inl{Li.le([f, id, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{12n}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}}, Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}, (hi, (e, (e, Unit{}))), {==})}

def half.fit(+id: Nat, +i: Nat, +hi: Gc.Le(1n+i, 12n), h: Pc.Fits(Nat.add(Nat.double(id), 12n))) -> Pc.Fits(Nat.add(Nat.double(id), i)):
  Nm.fits.le(Nu.n32(), Nat.add(Nat.double(id), i), Nat.add(Nat.double(id), 12n), K.le.mono(Nat.double(id), i, 12n, K.le.trans(i, 1n+i, 12n, K.le.succ(i, i, K.le.refl(i)), hi)), h)

def miss.two(+f: Nat, +id: Nat, +i: U32, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +hf: Fits(f), +fi: Pc.Fits(Nat.add(Nat.double(id), U32.to_nat(i))), +far: Pl.Far(f, 960n, id, 6n)) -> No(Tt.Writes(Wi.Cells([Ls.At(f), Ls.At(Nat.add(959n, f))]), 1, U32.add(Ls.At(id), i))):
  no.two(f, U32.add(Ls.At(id), i), Nat.add(Nat.double(id), U32.to_nat(i)), hf, Pl.half.at(id, i, fi), far.fst(f, id, U32.to_nat(i), hi, far), far.snd(f, id, U32.to_nat(i), hi, far))

# LEMMA
def miss(+g: N.Prog, +l: Nat, +ps: Wi.Ps(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +id: Nat, +i: U32, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +p: Sn.Parts(g, S.Cells{m, shown, notes, ss}), +a: Gc.Spots.has(notes, id, 6n),
  h: Right(l, ps, ss)) -> No(Tt.Writes(Wi.Cells(ps), 1, U32.add(Ls.At(id), i))):
  match h:
    case Inl{e}:
      %Equal.sym(Wi.Ps(), ps, Nil{}, e) : No(Tt.Writes(Wi.Cells(_), 1, U32.add(Ls.At(id), i)))
      {==}
    case Inr{Tuple{_, Tuple{+s, Tuple{+of, e}}}}:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      %Equal.sym(Wi.Ps(), ps, Two(s), e) : No(Tt.Writes(Wi.Cells(_), 1, U32.add(Ls.At(id), i)))
      miss.two(Ro2.First(s), id, i, hi, parts.fit(g, cs, l, s, of, p), half.fit(id, U32.to_nat(i), hi, Cl.fit.at(notes, id, 6n, parts.notes(g, cs, p), a)),
        Cl.apart.has(notes, Ro2.First(s), 960n, id, 6n, Ro2.notes.watch(N.Prog.layout(g), m, shown, notes, ss, l, s, of, fine), a))

# The counts behind the save
# --------------------------

# a half of the watched frames that is none of the cells
def half(+g: N.Prog, +l: Nat, +id: Nat, +es: Es(), +b: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +x: Mm.Buffers, +ps: Wi.Ps(), +u: Mm.Buffers, +w: Mm.Buffers, +f: Nat, +p: Nat, +hp: Gc.Le(1n+p, 1920n), +hf: Fits(f), +rf: Pl.Recs.fit(Qr.Recs(id, es, b, x)), +r: Re.Recs.now(Qr.Recs(id, es, b, x), Qo.Bare(m, shown, notes), u, w),
  +c: Pl.Recs.clear(Qr.Recs(id, es, b, x), f, 960n), +n: No(Tt.Writes(Wi.Cells(ps), 1, Gr.U(Nat.add(Nat.double(f), p)))), h: Sa.Keeps(Qz.Plus(g, l, Qo.Bare(m, shown, notes), id, es, b, x, ps), u, w)) -> Sp.Same(u, w, 1, Gr.U(Nat.add(Nat.double(f), p))):
  +j = Gr.U(Nat.add(Nat.double(f), p))
  +e = {Pc.to.u(Nat.add(Nat.double(f), p), Nm.fits.le(Nu.n32(), Nat.add(Nat.double(f), p), Nat.add(Nat.double(f), 1920n), K.le.mono(Nat.double(f), p, 1920n, K.le.trans(p, 1n+p, 1920n, K.le.succ(p, p, K.le.refl(p)), hp)), hf)) : {U32.to_nat(Gr.U(Nat.add(Nat.double(f), p))) == Nat.add(Nat.double(f), p) : Nat}}
  +t = {T.Touch{True{}, 1, j} : T.Touch}
  +two = N.Prog.two(g)
  +s = Nat.mul(l, Sl.Slice.size(two))
  +cs = Qo.Bare(m, shown, notes)
  +rs = {Qr.Recs(id, es, b, x) : Re.Recs()}
  +ls = Qz.Links()
  +z2 = {List.append(&2, Zo.Zone, Sa.Arrays(l), Nil{}) : Zo.Zones()}
  +z3 = {List.append(&2, Zo.Zone, Re.Rec.zones(rs), z2) : Zo.Zones()}
  Ps2.keeps(Qz.Plus(g, l, cs, id, es, b, x, ps), u, w, 1, j, Pl.have.app(Qz.Zones(g, l, cs, id, es, b, x), Wi.Cells(ps), t, Pl.have.app(Sa.Control(s, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, s, two), z3), t, {==},
    Pl.have.app(Re.Link.zones(ls, s, two), z3, t, Vi.free.none(Re.Link.zones(ls, s, two), 1, j, Vi.free.links(ls, s, two, 1, {==})),
      Pl.have.app(Re.Rec.zones(rs), z2, t, Pl.recs.miss(rs, j, rf, (%Equal.sym(Nat, U32.to_nat(j), Nat.add(Nat.double(f), p), e) : Pl.Skip(rs, _); Pl.skip.of(rs, cs, u, w, f, 960n, p, hp, r, c))),
        Me2.free.arrays(l, Nil{}, j, {==})))), n), h, {==})

# a word that has its low half, and a high half of 0, is a number
def number(+n: Lr.Nums, +w: Mm.Buffers, +i: Nat, +x: U32, +a: {Me.Read(w, 1, Ls.At(i)) == Some{x} : Mu()}, +b: {Me.Read(w, 1, U32.add(Ls.At(i), 1)) == Some{0} : Mu()}) -> Hp.Ex(Nat, k => Ls.Has(n, Nt.Wd.num{k}, w, 1, i)):
  +k = U32.to_nat(x)
  (k, (U32.from_nat(k), (0, (Gw.num.is(n, k, Na.to.fits(x)), ((%Equal.sym(U32, U32.from_nat(k), x, Na.from.to(x)) : {Me.Read(w, 1, Ls.At(i)) == Some{_} : Mu()}; a), b)))))

def there.of(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +ew: {W.Size(u, 1) == W.Size(w, 1) : Mu()}, h: Sigma<&2, &2, U32, n => K.P2({W.Size(u, 1) == Some{n} : Mu()}, {Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, n)) == True{} : Bool})>) -> Sigma<&2, &2, U32, x => {Me.Read(w, 1, j) == Some{x} : Mu()}>:
  match h:
    case Tuple{+n, Tuple{+s, +l}}:
      Ba.some.in(Mm.Buffers.at(w, 1), j, (n, ((%ew : {_ == Some{n} : Mu()}; s), l)))

def word.of(+n: Lr.Nums, +w: Mm.Buffers, +i: Nat, +b: {Me.Read(w, 1, U32.add(Ls.At(i), 1)) == Some{0} : Mu()}, h: Sigma<&2, &2, U32, x => {Me.Read(w, 1, Ls.At(i)) == Some{x} : Mu()}>) -> Hp.Ex(Nat, k => Ls.Has(n, Nt.Wd.num{k}, w, 1, i)):
  match h:
    case Tuple{+x, +a}:
      number(n, w, i, x, a, b)

def word(+n: Lr.Nums, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +a: Nat, +ew: {W.Size(u, 1) == W.Size(w, 1) : Mu()}, +hi: Sp.Same(u, w, 1, U32.add(Ls.At(i), 1)), h: Ls.Has(n, Nt.Wd.num{a}, u, 1, i)) -> Hp.Ex(Nat, k => Ls.Has(n, Nt.Wd.num{k}, w, 1, i)):
  match h:
    case Tuple{+lo, Tuple{+up, Tuple{+r, Tuple{+x, +y}}}}:
      word.of(n, w, i, Equal.trans(Mu(), Me.Read(w, 1, U32.add(Ls.At(i), 1)), Me.Read(u, 1, U32.add(Ls.At(i), 1)), Some{0}, Vi.same.read(u, w, 1, U32.add(Ls.At(i), 1), hi), (%Is.wd.num.hi(n, a, lo, up, r) : {Me.Read(u, 1, U32.add(Ls.At(i), 1)) == Some{_} : Mu()}; y)),
        there.of(u, w, Ls.At(i), ew, Ba.in.some(Mm.Buffers.at(u, 1), Ls.At(i), lo, x)))

# the high half of the word k of the two is none of the cells
def high(+l: Nat, +ps: Wi.Ps(), +ss: Lanes(), +s: S.Space, +p: Nat, +of: Ap.Of(ss, l, s), +hf: Fits(Ro2.First(s)), +e: {U32.to_nat(Gr.U(Nat.add(Nat.double(Ro2.First(s)), p))) == Nat.add(Nat.double(Ro2.First(s)), p) : Nat},
  x: Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(Ro2.First(s)), p), Nat.double(Ro2.First(s))), Gc.Le(1n+Nat.double(Ro2.First(s)), Nat.add(Nat.double(Ro2.First(s)), p))), y: Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(Ro2.First(s)), p), Nat.double(Nat.add(959n, Ro2.First(s)))), Gc.Le(1n+Nat.double(Nat.add(959n, Ro2.First(s))), Nat.add(Nat.double(Ro2.First(s)), p))),
  h: Right(l, ps, ss)) -> No(Tt.Writes(Wi.Cells(ps), 1, Gr.U(Nat.add(Nat.double(Ro2.First(s)), p)))):
  match h:
    case Inl{q}:
      %Equal.sym(Wi.Ps(), ps, Nil{}, q) : No(Tt.Writes(Wi.Cells(_), 1, Gr.U(Nat.add(Nat.double(Ro2.First(s)), p))))
      {==}
    case Inr{Tuple{_, Tuple{+t, Tuple{+ot, q}}}}:
      +st = {K.some.inj(S.Space, s, t, Equal.trans(Maybe<&2, S.Space>, Some{s}, S.Spaces.of(ss, l), Some{t}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(ss, l), Some{s}, of), ot)) : {s == t : S.Space}}
      %Equal.sym(Wi.Ps(), ps, Two(t), q) : No(Tt.Writes(Wi.Cells(_), 1, Gr.U(Nat.add(Nat.double(Ro2.First(s)), p))))
      %st : No(Tt.Writes(Wi.Cells(Two(_)), 1, Gr.U(Nat.add(Nat.double(Ro2.First(s)), p))))
      no.two(Ro2.First(s), Gr.U(Nat.add(Nat.double(Ro2.First(s)), p)), Nat.add(Nat.double(Ro2.First(s)), p), hf, e, x, y)

# the word 1+p of the halves, by the number of the word
def next.at(+f: Nat, +k: Nat, +p: Nat, e: {1n+Nat.double(Nat.add(k, f)) == Nat.add(Nat.double(f), p) : Nat}) -> {U32.add(Ls.At(Nat.add(k, f)), 1) == Gr.U(Nat.add(Nat.double(f), p)) : U32}:
  %e : {U32.add(Ls.At(Nat.add(k, f)), 1) == Gr.U(_) : U32}
  Ls.at.next.u(Nat.add(k, f))

def fit.small(+f: Nat, +p: Nat, +hp: Gc.Le(1n+p, 1920n), h: Fits(f)) -> {U32.to_nat(Gr.U(Nat.add(Nat.double(f), p))) == Nat.add(Nat.double(f), p) : Nat}:
  Pc.to.u(Nat.add(Nat.double(f), p), Nm.fits.le(Nu.n32(), Nat.add(Nat.double(f), p), Nat.add(Nat.double(f), 1920n), K.le.mono(Nat.double(f), p, 1920n, K.le.trans(p, 1n+p, 1920n, K.le.succ(p, p, K.le.refl(p)), hp)), h))

def one(+g: N.Prog, +l: Nat, +id: Nat, +es: Es(), +b: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +x: Mm.Buffers, +ps: Wi.Ps(), +u: Mm.Buffers, +w: Mm.Buffers, +f: Nat, +k: Nat, +p: Nat, +a: Nat, +hp: Gc.Le(1n+p, 1920n), +e: {1n+Nat.double(Nat.add(k, f)) == Nat.add(Nat.double(f), p) : Nat}, +hf: Fits(f), +rf: Pl.Recs.fit(Qr.Recs(id, es, b, x)),
  +r: Re.Recs.now(Qr.Recs(id, es, b, x), Qo.Bare(m, shown, notes), u, w), +c: Pl.Recs.clear(Qr.Recs(id, es, b, x), f, 960n), +n: No(Tt.Writes(Wi.Cells(ps), 1, Gr.U(Nat.add(Nat.double(f), p)))), +h: Sa.Keeps(Qz.Plus(g, l, Qo.Bare(m, shown, notes), id, es, b, x, ps), u, w), +i: Nat, +ei: {i == Nat.add(k, f) : Nat},
  w0: Ls.Has(N.Prog.nums(g), Nt.Wd.num{a}, u, 1, i)) -> Hp.Ex(Nat, y => Ls.Has(N.Prog.nums(g), Nt.Wd.num{y}, w, 1, i)):
  +h2 = {(%ei : Ls.Has(N.Prog.nums(g), Nt.Wd.num{a}, u, 1, _); w0) : Ls.Has(N.Prog.nums(g), Nt.Wd.num{a}, u, 1, Nat.add(k, f))}
  %Equal.sym(Nat, i, Nat.add(k, f), ei) : Hp.Ex(Nat, y => Ls.Has(N.Prog.nums(g), Nt.Wd.num{y}, w, 1, _))
  word(N.Prog.nums(g), u, w, Nat.add(k, f), a, Rq.sizes(Qz.Plus(g, l, Qo.Bare(m, shown, notes), id, es, b, x, ps), u, w, 1, h, {==}),
    (%Equal.sym(U32, U32.add(Ls.At(Nat.add(k, f)), 1), Gr.U(Nat.add(Nat.double(f), p)), next.at(f, k, p, e)) : Sp.Same(u, w, 1, _); half(g, l, id, es, b, m, shown, notes, x, ps, u, w, f, p, hp, hf, rf, r, c, n, h)), h2)

def join(+n: Lr.Nums, +w: Mm.Buffers, +s: S.Space, a: Hp.Ex(Nat, y => Ls.Has(n, Nt.Wd.num{y}, w, 1, Nat.sub(S.Space.watch(s, 0n), 1n))), b: Hp.Ex(Nat, y => Ls.Has(n, Nt.Wd.num{y}, w, 1, S.Space.watch(s, 958n)))) -> Ro2.Counts(n, w, s):
  match a b:
    case Tuple{+x, p} Tuple{+y, q}:
      (x, (y, (p, q)))

# LEMMA
def counts(+g: N.Prog, +l: Nat, +id: Nat, +es: Es(), +b: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +x: Mm.Buffers, +ps: Wi.Ps(), +u: Mm.Buffers, +w: Mm.Buffers, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +of: Ap.Of(ss, l, s), +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}),
  +p: Sn.Parts(g, S.Cells{m, shown, notes, ss}), +rn: Re.Recs.now(Qr.Recs(id, es, b, x), S.Cells{m, shown, notes, ss}, u, w), +h: Sa.Keeps(Qz.Plus(g, l, Qo.Bare(m, shown, notes), id, es, b, x, ps), u, w), +ri: Right(l, ps, ss), co: Ro2.Counts(N.Prog.nums(g), u, s)) -> Ro2.Counts(N.Prog.nums(g), w, s):
  match co:
    case Tuple{+a, Tuple{+d, Tuple{p1, p2}}}:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +y = N.Prog.layout(g)
      +f = Ro2.First(s)
      +rs = {Qr.Recs(id, es, b, x) : Re.Recs()}
      +hf = {parts.fit(g, cs, l, s, of, p) : Fits(f)}
      +bd = {Ro2.based(y, s, ws, Rr2.space.fit(y, m, shown, notes, ss, l, s, of, fine)) : Ro2.Based(y, s)}
      +r0 = {Qo.recs.bare(rs, cs, Qo.Bare(m, shown, notes), {==}, u, w, rn) : Re.Recs.now(rs, Qo.Bare(m, shown, notes), u, w)}
      +rf = {Cl.recs.fit(rs, Qo.Bare(m, shown, notes), u, w, r0, parts.notes(g, cs, p)) : Pl.Recs.fit(rs)}
      +c = {Cl.recs.far(rs, Qo.Bare(m, shown, notes), u, w, f, 960n, r0, Ro2.notes.watch(y, m, shown, notes, ss, l, s, of, fine)) : Pl.Recs.clear(rs, f, 960n)}
      join(N.Prog.nums(g), w, s,
        one(g, l, id, es, b, m, shown, notes, x, ps, u, w, f, 0n, 1n, a, {==}, K.add.comm(1n, Nat.double(f)), hf, rf, r0, c, high(l, ps, ss, s, 1n, of, hf, fit.small(f, 1n, {==}, hf), Inr{Li.le([f], [], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}, Unit{}, {==})},
          Inl{Li.le([f], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}}, Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}, Unit{}, {==})}, ri), h, Nat.sub(S.Space.watch(s, 0n), 1n), Ro2.first.is(y, s, bd), p1),
        one(g, l, id, es, b, m, shown, notes, x, ps, u, w, f, 959n, 1919n, d, {==}, K.add.comm(1919n, Nat.double(f)), hf, rf, r0, c, high(l, ps, ss, s, 1919n, of, hf, fit.small(f, 1919n, {==}, hf), Inr{Li.le([f], [], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1919n}}, Unit{}, {==})},
          Inr{Li.le([f], [], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1919n}}, Unit{}, {==})}, ri), h, S.Space.watch(s, 958n), Ro2.second.is(y, s, bd), p2))
