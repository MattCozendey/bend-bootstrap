# The two words of the watched frames, from the register of the base
# ===================================================================
#
# Pr: the turn writes nothing of the memory, or the lane is a helper and the words are those that Top of ../../Machine/group.bend takes from the register of its base. LEMMA right: then they are the two words of the lane's own frames (Right of ./lanes_quits_cells.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Code/impl.bend as Cd
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_apart.bend as Ap
import ./lanes_enter_first.bend as Ef
import ./lanes_holds.bend as H
import ./lanes_left_watch.bend as Lw
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_make_numbers.bend as Mn
import ./lanes_noted_left.bend as Nd
import ./lanes_now.bend as N
import ./lanes_room.bend as Ro2
import ./lanes_room_rest.bend as Rr2
import ./lanes_state.bend as S
import ./lanes_quits_cells.bend as Qc
import ./lanes_quits_slot.bend as Qsl
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_words.bend as Qw

def Lanes() -> Data:
  List<&2, S.Lane>

def Place(+r: U32, +k: U32) -> U32:
  U32.sub(Maybe.default(&2, U32, Me.Bin.eval(Sh.Bin.shr{}, r, 2), 0), k)

def Of.reg(+r: U32) -> Wi.Ps():
  [Place(r, 1920), Place(r, 2)]

def Pr(+l: Nat, +ps: Wi.Ps(), +two: Nat, +u: Mm.Buffers) -> Data:
  Gc.Alt({ps == Nil{} : Wi.Ps()}, Gc.And({Nat.is_eq(l, 0n) == False{} : Bool}, Hp.Ex(U32, r => Gc.And({Me.Read(u, 0, U32.add(Ln.Start(l, two), G.Reg.base())) == Some{r} : Maybe<&2, U32>}, {ps == Of.reg(r) : Wi.Ps()}))))

# The numbers
# -----------

def place(+a: Nat, +k: U32, +f: {Nu.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}) -> {Place(Cd.Low8(a), k) == U32.sub(Ls.At(a), k) : U32}:
  +e = {(%Rf.low8.right2(a, f) : {Me.Bin.eval(Sh.Bin.shr{}, Cd.Low8(a), 2) == Some{_} : Maybe<&2, U32>}; Wo.shr(Cd.Low8(a), 2)) : {Me.Bin.eval(Sh.Bin.shr{}, Cd.Low8(a), 2) == Some{Ls.At(a)} : Maybe<&2, U32>}}
  %Equal.sym(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shr{}, Cd.Low8(a), 2), Some{Ls.At(a)}, e) : {U32.sub(Maybe.default(&2, U32, _, 0), k) == U32.sub(Ls.At(a), k) : U32}
  {==}

def one(+b: Nat) -> {U32.sub(Ls.At(Nat.add(960n, b)), 1920) == Ls.At(b) : U32}:
  %Equal.sym(U32, Ls.At(Nat.add(960n, b)), Gr.U(Nat.double(Nat.add(960n, b))), Ls.at.u(Nat.add(960n, b))) : {U32.sub(_, 1920) == Ls.At(b) : U32}
  %Equal.sym(U32, Ls.At(b), Gr.U(Nat.double(b)), Ls.at.u(b)) : {U32.sub(Gr.U(Nat.double(Nat.add(960n, b))), 1920) == _ : U32}
  Gr.eq([b], [], Gr.G.s{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}}}, Gr.G.k{1920}}, Gr.G.n{Li.E.d{Li.E.v{0n}}}, {==})

def two(+b: Nat) -> {U32.sub(Ls.At(Nat.add(960n, b)), 2) == Ls.At(Nat.add(959n, b)) : U32}:
  %Equal.sym(U32, Ls.At(Nat.add(960n, b)), Gr.U(Nat.double(Nat.add(960n, b))), Ls.at.u(Nat.add(960n, b))) : {U32.sub(_, 2) == Ls.At(Nat.add(959n, b)) : U32}
  %Equal.sym(U32, Ls.At(Nat.add(959n, b)), Gr.U(Nat.double(Nat.add(959n, b))), Ls.at.u(Nat.add(959n, b))) : {U32.sub(Gr.U(Nat.double(Nat.add(960n, b))), 2) == _ : U32}
  Gr.eq([b], [], Gr.G.s{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}}}, Gr.G.k{2}}, Gr.G.n{Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}}, {==})

def pair(+b: Nat, +f: {Nu.fits(Nms.n32(), Q.times2(3n, Nat.add(960n, b))) == True{} : Bool}) -> {Of.reg(Cd.Low8(Nat.add(960n, b))) == [Ls.At(b), Ls.At(Nat.add(959n, b))] : Wi.Ps()}:
  +a = {Nat.add(960n, b) : Nat}
  %Equal.sym(U32, Place(Cd.Low8(a), 1920), Ls.At(b), Equal.trans(U32, Place(Cd.Low8(a), 1920), U32.sub(Ls.At(a), 1920), Ls.At(b), place(a, 1920, f), one(b))) : {[_, Place(Cd.Low8(a), 2)] == [Ls.At(b), Ls.At(Nat.add(959n, b))] : Wi.Ps()}
  %Equal.sym(U32, Place(Cd.Low8(a), 2), Ls.At(Nat.add(959n, b)), Equal.trans(U32, Place(Cd.Low8(a), 2), U32.sub(Ls.At(a), 2), Ls.At(Nat.add(959n, b)), place(a, 2, f), two(b))) : {[Ls.At(b), _] == [Ls.At(b), Ls.At(Nat.add(959n, b))] : Wi.Ps()}
  {==}

# The space
# ---------

def Bs(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, +base, _, _, _}:
      base

# the watched frames end in the memory
def in.w(s: S.Space, +y: Rt.Layout, +hi: Nat, b: Ro2.Based(y, s), h: Ap.Within(S.Space.spans(y, s), 0n, hi)) -> Gc.And({Bs(s) == Nat.add(960n, Ro2.First(s)) : Nat}, Gc.Le(Nat.add(960n, Ro2.First(s)), hi)):
  match s b h:
    case S.Space{_, _, +base, _, _, _} b Tuple{Tuple{_, x}, _}:
      (Ro2.base.is(base, b), x)

def fits(+q: Nat, +b: Nat, +lt: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, le: Gc.Le(Nat.add(960n, b), Mn.W(q))) -> {Nu.fits(Nms.n32(), Q.times2(3n, Nat.add(960n, b))) == True{} : Bool}:
  Ef.low.fits(Nat.add(960n, b), q, Nd.f16(q, lt), (%Fm.mul.times2(13n, q) : Gc.Le(Nat.add(960n, b), _); le))

def reg(s: S.Space, +n: Lr.Nums, +v: Mm.Buffers, +e: Nat, +nx: Nt.Wd, h: N.Space.idle(n, v, Ro2.Grown(s, e, nx))) -> {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Bs(s))} : Maybe<&2, U32>}:
  match s h:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _} Tuple{Tuple{_, Tuple{_, Tuple{Tuple{x, _}, _}}}, _}:
      x

# the register in the state is that of the lane
def raw(+l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +hi: {Nat.is_lt(54n, Sl.Slice.size(two)) == True{} : Bool}, vw: S.View.of(u, l, two, v)) -> {Me.Read(v, 0, G.Reg.base()) == Me.Read(u, 0, U32.add(Ln.Start(l, two), G.Reg.base())) : Maybe<&2, U32>}:
  Sc.words.at(Sl.Slice.size(two), v, u, Ln.Start(l, two), 54n, hi, Qw.words(l, two, v, u, vw))

def in.slice(+two: Nat) -> {Nat.is_lt(54n, Sl.Slice.size(two)) == True{} : Bool}:
  {==}

def whole(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +u: Mm.Buffers, +of: Ap.Of(ss, l, s), +b: Ro2.Based(y, s), h: N.Cells.real(y, u, S.Cells{m, shown, notes, ss}), w: Hp.Ex(Nat, q => Nd.Sized(u, q))) ->
  Gc.And({Bs(s) == Nat.add(960n, Ro2.First(s)) : Nat}, {Nu.fits(Nms.n32(), Q.times2(3n, Nat.add(960n, Ro2.First(s)))) == True{} : Bool}):
  match w:
    case Tuple{+q, Tuple{+e, +lt}}:
      +i = {in.w(s, y, Mn.W(q), b, Lw.within.of(ss, y, l, s, Mn.W(q), of, Lw.ends(y, m, shown, notes, ss, u, q, (e, lt), h))) : Gc.And({Bs(s) == Nat.add(960n, Ro2.First(s)) : Nat}, Gc.Le(Nat.add(960n, Ro2.First(s)), Mn.W(q)))}
      (K.p2.fst({Bs(s) == Nat.add(960n, Ro2.First(s)) : Nat}, Gc.Le(Nat.add(960n, Ro2.First(s)), Mn.W(q)), i), fits(q, Ro2.First(s), lt, K.p2.snd({Bs(s) == Nat.add(960n, Ro2.First(s)) : Nat}, Gc.Le(Nat.add(960n, Ro2.First(s)), Mn.W(q)), i)))

def same.reg(+s: S.Space, +r: U32, +v: Mm.Buffers, +x: Maybe<&2, U32>, a: {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Bs(s))} : Maybe<&2, U32>}, b: {Me.Read(v, 0, G.Reg.base()) == x : Maybe<&2, U32>}, c: {x == Some{r} : Maybe<&2, U32>}) -> {r == Cd.Low8(Bs(s)) : U32}:
  K.some.inj(U32, r, Cd.Low8(Bs(s)), Equal.trans(Maybe<&2, U32>, Some{r}, x, Some{Cd.Low8(Bs(s))}, Equal.sym(Maybe<&2, U32>, x, Some{r}, c), Equal.trans(Maybe<&2, U32>, x, Me.Read(v, 0, G.Reg.base()), Some{Cd.Low8(Bs(s))}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, G.Reg.base()), x, b), a)))

def two.are(+s: S.Space, +r: U32, +e: {r == Cd.Low8(Bs(s)) : U32}, h: Gc.And({Bs(s) == Nat.add(960n, Ro2.First(s)) : Nat}, {Nu.fits(Nms.n32(), Q.times2(3n, Nat.add(960n, Ro2.First(s)))) == True{} : Bool})) -> {Of.reg(r) == Qc.Two(s) : Wi.Ps()}:
  match h:
    case Tuple{+b, f}:
      %Equal.sym(U32, r, Cd.Low8(Bs(s)), e) : {Of.reg(_) == Qc.Two(s) : Wi.Ps()}
      %Equal.sym(Nat, Bs(s), Nat.add(960n, Ro2.First(s)), b) : {Of.reg(Cd.Low8(_)) == Qc.Two(s) : Wi.Ps()}
      pair(Ro2.First(s), f)

def idle.of(+g: N.Prog, +s: S.Space, +e: Nat, +nx: Nt.Wd, +v: Mm.Buffers, h: Qsl.Had(g, s, e, nx, v)) -> N.Space.idle(N.Prog.nums(g), v, Ro2.Grown(s, e, nx)):
  match h:
    case Tuple{x, _}:
      x

# LEMMA
def right(+g: N.Prog, +l: Nat, +ps: Wi.Ps(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +v: Mm.Buffers, +u: Mm.Buffers, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +of: Ap.Of(ss, l, s), +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), +wh: M.Whole(u, 1),
  +ha: Qsl.Had(g, s, e, nx, v), +vw: S.View.of(u, l, N.Prog.two(g), v), h: Pr(l, ps, N.Prog.two(g), u)) -> Qc.Right(l, ps, ss):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{+nz, Tuple{+r, Tuple{+er, +ep}}}}:
      +y = N.Prog.layout(g)
      +two = N.Prog.two(g)
      Inr{(nz, (s, (of, Equal.trans(Wi.Ps(), ps, Of.reg(r), Qc.Two(s), ep, two.are(s, r, same.reg(s, r, v, Me.Read(u, 0, U32.add(Ln.Start(l, two), G.Reg.base())), reg(s, N.Prog.nums(g), v, e, nx, idle.of(g, s, e, nx, v, ha)), raw(l, two, u, v, in.slice(two), vw), er),
        whole(y, m, shown, notes, ss, l, s, u, of, Ro2.based(y, s, ws, Rr2.space.fit(y, m, shown, notes, ss, l, s, of, fine)), re, Nd.pages(u, wh)))))))}
