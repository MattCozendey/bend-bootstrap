# What the lane holds before it shows
# ===================================
#
# For Roomy.law of ./lanes_shows_split.bend, from the state that the save without Show gives (w) to the slice that the lane reads (v).
#
#   moved    LEMMA: the memory before the lane counted
#   held     LEMMA: the values of the noted frames
#   words    LEMMA: the memory is there, for other buffers with the same memory

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_shows_ends.bend as Ed
import ./lanes_lane_ends.bend as En
import ../../Machine/group.bend as G
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_kept_back.bend as Kb
import ./lanes_known_on.bend as Ko
import ./lanes_shows_late.bend as La
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Lsx
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/impl.bend as Ma
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_known.bend as Mkn
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_moved.bend as Mo2
import ./lanes_more_writes.bend as Mw
import ./lanes_now.bend as N
import ./lanes_more_news.bend as Ne
import ./lanes_start_saved.bend as Ns
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/pass_far.bend as Pf
import ../../../../Compiler/Select/proofs/rel.bend as Ref
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_tail.bend as Tax
import ./lanes_topped.bend as Td2
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_on_view.bend as V

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# The first word of the memory
# ----------------------------

def sub.of(+a: Nat, +c: Nat) -> {U32.sub(Gr.U(Nat.add(c, a)), Gr.U(c)) == Gr.U(a) : U32}:
  %K.add.comm(a, c) : {U32.sub(Gr.U(_), Gr.U(c)) == Gr.U(a) : U32}
  %Equal.sym(U32, Gr.U(Nat.add(a, c)), U32.add(Gr.U(a), Gr.U(c)), Gr.nat(a, c)) : {U32.sub(_, Gr.U(c)) == Gr.U(a) : U32}
  Gr.forth(Gr.U(a), Gr.U(c))

def two(+bb: Nat, +t: U32, +e: {t == Gr.U(Nat.double(Nat.add(960n, bb))) : U32}) -> Mw.Two(t, bb):
  %Equal.sym(U32, t, Gr.U(Nat.double(Nat.add(960n, bb))), e) : Mw.Two(_, bb)
  (Equal.trans(U32, U32.sub(Gr.U(Nat.double(Nat.add(960n, bb))), 1920), Gr.U(Nat.double(bb)), Lsx.At(bb), sub.of(Nat.double(bb), 1920n), Equal.sym(U32, Lsx.At(bb), Gr.U(Nat.double(bb)), Lsx.at.u(bb))),
    Equal.trans(U32, U32.sub(Gr.U(Nat.double(Nat.add(960n, bb))), 2), Gr.U(Nat.double(Td2.Late(bb))), Lsx.At(Td2.Late(bb)), sub.of(Nat.double(Td2.Late(bb)), 2n), Equal.sym(U32, Lsx.At(Td2.Late(bb)), Gr.U(Nat.double(Td2.Late(bb))), Lsx.at.u(Td2.Late(bb)))))

# y: the register 54
def first(+l: Nat, +two: Nat, +vs: Vs(), +bs: Bs(), +t: U32, +y: U32, +hb: Tw.Is(vs, G.Base(), Gr.U(En.At(l, two))), +h: {Me.Read(bs, 0, U32.add(Gr.U(En.At(l, two)), 54)) == Some{y} : Mu()}, +e: {Lv.Eval(Tw.First(), Gr.U(l), vs, bs) == Some{t} : Mu()}) -> {t == O.Right(y, 2n) : U32}:
  K.some.inj(U32, t, O.Right(y, 2n), Equal.trans(Mu(), Some{t}, Lv.Eval(Tw.First(), Gr.U(l), vs, bs), Some{O.Right(y, 2n)}, Equal.sym(Mu(), Lv.Eval(Tw.First(), Gr.U(l), vs, bs), Some{t}, e),
    Ed.quarter(Lv.Eval(Tw.X(G.Reg(54)), Gr.U(l), vs, bs), y, Lv.bind(U32, U32, Lv.Eval(Ma.Add(G.V(G.Base()), G.K(54)), Gr.U(l), vs, bs), a => Me.Read(bs, 0, a), Gr.U(Nat.add(En.At(l, two), 54n)), Some{y}, Pf.machine.at(Gr.U(l), En.At(l, two), 54n, vs, bs, hb),
      (%Equal.sym(U32, Gr.U(Nat.add(En.At(l, two), 54n)), U32.add(Gr.U(En.At(l, two)), 54), Gr.nat(En.At(l, two), 54n)) : {Me.Read(bs, 0, _) == Some{y} : Mu()}; h)))))

# the lane reads its register in the slice
def at(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +x: U32, +sz: So.Sized(two, v), +e: {Ak.Reg(v, 54) == x : U32}, se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two))) -> {Me.Read(bs, 0, U32.add(Gr.U(En.At(l, two)), 54)) == Some{x} : Mu()}:
  match se:
    case Tuple{+f, Tuple{_, +vw}}:
      Sc.read.zero(v, bs, Gr.U(En.At(l, two)), Ko.Size(two), 54, x, f, vw, (%e : {Me.Read(v, 0, 54) == Some{_} : Mu()}; Ak.reg(two, v, 54n, sz, {==})))

# LEMMA
def two.of(+l: Nat, +two0: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +t: U32, +bb: Nat, +sz: So.Sized(two0, v), +e: {Ak.Reg(v, 54) == S.Bytes(Nat.add(960n, bb)) : U32}, +se: V.Sees(vs, v, bs, Ko.Start(l, two0), Ko.Size(two0)), +hb: Tw.Is(vs, G.Base(), Gr.U(En.At(l, two0))), +ht: {Lv.Eval(Tw.First(), Gr.U(l), vs, bs) == Some{t} : Mu()}, +f: Pc.Fits(Nat.mul(8n, Nat.add(960n, bb)))) -> Mw.Two(t, bb):
  two(bb, t, Equal.trans(U32, t, O.Right(S.Bytes(Nat.add(960n, bb)), 2n), Gr.U(Nat.double(Nat.add(960n, bb))), first(l, two0, vs, bs, t, S.Bytes(Nat.add(960n, bb)), hb, at(l, two0, vs, v, bs, S.Bytes(Nat.add(960n, bb)), sz, e, se), ht), Rs.right(Nat.add(960n, bb), f)))

# The memory before the lane counted
# ----------------------------------

def low(g: Tax.Gave, +j: U32) -> Kb.Low(Tax.Gives(g, j), 1):
  match g:
    case Tax.Gave.none{}:
      Unit{}
    case Tax.Gave.one{_, _}:
      ({==}, ({==}, Unit{}))
    case Tax.Gave.two{_, _, _, _}:
      ({==}, ({==}, ({==}, ({==}, Unit{}))))

# LEMMA
def moved(+two: Nat, +vs: Vs(), +v: Bs(), +ws: Vs(), +t: U32, +i: Nat, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +sl: So.Sized(two, Ed.Last(p, gg, t, i, v)), +tpu: St.There(La.Puts(p, t), v), +tg: St.There(Tax.Gives(gg, Gr.U(i)), St.After(La.Puts(p, t), v)), +tw: Mw.Two(t, bb)) -> Mo2.Moved(v, So.Out(two, ws, Ed.Last(p, gg, t, i, v)), bb):
  +u = St.After(La.Puts(p, t), v)
  +z = Ed.Last(p, gg, t, i, v)
  (p, (t, (tw, (tpu, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(z, 1), Mm.Buffers.at(So.Out(two, ws, z), 1), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, 1), Mm.Buffers.at(u, 1), Kb.after.same(Tax.Gives(gg, Gr.U(i)), u, 1, tg, low(gg, Gr.U(i)))),
    Ns.sees.one(two, z, So.Out(two, ws, z), Ns.sees(two, ws, z, sl)))))))

# The values of the noted frames
# ------------------------------

def At.lay(z: Ne.At) -> S.Lay:
  match z:
    case Ne.At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      S.Lay{new, olds}

def At.shown(z: Ne.At) -> H.Spots():
  match z:
    case Ne.At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      shown

def holds(z: Ne.At, +fs: S.Frames(), +b: Nat, h: S.Holds(Ne.At.m(z), At.lay(z), At.shown(z), Ref.Frames.tree(fs), Nt.Mem.get(Ne.At.m(z), b))) -> Ne.At.holds(z, fs, b):
  match z h:
    case Ne.At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown} h:
      h

# LEMMA
def held(xs: List<&2, S.Noted>, +z: Ne.At, +w: Nt.Wd, +k: Nat, +b: Nat, h: N.Watched.at(S.Watched.noted(xs), Ne.At.m(z), At.lay(z), At.shown(z), b, w, k), kn: Mkn.Knowns(xs, Ne.At.pb(z))) -> Ne.Held(xs, z, b):
  match xs h kn:
    case Nil{} _ _:
      Unit{}
    case Con{S.Noted{+f, +fs}, +rest} Tuple{Tuple{+a, _}, more} Tuple{+c, +ks}:
      ((c, holds(z, Con{f, fs}, b, a)), held(rest, z, w, k, 1n+b, more, ks))

# The words of the memory
# -----------------------

def has(+n: Lr.Nums, +w: Nt.Wd, +u: Bs(), +v: Bs(), +i: Nat, +e: Sc.Buffer.same(u, v, 1), h: Lsx.Has(n, w, u, 1, i)) -> Lsx.Has(n, w, v, 1, i):
  (+lo, (+hi, (a, (b, c)))) = h
  (lo, (hi, (a, (Sc.read.other(1, u, v, Lsx.At(i), lo, e, b), Sc.read.other(1, u, v, U32.add(Lsx.At(i), 1), hi, e, c)))))

def words(ms: List<&2, Nt.Wd>, +n: Lr.Nums, +u: Bs(), +v: Bs(), +i: Nat, +e: Sc.Buffer.same(u, v, 1), h: Lsx.Words(ms, n, u, 1, i)) -> Lsx.Words(ms, n, v, 1, i):
  match ms h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{a, more}:
      (has(n, w, u, v, i, e, a), words(rest, n, u, v, 1n+i, e, more))
