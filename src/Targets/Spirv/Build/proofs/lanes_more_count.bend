# How many entries the lane has, and which of them are ready
# ==========================================================
#
# count:  the lane has seen all its entries, so the word of the last one that it saw is the number of its entries, also after the pass without Show
# ready:  fewer bits are ready after the mask of the new entries

import Base
import ../../Machine/proofs/assign.bend as As
import ./lanes_atop.bend as At
import ./lanes_echo_touched.bend as Ect
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_inside_before.bend as Ib
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_entries.bend as Men
import ./lanes_more_late.bend as Mla
import ../../Model/shared/memory.bend as Mm
import ./lanes_now.bend as N
import ../../../../Shared/proofs/nat.bend as Na2
import ../../../../Shared/proofs/nums.bend as Nm
import ./lanes_note_run.bend as Nrx
import ./lanes_start_saved.bend as Ns
import ../../../../Shared/proofs/num.bend as Nu
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/passes_modes.bend as Pmo
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_state.bend as S
import ./lanes_saves_on.bend as So
import ./lanes_save_plain.bend as Spl
import ./lanes_steps.bend as T
import ./lanes_top.bend as Tp
import ../../Machine/proofs/top_twice.bend as Tw

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Len(es: Es()) -> Nat:
  List.length(&2, S.Entry, es)

# The two words are the same
# --------------------------

def pair(+ws: Vs(), +x: U32, +y: U32, +e: {x == y : U32}, +a: Tw.Is(ws, G.Fc(), x), +b: Tw.Is(ws, G.Ripe(), y)) -> {T.D(ws, G.Fc()) == T.D(ws, G.Ripe()) : U32}:
  Equal.trans(U32, T.D(ws, G.Fc()), y, T.D(ws, G.Ripe()), Equal.trans(U32, T.D(ws, G.Fc()), x, y, At.held.is(ws, G.Fc(), x, a), e), Equal.sym(U32, T.D(ws, G.Ripe()), y, At.held.is(ws, G.Ripe(), y, b)))

def both(+ws: Vs(), +c: Nat, +fc: U32, +ri: U32, +rd: U32, +e: {fc == ri : U32}, h: Mla.Late(ws, c, fc, ri, rd)) -> {T.D(ws, G.Fc()) == T.D(ws, G.Ripe()) : U32}:
  match h:
    case Inl{Tuple{+a, Tuple{+b, _}}}:
      pair(ws, Tp.Min(Gr.U(c), fc), Tp.Min(Gr.U(c), ri), Equal.cong(U32, U32, z => Tp.Min(Gr.U(c), z), fc, ri, e), a, b)
    case Inr{Tuple{+a, Tuple{+b, _}}}:
      pair(ws, fc, ri, e, a, b)

def less(+x: U32, +y: U32, +b: Bool, +e: {x == y : U32}) -> {Bool.and(U32.is_lt(x, y), b) == False{} : Bool}:
  %e : {Bool.and(U32.is_lt(x, _), b) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(x, x), False{}, Equal.trans(Bool, U32.is_lt(x, x), Nat.is_lt(U32.to_nat(x), U32.to_nat(x)), False{}, Na2.lt.to(x, x), Q.nle(U32.to_nat(x), U32.to_nat(x), K.le.refl(U32.to_nat(x))))) : {Bool.and(_, b) == False{} : Bool}
  {==}

# the save writes the word as it is
def on(+two: Nat, +ws: Vs(), +v: Bs(), +e: {T.D(ws, G.Fc()) == T.D(ws, G.Ripe()) : U32}) -> {So.Fc.on(two, ws, v) == T.D(ws, G.Fc()) : U32}:
  %Equal.sym(Bool, So.Asks(ws), False{}, less(T.D(ws, G.Fc()), T.D(ws, G.Ripe()), U32.is_lt(T.D(ws, G.Fc()), 8), e)) : {Spl.Fc.now(Bool.and(_, U32.is_eq(So.Rec(two, ws, v), 0)), T.D(ws, G.Fc())) == T.D(ws, G.Fc()) : U32}
  {==}

# The number
# ----------

def fits(+k: Nat, +l: Gc.Le(k, 24n)) -> Pc.Fits(k):
  Nu.fits.le(Nm.n32(), k, 24n, l, {==})

def eight(+d: Nat, +k: Nat, +dk: Gc.Le(d, k), +e8: {k == 8n : Nat}, +h: {U32.is_le(8, Gr.U(d)) == True{} : Bool}) -> {d == k : Nat}:
  +l = {(%e8 : Gc.Le(d, _); dk) : Gc.Le(d, 8n)}
  +f = fits(d, K.le.trans(d, 8n, 24n, l, {==}))
  +g = {(%Ect.number(d, f) : Gc.Le(8n, _); K.lt.not(U32.to_nat(Gr.U(d)), 8n, Equal.trans(Bool, Nat.is_lt(U32.to_nat(Gr.U(d)), 8n), U32.is_lt(Gr.U(d), 8), False{}, Equal.sym(Bool, U32.is_lt(Gr.U(d), 8), Nat.is_lt(U32.to_nat(Gr.U(d)), 8n), Na2.lt.to(Gr.U(d), 8)), Q.le.not(8, Gr.U(d), h)))) : Gc.Le(8n, d)}
  Equal.trans(Nat, d, 8n, k, Li.le.eq(d, 8n, l, g), Equal.sym(Nat, k, 8n, e8))

def num(+f: U32, +x: U32, +d: Nat, +k: Nat, +dk: Gc.Le(d, k), +ef: {f == Gr.U(d) : U32}, +ex: {f == x : U32}, h: Gc.Alt({x == Gr.U(k) : U32}, Gc.And({k == 8n : Nat}, {U32.is_le(8, x) == True{} : Bool}))) -> {f == Gr.U(k) : U32}:
  match h:
    case Inl{+e}:
      Equal.trans(U32, f, x, Gr.U(k), ex, e)
    case Inr{Tuple{+e8, +l}}:
      +e = {eight(d, k, dk, e8, (%ef : {U32.is_le(8, _) == True{} : Bool}; (%Equal.sym(U32, f, x, ex) : {U32.is_le(8, _) == True{} : Bool}; l))) : {d == k : Nat}}
      %e : {f == Gr.U(_) : U32}
      ef

def some(+m: Mu(), +x: U32, +y: U32, +a: {m == Some{x} : Mu()}, +b: {m == Some{y} : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, m, Some{y}, Equal.sym(Mu(), m, Some{x}, a), b))

def weak(+m: Bs(), +two: Nat, +x: U32, +k: Nat, h: Gc.Alt({x == Gr.U(k) : U32}, Gc.And({k == 8n : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(m, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y)))))))) -> Gc.Alt({x == Gr.U(k) : U32}, Gc.And({k == 8n : Nat}, {U32.is_le(8, x) == True{} : Bool})):
  match h:
    case Inl{+e}:
      Inl{e}
    case Inr{Tuple{+e, Tuple{_, Tuple{_, Tuple{+l, _}}}}}:
      Inr{(e, l)}

def count.of(+m: Bs(), +two: Nat, +o: Nat, +es: Es(), +f: U32, +g: U32, +l44: S.Link.is(m, two, 44, f), +l45: S.Link.is(m, two, 45, g), +e: {f == g : U32}, h: N.Entries.count(m, two, o, es)) -> Gc.And({f == Gr.U(Nat.add(o, Len(es))) : U32}, Gc.Le(Nat.add(o, Len(es)), 8n)):
  match h:
    case Tuple{+ds, Tuple{+os, Tuple{+ee, Tuple{_, Tuple{_, Tuple{+le, Tuple{+h44, Tuple{+x, Tuple{+h45, alt}}}}}}}}}:
      +dk = {K.le.mono(o, Len(ds), Len(es), (%Equal.sym(Es(), es, List.append(&2, S.Entry, ds, os), ee) : Gc.Le(Len(ds), Len(_)); Ib.len.app(ds, os))) : Gc.Le(Nat.add(o, Len(ds)), Nat.add(o, Len(es)))}
      (num(f, x, Nat.add(o, Len(ds)), Nat.add(o, Len(es)), dk, some(S.Link(m, two, 44), f, Gr.U(Nat.add(o, Len(ds))), l44, h44), Equal.trans(U32, f, g, x, e, some(S.Link(m, two, 45), g, x, l45, h45)), weak(m, two, x, Nat.add(o, Len(es)), alt)), le)

# The word of the entries that are there, before the pass
# -------------------------------------------------------

def pick.no(+a: U32, +x: U32, +z: U32, +h: {Me.Pick(Me.Bit(False{}), a, x) == z : U32}) -> {x == z : U32}:
  h

def pick.yes(+a: U32, +x: U32, +z: U32, +h: {Me.Pick(Me.Bit(True{}), a, x) == z : U32}) -> {a == z : U32}:
  h

def nat.same(+a: Nat, +b: Nat, +fa: Pc.Fits(a), +fb: Pc.Fits(b), +h: {Gr.U(a) == Gr.U(b) : U32}) -> {a == b : Nat}:
  Equal.trans(Nat, a, U32.to_nat(Gr.U(a)), b, Equal.sym(Nat, U32.to_nat(Gr.U(a)), a, Ect.number(a, fa)), Equal.trans(Nat, U32.to_nat(Gr.U(a)), U32.to_nat(Gr.U(b)), b, Equal.cong(U32, Nat, z => U32.to_nat(z), Gr.U(a), Gr.U(b), h), Ect.number(b, fb)))

def under(+a: Nat, +ri: U32, +fa: Pc.Fits(a), +e: {U32.is_lt(Gr.U(a), ri) == True{} : Bool}) -> Gc.Le(1n+a, U32.to_nat(ri)):
  %Ect.number(a, fa) : Gc.Le(1n+_, U32.to_nat(ri))
  K.lt.le(U32.to_nat(Gr.U(a)), U32.to_nat(ri), Q.lt.nat(Gr.U(a), ri, e))

def Less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def none.left(k: Nat, +n: Nat, +q: {Nat.add(k, n) == k : Nat}) -> {n == 0n : Nat}:
  match k:
    case 0n:
      q
    case 1n+(+p):
      none.left(p, n, Equal.cong(Nat, Nat, z => Less(z), 1n+Nat.add(p, n), 1n+p, q))

def ripe.more(+ri: U32, +k: Nat, +n: Nat, +q: {Nat.add(k, n) == k : Nat}, +l: Gc.Le(1n+Nat.add(k, n), U32.to_nat(ri))) -> Men.Ripe(ri, k, n):
  Inr{(K.le.trans(k, 1n+Nat.add(k, n), U32.to_nat(ri), K.le.trans(k, Nat.add(k, n), 1n+Nat.add(k, n), K.le.add(k, n), K.le.succ(Nat.add(k, n), Nat.add(k, n), K.le.refl(Nat.add(k, n)))), l), Inl{none.left(k, n, q)})}

def ripe.if(b: Bool, +ri: U32, +k: Nat, +n: Nat, +fk: Pc.Fits(Nat.add(k, n)), +fk0: Pc.Fits(k), +e: {U32.is_lt(Gr.U(Nat.add(k, n)), ri) == b : Bool}, +h: {Me.Pick(Me.Bit(b), Gr.U(Nat.add(k, n)), ri) == Gr.U(k) : U32}) -> Men.Ripe(ri, k, n):
  match b:
    case False{}:
      Inl{pick.no(Gr.U(Nat.add(k, n)), ri, Gr.U(k), h)}
    case True{}:
      ripe.more(ri, k, n, nat.same(Nat.add(k, n), k, fk, fk0, pick.yes(Gr.U(Nat.add(k, n)), ri, Gr.U(k), h)), under(Nat.add(k, n), ri, fk, e))

def ripe(+ws: Vs(), +k: Nat, +n: Nat, +fc: U32, +ri: U32, +rd: U32, +lc: Gc.Le(Nat.add(k, n), 24n), +e: {T.D(ws, G.Ripe()) == Gr.U(k) : U32}, h: Mla.Late(ws, Nat.add(k, n), fc, ri, rd)) -> Men.Ripe(ri, k, n):
  match h:
    case Inr{Tuple{_, Tuple{+b, _}}}:
      Inl{Equal.trans(U32, ri, T.D(ws, G.Ripe()), Gr.U(k), Equal.sym(U32, T.D(ws, G.Ripe()), ri, At.held.is(ws, G.Ripe(), ri, b)), e)}
    case Inl{Tuple{_, Tuple{+b, _}}}:
      ripe.if(U32.is_lt(Gr.U(Nat.add(k, n)), ri), ri, k, n, fits(Nat.add(k, n), lc), fits(k, K.le.trans(k, Nat.add(k, n), 24n, K.le.add(k, n), lc)), {==},
        Equal.trans(U32, Tp.Min(Gr.U(Nat.add(k, n)), ri), T.D(ws, G.Ripe()), Gr.U(k), Equal.sym(U32, T.D(ws, G.Ripe()), Tp.Min(Gr.U(Nat.add(k, n)), ri), At.held.is(ws, G.Ripe(), Tp.Min(Gr.U(Nat.add(k, n)), ri), b)), e))

# The entries that are ready
# --------------------------

def w.pad(n: Nat, a: Word(n), b: Word(n)) -> {Word.shr.pad(n, Word.and(n, a, b)) == Word.and(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) : Word(1n+n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+p WCon{+x, +t} WCon{+y, +u}:
      Equal.cong(Word(1n+p), Word(2n+p), z => WCon{Bool.and(x, y), z}, Word.shr.pad(p, Word.and(p, t, u)), Word.and(1n+p, Word.shr.pad(p, t), Word.shr.pad(p, u)), w.pad(p, t, u))

def w.shr(n: Nat, a: Word(n), b: Word(n)) -> {Word.shr(n, Word.and(n, a, b)) == Word.and(n, Word.shr(n, a), Word.shr(n, b)) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+p WCon{_, t} WCon{_, u}:
      w.pad(p, t, u)

def w.bit(n: Nat, j: Nat, a: Word(n), b: Word(n), e: {As.Word.bit(n, j, a) == False{} : Bool}) -> {As.Word.bit(n, j, Word.and(n, a, b)) == False{} : Bool}:
  match n j a b e:
    case 0n _ WNil{} WNil{} _:
      {==}
    case 1n+p 0n WCon{+x, _} WCon{+y, _} +e:
      %Equal.sym(Bool, x, False{}, e) : {Bool.and(_, y) == False{} : Bool}
      {==}
    case 1n+p 1n+q WCon{_, t} WCon{_, u} e:
      w.bit(p, q, t, u, e)

def bit(+j: Nat, a: U32, b: U32, e: {As.Bit(j, a) == False{} : Bool}) -> {As.Bit(j, U32.and(a, b)) == False{} : Bool}:
  match a b e:
    case U32{x} U32{y} e:
      w.bit(32n, j, x, y, e)

def shr(a: U32, b: U32) -> {U32.shr(U32.and(a, b)) == U32.and(U32.shr(a), U32.shr(b)) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.shr(32n, Word.and(32n, x, y)), Word.and(32n, Word.shr(32n, x), Word.shr(32n, y)), w.shr(32n, x, y))

def shrn(i: Nat, +a: U32, +b: U32) -> {U32.shrn(U32.and(a, b), i) == U32.and(U32.shrn(a, i), U32.shrn(b, i)) : U32}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(U32, U32.shr(U32.shrn(U32.and(a, b), p)), U32.shr(U32.and(U32.shrn(a, p), U32.shrn(b, p))), U32.and(U32.shr(U32.shrn(a, p)), U32.shr(U32.shrn(b, p))), Equal.cong(U32, U32, z => U32.shr(z), U32.shrn(U32.and(a, b), p), U32.and(U32.shrn(a, p), U32.shrn(b, p)), shrn(p, a, b)), shr(U32.shrn(a, p), U32.shrn(b, p)))

def and.none(b: U32) -> {U32.and(0, b) == 0 : U32}:
  match b:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, Word.zero(32n), w), Word.zero(32n), Pmo.and.zero.l(32n, w))

def bits(es: Es(), +i: Nat, +rs: U32, +m: U32, +said: List<&2, Nat>, h: N.Ready.bits(es, i, rs, said)) -> N.Ready.bits(es, i, U32.and(rs, m), said):
  match es h:
    case Nil{} +e:
      %Equal.sym(U32, U32.shrn(U32.and(rs, m), i), U32.and(U32.shrn(rs, i), U32.shrn(m, i)), shrn(i, rs, m)) : {_ == 0 : U32}
      %Equal.sym(U32, U32.shrn(rs, i), 0, e) : {U32.and(_, U32.shrn(m, i)) == 0 : U32}
      and.none(U32.shrn(m, i))
    case Con{S.Entry.closed{_, _}, rest} Tuple{x, t}:
      (bit(i, rs, m, x), bits(rest, 1n+i, rs, m, said, t))
    case Con{S.Entry{_, _, _, _}, rest} Tuple{Inl{x}, t}:
      (Inl{bit(i, rs, m, x)}, bits(rest, 1n+i, rs, m, said, t))
    case Con{S.Entry{_, _, _, _}, rest} Tuple{Inr{x}, t}:
      (Inr{x}, bits(rest, 1n+i, rs, m, said, t))

def own(o: Nat, +rs: U32, +m: U32, h: N.Own.bit(o, rs)) -> N.Own.bit(o, U32.and(rs, m)):
  match o h:
    case 0n _:
      Unit{}
    case 1n+_ x:
      bit(0n, rs, m, x)

# LEMMA
def ready(+rs: U32, +m: U32, +o: Nat, +es: Es(), +said: List<&2, Nat>, h: N.Ready.now(rs, o, es, said)) -> N.Ready.now(U32.and(rs, m), o, es, said):
  (x, y) = h
  (own(o, rs, m, x), bits(es, o, rs, m, said, y))

# from the word after the pass without Show to the word after the pass with Show
# LEMMA
def ready.late(+ws: Vs(), +c: Nat, +fc: U32, +ri: U32, +rd: U32, +o: Nat, +es: Es(), +said: List<&2, Nat>, h: N.Ready.now(T.D(ws, G.Ready()), o, es, said), a: Mla.Late(ws, c, fc, ri, rd)) -> N.Ready.now(U32.and(rd, Nrx.Mask(Gr.U(c))), o, es, said):
  match a:
    case Inl{Tuple{_, Tuple{_, +x}}}:
      %At.held.is(ws, G.Ready(), U32.and(rd, Nrx.Mask(Gr.U(c))), x) : N.Ready.now(_, o, es, said)
      h
    case Inr{Tuple{_, Tuple{_, +x}}}:
      ready(rd, Nrx.Mask(Gr.U(c)), o, es, said, (%At.held.is(ws, G.Ready(), rd, x) : N.Ready.now(_, o, es, said); h))

# What the lane knows of its entries
# ----------------------------------

def Known(+ws: Vs(), +m: Bs(), +two: Nat, +k: Nat, +n: Nat, +ri: U32) -> Data:
  Gc.And(S.Link.is(m, two, 44, Gr.U(k)), Gc.And(Gc.Le(k, 8n), Gc.And({T.D(ws, G.Fc()) == Gr.U(k) : U32}, Men.Ripe(ri, k, n))))

def count.end(+ws: Vs(), +m: Bs(), +two: Nat, +k: Nat, +n: Nat, +fc: U32, +ri: U32, +rd: U32, +lc: Gc.Le(Nat.add(k, n), 24n), +a: Mla.Late(ws, Nat.add(k, n), fc, ri, rd), +q: {T.D(ws, G.Fc()) == T.D(ws, G.Ripe()) : U32}, +l44: S.Link.is(m, two, 44, T.D(ws, G.Fc())), h: Gc.And({T.D(ws, G.Fc()) == Gr.U(k) : U32}, Gc.Le(k, 8n))) -> Known(ws, m, two, k, n, ri):
  match h:
    case Tuple{+e, +l8}:
      ((%e : S.Link.is(m, two, 44, _); l44), (l8, (e, ripe(ws, k, n, fc, ri, rd, lc, Equal.trans(U32, T.D(ws, G.Ripe()), T.D(ws, G.Fc()), Gr.U(k), Equal.sym(U32, T.D(ws, G.Fc()), T.D(ws, G.Ripe()), q), e), a))))

# LEMMA
def count(+two: Nat, +ws: Vs(), +v: Bs(), +sz: So.Sized(two, v), +o: Nat, +es: Es(), +k: Nat, +n: Nat, +ek: {Nat.add(o, Len(es)) == k : Nat}, +fc: U32, +ri: U32, +rd: U32, +e: {fc == ri : U32}, +lc: Gc.Le(Nat.add(k, n), 24n), +a: Mla.Late(ws, Nat.add(k, n), fc, ri, rd), h: N.Entries.count(So.Out(two, ws, v), two, o, es)) -> Known(ws, So.Out(two, ws, v), two, k, n, ri):
  +q = {both(ws, Nat.add(k, n), fc, ri, rd, e, a) : {T.D(ws, G.Fc()) == T.D(ws, G.Ripe()) : U32}}
  +m = {So.Out(two, ws, v) : Bs()}
  +six = {Ns.written(two, ws, v, sz) : Ns.Six(two, ws, v)}
  +l44 = {(%on(two, ws, v, q) : S.Link.is(m, two, 44, _); Ns.six.fc(two, ws, v, six)) : S.Link.is(m, two, 44, T.D(ws, G.Fc()))}
  count.end(ws, m, two, k, n, fc, ri, rd, lc, a, q, l44, (%ek : Gc.And({T.D(ws, G.Fc()) == Gr.U(_) : U32}, Gc.Le(_, 8n)); count.of(m, two, o, es, T.D(ws, G.Fc()), T.D(ws, G.Ripe()), l44, Ns.six.ripe(two, ws, v, six), q, h)))
