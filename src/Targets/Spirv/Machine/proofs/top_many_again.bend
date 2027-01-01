import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./bulk_slide.bend as Bs
import ./lets.bend as L
import ./spares.bend as Sp
import ./together_writes.bend as Tw
import ./top_text.bend as Y
import ./writes.bend as Wr
import ./top_again.bend as Ta
import ./top_many.bend as Tm

# Top once more, with up to 24 entries
# ====================================
#
# As ./top_again.bend, on ./top_many.bend.

# what Top sets
def Us(+n: Nat, +q: Bool, +w: A.Val, +ph: A.Val, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32) -> V.Facts():
  Y.Watched(n, q, w, ph, Tm.Cut(n, ag, fc, rp, sp, rd))

def us.same(+n: Nat, +w: A.Val, +ph: A.Val, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32) -> {Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, Y.Less(n, fc))), w, ph, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Ta.Spec(n, sp), U32.and(rd, Tm.Mask(n))) == Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd) : V.Facts()}:
  +q = U32.is_eq(U32.from_nat(n), Y.Less(n, fc))
  +cut = {Tm.Cut(n, ag, fc, rp, sp, rd) : V.Facts()}
  %Equal.sym(U32, Y.Less(n, Y.Less(n, fc)), Y.Less(n, fc), Ta.less(n, fc)) : {Y.Watched(n, U32.is_eq(U32.from_nat(n), _), w, ph, Ta.Cut5(U32.and(U32.and(rd, Tm.Mask(n)), Tm.Mask(n)), Ta.Spec(n, Ta.Spec(n, sp)), Y.Less(n, Y.Less(n, rp)), _, Y.Less(n, Y.Less(n, ag)))) == Y.Watched(n, q, w, ph, cut) : V.Facts()}
  %Equal.sym(U32, Y.Less(n, Y.Less(n, ag)), Y.Less(n, ag), Ta.less(n, ag)) : {Y.Watched(n, q, w, ph, Ta.Cut5(U32.and(U32.and(rd, Tm.Mask(n)), Tm.Mask(n)), Ta.Spec(n, Ta.Spec(n, sp)), Y.Less(n, Y.Less(n, rp)), Y.Less(n, fc), _)) == Y.Watched(n, q, w, ph, cut) : V.Facts()}
  %Equal.sym(U32, Y.Less(n, Y.Less(n, rp)), Y.Less(n, rp), Ta.less(n, rp)) : {Y.Watched(n, q, w, ph, Ta.Cut5(U32.and(U32.and(rd, Tm.Mask(n)), Tm.Mask(n)), Ta.Spec(n, Ta.Spec(n, sp)), _, Y.Less(n, fc), Y.Less(n, ag))) == Y.Watched(n, q, w, ph, cut) : V.Facts()}
  %Equal.sym(U32, Ta.Spec(n, Ta.Spec(n, sp)), Ta.Spec(n, sp), Ta.spec(n, sp)) : {Y.Watched(n, q, w, ph, Ta.Cut5(U32.and(U32.and(rd, Tm.Mask(n)), Tm.Mask(n)), _, Y.Less(n, rp), Y.Less(n, fc), Y.Less(n, ag))) == Y.Watched(n, q, w, ph, cut) : V.Facts()}
  %Equal.sym(U32, U32.and(U32.and(rd, Tm.Mask(n)), Tm.Mask(n)), U32.and(rd, Tm.Mask(n)), Ta.mask(rd, Tm.Mask(n))) : {Y.Watched(n, q, w, ph, Ta.Cut5(_, Ta.Spec(n, sp), Y.Less(n, rp), Y.Less(n, fc), Y.Less(n, ag))) == Y.Watched(n, q, w, ph, cut) : V.Facts()}
  {==}

# The variables after it
# ----------------------

def facts(+links: Nat, +a: Nat, +s: U32, n: Nat, q: Bool, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +w: A.Val, +ph: A.Val, +vs: Ta.Xs(), +r: L.Room(vs), h: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs)) -> L.Has.all(V.Un(Y.Facts(s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Ta.Spec(n, sp), U32.and(rd, Tm.Mask(n))), Y.Areas(links, a)), L.Puts(V.Un(Us(n, q, w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs)):
  match n q h:
    case 0n +q Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, _}}}}}:
      L.looks(V.Un(Y.Facts(s, 0n, me, md, Y.Less(0n, ag), Y.Less(0n, fc), Y.Less(0n, rp), Ta.Spec(0n, sp), U32.and(rd, Tm.Mask(0n))), Y.Areas(links, a)), V.Un(Us(0n, q, w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs, r, {==}, (h1, (h2, (h3, (h4, (h5, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))
    case 1n+(+k) True{} Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, _}}}}}:
      L.looks(V.Un(Y.Facts(s, 1n+k, me, md, Y.Less(1n+k, ag), Y.Less(1n+k, fc), Y.Less(1n+k, rp), Ta.Spec(1n+k, sp), U32.and(rd, Tm.Mask(1n+k))), Y.Areas(links, a)), V.Un(Us(1n+k, True{}, w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs, r, {==}, (h1, (h2, (h3, (h4, (h5, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))
    case 1n+(+k) False{} Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, _}}}}}:
      L.looks(V.Un(Y.Facts(s, 1n+k, me, md, Y.Less(1n+k, ag), Y.Less(1n+k, fc), Y.Less(1n+k, rp), Ta.Spec(1n+k, sp), U32.and(rd, Tm.Mask(1n+k))), Y.Areas(links, a)), V.Un(Us(1n+k, False{}, w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs, r, {==}, (h1, (h2, (h3, (h4, (h5, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))

# The run
# -------

def shift(k: Nat, h: {Nat.is_lt(k, 24n) == True{} : Bool}) -> {U32.is_eq(U32.add(2, U32.shln(U32.from_nat(k), 1n)), 0) == False{} : Bool}:
  match k h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n _:
      {==}
    case 10n _:
      {==}
    case 11n _:
      {==}
    case 12n _:
      {==}
    case 13n _:
      {==}
    case 14n _:
      {==}
    case 15n _:
      {==}
    case 16n _:
      {==}
    case 17n _:
      {==}
    case 18n _:
      {==}
    case 19n _:
      {==}
    case 20n _:
      {==}
    case 21n _:
      {==}
    case 22n _:
      {==}
    case 23n _:
      {==}
    case 24n+(+p) h:
      K.lt.zero({U32.is_eq(U32.add(2, U32.shln(U32.from_nat(24n+p), 1n)), 0) == False{} : Bool}, p, h)

def lasts(n: Nat, +w: A.Val, +ph: A.Val, +o0: U32, +o1: U32, +x: U32, +hn: {Nat.is_lt(n, 25n) == True{} : Bool}) -> {V.Upd(Y.Words(n, o0, o1, w, ph), 2n, 0, A.Num{x}) == Y.Words(n, x, o1, w, ph) : V.Cells()}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      %Equal.sym(Bool, U32.is_eq(U32.add(2, U32.shln(U32.from_nat(k), 1n)), 0), False{}, shift(k, hn)) : {Con{V.Cell{0n, G.Reg.base(), A.Ptr{2n, 1920}}, Con{V.Cell{2n, 0, A.Num{x}}, Con{V.Cell{2n, 1918, A.Num{o1}}, [V.Cell{2n, U32.add(2, U32.shln(U32.from_nat(k), 1n)), Bool.pick(A.Val, _, A.Num{x}, w)}, V.Cell{1n, U32.add(65, U32.shln(U32.from_nat(k), 1n)), ph}]}}} == Y.Words(1n+k, x, o1, w, ph) : V.Cells()}
      {==}

def second(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Ta.Xs(), +bs: Mm.Buffers, +d: Mm.Buffers, +hn: {Nat.is_lt(n, 25n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +w1: Ta.Wrs(links, a, s, 0, U32.from_nat(n), bs, d), +run: {T.Code(G.Top(), t, vs, bs) == T.Code(Ta.One(), t, vs, d) : Ta.End()}, +al: V.All(Y.Words(n, U32.from_nat(n), o1, w, ph), Y.Areas(links, a), s, d), ca: Wr.Can(d, 1, A.Addr(Y.Areas(links, a), s, 2n, 1918), Y.Keeps(me, md))) -> Ta.Steps(links, a, s, n, me, md, ag, fc, rp, sp, rd, t, vs, bs):
  match ca:
    case Tuple{+e, +w2}:
      +su = {(ha, ({==}, (V.known(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), vs, G.Base(), A.Num{s}, Y.Areas(links, a), ha, {==}), al))) : R.Sure(Nil{}, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, U32.from_nat(n), o1, w, ph), d, Y.Areas(links, a), s)}
      +go = R.aim(1, Ta.Where(Ta.One()), Ta.What(Ta.One()), Ta.Rest(), t, Nil{}, vs, d, e, Y.Areas(links, a), s, 2n, 1918, A.Num{Y.Keeps(me, md)}, {==}, Ta.aimed(V.At(1, Ta.Where(Ta.One()), t, vs, d), Y.Areas(links, a), s, 1918, Ta.addr(Ta.Where(Ta.One()), t, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, U32.from_nat(n), o1, w, ph), d, Y.Areas(links, a), s, 1918, A.Wrd{2n, 1918}, r, fi, su, {==}, {==})), R.value(Ta.What(Ta.One()), t, Nil{}, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, U32.from_nat(n), o1, w, ph), d, Y.Areas(links, a), s, A.Num{Y.Keeps(me, md)}, r, fi, su, {==}), w2)
      (d, (e, (w1, (w2, Equal.trans(Ta.End(), T.Code(G.Top(), t, vs, bs), T.Code(Ta.One(), t, vs, d), T.Code(Ta.Rest(), t, vs, e), run, go)))))

def first(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Ta.Xs(), +bs: Mm.Buffers, +hn: {Nat.is_lt(n, 25n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs), ca: Wr.Can(bs, 1, A.Addr(Y.Areas(links, a), s, 2n, 0), U32.from_nat(n))) -> Ta.Steps(links, a, s, n, me, md, ag, fc, rp, sp, rd, t, vs, bs):
  match ca:
    case Tuple{+d, +w1}:
      +su = {(ha, ({==}, (V.known(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), vs, G.Base(), A.Num{s}, Y.Areas(links, a), ha, {==}), al))) : R.Sure(Nil{}, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, o0, o1, w, ph), bs, Y.Areas(links, a), s)}
      +go = R.aim(1, Ta.Where(G.Top()), Ta.What(G.Top()), Ta.One(), t, Nil{}, vs, bs, d, Y.Areas(links, a), s, 2n, 0, A.Num{U32.from_nat(n)}, {==}, Ta.aimed(V.At(1, Ta.Where(G.Top()), t, vs, bs), Y.Areas(links, a), s, 0, Ta.addr(Ta.Where(G.Top()), t, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, o0, o1, w, ph), bs, Y.Areas(links, a), s, 0, A.Wrd{2n, 0}, r, fi, su, {==}, {==})), R.value(Ta.What(G.Top()), t, Nil{}, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, o0, o1, w, ph), bs, Y.Areas(links, a), s, A.Num{U32.from_nat(n)}, r, fi, su, {==}), w1)
      +al1 = {(%lasts(n, w, ph, o0, o1, U32.from_nat(n), hn) : V.All(_, Y.Areas(links, a), s, d); R.upd(Y.Words(n, o0, o1, w, ph), 2n, 0, A.Num{U32.from_nat(n)}, Y.Areas(links, a), s, bs, d, fi, {==}, w1, al)) : V.All(Y.Words(n, U32.from_nat(n), o1, w, ph), Y.Areas(links, a), s, d)}
      second(links, a, s, n, me, md, ag, fc, rp, sp, rd, o1, w, ph, t, vs, bs, d, hn, fi, r, ha, w1, go, al1, Ta.there(Y.Words(n, U32.from_nat(n), o1, w, ph), Y.Areas(links, a), s, d, 1918, o1, Y.Keeps(me, md), al1, {==}))

def steps(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Ta.Xs(), +bs: Mm.Buffers, +hn: {Nat.is_lt(n, 25n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs)) -> Ta.Steps(links, a, s, n, me, md, ag, fc, rp, sp, rd, t, vs, bs):
  first(links, a, s, n, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, bs, hn, fi, r, ha, al, Ta.there(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs, 0, o0, U32.from_nat(n), al, {==}))

def last(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Ta.Xs(), +cs: Mm.Buffers, +hn: {Nat.is_lt(n, 25n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +ys: Ta.Xs(), +ey: {L.Puts(V.Un(Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs) == ys : Ta.Xs()}, x: R.Ends(T.Code(G.Top(), t, ys, cs), Tm.Topped(n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Ta.Spec(n, sp), U32.and(rd, Tm.Mask(n)), w, ph), ys, Y.Facts(s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Ta.Spec(n, sp), U32.and(rd, Tm.Mask(n))), cs, Y.Areas(links, a), s, 2, 0)) ->
    Sigma<&2, &2, Mm.Buffers, es => {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, es}} : Ta.End()}>:
  match x:
    case Tuple{+es, Tuple{+go, _}}:
      +us = V.Un(Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a))
      +same = {(%us.same(n, w, ph, ag, fc, rp, sp, rd) : {T.Code(G.Top(), t, ys, cs) == Some{Me.St{L.Puts(V.Un(_, Y.Areas(links, a)), ys), es}} : Ta.End()}; go) : {T.Code(G.Top(), t, ys, cs) == Some{Me.St{L.Puts(us, ys), es}} : Ta.End()}}
      +e2 = {(%ey : {L.Puts(us, _) == _ : Ta.Xs()}; Ta.puts.twice(us, vs)) : {L.Puts(us, ys) == ys : Ta.Xs()}}
      (es, (%e2 : {T.Code(G.Top(), t, ys, cs) == Some{Me.St{_, es}} : Ta.End()}; same))

def close(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Ta.Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +hn: {Nat.is_lt(n, 25n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs), +ys: Ta.Xs(), +ey: {L.Puts(V.Un(Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs) == ys : Ta.Xs()}, +r1: {T.Code(G.Top(), t, vs, bs) == Some{Me.St{ys, cs}} : Ta.End()}, +ry: L.Room(ys),
    +hy: L.Has.all(V.Un(Y.Facts(s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Ta.Spec(n, sp), U32.and(rd, Tm.Mask(n))), Y.Areas(links, a)), ys), +ac: V.All(Y.Words(n, U32.from_nat(n), Y.Keeps(me, md), w, ph), Y.Areas(links, a), s, cs), x: Sigma<&2, &2, Mm.Buffers, es => {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, es}} : Ta.End()}>) -> {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, cs}} : Ta.End()}:
  match x:
    case Tuple{+es, +r2}:
      %Ta.again.of(links, a, s, n, me, md, ag, fc, rp, sp, rd, t, vs, bs, cs, ys, ys, es, fi, r1, r2, steps(links, a, s, n, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, bs, hn, fi, r, ha, al), steps(links, a, s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Ta.Spec(n, sp), U32.and(rd, Tm.Mask(n)), U32.from_nat(n), Y.Keeps(me, md), w, ph, t, ys, cs, hn, fi, ry, hy, ac)) : {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, _}} : Ta.End()}
      r2

# LEMMA. x: what ./top.bend says of the first run. After it Top changes nothing
def again(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Ta.Xs(), +bs: Mm.Buffers, +hn: {Nat.is_lt(n, 25n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs), +ys: Ta.Xs(), +cs: Mm.Buffers, +ey: {L.Puts(V.Un(Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs) == ys : Ta.Xs()}, +ac: V.All(Y.Words(n, U32.from_nat(n), Y.Keeps(me, md), w, ph), Y.Areas(links, a), s, cs), +r1: {T.Code(G.Top(), t, vs, bs) == Some{Me.St{ys, cs}} : Ta.End()}) ->
    {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, cs}} : Ta.End()}:
  +us = V.Un(Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a))
  +ry = {(%ey : L.Room(_); L.room.puts(us, vs, r)) : L.Room(ys)}
  +hy = {(%ey : L.Has.all(V.Un(Y.Facts(s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Ta.Spec(n, sp), U32.and(rd, Tm.Mask(n))), Y.Areas(links, a)), _); facts(links, a, s, n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), me, md, ag, fc, rp, sp, rd, w, ph, vs, r, ha)) : L.Has.all(V.Un(Y.Facts(s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Ta.Spec(n, sp), U32.and(rd, Tm.Mask(n))), Y.Areas(links, a)), ys)}
  close(links, a, s, n, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, bs, cs, hn, fi, r, ha, al, ys, ey, r1, ry, hy, ac, last(links, a, s, n, me, md, ag, fc, rp, sp, rd, w, ph, t, vs, cs, hn, fi, ys, ey,
    Tm.tops()(ys)(cs)(links)(a)(t)(s)(n)(me)(md)(Y.Less(n, ag))(Y.Less(n, fc))(Y.Less(n, rp))(Ta.Spec(n, sp))(U32.and(rd, Tm.Mask(n)))(U32.from_nat(n))(Y.Keeps(me, md))(w)(ph)(2)(0)(hn)(fi)(ry)(hy)(ac)(Sp.misses(Y.Words(n, U32.from_nat(n), Y.Keeps(me, md), w, ph), Y.Areas(links, a), s))))
