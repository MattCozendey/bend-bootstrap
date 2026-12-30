# SPIR-V Build: plain-code programs have fewer than 2^23 colliding labels
# =======================================================================
#
# Proves Lk.Labels.fit(Lk.Labels.of(all_bs, Lb.Labels.none())) == True{} for any
# plain-code book ds with Pg.Form.size.defs(ds) <= U32.to_nat(33546167), abstracting
# Rt.Layout and Rp.Start.regs() so no checker evaluates large runtime addresses.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/nat.bend as Ta
import ../../../../Shared/proofs/num.bend as Nm1
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as H
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Code/impl.bend as Cd0
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/plain_each.bend as Pe
import ../../../../Compiler/Flat/proofs/few_names.bend as N
import ../../../../Compiler/Flat/proofs/few_emit.bend as E
import ../../../../Compiler/Flat/proofs/few_select.bend as S
import ../../../../Compiler/Flat/proofs/few_flat.bend as F
import ../../../../Compiler/Flat/proofs/few_code.bend as C
import ../../../../Compiler/Flat/proofs/few_defs.bend as D
import ../../../../Compiler/Flat/proofs/few_naive.bend as R
import ../../../../Compiler/Flat/proofs/few_terms.bend as T
import ../../../../Compiler/Flat/proofs/few_sums.bend as M
import ../../../../Compiler/Flat/proofs/whole_plain.bend as Who
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Gn
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/label_laws.bend as Ll
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../Link/proofs/nums.bend as Nu
import ./status.bend as St
import ../../../shared/proofs/walk_homes.bend as We
import ./rt_labs.bend as Rl
import ./rt_top_ok.bend as Rto

# Labels count via Nu.others.le.names
# -----------------------------------

def Labels.len(ls: Lb.Labels) -> Nat:
  Ll.Len(Lb.Labels.others(ls))

def Labels.fit.at(ls: Lb.Labels, lim: U32) -> Bool:
  Nat.is_lt(Labels.len(ls), U32.to_nat(lim))

def labels.fit.of.lim(+ls: Lb.Labels, +lim1: U32, +lim: U32,
  einc: {U32.inc(lim1) == lim : U32},
  +hlt: {U32.is_lt(lim1, 8388608) == True{} : Bool},
  h: {Labels.fit.at(ls, lim) == True{} : Bool}) ->
  {Lk.Labels.fit(ls) == True{} : Bool}:
  +h1 : {Nat.is_le(1n+Labels.len(ls), U32.to_nat(lim)) == True{} : Bool} =
    K.lt.le(Labels.len(ls), U32.to_nat(lim), h)
  +h2 : {Nat.is_le(Labels.len(ls), U32.to_nat(lim1)) == True{} : Bool} =
    (%Ta.inc.to(lim1, 8388608, hlt) : {Nat.is_le(1n+Labels.len(ls), _) == True{} : Bool};
     %Equal.sym(U32, U32.inc(lim1), lim, einc) : {Nat.is_le(1n+Labels.len(ls), U32.to_nat(_)) == True{} : Bool}; h1)
  Nu.labels.fit.of(ls, Nm1.fits.le(23n, Labels.len(ls), U32.to_nat(lim1), h2, Nu.lt23.fits(lim1, hlt)))

def labels.fit.eq(+ls: Lb.Labels, +lim: U32, elim: {lim == 8388608 : U32}, h: {Labels.fit.at(ls, lim) == True{} : Bool}) ->
  {Lk.Labels.fit(ls) == True{} : Bool}:
  labels.fit.of.lim(ls, 8388607, lim,
    (%Equal.sym(U32, lim, 8388608, elim) : {U32.inc(8388607) == _ : U32}; {==}), {==}, h)

# Words and Bodies only naming labels in xs
# -----------------------------------------

def W32.only(w: Cd.Word32, +xs: N.Keys()) -> Data:
  match w:
    case Cd.Word32.label{+k}:
      N.In(xs, k)
    case Cd.Word32.high{+k, _}:
      N.In(xs, k)
    case _:
      Unit

def Ws.only(ws: List<&2, Cd.Word32>, +xs: N.Keys()) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{w, rest}:
      K.P2(W32.only(w, xs), Ws.only(rest, xs))

def Body.only(b: Cd.Body, +xs: N.Keys()) -> Data:
  match b:
    case Cd.Body{_, _, _, ws}:
      Ws.only(ws, xs)

def Bodies.only(bs: List<&2, Cd.Body>, +xs: N.Keys()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Body.only(b, xs), Bodies.only(rest, xs))

# Monotonicity and append for Bodies.only
# ---------------------------------------

def sub.in(xs: N.Keys(), +ys: N.Keys(), +k: N.Key(), hsub: N.Sub(xs, ys), hin: N.In(xs, k)) -> N.In(ys, k):
  match xs hsub hin:
    case Nil{} _ e:
      K.ff(N.In(ys, k), e)
    case Con{+x, +rest} Tuple{hx, hr} h0:
      Boo.or.case(Sd.Name.is_eq(x, k), N.has(rest, k), N.In(ys, k), h0,
        hl => (%Np.name.eq(x, k, hl) : N.In(ys, _); hx),
        h2 => sub.in(rest, ys, k, hr, h2))

def sub.app.l(xs: N.Keys(), +ys: N.Keys()) -> N.Sub(xs, List.append(&2, N.Key(), xs, ys)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (N.in.first(x, List.append(&2, N.Key(), rest, ys)),
       N.sub.more(rest, x, List.append(&2, N.Key(), rest, ys), sub.app.l(rest, ys)))

def sub.app.r(xs: N.Keys(), +ys: N.Keys()) -> N.Sub(ys, List.append(&2, N.Key(), xs, ys)):
  match xs:
    case Nil{}:
      N.sub.refl(ys)
    case Con{+x, +rest}:
      N.sub.more(ys, x, List.append(&2, N.Key(), rest, ys), sub.app.r(rest, ys))

def w32.only.mono(w: Cd.Word32, +xs: N.Keys(), +ys: N.Keys(), +sub: N.Sub(xs, ys), h: W32.only(w, xs)) -> W32.only(w, ys):
  match w h:
    case Cd.Word32.label{+k} hk:
      sub.in(xs, ys, k, sub, hk)
    case Cd.Word32.high{+k, _} hk:
      sub.in(xs, ys, k, sub, hk)
    case Cd.Word32.k{_} _:
      Unit{}
    case Cd.Word32.fn{_} _:
      Unit{}

def ws.only.mono(ws: List<&2, Cd.Word32>, +xs: N.Keys(), +ys: N.Keys(), +sub: N.Sub(xs, ys), h: Ws.only(ws, xs)) -> Ws.only(ws, ys):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{hw, hr}:
      (w32.only.mono(w, xs, ys, sub, hw), ws.only.mono(rest, xs, ys, sub, hr))

def body.only.mono(b: Cd.Body, +xs: N.Keys(), +ys: N.Keys(), +sub: N.Sub(xs, ys), h: Body.only(b, xs)) -> Body.only(b, ys):
  match b h:
    case Cd.Body{_, _, _, +ws} hw:
      ws.only.mono(ws, xs, ys, sub, hw)

def bodies.only.mono(bs: List<&2, Cd.Body>, +xs: N.Keys(), +ys: N.Keys(), +sub: N.Sub(xs, ys), h: Bodies.only(bs, xs)) -> Bodies.only(bs, ys):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} Tuple{hb, hr}:
      (body.only.mono(b, xs, ys, sub, hb), bodies.only.mono(rest, xs, ys, sub, hr))

def bodies.only.app(bs1: List<&2, Cd.Body>, +bs2: List<&2, Cd.Body>, +xs: N.Keys(),
  h1: Bodies.only(bs1, xs), h2: Bodies.only(bs2, xs)) ->
  Bodies.only(List.append(&2, Cd.Body, bs1, bs2), xs):
  match bs1 h1:
    case Nil{} _:
      h2
    case Con{+b, +rest} Tuple{hb, hr}:
      (hb, bodies.only.app(rest, bs2, xs, hr, h2))

def len.app(xs: N.Keys(), +ys: N.Keys()) ->
  {M.Len(List.append(&2, N.Key(), xs, ys)) == Nat.add(M.Len(xs), M.Len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, M.Len(List.append(&2, N.Key(), rest, ys)), Nat.add(M.Len(rest), M.Len(ys)), len.app(rest, ys))

# Raw label-occurrence count and extracted name list (for boot, turn, runtime)
# ----------------------------------------------------------------------------

def W32.labs(w: Cd.Word32) -> Nat:
  match w:
    case Cd.Word32.label{_}:
      1n
    case Cd.Word32.high{_, _}:
      1n
    case _:
      0n

def Ws.labs(ws: List<&2, Cd.Word32>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{w, rest}:
      Nat.add(W32.labs(w), Ws.labs(rest))

def Bodies.labs(bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Nat.add(Ws.labs(ws), Bodies.labs(rest))

def Ws.names(ws: List<&2, Cd.Word32>, r: N.Keys()) -> N.Keys():
  match ws:
    case Nil{}:
      r
    case Con{Cd.Word32.label{k}, rest}:
      Con{k, Ws.names(rest, r)}
    case Con{Cd.Word32.high{k, _}, rest}:
      Con{k, Ws.names(rest, r)}
    case Con{_, rest}:
      Ws.names(rest, r)

def Bodies.names(bs: List<&2, Cd.Body>, r: N.Keys()) -> N.Keys():
  match bs:
    case Nil{}:
      r
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Ws.names(ws, Bodies.names(rest, r))

def ws.names.len(ws: List<&2, Cd.Word32>, +r: N.Keys()) ->
  {M.Len(Ws.names(ws, r)) == Nat.add(Ws.labs(ws), M.Len(r)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.label{_}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, M.Len(Ws.names(rest, r)), Nat.add(Ws.labs(rest), M.Len(r)), ws.names.len(rest, r))
    case Con{Cd.Word32.high{_, _}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, M.Len(Ws.names(rest, r)), Nat.add(Ws.labs(rest), M.Len(r)), ws.names.len(rest, r))
    case Con{Cd.Word32.k{_}, +rest}:
      ws.names.len(rest, r)
    case Con{Cd.Word32.fn{_}, +rest}:
      ws.names.len(rest, r)

def bodies.names.len(bs: List<&2, Cd.Body>, +r: N.Keys()) ->
  {M.Len(Bodies.names(bs, r)) == Nat.add(Bodies.labs(bs), M.Len(r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.trans(Nat,
        M.Len(Ws.names(ws, Bodies.names(rest, r))),
        Nat.add(Ws.labs(ws), M.Len(Bodies.names(rest, r))),
        Nat.add(Nat.add(Ws.labs(ws), Bodies.labs(rest)), M.Len(r)),
        ws.names.len(ws, Bodies.names(rest, r)),
        Equal.trans(Nat,
          Nat.add(Ws.labs(ws), M.Len(Bodies.names(rest, r))),
          Nat.add(Ws.labs(ws), Nat.add(Bodies.labs(rest), M.Len(r))),
          Nat.add(Nat.add(Ws.labs(ws), Bodies.labs(rest)), M.Len(r)),
          Equal.cong(Nat, Nat, n => Nat.add(Ws.labs(ws), n), M.Len(Bodies.names(rest, r)), Nat.add(Bodies.labs(rest), M.Len(r)), bodies.names.len(rest, r)),
          Equal.sym(Nat, Nat.add(Nat.add(Ws.labs(ws), Bodies.labs(rest)), M.Len(r)), Nat.add(Ws.labs(ws), Nat.add(Bodies.labs(rest), M.Len(r))),
            K.add.assoc(Ws.labs(ws), Bodies.labs(rest), M.Len(r)))))

def ws.names.sub(ws: List<&2, Cd.Word32>, +r: N.Keys()) -> N.Sub(r, Ws.names(ws, r)):
  match ws:
    case Nil{}:
      N.sub.refl(r)
    case Con{Cd.Word32.label{+j}, +rest}:
      N.sub.more(r, j, Ws.names(rest, r), ws.names.sub(rest, r))
    case Con{Cd.Word32.high{+j, _}, +rest}:
      N.sub.more(r, j, Ws.names(rest, r), ws.names.sub(rest, r))
    case Con{Cd.Word32.k{_}, +rest}:
      ws.names.sub(rest, r)
    case Con{Cd.Word32.fn{_}, +rest}:
      ws.names.sub(rest, r)

def ws.names.only(ws: List<&2, Cd.Word32>, +r: N.Keys()) -> Ws.only(ws, Ws.names(ws, r)):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Cd.Word32.label{+k}, +rest}:
      (N.in.first(k, Ws.names(rest, r)),
       ws.only.mono(rest, Ws.names(rest, r), Con{k, Ws.names(rest, r)}, N.sub.more(Ws.names(rest, r), k, Ws.names(rest, r), N.sub.refl(Ws.names(rest, r))), ws.names.only(rest, r)))
    case Con{Cd.Word32.high{+k, _}, +rest}:
      (N.in.first(k, Ws.names(rest, r)),
       ws.only.mono(rest, Ws.names(rest, r), Con{k, Ws.names(rest, r)}, N.sub.more(Ws.names(rest, r), k, Ws.names(rest, r), N.sub.refl(Ws.names(rest, r))), ws.names.only(rest, r)))
    case Con{Cd.Word32.k{_}, +rest}:
      (Unit{}, ws.names.only(rest, r))
    case Con{Cd.Word32.fn{_}, +rest}:
      (Unit{}, ws.names.only(rest, r))

def bodies.names.only(bs: List<&2, Cd.Body>, +r: N.Keys()) -> Bodies.only(bs, Bodies.names(bs, r)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      (ws.names.only(ws, Bodies.names(rest, r)),
       bodies.only.mono(rest, Bodies.names(rest, r), Ws.names(ws, Bodies.names(rest, r)),
         ws.names.sub(ws, Bodies.names(rest, r)), bodies.names.only(rest, r)))

def zero.nil(xs: N.Keys(), h: {M.Len(xs) == 0n : Nat}) -> {xs == Nil{} : N.Keys()}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} e:
      K.ff({Con{x, rest} == Nil{} : N.Keys()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 1n+M.Len(rest), 0n, e))

def bodies.labs.zero.only(+bs: List<&2, Cd.Body>, hz: {Bodies.labs(bs) == 0n : Nat}) -> Bodies.only(bs, Nil{}):
  +el : {M.Len(Bodies.names(bs, Nil{})) == 0n : Nat} =
    Equal.trans(Nat, M.Len(Bodies.names(bs, Nil{})), Nat.add(Bodies.labs(bs), 0n), 0n,
      bodies.names.len(bs, Nil{}),
      (%Equal.sym(Nat, Bodies.labs(bs), 0n, hz) : {Nat.add(_, 0n) == 0n : Nat}; {==}))
  %zero.nil(Bodies.names(bs, Nil{}), el) : Bodies.only(bs, _)
  bodies.names.only(bs, Nil{})

# Bridge Bodies.only -> Nu.Ops.in -> Labels.len <= M.Len(xs)
# ----------------------------------------------------------

def has.eq(xs: N.Keys(), +k: N.Key()) -> {N.has(xs, k) == Nu.Name.has(xs, k) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Bool, Bool, b => Bool.or(Sd.Name.is_eq(x, k), b), N.has(rest, k), Nu.Name.has(rest, k), has.eq(rest, k))

def in.to.has(+xs: N.Keys(), +k: N.Key(), h: N.In(xs, k)) -> {Nu.Name.has(xs, k) == True{} : Bool}:
  %has.eq(xs, k) : {_ == True{} : Bool}
  h

def ws.only.ops(ws: List<&2, Cd.Word32>, +r: Lc.Ops(), +xs: N.Keys(),
  h: Ws.only(ws, xs), hr: Nu.Ops.in(r, xs)) -> Nu.Ops.in(Nu.Words.ops(ws, r), xs):
  match ws h:
    case Nil{} _:
      hr
    case Con{Cd.Word32.label{+k}, +rest} Tuple{hk, hrest}:
      ws.only.ops(rest, Con{Lc.Op.more{k}, r}, xs, hrest, (in.to.has(xs, k, hk), hr))
    case Con{Cd.Word32.high{+k, _}, +rest} Tuple{hk, hrest}:
      ws.only.ops(rest, Con{Lc.Op.more{k}, r}, xs, hrest, (in.to.has(xs, k, hk), hr))
    case Con{Cd.Word32.k{_}, +rest} Tuple{_, hrest}:
      ws.only.ops(rest, r, xs, hrest, hr)
    case Con{Cd.Word32.fn{_}, +rest} Tuple{_, hrest}:
      ws.only.ops(rest, r, xs, hrest, hr)

def bodies.only.ops(bs: List<&2, Cd.Body>, +r: Lc.Ops(), +xs: N.Keys(),
  h: Bodies.only(bs, xs), hr: Nu.Ops.in(r, xs)) -> Nu.Ops.in(Nu.Bodies.ops(bs, r), xs):
  match bs h:
    case Nil{} _:
      hr
    case Con{Cd.Body{_, _, _, +ws}, +rest} Tuple{hw, hrest}:
      bodies.only.ops(rest, Nu.Words.ops(ws, r), xs, hrest, ws.only.ops(ws, r, xs, hw, hr))

def bodies.only.len(+bs: List<&2, Cd.Body>, +xs: N.Keys(), h: Bodies.only(bs, xs)) ->
  {Nat.is_le(Labels.len(Lk.Labels.of(bs, Lb.Labels.none())), M.Len(xs)) == True{} : Bool}:
  %Equal.sym(Lb.Labels, Lk.Labels.of(bs, Lb.Labels.none()), Lc.Run(Nu.Bodies.ops(bs, Nil{})), Nu.labels.of.run(bs, Nil{})) :
    {Nat.is_le(Labels.len(_), M.Len(xs)) == True{} : Bool}
  Nu.others.le.names(Nu.Bodies.ops(bs, Nil{}), xs, bodies.only.ops(bs, Nil{}, xs, h, Unit{}))

# SPIR-V Code & Select preserve label membership (via S.code + Rto.fun.body.all)
# ------------------------------------------------------------------------------

def ws.all.to_only(ws: List<&2, Cd.Word32>, -xs: N.Keys(), h: Rto.AllWs(ws, _ => Unit, k => N.In(xs, k))) -> Ws.only(ws, xs):
  match ws h:
    case Nil{} _: Unit{}
    case Con{Cd.Word32.k{_}, +rest} Tuple{_, hr}: (Unit{}, ws.all.to_only(rest, xs, hr))
    case Con{Cd.Word32.fn{_}, +rest} Tuple{_, hr}: (Unit{}, ws.all.to_only(rest, xs, hr))
    case Con{Cd.Word32.label{_}, +rest} Tuple{hk, hr}: (hk, ws.all.to_only(rest, xs, hr))
    case Con{Cd.Word32.high{_, _}, +rest} Tuple{hk, hr}: (hk, ws.all.to_only(rest, xs, hr))

def body.all.to_only(b: Cd.Body, -xs: N.Keys(), h: Rto.AllBody(b, _ => Unit, k => N.In(xs, k))) -> Body.only(b, xs):
  match b h:
    case Cd.Body{_, _, _, +ws} hws:
      ws.all.to_only(ws, xs, hws)

def e.cell.to_all(t: Nt.Cell, -xs: N.Keys(), h: E.Cell.only(t, xs)) -> Rto.AllCell(t, k => N.In(xs, k)):
  match t h:
    case Nt.Cell.ctor{_, _} hk: hk
    case Nt.Cell.pair{_} _: Unit{}
    case Nt.Cell.con{} _: Unit{}
    case Nt.Cell.fun{} _: Unit{}
    case Nt.Cell.exp{} _: Unit{}
    case Nt.Cell.frame{} _: Unit{}

def e.wd.to_all(w: Nt.Wd, -xs: N.Keys(), h: E.Wd.only(w, xs)) -> Rto.AllWd(w, _ => Unit, k => N.In(xs, k)):
  match w h:
    case Nt.Wd.ptr{+t, _, _, _} ht: e.cell.to_all(t, xs, ht)
    case Nt.Wd.ctor{_} hk: hk
    case Nt.Wd.odd{_} hk: hk
    case Nt.Wd.lab{_} hk: hk
    case Nt.Wd.rfl{} _: Unit{}
    case Nt.Wd.opq{} _: Unit{}
    case Nt.Wd.nil{} _: Unit{}
    case Nt.Wd.nat{_} _: Unit{}
    case Nt.Wd.word{_, _} _: Unit{}
    case Nt.Wd.u32{_} _: Unit{}
    case Nt.Wd.fun{_} _: Unit{}
    case Nt.Wd.exp{_} _: Unit{}
    case Nt.Wd.none{} _: Unit{}
    case Nt.Wd.hdr{_, _} _: Unit{}
    case Nt.Wd.fwd{_} _: Unit{}
    case Nt.Wd.adr{_} _: Unit{}
    case Nt.Wd.num{_} _: Unit{}
    case Nt.Wd.slot{_, _} _: Unit{}
    case Nt.Wd.arr{_, _, _, _} _: Unit{}
    case Nt.Wd.flat{_, _} _: Unit{}
    case Nt.Wd.raw{_} _: Unit{}

def e.test.to_all(o: Nt.Test, -xs: N.Keys(), h: E.Test.only(o, xs)) -> Rto.AllTest(o, k => N.In(xs, k)):
  match o h:
    case Nt.Test.ctor{_} hk: hk
    case Nt.Test.exact{_, _} hk: hk
    case Nt.Test.lab{_} hk: hk
    case Nt.Test.count{_, _} _: Unit{}
    case Nt.Test.eq{} _: Unit{}
    case Nt.Test.lt{} _: Unit{}
    case Nt.Test.is_ctor{} _: Unit{}
    case Nt.Test.is_pair{} _: Unit{}
    case Nt.Test.pair{_} _: Unit{}
    case Nt.Test.live{} _: Unit{}
    case Nt.Test.fun{} _: Unit{}
    case Nt.Test.exp{} _: Unit{}
    case Nt.Test.is_lab{} _: Unit{}
    case Nt.Test.same{} _: Unit{}
    case Nt.Test.rfl{} _: Unit{}
    case Nt.Test.nil{} _: Unit{}
    case Nt.Test.con{} _: Unit{}
    case Nt.Test.none{} _: Unit{}
    case Nt.Test.small{} _: Unit{}
    case Nt.Test.bits{} _: Unit{}
    case Nt.Test.num{_} _: Unit{}
    case Nt.Test.rel{_} _: Unit{}
    case Nt.Test.ptr{} _: Unit{}
    case Nt.Test.data{} _: Unit{}
    case Nt.Test.fwd{} _: Unit{}
    case Nt.Test.arr{} _: Unit{}
    case Nt.Test.unique{} _: Unit{}

def e.op.to_all(op: Nt.Op, -x: Nt.Exp, -y: Nt.Exp, -xs: N.Keys(), h: E.Exp.only(Nt.Exp.op{op, x, y}, xs),
  fx: E.Exp.only(x, xs) -> Rto.AllExp(x, _ => Unit, k => N.In(xs, k)),
  fy: E.Exp.only(y, xs) -> Rto.AllExp(y, _ => Unit, k => N.In(xs, k))) ->
  K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))):
  match op h:
    case Nt.Op.left{} Tuple{hx, hy}: (fx(hx), fy(hy))
    case Nt.Op.right{} Tuple{hx, hy}: (fx(hx), fy(hy))
    case Nt.Op.count{} Tuple{hx, hy}: (fx(hx), fy(hy))
    case Nt.Op.q1{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.succ{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.cons{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.snoc{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.to_u32{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.label{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.build{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.odd{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.data{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.move{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.adr{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.fwd{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.size{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.plus{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.minus{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.at{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.span{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.add{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.sub{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.half{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.words{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.slot{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.from{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.arr{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.num{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.mul{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.u32_of_num{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.share{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.keep{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.own{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.fresh{} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Op.prim{_} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)

def e.exp.to_all(e: Nt.Exp, -xs: N.Keys(), h: E.Exp.only(e, xs)) -> Rto.AllExp(e, _ => Unit, k => N.In(xs, k)):
  match e h:
    case Nt.Exp.loc{_} _: Unit{}
    case Nt.Exp.imm{+w} hw: e.wd.to_all(w, xs, hw)
    case Nt.Exp.reg{_} _: Unit{}
    case Nt.Exp.load{+x, _} hx: e.exp.to_all(x, xs, hx)
    case Nt.Exp.field{_, +x, _} Tuple{_, hx}: e.exp.to_all(x, xs, hx)
    case Nt.Exp.byte{+x, +y} h0: K.ff(K.P2(Rto.AllExp(x, _ => Unit, k => N.In(xs, k)), Rto.AllExp(y, _ => Unit, k => N.In(xs, k))), h0)
    case Nt.Exp.op{+op, +x, +y} h0:
      e.op.to_all(op, x, y, xs, h0, hx => e.exp.to_all(x, xs, hx), hy => e.exp.to_all(y, xs, hy))
    case Nt.Exp.if{+o, +x, +y, +a, +b} Tuple{ho, Tuple{hx, Tuple{hy, Tuple{ha, hb}}}}:
      (e.test.to_all(o, xs, ho), (e.exp.to_all(x, xs, hx), (e.exp.to_all(y, xs, hy), (e.exp.to_all(a, xs, ha), e.exp.to_all(b, xs, hb)))))
def e.exps.to_all(es: List<&2, Nt.Exp>, -xs: N.Keys(), h: E.Exps.only(es, xs)) -> Rto.AllExps(es, _ => Unit, k => N.In(xs, k)):
  match es h:
    case Nil{} _: Unit{}
    case Con{+e, +rest} Tuple{he, hr}: (e.exp.to_all(e, xs, he), e.exps.to_all(rest, xs, hr))

def e.ins.to_all(c: Nt.Ins, -xs: N.Keys(), h: E.Ins.only(c, xs)) -> Rto.AllIns(c, _ => Unit, k => N.In(xs, k)):
  match c h:
    case Nt.Ins.let{+e, +d} Tuple{he, hd}: (e.exp.to_all(e, xs, he), e.ins.to_all(d, xs, hd))
    case Nt.Ins.if{+o, +x, +y, +a, +b} Tuple{ho, Tuple{hx, Tuple{hy, Tuple{ha, hb}}}}:
      (e.test.to_all(o, xs, ho), (e.exp.to_all(x, xs, hx), (e.exp.to_all(y, xs, hy), (e.ins.to_all(a, xs, ha), e.ins.to_all(b, xs, hb)))))
    case Nt.Ins.cell{+t, +es, +d} Tuple{ht, Tuple{hes, hd}}: (e.cell.to_all(t, xs, ht), (e.exps.to_all(es, xs, hes), e.ins.to_all(d, xs, hd)))
    case Nt.Ins.call{_, +es, +d} Tuple{hes, hd}: (Unit{}, (e.exps.to_all(es, xs, hes), e.ins.to_all(d, xs, hd)))
    case Nt.Ins.fix{+o, +x, +y, +a, _, +es, +d} Tuple{ho, Tuple{hx, Tuple{hy, Tuple{ha, Tuple{hes, hd}}}}}:
      (e.test.to_all(o, xs, ho), (e.exp.to_all(x, xs, hx), (e.exp.to_all(y, xs, hy), (e.exp.to_all(a, xs, ha), (Unit{}, (e.exps.to_all(es, xs, hes), e.ins.to_all(d, xs, hd)))))))
    case Nt.Ins.jump{_, +es} Tuple{_, hes}: (Unit{}, e.exps.to_all(es, xs, hes))
    case Nt.Ins.goto{+e, +es} Tuple{he, hes}: (e.exp.to_all(e, xs, he), e.exps.to_all(es, xs, hes))
    case Nt.Ins.ret{+e} he: e.exp.to_all(e, xs, he)
    case Nt.Ins.trap{} _: Unit{}
    case Nt.Ins.store{+a, _, +e, +d} h0: K.ff(Rto.AllIns(Nt.Ins.store{a, 0n, e, d}, _ => Unit, k => N.In(xs, k)), h0)
    case Nt.Ins.set{_, +e, +d} h0: K.ff(Rto.AllIns(Nt.Ins.set{0n, e, d}, _ => Unit, k => N.In(xs, k)), h0)
    case Nt.Ins.put{+a, +x, +e, +d} h0: K.ff(Rto.AllIns(Nt.Ins.put{a, x, e, d}, _ => Unit, k => N.In(xs, k)), h0)
    case Nt.Ins.grow{+e, +d} h0: K.ff(Rto.AllIns(Nt.Ins.grow{e, d}, _ => Unit, k => N.In(xs, k)), h0)
    case Nt.Ins.flat_grow{+e, +d} h0: K.ff(Rto.AllIns(Nt.Ins.flat_grow{e, d}, _ => Unit, k => N.In(xs, k)), h0)
    case Nt.Ins.flat_set{+a, +e, +d} h0: K.ff(Rto.AllIns(Nt.Ins.flat_set{a, e, d}, _ => Unit, k => N.In(xs, k)), h0)
    case Nt.Ins.flat_get{+e, +d} h0: K.ff(Rto.AllIns(Nt.Ins.flat_get{e, d}, _ => Unit, k => N.In(xs, k)), h0)

def fun.body.only.of(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, -xs: N.Keys(), hc: Rto.AllIns(c, _ => Unit, k => N.In(xs, k))) ->
  Body.only(Cd.Fun.body(Nt.Fun{f, n, c}), xs):
  body.all.to_only(Cd.Fun.body(Nt.Fun{f, n, c}), xs, Rto.fun.body.all(Nt.Fun{f, n, c}, _ => Unit, k => N.In(xs, k), hc))

def sp.fun.of(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, -xs: N.Keys(), h: E.Ins.only(c, xs)) ->
  Body.only(Cd.Fun.body(Sl.Fun.of(m, f, n, c)), xs):
  match m:
    case 0n:
      fun.body.only.of(f, n, c, xs, e.ins.to_all(c, xs, h))
    case 1n+(+p):
      +ls = {[Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}] : List<&2, Nt.Exp>}
      +hlocs = e.exps.to_all(Sl.Exp.locs(n, 0n, ls), xs, S.locs(n, 0n, ls, xs, (Unit{}, (Unit{}, Unit{}))))
      fun.body.only.of(f, n,
        Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+p}}},
          Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, ls)}, c},
        xs, (Unit{}, (Unit{}, ((Unit{}, Unit{}), ((Unit{}, hlocs), e.ins.to_all(c, xs, h))))))

def sp.gen.fun(g: Sl.Gen, +f: Nt.Fn, +n: Nat, -xs: N.Keys(), h: S.Gen.only(g, xs)) ->
  Body.only(Cd.Fun.body(Sl.Gen.fun(g, f, n)), xs):
  match g h:
    case Sl.Gen{+c, +m} hc:
      sp.fun.of(m, f, n, c, xs, hc)

def sp.block(+f: Nt.Fn, w: Fl.Way, +n: Nat, +c: Fl.Code, -xs: N.Keys(), h: S.Code.only(c, xs)) ->
  Body.only(Cd.Fun.body(Sl.Block.fun(Fl.Block{f, w, n, c})), xs):
  match w:
    case Fl.Way.run{}:
      +es = Sl.Exp.locs(n, 0n, Nil{})
      sp.gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n), f, 1n+n, xs, S.code(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n, xs, S.env.of(es, xs, S.locs(n, 0n, Nil{}, xs, Unit{})), Unit{}, h))
    case Fl.Way.fun{+d}:
      +es = Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)
      +m = Sl.Fun.words(d)
      sp.gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m), f, m, xs, S.code(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m, xs, S.env.of(es, xs, S.held(n, Nt.Exp.loc{1n}, 0n, 1n, xs, Unit{})), Unit{}, h))
    case Fl.Way.exp{}:
      +es = Sl.Exp.loads(n, 0n, 1n)
      sp.gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n), f, 2n, xs, S.code(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n, xs, S.env.of(es, xs, S.loads(n, 0n, 1n, xs)), Unit{}, h))
    case Fl.Way.frame{}:
      +es = Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)
      +k = {Nt.Exp.load{Nt.Exp.loc{1n}, 1n} : Nt.Exp}
      sp.gen.fun(Sl.Code.gen(c, Sl.Env.of(es), k, 2n), f, 2n, xs, S.code(c, Sl.Env.of(es), k, 2n, xs, S.env.of(es, xs, S.held(n, Nt.Exp.loc{0n}, 1n, 2n, xs, Unit{})), Unit{}, h))

def sp.blocks(bs: List<&2, Fl.Block>, -xs: N.Keys(), h: S.Blocks.only(bs, xs)) ->
  Bodies.only(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{}), xs):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest} Tuple{h1, hr}:
      (sp.block(f, w, n, c, xs, h1), sp.blocks(rest, xs, hr))

# Plain sides of a def: label keys and bounds
# -------------------------------------------

def Quans() -> N.Keys():
  [Cd0.Name.quan(True{}), Cd0.Name.quan(False{})]

def Names(+v: Bk.Term) -> N.Keys():
  Con{Cd0.Name.quan(True{}), Con{Cd0.Name.quan(False{}), M.Term.names(v, Nil{})}}

def names.quans(+v: Bk.Term) -> S.Quans(Names(v)):
  Tuple{{==}, {==}}

def names.only(+v: Bk.Term) -> T.Term.only(v, Names(v)):
  +xs = M.Term.names(v, Nil{})
  +q1 = Cd0.Name.quan(True{})
  +q2 = Cd0.Name.quan(False{})
  K.p2.fst(T.Term.only(v, Names(v)), N.Sub(Nil{}, Names(v)), M.only(v, Nil{}, Names(v), N.sub.more(xs, q1, Con{q2, xs}, N.sub.more(xs, q2, xs, N.sub.refl(xs)))))

def out.code(o: Nv.Out, -ds: List<&2, Nv.Pend>, -xs: N.Keys(), -cap: Nat, h: R.Res(o, ds, xs, cap)) -> R.Good(Nv.Out.code(o), xs, Nat.add(R.Wait(ds), cap)):
  match o:
    case Nv.Out{_, _, _, _, _}:
      (i, _) = h
      i

def Body(+sg: Nm.Trie<Nv.Sig>, +k: N.Key(), +v: Bk.Term, +ds: List<&2, Nv.Pend>) -> Cd0.Code:
  Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds))

def body.only(+sg: Nm.Trie<Nv.Sig>, +k: N.Key(), +v: Bk.Term, +ds: List<&2, Nv.Pend>) -> F.Code.only(Body(sg, k, v, ds), Names(v)):
  +c = Body(sg, k, v, ds)
  +f = F.Code.funs(c)
  +b = out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds), ds, Names(v), T.Cap(v), T.term(sg, v, Nil{}, Some{k}, None{}, ds, Names(v), names.quans(v), names.only(v)))
  K.p2.fst(F.Code.only(c, Names(v)), {Nat.is_le(1n+Nat.add(f, f), Nat.add(R.Wait(ds), T.Cap(v))) == True{} : Bool}, b)

def code.only.with(fd: Bool, +c: Cd0.Code, +xs: N.Keys(), h: F.Code.only(c, xs)) -> F.Code.only(Who.Code.with(fd, c), xs):
  match fd:
    case True{}:
      Who.code.only.whole(c, xs, h)
    case False{}:
      h

def def.code.with(fd: Bool, +sg: Nm.Trie<Nv.Sig>, +d: Bk.Def) ->
  {Bd.Def.code(fd, sg, d) == Who.Def.with(fd, Nv.Def.code(sg, d)) : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def Side.keys.of(takes: Bool, s: Nt.Side, +v: Bk.Term) -> N.Keys():
  match takes s:
    case True{} Nt.Side.call{}:
      Quans()
    case True{} Nt.Side.value{}:
      Quans()
    case True{} Nt.Side.tree{}:
      Names(v)
    case False{} Nt.Side.call{}:
      Names(v)
    case False{} Nt.Side.value{}:
      Quans()
    case False{} Nt.Side.tree{}:
      Nil{}

def Side.keys(s: Nt.Side, d: Bk.Def) -> N.Keys():
  match d:
    case Bk.Def{_, _, +v, _}:
      Side.keys.of(Nv.Term.is_fun(v), s, v)

def def.with.fun(fd: Bool, +k: N.Key(), +dead: Bool, +c0: Cd0.Code) ->
  {Who.Def.with(fd, Cd0.Def.fun{k, dead, Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], c0}}) ==
   Cd0.Def.fun{k, dead, Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}} : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def fun.side.only(s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +k: N.Key(), +v: Bk.Term, +g: Nat) ->
  S.Blocks.only(Pl.Side.blocks(s, ns, ds, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v))), Side.keys.of(True{}, s, v)):
  match s:
    case Nt.Side.call{}:
      +dead = Nv.Term.is_dead_fun(v)
      +c0 = Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, def.with.fun(fd, k, dead, c0)) :
        S.Blocks.only(Fa.Def.call(ns, ds, _), Quans())
      K.p2.fst(S.Blocks.only(Fa.Def.call(ns, ds, dw), Quans()), {Nat.is_le(C.Len(Fa.Def.call(ns, ds, dw)), 1n) == True{} : Bool},
        D.call(ns, ds, k, dead, w, Quans(), D.quans(ds, Quans(), ({==}, {==}))))
    case Nt.Side.value{}:
      +dead = Nv.Term.is_dead_fun(v)
      +c0 = Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, def.with.fun(fd, k, dead, c0)) :
        S.Blocks.only(Fa.Def.value(ds, _), Quans())
      D.value.only(ds, k, 0n, ds, Quans(), D.quans(ds, Quans(), ({==}, {==})))
    case Nt.Side.tree{}:
      +dead = Nv.Term.is_dead_fun(v)
      +c0 = Body(sg, k, v, [Nv.Pend.arg{False{}}])
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.fun{k, dead, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), dw, def.with.fun(fd, k, dead, c0)) :
        S.Blocks.only(Fa.Def.tree(ns, _), Names(v))
      +oc = code.only.with(fd, c0, Names(v), body.only(sg, k, v, [Nv.Pend.arg{False{}}]))
      K.p2.fst(S.Blocks.only(Fa.Def.tree(ns, dw), Names(v)), {Nat.is_le(C.Len(Fa.Def.tree(ns, dw)), Nat.add(4n, F.Code.funs(w))) == True{} : Bool},
        D.tree(ns, k, dead, w, Names(v), names.quans(v), oc))

def def.with.run(fd: Bool, +k: N.Key(), +c0: Cd0.Code) ->
  {Who.Def.with(fd, Cd0.Def.run{k, Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], c0}}) ==
   Cd0.Def.run{k, Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}} : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def run.side.only(s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +k: N.Key(), +v: Bk.Term) ->
  S.Blocks.only(Pl.Side.blocks(s, ns, ds, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v))), Side.keys.of(False{}, s, v)):
  match s:
    case Nt.Side.call{}:
      +c0 = Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, def.with.run(fd, k, c0)) :
        S.Blocks.only(Fa.Def.call(ns, ds, _), Names(v))
      +oc = code.only.with(fd, c0, Names(v), body.only(sg, k, v, Nil{}))
      K.p2.fst(S.Blocks.only(Fa.Def.call(ns, Nil{}, dw), Names(v)), {Nat.is_le(C.Len(Fa.Def.call(ns, Nil{}, dw)), 1n+F.Code.funs(w)) == True{} : Bool},
        D.run(ns, k, w, Names(v), oc))
    case Nt.Side.value{}:
      +c0 = Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, def.with.run(fd, k, c0)) :
        S.Blocks.only(Fa.Def.value(ds, _), Quans())
      D.value.only(ds, k, 0n, ds, Quans(), D.quans(ds, Quans(), ({==}, {==})))
    case Nt.Side.tree{}:
      +c0 = Body(sg, k, v, Nil{})
      +w : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Who.Code.with(fd, c0)}
      +dw : Cd0.Def = Cd0.Def.run{k, w}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), dw, def.with.run(fd, k, c0)) :
        S.Blocks.only(Fa.Def.tree(ns, _), Nil{})
      Unit{}

def any.side.only(takes: Bool, a: Maybe<&2, Nat>, +s: Nt.Side, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +k: N.Key(), +v: Bk.Term) ->
  S.Blocks.only(Pl.Side.blocks(s, ns, ds, Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v))), Side.keys.of(takes, s, v)):
  match takes a:
    case True{} Some{1n++m}:
      fun.side.only(s, fd, sg, ns, ds, k, v, Nat.min(1n+m, Nv.Sig.limit()))
    case True{} Some{0n}:
      fun.side.only(s, fd, sg, ns, ds, k, v, 1n)
    case True{} None{}:
      fun.side.only(s, fd, sg, ns, ds, k, v, 1n)
    case False{} _:
      run.side.only(s, fd, sg, ns, ds, k, v)

def def.blocks.ns(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +cd: Cd0.Def) -> Nm.Trie<Fc.Info>:
  match s:
    case Nt.Side.call{}:
      Nm.Trie.set(Fc.Info, Cd0.Def.name(cd), Some{i}, ns)
    case Nt.Side.value{}:
      ns
    case Nt.Side.tree{}:
      ns

def Info.args(i: Fc.Info) -> List<&2, Bool>:
  match i:
    case Fc.Info{ds, _, _, _, _}:
      ds

def side.opt.plain(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +cd: Cd0.Def) ->
  {Bp.Opt.blocks(Bd.Side.opt(s, 0n, ns, i, cd)) == Pl.Side.blocks(s, def.blocks.ns(s, ns, i, cd), Info.args(i), cd) : List<&2, Fl.Block>}:
  match s i:
    case Nt.Side.call{} Fc.Info{_, _, _, _, _}:
      {==}
    case Nt.Side.value{} Fc.Info{_, _, _, _, _}:
      {==}
    case Nt.Side.tree{} Fc.Info{_, _, _, _, _}:
      {==}

def def.bodies.only(+sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +s: Nt.Side, d: Bk.Def) ->
  Bodies.only(Ls.Funs.bodies(Sl.Home.funs(Bp.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d)), Nil{}), Side.keys(s, d)):
  match d:
    case Bk.Def{+k, +T1, +v, +o}:
      +d0 : Bk.Def = Bk.Def{k, T1, v, o}
      +ns0 = Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d0), ifs))
      +i0 = Bd.Iface.info(Nm.Trie.get(Bd.Iface, k, ifs))
      +cd = Who.Def.with(fd, Nv.Def.code(sg, d0))
      +ns = def.blocks.ns(s, ns0, i0, cd)
      +ds0 = Info.args(i0)
      +bs = Pl.Side.blocks(s, ns, ds0, cd)
      +eb : {Bp.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d0) == bs : List<&2, Fl.Block>} =
        Equal.trans(List<&2, Fl.Block>,
          Bp.Opt.blocks(Bd.Side.opt(s, 0n, ns0, i0, Bd.Def.code(fd, sg, d0))),
          Bp.Opt.blocks(Bd.Side.opt(s, 0n, ns0, i0, cd)),
          bs,
          Equal.cong(Cd0.Def, List<&2, Fl.Block>, c => Bp.Opt.blocks(Bd.Side.opt(s, 0n, ns0, i0, c)),
            Bd.Def.code(fd, sg, d0), cd, def.code.with(fd, sg, d0)),
          side.opt.plain(s, ns0, i0, cd))
      %Equal.sym(List<&2, Fl.Block>, Bp.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d0), bs, eb) :
        Bodies.only(Ls.Funs.bodies(Sl.Home.funs(_), Nil{}), Side.keys(s, d0))
      %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), Pe.side(s, ns, ds0, cd)) :
        Bodies.only(Ls.Funs.bodies(_, Nil{}), Side.keys(s, d0))
      sp.blocks(bs, Side.keys(s, d0), any.side.only(Nv.Term.is_fun(v), Nv.Term.arity(v), s, fd, sg, ns, ds0, k, v))

# Sum of label budgets across distinct homes <= Form.size.defs(ds) / 4
# --------------------------------------------------------------------

def Maybe.budget(s: Nt.Side, m: Maybe<&2, Bk.Def>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{d}:
      M.Len(Side.keys(s, d))

def Home.budget(h: Nt.Home, t: Nm.Trie<Bk.Def>) -> Nat:
  match h:
    case Nt.Home.rt{}:
      0n
    case Nt.Home.def{s, k}:
      Maybe.budget(s, Nm.Trie.get(Bk.Def, k, t))

def Homes.budget(hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>) -> Nat:
  match hs:
    case Nil{}:
      0n
    case Con{h, rest}:
      Nat.add(Home.budget(h, t), Homes.budget(rest, t))

def Three.budget(+d: Bk.Def) -> Nat:
  Nat.add(M.Len(Side.keys(Nt.Side.call{}, d)),
    Nat.add(M.Len(Side.keys(Nt.Side.value{}, d)), M.Len(Side.keys(Nt.Side.tree{}, d))))

def Defs.budget(ds: List<&2, Bk.Def>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{d, rest}:
      Nat.add(Three.budget(d), Defs.budget(rest))

# 4 * Three.budget(d) <= Def.size(d)
def def.three.le.of(takes: Bool, +k: N.Key(), +T1: Bk.Term, +v: Bk.Term, +o: Bool) ->
  {Nat.is_le(Nat.mul(4n, Nat.add(M.Len(Side.keys.of(takes, Nt.Side.call{}, v)),
    Nat.add(M.Len(Side.keys.of(takes, Nt.Side.value{}, v)), M.Len(Side.keys.of(takes, Nt.Side.tree{}, v))))),
    Pl.Def.nodes(Bk.Def{k, T1, v, o})) == True{} : Bool}:
  match takes:
    case True{}:
      +l = M.Len(M.Term.names(v, Nil{}))
      +s = M.Size(v)
      +n = Pl.Def.nodes(Bk.Def{k, T1, v, o})
      Li.lin([l, s, n],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.k{21n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
        Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}, Li.Ex.v{2n}, {==}, (M.room(v, Nil{}), (M.nodes(k, T1, v, o), {==})))
    case False{}:
      +l = M.Len(M.Term.names(v, Nil{}))
      +s = M.Size(v)
      +n = Pl.Def.nodes(Bk.Def{k, T1, v, o})
      Li.lin([l, s, n],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.k{21n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
        Li.Ex.mul{4n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}}}, Li.Ex.v{2n}, {==}, (M.room(v, Nil{}), (M.nodes(k, T1, v, o), {==})))

def def.three.le(d: Bk.Def) -> {Nat.is_le(Nat.mul(4n, Three.budget(d)), Pl.Def.nodes(d)) == True{} : Bool}:
  match d:
    case Bk.Def{+k, +T1, +v, +o}:
      def.three.le.of(Nv.Term.is_fun(v), k, T1, v, o)

def defs.budget.le(ds: List<&2, Bk.Def>) ->
  {Nat.is_le(Nat.mul(4n, Defs.budget(ds)), Pg.Form.size.defs(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T1, +v, +o}, +rest}:
      +d0 : Bk.Def = Bk.Def{k, T1, v, o}
      +a = Three.budget(d0)
      +b = Defs.budget(rest)
      +r = Pg.Form.size.defs(rest)
      +x = Nat.add(Pg.Form.size.name(k), Nat.add(Pg.Form.size.term(T1), Pg.Form.size.term(v)))
      Li.lin([a, b, r, x],
        [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{3n}}}},
         Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
        Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}},
        Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, {==},
        (def.three.le(d0), (defs.budget.le(rest), {==})))

# Filtering homes with key k0 out of hs
def Rem(hs: List<&2, Nt.Home>, +k0: N.Key()) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{Nt.Home.rt{}, rest}:
      Con{Nt.Home.rt{}, Rem(rest, k0)}
    case Con{Nt.Home.def{s, +k}, +rest}:
      Bool.pick(List<&2, Nt.Home>, Sd.Name.is_eq(k, k0), Rem(rest, k0), Con{Nt.Home.def{s, k}, Rem(rest, k0)})

def rem.has.if(b: Bool, +s: Nt.Side, +k: N.Key(), +rest: List<&2, Nt.Home>, +k0: N.Key(), +h: Nt.Home,
  +hn: {Bool.or(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h)) == False{} : Bool},
  ih: {Bp.Homes.has(rest, h) == False{} : Bool} -> {Bp.Homes.has(Rem(rest, k0), h) == False{} : Bool}) ->
  {Bp.Homes.has(Bool.pick(List<&2, Nt.Home>, b, Rem(rest, k0), Con{Nt.Home.def{s, k}, Rem(rest, k0)}), h) == False{} : Bool}:
  match b:
    case True{}:
      ih(We.or.false.r(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h), hn))
    case False{}:
      +h1 = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h), hn)
      +h2 = ih(We.or.false.r(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h), hn))
      %Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{s, k}, h), False{}, h1) : {Bool.or(_, Bp.Homes.has(Rem(rest, k0), h)) == False{} : Bool}
      h2

def rem.not.has(hs: List<&2, Nt.Home>, +k0: N.Key(), +h: Nt.Home,
  +hn: {Bp.Homes.has(hs, h) == False{} : Bool}) -> {Bp.Homes.has(Rem(hs, k0), h) == False{} : Bool}:
  match hs hn:
    case Nil{} _:
      {==}
    case Con{Nt.Home.rt{}, +rest} +h0:
      +h1 = We.or.false.l(Nt.Home.is_eq(Nt.Home.rt{}, h), Bp.Homes.has(rest, h), h0)
      +h2 = rem.not.has(rest, k0, h, We.or.false.r(Nt.Home.is_eq(Nt.Home.rt{}, h), Bp.Homes.has(rest, h), h0))
      %Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.rt{}, h), False{}, h1) : {Bool.or(_, Bp.Homes.has(Rem(rest, k0), h)) == False{} : Bool}
      h2
    case Con{Nt.Home.def{+s, +k}, +rest} h0:
      rem.has.if(Sd.Name.is_eq(k, k0), s, k, rest, k0, h, h0, h1 => rem.not.has(rest, k0, h, h1))

def rem.once.if(b: Bool, +s: Nt.Side, +k: N.Key(), +rest: List<&2, Nt.Home>, +k0: N.Key(),
  hn: {Bp.Homes.has(rest, Nt.Home.def{s, k}) == False{} : Bool},
  ih: {Bp.Homes.are_once(Rem(rest, k0)) == True{} : Bool}) ->
  {Bp.Homes.are_once(Bool.pick(List<&2, Nt.Home>, b, Rem(rest, k0), Con{Nt.Home.def{s, k}, Rem(rest, k0)})) == True{} : Bool}:
  match b:
    case True{}:
      ih
    case False{}:
      %Equal.sym(Bool, Bp.Homes.has(Rem(rest, k0), Nt.Home.def{s, k}), False{}, rem.not.has(rest, k0, Nt.Home.def{s, k}, hn)) :
        {Bool.and(Bool.not(_), Bp.Homes.are_once(Rem(rest, k0))) == True{} : Bool}
      ih

def rem.once(hs: List<&2, Nt.Home>, +k0: N.Key(),
  +once: {Bp.Homes.are_once(hs) == True{} : Bool}) -> {Bp.Homes.are_once(Rem(hs, k0)) == True{} : Bool}:
  match hs once:
    case Nil{} _:
      {==}
    case Con{Nt.Home.rt{}, +rest} +h0:
      +hn = K.not.t(Bp.Homes.has(rest, Nt.Home.rt{}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0))
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0)
      %Equal.sym(Bool, Bp.Homes.has(Rem(rest, k0), Nt.Home.rt{}), False{}, rem.not.has(rest, k0, Nt.Home.rt{}, hn)) :
        {Bool.and(Bool.not(_), Bp.Homes.are_once(Rem(rest, k0))) == True{} : Bool}
      rem.once(rest, k0, hr)
    case Con{Nt.Home.def{+s, +k}, +rest} +h0:
      +hn = K.not.t(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0))
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0)
      rem.once.if(Sd.Name.is_eq(k, k0), s, k, rest, k0, hn, rem.once(rest, k0, hr))

# Available budget for the 3 sides of k0
def Avail(bc: Bool, bv: Bool, bt: Bool, +d: Bk.Def) -> Nat:
  Nat.add(Bool.pick(Nat, bc, M.Len(Side.keys(Nt.Side.call{}, d)), 0n),
    Nat.add(Bool.pick(Nat, bv, M.Len(Side.keys(Nt.Side.value{}, d)), 0n),
      Bool.pick(Nat, bt, M.Len(Side.keys(Nt.Side.tree{}, d)), 0n)))

def HasOk.one(b: Bool, hs: List<&2, Nt.Home>, h: Nt.Home) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      {Bp.Homes.has(hs, h) == False{} : Bool}

def HasOk(hs: List<&2, Nt.Home>, +k0: N.Key(), bc: Bool, bv: Bool, bt: Bool) -> Data:
  K.P2(HasOk.one(bc, hs, Nt.Home.def{Nt.Side.call{}, k0}),
    K.P2(HasOk.one(bv, hs, Nt.Home.def{Nt.Side.value{}, k0}),
      HasOk.one(bt, hs, Nt.Home.def{Nt.Side.tree{}, k0})))

def has.ok.tail(b: Bool, +x: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home,
  hk: HasOk.one(b, Con{x, rest}, h)) -> HasOk.one(b, rest, h):
  match b hk:
    case True{} _:
      Unit{}
    case False{} h0:
      We.or.false.r(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h), h0)

def has.ok.drop(+x: Nt.Home, +rest: List<&2, Nt.Home>, +k0: N.Key(), +bc: Bool, +bv: Bool, +bt: Bool,
  ho: HasOk(Con{x, rest}, k0, bc, bv, bt)) -> HasOk(rest, k0, bc, bv, bt):
  (hc, (hv, ht)) = ho
  (has.ok.tail(bc, x, rest, Nt.Home.def{Nt.Side.call{}, k0}, hc),
    (has.ok.tail(bv, x, rest, Nt.Home.def{Nt.Side.value{}, k0}, hv),
      has.ok.tail(bt, x, rest, Nt.Home.def{Nt.Side.tree{}, k0}, ht)))

def split.side.go(s: Nt.Side, +k0: N.Key(), +d0: Bk.Def, +t: Nm.Trie<Bk.Def>, +rest: List<&2, Nt.Home>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  hc: HasOk.one(bc, Con{Nt.Home.def{s, k0}, rest}, Nt.Home.def{Nt.Side.call{}, k0}),
  hv: HasOk.one(bv, Con{Nt.Home.def{s, k0}, rest}, Nt.Home.def{Nt.Side.value{}, k0}),
  ht: HasOk.one(bt, Con{Nt.Home.def{s, k0}, rest}, Nt.Home.def{Nt.Side.tree{}, k0}),
  hn: {Bp.Homes.has(rest, Nt.Home.def{s, k0}) == False{} : Bool},
  ih: @+bc2: Bool -> @+bv2: Bool -> @+bt2: Bool -> HasOk(rest, k0, bc2, bv2, bt2) ->
    {Nat.is_le(Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(Avail(bc2, bv2, bt2, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(M.Len(Side.keys(s, d0)), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
             Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}:
  match s bc bv bt hc hv ht:
    case Nt.Side.call{} True{} _ _ _ _ _:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wc = M.Len(Side.keys(Nt.Side.call{}, d0))
      +wv = M.Len(Side.keys(Nt.Side.value{}, d0))
      +wt = M.Len(Side.keys(Nt.Side.tree{}, d0))
      +h = ih(False{}, bv, bt, (hn, (has.ok.tail(bv, Nt.Home.def{Nt.Side.call{}, k0}, rest, Nt.Home.def{Nt.Side.value{}, k0}, hv), has.ok.tail(bt, Nt.Home.def{Nt.Side.call{}, k0}, rest, Nt.Home.def{Nt.Side.tree{}, k0}, ht))))
      +av = Nat.add(Bool.pick(Nat, bv, wv, 0n), Bool.pick(Nat, bt, wt, 0n))
      Li.lin([wc, r, av, m], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (h, {==}))
    case Nt.Side.call{} False{} _ _ hcf _ _:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wc = M.Len(Side.keys(Nt.Side.call{}, d0))
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.call{}, k0}), hcf)
      K.ft({Nat.is_le(Nat.add(wc, r), Nat.add(Avail(False{}, bv, bt, d0), m)) == True{} : Bool},
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k0}, Nt.Home.def{Nt.Side.call{}, k0}), True{}, We.home.refl(Nt.Home.def{Nt.Side.call{}, k0})), hself))
    case Nt.Side.value{} _ True{} _ _ _ _:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wc = M.Len(Side.keys(Nt.Side.call{}, d0))
      +wv = M.Len(Side.keys(Nt.Side.value{}, d0))
      +wt = M.Len(Side.keys(Nt.Side.tree{}, d0))
      +h = ih(bc, False{}, bt, (has.ok.tail(bc, Nt.Home.def{Nt.Side.value{}, k0}, rest, Nt.Home.def{Nt.Side.call{}, k0}, hc), (hn, has.ok.tail(bt, Nt.Home.def{Nt.Side.value{}, k0}, rest, Nt.Home.def{Nt.Side.tree{}, k0}, ht))))
      +ac = Bool.pick(Nat, bc, wc, 0n)
      +at = Bool.pick(Nat, bt, wt, 0n)
      Li.lin([wv, r, ac, at, m], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (h, {==}))
    case Nt.Side.value{} _ False{} _ _ hvf _:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wv = M.Len(Side.keys(Nt.Side.value{}, d0))
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.value{}, k0}), hvf)
      K.ft({Nat.is_le(Nat.add(wv, r), Nat.add(Avail(bc, False{}, bt, d0), m)) == True{} : Bool},
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k0}, Nt.Home.def{Nt.Side.value{}, k0}), True{}, We.home.refl(Nt.Home.def{Nt.Side.value{}, k0})), hself))
    case Nt.Side.tree{} _ _ True{} _ _ _:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wc = M.Len(Side.keys(Nt.Side.call{}, d0))
      +wv = M.Len(Side.keys(Nt.Side.value{}, d0))
      +wt = M.Len(Side.keys(Nt.Side.tree{}, d0))
      +h = ih(bc, bv, False{}, (has.ok.tail(bc, Nt.Home.def{Nt.Side.tree{}, k0}, rest, Nt.Home.def{Nt.Side.call{}, k0}, hc), (has.ok.tail(bv, Nt.Home.def{Nt.Side.tree{}, k0}, rest, Nt.Home.def{Nt.Side.value{}, k0}, hv), hn)))
      +ac = Bool.pick(Nat, bc, wc, 0n)
      +av = Bool.pick(Nat, bv, wv, 0n)
      Li.lin([wt, r, ac, av, m], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Ex.v{4n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}}, {==}, (h, {==}))
    case Nt.Side.tree{} _ _ False{} _ _ htf:
      +r = Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))
      +m = Homes.budget(Rem(rest, k0), t)
      +wt = M.Len(Side.keys(Nt.Side.tree{}, d0))
      +hself = We.or.false.l(Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), Bp.Homes.has(rest, Nt.Home.def{Nt.Side.tree{}, k0}), htf)
      K.ft({Nat.is_le(Nat.add(wt, r), Nat.add(Avail(bc, bv, False{}, d0), m)) == True{} : Bool},
        Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), False{},
          Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k0}, Nt.Home.def{Nt.Side.tree{}, k0}), True{}, We.home.refl(Nt.Home.def{Nt.Side.tree{}, k0})), hself))

def split.side(+s: Nt.Side, +k0: N.Key(), +d0: Bk.Def, +t: Nm.Trie<Bk.Def>, +rest: List<&2, Nt.Home>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  hn: {Bp.Homes.has(rest, Nt.Home.def{s, k0}) == False{} : Bool},
  ho: HasOk(Con{Nt.Home.def{s, k0}, rest}, k0, bc, bv, bt),
  ih: @+bc2: Bool -> @+bv2: Bool -> @+bt2: Bool -> HasOk(rest, k0, bc2, bv2, bt2) ->
    {Nat.is_le(Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(Avail(bc2, bv2, bt2, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(M.Len(Side.keys(s, d0)), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
             Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}:
  (hc, (hv, ht)) = ho
  split.side.go(s, k0, d0, t, rest, bc, bv, bt, hc, hv, ht, hn, ih)

def homes.budget.set.if(eq: Bool, +s: Nt.Side, +k: N.Key(), +rest: List<&2, Nt.Home>, +k0: N.Key(), +d0: Bk.Def, +t: Nm.Trie<Bk.Def>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  heq: {Sd.Name.is_eq(k, k0) == eq : Bool},
  hn: {Bp.Homes.has(rest, Nt.Home.def{s, k}) == False{} : Bool},
  ho: HasOk(Con{Nt.Home.def{s, k}, rest}, k0, bc, bv, bt),
  ih: @+bc2: Bool -> @+bv2: Bool -> @+bt2: Bool -> HasOk(rest, k0, bc2, bv2, bt2) ->
    {Nat.is_le(Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(Avail(bc2, bv2, bt2, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Home.budget(Nt.Home.def{s, k}, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
             Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Bool.pick(List<&2, Nt.Home>, eq, Rem(rest, k0), Con{Nt.Home.def{s, k}, Rem(rest, k0)}), t))) == True{} : Bool}:
  match eq:
    case True{}:
      +ek = Np.name.eq(k, k0, heq)
      +hn0 : {Bp.Homes.has(rest, Nt.Home.def{s, k0}) == False{} : Bool} =
        (%ek : {Bp.Homes.has(rest, Nt.Home.def{s, _}) == False{} : Bool}; hn)
      +ho0 : HasOk(Con{Nt.Home.def{s, k0}, rest}, k0, bc, bv, bt) =
        (%ek : HasOk(Con{Nt.Home.def{s, _}, rest}, k0, bc, bv, bt); ho)
      %Equal.sym(N.Key(), k, k0, ek) : {Nat.is_le(Nat.add(Home.budget(Nt.Home.def{s, _}, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))), Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k0, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Some{d0}, Np.get.same(Bk.Def, k0, Some{d0}, t)) :
        {Nat.is_le(Nat.add(Maybe.budget(s, _), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))), Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t))) == True{} : Bool}
      split.side(s, k0, d0, t, rest, bc, bv, bt, hn0, ho0, ih)
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nm.Trie.get(Bk.Def, k, t), Np.get.other(Bk.Def, k, k0, Some{d0}, t, heq)) :
        {Nat.is_le(Nat.add(Maybe.budget(s, _), Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t))),
                   Nat.add(Avail(bc, bv, bt, d0), Nat.add(Home.budget(Nt.Home.def{s, k}, t), Homes.budget(Rem(rest, k0), t)))) == True{} : Bool}
      +w = Home.budget(Nt.Home.def{s, k}, t)
      +h = ih(bc, bv, bt, has.ok.drop(Nt.Home.def{s, k}, rest, k0, bc, bv, bt, ho))
      Li.lin([w, Homes.budget(rest, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Avail(bc, bv, bt, d0), Homes.budget(Rem(rest, k0), t)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, {==}, (h, {==}))

def homes.budget.set(hs: List<&2, Nt.Home>, +k0: N.Key(), +d0: Bk.Def, +t: Nm.Trie<Bk.Def>,
  +bc: Bool, +bv: Bool, +bt: Bool,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  ho: HasOk(hs, k0, bc, bv, bt)) ->
  {Nat.is_le(Homes.budget(hs, Nm.Trie.set(Bk.Def, k0, Some{d0}, t)), Nat.add(Avail(bc, bv, bt, d0), Homes.budget(Rem(hs, k0), t))) == True{} : Bool}:
  match hs once:
    case Nil{} _:
      Li.le.zero(Nat.add(Avail(bc, bv, bt, d0), 0n))
    case Con{Nt.Home.rt{}, +rest} h0:
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), h0)
      homes.budget.set(rest, k0, d0, t, bc, bv, bt, hr, has.ok.drop(Nt.Home.rt{}, rest, k0, bc, bv, bt, ho))
    case Con{Nt.Home.def{+s, +k}, +rest} +h0:
      +hn = K.not.t(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0))
      +hr = K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), h0)
      homes.budget.set.if(Sd.Name.is_eq(k, k0), s, k, rest, k0, d0, t, bc, bv, bt, {==}, hn, ho,
        +bc2 => +bv2 => +bt2 => ho2 => homes.budget.set(rest, k0, d0, t, bc2, bv2, bt2, hr, ho2))

def homes.budget.empty(hs: List<&2, Nt.Home>) -> {Homes.budget(hs, Nm.Trie.empty{}) == 0n : Nat}:
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.rt{}, +rest}:
      homes.budget.empty(rest)
    case Con{Nt.Home.def{_, _}, +rest}:
      homes.budget.empty(rest)

def core.three(d: Bk.Def) -> {Three.budget(Bd.Def.core(d)) == Three.budget(d) : Nat}:
  match d:
    case Bk.Def{_, _, _, _}:
      {==}

def homes.budget.le(ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool}) ->
  {Nat.is_le(Homes.budget(hs, Bd.Defs.of(ds)), Defs.budget(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      %Equal.sym(Nat, Homes.budget(hs, Nm.Trie.empty{}), 0n, homes.budget.empty(hs)) : {Nat.is_le(_, 0n) == True{} : Bool}
      {==}
    case Con{+d0, +rest}:
      +k0 = Bd.Def.name(d0)
      +c0 = Bd.Def.core(d0)
      +h1 = homes.budget.set(hs, k0, c0, Bd.Defs.of(rest), True{}, True{}, True{}, once, (Unit{}, (Unit{}, Unit{})))
      +h2 = homes.budget.le(rest, Rem(hs, k0), rem.once(hs, k0, once))
      %core.three(d0) : {Nat.is_le(Homes.budget(hs, Bd.Defs.of(Con{d0, rest})), Nat.add(_, Defs.budget(rest))) == True{} : Bool}
      Li.lin([Homes.budget(hs, Nm.Trie.set(Bk.Def, k0, Some{c0}, Bd.Defs.of(rest))), Three.budget(c0), Homes.budget(Rem(hs, k0), Bd.Defs.of(rest)), Defs.budget(rest)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (h1, (h2, {==})))

# Labels.of over Parts.bodies bounded by Homes.budget
# ---------------------------------------------------

def funs.bodies.app(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) ->
  {Ls.Funs.bodies(fs, r) == List.append(&2, Cd.Body, Ls.Funs.bodies(fs, Nil{}), r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, xs => Con{Cd.Fun.body(f), xs},
        Ls.Funs.bodies(rest, r), List.append(&2, Cd.Body, Ls.Funs.bodies(rest, Nil{}), r), funs.bodies.app(rest, r))

def BodiesBound(bs: List<&2, Cd.Body>, bound: Nat) -> Data:
  Sigma<&2, &2, N.Keys(), xs => K.P2(Bodies.only(bs, xs), {Nat.is_le(M.Len(xs), bound) == True{} : Bool})>

def parts.step(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: N.Key(), +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool,
  +ps: List<&2, Fs.Part>, +base: List<&2, Cd.Body>, +rb: Nat,
  ih: BodiesBound(Ls.Parts.bodies(Ss.Parts.native(ps), base), rb)) ->
  BodiesBound(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(m, Nt.Home.def{s, k}, s, Bd.Known{0n, sg, ifs, fd}, ps)), base), Nat.add(Maybe.budget(s, m), rb)):
  match m:
    case None{}:
      ih
    case Some{+d0}:
      (+xs2, (ho2, hl2)) = ih
      +fs = Sl.Home.funs(Bp.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d0))
      +bs1 = Ls.Funs.bodies(fs, Nil{})
      +bs2 = Ls.Parts.bodies(Ss.Parts.native(ps), base)
      +xs1 = Side.keys(s, d0)
      +xs = List.append(&2, N.Key(), xs1, xs2)
      +h1 = bodies.only.mono(bs1, xs1, xs, sub.app.l(xs1, xs2), def.bodies.only(sg, ifs, fd, s, d0))
      +h2 = bodies.only.mono(bs2, xs2, xs, sub.app.r(xs1, xs2), ho2)
      +ho : Bodies.only(Ls.Funs.bodies(fs, bs2), xs) =
        (%Equal.sym(List<&2, Cd.Body>, Ls.Funs.bodies(fs, bs2), List.append(&2, Cd.Body, bs1, bs2), funs.bodies.app(fs, bs2)) : Bodies.only(_, xs);
         bodies.only.app(bs1, bs2, xs, h1, h2))
      +hl : {Nat.is_le(M.Len(xs), Nat.add(M.Len(xs1), rb)) == True{} : Bool} =
        (%Equal.sym(Nat, M.Len(xs), Nat.add(M.Len(xs1), M.Len(xs2)), len.app(xs1, xs2)) : {Nat.is_le(_, Nat.add(M.Len(xs1), rb)) == True{} : Bool};
         Li.lin([M.Len(xs1), M.Len(xs2), rb], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}],
           Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, {==}, (hl2, {==})))
      (xs, (ho, hl))

def parts.labs.le(hs: List<&2, Nt.Home>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool,
  +base: List<&2, Cd.Body>, +bb: Nat, hbase: BodiesBound(base, bb)) ->
  BodiesBound(Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, t, Bd.Known{0n, sg, ifs, fd})), base), Nat.add(Homes.budget(hs, t), bb)):
  match hs:
    case Nil{}:
      hbase
    case Con{Nt.Home.rt{}, +rest}:
      parts.labs.le(rest, t, sg, ifs, fd, base, bb, hbase)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      +hb = parts.step(Nm.Trie.get(Bk.Def, k, t), s, k, sg, ifs, fd, Bp.Homes.parts(rest, t, Bd.Known{0n, sg, ifs, fd}), base, Nat.add(Homes.budget(rest, t), bb),
        parts.labs.le(rest, t, sg, ifs, fd, base, bb, hbase))
      %Equal.sym(Nat, Nat.add(Nat.add(Home.budget(Nt.Home.def{s, k}, t), Homes.budget(rest, t)), bb),
        Nat.add(Home.budget(Nt.Home.def{s, k}, t), Nat.add(Homes.budget(rest, t), bb)),
        K.add.assoc(Home.budget(Nt.Home.def{s, k}, t), Homes.budget(rest, t), bb)) :
        BodiesBound(Ls.Parts.bodies(Ss.Parts.native(Bp.Part.con(Nm.Trie.get(Bk.Def, k, t), Nt.Home.def{s, k}, s, Bd.Known{0n, sg, ifs, fd}, Bp.Homes.parts(rest, t, Bd.Known{0n, sg, ifs, fd}))), base), _)
      hb

# Start, Boot, Turn, Runtime label counts (abstracting Rt.Layout and Regs8)
# -------------------------------------------------------------------------

def ref.only(g: Maybe<&2, Nv.Sig>, +k: N.Key()) -> F.Code.only(Nv.Out.code(Nv.Ref.out(k, g)), Nil{}):
  match g:
    case Some{Nv.Sig.fun{_}}:
      Unit{}
    case Some{Nv.Sig.run{}}:
      Unit{}
    case None{}:
      Unit{}

def start.bodies.only(+sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool) ->
  Bodies.only(Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{}), Nil{}):
  +ns = Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], ifs))
  +c = Nv.Book.start(sg, Pg.Program.name.main())
  +bs = Fa.Start.flat(Rt.Rt.start(), ns, c)
  +hc : F.Code.only(c, Nil{}) = (Unit{}, ref.only(Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), sg), Pg.Program.name.main()))
  +hb : S.Blocks.only(bs, Nil{}) =
    K.p2.fst(S.Blocks.only(bs, Nil{}), {Nat.is_le(C.Len(bs), 1n+Nat.add(0n, F.Code.funs(c))) == True{} : Bool},
      D.blocks(Fa.Code.flat(c, Fa.Place{Nt.Home.rt{}, ns}, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 1n+Rt.Rt.start()), Nt.Fn.rt{Rt.Rt.start()}, 1n, Nil{}, Nil{}, F.Code.funs(c), 0n,
        C.flat(c, Nt.Home.rt{}, ns, Fa.Env.of([Fl.Atom.loc{0n}]), 1n, Nil{}, 1n+Rt.Rt.start(), Nil{}, 0n, F.Code.funs(c), hc, F.env.of([Fl.Atom.loc{0n}], Nil{}, (Unit{}, Unit{})), (Unit{}, {==}),
          Li.lin([F.Code.funs(c)], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}, {==}, {==})),
        (Unit{}, {==})))
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), Pe.start(Rt.Rt.start(), ns, c)) :
    Bodies.only(Ls.Funs.bodies(_, Nil{}), Nil{})
  sp.blocks(bs, Nil{}, hb)

def w32.labs.eq(w: Cd.Word32) -> {W32.labs(w) == Rl.W32.labs(w) : Nat}:
  match w:
    case Cd.Word32.k{_}:
      {==}
    case Cd.Word32.label{_}:
      {==}
    case Cd.Word32.high{_, _}:
      {==}
    case Cd.Word32.fn{_}:
      {==}

def ws.labs.eq(ws: List<&2, Cd.Word32>) -> {Ws.labs(ws) == Rl.Ws.labs(ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.trans(Nat, Nat.add(W32.labs(w), Ws.labs(rest)), Nat.add(Rl.W32.labs(w), Ws.labs(rest)), Nat.add(Rl.W32.labs(w), Rl.Ws.labs(rest)),
        Equal.cong(Nat, Nat, a => Nat.add(a, Ws.labs(rest)), W32.labs(w), Rl.W32.labs(w), w32.labs.eq(w)),
        Equal.cong(Nat, Nat, b => Nat.add(Rl.W32.labs(w), b), Ws.labs(rest), Rl.Ws.labs(rest), ws.labs.eq(rest)))

def bodies.labs.eq(bs: List<&2, Cd.Body>) -> {Bodies.labs(bs) == Rl.Bodies.labs(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.trans(Nat, Nat.add(Ws.labs(ws), Bodies.labs(rest)), Nat.add(Rl.Ws.labs(ws), Bodies.labs(rest)), Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest)),
        Equal.cong(Nat, Nat, a => Nat.add(a, Bodies.labs(rest)), Ws.labs(ws), Rl.Ws.labs(ws), ws.labs.eq(ws)),
        Equal.cong(Nat, Nat, b => Nat.add(Rl.Ws.labs(ws), b), Bodies.labs(rest), Rl.Bodies.labs(rest), bodies.labs.eq(rest)))

def body.labs.zero(b: Cd.Body, h: {Rl.Body.labs(b) == 0n : Nat}) -> {Bodies.labs([b]) == 0n : Nat}:
  match b h:
    case Cd.Body{_, _, _, +ws} hw:
      Equal.trans(Nat, Nat.add(Ws.labs(ws), 0n), Ws.labs(ws), 0n,
        K.add.zero(Ws.labs(ws)),
        Equal.trans(Nat, Ws.labs(ws), Rl.Ws.labs(ws), 0n, ws.labs.eq(ws), hw))

def boot.labs.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +m: U32, +n: U32) ->
  {Bodies.labs([Cd.Out.body(Bool.pick(Cd.Out, b,
    Lk.Pages.ask(0, m, n,
      Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
        Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
      Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
        Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
          Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Fn.boot(), 0n)]) == 0n : Nat}:
  match b:
    case True{}:
      +o = Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
        Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))
      body.labs.zero(Cd.Out.body(Bool.pick(Cd.Out, True{}, Lk.Pages.ask(0, m, n, o), o), Lk.Fn.boot(), 0n),
        St.boot.labs.if(True{}, r0, r1, r2, r3, r4, r5, r6, m, n))
    case False{}:
      +o = Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
        Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(St.Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))
      body.labs.zero(Cd.Out.body(Bool.pick(Cd.Out, False{}, Lk.Pages.ask(0, m, n, o), o), Lk.Fn.boot(), 0n),
        St.boot.labs.if(False{}, r0, r1, r2, r3, r4, r5, r6, m, n))

def boot.labs(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +n: U32) ->
  {Bodies.labs([Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), n), Lk.Fn.boot(), 0n)]) == 0n : Nat}:
  boot.labs.if(U32.is_lt(1, n), r0, r1, r2, r3, r4, r5, r6, U32.sub(n, 1), n)

def turn.labs() -> {Bodies.labs([Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)]) == 0n : Nat}:
  body.labs.zero(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), St.turn.labs.eq())

def rt.labs.le.of(+bs: List<&2, Cd.Body>, h: {Nat.is_le(Rl.Bodies.labs(bs), 2000n) == True{} : Bool}) ->
  {Nat.is_le(Bodies.labs(bs), 2000n) == True{} : Bool}:
  %Equal.sym(Nat, Bodies.labs(bs), Rl.Bodies.labs(bs), bodies.labs.eq(bs)) : {Nat.is_le(_, 2000n) == True{} : Bool}
  h

def rt.labs.le(+y: Rt.Layout) ->
  {Nat.is_le(Bodies.labs(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{})), 2000n) == True{} : Bool}:
  rt.labs.le.of(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), Rl.rt.labs.le(y))

# Final arithmetic: 4 * (66 + 2000 + b) <= 8264 + 66977791 < 4 * 16777216
# -----------------------------------------------------------------------

def cancel4.lt.if(c: Bool, +a: Nat, +b: Nat, ec: {Nat.is_lt(a, b) == c : Bool},
  h: {Nat.is_lt(Nat.mul(4n, a), Nat.mul(4n, b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match c ec:
    case True{} e:
      e
    case False{} e:
      K.ff({Nat.is_lt(a, b) == True{} : Bool},
        Li.lin([a, b],
          [Li.Hy{4n, Li.Ex.v{1n}, Li.Ex.v{0n}},
           Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}],
          Li.Ex.k{1n}, Li.Ex.k{0n}, {==},
          (K.lt.not(a, b, e), (K.lt.le(Nat.mul(4n, a), Nat.mul(4n, b), h), {==}))))

def cancel4.lt(+a: Nat, +b: Nat, h: {Nat.is_lt(Nat.mul(4n, a), Nat.mul(4n, b)) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  cancel4.lt.if(Nat.is_lt(a, b), a, b, {==}, h)

def bound.lt.of(+a: U32, +b: U32, +c: U32, +d: U32, +lim: U32, +s: Nat, +x: Nat,
  ea: {U32.to_nat(a) == 8264n : Nat},
  h4: {Nat.is_le(Nat.mul(4n, x), s) == True{} : Bool},
  hs: {Nat.is_le(s, U32.to_nat(b)) == True{} : Bool},
  hadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  hlt: {U32.is_lt(c, d) == True{} : Bool},
  hmul: {Nat.mul(4n, U32.to_nat(lim)) == U32.to_nat(d) : Nat}) ->
  {Nat.is_lt(Nat.add(66n, Nat.add(x, 2000n)), U32.to_nat(lim)) == True{} : Bool}:
  +h4x : {Nat.is_lt(Nat.mul(4n, Nat.add(66n, Nat.add(x, 2000n))), Nat.mul(4n, U32.to_nat(lim))) == True{} : Bool} =
    %Equal.sym(Nat, Nat.mul(4n, U32.to_nat(lim)), U32.to_nat(d), hmul) : {Nat.is_lt(Nat.mul(4n, Nat.add(66n, Nat.add(x, 2000n))), _) == True{} : Bool}
    K.le.lt(Nat.mul(4n, Nat.add(66n, Nat.add(x, 2000n))), U32.to_nat(d),
      Li.lin([x, s, U32.to_nat(b), U32.to_nat(c), U32.to_nat(d)],
        [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}},
         Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.k{8264n}, Li.Ex.v{2n}}, Li.Ex.v{3n}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2000n}}}}},
        Li.Ex.v{4n}, {==},
        (h4, (hs, ((%ea : {Nat.is_le(Nat.add(_, U32.to_nat(b)), U32.to_nat(c)) == True{} : Bool};
          %hadd : {Nat.is_le(Nat.add(U32.to_nat(a), U32.to_nat(b)), _) == True{} : Bool}; K.le.refl(Nat.add(U32.to_nat(a), U32.to_nat(b)))),
          (K.lt.le(U32.to_nat(c), U32.to_nat(d), Q.lt.nat(c, d, hlt)), {==}))))))
  cancel4.lt(Nat.add(66n, Nat.add(x, 2000n)), U32.to_nat(lim), h4x)

def add.lit(+a: U32, +b: U32, +c: U32, hc: {H.carry(a, b) == False{} : Bool}, he: {U32.add(a, b) == c : U32}) ->
  {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat}:
  %he : {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(_) : Nat}
  Gn.lit.add(a, b, hc)

def labels.fit.of(+ls: Lb.Labels, +bound: Nat, +lim: U32,
  hle: {Nat.is_le(Labels.len(ls), bound) == True{} : Bool},
  hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool}) ->
  {Labels.fit.at(ls, lim) == True{} : Bool}:
  K.le.lt(Labels.len(ls), U32.to_nat(lim),
    Li.lin([Labels.len(ls), bound, U32.to_nat(lim)],
      [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
      Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (hle, (K.lt.le(bound, U32.to_nat(lim), hlim), {==}))))

# Main theorems (abstracting Rt.Layout, Start.regs, and U32 limits)
# -----------------------------------------------------------------

def base.labs.le.of(+rs: List<&2, Nt.Fun>, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool,
  hrt_le: {Nat.is_le(Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool}) ->
  BodiesBound(Ls.Funs.bodies(rs, Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{})), 2000n):
  +st = Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{})
  +bs_rt = Ls.Funs.bodies(rs, Nil{})
  +xs = Bodies.names(bs_rt, Nil{})
  +h1 = bodies.names.only(bs_rt, Nil{})
  +h2 = bodies.only.mono(st, Nil{}, xs, Unit{}, start.bodies.only(sg, ifs, fd))
  +ho : Bodies.only(Ls.Funs.bodies(rs, st), xs) =
    (%Equal.sym(List<&2, Cd.Body>, Ls.Funs.bodies(rs, st), List.append(&2, Cd.Body, bs_rt, st), funs.bodies.app(rs, st)) : Bodies.only(_, xs);
     bodies.only.app(bs_rt, st, xs, h1, h2))
  +elen : {M.Len(xs) == Bodies.labs(bs_rt) : Nat} =
    Equal.trans(Nat, M.Len(xs), Nat.add(Bodies.labs(bs_rt), 0n), Bodies.labs(bs_rt),
      bodies.names.len(bs_rt, Nil{}), K.add.zero(Bodies.labs(bs_rt)))
  (xs, (ho, (%Equal.sym(Nat, M.Len(xs), Bodies.labs(bs_rt), elen) : {Nat.is_le(_, 2000n) == True{} : Bool}; hrt_le)))

def base.labs.le(+y: Rt.Layout, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool) ->
  BodiesBound(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{})), 2000n):
  base.labs.le.of(Rt.Runtime.funs.of(y), sg, ifs, fd, rt.labs.le(y))

def known.eta(kn: Bd.Known, +h: {Bd.Known.fuel(kn) == 0n : Nat}) ->
  {kn == Bd.Known{0n, Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)} : Bd.Known}:
  match kn h:
    case Bd.Known{f, sg, ifs, fd} e:
      %Equal.sym(Nat, f, 0n, e) : {Bd.Known{_, sg, ifs, fd} == Bd.Known{0n, sg, ifs, fd} : Bd.Known}
      {==}

def two.bodies.fit(+b1: Cd.Body, +b2: Cd.Body, +bs0: List<&2, Cd.Body>, +bound: Nat, +lim: U32,
  +hb1: {Bodies.labs([b1]) == 0n : Nat},
  +hb2: {Bodies.labs([b2]) == 0n : Nat},
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  hrest: BodiesBound(bs0, bound)) ->
  {Labels.fit.at(Lk.Labels.of(Con{b1, Con{b2, bs0}}, Lb.Labels.none()), lim) == True{} : Bool}:
  (+xs, (ho0, hle0)) = hrest
  +ho1 = K.p2.fst(Body.only(b1, Nil{}), Unit, bodies.labs.zero.only([b1], hb1))
  +ho2 = K.p2.fst(Body.only(b2, Nil{}), Unit, bodies.labs.zero.only([b2], hb2))
  +hall : Bodies.only(Con{b1, Con{b2, bs0}}, xs) =
    (body.only.mono(b1, Nil{}, xs, Unit{}, ho1),
     (body.only.mono(b2, Nil{}, xs, Unit{}, ho2), ho0))
  +hl = bodies.only.len(Con{b1, Con{b2, bs0}}, xs, hall)
  labels.fit.of(Lk.Labels.of(Con{b1, Con{b2, bs0}}, Lb.Labels.none()), bound, lim,
    K.le.trans(Labels.len(Lk.Labels.of(Con{b1, Con{b2, bs0}}, Lb.Labels.none())), M.Len(xs), bound, hl, hle0), hlim)

def source.labs.kn(+b1: Cd.Body, +b2: Cd.Body, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  +a: U32, +b: U32, +c: U32, +d: U32, +lim: U32,
  +hb1: {Bodies.labs([b1]) == 0n : Nat},
  +hb2: {Bodies.labs([b2]) == 0n : Nat},
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(b)) == True{} : Bool},
  +ea: {U32.to_nat(a) == 8264n : Nat},
  +hadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  +hlt: {U32.is_lt(c, d) == True{} : Bool},
  +hmul: {Nat.mul(4n, U32.to_nat(lim)) == U32.to_nat(d) : Nat}) ->
  {Labels.fit.at(Lk.Labels.of(
    Con{b1, Con{b2,
      Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))})}},
    Lb.Labels.none()), lim) == True{} : Bool}:
  +kn = Bd.Known.of(0n, ds)
  +sg = Bd.Known.sigs(kn)
  +ifs = Bd.Known.ifaces(kn)
  +fd = Bd.Known.found(kn)
  +ekn : {kn == Bd.Known{0n, sg, ifs, fd} : Bd.Known} = known.eta(kn, {==})
  +t = Bd.Defs.of(ds)
  +hb = Homes.budget(hs, t)
  +bound = Nat.add(hb, 2000n)
  +h4 : {Nat.is_le(Nat.mul(4n, hb), Pg.Form.size.defs(ds)) == True{} : Bool} =
    Li.lin([hb, Defs.budget(ds), Pg.Form.size.defs(ds)],
      [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
      Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (homes.budget.le(ds, hs, once), (defs.budget.le(ds), {==})))
  +hlim66 = bound.lt.of(a, b, c, d, lim, Pg.Form.size.defs(ds), hb, ea, h4, few, hadd, hlt, hmul)
  +hlim : {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool} =
    K.le.lt(bound, U32.to_nat(lim),
      Li.lin([hb, U32.to_nat(lim)],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{66n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2000n}}}}, Li.Ex.v{1n}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2000n}}}, Li.Ex.v{1n}, {==},
        (K.lt.le(Nat.add(66n, Nat.add(hb, 2000n)), U32.to_nat(lim), hlim66), {==})))
  +base = Ls.Funs.bodies(Rt.Runtime.funs.of(y), Ls.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{}))
  +bs0 = Ls.Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, t, Bd.Known{0n, sg, ifs, fd})), base)
  %Equal.sym(Bd.Known, kn, Bd.Known{0n, sg, ifs, fd}, ekn) :
    {Labels.fit.at(Lk.Labels.of(Con{b1, Con{b2, Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(_)), Ss.Parts.native(Bp.Homes.parts(hs, t, _))})}}, Lb.Labels.none()), lim) == True{} : Bool}
  two.bodies.fit(b1, b2, bs0, bound, lim, hb1, hb2, hlim,
    parts.labs.le(hs, t, sg, ifs, fd, base, 2000n, base.labs.le(y, sg, ifs, fd)))

def source.labs.at(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout,
  +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +pages: U32,
  +a: U32, +b: U32, +c: U32, +d: U32, +lim: U32,
  +once: {Bp.Homes.are_once(hs) == True{} : Bool},
  +few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(b)) == True{} : Bool},
  +ea: {U32.to_nat(a) == 8264n : Nat},
  +hadd: {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat},
  +hlt: {U32.is_lt(c, d) == True{} : Bool},
  +hmul: {Nat.mul(4n, U32.to_nat(lim)) == U32.to_nat(d) : Nat}) ->
  {Labels.fit.at(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))})}},
    Lb.Labels.none()), lim) == True{} : Bool}:
  source.labs.kn(
    Cd.Out.body(Lk.Boot.out.of(St.Regs8(r0, r1, r2, r3, r4, r5, r6), pages), Lk.Fn.boot(), 0n),
    Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
    y, ds, hs, a, b, c, d, lim,
    boot.labs(r0, r1, r2, r3, r4, r5, r6, pages), turn.labs(),
    once, few, ea, hadd, hlt, hmul)

