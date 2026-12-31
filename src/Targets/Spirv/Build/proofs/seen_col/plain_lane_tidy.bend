# lane_tidy.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_tidy.bend as Me0
import ./plain_gc_spec.bend as Sp0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_gather.bend as Ga
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm

def small.does(+own9: Gv9.Low, +q: R.Places, +us: Me0.Words(), +k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: Me0.Words(), +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +fz: {Nt.Nat.fits(Me0.Pages()) == True{} : Bool}, +t8: Sp.Le(8n, A.Flat.end(f)), sm: Ti.Small(f, Me0.Pages()), run: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, u), Me0.Now(q, us, m, b, c, hp, top, full, end, next, g), fs) == res : Nt.Res}) ->
  D0.Does(own9, Me0.Code(), k, Ti.Words(r, n, a, u), Me0.Now(q, us, m, b, c, hp, top, full, end, next, g), fs, res):
  match sm:
    case Inl{Tuple{+p, w4}}:
      (Nt.Wd.num{1n+p}, (Ao.fetch(Me0.Now(q, us, m, b, c, hp, top, full, end, next, g), f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{1n+p}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, t8), w4),
        Inr{(O.some(Bool, Nat.is_eq(1n+p, 0n), False{}, {==}), (Ga.Gather.words(r, n, a, u), ({==}, run)))}))
    case Inr{Tuple{w4, Tuple{+j, Tuple{w0, lt}}}}:
      (Nt.Wd.num{0n}, (Ao.fetch(Me0.Now(q, us, m, b, c, hp, top, full, end, next, g), f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, t8), w4),
        Inl{({==}, (Nt.Wd.num{j}, (Ao.fetch(Me0.Now(q, us, m, b, c, hp, top, full, end, next, g), f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{j}, hf, {==}, K.le.trans(1n, 8n, A.Flat.end(f), {==}, t8), w0),
          Inl{(Me0.test.pages(j, True{}, O.less.yes(j, Me0.Pages(), lt), fz), (Ga.Gather.words(r, n, a, u), ({==}, run)))})))}))

def big.does(+own9: Gv9.Low, +q: R.Places, +us: Me0.Words(), +placed: R.Placed(us, q), +k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: Me0.Words(), +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +fz: {Nt.Nat.fits(Me0.Pages()) == True{} : Bool}, +t8: Sp.Le(8n, A.Flat.end(f)), +ds: List<&2, A.Blk>, big: Ti.Big(f, Me0.Pages(), ds), +w: Nt.Wd, +t: Nt.State,
  +run: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, 0n), Me0.Now(q, us, m, Lm.Old(q), Lm.Old(q), hp, top, full, end, next, g), fs) == Nt.Res.ret{w, t} : Nt.Res},
  rest: D0.Does(own9, Me0.Code.sweep(), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}, Nt.Wd.num{0n}, Nt.Wd.num{A.Dir.end(ds)}, w], t, fs, res)) ->
  D0.Does(own9, Me0.Code(), k, Ti.Words(r, n, a, u), Me0.Now(q, us, m, b, c, hp, top, full, end, next, g), fs, res):
  (w4, (w0, le)) = big
  +s = Me0.Now(q, us, m, b, c, hp, top, full, end, next, g)
  +e = A.Dir.end(ds)
  +eo = G.get.old(us, q, placed)
  (Nt.Wd.num{0n}, (Ao.fetch(s, f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, t8), w4),
    Inl{({==}, (Nt.Wd.num{e}, (Ao.fetch(s, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, hf, {==}, K.le.trans(1n, 8n, A.Flat.end(f), {==}, t8), w0),
      Inr{(Me0.test.pages(e, False{}, O.less.no(e, Me0.Pages(), le), fz), (Nt.Wd.adr{Lm.Old(q)}, (eo, (Nt.Wd.adr{Lm.Old(q)}, (eo, (Ga.Gather.words(r, n, a, 0n), (w, (t, ({==}, (run, rest))))))))))})))}))

def full.rest(+own9: Gv9.Low, t: Nt.State, +k: Nat, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +fs: List<&2, Nt.Fun>) -> D0.Does(own9, Me0.Code.sweep(), k, [w0, w1, w2, w3, w4, w5, Nt.Wd.none{}], t, fs, Nt.Res.ret{Nt.Wd.none{}, t}):
  match t:
    case Nt.State{_, _, _, _, _}:
      Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}

def swept.rest(+own9: Gv9.Low, t: Nt.State, v: Nt.State, +k: Nat, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +r2: Nat, +fs: List<&2, Nt.Fun>, sw: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.tidy.sweep()}, Nil{}, t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}) ->
  D0.Does(own9, Me0.Code.sweep(), k, [w0, w1, w2, w3, w4, w5, Nt.Wd.adr{r2}], t, fs, Nt.Res.ret{Nt.Wd.adr{r2}, v}):
  match t v sw:
    case Nt.State{_, _, _, _, _} Nt.State{+n, +hs, +p, +x, +ans} e:
      Inr{({==}, (Nil{}, (Nt.Wd.num{0n}, (Nt.State{n, hs, p, x, ans}, ({==}, (e, (Nt.Wd.adr{r2}, ({==}, {==}))))))))}

def big.full(+own9: Gv9.Low, +q: R.Places, +us: Me0.Words(), +placed: R.Placed(us, q), +k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: Me0.Words(), +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +fz: {Nt.Nat.fits(Me0.Pages()) == True{} : Bool}, +t8: Sp.Le(8n, A.Flat.end(f)), +ds: List<&2, A.Blk>, big: Ti.Big(f, Me0.Pages(), ds), +t: Nt.State,
  +run: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, 0n), Me0.Now(q, us, m, Lm.Old(q), Lm.Old(q), hp, top, full, end, next, g), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) ->
  D0.Does(own9, Me0.Code(), k, Ti.Words(r, n, a, u), Me0.Now(q, us, m, b, c, hp, top, full, end, next, g), fs, Nt.Res.ret{Nt.Wd.none{}, t}):
  big.does(own9, q, us, placed, k, r, n, a, u, m, hp, b, c, top, full, end, next, g, fs, Nt.Res.ret{Nt.Wd.none{}, t}, f, hf, fz, t8, ds, big, Nt.Wd.none{}, t, run, full.rest(own9, t, k, Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}, Nt.Wd.num{0n}, Nt.Wd.num{A.Dir.end(ds)}, fs))

def big.swept(+own9: Gv9.Low, +q: R.Places, +us: Me0.Words(), +placed: R.Placed(us, q), +k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: Me0.Words(), +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +fz: {Nt.Nat.fits(Me0.Pages()) == True{} : Bool}, +t8: Sp.Le(8n, A.Flat.end(f)), +ds: List<&2, A.Blk>, big: Ti.Big(f, Me0.Pages(), ds), +r2: Nat, +t: Nt.State, +v: Nt.State,
  +run: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, 0n), Me0.Now(q, us, m, Lm.Old(q), Lm.Old(q), hp, top, full, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, t} : Nt.Res},
  +sw: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.tidy.sweep()}, Nil{}, t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}) ->
  D0.Does(own9, Me0.Code(), k, Ti.Words(r, n, a, u), Me0.Now(q, us, m, b, c, hp, top, full, end, next, g), fs, Nt.Res.ret{Nt.Wd.adr{r2}, v}):
  big.does(own9, q, us, placed, k, r, n, a, u, m, hp, b, c, top, full, end, next, g, fs, Nt.Res.ret{Nt.Wd.adr{r2}, v}, f, hf, fz, t8, ds, big, Nt.Wd.adr{r2}, t, run,
    swept.rest(own9, t, v, k, Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}, Nt.Wd.num{0n}, Nt.Wd.num{A.Dir.end(ds)}, r2, fs, sw))
