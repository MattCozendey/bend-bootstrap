# compiler: soundness and well-formedness proofs for Codegen
# ==========================================================
#
# Proves core invariants of Codegen/impl.bend:
#   1. Hash-trie universal preservation (Trie.all)
#   2. Exact image cell-count preservation (Cg.compile cells == Img.cells length)
#   3. Bit-packing round-trips for Cg.pack_info and Cg.pack_meta
#   4. Static-analysis soundness: Cg.takes_term, Cg.is_closed_val, Cg.sig.go
#   5. Exact cell-address agreement between Cg.ref_scan.term and Mc.Img.go

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/header/spec.bend as Hs
import ../Machine/header/impl.bend as Hi
import ../img_small.bend as ImgS
import ./impl.bend as C
import ./spec.bend as S

# Basic boolean & equality helpers
# --------------------------------

def ft.e(h: {False{} == True{} : Bool}) -> Empty:
  %h : Bool.pick(Type, _, Empty, Unit)
  Unit{}

def ft(-A: Type, h: {False{} == True{} : Bool}) -> A:
  Empty.absurd(A, ft.e(h))

def and.l(+a: Bool, +b: Bool, h: {a && b == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(+a: Bool, +b: Bool, h: {a && b == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      ft({b == True{} : Bool}, h)

def and.both(+a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {a && b == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      ft({False{} == True{} : Bool}, ha)

def or.r(+a: Bool, +b: Bool, hb: {b == True{} : Bool}) -> {a || b == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hb

# 1. Hash-trie universal preservation
# -----------------------------------

def trie.all.put_at.none(
  -P: U32 -> Data, b0: Bool, b1: Bool, +rec: Mc.Img.Trie, hrec: S.Trie.all(P, rec)
) -> S.Trie.all(P, Mc.Img.trie.set4(b0, b1, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, rec)):
  match b0 b1:
    case False{} False{}:
      (hrec, (Unit{}, (Unit{}, Unit{})))
    case True{} False{}:
      (Unit{}, (hrec, (Unit{}, Unit{})))
    case False{} True{}:
      (Unit{}, (Unit{}, (hrec, Unit{})))
    case True{} True{}:
      (Unit{}, (Unit{}, (Unit{}, hrec)))

def trie.all.put_at.node(
  -P: U32 -> Data, +p: Nat, +h2: U32, b0: Bool, b1: Bool,
  +c0: Mc.Img.Trie, +c1: Mc.Img.Trie, +c2: Mc.Img.Trie, +c3: Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +v: U32,
  h0: S.Trie.all(P, c0), h1: S.Trie.all(P, c1), h2p: S.Trie.all(P, c2), h3: S.Trie.all(P, c3),
  go: @t:Mc.Img.Trie -> S.Trie.all(P, t) -> S.Trie.all(P, Mc.Img.trie.put_at(p, h2, t, k, v))
) -> S.Trie.all(P, Mc.Img.trie.set4(b0, b1, c0, c1, c2, c3,
       Mc.Img.trie.put_at(p, h2, Mc.Img.trie.pick(b0, b1, c0, c1, c2, c3), k, v))):
  match b0 b1:
    case False{} False{}:
      (go(c0, h0), (h1, (h2p, h3)))
    case True{} False{}:
      (h0, (go(c1, h1), (h2p, h3)))
    case False{} True{}:
      (h0, (h1, (go(c2, h2p), h3)))
    case True{} True{}:
      (h0, (h1, (h2p, go(c3, h3))))

def trie.all.put_at(
  -P: U32 -> Data, +depth: Nat, +h: U32, t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: U32,
  ht: S.Trie.all(P, t), hv: P(v)
) -> S.Trie.all(P, Mc.Img.trie.put_at(depth, h, t, k, v)):
  match depth t:
    case 0n Mc.Img.Trie.none{}:
      (hv, Unit{})
    case 0n Mc.Img.Trie.leaf{es}:
      (hv, ht)
    case 0n Mc.Img.Trie.node{_, _, _, _}:
      (hv, Unit{})
    case 1n+p Mc.Img.Trie.none{}:
      trie.all.put_at.none(P, U32.is_ne(U32.and(h, 1), 0), U32.is_ne(U32.and(h, 2), 0),
        Mc.Img.trie.put_at(p, U32.shrn(h, 2n), Mc.Img.Trie.none{}, k, v),
        trie.all.put_at(P, p, U32.shrn(h, 2n), Mc.Img.Trie.none{}, k, v, Unit{}, hv))
    case 1n+p Mc.Img.Trie.leaf{es}:
      (hv, ht)
    case 1n+p Mc.Img.Trie.node{+c0, +c1, +c2, +c3}:
      (h0, (h1, (h2p, h3))) = ht
      trie.all.put_at.node(P, p, U32.shrn(h, 2n), U32.is_ne(U32.and(h, 1), 0), U32.is_ne(U32.and(h, 2), 0),
        c0, c1, c2, c3, k, v, h0, h1, h2p, h3,
        sub => hsub => trie.all.put_at(P, p, U32.shrn(h, 2n), sub, k, v, hsub, hv))

def trie.all.add.if(
  -P: U32 -> Data, r: Maybe<&2, U32>, +t: Mc.Img.Trie, +h: U32, +k: List<&2, Word(8n)>, +v: U32,
  ht: S.Trie.all(P, t), hv: P(v)
) -> S.Trie.all(P, Mc.Img.trie.add.if(r, t, h, k, v)):
  match r:
    case None{}:
      trie.all.put_at(P, 5n, h, t, k, v, ht, hv)
    case Some{_}:
      ht

def trie.all.add(
  -P: U32 -> Data, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: U32,
  ht: S.Trie.all(P, t), hv: P(v)
) -> S.Trie.all(P, Mc.Img.trie.add(t, k, v)):
  +h = Mc.Img.hash(k, 5381)
  trie.all.add.if(P, Mc.Img.bucket.get(Mc.Img.trie.at(5n, h, t), k), t, h, k, v, ht, hv)

def trie.all.at.node(
  -P: U32 -> Data, +p: Nat, +h2: U32, b0: Bool, b1: Bool,
  +c0: Mc.Img.Trie, +c1: Mc.Img.Trie, +c2: Mc.Img.Trie, +c3: Mc.Img.Trie,
  h0: S.Trie.all(P, c0), h1: S.Trie.all(P, c1), h2p: S.Trie.all(P, c2), h3: S.Trie.all(P, c3),
  go: @t:Mc.Img.Trie -> S.Trie.all(P, t) -> S.Bucket.all(P, Mc.Img.trie.at(p, h2, t))
) -> S.Bucket.all(P, Mc.Img.trie.at(p, h2, Mc.Img.trie.pick(b0, b1, c0, c1, c2, c3))):
  match b0 b1:
    case False{} False{}:
      go(c0, h0)
    case True{} False{}:
      go(c1, h1)
    case False{} True{}:
      go(c2, h2p)
    case True{} True{}:
      go(c3, h3)

def trie.all.at(
  -P: U32 -> Data, +depth: Nat, +h: U32, t: Mc.Img.Trie, ht: S.Trie.all(P, t)
) -> S.Bucket.all(P, Mc.Img.trie.at(depth, h, t)):
  match depth t:
    case _ Mc.Img.Trie.none{}:
      Unit{}
    case _ Mc.Img.Trie.leaf{es}:
      ht
    case 0n Mc.Img.Trie.node{_, _, _, _}:
      Unit{}
    case 1n+p Mc.Img.Trie.node{+c0, +c1, +c2, +c3}:
      (h0, (h1, (h2p, h3))) = ht
      trie.all.at.node(P, p, U32.shrn(h, 2n), U32.is_ne(U32.and(h, 1), 0), U32.is_ne(U32.and(h, 2), 0),
        c0, c1, c2, c3, h0, h1, h2p, h3,
        sub => hsub => trie.all.at(P, p, U32.shrn(h, 2n), sub, hsub))

def bucket.all.get.go(
  -P: U32 -> Data, es: List<&2, Mc.Img.Entry>, +k: List<&2, Word(8n)>,
  found: Bool, +v: U32, h0: P(0), hv: {found == True{} : Bool} -> P(v), hes: S.Bucket.all(P, es)
) -> P(Mc.Img.trie.find.of(Mc.Img.bucket.get.go(es, k, found, v))):
  match es found:
    case _ True{}:
      hv({==})
    case Nil{} False{}:
      h0
    case Con{Mc.Img.Entry{ek, +nv}, rest} False{}:
      (hnv, hrest) = hes
      bucket.all.get.go(P, rest, k, Sd.Name.is_eq(ek, k), nv, h0, _ => hnv, hrest)

def trie.all.find(
  -P: U32 -> Data, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, h0: P(0), ht: S.Trie.all(P, t)
) -> P(Mc.Img.trie.find(t, k)):
  +es = Mc.Img.trie.at(5n, Mc.Img.hash(k, 5381), t)
  bucket.all.get.go(P, es, k, False{}, 0, h0, h => ft(P(0), h), trie.all.at(P, 5n, Mc.Img.hash(k, 5381), t, ht))

# 2. Exact image cell-count preservation
# --------------------------------------

def OutEq(+o1: Mc.Img.Out, +o2: Mc.Img.Out) -> Data:
  Sigma<&2, &2,
    {List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o1)) == List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o2)) : Nat},
    _ => {Mc.Img.Out.at(o1) == Mc.Img.Out.at(o2) : U32}>

def out.eq.len(+o1: Mc.Img.Out, +o2: Mc.Img.Out, h: OutEq(o1, o2)) ->
  {List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o1)) == List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o2)) : Nat}:
  (l, _) = h
  l

def out.eq.at(+o1: Mc.Img.Out, +o2: Mc.Img.Out, h: OutEq(o1, o2)) ->
  {Mc.Img.Out.at(o1) == Mc.Img.Out.at(o2) : U32}:
  (_, a) = h
  a

def out.eq.step1(+o1: Mc.Img.Out, +o2: Mc.Img.Out, h: OutEq(o1, o2)) ->
  Sigma<&2, &2,
    {1n+List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o1)) == 1n+List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o2)) : Nat},
    _ => {U32.sub(Mc.Img.Out.at(o1), 1) == U32.sub(Mc.Img.Out.at(o2), 1) : U32}>:
  (l, a) = h
  (Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o1)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o2)), l),
   Equal.cong(U32, U32, v => U32.sub(v, 1), Mc.Img.Out.at(o1), Mc.Img.Out.at(o2), a))

def out.eq.step2(+o1: Mc.Img.Out, +o2: Mc.Img.Out, h: OutEq(o1, o2)) ->
  Sigma<&2, &2,
    {2n+List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o1)) == 2n+List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o2)) : Nat},
    _ => {U32.sub(U32.sub(Mc.Img.Out.at(o1), 1), 1) == U32.sub(U32.sub(Mc.Img.Out.at(o2), 1), 1) : U32}>:
  (l, a) = h
  (Equal.cong(Nat, Nat, v => 2n+v, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o1)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(o2)), l),
   Equal.cong(U32, U32, v => U32.sub(U32.sub(v, 1), 1), Mc.Img.Out.at(o1), Mc.Img.Out.at(o2), a))

def img.go.tup.eq(
  +m: Maybe<&2, Cr.Cir.Cell>, +upto: U32,
  +a1: List<&2, Cr.Cir.Cell>, +a2: List<&2, Cr.Cir.Cell>,
  -f1: List<&2, Cr.Cir.Cell> -> Mc.Img.Out, -f2: List<&2, Cr.Cir.Cell> -> Mc.Img.Out,
  +hl: {List.length(&2, Cr.Cir.Cell, a1) == List.length(&2, Cr.Cir.Cell, a2) : Nat},
  hf: OutEq(f1(a1), f2(a2))
) -> OutEq(Mc.Img.go.tup(m, upto, a1, f1), Mc.Img.go.tup(m, upto, a2, f2)):
  match m:
    case Some{_}:
      (Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Cell, a1), List.length(&2, Cr.Cir.Cell, a2), hl), {==})
    case None{}:
      hf

def img.go.len_at(
  +t: Bk.Term, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie,
  +p1: Mc.Img.Trie, +p2: Mc.Img.Trie, +u1: U32, +u2: U32,
  +a1: List<&2, Cr.Cir.Cell>, +a2: List<&2, Cr.Cir.Cell>,
  hu: {u1 == u2 : U32},
  +hl: {List.length(&2, Cr.Cir.Cell, a1) == List.length(&2, Cr.Cir.Cell, a2) : Nat}
) -> OutEq(Mc.Img.go(t, ids, refs, p1, u1, a1), Mc.Img.go(t, ids, refs, p2, u2, a2)):
  match t:
    case Bk.Term.Var{_}:
      (Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Cell, a1), List.length(&2, Cr.Cir.Cell, a2), hl),
       Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu))
    case Bk.Term.Ref{_}:
      (Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Cell, a1), List.length(&2, Cr.Cir.Cell, a2), hl),
       Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu))
    case Bk.Term.Ann{+x, +y}:
      +oy1 = Mc.Img.go(y, ids, refs, p1, u1, a1)
      +oy2 = Mc.Img.go(y, ids, refs, p2, u2, a2)
      +ry = img.go.len_at(y, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl)
      +ox1 = Mc.Img.go(x, ids, refs, p1, Mc.Img.Out.at(oy1), Mc.Img.Out.cells(oy1))
      +ox2 = Mc.Img.go(x, ids, refs, p2, Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy2))
      +rx = img.go.len_at(x, ids, refs, p1, p2, Mc.Img.Out.at(oy1), Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy1), Mc.Img.Out.cells(oy2),
        out.eq.at(oy1, oy2, ry), out.eq.len(oy1, oy2, ry))
      out.eq.step1(ox1, ox2, rx)
    case Bk.Term.Let{_, +v, +f}:
      +of1 = Mc.Img.go(f, ids, refs, p1, u1, a1)
      +of2 = Mc.Img.go(f, ids, refs, p2, u2, a2)
      +rf = img.go.len_at(f, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl)
      +ov1 = Mc.Img.go(v, ids, refs, p1, Mc.Img.Out.at(of1), Mc.Img.Out.cells(of1))
      +ov2 = Mc.Img.go(v, ids, refs, p2, Mc.Img.Out.at(of2), Mc.Img.Out.cells(of2))
      +rv = img.go.len_at(v, ids, refs, p1, p2, Mc.Img.Out.at(of1), Mc.Img.Out.at(of2), Mc.Img.Out.cells(of1), Mc.Img.Out.cells(of2),
        out.eq.at(of1, of2, rf), out.eq.len(of1, of2, rf))
      out.eq.step1(ov1, ov2, rv)
    case Bk.Term.Typ{+x}:
      +ox1 = Mc.Img.go(x, ids, refs, p1, u1, a1)
      +ox2 = Mc.Img.go(x, ids, refs, p2, u2, a2)
      out.eq.step1(ox1, ox2, img.go.len_at(x, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl))
    case Bk.Term.Min{+x, +y}:
      +oy1 = Mc.Img.go(y, ids, refs, p1, u1, a1)
      +oy2 = Mc.Img.go(y, ids, refs, p2, u2, a2)
      +ry = img.go.len_at(y, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl)
      +ox1 = Mc.Img.go(x, ids, refs, p1, Mc.Img.Out.at(oy1), Mc.Img.Out.cells(oy1))
      +ox2 = Mc.Img.go(x, ids, refs, p2, Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy2))
      +rx = img.go.len_at(x, ids, refs, p1, p2, Mc.Img.Out.at(oy1), Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy1), Mc.Img.Out.cells(oy2),
        out.eq.at(oy1, oy2, ry), out.eq.len(oy1, oy2, ry))
      out.eq.step1(ox1, ox2, rx)
    case Bk.Term.All{_, +x, +y}:
      +oy1 = Mc.Img.go(y, ids, refs, p1, u1, a1)
      +oy2 = Mc.Img.go(y, ids, refs, p2, u2, a2)
      +ry = img.go.len_at(y, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl)
      +ox1 = Mc.Img.go(x, ids, refs, p1, Mc.Img.Out.at(oy1), Mc.Img.Out.cells(oy1))
      +ox2 = Mc.Img.go(x, ids, refs, p2, Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy2))
      +rx = img.go.len_at(x, ids, refs, p1, p2, Mc.Img.Out.at(oy1), Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy1), Mc.Img.Out.cells(oy2),
        out.eq.at(oy1, oy2, ry), out.eq.len(oy1, oy2, ry))
      out.eq.step1(ox1, ox2, rx)
    case Bk.Term.Lam{_, +f}:
      +of1 = Mc.Img.go(f, ids, refs, p1, u1, a1)
      +of2 = Mc.Img.go(f, ids, refs, p2, u2, a2)
      out.eq.step1(of1, of2, img.go.len_at(f, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl))
    case Bk.Term.App{_, +f, +x}:
      +ox1 = Mc.Img.go(x, ids, refs, p1, u1, a1)
      +ox2 = Mc.Img.go(x, ids, refs, p2, u2, a2)
      +rx = img.go.len_at(x, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl)
      +of1 = Mc.Img.go(f, ids, refs, p1, Mc.Img.Out.at(ox1), Mc.Img.Out.cells(ox1))
      +of2 = Mc.Img.go(f, ids, refs, p2, Mc.Img.Out.at(ox2), Mc.Img.Out.cells(ox2))
      +rf = img.go.len_at(f, ids, refs, p1, p2, Mc.Img.Out.at(ox1), Mc.Img.Out.at(ox2), Mc.Img.Out.cells(ox1), Mc.Img.Out.cells(ox2),
        out.eq.at(ox1, ox2, rx), out.eq.len(ox1, ox2, rx))
      out.eq.step1(of1, of2, rf)
    case Bk.Term.Sig{_, +x, +y}:
      +oy1 = Mc.Img.go(y, ids, refs, p1, u1, a1)
      +oy2 = Mc.Img.go(y, ids, refs, p2, u2, a2)
      +ry = img.go.len_at(y, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl)
      +ox1 = Mc.Img.go(x, ids, refs, p1, Mc.Img.Out.at(oy1), Mc.Img.Out.cells(oy1))
      +ox2 = Mc.Img.go(x, ids, refs, p2, Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy2))
      +rx = img.go.len_at(x, ids, refs, p1, p2, Mc.Img.Out.at(oy1), Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy1), Mc.Img.Out.cells(oy2),
        out.eq.at(oy1, oy2, ry), out.eq.len(oy1, oy2, ry))
      out.eq.step1(ox1, ox2, rx)
    case Bk.Term.Tup{+q, +x, +y}:
      %hu : OutEq(Mc.Img.go(Bk.Term.Tup{q, x, y}, ids, refs, p1, u1, a1), Mc.Img.go(Bk.Term.Tup{q, x, y}, ids, refs, p2, _, a2))
      +oy1 = Mc.Img.go(y, ids, refs, p1, u1, a1)
      +oy2 = Mc.Img.go(y, ids, refs, p2, u1, a2)
      +ry = img.go.len_at(y, ids, refs, p1, p2, u1, u1, a1, a2, {==}, hl)
      +ox1 = Mc.Img.go(x, ids, refs, p1, Mc.Img.Out.at(oy1), Mc.Img.Out.cells(oy1))
      +ox2 = Mc.Img.go(x, ids, refs, p2, Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy2))
      +rx = img.go.len_at(x, ids, refs, p1, p2, Mc.Img.Out.at(oy1), Mc.Img.Out.at(oy2), Mc.Img.Out.cells(oy1), Mc.Img.Out.cells(oy2),
        out.eq.at(oy1, oy2, ry), out.eq.len(oy1, oy2, ry))
      img.go.tup.eq(Mc.Img.fold(Bk.Term.Tup{q, x, y}), u1, a1, a2,
        a =>
          +oy = Mc.Img.go(y, ids, refs, p1, u1, a)
          +ox = Mc.Img.go(x, ids, refs, p1, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
          +dead = Bool.not(El.Quan.live(q))
          +v = (dead || Mc.Img.Out.value(ox)) && Mc.Img.Out.value(oy)
          +d = (dead || Mc.Img.Out.data(ox)) && Mc.Img.Out.data(oy)
          Mc.Img.node(U32.sub(Mc.Img.Out.at(ox), 1), Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d),
            U32.max(Mc.Img.Out.fv(ox), Mc.Img.Out.fv(oy)), Mc.Img.Out.at(ox), Mc.Img.Out.at(oy), v, d, Mc.Img.Out.cells(ox)),
        a =>
          +oy = Mc.Img.go(y, ids, refs, p2, u1, a)
          +ox = Mc.Img.go(x, ids, refs, p2, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
          +dead = Bool.not(El.Quan.live(q))
          +v = (dead || Mc.Img.Out.value(ox)) && Mc.Img.Out.value(oy)
          +d = (dead || Mc.Img.Out.data(ox)) && Mc.Img.Out.data(oy)
          Mc.Img.node(U32.sub(Mc.Img.Out.at(ox), 1), Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d),
            U32.max(Mc.Img.Out.fv(ox), Mc.Img.Out.fv(oy)), Mc.Img.Out.at(ox), Mc.Img.Out.at(oy), v, d, Mc.Img.Out.cells(ox)),
        hl, out.eq.step1(ox1, ox2, rx))
    case Bk.Term.Prj{+h}:
      +oh1 = Mc.Img.go(h, ids, refs, p1, u1, a1)
      +oh2 = Mc.Img.go(h, ids, refs, p2, u2, a2)
      out.eq.step1(oh1, oh2, img.go.len_at(h, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl))
    case Bk.Term.Enu{_}:
      (Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Cell, a1), List.length(&2, Cr.Cir.Cell, a2), hl),
       Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu))
    case Bk.Term.Lab{_}:
      (Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Cell, a1), List.length(&2, Cr.Cir.Cell, a2), hl),
       Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu))
    case Bk.Term.Mat{_, +h, +m}:
      +om1 = Mc.Img.go(m, ids, refs, p1, u1, a1)
      +om2 = Mc.Img.go(m, ids, refs, p2, u2, a2)
      +rm = img.go.len_at(m, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl)
      +oh1 = Mc.Img.go(h, ids, refs, p1, Mc.Img.Out.at(om1), Mc.Img.Out.cells(om1))
      +oh2 = Mc.Img.go(h, ids, refs, p2, Mc.Img.Out.at(om2), Mc.Img.Out.cells(om2))
      +rh = img.go.len_at(h, ids, refs, p1, p2, Mc.Img.Out.at(om1), Mc.Img.Out.at(om2), Mc.Img.Out.cells(om1), Mc.Img.Out.cells(om2),
        out.eq.at(om1, om2, rm), out.eq.len(om1, om2, rm))
      out.eq.step2(oh1, oh2, rh)
    case Bk.Term.Efq{}:
      (Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Cell, a1), List.length(&2, Cr.Cir.Cell, a2), hl),
       Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu))
    case Bk.Term.Eql{+x, +y, +z}:
      +oz1 = Mc.Img.go(z, ids, refs, p1, u1, a1)
      +oz2 = Mc.Img.go(z, ids, refs, p2, u2, a2)
      +rz = img.go.len_at(z, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl)
      +oy1 = Mc.Img.go(y, ids, refs, p1, Mc.Img.Out.at(oz1), Mc.Img.Out.cells(oz1))
      +oy2 = Mc.Img.go(y, ids, refs, p2, Mc.Img.Out.at(oz2), Mc.Img.Out.cells(oz2))
      +ry = img.go.len_at(y, ids, refs, p1, p2, Mc.Img.Out.at(oz1), Mc.Img.Out.at(oz2), Mc.Img.Out.cells(oz1), Mc.Img.Out.cells(oz2),
        out.eq.at(oz1, oz2, rz), out.eq.len(oz1, oz2, rz))
      +pfv1 = U32.max(Mc.Img.Out.fv(oy1), Mc.Img.Out.fv(oz1))
      +pfv2 = U32.max(Mc.Img.Out.fv(oy2), Mc.Img.Out.fv(oz2))
      +pc1 = Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, pfv1), Mc.Img.Out.at(oy1), Mc.Img.Out.at(oz1), Mc.Img.Out.cells(oy1))
      +pc2 = Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, pfv2), Mc.Img.Out.at(oy2), Mc.Img.Out.at(oz2), Mc.Img.Out.cells(oy2))
      +ox1 = Mc.Img.go(x, ids, refs, p1, U32.sub(Mc.Img.Out.at(oy1), 1), pc1)
      +ox2 = Mc.Img.go(x, ids, refs, p2, U32.sub(Mc.Img.Out.at(oy2), 1), pc2)
      +rx = img.go.len_at(x, ids, refs, p1, p2, U32.sub(Mc.Img.Out.at(oy1), 1), U32.sub(Mc.Img.Out.at(oy2), 1), pc1, pc2,
        Equal.cong(U32, U32, v => U32.sub(v, 1), Mc.Img.Out.at(oy1), Mc.Img.Out.at(oy2), out.eq.at(oy1, oy2, ry)),
        Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy1)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(oy2)), out.eq.len(oy1, oy2, ry)))
      out.eq.step1(ox1, ox2, rx)
    case Bk.Term.Rfl{}:
      (Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Cell, a1), List.length(&2, Cr.Cir.Cell, a2), hl),
       Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu))
    case Bk.Term.Rwt{+e, +p, +f}:
      +of1 = Mc.Img.go(f, ids, refs, p1, u1, a1)
      +of2 = Mc.Img.go(f, ids, refs, p2, u2, a2)
      +rf = img.go.len_at(f, ids, refs, p1, p2, u1, u2, a1, a2, hu, hl)
      +op1 = Mc.Img.go(p, ids, refs, p1, Mc.Img.Out.at(of1), Mc.Img.Out.cells(of1))
      +op2 = Mc.Img.go(p, ids, refs, p2, Mc.Img.Out.at(of2), Mc.Img.Out.cells(of2))
      +rp = img.go.len_at(p, ids, refs, p1, p2, Mc.Img.Out.at(of1), Mc.Img.Out.at(of2), Mc.Img.Out.cells(of1), Mc.Img.Out.cells(of2),
        out.eq.at(of1, of2, rf), out.eq.len(of1, of2, rf))
      +pfv1 = U32.max(Mc.Img.down(Mc.Img.Out.fv(op1), 2), Mc.Img.Out.fv(of1))
      +pfv2 = U32.max(Mc.Img.down(Mc.Img.Out.fv(op2), 2), Mc.Img.Out.fv(of2))
      +pc1 = Mc.Img.cell(Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv1), Mc.Img.Out.at(op1), Mc.Img.Out.at(of1), Mc.Img.Out.cells(op1))
      +pc2 = Mc.Img.cell(Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv2), Mc.Img.Out.at(op2), Mc.Img.Out.at(of2), Mc.Img.Out.cells(op2))
      +oe1 = Mc.Img.go(e, ids, refs, p1, U32.sub(Mc.Img.Out.at(op1), 1), pc1)
      +oe2 = Mc.Img.go(e, ids, refs, p2, U32.sub(Mc.Img.Out.at(op2), 1), pc2)
      +re = img.go.len_at(e, ids, refs, p1, p2, U32.sub(Mc.Img.Out.at(op1), 1), U32.sub(Mc.Img.Out.at(op2), 1), pc1, pc2,
        Equal.cong(U32, U32, v => U32.sub(v, 1), Mc.Img.Out.at(op1), Mc.Img.Out.at(op2), out.eq.at(op1, op2, rp)),
        Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(op1)), List.length(&2, Cr.Cir.Cell, Mc.Img.Out.cells(op2)), out.eq.len(op1, op2, rp)))
      out.eq.step1(oe1, oe2, re)

def img.bodies.go.len_eq(
  ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie,
  +p1: Mc.Img.Trie, +p2: Mc.Img.Trie, +a1: List<&2, Cr.Cir.Cell>, +a2: List<&2, Cr.Cir.Cell>,
  +hl: {List.length(&2, Cr.Cir.Cell, a1) == List.length(&2, Cr.Cir.Cell, a2) : Nat}
) -> {List.length(&2, Cr.Cir.Cell, Mc.Img.bodies.go(ds, es, ids, refs, p1, a1)) ==
      List.length(&2, Cr.Cir.Cell, Mc.Img.bodies.go(ds, es, ids, refs, p2, a2)) : Nat}:
  match ds es:
    case Con{Bk.Def{_, _, +v, _}, rds} Con{Mc.Img.Def{_, _, +upto}, res}:
      +o1 = Mc.Img.go(v, ids, refs, p1, upto, a1)
      +o2 = Mc.Img.go(v, ids, refs, p2, upto, a2)
      +lv = out.eq.len(o1, o2, img.go.len_at(v, ids, refs, p1, p2, upto, upto, a1, a2, {==}, hl))
      img.bodies.go.len_eq(rds, res, ids, refs, p1, p2, Mc.Img.Out.cells(o1), Mc.Img.Out.cells(o2), lv)
    case Nil{} _:
      hl
    case Con{_, _} Nil{}:
      hl

def img.prefix.len_eq(
  +m: U32, +a1: List<&2, Cr.Cir.Cell>, +a2: List<&2, Cr.Cir.Cell>,
  +hl: {List.length(&2, Cr.Cir.Cell, a1) == List.length(&2, Cr.Cir.Cell, a2) : Nat}
) -> {List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(m, a1)) ==
      List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(m, a2)) : Nat}:
  +e1 = ImgS.prefix_len(m, a1)
  +e2 = ImgS.prefix_len(m, a2)
  +em = Equal.cong(Nat, Nat, v => Nat.add(307n, v), List.length(&2, Cr.Cir.Cell, a1), List.length(&2, Cr.Cir.Cell, a2), hl)
  Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(m, a1)),
    Nat.add(307n, List.length(&2, Cr.Cir.Cell, a1)),
    List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(m, a2)),
    e1,
    Equal.trans(Nat, Nat.add(307n, List.length(&2, Cr.Cir.Cell, a1)),
      Nat.add(307n, List.length(&2, Cr.Cir.Cell, a2)),
      List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(m, a2)),
      em,
      Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(m, a2)), Nat.add(307n, List.length(&2, Cr.Cir.Cell, a2)), e2)))

def compile.done.cells_len(
  +ds: List<&2, Bk.Def>, +es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie,
  +prims: Mc.Img.Trie, res: C.Cg.LoopAcc
) -> {List.length(&2, Cr.Cir.Cell, S.Result.cells(C.Cg.compile.done(ds, es, ids, refs, res))) ==
      List.length(&2, Cr.Cir.Cell, Mc.Img.prefix(Mc.Img.trie.find(refs, Pg.Program.name.main()), Mc.Img.bodies(ds, es, ids, refs, prims))) : Nat}:
  match res:
    case C.Cg.LoopAcc{_, _, _, _, +meta, _}:
      +hb = img.bodies.go.len_eq(
        List.reverse(&2, Bk.Def, ds), List.reverse(&2, Mc.Img.Def, es), ids, refs, meta, prims, Nil{}, Nil{}, {==})
      img.prefix.len_eq(Mc.Img.trie.find(refs, Pg.Program.name.main()),
        Mc.Img.bodies(ds, es, ids, refs, meta), Mc.Img.bodies(ds, es, ids, refs, prims), hb)

# Theorem: Codegen preserves the exact number of image cells of Mc.Img.cells(ds)
def cg.cells.len(+ds: List<&2, Bk.Def>) ->
  {List.length(&2, Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))) ==
   List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)) : Nat}:
  +es = Mc.Img.defs(ds, Mc.I.book())
  +ids = Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})
  +refs = Mc.Img.refs(es, Mc.Img.Trie.none{})
  +rc = C.Cg.ref_scan.defs(ds, es, Mc.Img.Trie.none{})
  +prims = Mc.Img.prims(ds, refs)
  +consts = C.Cg.consts.go(ds, es, Mc.Img.Trie.none{})
  +res = C.Cg.compile_defs(ds, es, ids, refs, rc, consts, C.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}})
  compile.done.cells_len(ds, es, ids, refs, prims, res)

# Corollary: Codegen's image cells also satisfy img.small.nat (< 2^26 cells)
def cg.img.small(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool}
) -> {Nat.is_lt(List.length(&2, Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))), U32.to_nat(67108864)) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))),
    List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), cg.cells.len(ds)) :
    {Nat.is_lt(_, U32.to_nat(67108864)) == True{} : Bool}
  ImgS.img.small.nat(p, ds, rd, small)

# 3. Bit-packing round-trips (Cg.pack_info & Cg.pack_meta)
# --------------------------------------------------------

def u32.shln_zero(+n: Nat) -> {U32.shln(0, n) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(U32, U32.shln(0, p), 0, u32.shln_zero(p)) : {U32.shl(_) == 0 : U32}
      {==}

def u32.shrn_zero(+n: Nat) -> {U32.shrn(0, n) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(U32, U32.shrn(0, p), 0, u32.shrn_zero(p)) : {U32.shr(_) == 0 : U32}
      {==}

def u32.shln_add(+a: U32, +m: Nat, +n: Nat) -> {U32.shln(U32.shln(a, m), n) == U32.shln(a, Nat.add(m, n)) : U32}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(U32, U32.shln(U32.shl(U32.shln(a, p)), n), U32.shl(U32.shln(U32.shln(a, p), n)), Hi.mask.shln_shl(U32.shln(a, p), n)) :
        {_ == U32.shln(a, 1n+Nat.add(p, n)) : U32}
      Equal.cong(U32, U32, U32.shl, U32.shln(U32.shln(a, p), n), U32.shln(a, Nat.add(p, n)), u32.shln_add(a, p, n))

def u32.and_shl_zero(+a: U32, +n: Nat, +m: U32, h: {U32.shrn(m, n) == 0 : U32}) -> {U32.and(U32.shln(a, n), m) == 0 : U32}:
  %Equal.sym(U32, U32.and(U32.shln(a, n), m), U32.shln(U32.and(a, U32.shrn(m, n)), n), Hs.mask.and_shl(a, n, m)) : {_ == 0 : U32}
  %Equal.sym(U32, U32.shrn(m, n), 0, h) : {U32.shln(U32.and(a, _), n) == 0 : U32}
  %Equal.sym(U32, U32.and(a, 0), 0, Hs.mask.and_zero(a)) : {U32.shln(_, n) == 0 : U32}
  u32.shln_zero(n)

def u32.shr_shl_hi_zero(+a: U32, +k: Nat, +n: Nat, +m: U32, hm: {U32.shrn(m, n) == 0 : U32}) ->
  {U32.and(U32.shrn(U32.shln(a, Nat.add(n, k)), k), m) == 0 : U32}:
  +all = U32.shrn(4294967295, k)
  %u32.shln_add(a, n, k) : {U32.and(U32.shrn(_, k), m) == 0 : U32}
  %Equal.sym(U32, U32.shrn(U32.shln(U32.shln(a, n), k), k), U32.and(U32.shln(a, n), all), Hs.mask.shr_shl(U32.shln(a, n), k)) : {U32.and(_, m) == 0 : U32}
  %Equal.sym(U32, U32.and(U32.and(U32.shln(a, n), all), m), U32.and(U32.shln(a, n), U32.and(all, m)), Hs.mask.and_and(U32.shln(a, n), all, m)) : {_ == 0 : U32}
  %Equal.sym(U32, U32.and(U32.shln(a, n), U32.and(all, m)), U32.shln(U32.and(a, U32.shrn(U32.and(all, m), n)), n), Hs.mask.and_shl(a, n, U32.and(all, m))) : {_ == 0 : U32}
  %Equal.sym(U32, U32.shrn(U32.and(all, m), n), U32.and(U32.shrn(all, n), U32.shrn(m, n)), Hs.mask.shr_and(all, m, n)) : {U32.shln(U32.and(a, _), n) == 0 : U32}
  %Equal.sym(U32, U32.shrn(m, n), 0, hm) : {U32.shln(U32.and(a, U32.and(U32.shrn(all, n), _)), n) == 0 : U32}
  %Equal.sym(U32, U32.and(U32.shrn(all, n), 0), 0, Hs.mask.and_zero(U32.shrn(all, n))) : {U32.shln(U32.and(a, _), n) == 0 : U32}
  %Equal.sym(U32, U32.and(a, 0), 0, Hs.mask.and_zero(a)) : {U32.shln(_, n) == 0 : U32}
  u32.shln_zero(n)

def u32.and_pick_zero(b: Bool, +x: U32, +m: U32, hx: {U32.and(x, m) == 0 : U32}) ->
  {U32.and(Bool.pick(U32, b, x, 0), m) == 0 : U32}:
  match b:
    case True{}:
      hx
    case False{}:
      Hs.mask.zero_and(m)

def u32.shr_pick_and_zero(b: Bool, +x: U32, +s: Nat, +m: U32, hx: {U32.and(U32.shrn(x, s), m) == 0 : U32}) ->
  {U32.and(U32.shrn(Bool.pick(U32, b, x, 0), s), m) == 0 : U32}:
  match b:
    case True{}:
      hx
    case False{}:
      %Equal.sym(U32, U32.shrn(0, s), 0, u32.shrn_zero(s)) : {U32.and(_, m) == 0 : U32}
      Hs.mask.zero_and(m)

def u32.and_or_zero_r(+a: U32, +b: U32, +m: U32, hb: {U32.and(b, m) == 0 : U32}) ->
  {U32.and(U32.or(a, b), m) == U32.and(a, m) : U32}:
  %Equal.sym(U32, U32.and(U32.or(a, b), m), U32.or(U32.and(a, m), U32.and(b, m)), Hs.mask.and_or(a, b, m)) : {_ == U32.and(a, m) : U32}
  %Equal.sym(U32, U32.and(b, m), 0, hb) : {U32.or(U32.and(a, m), _) == U32.and(a, m) : U32}
  Hs.mask.or_zero(U32.and(a, m))

def u32.and_or_zero_both(+a: U32, +b: U32, +m: U32, ha: {U32.and(a, m) == 0 : U32}, hb: {U32.and(b, m) == 0 : U32}) ->
  {U32.and(U32.or(a, b), m) == 0 : U32}:
  %Equal.sym(U32, U32.and(U32.or(a, b), m), U32.and(a, m), u32.and_or_zero_r(a, b, m, hb)) : {_ == 0 : U32}
  ha

def u32.shr_and_or_zero_r(+a: U32, +b: U32, +s: Nat, +m: U32, hb: {U32.and(U32.shrn(b, s), m) == 0 : U32}) ->
  {U32.and(U32.shrn(U32.or(a, b), s), m) == U32.and(U32.shrn(a, s), m) : U32}:
  %Equal.sym(U32, U32.shrn(U32.or(a, b), s), U32.or(U32.shrn(a, s), U32.shrn(b, s)), Hs.mask.shr_or(a, b, s)) : {U32.and(_, m) == U32.and(U32.shrn(a, s), m) : U32}
  u32.and_or_zero_r(U32.shrn(a, s), U32.shrn(b, s), m, hb)

def u32.shr_and_or_zero_both(+a: U32, +b: U32, +s: Nat, +m: U32,
  ha: {U32.and(U32.shrn(a, s), m) == 0 : U32}, hb: {U32.and(U32.shrn(b, s), m) == 0 : U32}) ->
  {U32.and(U32.shrn(U32.or(a, b), s), m) == 0 : U32}:
  %Equal.sym(U32, U32.and(U32.shrn(U32.or(a, b), s), m), U32.and(U32.shrn(a, s), m), u32.shr_and_or_zero_r(a, b, s, m, hb)) : {_ == 0 : U32}
  ha

def nat.ar_u32_to_nat(+ar: Nat, h1: {Nat.is_ge(ar, 1n) == True{} : Bool}, h4: {Nat.is_le(ar, 4n) == True{} : Bool}) ->
  {U32.to_nat(U32.and(U32.from_nat(ar), 7)) == ar : Nat}:
  match ar:
    case 0n:
      ft({U32.to_nat(U32.and(U32.from_nat(0n), 7)) == 0n : Nat}, h1)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n+p:
      ft({U32.to_nat(U32.and(U32.from_nat(5n+p), 7)) == 5n+p : Nat}, h4)

def pack_info.id(
  +id: U32, +ar: Nat, +qm: U32, +dp: U32, +pv: Bool, +hnt: Bool,
  hid: {U32.is_lt(id, 8192) == True{} : Bool}
) -> {C.Cg.info.id(C.Cg.pack_info(id, ar, qm, dp, pv, hnt)) == id : U32}:
  +s_ar = U32.shln(U32.from_nat(ar), 13n)
  +s_qm = U32.shln(qm, 16n)
  +s_dp = U32.shln(dp, 22n)
  +p_pv = Bool.pick(U32, pv, 67108864, 0)
  +p_nt = Bool.pick(U32, hnt, 134217728, 0)
  +h4 = u32.and_or_zero_both(p_pv, p_nt, 8191, u32.and_pick_zero(pv, 67108864, 8191, {==}), u32.and_pick_zero(hnt, 134217728, 8191, {==}))
  +h3 = u32.and_or_zero_both(s_dp, U32.or(p_pv, p_nt), 8191, u32.and_shl_zero(dp, 22n, 8191, {==}), h4)
  +h2 = u32.and_or_zero_both(s_qm, U32.or(s_dp, U32.or(p_pv, p_nt)), 8191, u32.and_shl_zero(qm, 16n, 8191, {==}), h3)
  +h1 = u32.and_or_zero_both(s_ar, U32.or(s_qm, U32.or(s_dp, U32.or(p_pv, p_nt))), 8191, u32.and_shl_zero(U32.from_nat(ar), 13n, 8191, {==}), h2)
  Equal.trans(U32, C.Cg.info.id(C.Cg.pack_info(id, ar, qm, dp, pv, hnt)), U32.and(id, 8191), id,
    u32.and_or_zero_r(id, U32.or(s_ar, U32.or(s_qm, U32.or(s_dp, U32.or(p_pv, p_nt)))), 8191, h1),
    Hs.mask.and_low(id, 13n, hid))

def pack_info.arity.shr(
  +id: U32, +ar: Nat, +qm: U32, +dp: U32, +pv: Bool, +hnt: Bool,
  hid: {U32.is_lt(id, 8192) == True{} : Bool}
) -> {U32.and(U32.shrn(C.Cg.pack_info(id, ar, qm, dp, pv, hnt), 13n), 7) == U32.and(U32.from_nat(ar), 7) : U32}:
  +s_ar = U32.shln(U32.from_nat(ar), 13n)
  +s_qm = U32.shln(qm, 16n)
  +s_dp = U32.shln(dp, 22n)
  +p_pv = Bool.pick(U32, pv, 67108864, 0)
  +p_nt = Bool.pick(U32, hnt, 134217728, 0)
  +r_hi = U32.or(s_qm, U32.or(s_dp, U32.or(p_pv, p_nt)))
  +h4 = u32.shr_and_or_zero_both(p_pv, p_nt, 13n, 7, u32.shr_pick_and_zero(pv, 67108864, 13n, 7, {==}), u32.shr_pick_and_zero(hnt, 134217728, 13n, 7, {==}))
  +h3 = u32.shr_and_or_zero_both(s_dp, U32.or(p_pv, p_nt), 13n, 7, u32.shr_shl_hi_zero(dp, 13n, 9n, 7, {==}), h4)
  +h2 = u32.shr_and_or_zero_both(s_qm, U32.or(s_dp, U32.or(p_pv, p_nt)), 13n, 7, u32.shr_shl_hi_zero(qm, 13n, 3n, 7, {==}), h3)
  %Equal.sym(U32, U32.shrn(U32.or(id, U32.or(s_ar, r_hi)), 13n), U32.or(U32.shrn(id, 13n), U32.shrn(U32.or(s_ar, r_hi), 13n)),
    Hs.mask.shr_or(id, U32.or(s_ar, r_hi), 13n)) : {U32.and(_, 7) == U32.and(U32.from_nat(ar), 7) : U32}
  %Equal.sym(U32, U32.shrn(id, 13n), 0, Hs.mask.shr_low(id, 13n, hid)) :
    {U32.and(U32.or(_, U32.shrn(U32.or(s_ar, r_hi), 13n)), 7) == U32.and(U32.from_nat(ar), 7) : U32}
  %Equal.sym(U32, U32.or(0, U32.shrn(U32.or(s_ar, r_hi), 13n)), U32.shrn(U32.or(s_ar, r_hi), 13n),
    Hs.mask.zero_or(U32.shrn(U32.or(s_ar, r_hi), 13n))) : {U32.and(_, 7) == U32.and(U32.from_nat(ar), 7) : U32}
  %Equal.sym(U32, U32.and(U32.shrn(U32.or(s_ar, r_hi), 13n), 7), U32.and(U32.shrn(s_ar, 13n), 7),
    u32.shr_and_or_zero_r(s_ar, r_hi, 13n, 7, h2)) : {_ == U32.and(U32.from_nat(ar), 7) : U32}
  %Equal.sym(U32, U32.shrn(s_ar, 13n), U32.and(U32.from_nat(ar), U32.shrn(4294967295, 13n)),
    Hs.mask.shr_shl(U32.from_nat(ar), 13n)) : {U32.and(_, 7) == U32.and(U32.from_nat(ar), 7) : U32}
  %Equal.sym(U32, U32.and(U32.and(U32.from_nat(ar), U32.shrn(4294967295, 13n)), 7),
    U32.and(U32.from_nat(ar), U32.and(U32.shrn(4294967295, 13n), 7)),
    Hs.mask.and_and(U32.from_nat(ar), U32.shrn(4294967295, 13n), 7)) : {_ == U32.and(U32.from_nat(ar), 7) : U32}
  {==}

def pack_info.arity(
  +id: U32, +ar: Nat, +qm: U32, +dp: U32, +pv: Bool, +hnt: Bool,
  hid: {U32.is_lt(id, 8192) == True{} : Bool},
  h1: {Nat.is_ge(ar, 1n) == True{} : Bool},
  h4: {Nat.is_le(ar, 4n) == True{} : Bool}
) -> {C.Cg.info.arity(C.Cg.pack_info(id, ar, qm, dp, pv, hnt)) == ar : Nat}:
  %Equal.sym(U32, U32.and(U32.shrn(C.Cg.pack_info(id, ar, qm, dp, pv, hnt), 13n), 7), U32.and(U32.from_nat(ar), 7),
    pack_info.arity.shr(id, ar, qm, dp, pv, hnt, hid)) : {U32.to_nat(_) == ar : Nat}
  nat.ar_u32_to_nat(ar, h1, h4)

def pack_info.arity_low(ar: Nat, h4: {Nat.is_le(ar, 4n) == True{} : Bool}) ->
  {U32.shrn(U32.shln(U32.from_nat(ar), 13n), 16n) == 0 : U32}:
  match ar:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n+p:
      ft({U32.shrn(U32.shln(U32.from_nat(5n+p), 13n), 16n) == 0 : U32}, h4)

def pack_info.qmask(
  +id: U32, +ar: Nat, +qm: U32, +dp: U32, +pv: Bool, +hnt: Bool,
  hid: {U32.is_lt(id, 8192) == True{} : Bool},
  h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  hqm: {U32.is_lt(qm, 16) == True{} : Bool}
) -> {C.Cg.info.qmask(C.Cg.pack_info(id, ar, qm, dp, pv, hnt)) == qm : U32}:
  +sa = U32.shln(U32.from_nat(ar), 13n)
  +sq = U32.shln(qm, 16n)
  +sd = U32.shln(dp, 22n)
  +p = Bool.pick(U32, pv, 67108864, 0)
  +nt = Bool.pick(U32, hnt, 134217728, 0)
  +hi = U32.or(sd, U32.or(p, nt))
  +qhi = U32.or(sq, hi)
  +lo = U32.or(sa, qhi)
  +flags = u32.shr_and_or_zero_both(p, nt, 16n, 63,
    u32.shr_pick_and_zero(pv, 67108864, 16n, 63, {==}), u32.shr_pick_and_zero(hnt, 134217728, 16n, 63, {==}))
  +hd = u32.shr_and_or_zero_both(sd, U32.or(p, nt), 16n, 63, u32.shr_shl_hi_zero(dp, 16n, 6n, 63, {==}), flags)
  +ei = Equal.cong(U32, U32, z => U32.shrn(z, 3n), U32.shrn(id, 13n), 0, Hs.mask.shr_low(id, 13n, hid))
  +ea = pack_info.arity_low(ar, h4)
  +eq = Hs.mask.and_low(qm, 4n, hqm)
  %Equal.sym(U32, U32.shrn(U32.or(id, lo), 16n), U32.or(U32.shrn(id, 16n), U32.shrn(lo, 16n)),
    Hs.mask.shr_or(id, lo, 16n)) : {U32.and(_, 63) == qm : U32}
  %Equal.sym(U32, U32.shrn(id, 16n), 0, ei) : {U32.and(U32.or(_, U32.shrn(lo, 16n)), 63) == qm : U32}
  %Equal.sym(U32, U32.or(0, U32.shrn(lo, 16n)), U32.shrn(lo, 16n), Hs.mask.zero_or(U32.shrn(lo, 16n))) :
    {U32.and(_, 63) == qm : U32}
  %Equal.sym(U32, U32.shrn(lo, 16n), U32.or(U32.shrn(sa, 16n), U32.shrn(qhi, 16n)),
    Hs.mask.shr_or(sa, qhi, 16n)) : {U32.and(_, 63) == qm : U32}
  %Equal.sym(U32, U32.shrn(sa, 16n), 0, ea) : {U32.and(U32.or(_, U32.shrn(qhi, 16n)), 63) == qm : U32}
  %Equal.sym(U32, U32.or(0, U32.shrn(qhi, 16n)), U32.shrn(qhi, 16n), Hs.mask.zero_or(U32.shrn(qhi, 16n))) :
    {U32.and(_, 63) == qm : U32}
  %Equal.sym(U32, U32.and(U32.shrn(qhi, 16n), 63), U32.and(U32.shrn(sq, 16n), 63),
    u32.shr_and_or_zero_r(sq, hi, 16n, 63, hd)) : {_ == qm : U32}
  %Equal.sym(U32, U32.shrn(sq, 16n), U32.and(qm, 65535), Hs.mask.shr_shl(qm, 16n)) : {U32.and(_, 63) == qm : U32}
  %Equal.sym(U32, U32.and(U32.and(qm, 65535), 63), U32.and(qm, 63), Hs.mask.and_and(qm, 65535, 63)) : {_ == qm : U32}
  %eq : {U32.and(_, 63) == qm : U32}
  Equal.trans(U32, U32.and(U32.and(qm, 15), 63), U32.and(qm, 15), qm, Hs.mask.and_and(qm, 15, 63), eq)

def pack_meta.prim(+id: U32, +ar: Nat, +qm: U32) -> {U32.and(C.Cg.pack_meta(id, ar, qm), 255) == 0 : U32}:
  +s_id = U32.shln(id, 8n)
  +s_ar = U32.shln(U32.from_nat(ar), 21n)
  +s_qm = U32.shln(qm, 24n)
  +h2 = u32.and_or_zero_both(s_ar, s_qm, 255, u32.and_shl_zero(U32.from_nat(ar), 21n, 255, {==}), u32.and_shl_zero(qm, 24n, 255, {==}))
  u32.and_or_zero_both(s_id, U32.or(s_ar, s_qm), 255, u32.and_shl_zero(id, 8n, 255, {==}), h2)

def pack_meta.id(
  +id: U32, +ar: Nat, +qm: U32,
  hid: {U32.is_lt(id, 8192) == True{} : Bool}
) -> {U32.and(U32.shrn(C.Cg.pack_meta(id, ar, qm), 8n), 8191) == id : U32}:
  +s_id = U32.shln(id, 8n)
  +s_ar = U32.shln(U32.from_nat(ar), 21n)
  +s_qm = U32.shln(qm, 24n)
  +h2 = u32.shr_and_or_zero_both(s_ar, s_qm, 8n, 8191,
    u32.shr_shl_hi_zero(U32.from_nat(ar), 8n, 13n, 8191, {==}),
    u32.shr_shl_hi_zero(qm, 8n, 16n, 8191, {==}))
  %Equal.sym(U32, U32.and(U32.shrn(U32.or(s_id, U32.or(s_ar, s_qm)), 8n), 8191), U32.and(U32.shrn(s_id, 8n), 8191),
    u32.shr_and_or_zero_r(s_id, U32.or(s_ar, s_qm), 8n, 8191, h2)) : {_ == id : U32}
  %Equal.sym(U32, U32.shrn(s_id, 8n), U32.and(id, U32.shrn(4294967295, 8n)), Hs.mask.shr_shl(id, 8n)) : {U32.and(_, 8191) == id : U32}
  %Equal.sym(U32, U32.and(U32.and(id, U32.shrn(4294967295, 8n)), 8191),
    U32.and(id, U32.and(U32.shrn(4294967295, 8n), 8191)),
    Hs.mask.and_and(id, U32.shrn(4294967295, 8n), 8191)) : {_ == id : U32}
  Hs.mask.and_low(id, 13n, hid)

# 4. Static-analysis soundness: Cg.takes_term, Cg.is_closed_val, Cg.sig.go
# ------------------------------------------------------------------------

def takes_term.eq(t: Bk.Term) -> {C.Cg.takes_term(t) == El.Term.takes(t) : Bool}:
  match t:
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def closed_val.vals(+ds: List<&2, Bk.Def>, +t: Bk.Term, +h: {C.Cg.is_closed_val(t) == True{} : Bool}) ->
  {El.Eval.vals(ds, t, False{}) == True{} : Bool}:
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Tup{q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          ft({El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, False{}) == True{} : Bool}, h)
        case Bk.Quan.Q1{}:
          +ha = closed_val.vals(ds, a, and.l(C.Cg.is_closed_val(a), C.Cg.is_closed_val(b), h))
          +hb = closed_val.vals(ds, b, and.r(C.Cg.is_closed_val(a), C.Cg.is_closed_val(b), h))
          and.both(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), ha, hb)
        case Bk.Quan.Q2{}:
          +ha = closed_val.vals(ds, a, and.l(C.Cg.is_closed_val(a), C.Cg.is_closed_val(b), h))
          +hb = closed_val.vals(ds, b, and.r(C.Cg.is_closed_val(a), C.Cg.is_closed_val(b), h))
          and.both(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), ha, hb)
    case Bk.Term.Var{i}:
      ft({El.Eval.vals(ds, Bk.Term.Var{i}, False{}) == True{} : Bool}, h)
    case Bk.Term.Ref{k}:
      ft({El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == True{} : Bool}, h)
    case Bk.Term.Ann{x, y}:
      ft({El.Eval.vals(ds, Bk.Term.Ann{x, y}, False{}) == True{} : Bool}, h)
    case Bk.Term.Let{q, v, f}:
      ft({El.Eval.vals(ds, Bk.Term.Let{q, v, f}, False{}) == True{} : Bool}, h)
    case Bk.Term.Typ{x}:
      ft({El.Eval.vals(ds, Bk.Term.Typ{x}, False{}) == True{} : Bool}, h)
    case Bk.Term.Min{x, y}:
      ft({El.Eval.vals(ds, Bk.Term.Min{x, y}, False{}) == True{} : Bool}, h)
    case Bk.Term.All{q, x, y}:
      ft({El.Eval.vals(ds, Bk.Term.All{q, x, y}, False{}) == True{} : Bool}, h)
    case Bk.Term.Lam{q, f}:
      ft({El.Eval.vals(ds, Bk.Term.Lam{q, f}, False{}) == True{} : Bool}, h)
    case Bk.Term.App{q, f, x}:
      ft({El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}, h)
    case Bk.Term.Sig{q, x, y}:
      ft({El.Eval.vals(ds, Bk.Term.Sig{q, x, y}, False{}) == True{} : Bool}, h)
    case Bk.Term.Prj{x}:
      ft({El.Eval.vals(ds, Bk.Term.Prj{x}, False{}) == True{} : Bool}, h)
    case Bk.Term.Mat{k, g, m}:
      ft({El.Eval.vals(ds, Bk.Term.Mat{k, g, m}, False{}) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      ft({El.Eval.vals(ds, Bk.Term.Efq{}, False{}) == True{} : Bool}, h)
    case Bk.Term.Eql{x, y, z}:
      ft({El.Eval.vals(ds, Bk.Term.Eql{x, y, z}, False{}) == True{} : Bool}, h)
    case Bk.Term.Rwt{e, p, f}:
      ft({El.Eval.vals(ds, Bk.Term.Rwt{e, p, f}, False{}) == True{} : Bool}, h)

def closed_val.subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +h: {C.Cg.is_closed_val(t) == True{} : Bool}) ->
  {El.Term.subst(t, e, d) == t : Bk.Term}:
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Tup{q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          ft({El.Term.subst(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, e, d) == Bk.Term.Tup{Bk.Quan.Q0{}, a, b} : Bk.Term}, h)
        case Bk.Quan.Q1{}:
          +ha = closed_val.subst(a, e, d, and.l(C.Cg.is_closed_val(a), C.Cg.is_closed_val(b), h))
          +hb = closed_val.subst(b, e, d, and.r(C.Cg.is_closed_val(a), C.Cg.is_closed_val(b), h))
          %Equal.sym(Bk.Term, El.Term.subst(a, e, d), a, ha) : {Bk.Term.Tup{Bk.Quan.Q1{}, _, El.Term.subst(b, e, d)} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
          Equal.cong(Bk.Term, Bk.Term, v => Bk.Term.Tup{Bk.Quan.Q1{}, a, v}, El.Term.subst(b, e, d), b, hb)
        case Bk.Quan.Q2{}:
          +ha = closed_val.subst(a, e, d, and.l(C.Cg.is_closed_val(a), C.Cg.is_closed_val(b), h))
          +hb = closed_val.subst(b, e, d, and.r(C.Cg.is_closed_val(a), C.Cg.is_closed_val(b), h))
          %Equal.sym(Bk.Term, El.Term.subst(a, e, d), a, ha) : {Bk.Term.Tup{Bk.Quan.Q2{}, _, El.Term.subst(b, e, d)} == Bk.Term.Tup{Bk.Quan.Q2{}, a, b} : Bk.Term}
          Equal.cong(Bk.Term, Bk.Term, v => Bk.Term.Tup{Bk.Quan.Q2{}, a, v}, El.Term.subst(b, e, d), b, hb)
    case Bk.Term.Var{i}:
      ft({El.Term.subst(Bk.Term.Var{i}, e, d) == Bk.Term.Var{i} : Bk.Term}, h)
    case Bk.Term.Ref{k}:
      ft({El.Term.subst(Bk.Term.Ref{k}, e, d) == Bk.Term.Ref{k} : Bk.Term}, h)
    case Bk.Term.Ann{x, y}:
      ft({El.Term.subst(Bk.Term.Ann{x, y}, e, d) == Bk.Term.Ann{x, y} : Bk.Term}, h)
    case Bk.Term.Let{q, v, f}:
      ft({El.Term.subst(Bk.Term.Let{q, v, f}, e, d) == Bk.Term.Let{q, v, f} : Bk.Term}, h)
    case Bk.Term.Typ{x}:
      ft({El.Term.subst(Bk.Term.Typ{x}, e, d) == Bk.Term.Typ{x} : Bk.Term}, h)
    case Bk.Term.Min{x, y}:
      ft({El.Term.subst(Bk.Term.Min{x, y}, e, d) == Bk.Term.Min{x, y} : Bk.Term}, h)
    case Bk.Term.All{q, x, y}:
      ft({El.Term.subst(Bk.Term.All{q, x, y}, e, d) == Bk.Term.All{q, x, y} : Bk.Term}, h)
    case Bk.Term.Lam{q, f}:
      ft({El.Term.subst(Bk.Term.Lam{q, f}, e, d) == Bk.Term.Lam{q, f} : Bk.Term}, h)
    case Bk.Term.App{q, f, x}:
      ft({El.Term.subst(Bk.Term.App{q, f, x}, e, d) == Bk.Term.App{q, f, x} : Bk.Term}, h)
    case Bk.Term.Sig{q, x, y}:
      ft({El.Term.subst(Bk.Term.Sig{q, x, y}, e, d) == Bk.Term.Sig{q, x, y} : Bk.Term}, h)
    case Bk.Term.Prj{x}:
      ft({El.Term.subst(Bk.Term.Prj{x}, e, d) == Bk.Term.Prj{x} : Bk.Term}, h)
    case Bk.Term.Mat{k, g, m}:
      ft({El.Term.subst(Bk.Term.Mat{k, g, m}, e, d) == Bk.Term.Mat{k, g, m} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      ft({El.Term.subst(Bk.Term.Efq{}, e, d) == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{x, y, z}:
      ft({El.Term.subst(Bk.Term.Eql{x, y, z}, e, d) == Bk.Term.Eql{x, y, z} : Bk.Term}, h)
    case Bk.Term.Rwt{e0, p, f}:
      ft({El.Term.subst(Bk.Term.Rwt{e0, p, f}, e, d) == Bk.Term.Rwt{e0, p, f} : Bk.Term}, h)

# Signature bounds: Cg.sig.go always produces arity in 1..4 and qmask < 16

def u32.bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def u32.unbox(+a: Word(32n), +b: Word(32n), h: {U32{a} == U32{b} : U32}) -> {a == b : Word(32n)}:
  Equal.cong(U32, Word(32n), u32.bits, U32{a}, U32{b}, h)

def whead(+n: Nat, w: Word(1n+n)) -> Bool:
  match w:
    case WCon{x, _}:
      x

def wtail(+n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{_, t}:
      t

def wpad_eq(+n: Nat, +a: Word(n), +b: Word(n), +h: {Word.shr.pad(n, a) == Word.shr.pad(n, b) : Word(1n+n)}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{ha, ta} WCon{hb, tb}:
          +eh = Equal.cong(Word(2n+p), Bool, whead(1n+p), Word.shr.pad(1n+p, WCon{ha, ta}), Word.shr.pad(1n+p, WCon{hb, tb}), h)
          +et = wpad_eq(p, ta, tb, Equal.cong(Word(2n+p), Word(1n+p), wtail(1n+p), Word.shr.pad(1n+p, WCon{ha, ta}), Word.shr.pad(1n+p, WCon{hb, tb}), h))
          %Equal.sym(Bool, ha, hb, eh) : {WCon{_, ta} == WCon{hb, tb} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), t => WCon{hb, t}, ta, tb, et)

def wpad_zero(+n: Nat) -> {Word.shr.pad(n, Word.zero(n)) == Word.zero(1n+n) : Word(1n+n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Word(1n+p), Word(2n+p), t => WCon{False{}, t}, Word.shr.pad(p, Word.zero(p)), Word.zero(1n+p), wpad_zero(p))

def u32.shr4_hi_zero(
  +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +hi: Word(28n),
  h: {U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, hi}}}}}, 4n) == 0 : U32}
) -> {hi == Word.zero(28n) : Word(28n)}:
  +p1 = Word.shr.pad(28n, hi)
  +p2 = Word.shr.pad(29n, p1)
  +p3 = Word.shr.pad(30n, p2)
  +p4 = Word.shr.pad(31n, p3)
  +e0 : {p4 == Word.zero(32n) : Word(32n)} = u32.unbox(p4, Word.zero(32n), h)
  +e1 = wpad_eq(31n, p3, Word.zero(31n),
    Equal.trans(Word(32n), p4, Word.zero(32n), Word.shr.pad(31n, Word.zero(31n)), e0,
      Equal.sym(Word(32n), Word.shr.pad(31n, Word.zero(31n)), Word.zero(32n), wpad_zero(31n))))
  +e2 = wpad_eq(30n, p2, Word.zero(30n),
    Equal.trans(Word(31n), p3, Word.zero(31n), Word.shr.pad(30n, Word.zero(30n)), e1,
      Equal.sym(Word(31n), Word.shr.pad(30n, Word.zero(30n)), Word.zero(31n), wpad_zero(30n))))
  +e3 = wpad_eq(29n, p1, Word.zero(29n),
    Equal.trans(Word(30n), p2, Word.zero(30n), Word.shr.pad(29n, Word.zero(29n)), e2,
      Equal.sym(Word(30n), Word.shr.pad(29n, Word.zero(29n)), Word.zero(30n), wpad_zero(29n))))
  wpad_eq(28n, hi, Word.zero(28n),
    Equal.trans(Word(29n), p1, Word.zero(29n), Word.shr.pad(28n, Word.zero(28n)), e3,
      Equal.sym(Word(29n), Word.shr.pad(28n, Word.zero(28n)), Word.zero(29n), wpad_zero(28n))))

def u32.lt16.four(b0: Bool, b1: Bool, b2: Bool, b3: Bool) ->
  {U32.is_lt(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, Word.zero(28n)}}}}}, 16) == True{} : Bool}:
  match b0 b1 b2 b3:
    case False{} False{} False{} False{}: {==}
    case False{} False{} False{} True{}: {==}
    case False{} False{} True{} False{}: {==}
    case False{} False{} True{} True{}: {==}
    case False{} True{} False{} False{}: {==}
    case False{} True{} False{} True{}: {==}
    case False{} True{} True{} False{}: {==}
    case False{} True{} True{} True{}: {==}
    case True{} False{} False{} False{}: {==}
    case True{} False{} False{} True{}: {==}
    case True{} False{} True{} False{}: {==}
    case True{} False{} True{} True{}: {==}
    case True{} True{} False{} False{}: {==}
    case True{} True{} False{} True{}: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}

def u32.lt16_of_shr4(+x: U32, h: {U32.shrn(x, 4n) == 0 : U32}) -> {U32.is_lt(x, 16) == True{} : Bool}:
  match x:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, +hi}}}}}:
      +eh : {hi == Word.zero(28n) : Word(28n)} =
        u32.shr4_hi_zero(b0, b1, b2, b3, hi, h)
      %Equal.sym(Word(28n), hi, Word.zero(28n), eh) : {U32.is_lt(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, _}}}}}, 16) == True{} : Bool}
      u32.lt16.four(b0, b1, b2, b3)

def u32.lt16.or_bit(+q: U32, +b: U32, hq: {U32.is_lt(q, 16) == True{} : Bool}, hb: {U32.is_lt(b, 16) == True{} : Bool}) ->
  {U32.is_lt(U32.or(q, b), 16) == True{} : Bool}:
  u32.lt16_of_shr4(U32.or(q, b),
    %Equal.sym(U32, U32.shrn(U32.or(q, b), 4n), U32.or(U32.shrn(q, 4n), U32.shrn(b, 4n)), Hs.mask.shr_or(q, b, 4n)) : {_ == 0 : U32}
    %Equal.sym(U32, U32.shrn(q, 4n), 0, Hs.mask.shr_low(q, 4n, hq)) : {U32.or(_, U32.shrn(b, 4n)) == 0 : U32}
    %Equal.sym(U32, U32.shrn(b, 4n), 0, Hs.mask.shr_low(b, 4n, hb)) : {U32.or(0, _) == 0 : U32}
    {==})

def sig.go.ok.pick(c: Bool, +r: C.Cg.SigRes, hr: {S.Sig.ok(r) == True{} : Bool}) ->
  {S.Sig.ok(Bool.pick(C.Cg.SigRes, c, C.Cg.SigRes.bad{}, r)) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      hr

def sig.go.ok.pick2(c: Bool, +r: C.Cg.SigRes, hr: {S.Sig.ok(r) == True{} : Bool}) ->
  {S.Sig.ok(Bool.pick(C.Cg.SigRes, c, r, C.Cg.SigRes.bad{})) == True{} : Bool}:
  match c:
    case True{}:
      hr
    case False{}:
      {==}

def sig.go.ok.pick_both(c: Bool, +r1: C.Cg.SigRes, +r2: C.Cg.SigRes,
  h1: {S.Sig.ok(r1) == True{} : Bool}, h2: {S.Sig.ok(r2) == True{} : Bool}) ->
  {S.Sig.ok(Bool.pick(C.Cg.SigRes, c, r1, r2)) == True{} : Bool}:
  match c:
    case True{}:
      h1
    case False{}:
      h2

def sig.join.ok(a: C.Cg.SigRes, b: C.Cg.SigRes, ha: {S.Sig.ok(a) == True{} : Bool}, hb: {S.Sig.ok(b) == True{} : Bool}) ->
  {S.Sig.ok(C.Cg.sig.join(a, b)) == True{} : Bool}:
  match a b:
    case C.Cg.SigRes.bad{} C.Cg.SigRes.bad{}: {==}
    case C.Cg.SigRes.bad{} C.Cg.SigRes.any{}: {==}
    case C.Cg.SigRes.bad{} C.Cg.SigRes.ok{_, _}: {==}
    case C.Cg.SigRes.any{} C.Cg.SigRes.bad{}: {==}
    case C.Cg.SigRes.any{} C.Cg.SigRes.any{}: {==}
    case C.Cg.SigRes.any{} C.Cg.SigRes.ok{_, _}: hb
    case C.Cg.SigRes.ok{_, _} C.Cg.SigRes.bad{}: {==}
    case C.Cg.SigRes.ok{_, _} C.Cg.SigRes.any{}: ha
    case C.Cg.SigRes.ok{+a1, +q1} C.Cg.SigRes.ok{+a2, +q2}:
      sig.go.ok.pick2(Nat.is_eq(a1, a2) && U32.is_eq(q1, q2), C.Cg.SigRes.ok{a1, q1}, ha)

def sig.nany.ok(r: C.Cg.SigRes, hr: {S.Sig.ok(r) == True{} : Bool}) -> {S.Sig.ok(C.Cg.sig.nany(r)) == True{} : Bool}:
  match r:
    case C.Cg.SigRes.bad{}:
      {==}
    case C.Cg.SigRes.any{}:
      {==}
    case C.Cg.SigRes.ok{+a, +q}:
      hr

def sig.inv(+next_p: Nat, +qmask: U32) -> Bool:
  Nat.is_gt(next_p, 4n) || U32.is_lt(qmask, 16)

def sig.inv.step(+next_p: Nat, +qmask: U32, live: Bool, h: {sig.inv(next_p, qmask) == True{} : Bool}) ->
  {sig.inv(1n+next_p, U32.or(qmask, Bool.pick(U32, live, U32.shln(1, next_p), 0))) == True{} : Bool}:
  match next_p:
    case 0n:
      match live:
        case True{}:
          or.r(False{}, U32.is_lt(U32.or(qmask, 1), 16), u32.lt16.or_bit(qmask, 1, h, {==}))
        case False{}:
          %Equal.sym(U32, U32.or(qmask, 0), qmask, Hs.mask.or_zero(qmask)) : {sig.inv(1n, _) == True{} : Bool}
          or.r(False{}, U32.is_lt(qmask, 16), h)
    case 1n:
      match live:
        case True{}:
          or.r(False{}, U32.is_lt(U32.or(qmask, 2), 16), u32.lt16.or_bit(qmask, 2, h, {==}))
        case False{}:
          %Equal.sym(U32, U32.or(qmask, 0), qmask, Hs.mask.or_zero(qmask)) : {sig.inv(2n, _) == True{} : Bool}
          or.r(False{}, U32.is_lt(qmask, 16), h)
    case 2n:
      match live:
        case True{}:
          or.r(False{}, U32.is_lt(U32.or(qmask, 4), 16), u32.lt16.or_bit(qmask, 4, h, {==}))
        case False{}:
          %Equal.sym(U32, U32.or(qmask, 0), qmask, Hs.mask.or_zero(qmask)) : {sig.inv(3n, _) == True{} : Bool}
          or.r(False{}, U32.is_lt(qmask, 16), h)
    case 3n:
      match live:
        case True{}:
          or.r(False{}, U32.is_lt(U32.or(qmask, 8), 16), u32.lt16.or_bit(qmask, 8, h, {==}))
        case False{}:
          %Equal.sym(U32, U32.or(qmask, 0), qmask, Hs.mask.or_zero(qmask)) : {sig.inv(4n, _) == True{} : Bool}
          or.r(False{}, U32.is_lt(qmask, 16), h)
    case 4n+p:
      {==}

def sig.leaf.ok(+stack: Nat, +next_p: Nat, +qmask: U32, h: {sig.inv(next_p, qmask) == True{} : Bool}) ->
  {S.Sig.ok(C.Cg.sig.leaf(stack, next_p, qmask)) == True{} : Bool}:
  match stack:
    case 1n+s:
      {==}
    case 0n:
      match next_p:
        case 0n:
          {==}
        case 1n:
          h
        case 2n:
          h
        case 3n:
          h
        case 4n:
          h
        case 5n+p:
          {==}

def sig.go.ok(+t: Bk.Term, +stack: Nat, +next_p: Nat, +qmask: U32, +h: {sig.inv(next_p, qmask) == True{} : Bool}) ->
  {S.Sig.ok(C.Cg.sig.go(t, stack, next_p, qmask)) == True{} : Bool}:
  match t:
    case Bk.Term.Lam{+q, +body}:
      match stack:
        case 0n:
          sig.go.ok.pick(Bool.not(El.Quan.live(q)) && C.Cg.free_in(body, 0n),
            C.Cg.sig.nany(C.Cg.sig.go(body, 0n, 1n+next_p, U32.or(qmask, Bool.pick(U32, El.Quan.live(q), U32.shln(1, next_p), 0)))),
            sig.nany.ok(C.Cg.sig.go(body, 0n, 1n+next_p, U32.or(qmask, Bool.pick(U32, El.Quan.live(q), U32.shln(1, next_p), 0))),
              sig.go.ok(body, 0n, 1n+next_p, U32.or(qmask, Bool.pick(U32, El.Quan.live(q), U32.shln(1, next_p), 0)),
                sig.inv.step(next_p, qmask, El.Quan.live(q), h))))
        case 1n+s:
          sig.go.ok.pick2(El.Quan.live(q), C.Cg.sig.go(body, s, next_p, qmask), sig.go.ok(body, s, next_p, qmask, h))
    case Bk.Term.Prj{+body}:
      match stack:
        case 0n:
          sig.nany.ok(C.Cg.sig.go(body, 2n, 1n+next_p, U32.or(qmask, U32.shln(1, next_p))),
            sig.go.ok(body, 2n, 1n+next_p, U32.or(qmask, U32.shln(1, next_p)), sig.inv.step(next_p, qmask, True{}, h)))
        case 1n+s:
          sig.go.ok(body, 2n+s, next_p, qmask, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      match stack:
        case 0n:
          {==}
        case 1n+s:
          sig.join.ok(C.Cg.sig.go(h0, s, next_p, qmask), C.Cg.sig.go(m0, 1n+s, next_p, qmask),
            sig.go.ok(h0, s, next_p, qmask, h), sig.go.ok(m0, 1n+s, next_p, qmask, h))
    case Bk.Term.Efq{}:
      match stack:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case Bk.Term.App{+aq, +f, +x}:
      match x:
        case Bk.Term.Var{_}:
          sig.go.ok.pick_both(C.Cg.app_takes(f),
            Bool.pick(C.Cg.SigRes, El.Quan.live(aq), C.Cg.sig.go(f, 1n+stack, next_p, qmask), C.Cg.SigRes.bad{}),
            C.Cg.sig.leaf(stack, next_p, qmask),
            sig.go.ok.pick2(El.Quan.live(aq), C.Cg.sig.go(f, 1n+stack, next_p, qmask), sig.go.ok(f, 1n+stack, next_p, qmask, h)),
            sig.leaf.ok(stack, next_p, qmask, h))
        case Bk.Term.Ref{_}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Ann{_, _}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Let{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Typ{_}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Min{_, _}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.All{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Lam{_, _}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.App{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Sig{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Tup{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Prj{_}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Enu{_}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Lab{_}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Mat{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Efq{}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Eql{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Rfl{}: sig.leaf.ok(stack, next_p, qmask, h)
        case Bk.Term.Rwt{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Var{_}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Ref{_}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Ann{_, _}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Let{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Typ{_}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Min{_, _}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.All{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Sig{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Tup{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Enu{_}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Lab{_}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Eql{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Rfl{}: sig.leaf.ok(stack, next_p, qmask, h)
    case Bk.Term.Rwt{_, _, _}: sig.leaf.ok(stack, next_p, qmask, h)

def sig.ok(+t: Bk.Term) -> {S.Sig.ok(C.Cg.sig.go(t, 0n, 0n, 0)) == True{} : Bool}:
  sig.go.ok(t, 0n, 0n, 0, {==})

# 5. Exact cell-address agreement between Cg.ref_scan.term and Mc.Img.go
# ----------------------------------------------------------------------

def ref_scan.tup.at_eq(
  +m: Maybe<&2, Cr.Cir.Cell>, +upto: U32, +acc: Mc.Img.Trie, +cs: List<&2, Cr.Cir.Cell>,
  -fr: Unit -> C.Cg.RefScan, -fi: List<&2, Cr.Cir.Cell> -> Mc.Img.Out,
  hf: {C.Cg.ref_scan.at(fr(Unit{})) == Mc.Img.Out.at(fi(cs)) : U32}
) -> {C.Cg.ref_scan.at(C.Cg.ref_scan.tup(m, upto, acc, fr)) ==
      Mc.Img.Out.at(Mc.Img.go.tup(m, upto, cs, fi)) : U32}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      hf

def ref_scan.at_eq(
  +t: Bk.Term, +u1: U32, +u2: U32, +acc: Mc.Img.Trie,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +cs: List<&2, Cr.Cir.Cell>,
  hu: {u1 == u2 : U32}
) -> {C.Cg.ref_scan.at(C.Cg.ref_scan.term(t, u1, acc)) ==
      Mc.Img.Out.at(Mc.Img.go(t, ids, refs, prims, u2, cs)) : U32}:
  match t:
    case Bk.Term.Var{_}:
      Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu)
    case Bk.Term.Ref{_}:
      Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu)
    case Bk.Term.Ann{+x, +y}:
      +ry = C.Cg.ref_scan.term(y, u1, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, u2, cs)
      +ay = ref_scan.at_eq(y, u1, u2, acc, ids, refs, prims, cs, hu)
      +rx = C.Cg.ref_scan.term(x, C.Cg.ref_scan.at(ry), C.Cg.ref_scan.trie(ry))
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      +ax = ref_scan.at_eq(x, C.Cg.ref_scan.at(ry), Mc.Img.Out.at(oy), C.Cg.ref_scan.trie(ry), ids, refs, prims, Mc.Img.Out.cells(oy), ay)
      Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rx), Mc.Img.Out.at(ox), ax)
    case Bk.Term.Let{_, +v, +f}:
      +rf = C.Cg.ref_scan.term(f, u1, acc)
      +of = Mc.Img.go(f, ids, refs, prims, u2, cs)
      +af = ref_scan.at_eq(f, u1, u2, acc, ids, refs, prims, cs, hu)
      +rv = C.Cg.ref_scan.term(v, C.Cg.ref_scan.at(rf), C.Cg.ref_scan.trie(rf))
      +ov = Mc.Img.go(v, ids, refs, prims, Mc.Img.Out.at(of), Mc.Img.Out.cells(of))
      +av = ref_scan.at_eq(v, C.Cg.ref_scan.at(rf), Mc.Img.Out.at(of), C.Cg.ref_scan.trie(rf), ids, refs, prims, Mc.Img.Out.cells(of), af)
      Equal.cong(U32, U32, v0 => U32.sub(v0, 1), C.Cg.ref_scan.at(rv), Mc.Img.Out.at(ov), av)
    case Bk.Term.Typ{+x}:
      +rx = C.Cg.ref_scan.term(x, u1, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, u2, cs)
      +ax = ref_scan.at_eq(x, u1, u2, acc, ids, refs, prims, cs, hu)
      Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rx), Mc.Img.Out.at(ox), ax)
    case Bk.Term.Min{+x, +y}:
      +ry = C.Cg.ref_scan.term(y, u1, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, u2, cs)
      +ay = ref_scan.at_eq(y, u1, u2, acc, ids, refs, prims, cs, hu)
      +rx = C.Cg.ref_scan.term(x, C.Cg.ref_scan.at(ry), C.Cg.ref_scan.trie(ry))
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      +ax = ref_scan.at_eq(x, C.Cg.ref_scan.at(ry), Mc.Img.Out.at(oy), C.Cg.ref_scan.trie(ry), ids, refs, prims, Mc.Img.Out.cells(oy), ay)
      Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rx), Mc.Img.Out.at(ox), ax)
    case Bk.Term.All{_, +x, +y}:
      +ry = C.Cg.ref_scan.term(y, u1, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, u2, cs)
      +ay = ref_scan.at_eq(y, u1, u2, acc, ids, refs, prims, cs, hu)
      +rx = C.Cg.ref_scan.term(x, C.Cg.ref_scan.at(ry), C.Cg.ref_scan.trie(ry))
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      +ax = ref_scan.at_eq(x, C.Cg.ref_scan.at(ry), Mc.Img.Out.at(oy), C.Cg.ref_scan.trie(ry), ids, refs, prims, Mc.Img.Out.cells(oy), ay)
      Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rx), Mc.Img.Out.at(ox), ax)
    case Bk.Term.Lam{_, +f}:
      +rf = C.Cg.ref_scan.term(f, u1, acc)
      +of = Mc.Img.go(f, ids, refs, prims, u2, cs)
      +af = ref_scan.at_eq(f, u1, u2, acc, ids, refs, prims, cs, hu)
      Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rf), Mc.Img.Out.at(of), af)
    case Bk.Term.App{_, +f, +x}:
      +rx = C.Cg.ref_scan.term(x, u1, acc)
      +ox = Mc.Img.go(x, ids, refs, prims, u2, cs)
      +ax = ref_scan.at_eq(x, u1, u2, acc, ids, refs, prims, cs, hu)
      +rf = C.Cg.ref_scan.term(f, C.Cg.ref_scan.at(rx), C.Cg.ref_scan.trie(rx))
      +of = Mc.Img.go(f, ids, refs, prims, Mc.Img.Out.at(ox), Mc.Img.Out.cells(ox))
      +af = ref_scan.at_eq(f, C.Cg.ref_scan.at(rx), Mc.Img.Out.at(ox), C.Cg.ref_scan.trie(rx), ids, refs, prims, Mc.Img.Out.cells(ox), ax)
      Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rf), Mc.Img.Out.at(of), af)
    case Bk.Term.Sig{_, +x, +y}:
      +ry = C.Cg.ref_scan.term(y, u1, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, u2, cs)
      +ay = ref_scan.at_eq(y, u1, u2, acc, ids, refs, prims, cs, hu)
      +rx = C.Cg.ref_scan.term(x, C.Cg.ref_scan.at(ry), C.Cg.ref_scan.trie(ry))
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      +ax = ref_scan.at_eq(x, C.Cg.ref_scan.at(ry), Mc.Img.Out.at(oy), C.Cg.ref_scan.trie(ry), ids, refs, prims, Mc.Img.Out.cells(oy), ay)
      Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rx), Mc.Img.Out.at(ox), ax)
    case Bk.Term.Tup{+q, +x, +y}:
      %hu :
        {C.Cg.ref_scan.at(C.Cg.ref_scan.term(Bk.Term.Tup{q, x, y}, u1, acc)) ==
         Mc.Img.Out.at(Mc.Img.go(Bk.Term.Tup{q, x, y}, ids, refs, prims, _, cs)) : U32}
      +ry = C.Cg.ref_scan.term(y, u1, acc)
      +oy = Mc.Img.go(y, ids, refs, prims, u1, cs)
      +ay = ref_scan.at_eq(y, u1, u1, acc, ids, refs, prims, cs, {==})
      +rx = C.Cg.ref_scan.term(x, C.Cg.ref_scan.at(ry), C.Cg.ref_scan.trie(ry))
      +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
      +ax = ref_scan.at_eq(x, C.Cg.ref_scan.at(ry), Mc.Img.Out.at(oy), C.Cg.ref_scan.trie(ry), ids, refs, prims, Mc.Img.Out.cells(oy), ay)
      ref_scan.tup.at_eq(Mc.Img.fold(Bk.Term.Tup{q, x, y}), u1, acc, cs,
        _ =>
          +ry0 = C.Cg.ref_scan.term(y, u1, acc)
          +rx0 = C.Cg.ref_scan.term(x, C.Cg.ref_scan.at(ry0), C.Cg.ref_scan.trie(ry0))
          C.Cg.RefScan{U32.sub(C.Cg.ref_scan.at(rx0), 1), C.Cg.ref_scan.trie(rx0)},
        a =>
          +oy0 = Mc.Img.go(y, ids, refs, prims, u1, a)
          +ox0 = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy0), Mc.Img.Out.cells(oy0))
          +dead = Bool.not(El.Quan.live(q))
          +v = (dead || Mc.Img.Out.value(ox0)) && Mc.Img.Out.value(oy0)
          +d = (dead || Mc.Img.Out.data(ox0)) && Mc.Img.Out.data(oy0)
          Mc.Img.node(U32.sub(Mc.Img.Out.at(ox0), 1), Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d),
            U32.max(Mc.Img.Out.fv(ox0), Mc.Img.Out.fv(oy0)), Mc.Img.Out.at(ox0), Mc.Img.Out.at(oy0), v, d, Mc.Img.Out.cells(ox0)),
        Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rx), Mc.Img.Out.at(ox), ax))
    case Bk.Term.Prj{+h}:
      +rh = C.Cg.ref_scan.term(h, u1, acc)
      +oh = Mc.Img.go(h, ids, refs, prims, u2, cs)
      +ah = ref_scan.at_eq(h, u1, u2, acc, ids, refs, prims, cs, hu)
      Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rh), Mc.Img.Out.at(oh), ah)
    case Bk.Term.Enu{_}:
      Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu)
    case Bk.Term.Lab{_}:
      Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu)
    case Bk.Term.Mat{_, +h, +m}:
      +rm = C.Cg.ref_scan.term(m, u1, acc)
      +om = Mc.Img.go(m, ids, refs, prims, u2, cs)
      +am = ref_scan.at_eq(m, u1, u2, acc, ids, refs, prims, cs, hu)
      +rh = C.Cg.ref_scan.term(h, C.Cg.ref_scan.at(rm), C.Cg.ref_scan.trie(rm))
      +oh = Mc.Img.go(h, ids, refs, prims, Mc.Img.Out.at(om), Mc.Img.Out.cells(om))
      +ah = ref_scan.at_eq(h, C.Cg.ref_scan.at(rm), Mc.Img.Out.at(om), C.Cg.ref_scan.trie(rm), ids, refs, prims, Mc.Img.Out.cells(om), am)
      Equal.cong(U32, U32, v => U32.sub(U32.sub(v, 1), 1), C.Cg.ref_scan.at(rh), Mc.Img.Out.at(oh), ah)
    case Bk.Term.Efq{}:
      Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu)
    case Bk.Term.Eql{+x, +y, +z}:
      +rz = C.Cg.ref_scan.term(z, u1, acc)
      +oz = Mc.Img.go(z, ids, refs, prims, u2, cs)
      +az = ref_scan.at_eq(z, u1, u2, acc, ids, refs, prims, cs, hu)
      +ry = C.Cg.ref_scan.term(y, C.Cg.ref_scan.at(rz), C.Cg.ref_scan.trie(rz))
      +oy = Mc.Img.go(y, ids, refs, prims, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +ay = ref_scan.at_eq(y, C.Cg.ref_scan.at(rz), Mc.Img.Out.at(oz), C.Cg.ref_scan.trie(rz), ids, refs, prims, Mc.Img.Out.cells(oz), az)
      +pfv = U32.max(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz))
      +pc = Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, pfv), Mc.Img.Out.at(oy), Mc.Img.Out.at(oz), Mc.Img.Out.cells(oy))
      +rx = C.Cg.ref_scan.term(x, U32.sub(C.Cg.ref_scan.at(ry), 1), C.Cg.ref_scan.trie(ry))
      +ox = Mc.Img.go(x, ids, refs, prims, U32.sub(Mc.Img.Out.at(oy), 1), pc)
      +ax = ref_scan.at_eq(x, U32.sub(C.Cg.ref_scan.at(ry), 1), U32.sub(Mc.Img.Out.at(oy), 1), C.Cg.ref_scan.trie(ry), ids, refs, prims, pc,
        Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(ry), Mc.Img.Out.at(oy), ay))
      Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rx), Mc.Img.Out.at(ox), ax)
    case Bk.Term.Rfl{}:
      Equal.cong(U32, U32, v => U32.sub(v, 1), u1, u2, hu)
    case Bk.Term.Rwt{+e, +p, +f}:
      +rf = C.Cg.ref_scan.term(f, u1, acc)
      +of = Mc.Img.go(f, ids, refs, prims, u2, cs)
      +af = ref_scan.at_eq(f, u1, u2, acc, ids, refs, prims, cs, hu)
      +rp = C.Cg.ref_scan.term(p, C.Cg.ref_scan.at(rf), C.Cg.ref_scan.trie(rf))
      +op = Mc.Img.go(p, ids, refs, prims, Mc.Img.Out.at(of), Mc.Img.Out.cells(of))
      +ap = ref_scan.at_eq(p, C.Cg.ref_scan.at(rf), Mc.Img.Out.at(of), C.Cg.ref_scan.trie(rf), ids, refs, prims, Mc.Img.Out.cells(of), af)
      +pfv = U32.max(Mc.Img.down(Mc.Img.Out.fv(op), 2), Mc.Img.Out.fv(of))
      +pc = Mc.Img.cell(Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv), Mc.Img.Out.at(op), Mc.Img.Out.at(of), Mc.Img.Out.cells(op))
      +re = C.Cg.ref_scan.term(e, U32.sub(C.Cg.ref_scan.at(rp), 1), C.Cg.ref_scan.trie(rp))
      +oe = Mc.Img.go(e, ids, refs, prims, U32.sub(Mc.Img.Out.at(op), 1), pc)
      +ae = ref_scan.at_eq(e, U32.sub(C.Cg.ref_scan.at(rp), 1), U32.sub(Mc.Img.Out.at(op), 1), C.Cg.ref_scan.trie(rp), ids, refs, prims, pc,
        Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(rp), Mc.Img.Out.at(op), ap))
      Equal.cong(U32, U32, v => U32.sub(v, 1), C.Cg.ref_scan.at(re), Mc.Img.Out.at(oe), ae)
