# Locations change on edits. Each original instruction still appears at
# the place assigned to its function, before any padding in that slot.

import Base
import ../../../../Compiler/Names/proof.bend as Nm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../impl.bend as Lk
import ../relocation.bend as Rl
import ./rel.bend as Re
import ./decode.bend as De
import ./block.bend as Bl
import ./nums.bend as Ln
import ./layout.bend as Ly
import ../../Build/group.bend as Bg

def length.keep(b: Cd.Body, +xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, old: Ly.BodiesLen(Con{b, xs}), grow: Ly.BodiesLen(xs) -> Ly.BodiesLen(ys)) -> Ly.BodiesLen(Con{b, ys}):
  match b old:
    case Cd.Body{_, _, _, _} Tuple{e, rest}:
      (e, grow(rest))

def length.swap(a: Cd.Body, b: Cd.Body, +zs: List<&2, Cd.Body>, old: Ly.BodiesLen(Con{a, Con{b, zs}})) -> Ly.BodiesLen(Con{b, Con{a, zs}}):
  match a b old:
    case Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Tuple{ea, Tuple{eb, rest}}:
      (eb, (ea, rest))

def length.order(-xs: List<&2, Cd.Body>, -ys: List<&2, Cd.Body>, h: Rl.Order<xs, ys>, old: Ly.BodiesLen(xs)) -> Ly.BodiesLen(ys):
  match h:
    case Rl.Order.same{e}:
      %e : Ly.BodiesLen(_)
      old
    case Rl.Order.keep{+b, +x, +y, left, right, rest}:
      %Equal.sym(Rl.Bodies(), ys, Con{b, y}, right) : Ly.BodiesLen(_)
      length.keep(b, x, y, (%left : Ly.BodiesLen(_); old),
        t => length.order(x, y, rest, t))
    case Rl.Order.swap{+a, +b, +zs, left, right}:
      %Equal.sym(Rl.Bodies(), ys, Con{b, Con{a, zs}}, right) : Ly.BodiesLen(_)
      length.swap(a, b, zs, (%left : Ly.BodiesLen(_); old))
    case Rl.Order.then{+mid, first, last}:
      length.order(mid, ys, last, length.order(xs, mid, first, old))

def length.pad(+xs: List<&2, Cd.Body>, +gaps: List<&2, Nat>, old: Ly.BodiesLen(xs)) -> Ly.BodiesLen(Rl.Bodies.pad(xs, gaps)):
  match xs gaps old:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} h:
      h
    case Con{Cd.Body{_, _, _, _}, +rest} Con{_, +ns} Tuple{_, h}:
      ({==}, length.pad(rest, ns, h))

def absent.keep(b: Cd.Body, +xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +k: Re.Bs(), old: Ln.KeyAbsent(Con{b, xs}, k), grow: Ln.KeyAbsent(xs, k) -> Ln.KeyAbsent(ys, k)) -> Ln.KeyAbsent(Con{b, ys}, k):
  match b old:
    case Cd.Body{_, _, _, _} Tuple{e, rest}:
      (e, grow(rest))

def absent.swap(a: Cd.Body, b: Cd.Body, +zs: List<&2, Cd.Body>, +k: Re.Bs(), old: Ln.KeyAbsent(Con{a, Con{b, zs}}, k)) -> Ln.KeyAbsent(Con{b, Con{a, zs}}, k):
  match a b old:
    case Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Tuple{ea, Tuple{eb, rest}}:
      (eb, (ea, rest))

def absent.order(-xs: List<&2, Cd.Body>, -ys: List<&2, Cd.Body>, h: Rl.Order<xs, ys>, +k: Re.Bs(), old: Ln.KeyAbsent(xs, k)) -> Ln.KeyAbsent(ys, k):
  match h:
    case Rl.Order.same{e}:
      %e : Ln.KeyAbsent(_, k)
      old
    case Rl.Order.keep{+b, +x, +y, left, right, rest}:
      %Equal.sym(Rl.Bodies(), ys, Con{b, y}, right) : Ln.KeyAbsent(_, k)
      absent.keep(b, x, y, k, (%left : Ln.KeyAbsent(_, k); old),
        t => absent.order(x, y, rest, k, t))
    case Rl.Order.swap{+a, +b, +zs, left, right}:
      %Equal.sym(Rl.Bodies(), ys, Con{b, Con{a, zs}}, right) : Ln.KeyAbsent(_, k)
      absent.swap(a, b, zs, k, (%left : Ln.KeyAbsent(_, k); old))
    case Rl.Order.then{+mid, first, last}:
      absent.order(mid, ys, last, k, absent.order(xs, mid, first, k, old))

def absent.pad(+xs: List<&2, Cd.Body>, +gaps: List<&2, Nat>, +k: Re.Bs(), old: Ln.KeyAbsent(xs, k)) -> Ln.KeyAbsent(Rl.Bodies.pad(xs, gaps), k):
  match xs gaps old:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} h:
      h
    case Con{Cd.Body{_, _, _, _}, +rest} Con{_, +ns} Tuple{e, h}:
      (e, absent.pad(rest, ns, k, h))

def distinct.keep(b: Cd.Body, +xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, h: Rl.Order<xs, ys>, old: Ln.DistinctKeys(Con{b, xs}), grow: Ln.DistinctKeys(xs) -> Ln.DistinctKeys(ys)) -> Ln.DistinctKeys(Con{b, ys}):
  match b old:
    case Cd.Body{+f, _, _, _} Tuple{a, rest}:
      (absent.order(xs, ys, h, Lk.Fn.key(f), a), grow(rest))

def distinct.swap(a: Cd.Body, b: Cd.Body, +zs: List<&2, Cd.Body>, old: Ln.DistinctKeys(Con{a, Con{b, zs}})) -> Ln.DistinctKeys(Con{b, Con{a, zs}}):
  match a b old:
    case Cd.Body{+f, _, _, _} Cd.Body{+g, _, _, _} Tuple{Tuple{ne, fa}, Tuple{gb, rest}}:
      ((Nm.name.sym(Lk.Fn.key(f), Lk.Fn.key(g), ne), gb), (fa, rest))

def distinct.order(-xs: List<&2, Cd.Body>, -ys: List<&2, Cd.Body>, h: Rl.Order<xs, ys>, old: Ln.DistinctKeys(xs)) -> Ln.DistinctKeys(ys):
  match h:
    case Rl.Order.same{e}:
      %e : Ln.DistinctKeys(_)
      old
    case Rl.Order.keep{+b, +x, +y, left, right, +rest}:
      %Equal.sym(Rl.Bodies(), ys, Con{b, y}, right) : Ln.DistinctKeys(_)
      distinct.keep(b, x, y, rest, (%left : Ln.DistinctKeys(_); old),
        t => distinct.order(x, y, rest, t))
    case Rl.Order.swap{+a, +b, +zs, left, right}:
      %Equal.sym(Rl.Bodies(), ys, Con{b, Con{a, zs}}, right) : Ln.DistinctKeys(_)
      distinct.swap(a, b, zs, (%left : Ln.DistinctKeys(_); old))
    case Rl.Order.then{+mid, first, last}:
      distinct.order(mid, ys, last, distinct.order(xs, mid, first, old))

def distinct.pad(+xs: List<&2, Cd.Body>, +gaps: List<&2, Nat>, old: Ln.DistinctKeys(xs)) -> Ln.DistinctKeys(Rl.Bodies.pad(xs, gaps)):
  match xs gaps old:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} h:
      h
    case Con{Cd.Body{+f, _, _, _}, +rest} Con{_, +ns} Tuple{a, h}:
      (absent.pad(rest, ns, Lk.Fn.key(f), a), distinct.pad(rest, ns, h))

def linked.prefix(+ws: List<&2, Cd.Word32>, +n: Re.Nums, +tail: List<&2, U32>, +m: Mm.Buffers, +pc: U32,
  code: De.Code(De.Link.words(ws, n, tail), m, pc)) ->
  De.Code(De.Link.words(ws, n, Nil{}), m, pc):
  +words = De.Link.words(ws, n, Nil{})
  K.p2.fst(De.Code(words, m, pc), De.Code(tail, m, U32.add(pc, U32.from_nat(List.length(&2, U32, words)))),
    Bl.code.split(words, tail, m, pc, (%Bl.link.words.app(ws, n, tail) : De.Code(_, m, pc); code)))

def here.pad.more(+l: Cd.Word32, +h: Cd.Word32, +rest: List<&2, Cd.Word32>, +gap: Nat, +n: Re.Nums,
  s: Sigma<&2, &2, List<&2, Cd.Word32>, r => {Re.Words.here(n, List.append(&2, Cd.Word32, rest, List.replicate(Cd.Word32, gap, Cd.Word32.k{0}))) == List.append(&2, Cd.Word32, Re.Words.here(n, rest), r) : List<&2, Cd.Word32>}>) ->
  Sigma<&2, &2, List<&2, Cd.Word32>, r => {Re.Words.here(n, List.append(&2, Cd.Word32, Con{l, Con{h, rest}}, List.replicate(Cd.Word32, gap, Cd.Word32.k{0}))) == List.append(&2, Cd.Word32, Re.Words.here(n, Con{l, Con{h, rest}}), r) : List<&2, Cd.Word32>}>:
  (+r, e) = s
  (r, Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, v => Con{l, Con{Re.Hi.word(n, l, h), v}}, Re.Words.here(n, List.append(&2, Cd.Word32, rest, List.replicate(Cd.Word32, gap, Cd.Word32.k{0}))), List.append(&2, Cd.Word32, Re.Words.here(n, rest), r), e))

def body.pad.of(+w: Cd.Word32, +rest: List<&2, Cd.Word32>, +gap: Nat, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  s: Sigma<&2, &2, List<&2, Cd.Word32>, r => {Re.Words.here(n, List.append(&2, Cd.Word32, rest, List.replicate(Cd.Word32, gap, Cd.Word32.k{0}))) == List.append(&2, Cd.Word32, Re.Words.here(n, rest), r) : List<&2, Cd.Word32>}>,
  code: De.Code(De.Link.words(Con{w, Re.Words.here(n, List.append(&2, Cd.Word32, rest, List.replicate(Cd.Word32, gap, Cd.Word32.k{0})))}, n, Nil{}), m, pc)) ->
  De.Code(De.Link.words(Con{w, Re.Words.here(n, rest)}, n, Nil{}), m, pc):
  (+r, e) = s
  +ws = {Con{w, Re.Words.here(n, rest)} : List<&2, Cd.Word32>}
  linked.prefix(ws, n, De.Link.words(r, n, Nil{}), m, pc,
    (%Bl.link.append(ws, r, n, Nil{}) : De.Code(_, m, pc); (%e : De.Code(De.Link.words(Con{w, _}, n, Nil{}), m, pc); code)))

# the words after those of a body do not change them
def here.pad(ws: List<&2, Cd.Word32>, +gap: Nat, +n: Re.Nums) ->
  Sigma<&2, &2, List<&2, Cd.Word32>, r => {Re.Words.here(n, List.append(&2, Cd.Word32, ws, List.replicate(Cd.Word32, gap, Cd.Word32.k{0}))) == List.append(&2, Cd.Word32, Re.Words.here(n, ws), r) : List<&2, Cd.Word32>}>:
  match ws gap:
    case Nil{} +k: (Re.Words.here(n, List.replicate(Cd.Word32, k, Cd.Word32.k{0})), {==})
    case Con{_, Nil{}} 0n: (Nil{}, {==})
    case Con{+w, Nil{}} 1n+k: (Con{Re.Hi.word(n, w, Cd.Word32.k{0}), Re.Words.here(n, List.replicate(Cd.Word32, k, Cd.Word32.k{0}))}, {==})
    case Con{+l, Con{+h, +rest}} +k: here.pad.more(l, h, rest, k, n, here.pad(rest, k, n))

# the same with the front of a body that the machine may leave
def body.pad.left(+f: Nt.Fn, +w: Cd.Word32, +rest: List<&2, Cd.Word32>, +gap: Nat, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  s: Sigma<&2, &2, List<&2, Cd.Word32>, r => {Re.Words.here(n, List.append(&2, Cd.Word32, rest, List.replicate(Cd.Word32, gap, Cd.Word32.k{0}))) == List.append(&2, Cd.Word32, Re.Words.here(n, rest), r) : List<&2, Cd.Word32>}>,
  code: De.Code(De.Link.words(Bg.Words.left(Con{w, Re.Words.here(n, List.append(&2, Cd.Word32, rest, List.replicate(Cd.Word32, gap, Cd.Word32.k{0})))}, f), n, Nil{}), m, pc)) ->
  De.Code(De.Link.words(Bg.Words.left(Con{w, Re.Words.here(n, rest)}, f), n, Nil{}), m, pc):
  (+r, e) = s
  +ws = {Bg.Words.left(Con{w, Re.Words.here(n, rest)}, f) : List<&2, Cd.Word32>}
  linked.prefix(ws, n, De.Link.words(r, n, Nil{}), m, pc,
    (%Bl.link.append(ws, r, n, Nil{}) : De.Code(_, m, pc); (%e : De.Code(De.Link.words(Bg.Words.left(Con{w, _}, f), n, Nil{}), m, pc); code)))

def codes.pad(ws: List<&2, Cd.Word32>, +gap: Nat, +f: Nt.Fn, n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  code: Ly.Codes(f, n, m, pc, Re.Body.here(n, List.append(&2, Cd.Word32, ws, List.replicate(Cd.Word32, gap, Cd.Word32.k{0}))))) -> Ly.Codes(f, n, m, pc, Re.Body.here(n, ws)):
  match ws n code:
    case Nil{} Re.Nums{_, _, _} _: Inl{Unit{}}
    case Con{+w, +rest} +n Inl{c}: Inl{body.pad.of(w, rest, gap, n, m, pc, here.pad(rest, gap, n), c)}
    case Con{+w, +rest} +n Inr{Tuple{d, c}}: Inr{(d, body.pad.left(f, w, rest, gap, n, m, pc, here.pad(rest, gap, n), c))}

def inside.pad(+xs: List<&2, Cd.Body>, +gaps: List<&2, Nat>, +n: Re.Nums, +m: Mm.Buffers, placed: Ly.BodiesIn(Rl.Bodies.pad(xs, gaps), n, m)) -> Ly.BodiesIn(xs, n, m):
  match xs gaps placed:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} h:
      h
    case Con{Cd.Body{+f, _, _, +ws}, +rest} Con{+gap, +ns} Tuple{Tuple{+pc, Tuple{at_f, code}}, more}:
      ((pc, (at_f, codes.pad(ws, gap, f, Re.Nums.at(n, f), m, pc, code))), inside.pad(rest, ns, n, m, more))

def inside.order(-xs: List<&2, Cd.Body>, -ys: List<&2, Cd.Body>, h: Rl.Order<xs, ys>, +n: Re.Nums, +m: Mm.Buffers, placed: Ly.BodiesIn(ys, n, m)) -> Ly.BodiesIn(xs, n, m):
  match h:
    case Rl.Order.same{e}:
      %Equal.sym(Rl.Bodies(), xs, ys, e) : Ly.BodiesIn(_, n, m)
      placed
    case Rl.Order.keep{+b, +x, +y, left, right, rest}:
      +at_y : Ly.BodiesIn(Con{b, y}, n, m) = (%right : Ly.BodiesIn(_, n, m); placed)
      +one = K.p2.fst(Ly.BodyIn(n, m, b), Ly.BodiesIn(y, n, m), at_y)
      +more = K.p2.snd(Ly.BodyIn(n, m, b), Ly.BodiesIn(y, n, m), at_y)
      %Equal.sym(Rl.Bodies(), xs, Con{b, x}, left) : Ly.BodiesIn(_, n, m)
      (one, inside.order(x, y, rest, n, m, more))
    case Rl.Order.swap{+a, +b, +zs, left, right}:
      +at_y : Ly.BodiesIn(Con{b, Con{a, zs}}, n, m) = (%right : Ly.BodiesIn(_, n, m); placed)
      +second = K.p2.fst(Ly.BodyIn(n, m, b), Ly.BodiesIn(Con{a, zs}, n, m), at_y)
      +both = K.p2.snd(Ly.BodyIn(n, m, b), Ly.BodiesIn(Con{a, zs}, n, m), at_y)
      +first = K.p2.fst(Ly.BodyIn(n, m, a), Ly.BodiesIn(zs, n, m), both)
      +more = K.p2.snd(Ly.BodyIn(n, m, a), Ly.BodiesIn(zs, n, m), both)
      %Equal.sym(Rl.Bodies(), xs, Con{a, Con{b, zs}}, left) : Ly.BodiesIn(_, n, m)
      (first, (second, more))
    case Rl.Order.then{+mid, first, last}:
      inside.order(xs, mid, first, n, m, inside.order(mid, ys, last, n, m, placed))
