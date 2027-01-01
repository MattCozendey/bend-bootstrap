import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Build/group.bend as Bg
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./rel.bend as Re
import ./decode.bend as De
import ./layout.bend as Ly
import ./nums.bend as Ln
import ./prog_ok.bend as Pk
import ../../../../Shared/shared.bend as Sd

# The bodies that the linker gets for a program with lanes
# ========================================================
#
# Two passes of ../../Build/group.bend put an instruction in front of some bodies: Words.left for a def, and Bulk.words for two functions of the runtime. Here: when the bodies cs
# are linked, and each one is the body of bs with or without such an instruction, the memory has the bodies bs. And their names, frames and labels are fine when those of cs are.

def Bs() -> Data:
  List<&2, Cd.Body>

def Body.fn(b: Cd.Body) -> Nt.Fn:
  match b:
    case Cd.Body{f, _, _, _}: f

# c is the body b as the linker gets it
def Front(+b: Cd.Body, +c: Cd.Body) -> Data:
  Either<&2, &2, K.P2({Ly.Fn.is_def(Body.fn(b)) == True{} : Bool}, Sigma<&2, &2, Bool, q => {c == Bg.Body.left(q, b) : Cd.Body}>), K.P2({Ly.Fn.is_def(Body.fn(b)) == False{} : Bool}, {c == Bg.Bulk.of(b) : Cd.Body})>

def Fronts(bs: Bs(), cs: Bs()) -> Data:
  match bs cs:
    case Nil{} Nil{}: Unit
    case Con{+b, bs1} Con{+c, cs1}: K.P2(Front(b, c), Fronts(bs1, cs1))
    case _ _: Empty

# The number of a function that the machine does in bulk
# ------------------------------------------------------

def Small(+k: U32) -> Data:
  Sigma<&2, &2, Nat, i => K.P2(Li.Le(i, 3n), {k == U32.from_nat(i) : U32})>

def number(f: Nt.Fn) -> Small(Bg.Bulk.number(f)):
  match f:
    case Nt.Fn.def{_, _, _}: (0n, ({==}, {==}))
    case Nt.Fn.rt{0n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{1n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{2n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{3n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{4n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{5n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{6n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{7n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{8n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{9n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{10n}: (0n, ({==}, {==}))
    case Nt.Fn.rt{11n}: (2n, ({==}, {==}))
    case Nt.Fn.rt{12n}: (1n, ({==}, {==}))
    case Nt.Fn.rt{13n+_}: (0n, ({==}, {==}))

# The code
# --------

def bulk.code(q: Bool, +f: Nt.Fn, +n: Re.Nums, +m: Mm.Buffers, +at: U32, +ws: List<&2, Cd.Word32>, +top: Nat, +len: U32, +e: {U32.is_eq(Bg.Bulk.number(f), 0) == q : Bool}, s: Small(Bg.Bulk.number(f)),
  h: De.Code(De.Link.words(Ly.Body.ws(Bool.pick(Cd.Body, q, Cd.Body{f, top, len, ws}, Bg.Bulk.body(Bg.Bulk.number(f), Cd.Body{f, top, len, ws}))), n, Nil{}), m, at)) -> Ly.Codes(f, n, m, at, ws):
  match q s:
    case True{} _: Inl{h}
    case False{} Tuple{+i, Tuple{l, +ek}}:
      Inr{Inr{(i, ((l, ek), ((%Equal.sym(Bool, U32.is_eq(Bg.Bulk.number(f), 0), False{}, e) : {Bool.not(_) == True{} : Bool}; {==}),
        (%ek : De.Code(De.Link.words(Bg.Bulk.words(_, ws), n, Nil{}), m, at); h))))}}

def left.code(q: Bool, +f: Nt.Fn, +n: Re.Nums, +m: Mm.Buffers, +at: U32, +ws: List<&2, Cd.Word32>, +top: Nat, +len: U32, +d: {Ly.Fn.is_def(f) == True{} : Bool},
  h: De.Code(De.Link.words(Ly.Body.ws(Bg.Body.left(q, Cd.Body{f, top, len, ws})), n, Nil{}), m, at)) -> Ly.Codes(f, n, m, at, ws):
  match q:
    case True{}: Inr{Inl{(d, h)}}
    case False{}: Inl{h}

def left.fn(q: Bool, +f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>) -> {Body.fn(Bg.Body.left(q, Cd.Body{f, top, len, ws})) == f : Nt.Fn}:
  match q:
    case True{}: {==}
    case False{}: {==}

def pick.fn(q: Bool, +k: U32, +f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>) -> {Body.fn(Bool.pick(Cd.Body, q, Cd.Body{f, top, len, ws}, Bg.Bulk.body(k, Cd.Body{f, top, len, ws}))) == f : Nt.Fn}:
  match q:
    case True{}: {==}
    case False{}: {==}

def front.fn(+f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +c: Cd.Body, h: Front(Cd.Body{f, top, len, ws}, c)) -> {Body.fn(c) == f : Nt.Fn}:
  match h:
    case Inl{Tuple{_, Tuple{+q, e}}}:
      %Equal.sym(Cd.Body, c, Bg.Body.left(q, Cd.Body{f, top, len, ws}), e) : {Body.fn(_) == f : Nt.Fn}
      left.fn(q, f, top, len, ws)
    case Inr{Tuple{_, e}}:
      %Equal.sym(Cd.Body, c, Bg.Bulk.of(Cd.Body{f, top, len, ws}), e) : {Body.fn(_) == f : Nt.Fn}
      pick.fn(U32.is_eq(Bg.Bulk.number(f), 0), Bg.Bulk.number(f), f, top, len, ws)

def front.code(+f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +c: Cd.Body, +n: Re.Nums, +m: Mm.Buffers, +at: U32, h: Front(Cd.Body{f, top, len, ws}, c), hc: De.Code(De.Link.words(Ly.Body.ws(c), n, Nil{}), m, at)) -> Ly.Codes(f, n, m, at, ws):
  match h:
    case Inl{Tuple{d, Tuple{+q, e}}}:
      left.code(q, f, n, m, at, ws, top, len, d, (%e : De.Code(De.Link.words(Ly.Body.ws(_), n, Nil{}), m, at); hc))
    case Inr{Tuple{_, e}}:
      bulk.code(U32.is_eq(Bg.Bulk.number(f), 0), f, n, m, at, ws, top, len, {==}, number(f), (%e : De.Code(De.Link.words(Ly.Body.ws(_), n, Nil{}), m, at); hc))

def one.in(+f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +g: Nt.Fn, +t2: Nat, +l2: U32, +vs: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32,
  +h: Front(Ly.Body.at(Re.Nums{ps, ls, ms}, Cd.Body{f, top, len, ws}), Cd.Body{g, t2, l2, vs}), hp: Re.Place.at(Re.Nums{ps, ls, ms}, g, at), hc: De.Code(De.Link.words(vs, Re.Nums{ps, ls, ms}, Nil{}), m, at)) ->
  Ly.BodyIn(Re.Nums{ps, ls, ms}, m, Cd.Body{f, top, len, ws}):
  +n = {Re.Nums{ps, ls, ms} : Re.Nums}
  +w = Re.Body.here(Re.Nums.at(n, f), ws)
  +c = {Cd.Body{g, t2, l2, vs} : Cd.Body}
  (at, ((%front.fn(f, top, len, w, c, h) : Re.Place.at(n, _, at); hp), front.code(f, top, len, w, c, Re.Nums.at(n, f), m, at, h, hc)))

# LAW: the memory has the bodies bs
def in(bs: Bs(), cs: Bs(), +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32, h: Fronts(Ly.Bodies.at(Re.Nums{ps, ls, ms}, bs), cs),
  hp: Ln.PlacesAt(cs, at, Re.Nums{ps, ls, ms}), hc: Ly.BodiesCode(cs, Re.Nums{ps, ls, ms}, m, at)) -> Ly.BodiesIn(bs, Re.Nums{ps, ls, ms}, m):
  match bs cs h hp hc:
    case Nil{} _ _ _ _: Unit{}
    case Con{+b, +r} Nil{} x _ _: Empty.absurd(Ly.BodiesIn(Con{b, r}, Re.Nums{ps, ls, ms}, m), x)
    case Con{Cd.Body{+f, +top, +len, +ws}, +rest} Con{Cd.Body{+g, +t2, +l2, +vs}, +more} Tuple{h0, hr} Tuple{p0, pr} Tuple{c0, cr}:
      (one.in(f, top, len, ws, g, t2, l2, vs, ps, ls, ms, m, at, h0, p0, c0), in(rest, more, ps, ls, ms, m, U32.add(at, l2), hr, pr, cr))

# Names, frames and labels
# ------------------------

# what is known of the bodies cs is so for bs
def Subs(cs: Bs(), bs: Bs(), +n: Re.Nums) -> Type:
  match cs bs:
    case Nil{} Nil{}: Unit
    case Con{Cd.Body{+f, +top, _, +ws}, xs} Con{Cd.Body{+g, +t2, _, +vs}, ys}:
      Sigma<&2, &1, K.P2({f == g : Nt.Fn}, {top == t2 : Nat}), _ => Sigma<&1, &1, (Ln.WordsLabels(ws, n) -> Ln.WordsLabels(vs, n)), _ => Subs(xs, ys, n)>>
    case _ _: Empty

def subs.labels(cs: Bs(), bs: Bs(), +n: Re.Nums, s: Subs(cs, bs, n), h: Ln.BodiesLabels(cs, n)) -> Ln.BodiesLabels(bs, n):
  match cs bs s h:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{+b, +r} x _: Empty.absurd(Ln.BodiesLabels(Con{b, r}, n), x)
    case Con{_, _} Nil{} _ _: Unit{}
    case Con{Cd.Body{_, _, _, _}, +xs} Con{Cd.Body{_, _, _, _}, +ys} Tuple{_, Tuple{go, r}} Tuple{h0, hr}: (go(h0), subs.labels(xs, ys, n, r, hr))

def subs.locals(cs: Bs(), bs: Bs(), +n: Re.Nums, +top: Nat, s: Subs(cs, bs, n), h: Pk.BodiesLocalsLe(cs, top)) -> Pk.BodiesLocalsLe(bs, top):
  match cs bs s h:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{+b, +r} x _: Empty.absurd(Pk.BodiesLocalsLe(Con{b, r}, top), x)
    case Con{_, _} Nil{} _ _: Unit{}
    case Con{Cd.Body{_, _, _, _}, +xs} Con{Cd.Body{_, _, _, _}, +ys} Tuple{Tuple{_, e}, Tuple{_, r}} Tuple{h0, hr}: ((%e : Li.Le(_, top); h0), subs.locals(xs, ys, n, top, r, hr))

# the names alone, which are data
def Same(cs: Bs(), bs: Bs()) -> Data:
  match cs bs:
    case Nil{} Nil{}: Unit
    case Con{Cd.Body{+f, _, _, _}, xs} Con{Cd.Body{+g, _, _, _}, ys}: K.P2({f == g : Nt.Fn}, Same(xs, ys))
    case _ _: Empty

def subs.same(cs: Bs(), bs: Bs(), +n: Re.Nums, s: Subs(cs, bs, n)) -> Same(cs, bs):
  match cs bs s:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{+b, +r} x: Empty.absurd(Same(Nil{}, Con{b, r}), x)
    case Con{+b, +r} Nil{} x: Empty.absurd(Same(Con{b, r}, Nil{}), x)
    case Con{Cd.Body{_, _, _, _}, +xs} Con{Cd.Body{_, _, _, _}, +ys} Tuple{Tuple{e, _}, Tuple{_, r}}: (e, subs.same(xs, ys, n, r))

def same.absent(cs: Bs(), bs: Bs(), +k: Re.Bs(), s: Same(cs, bs), h: Ln.KeyAbsent(cs, k)) -> Ln.KeyAbsent(bs, k):
  match cs bs s h:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{+b, +r} x _: Empty.absurd(Ln.KeyAbsent(Con{b, r}, k), x)
    case Con{_, _} Nil{} _ _: Unit{}
    case Con{Cd.Body{_, _, _, _}, +xs} Con{Cd.Body{_, _, _, _}, +ys} Tuple{e, r} Tuple{h0, hr}:
      ((%e : {Sd.Name.is_eq(k, Lk.Fn.key(_)) == False{} : Bool}; h0), same.absent(xs, ys, k, r, hr))

def same.distinct(cs: Bs(), bs: Bs(), s: Same(cs, bs), h: Ln.DistinctKeys(cs)) -> Ln.DistinctKeys(bs):
  match cs bs s h:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{+b, +r} x _: Empty.absurd(Ln.DistinctKeys(Con{b, r}), x)
    case Con{_, _} Nil{} _ _: Unit{}
    case Con{Cd.Body{+f, _, _, _}, +xs} Con{Cd.Body{_, _, _, _}, +ys} Tuple{+e, +r} Tuple{h0, hr}:
      ((%e : Ln.KeyAbsent(ys, Lk.Fn.key(_)); same.absent(xs, ys, Lk.Fn.key(f), r, h0)), same.distinct(xs, ys, r, hr))

# The words with an instruction in front, and with the flags of the headers
# -------------------------------------------------------------------------

def hi.labels(l: Cd.Word32, h: Cd.Word32, +rest: List<&2, Cd.Word32>, +more: List<&2, Cd.Word32>, +n: Re.Nums, +nn: Re.Nums, go: Ln.WordsLabels(rest, nn) -> Ln.WordsLabels(more, nn),
  x: Ln.WordsLabels(Con{l, Con{Re.Hi.word(n, l, h), rest}}, nn)) -> Ln.WordsLabels(Con{l, Con{h, more}}, nn):
  match l h go x:
    case Cd.Word32.fn{_} Cd.Word32.k{_} go0 r: go0(r)
    case Cd.Word32.fn{_} Cd.Word32.fn{_} go0 r: go0(r)
    case Cd.Word32.fn{_} Cd.Word32.label{_} go0 Tuple{a, r}: (a, go0(r))
    case Cd.Word32.fn{_} Cd.Word32.high{_, _} go0 Tuple{a, r}: (a, go0(r))
    case Cd.Word32.k{_} Cd.Word32.k{_} go0 r: go0(r)
    case Cd.Word32.k{_} Cd.Word32.fn{_} go0 r: go0(r)
    case Cd.Word32.k{_} Cd.Word32.label{_} go0 Tuple{a, r}: (a, go0(r))
    case Cd.Word32.k{_} Cd.Word32.high{_, _} go0 Tuple{a, r}: (a, go0(r))
    case Cd.Word32.label{_} Cd.Word32.k{_} go0 Tuple{b, r}: (b, go0(r))
    case Cd.Word32.label{_} Cd.Word32.fn{_} go0 Tuple{b, r}: (b, go0(r))
    case Cd.Word32.label{_} Cd.Word32.label{_} go0 Tuple{b, Tuple{a, r}}: (b, (a, go0(r)))
    case Cd.Word32.label{_} Cd.Word32.high{_, _} go0 Tuple{b, Tuple{a, r}}: (b, (a, go0(r)))
    case Cd.Word32.high{_, _} Cd.Word32.k{_} go0 Tuple{b, r}: (b, go0(r))
    case Cd.Word32.high{_, _} Cd.Word32.fn{_} go0 Tuple{b, r}: (b, go0(r))
    case Cd.Word32.high{_, _} Cd.Word32.label{_} go0 Tuple{b, Tuple{a, r}}: (b, (a, go0(r)))
    case Cd.Word32.high{_, _} Cd.Word32.high{_, _} go0 Tuple{b, Tuple{a, r}}: (b, (a, go0(r)))

def one.labels(w: Cd.Word32, +rest: List<&2, Cd.Word32>, +more: List<&2, Cd.Word32>, +nn: Re.Nums, go: Ln.WordsLabels(rest, nn) -> Ln.WordsLabels(more, nn), x: Ln.WordsLabels(Con{w, rest}, nn)) -> Ln.WordsLabels(Con{w, more}, nn):
  match w go x:
    case Cd.Word32.k{_} go0 r: go0(r)
    case Cd.Word32.fn{_} go0 r: go0(r)
    case Cd.Word32.label{_} go0 Tuple{a, r}: (a, go0(r))
    case Cd.Word32.high{_, _} go0 Tuple{a, r}: (a, go0(r))

def words.labels(ws: List<&2, Cd.Word32>, +n: Re.Nums, +nn: Re.Nums, x: Ln.WordsLabels(Re.Words.here(n, ws), nn)) -> Ln.WordsLabels(ws, nn):
  match ws x:
    case Nil{} _: Unit{}
    case Con{+w, Nil{}} r: r
    case Con{+l, Con{+h, +rest}} r: hi.labels(l, h, Re.Words.here(n, rest), rest, n, nn, y => words.labels(rest, n, nn, y), r)

def body.labels(ws: List<&2, Cd.Word32>, +n: Re.Nums, +nn: Re.Nums, x: Ln.WordsLabels(Re.Body.here(n, ws), nn)) -> Ln.WordsLabels(ws, nn):
  match ws x:
    case Nil{} _: Unit{}
    case Con{+w, +rest} r: one.labels(w, Re.Words.here(n, rest), rest, nn, y => words.labels(rest, n, nn, y), r)

def left.labels(ws: List<&2, Cd.Word32>, +f: Nt.Fn, +nn: Re.Nums, x: Ln.WordsLabels(Bg.Words.left(ws, f), nn)) -> Ln.WordsLabels(ws, nn):
  match ws x:
    case Nil{} _: Unit{}
    case Con{+w, +rest} r: one.labels(w, List.drop(&2, Cd.Word32, Bg.Words.left(Con{w, rest}, f), 1n), rest, nn, y => y, r)

def bulk.labels(ws: List<&2, Cd.Word32>, +k: U32, +nn: Re.Nums, x: Ln.WordsLabels(Bg.Bulk.words(k, ws), nn)) -> Ln.WordsLabels(ws, nn):
  match ws x:
    case Nil{} _: Unit{}
    case Con{+w, +rest} r: one.labels(w, List.drop(&2, Cd.Word32, Bg.Bulk.words(k, Con{w, rest}), 1n), rest, nn, y => y, r)

def left.pick(q: Bool, +f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +nn: Re.Nums, x: Ln.WordsLabels(Ly.Body.ws(Bg.Body.left(q, Cd.Body{f, top, len, ws})), nn)) -> Ln.WordsLabels(ws, nn):
  match q x:
    case True{} r: left.labels(ws, f, nn, r)
    case False{} r: r

def bulk.pick(q: Bool, +k: U32, +f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +nn: Re.Nums, x: Ln.WordsLabels(Ly.Body.ws(Bool.pick(Cd.Body, q, Cd.Body{f, top, len, ws}, Bg.Bulk.body(k, Cd.Body{f, top, len, ws}))), nn)) -> Ln.WordsLabels(ws, nn):
  match q x:
    case True{} r: r
    case False{} r: bulk.labels(ws, k, nn, r)

def front.labels(+f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +c: Cd.Body, +nn: Re.Nums, h: Front(Cd.Body{f, top, len, ws}, c), x: Ln.WordsLabels(Ly.Body.ws(c), nn)) -> Ln.WordsLabels(ws, nn):
  match h:
    case Inl{Tuple{_, Tuple{+q, e}}}: left.pick(q, f, top, len, ws, nn, (%e : Ln.WordsLabels(Ly.Body.ws(_), nn); x))
    case Inr{Tuple{_, e}}: bulk.pick(U32.is_eq(Bg.Bulk.number(f), 0), Bg.Bulk.number(f), f, top, len, ws, nn, (%e : Ln.WordsLabels(Ly.Body.ws(_), nn); x))

def Body.top(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, top, _, _}: top

def left.top(q: Bool, +f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>) -> {Body.top(Bg.Body.left(q, Cd.Body{f, top, len, ws})) == top : Nat}:
  match q:
    case True{}: {==}
    case False{}: {==}

def pick.top(q: Bool, +k: U32, +f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>) -> {Body.top(Bool.pick(Cd.Body, q, Cd.Body{f, top, len, ws}, Bg.Bulk.body(k, Cd.Body{f, top, len, ws}))) == top : Nat}:
  match q:
    case True{}: {==}
    case False{}: {==}

def front.top(+f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +c: Cd.Body, h: Front(Cd.Body{f, top, len, ws}, c)) -> {Body.top(c) == top : Nat}:
  match h:
    case Inl{Tuple{_, Tuple{+q, e}}}:
      %Equal.sym(Cd.Body, c, Bg.Body.left(q, Cd.Body{f, top, len, ws}), e) : {Body.top(_) == top : Nat}
      left.top(q, f, top, len, ws)
    case Inr{Tuple{_, e}}:
      %Equal.sym(Cd.Body, c, Bg.Bulk.of(Cd.Body{f, top, len, ws}), e) : {Body.top(_) == top : Nat}
      pick.top(U32.is_eq(Bg.Bulk.number(f), 0), Bg.Bulk.number(f), f, top, len, ws)

# LEMMA: what is so for the linked bodies is so for those that they are made of
def fronts.subs(bs: Bs(), cs: Bs(), +n: Re.Nums, +nn: Re.Nums, h: Fronts(Ly.Bodies.at(n, bs), cs)) -> Subs(cs, bs, nn):
  match bs cs h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{+c, +r} x: Empty.absurd(Subs(Con{c, r}, Nil{}, nn), x)
    case Con{+b, +r} Nil{} x: Empty.absurd(Subs(Nil{}, Con{b, r}, nn), x)
    case Con{Cd.Body{+f, +top, +len, +ws}, +rest} Con{Cd.Body{+g, +t2, +l2, +vs}, +more} Tuple{+h0, hr}:
      +w = Re.Body.here(Re.Nums.at(n, f), ws)
      +c = {Cd.Body{g, t2, l2, vs} : Cd.Body}
      ((front.fn(f, top, len, w, c, h0), front.top(f, top, len, w, c, h0)), (x => body.labels(ws, Re.Nums.at(n, f), nn, front.labels(f, top, len, w, c, nn, h0, x)), fronts.subs(rest, more, n, nn, hr)))

# The marks of the jumps
# ----------------------

def instr.labels(mx: Cd.Mode, my: Cd.Mode, +o: U32, +o2: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>, +r2: List<&2, Cd.Word32>, +nn: Re.Nums, go: Ln.WordsLabels(r, nn) -> Ln.WordsLabels(r2, nn),
  x: Ln.WordsLabels(Cd.Modes.instr(mx, my, o, e, d, r), nn)) -> Ln.WordsLabels(Cd.Modes.instr(mx, my, o2, e, d, r2), nn):
  match mx my x:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _} h: one.labels(d, r, r2, nn, go, h)

def instrs.labels(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +nn: Re.Nums, x: Ln.WordsLabels(Cd.Instrs.words(Re.Instrs.here(n, xs), at, ks), nn)) -> Ln.WordsLabels(Cd.Instrs.words(xs, at, ks), nn):
  match xs x:
    case Nil{} h: h
    case Con{Cd.Instr{+o, +x0, +y0, +e, +d}, +rest} h:
      +a2 = U32.sub(Cd.At.next(y0, Cd.At.next(x0, at)), 4)
      +k2 = Cd.Ref.push(y0, Cd.Ref.push(x0, ks))
      instr.labels(Cd.Ref.mode(x0, at), Cd.Ref.mode(y0, Cd.At.next(x0, at)), Ma.Op.number(Re.Op.here(n, o, d)), Ma.Op.number(o), e, d, Cd.Instrs.words(Re.Instrs.here(n, rest), a2, k2), Cd.Instrs.words(rest, a2, k2), nn,
        z => instrs.labels(rest, a2, k2, n, nn, z), h)

def Sub(+c: Cd.Body, +b: Cd.Body, +n: Re.Nums) -> Type:
  Subs(Con{c, Nil{}}, Con{b, Nil{}}, n)

def out.sub(o: Cd.Out, +f: Nt.Fn, +k: Nat, +n: Re.Nums, +nn: Re.Nums) -> Sub(Cd.Out.body(Re.Out.here(n, o), f, k), Cd.Out.body(o, f, k), nn):
  match o:
    case Cd.Out{+c, +top, +xs}: (({==}, {==}), (x => instrs.labels(xs, U32.shln(c, 2n), Nil{}, n, nn, x), Unit{}))

def subs.cons(c: Cd.Body, b: Cd.Body, +cs: Bs(), +bs: Bs(), +n: Re.Nums, h: Sub(c, b, n), r: Subs(cs, bs, n)) -> Subs(Con{c, cs}, Con{b, bs}, n):
  match c b h:
    case Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Tuple{e, Tuple{go, _}}: (e, (go, r))

def fun.sub(x: Nt.Fun, +n: Re.Nums, +nn: Re.Nums) -> Sub(Ly.Fun.here(n, x), Cd.Fun.body(x), nn):
  match x:
    case Nt.Fun{+f, +k, +c}: out.sub(Cd.Ins.code(c, k, Cd.Out{0, k, Nil{}}), f, k, Re.Nums.at(n, f), nn)

def funs.subs(fs: List<&2, Nt.Fun>, +cs: Bs(), +bs: Bs(), +n: Re.Nums, +nn: Re.Nums, r: Subs(cs, bs, nn)) -> Subs(Ly.Funs.here(n, fs, cs), Ls.Funs.bodies(fs, bs), nn):
  match fs:
    case Nil{}: r
    case Con{+x, +rest}: subs.cons(Ly.Fun.here(n, x), Cd.Fun.body(x), Ly.Funs.here(n, rest, cs), Ls.Funs.bodies(rest, bs), nn, fun.sub(x, n, nn), funs.subs(rest, cs, bs, n, nn, r))

def parts.subs(qs: List<&2, Nt.Part>, +cs: Bs(), +bs: Bs(), +n: Re.Nums, +nn: Re.Nums, r: Subs(cs, bs, nn)) -> Subs(Ly.Parts.here(n, qs, cs), Ls.Parts.bodies(qs, bs), nn):
  match qs:
    case Nil{}: r
    case Con{Nt.Part{_, +fs}, +rest}: funs.subs(fs, Ly.Parts.here(n, rest, cs), Ls.Parts.bodies(rest, bs), n, nn, parts.subs(rest, cs, bs, n, nn, r))

# LEMMA: and what is so for the bodies with marked jumps is so for the bodies of the source
def source.subs(c: Rp.Source, +n: Re.Nums, +nn: Re.Nums) -> Subs(Ly.Source.here(n, c), Ls.Source.bodies(c), nn):
  match c:
    case Rp.Source{+rs, +ss, +qs}:
      parts.subs(qs, Ly.Funs.here(n, rs, Ly.Funs.here(n, ss, Nil{})), Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{})), n, nn,
        funs.subs(rs, Ly.Funs.here(n, ss, Nil{}), Ls.Funs.bodies(ss, Nil{}), n, nn, funs.subs(ss, Nil{}, Nil{}, n, nn, Unit{})))

# How many words a body has
# -------------------------

# the body has its first word, and it knows how many there are
def Full(b: Cd.Body) -> Data:
  match b:
    case Cd.Body{_, _, len, ws}: Sigma<&2, &2, Cd.Word32, w => Sigma<&2, &2, List<&2, Cd.Word32>, r => K.P2({ws == Con{w, r} : List<&2, Cd.Word32>}, {len == U32.from_nat(1n+List.length(&2, Cd.Word32, r)) : U32})>>

def Fulls(bs: Bs()) -> Data:
  match bs:
    case Nil{}: Unit
    case Con{b, rest}: K.P2(Full(b), Fulls(rest))

def add.four(+k: Nat) -> {U32.add(U32.from_nat(k), 4) == U32.from_nat(4n+k) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(_, 4) == U32.from_nat(4n+k) : U32}
  %Equal.sym(U32, U32.from_nat(4n+k), Gr.U(4n+k), N.u32.from(4n+k)) : {U32.add(Gr.U(k), 4) == _ : U32}
  Gr.eq([k], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{4}}, Gr.G.n{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}}, {==})

def Len(b: Cd.Body) -> Data:
  match b:
    case Cd.Body{_, _, len, ws}: {len == U32.from_nat(List.length(&2, Cd.Word32, ws)) : U32}

def left.len(q: Bool, +f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, h: Len(Cd.Body{f, top, len, ws})) -> Len(Bg.Body.left(q, Cd.Body{f, top, len, ws})):
  match q:
    case True{}: {==}
    case False{}: h

def pick.len(q: Bool, +k: U32, +f: Nt.Fn, +top: Nat, +len: U32, +w: Cd.Word32, +r: List<&2, Cd.Word32>, +h: {len == U32.from_nat(1n+List.length(&2, Cd.Word32, r)) : U32}) ->
  Len(Bool.pick(Cd.Body, q, Cd.Body{f, top, len, Con{w, r}}, Bg.Bulk.body(k, Cd.Body{f, top, len, Con{w, r}}))):
  match q:
    case True{}: h
    case False{}:
      %Equal.sym(U32, len, U32.from_nat(1n+List.length(&2, Cd.Word32, r)), h) : {U32.add(_, 4) == U32.from_nat(5n+List.length(&2, Cd.Word32, r)) : U32}
      add.four(1n+List.length(&2, Cd.Word32, r))

def front.len(+f: Nt.Fn, +top: Nat, +len: U32, +w: Cd.Word32, +r: List<&2, Cd.Word32>, +c: Cd.Body, +e: {len == U32.from_nat(1n+List.length(&2, Cd.Word32, r)) : U32}, h: Front(Cd.Body{f, top, len, Con{w, r}}, c)) -> Len(c):
  match h:
    case Inl{Tuple{_, Tuple{+q, x}}}:
      %Equal.sym(Cd.Body, c, Bg.Body.left(q, Cd.Body{f, top, len, Con{w, r}}), x) : Len(_)
      left.len(q, f, top, len, Con{w, r}, e)
    case Inr{Tuple{_, x}}:
      %Equal.sym(Cd.Body, c, Bg.Bulk.of(Cd.Body{f, top, len, Con{w, r}}), x) : Len(_)
      pick.len(U32.is_eq(Bg.Bulk.number(f), 0), Bg.Bulk.number(f), f, top, len, w, r, e)

def one.len(+f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +w: Cd.Word32, +r: List<&2, Cd.Word32>, +c: Cd.Body, +n: Re.Nums, +x: {ws == Con{w, r} : List<&2, Cd.Word32>}, +e: {len == U32.from_nat(1n+List.length(&2, Cd.Word32, r)) : U32},
  h: Front(Ly.Body.at(n, Cd.Body{f, top, len, ws}), c)) -> Len(c):
  +g = Re.Nums.at(n, f)
  +y = Ly.body.here.len(Con{w, r}, g)
  front.len(f, top, len, w, Re.Words.here(g, r), c, (%Equal.sym(Nat, 1n+List.length(&2, Cd.Word32, Re.Words.here(g, r)), 1n+List.length(&2, Cd.Word32, r), y) : {len == U32.from_nat(_) : U32}; e),
    (%x : Front(Cd.Body{f, top, len, Re.Body.here(g, _)}, c); h))

# LEMMA: the linked bodies know how many words they have
def lens(bs: Bs(), cs: Bs(), +n: Re.Nums, h: Fronts(Ly.Bodies.at(n, bs), cs), g: Fulls(bs)) -> Ly.BodiesLen(cs):
  match bs cs h g:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{+c, +r} x _: Empty.absurd(Ly.BodiesLen(Con{c, r}), x)
    case Con{_, _} Nil{} _ _: Unit{}
    case Con{Cd.Body{+f, +top, +len, +ws}, +rest} Con{Cd.Body{+g0, +t2, +l2, +vs}, +more} Tuple{h0, hr} Tuple{Tuple{+w, Tuple{+r, Tuple{+x, +e}}}, gr}:
      (one.len(f, top, len, ws, w, r, Cd.Body{g0, t2, l2, vs}, n, x, e, h0), lens(rest, more, n, hr, gr))

def out.full(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> Full(Cd.Out.body(o, f, k)):
  match o:
    case Cd.Out{+c, _, +xs}: (Cd.Word32.k{U32.from_nat(k)}, (Cd.Instrs.words(xs, U32.shln(c, 2n), Nil{}), ({==}, {==})))

def fun.full(x: Nt.Fun, +n: Re.Nums) -> Full(Ly.Fun.here(n, x)):
  match x:
    case Nt.Fun{+f, +k, +c}: out.full(Re.Out.here(Re.Nums.at(n, f), Cd.Ins.code(c, k, Cd.Out{0, k, Nil{}})), f, k)

def funs.full(fs: List<&2, Nt.Fun>, +cs: Bs(), +n: Re.Nums, r: Fulls(cs)) -> Fulls(Ly.Funs.here(n, fs, cs)):
  match fs:
    case Nil{}: r
    case Con{+x, +rest}: (fun.full(x, n), funs.full(rest, cs, n, r))

def parts.full(qs: List<&2, Nt.Part>, +cs: Bs(), +n: Re.Nums, r: Fulls(cs)) -> Fulls(Ly.Parts.here(n, qs, cs)):
  match qs:
    case Nil{}: r
    case Con{Nt.Part{_, +fs}, +rest}: funs.full(fs, Ly.Parts.here(n, rest, cs), n, parts.full(rest, cs, n, r))

def source.full(c: Rp.Source, +n: Re.Nums) -> Fulls(Ly.Source.here(n, c)):
  match c:
    case Rp.Source{+rs, +ss, +qs}: parts.full(qs, Ly.Funs.here(n, rs, Ly.Funs.here(n, ss, Nil{})), n, funs.full(rs, Ly.Funs.here(n, ss, Nil{}), n, funs.full(ss, Nil{}, n, Unit{})))
