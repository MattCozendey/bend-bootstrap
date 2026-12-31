# All the blocks of a message
# ===========================
#
# The side w says blocks and gives keys up, one after the other. After each of them the bond holds.

IMPORTS
#def US = L.Us()
#def VS = Maybe<&2, Bl.Vals()>
#def BKS = Maybe<&2, Ro.Blocks()>
#def W9 = Bd.P.w(p)
#def NS9 = Bd.P.ns(p)
#def TB9 = Kr.said(«W9», u)
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A key is given up
# -----------------

#def SD = L.Link.side(l, w)
#def TD = Tr.Tree.del(~U32, L.Side.keys(«SD»), k)
#def KD = L.Link.set(l, w, L.Side.with_keys(«SD», «TD»))
#def OK = Tr.Tree.get(~U32, L.Side.keys(«SD»), k)
#def UD = L.Link.lose_maybe(«KD», «OK»)
#def FNE = St.Fine(e, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)
def shut(+c: L.Link, +e: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), z: K.P2(Go.Going(e, d, g, h, Nil{}, Nil{}), Go.Near(c, e))) -> K.P2(«FNE», Go.Near(c, e)):
  match z:
    case Tuple{f, n}:
      Tuple{Go.shut(e, d, g, h, f), n}

def unkeyed(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +k: U32, +f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)) -> K.P2(St.Fine(«UD», Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Go.Near(«KD», «UD»)):
  shut(«KD», «UD», d, g, h, Go.lose_maybe(«OK», «KD», d, g, h, Nil{}, Go.unkey(l, d, g, h, w, k, Go.open(l, d, g, h, f))))

#def E2 = Sb.Mean.d(e)
def unkey.at(+l: L.Link, +e: Bl.Mean, +g: I.Ranks(), +h: I.Ranks(), +w: L.Who, +k: U32, +aw: R.Awake(l, w), +hb: Bl.Blocks(l, e), z: K.P2(St.Fine(«UD», Wa.plain(«E2», g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Go.Near(«KD», «UD»))) -> Sb.Said(l, «UD», e, g, h, w, «TD»):
  match z:
    case Tuple{f, +n}:
      Tuple{f, Tuple{Bl.fewer(l, «UD», e, Rn.fewer.then(l, «KD», «UD», Rn.fewer.eq(l, «KD», At.set.shapes(l, w, L.Side.with_keys(«SD», «TD»))), Ky.near.fewer(«KD», «UD», n)), hb), Ky.moved(l, l, «UD», «E2», w, «TD», {==}, {==}, n, aw)}}

# The bond after it
# -----------------

# t: the new keys, tab: the new blocks of the talk
def bond.at(+p: Bd.P, +l: L.Link, +m: L.Link, +z: Bd.Z, +u: Ro.Talk, +t: L.Dict(U32), +tab: Ro.Blocks(), s: Sb.Said(l, m, Bd.mean(p, z), Bd.Z.g(z), Bd.Z.h(z), «W9», t), wg: Et.Weighs(Bd.Z.h(z), Bd.Z.b(z)), tb: Bd.Tabs(l, Bd.Z.d(z), «W9», u), rd: Kr.Reads(tab, t, Bd.Z.d(z)), on: Op.Once(~Bo.Item, tab), st: Bd.Seats(l, Bd.Z.d(z), «W9», p), lf: {Gs.left(l) == Bd.P.left(p) : Gs.Left}) -> Bd.Bond(p, m, z, Kr.with(«W9», u, tab)):
  match s:
    case Tuple{+f, Tuple{b, Tuple{+ec, Tuple{es, Tuple{+o, Tuple{+q, Tuple{aw, el}}}}}}}:
      Tuple{f, Tuple{b, Tuple{wg, Tuple{Bd.own.of(m, Bd.Z.d(z), «W9», Kr.with(«W9», u, tab), Ky.tabs(l, m, Bd.Z.d(z), «W9», u, t, tab, rd, on, ec, es, tb)),
        Tuple{aw, Tuple{Bd.seats(l, m, Bd.Z.d(z), Bd.Z.g(z), «W9», p, q, o, Fr.fine.spots(m, Wa.plain(Bd.Z.d(z), Bd.Z.g(z), Re.Held{Bd.Z.h(z), Nil{}}), Nil{}, 0n, 0n, f), st), Equal.trans(Gs.Left, Gs.left(m), Gs.left(l), Bd.P.left(p), el, lf)}}}}}}

# LAW: a key that is given up
def unkey.bond(+p: Bd.P, +l: L.Link, +z: Bd.Z, +u: Ro.Talk, +k: U32, h: Bd.Bond(p, l, z, u)) -> Bd.Bond(p, L.Link.unkeys([k], «W9», l), z, Kr.with(«W9», u, Ro.Table.del(~Bo.Item, «TB9», k))):
  match h:
    case Tuple{+f, Tuple{+b, Tuple{wg, Tuple{ow, Tuple{+aw, Tuple{st, lf}}}}}}:
      +tb = {Bd.own.to(l, Bd.Z.d(z), «W9», u, ow) : Bd.Tabs(l, Bd.Z.d(z), «W9», u)}
      bond.at(p, l, L.Link.unkeys([k], «W9», l), z, u, Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, «W9»)), k), Ro.Table.del(~Bo.Item, «TB9», k), unkey.at(l, Bd.mean(p, z), Bd.Z.g(z), Bd.Z.h(z), «W9», k, aw, b, unkeyed(l, Bd.Z.d(z), Bd.Z.g(z), Bd.Z.h(z), «W9», k, f)),
        wg, tb, Ky.reads.del(«TB9», L.Side.keys(L.Link.side(l, «W9»)), Bd.Z.d(z), k, Kr.reads(«W9», l, Bd.Z.d(z), u, tb)), Op.once.del(~Bo.Item, «TB9», k, Ky.once.said(«W9», u, Go.snd(Ev.Every(j => {Ta.talk4(u, j) == Ta.side4(Bd.Z.d(z), l, «W9», j) : Ta.Four}), W.Once(u), tb))), st, lf)

def calls.lose(m: «MU», +a: L.Link, +l: L.Link, e: {L.Link.calls(a) == L.Link.calls(l) : L.Dict(L.Call)}) -> {L.Link.calls(L.Link.lose_maybe(a, m)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match m:
    case Some{+n}:
      Equal.trans(L.Dict(L.Call), L.Link.calls(L.Link.lose(a, n)), L.Link.calls(a), L.Link.calls(l), Rn.calls.eq(a, L.Link.lose(a, n), Los.lose.hush(a, n)), e)
    case None{}:
      e

# the same calls count on the same
def calls.unkey(+l: L.Link, +w: L.Who, +k: U32) -> {L.Link.calls(L.Link.unkeys([k], w, l)) == L.Link.calls(l) : L.Dict(L.Call)}:
  calls.lose(«OK», «KD», l, At.set.calls(l, w, L.Side.with_keys(«SD», «TD»)))

# A block
# -------

# the tables with the new node
def grown(+p: Bd.P, z: Bd.Z, +l: L.Link, +kids: «US», +n: U32, +size: Nat, +bs: T.Bytes(), +x: Bo.Item) -> Bd.Z:
  match z:
    case Bd.Z{d, g, h, b, +o}:
      Bd.Z{Tr.Tree.add(~Bo.Item, d, n, x), g, Tr.Tree.add(~Nat, h, n, size), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, «W9»))), o))}

#def SL = Ro.Slice{k, kids, L.Body{n, size}}
#def BK = L.Link.block(l, «W9», «SL»)
#def Z2 = grown(p, z, l, kids, n, size, bs, x)
#def BCTX = +p: Bd.P, +l: L.Link, +u: Ro.Talk, +k: U32, +kids: «US», +n: U32, +size: Nat, +bs: T.Bytes(), +x: Bo.Item, +vs: Bl.Vals()
def block.bond(z: Bd.Z, «BCTX», +hh: {Tr.Tree.get(~Nat, Bd.Z.h(z), n) == None{} : Maybe<&2, Nat>}, +hz: {Ro.size(bs) == size : Nat}, +hv: {Ro.Blocks.values(«TB9», kids) == Some{vs} : «VS»}, +hx: {Bo.Body.is(«NS9», vs, bs) == Some{x} : «MI»}, h: Bd.Bond(p, l, z, u)) ->
  Bd.Bond(p, «BK», «Z2», Kr.with(«W9», u, Ro.Table.put(~Bo.Item, «TB9», k, x))):
  match z h:
    case Bd.Z{+d, +g, +h1, +b1, +o} Tuple{+f, Tuple{+b, Tuple{+wg, Tuple{ow, Tuple{+aw, Tuple{st, lf}}}}}}:
      +tb = {Bd.own.to(l, d, «W9», u, ow) : Bd.Tabs(l, d, «W9», u)}
      +old = {Fr.fine.spots(l, Wa.plain(d, g, Re.Held{h1, Nil{}}), Nil{}, 0n, 0n, f) : W.Spots(y => I.Local(l, d, g, I.X{«NX», None{}, I.Due{None{}, None{}}}, y))}
      +kd = {Sb.items(l, d, g, h1, «W9», kids, n, size, x, vs, u, hh, hv, f, tb) : Rb.Items(l, d, Tr.Tree.add(~Bo.Item, d, n, x))}
      +tb2 = {Bd.re.tabs(l, d, g, I.X{«NX», None{}, I.Due{None{}, None{}}}, old, Tr.Tree.add(~Bo.Item, d, n, x), kd, «W9», u, tb) : Bd.Tabs(l, Tr.Tree.add(~Bo.Item, d, n, x), «W9», u)}
      bond.at(p, l, «BK», Bd.Z{Tr.Tree.add(~Bo.Item, d, n, x), g, Tr.Tree.add(~Nat, h1, n, size), Tr.Tree.add(~T.Bytes(), b1, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, «W9»))), o))}, u, Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, «W9»)), k, n), Ro.Table.put(~Bo.Item, «TB9», k, x),
        Sb.said(l, d, g, h1, «W9», kids, n, size, x, vs, u, hh, hv, f, tb, b1, o, «NS9», bs, hx, k, aw, b), Nk.weighs(h1, b1, n, size, bs, wg, hz), tb2,
        Ky.reads.put(«TB9», L.Side.keys(L.Link.side(l, «W9»)), Tr.Tree.add(~Bo.Item, d, n, x), k, n, x, Kr.reads(«W9», l, Tr.Tree.add(~Bo.Item, d, n, x), u, tb2), Nk.got.new(~Bo.Item, d, n, x)),
        Op.once.put(~Bo.Item, «TB9», k, x, Ky.once.said(«W9», u, Go.snd(Ev.Every(j => {Ta.talk4(u, j) == Ta.side4(d, l, «W9», j) : Ta.Four}), W.Once(u), tb))),
        Bd.re.seats(l, d, g, I.X{«NX», None{}, I.Due{None{}, None{}}}, old, Tr.Tree.add(~Bo.Item, d, n, x), kd, «W9», p, st), lf)

def said.calls(-l: L.Link, -m: L.Link, -e: Bl.Mean, -g: I.Ranks(), -h: I.Ranks(), -w: L.Who, -t: L.Dict(U32), s: Sb.Said(l, m, e, g, h, w, t)) -> {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}:
  match s:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def calls.block(z: Bd.Z, «BCTX», +hh: {Tr.Tree.get(~Nat, Bd.Z.h(z), n) == None{} : Maybe<&2, Nat>}, +hv: {Ro.Blocks.values(«TB9», kids) == Some{vs} : «VS»}, +hx: {Bo.Body.is(«NS9», vs, bs) == Some{x} : «MI»}, h: Bd.Bond(p, l, z, u)) -> K.P2({L.Link.calls(«BK») == L.Link.calls(l) : L.Dict(L.Call)}, K.P2(Rb.Items(l, Bd.Z.d(z), Bd.Z.d(«Z2»)), W.Spots(y => I.Local(l, Bd.Z.d(z), Bd.Z.g(z), I.X{«NX», None{}, I.Due{None{}, None{}}}, y)))):
  match z h:
    case Bd.Z{+d, +g, +h1, +b1, +o} Tuple{+f, Tuple{+b, Tuple{_, Tuple{ow, Tuple{+aw, _}}}}}:
      +tb = {Bd.own.to(l, d, «W9», u, ow) : Bd.Tabs(l, d, «W9», u)}
      Tuple{said.calls(l, «BK», Bl.Mean{Tr.Tree.add(~Bo.Item, d, n, x), Tr.Tree.add(~T.Bytes(), b1, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, «W9»))), o)), «NS9»}, g, Tr.Tree.add(~Nat, h1, n, size), «W9», Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, «W9»)), k, n), Sb.said(l, d, g, h1, «W9», kids, n, size, x, vs, u, hh, hv, f, tb, b1, o, «NS9», bs, hx, k, aw, b)),
        Tuple{Sb.items(l, d, g, h1, «W9», kids, n, size, x, vs, u, hh, hv, f, tb), Fr.fine.spots(l, Wa.plain(d, g, Re.Held{h1, Nil{}}), Nil{}, 0n, 0n, f)}}

def block.toks(+r: Ro.Run, +l: L.Link, +m: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), c: K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, K.P2(Rb.Items(l, d, d2), W.Spots(y => I.Local(l, d, g, I.X{«NX», None{}, I.Due{None{}, None{}}}, y)))), t: Tk.Tokens(r, l, d)) -> Tk.Tokens(r, m, d2):
  match c:
    case Tuple{+ec, Tuple{+kd, +old}}:
      Ln.tokens.calls(r, l, m, d2, ec, Rv.tokens(r, l, d, g, I.X{«NX», None{}, I.Due{None{}, None{}}}, old, d2, kd, t))

# LAW: a block that is said
def block(+z: Bd.Z, «BCTX», +hh: {Tr.Tree.get(~Nat, Bd.Z.h(z), n) == None{} : Maybe<&2, Nat>}, +hz: {Ro.size(bs) == size : Nat}, +hv: {Ro.Blocks.values(«TB9», kids) == Some{vs} : «VS»}, +hx: {Bo.Body.is(«NS9», vs, bs) == Some{x} : «MI»}, h: Bd.Bonds(p, l, z, u)) ->
  Bd.Bonds(p, «BK», «Z2», Kr.with(«W9», u, Ro.Table.put(~Bo.Item, «TB9», k, x))):
  match h:
    case Tuple{+a, t}:
      Tuple{block.bond(z, p, l, u, k, kids, n, size, bs, x, vs, hh, hz, hv, hx, a), block.toks(Bd.P.r(p), l, «BK», Bd.Z.d(z), Bd.Z.d(«Z2»), Bd.Z.g(z), calls.block(z, p, l, u, k, kids, n, size, bs, x, vs, hh, hv, hx, a), t)}

def unkey(+p: Bd.P, +l: L.Link, +z: Bd.Z, +u: Ro.Talk, +k: U32, h: Bd.Bonds(p, l, z, u)) -> Bd.Bonds(p, L.Link.unkeys([k], «W9», l), z, Kr.with(«W9», u, Ro.Table.del(~Bo.Item, «TB9», k))):
  match h:
    case Tuple{+a, t}:
      Tuple{unkey.bond(p, l, z, u, k, a), Ln.tokens.calls(Bd.P.r(p), l, L.Link.unkeys([k], «W9», l), Bd.Z.d(z), calls.unkey(l, «W9», k), t)}

# All of them
# -----------

# a block with the number of its body, and its bytes. Or a key that is given up
type Give is Data:
  Give.block{k: U32, kids: «US», n: U32, size: Nat, bs: T.Bytes()}
  Give.retire{k: U32}

def parts(gs: List<&2, Give>) -> List<&2, L.Part>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Give.block{k, kids, n, size, _}, r}:
      Con{L.Part.block{Ro.Slice{k, kids, L.Body{n, size}}}, parts(r)}
    case Con{Give.retire{k}, r}:
      Con{L.Part.retire{k}, parts(r)}

# what the talk reads
def reads(gs: List<&2, Give>, +ns: Bo.Names, t: «BKS») -> «BKS»:
  match gs t:
    case Nil{} now:
      now
    case Con{Give.block{k, kids, _, _, bs}, r} Some{b}:
      reads(r, ns, Ro.Blocks.add(ns, b, k, kids, Some{bs}))
    case Con{Give.retire{k}, r} Some{b}:
      reads(r, ns, Some{Ro.Table.del(~Bo.Item, b, k)})
    case _ None{}:
      None{}

# each number is new, and each size is right
def Fresh(gs: List<&2, Give>, +h: I.Ranks()) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Give.block{_, _, +n, +size, +bs}, r}:
      K.P2({Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, K.P2({Ro.size(bs) == size : Nat}, Fresh(r, Tr.Tree.add(~Nat, h, n, size))))
    case Con{Give.retire{_}, r}:
      Fresh(r, h)

def sizes(gs: List<&2, Give>, h: I.Ranks()) -> I.Ranks():
  match gs:
    case Nil{}:
      h
    case Con{Give.block{_, _, n, size, _}, r}:
      sizes(r, Tr.Tree.add(~Nat, h, n, size))
    case Con{Give.retire{_}, r}:
      sizes(r, h)

def bytes(gs: List<&2, Give>, b: L.Dict(T.Bytes())) -> L.Dict(T.Bytes()):
  match gs:
    case Nil{}:
      b
    case Con{Give.block{_, _, n, _, bs}, r}:
      bytes(r, Tr.Tree.add(~T.Bytes(), b, n, bs))
    case Con{Give.retire{_}, r}:
      bytes(r, b)

def After(+p: Bd.P, +m: L.Link, +g: I.Ranks(), +h: I.Ranks(), +b: L.Dict(T.Bytes()), +u: Ro.Talk) -> Type:
  Sigma<I.Items(), d => Sigma<I.Ranks(), o => Bd.Bonds(p, m, Bd.Z{d, g, h, b, o}, u)>>

def values.of(m: «VS», -ns: Bo.Names, -b: Ro.Blocks(), -k: U32, +bs: T.Bytes(), -b2: Ro.Blocks(), h: {Maybe.map(&2, Bo.Item, Ro.Blocks(), x => Ro.Table.put(~Bo.Item, b, k, x), Bl.says(ns, m, Some{bs})) == Some{b2} : «BKS»}) -> {m == Some{Maybe.default(&2, Bl.Vals(), m, Nil{})} : «VS»}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Ro.Blocks(), {None{} == Some{Nil{}} : «VS»}, b2, h)

def says.of(m: «MI», -b: Ro.Blocks(), -k: U32, -b2: Ro.Blocks(), h: {Maybe.map(&2, Bo.Item, Ro.Blocks(), x => Ro.Table.put(~Bo.Item, b, k, x), m) == Some{b2} : «BKS»}) -> {m == Some{Maybe.default(&2, Bo.Item, m, Bo.Item.val{Fl.Val.nil{}})} : «MI»}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Ro.Blocks(), {None{} == Some{Bo.Item.val{Fl.Val.nil{}}} : «MI»}, b2, h)

def reads.none(gs: List<&2, Give>, -ns: Bo.Names) -> {reads(gs, ns, None{}) == None{} : «BKS»}:
  match gs:
    case Nil{}:
      {==}
    case Con{Give.block{_, _, _, _, _}, _}:
      {==}
    case Con{Give.retire{_}, _}:
      {==}

def reads.some(m: «BKS», +gs: List<&2, Give>, +ns: Bo.Names, -t: Ro.Blocks(), h: {reads(gs, ns, m) == Some{t} : «BKS»}) -> {m == Some{Maybe.default(&2, Ro.Blocks(), m, Nil{})} : «BKS»}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Ro.Blocks(), {None{} == Some{Nil{}} : «BKS»}, t, Equal.trans(«BKS», None{}, reads(gs, ns, None{}), Some{t}, Equal.sym(«BKS», reads(gs, ns, None{}), None{}, reads.none(gs, ns)), h))

def with.self(w: L.Who, u: Ro.Talk) -> {Kr.with(w, u, Kr.said(w, u)) == u : Ro.Talk}:
  match w u:
    case L.Who.one{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.two{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.out{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def with.said(w: L.Who, u: Ro.Talk, -t: Ro.Blocks()) -> {Kr.said(w, Kr.with(w, u, t)) == t : Ro.Blocks()}:
  match w u:
    case L.Who.one{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.two{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.out{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def with.with(w: L.Who, u: Ro.Talk, -t: Ro.Blocks(), -t2: Ro.Blocks()) -> {Kr.with(w, Kr.with(w, u, t), t2) == Kr.with(w, u, t2) : Ro.Talk}:
  match w u:
    case L.Who.one{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.two{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.out{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

#def AD = Ro.Blocks.add(«NS9», «TB9», k, kids, Some{bs})
#def VA = Ro.Blocks.values(«TB9», kids)
#def VX = Maybe.default(&2, Bl.Vals(), «VA», Nil{})
#def SX9 = Bl.says(«NS9», «VA», Some{bs})
#def IX = Maybe.default(&2, Bo.Item, «SX9», Bo.Item.val{Fl.Val.nil{}})
#def PX = Ro.Table.put(~Bo.Item, «TB9», k, «IX»)
#def U2 = Kr.with(«W9», u, «PX»)
# LAW: all the blocks of a message
def said(gs: List<&2, Give>, +p: Bd.P, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +u: Ro.Talk, +t2: Ro.Blocks(), +hr: {reads(gs, «NS9», Some{«TB9»}) == Some{t2} : «BKS»}, hf: Fresh(gs, h), x: Bd.Bonds(p, l, Bd.Z{d, g, h, b, o}, u)) ->
  After(p, L.Link.parts(parts(gs), «W9», l), g, sizes(gs, h), bytes(gs, b), Kr.with(«W9», u, t2)):
  match gs hf:
    case Nil{} _:
      %K.some.inj(Ro.Blocks(), «TB9», t2, hr) : After(p, l, g, h, b, Kr.with(«W9», u, _))
      %Equal.sym(Ro.Talk, Kr.with(«W9», u, «TB9»), u, with.self(«W9», u)) : After(p, l, g, h, b, _)
      Tuple{d, Tuple{o, x}}
    case Con{Give.retire{+k}, +r} f:
      %with.with(«W9», u, Ro.Table.del(~Bo.Item, «TB9», k), t2) : After(p, L.Link.parts(parts(r), «W9», L.Link.unkeys([k], «W9», l)), g, sizes(r, h), bytes(r, b), _)
      said(r, p, L.Link.unkeys([k], «W9», l), d, g, h, b, o, Kr.with(«W9», u, Ro.Table.del(~Bo.Item, «TB9», k)), t2,
        (%Equal.sym(Ro.Blocks(), Kr.said(«W9», Kr.with(«W9», u, Ro.Table.del(~Bo.Item, «TB9», k))), Ro.Table.del(~Bo.Item, «TB9», k), with.said(«W9», u, Ro.Table.del(~Bo.Item, «TB9», k))) : {reads(r, «NS9», Some{_}) == Some{t2} : «BKS»}; hr), f, unkey(p, l, Bd.Z{d, g, h, b, o}, u, k, x))
    case Con{Give.block{+k, +kids, +n, +size, +bs}, +r} Tuple{+hh, Tuple{+hz, f}}:
      +ha = {reads.some(«AD», r, «NS9», t2, hr) : {«AD» == Some{Maybe.default(&2, Ro.Blocks(), «AD», Nil{})} : «BKS»}}
      +hv = {values.of(«VA», «NS9», «TB9», k, bs, Maybe.default(&2, Ro.Blocks(), «AD», Nil{}), ha) : {«VA» == Some{«VX»} : «VS»}}
      +hs = {says.of(«SX9», «TB9», k, Maybe.default(&2, Ro.Blocks(), «AD», Nil{}), ha) : {«SX9» == Some{«IX»} : «MI»}}
      %with.with(«W9», u, «PX», t2) : After(p, L.Link.parts(parts(r), «W9», L.Link.block(l, «W9», Ro.Slice{k, kids, L.Body{n, size}})), g, sizes(r, Tr.Tree.add(~Nat, h, n, size)), bytes(r, Tr.Tree.add(~T.Bytes(), b, n, bs)), _)
      said(r, p, L.Link.block(l, «W9», Ro.Slice{k, kids, L.Body{n, size}}), Tr.Tree.add(~Bo.Item, d, n, «IX»), g, Tr.Tree.add(~Nat, h, n, size), Tr.Tree.add(~T.Bytes(), b, n, bs), Tr.Tree.add(~Nat, o, n, 1n+Nk.tall(L.Us.map(kids, L.Side.keys(L.Link.side(l, «W9»))), o)), «U2», t2,
        (%Equal.sym(Ro.Blocks(), Kr.said(«W9», «U2»), «PX», with.said(«W9», u, «PX»)) : {reads(r, «NS9», Some{_}) == Some{t2} : «BKS»};
          %Equal.cong(«MI», «BKS», z => Maybe.map(&2, Bo.Item, Ro.Blocks(), y => Ro.Table.put(~Bo.Item, «TB9», k, y), z), «SX9», Some{«IX»}, hs) : {reads(r, «NS9», _) == Some{t2} : «BKS»}; hr), f,
        block(Bd.Z{d, g, h, b, o}, p, l, u, k, kids, n, size, bs, «IX», «VX», hh, hz, hv, (%hv : {Bl.says(«NS9», _, Some{bs}) == Some{«IX»} : «MI»}; hs), x))
