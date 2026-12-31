# The outside gives cells up
# ==========================
#
# LAW evict: the talk loses the cells, and Link.unkeys gives the keys up. Each node that a key had loses one user.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./supply.bend as Su
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cut.bend as Rc
import ./line.bend as Ln
import ./arrive.bend as Ar
import ./block_link.bend as Bk
import ./wide.bend as Wi
import ./born.bend as Bn
import ./aside.bend as As
import ./room.bend as Rm
import ./rekey.bend as Rk
import ./says_law.bend as Sl
import ./step.bend as Sp
import ../../../../Shared/proofs/tree.bend as Tp
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./unkey.bend as Uk
import ./says_block.bend as Sb

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What stays of the link
# ----------------------

# from l to m, where the outside has the keys t
def Keep(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +t: L.Dict(U32)) -> Data:
  K.P2(Sp.Stood(m, d, g, h), K.P2({Tc.bones(L.Link.shapes(m)) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}, K.P2(R.Awake(m, L.Who.out{}), K.P2(As.Near(l, m), K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)},
    K.P2({Ts.seen(L.Link.side(m, L.Who.out{})) == Rk.Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), t) : Ts.Seen}, K.P2({Ts.seen(L.Link.side(m, L.Who.one{})) == Ts.seen(L.Link.side(l, L.Who.one{})) : Ts.Seen}, {Ts.seen(L.Link.side(m, L.Who.two{})) == Ts.seen(L.Link.side(l, L.Who.two{})) : Ts.Seen})))))))

def keys.twice(s: Ts.Seen, -a: L.Dict(U32), -b: L.Dict(U32)) -> {Rk.Seen.keys(Rk.Seen.keys(s, a), b) == Rk.Seen.keys(s, b) : Ts.Seen}:
  match s:
    case Ts.Seen{_, _, _}:
      {==}

def keys.self(s: L.Side) -> {Ts.seen(s) == Rk.Seen.keys(Ts.seen(s), L.Side.keys(s)) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.self(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), f: Sp.Stood(l, d, g, h), a: R.Awake(l, L.Who.out{})) -> Keep(l, l, d, g, h, L.Side.keys(L.Link.side(l, L.Who.out{}))):
  Tuple{f, Tuple{{==}, Tuple{a, Tuple{{==}, Tuple{{==}, Tuple{keys.self(L.Link.side(l, L.Who.out{})), Tuple{{==}, {==}}}}}}}}

def keep.then(+l: L.Link, +m: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +t: L.Dict(U32), +u: L.Dict(U32), a: Keep(l, m, d, g, h, t), b: Keep(m, n, d, g, h, u)) -> Keep(l, n, d, g, h, u):
  match a b:
    case Tuple{_, Tuple{a1, Tuple{_, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, a6}}}}}}} Tuple{f, Tuple{b1, Tuple{w, Tuple{b2, Tuple{b3, Tuple{b4, Tuple{b5, b6}}}}}}}:
      +so = {Ts.seen(L.Link.side(l, L.Who.out{})) : Ts.Seen}
      Tuple{f, Tuple{Equal.trans(L.Dict(L.Shape), Tc.bones(L.Link.shapes(n)), Tc.bones(L.Link.shapes(m)), Tc.bones(L.Link.shapes(l)), b1, a1), Tuple{w, Tuple{As.then(l, m, n, a2, b2), Tuple{Equal.trans(L.Dict(L.Call), L.Link.calls(n), L.Link.calls(m), L.Link.calls(l), b3, a3),
        Tuple{Equal.trans(Ts.Seen, Ts.seen(L.Link.side(n, L.Who.out{})), Rk.Seen.keys(Ts.seen(L.Link.side(m, L.Who.out{})), u), Rk.Seen.keys(so, u), b4,
            (%Equal.sym(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.out{})), Rk.Seen.keys(so, t), a4) : {Rk.Seen.keys(_, u) == Rk.Seen.keys(so, u) : Ts.Seen}; keys.twice(so, t, u))),
          Tuple{Equal.trans(Ts.Seen, Ts.seen(L.Link.side(n, L.Who.one{})), Ts.seen(L.Link.side(m, L.Who.one{})), Ts.seen(L.Link.side(l, L.Who.one{})), b5, a5), Equal.trans(Ts.Seen, Ts.seen(L.Link.side(n, L.Who.two{})), Ts.seen(L.Link.side(m, L.Who.two{})), Ts.seen(L.Link.side(l, L.Who.two{})), b6, a6)}}}}}}}

def Seen.of(s: Ts.Seen) -> L.Dict(U32):
  match s:
    case Ts.Seen{_, k, _}:
      k

def seen.of(s: L.Side) -> {Seen.of(Ts.seen(s)) == L.Side.keys(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def of.keys(s: Ts.Seen, -t: L.Dict(U32)) -> {Seen.of(Rk.Seen.keys(s, t)) == t : L.Dict(U32)}:
  match s:
    case Ts.Seen{_, _, _}:
      {==}

def keep.keys(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +t: L.Dict(U32), a: Keep(l, m, d, g, h, t)) -> {L.Side.keys(L.Link.side(m, L.Who.out{})) == t : L.Dict(U32)}:
  match a:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}:
      %seen.of(L.Link.side(m, L.Who.out{})) : {_ == t : L.Dict(U32)}
      %Equal.sym(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.out{})), Rk.Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), t), e) : {Seen.of(_) == t : L.Dict(U32)}
      of.keys(Ts.seen(L.Link.side(l, L.Who.out{})), t)

# One key
# -------

def q0(+d: I.Items(), +g: I.Ranks(), +h: I.Ranks()) -> St.Mid:
  St.Mid{d, g, Re.Held{h, Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}

def less(+l: L.Link, +k: U32) -> L.Dict(U32):
  Tr.Tree.del(~U32, L.Side.keys(L.Link.side(l, L.Who.out{})), k)

# the key is gone, and its node does not know it yet
def unkeyed(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +k: U32, f: Sp.Stood(l, d, g, h)) -> St.Fine(Rk.rekeyed(l, L.Who.out{}, less(l, k)), Bk.mid(q0(d, g, h), d, Re.Held{h, Lk.owe(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, L.Who.out{})), k), Nil{})}), Nil{}, 0n, 0n):
  match f:
    case Tuple{+a, Tuple{b, +c}}:
      +w = {L.Who.out{} : L.Who}
      +ks = {L.Side.keys(L.Link.side(l, w)) : L.Dict(U32)}
      +m = {Rk.rekeyed(l, w, less(l, k)) : L.Link}
      +q1 = {Bk.mid(q0(d, g, h), d, Re.Held{h, Lk.owe(Tr.Tree.get(~U32, ks, k), Nil{})}) : St.Mid}
      Bk.near.done(m, q1, 0n, 0n, Tuple{Uk.unkey(l, d, g, w, k, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, a),
        Tuple{(%Equal.sym(Re.Seen, Re.seen(m), Lk.keyed(Re.seen(l), w, less(l, k)), Lk.keyed.seen(l, w, less(l, k))) : La.Behind(_, L.Link.calls(m), St.Mid.h(q1), 0n, 0n, Nil{});
            %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), At.set.calls(l, w, L.Side.with_keys(L.Link.side(l, w), less(l, k)))) : La.Behind(Lk.keyed(Re.seen(l), w, less(l, k)), _, St.Mid.h(q1), 0n, 0n, Nil{});
            %Lk.keys.is(l, w) : La.Behind(Lk.keyed(Re.seen(l), w, Tr.Tree.del(~U32, _, k)), L.Link.calls(l), Re.Held{h, Lk.owe(Tr.Tree.get(~U32, _, k), Nil{})}, 0n, 0n, Nil{});
            Lk.unkey(Re.seen(l), L.Link.calls(l), h, Nil{}, 0n, 0n, w, k, Nil{}, La.start(Re.seen(l), L.Link.calls(l), Re.Held{h, Nil{}}, 0n, 0n, b))),
          Rs.fitted.set(l, w, L.Side.with_keys(L.Link.side(l, w), less(l, k)), Bk.fits.unkey(L.Link.side(l, w), k, Rs.fitted.at(l, w, c)), c)}})

def one(+l: L.Link, +k: U32) -> L.Link:
  L.Link.lose_maybe(Rk.rekeyed(l, L.Who.out{}, less(l, k)), Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, L.Who.out{})), k))

def rekeyed.role(+l: L.Link, +t: L.Dict(U32), +v: L.Who, hv: {L.Who.is_same(L.Who.out{}, v) == False{} : Bool}) -> {Ts.seen(L.Link.side(Rk.rekeyed(l, L.Who.out{}, t), v)) == Ts.seen(L.Link.side(l, v)) : Ts.Seen}:
  Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(Rk.rekeyed(l, L.Who.out{}, t), v), L.Link.side(l, v), Ts.set.other(l, L.Who.out{}, v, L.Side.with_keys(L.Link.side(l, L.Who.out{}), t), hv))

def one.of(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +t: L.Dict(U32), z: K.P2(St.Fine(m, Bk.mid(q0(d, g, h), d, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Bk.Looks(Rk.rekeyed(l, L.Who.out{}, t), m)), ha: R.Awake(l, L.Who.out{})) -> Keep(l, m, d, g, h, t):
  match z:
    case Tuple{f, +lk}:
      +p = {Rk.rekeyed(l, L.Who.out{}, t) : L.Link}
      +sp = {L.Side.with_keys(L.Link.side(l, L.Who.out{}), t) : L.Side}
      +u = {Bk.looks.hush(p, m, lk) : {Rn.hush(m) == Rn.hush(p) : Rn.Hush}}
      Tuple{f, Tuple{(%At.set.shapes(l, L.Who.out{}, sp) : {Tc.bones(L.Link.shapes(m)) == Tc.bones(_) : L.Dict(L.Shape)}; Sb.looks.bones(p, m, lk)), Tuple{Rk.awake.hush(p, m, L.Who.out{}, u, Rk.awake.keys(l, L.Who.out{}, t, ha)), Tuple{As.then(l, p, m, As.set.out(l, sp), As.hush(p, m, u)),
        Tuple{Equal.trans(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(p), L.Link.calls(l), Rn.calls.eq(p, m, u), At.set.calls(l, L.Who.out{}, sp)),
          Tuple{Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.out{})), Ts.seen(L.Link.side(p, L.Who.out{})), Rk.Seen.keys(Ts.seen(L.Link.side(l, L.Who.out{})), t), Rk.hush.seen(p, m, L.Who.out{}, u), Rk.rekeyed.seen(l, L.Who.out{}, t)),
            Tuple{Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.one{})), Ts.seen(L.Link.side(p, L.Who.one{})), Ts.seen(L.Link.side(l, L.Who.one{})), Rk.hush.seen(p, m, L.Who.one{}, u), rekeyed.role(l, t, L.Who.one{}, {==})),
              Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.two{})), Ts.seen(L.Link.side(p, L.Who.two{})), Ts.seen(L.Link.side(l, L.Who.two{})), Rk.hush.seen(p, m, L.Who.two{}, u), rekeyed.role(l, t, L.Who.two{}, {==}))}}}}}}}

def one.keep(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +k: U32, f: Sp.Stood(l, d, g, h), ha: R.Awake(l, L.Who.out{})) -> Keep(l, one(l, k), d, g, h, less(l, k)):
  one.of(l, one(l, k), d, g, h, less(l, k), Bk.lose(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, L.Who.out{})), k), Rk.rekeyed(l, L.Who.out{}, less(l, k)), q0(d, g, h), d, h, 0n, 0n, unkeyed(l, d, g, h, k, f)), ha)

# All of them
# -----------

def dels(ks: L.Us(), t: L.Dict(U32)) -> L.Dict(U32):
  match ks:
    case Nil{}:
      t
    case Con{k, r}:
      dels(r, Tr.Tree.del(~U32, t, k))

def keep.parts(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +t: L.Dict(U32), a: Keep(l, m, d, g, h, t)) -> K.P2(Sp.Stood(m, d, g, h), R.Awake(m, L.Who.out{})):
  match a:
    case Tuple{f, Tuple{_, Tuple{w, _}}}:
      Tuple{f, w}

def unkeys(ks: L.Us(), +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +f: K.P2(Sp.Stood(l, d, g, h), R.Awake(l, L.Who.out{}))) -> Keep(l, L.Link.unkeys(ks, L.Who.out{}, l), d, g, h, dels(ks, L.Side.keys(L.Link.side(l, L.Who.out{})))):
  match ks:
    case Nil{}:
      keep.self(l, d, g, h, K.p2.fst(Sp.Stood(l, d, g, h), R.Awake(l, L.Who.out{}), f), K.p2.snd(Sp.Stood(l, d, g, h), R.Awake(l, L.Who.out{}), f))
    case Con{+k, +r}:
      +m = {one(l, k) : L.Link}
      +a = {one.keep(l, d, g, h, k, K.p2.fst(Sp.Stood(l, d, g, h), R.Awake(l, L.Who.out{}), f), K.p2.snd(Sp.Stood(l, d, g, h), R.Awake(l, L.Who.out{}), f)) : Keep(l, m, d, g, h, less(l, k))}
      keep.then(l, m, L.Link.unkeys(r, L.Who.out{}, m), d, g, h, less(l, k), dels(r, less(l, k)), a,
        (%keep.keys(l, m, d, g, h, less(l, k), a) : Keep(m, L.Link.unkeys(r, L.Who.out{}, m), d, g, h, dels(r, _)); unkeys(r, m, d, g, h, keep.parts(l, m, d, g, h, less(l, k), a))))

# The talk
# --------

def pick.two(-A: Data, a: Bool, b: Bool, -m: Maybe<&2, A>) -> {Tb.pick(A, a, None{}, Tb.pick(A, b, None{}, m)) == Tb.pick(A, b || a, None{}, m) : Maybe<&2, A>}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def dels.at(ks: L.Us(), +t: L.Dict(U32), +j: U32) -> {Tr.Tree.get(~U32, dels(ks, t), j) == Tb.pick(U32, I.has(ks, j), None{}, Tr.Tree.get(~U32, t, j)) : Maybe<&2, U32>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      Equal.trans(Maybe<&2, U32>, Tr.Tree.get(~U32, dels(r, Tr.Tree.del(~U32, t, k)), j), Tb.pick(U32, I.has(r, j), None{}, Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), j)), Tb.pick(U32, U32.is_eq(k, j) || I.has(r, j), None{}, Tr.Tree.get(~U32, t, j)), dels.at(r, Tr.Tree.del(~U32, t, k), j),
        (%Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), j), Tb.pick(U32, U32.is_eq(k, j), None{}, Tr.Tree.get(~U32, t, j)), Tb.dict.del(~U32, t, k, j)) : {Tb.pick(U32, I.has(r, j), None{}, _) == Tb.pick(U32, U32.is_eq(k, j) || I.has(r, j), None{}, Tr.Tree.get(~U32, t, j)) : Maybe<&2, U32>};
          pick.two(U32, I.has(r, j), U32.is_eq(k, j), Tr.Tree.get(~U32, t, j))))

type Eq is Data:
  Eq{l: L.Link, d: I.Items(), t: Ro.Talk, ks: L.Us()}

def cells.know(q: Eq) -> Data:
  match q:
    case Eq{l, d, t, _}:
      Sl.Talks(l, d, t)

def cells.goal(q: Eq, +j: U32) -> Data:
  match q:
    case Eq{l, d, t, +ks}:
      {Ro.Table.get(~Bo.Item, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(t)), j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, dels(ks, L.Side.keys(L.Link.side(l, L.Who.out{}))), j), i => I.item(d, i)) : Maybe<&2, Bo.Item>}

def cells.pick(b: Bool, -u: Maybe<&2, Bo.Item>, -m: Maybe<&2, U32>, -d: I.Items(), h: {u == I.by(U32, Bo.Item, m, i => I.item(d, i)) : Maybe<&2, Bo.Item>}) -> {Tb.pick(Bo.Item, b, None{}, u) == I.by(U32, Bo.Item, Tb.pick(U32, b, None{}, m), i => I.item(d, i)) : Maybe<&2, Bo.Item>}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def cells.each(+q: Eq, +h: cells.know(q), +j: U32) -> cells.goal(q, j):
  match q:
    case Eq{+l, +d, +t, +ks}:
      +keys = {L.Side.keys(L.Link.side(l, L.Who.out{})) : L.Dict(U32)}
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(t)), j), Tb.pick(Bo.Item, I.has(ks, j), None{}, Ro.Table.get(~Bo.Item, Ro.Talk.got(t), j)), Op.table.cut(~Bo.Item, ks, Ro.Talk.got(t), j)) : {_ == I.by(U32, Bo.Item, Tr.Tree.get(~U32, dels(ks, keys), j), i => I.item(d, i)) : Maybe<&2, Bo.Item>}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, dels(ks, keys), j), Tb.pick(U32, I.has(ks, j), None{}, Tr.Tree.get(~U32, keys, j)), dels.at(ks, keys, j)) : {Tb.pick(Bo.Item, I.has(ks, j), None{}, Ro.Table.get(~Bo.Item, Ro.Talk.got(t), j)) == I.by(U32, Bo.Item, _, i => I.item(d, i)) : Maybe<&2, Bo.Item>}
      cells.pick(I.has(ks, j), Ro.Table.get(~Bo.Item, Ro.Talk.got(t), j), Tr.Tree.get(~U32, keys, j), d, Rm.got.at(l, d, t, h, j))

type Sd is Data:
  Sd{l: L.Link, d: I.Items()}

def self.know(q: Sd) -> Data:
  Unit

def self.goal(q: Sd, +k: U32) -> Data:
  match q:
    case Sd{l, +d}:
      Wi.Wide.at(I.l.node(l, k), d, d, k)

def self.at(b: Bool, -d: I.Items(), -k: U32) -> Wi.Wide.at(b, d, d, k):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def self.each(+q: Sd, +h: Unit, +k: U32) -> self.goal(q, k):
  match q:
    case Sd{+l, +d}:
      self.at(I.l.node(l, k), d, k)

def wide.self(+l: L.Link, +d: I.Items()) -> Wi.Wide(l, d, d):
  Ev.in(~Sd, ~self.know, ~self.goal, ~self.each, Sd{l, d}, Unit{})

def keep.to(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +m: L.Link, +c: Ro.Blocks(), +u: L.Dict(U32),
  tk: Tk.Tokens(r, l, d), st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b)), wd: Sl.Words(As.at(r, main, t, l, d, g, h, o, ns, names, b), a), hc: Rk.Cells(c, u, d), ho: Op.Once(~Bo.Item, c), z: Keep(l, m, d, g, h, u)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.with(t, c), m, names, b):
  match st z:
    case Tuple{+f, Tuple{hb, Tuple{hp, Tuple{ht, _}}}} Tuple{zf, Tuple{ze, Tuple{za, Tuple{+zn, Tuple{+zc, Tuple{zo, Tuple{z1, z2}}}}}}}:
      +s = {Sp.spots(l, d, g, h, f) : Wi.Spots(l, d, g, Sp.none())}
      +w = {wide.self(l, d) : Wi.Wide(l, d, d)}
      Tuple{d, Tuple{h, Tuple{o, Tuple{Tuple{Ln.tokens.calls(r, l, m, d, zc, tk),
            Tuple{Tuple{zf, Tuple{Rk.blocks(l, m, Bl.Mean{d, b, o, ns}, ze, hb), Tuple{hp, Tuple{Rk.talks(d, d, g, Sp.none(), l, m, u, t, c, s, w, zc, zo, hc, ho, ht), za}}}},
              As.words(r, main, t, l, d, g, h, o, ns, names, b, a, Sa.with(t, c), m, d, h, o, names, b, zn, Sp.like.with(t, c), As.word.self(L.Side.user(L.Link.side(l, L.Who.one{})), b), wd)}},
          Rk.beside(d, d, g, Sp.none(), l, m, s, w, zc, z1, z2, zn)}}}}

def keep.at(ks: L.Us(), +l: L.Link, +r: Ro.Run, +main: Bool, +t: Ro.Talk, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b))) ->
  K.P2(Keep(l, L.Link.unkeys(ks, L.Who.out{}, l), d, g, h, dels(ks, L.Side.keys(L.Link.side(l, L.Who.out{})))), Sl.Talks(l, d, t)):
  match st:
    case Tuple{f, Tuple{_, Tuple{_, Tuple{ht, ha}}}}:
      Tuple{unkeys(ks, l, d, g, h, Tuple{f, ha}), ht}

# LAW: the outside gives the cells ks up
def evict(+ks: L.Us(), +r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.with(t, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(t))), L.Link.unkeys(ks, L.Who.out{}, l), names, b):
  match y:
    case Tuple{tk, Tuple{+st, wd}}:
      +m = {L.Link.unkeys(ks, L.Who.out{}, l) : L.Link}
      +u = {dels(ks, L.Side.keys(L.Link.side(l, L.Who.out{}))) : L.Dict(U32)}
      +z = {keep.at(ks, l, r, main, t, d, g, h, o, ns, names, b, st) : K.P2(Keep(l, m, d, g, h, u), Sl.Talks(l, d, t))}
      +ht = {K.p2.snd(Keep(l, m, d, g, h, u), Sl.Talks(l, d, t), z) : Sl.Talks(l, d, t)}
      keep.to(r, main, t, l, d, g, h, o, ns, names, b, a, m, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(t)), u, tk, st, wd, Ev.in(~Eq, ~cells.know, ~cells.goal, ~cells.each, Eq{l, d, t, ks}, ht), Op.once.cut(~Bo.Item, ks, Ro.Talk.got(t), Sb.once.got(t, Sb.talks.once(l, d, t, ht))), K.p2.fst(Keep(l, m, d, g, h, u), Sl.Talks(l, d, t), z))
