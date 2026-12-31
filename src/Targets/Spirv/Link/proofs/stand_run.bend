# A turn on a row
# ===============
#
# A turn puts the new start in the place of the old one, then goes over the edits, then writes boot again when the frames need
# other pages. After it the store has the functions of the new program.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Ns
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cache_homes.bend as Ch
import ./callers.bend as Cl
import ./cell_sums.bend as Cs
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./fit_order.bend as Fo
import ./fun_edits.bend as Fe
import ./fun_runs.bend as Ru
import ./fun_state.bend as Fa
import ./fun_steps.bend as Fu
import ./homes.bend as H
import ./mark_list.bend as Ml
import ./marks.bend as Mk
import ./order.bend as Od
import ./pieces.bend as P
import ./row_parts.bend as Rp
import ./store_ops.bend as So
import ./store_state.bend as Ss
import ./store_steps.bend as Sp
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

# A row before a turn
# -------------------

# both have the same names
def frag.same(ws: P.Ws(), +names: R.Names(), +cl: Rl.Callers(), +cs: R.Cells(), +tr: Tc.Trace<names, cl, cs>) -> Mk.Same(ws, Sa.Names.of(cs), names):
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      +k = Lk.Fn.key(f)
      Equal.cong(Maybe<&2, Nat>, P.Ws(), m => [Rl.Fragment.target(m)], Nm.Trie.get(Nat, k, Sa.Names.of(cs)), Nm.Trie.get(Nat, k, names),
        Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, names), Nm.Trie.get(Nat, k, Sa.Names.of(cs)), Tc.names.row(names, cl, cs, k, tr)))
    case Con{Cd.Word32.fn{_}, Con{_, _}}:
      {==}
    case Con{Cd.Word32.k{_}, _}:
      {==}
    case Con{Cd.Word32.label{_}, _}:
      {==}
    case Con{Cd.Word32.high{_, _}, _}:
      {==}

def start.marks(ys: P.Fs(), +xs: P.Fs(), +names: R.Names(), +cl: Rl.Callers(), +cs: R.Cells(), +tr: Tc.Trace<names, cl, cs>, h: Ml.Finds(ys, xs)) -> Mk.Marked(ys, Bt.BitTree.none{}, xs, Sa.Names.of(cs), names, None{}):
  match ys h:
    case Nil{} _:
      Unit{}
    case Con{+y, +rest} Tuple{e, more}:
      ((%Equal.sym(Maybe<&2, Rl.Fragment>, Cl.Get(Bt.BitTree.none{}, Mk.Idx(y)), None{}, Btp.get32.none(Rl.Fragment, U32.from_nat(Mk.Idx(y)))) : Mk.Good(_, xs, Sa.Names.of(cs), names, None{}, y); (e, frag.same(Mk.Fw(y), names, cl, cs, tr))),
        start.marks(rest, xs, names, cl, cs, tr, more))

def Start(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat) -> Dn():
  Fi.Store.at(names, cl, Sp.Tab(cs), count, Bt.BitTree.none{})

def start.has(+z: Bool, +cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +reals: L.Reals(cs), +thin: Fu.Thin(z, cs), +f: Fs(), +ord: Od.Ord(Sa.Funs(cs), f)) ->
  Fu.Has<Start(cs, names, cl, count), z, R.Frags(cs), Sa.Names.of(cs), f>:
  +n = R.row.numbered(cs, 0n, count, row)
  Fu.Has{cs, So.St{names, cl, count, Bt.BitTree.none{}, small, {==}, row, tr, {==}, Ss.Path.none{{==}}, reals, start.marks(R.Frags(cs), R.Frags(cs), names, cl, cs, tr, Ml.finds.all(R.Frags(cs), 0n, n))}, thin, Rp.grown.self(cs), ord}

# Boot
# ----

def Box() -> Lk.Box:
  Lk.Box{}

def boot.is(+bs: Fs()) -> {Fl.Boot(bs) == Rl.Boot.body(Lk.Box{}, Lk.Bodies.top(bs, 8n)) : Cd.Body}:
  {==}

def out.fn(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Ru.Fn.of(Cd.Out.body(o, f, k)) == f : Nt.Fn}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def BootOut(+top: Nat) -> Cd.Out:
  Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(U32.from_nat(top)))

def boot.fn(+top: Nat) -> {Ru.Fn.of(Rl.Boot.body(Lk.Box{}, top)) == Lk.Fn.boot() : Nt.Fn}:
  out.fn(BootOut(top), Lk.Fn.boot(), 0n)

# boot and turn need no more than the least frame
def whole.top(+top: Nat, +bs: Fs()) -> {Lk.Bodies.top(Con{Rl.Boot.body(Lk.Box{}, top), Fl.Tail(bs)}, 8n) == Lk.Bodies.top(bs, 8n) : Nat}:
  +b = Rl.Boot.body(Lk.Box{}, top)
  %Equal.sym(Nat, Lk.Bodies.top(Con{b, Fl.Tail(bs)}, 8n), Lk.Bodies.top(Fl.Tail(bs), Nat.max(H.Top(b), 8n)), Fl.top.con(b, Fl.Tail(bs), 8n)) : {_ == Lk.Bodies.top(bs, 8n) : Nat}
  %Equal.sym(Nat, H.Top(b), 0n, H.boot.top(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(U32.from_nat(top)))) : {Lk.Bodies.top(Fl.Tail(bs), Nat.max(_, 8n)) == Lk.Bodies.top(bs, 8n) : Nat}
  {==}

# Orders
# ------

def comm(+a: Fs(), +b: Fs()) -> Od.Ord(Od.Cat(a, b), Od.Cat(b, a)):
  %K.app.nil(Cd.Body, a) : Od.Ord(Od.Cat(a, b), Od.Cat(b, _))
  %K.app.nil(Cd.Body, b) : Od.Ord(Od.Cat(a, _), Od.Cat(b, Od.Cat(a, Nil{})))
  Od.past(a, b, Nil{})

def With(+b: Cd.Body, bs: Fs()) -> Fs():
  Con{b, Fl.Tail(bs)}

def with.order(+b: Cd.Body, +xs: Fs(), +ys: Fs(), +h: Od.Ord(xs, ys)) -> Od.Ord(With(b, xs), With(b, ys)):
  Od.cons(b, Fl.Tail(xs), Fl.Tail(ys), Od.cons(M.Turn(), xs, ys, h))

# boot and turn go past the functions xs
def with.past(+b: Cd.Body, +xs: Fs(), +ys: Fs()) -> Od.Ord(With(b, Od.Cat(xs, ys)), Od.Cat(xs, With(b, ys))):
  Od.then(With(b, Od.Cat(xs, ys)), Con{b, Od.Cat(xs, Fl.Tail(ys))}, Od.Cat(xs, With(b, ys)), Od.cons(b, Fl.Tail(Od.Cat(xs, ys)), Od.Cat(xs, Fl.Tail(ys)), Od.move(xs, M.Turn(), ys)), Od.move(xs, b, Fl.Tail(ys)))

def Prog(+g: Ch.Reg(), +rt: Fs(), +st: Fs()) -> Fs():
  Od.Cat(Ch.Flat(g), Od.Cat(rt, st))

def start.front(+b: Cd.Body, +g: Ch.Reg(), +rt: Fs(), +st: Fs()) -> Od.Ord(With(b, Prog(g, rt, st)), Od.Cat(st, With(b, Od.Cat(Ch.Flat(g), rt)))):
  +f = Ch.Flat(g)
  Od.then(With(b, Prog(g, rt, st)), With(b, Od.Cat(st, Od.Cat(f, rt))), Od.Cat(st, With(b, Od.Cat(f, rt))),
    with.order(b, Prog(g, rt, st), Od.Cat(st, Od.Cat(f, rt)), (%K.app.assoc(Cd.Body, f, rt, st) : Od.Ord(_, Od.Cat(st, Od.Cat(f, rt))); comm(Od.Cat(f, rt), st))), with.past(b, st, Od.Cat(f, rt)))

def homes.front(+b: Cd.Body, +g: Ch.Reg(), +rt: Fs(), +st: Fs()) -> Od.Ord(With(b, Prog(g, rt, st)), Od.Cat(Ch.Flat(g), With(b, Od.Cat(rt, st)))):
  with.past(b, Ch.Flat(g), Od.Cat(rt, st))

# The turn
# --------

def AfterStart(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +st0: Fs(), +st1: Fs()) -> Dn():
  Rl.Relocation.replace(st0, st1, Start(cs, names, cl, count))

def AfterEdits(+es: Fe.Es(), +cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +st0: Fs(), +st1: Fs()) -> Dn():
  Rl.Relocation.edits(es, AfterStart(cs, names, cl, count, st0, st1))

def TopOf(d: Dn()) -> Nat:
  match d:
    case Rl.Relocation.duplicate{}:
      8n
    case Rl.Relocation{Rl.Store{_, _, t, _}, _}:
      Rl.Size.top(Rl.Table.size(t))

# boot for the frames of d, when it was one for the frame top
def Booted(+d: Dn(), +top: Nat) -> Dn():
  +next = TopOf(d)
  Ct.If(~Dn(), Nat.is_eq(next, top), u => d, u => Rl.Relocation.replace([Rl.Boot.body(Lk.Box{}, top)], [Rl.Boot.body(Lk.Box{}, next)], d))

def top.at(-d: Dn(), -z: Bool, -xs: P.Fs(), -m0: R.Names(), +f: Fs(), h: Fu.Has<d, z, xs, m0, f>) -> {TopOf(d) == Lk.Bodies.top(f, 8n) : Nat}:
  match h:
    case Fu.Has{+cs, So.St{_, _, +count, _, +small, at, +row, _, _, _, _, _}, _, _, +ord}:
      %at : {TopOf(_) == Lk.Bodies.top(f, 8n) : Nat}
      Equal.trans(Nat, Rl.Size.top(Rl.Table.size(Sp.Tab(cs))), Lk.Bodies.top(Sa.Funs(cs), 8n), Lk.Bodies.top(f, 8n), Cs.table.top(cs, count, small, row), Fo.top.order(Sa.Funs(cs), f, ord, 8n))

# what boot needs
def BootGo(b: Bool, +d: Dn(), +top: Nat, +n: Nat) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Ru.ReplaceGo([Rl.Boot.body(Lk.Box{}, top)], [Rl.Boot.body(Lk.Box{}, TopOf(d))], d, n)

def booted.if(b: Bool, +d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +top: Nat, +bs: Fs(), +n: Nat, +sn: P.Small(n), h: Fu.Has<d, z, xs, m0, With(Rl.Boot.body(Lk.Box{}, top), bs)>, +ok: Fu.Ok(z, Rl.Boot.body(Lk.Box{}, TopOf(d))), +go: BootGo(b, d, top, n),
  +e: {Nat.is_eq(TopOf(d), top) == b : Bool}) ->
  Fu.Has<Ct.If(~Dn(), b, u => d, u => Rl.Relocation.replace([Rl.Boot.body(Lk.Box{}, top)], [Rl.Boot.body(Lk.Box{}, TopOf(d))], d)), z, xs, m0, With(Rl.Boot.body(Lk.Box{}, TopOf(d)), bs)>:
  match b:
    case True{}:
      %Equal.sym(Nat, TopOf(d), top, K.eq.nat(TopOf(d), top, e)) : Fu.Has<d, z, xs, m0, With(Rl.Boot.body(Lk.Box{}, _), bs)>
      h
    case False{}:
      Fe.replace.st([Rl.Boot.body(Lk.Box{}, top)], [Rl.Boot.body(Lk.Box{}, TopOf(d))], d, z, xs, m0, Fl.Tail(bs), n, sn, (ok, Unit{}), h, go)

# FACT: after the turn the store has the functions of the new program
def turn.has(+z: Bool, +cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +reals: L.Reals(cs), +thin: Fu.Thin(z, cs), +top: Nat, +g: Ch.Reg(), +rt: Fs(), +st0: Fs(), +st1: Fs(), +es: Fe.Es(),
  +ord: Od.Ord(Sa.Funs(cs), With(Rl.Boot.body(Lk.Box{}, top), Prog(g, rt, st0))), +n: Nat, +sn: P.Small(n), +ig: G.Is(Fs(), g), +fair: Tu.Fair(Fs(), es, g), +oe: Fe.EditsOk(z, es), +os: Fe.Oks(z, st1), +ob: Fu.Ok(z, Fl.Boot(Prog(G.Reg.edits(Fs(), es, g), rt, st1))),
  +g1: Ru.ReplaceGo(st0, st1, Start(cs, names, cl, count), n), +g2: Ru.EditsGo(es, AfterStart(cs, names, cl, count, st0, st1), n), +g3: BootGo(Nat.is_eq(TopOf(AfterEdits(es, cs, names, cl, count, st0, st1)), top), AfterEdits(es, cs, names, cl, count, st0, st1), top, n)) ->
  Fu.Has<Booted(AfterEdits(es, cs, names, cl, count, st0, st1), top), z, R.Frags(cs), Sa.Names.of(cs), Ff.Whole(Prog(G.Reg.edits(Fs(), es, g), rt, st1))>:
  +b = Rl.Boot.body(Lk.Box{}, top)
  +xs = R.Frags(cs)
  +m0 = Sa.Names.of(cs)
  +d0 = Start(cs, names, cl, count)
  +d1 = AfterStart(cs, names, cl, count, st0, st1)
  +d2 = AfterEdits(es, cs, names, cl, count, st0, st1)
  +new = G.Reg.edits(Fs(), es, g)
  +bs = Prog(new, rt, st1)
  +mid = Od.Cat(Ch.Flat(g), rt)
  +h0 = Fu.has.order(d0, z, xs, m0, With(b, Prog(g, rt, st0)), Od.Cat(st0, With(b, mid)), start.has(z, cs, names, cl, count, small, row, tr, reals, thin, With(b, Prog(g, rt, st0)), ord), start.front(b, g, rt, st0))
  +h1 = Fu.has.order(d1, z, xs, m0, Od.Cat(st1, With(b, mid)), Od.Cat(Ch.Flat(g), With(b, Od.Cat(rt, st1))), Fe.replace.st(st0, st1, d0, z, xs, m0, With(b, mid), n, sn, os, h0, g1),
    Od.then(Od.Cat(st1, With(b, mid)), With(b, Prog(g, rt, st1)), Od.Cat(Ch.Flat(g), With(b, Od.Cat(rt, st1))), Od.sym(With(b, Prog(g, rt, st1)), Od.Cat(st1, With(b, mid)), start.front(b, g, rt, st1)), homes.front(b, g, rt, st1)))
  +h2 : Fu.Has<d2, z, xs, m0, With(b, bs)> = Fu.has.order(d2, z, xs, m0, Od.Cat(Ch.Flat(new), With(b, Od.Cat(rt, st1))), With(b, bs), Fe.edits.st(es, d1, z, xs, m0, g, With(b, Od.Cat(rt, st1)), n, sn, g, ig, fair, Fe.same.fair(es, g, fair), oe, h1, g2),
    Od.sym(With(b, bs), Od.Cat(Ch.Flat(new), With(b, Od.Cat(rt, st1))), homes.front(b, new, rt, st1)))
  +et : {TopOf(d2) == Lk.Bodies.top(bs, 8n) : Nat} = Equal.trans(Nat, TopOf(d2), Lk.Bodies.top(With(b, bs), 8n), Lk.Bodies.top(bs, 8n), top.at(d2, z, xs, m0, With(b, bs), h2), whole.top(top, bs))
  %et : Fu.Has<Booted(d2, top), z, xs, m0, With(Rl.Boot.body(Lk.Box{}, _), bs)>
  booted.if(Nat.is_eq(TopOf(d2), top), d2, z, xs, m0, top, bs, n, sn, h2, (%Equal.sym(Nat, TopOf(d2), Lk.Bodies.top(bs, 8n), et) : Fu.Ok(z, Rl.Boot.body(Lk.Box{}, _)); ob), g3, {==})
