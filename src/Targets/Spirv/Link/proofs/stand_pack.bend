# A turn that packs
# =================
#
# The pack puts boot, turn and all functions in an empty store. It says nothing of the row before.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./body_size.bend as B
import ./cells_row.bend as R
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./fit_sizes.bend as Z
import ./fun_edits.bend as Fe
import ./fun_runs.bend as Ru
import ./fun_steps.bend as Fu
import ./order.bend as Od
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./row_parts.bend as Rp
import ./stand.bend as St
import ./store_ops.bend as So
import ./store_state.bend as Ss
import ./store_steps.bend as Sp
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

# The width of boot in a pack
def Width(+bs: Fs()) -> Nat:
  Ff.Boot.width(Ff.Room.of(bs), bs)

# the store with boot alone
def Alone(+bs: Fs()) -> Dn():
  Fi.Boot.write(Fl.Boot(bs), Width(bs))

def Packed(+bs: Fs()) -> Dn():
  Rl.Relocation.news(Fl.Tail(bs), Alone(bs))

def Update(+bs: Fs(), +start: Fs(), +hs: Rl.Objects()) -> Rl.Update:
  Rl.Update.of(Packed(bs), start, hs, True{}, 0n)

def update.open(+bs: Fs(), +start: Fs(), +hs: Rl.Objects()) -> {Rl.Update.of(Rl.Relocation.news(Fl.Tail(bs), Fi.Boot.write(Fl.Boot(bs), Bool.pick(Nat, Nat.is_le(Rl.Bodies.width(Fl.Tail(bs), Nat.add(5n, B.Boot.most())), U32.to_nat(Lk.Box.limit(Lk.Box{}))), B.Boot.most(), R.Size(Fl.Boot(bs))))), start, hs, True{}, 0n) == Update(bs, start, hs) : Rl.Update}:
  %Equal.sym(Nat, Bool.pick(Nat, Nat.is_le(Rl.Bodies.width(Fl.Tail(bs), Nat.add(5n, B.Boot.most())), U32.to_nat(Lk.Box.limit(Lk.Box{}))), B.Boot.most(), R.Size(Fl.Boot(bs))), Ff.Boot.width(Ff.Room.of(bs), bs), Ff.width.is(bs)) : {Rl.Update.of(Rl.Relocation.news(Fl.Tail(bs), Fi.Boot.write(Fl.Boot(bs), _)), start, hs, True{}, 0n) == Update(bs, start, hs) : Rl.Update}
  {==}

def update.is(+bs: Fs(), +start: Fs(), +hs: Rl.Objects()) -> {Rl.Update.pack(Lk.Box{}, start, hs, bs) == Update(bs, start, hs) : Rl.Update}:
  Equal.trans(Rl.Update, Rl.Update.pack(Lk.Box{}, start, hs, bs), Rl.Update.of(Rl.Relocation.news(Fl.Tail(bs), Fi.Boot.write(Fl.Boot(bs), Bool.pick(Nat, Nat.is_le(Rl.Bodies.width(Fl.Tail(bs), Nat.add(5n, B.Boot.most())), U32.to_nat(Lk.Box.limit(Lk.Box{}))), B.Boot.most(), R.Size(Fl.Boot(bs))))), start, hs, True{}, 0n), Update(bs, start, hs), Fl.pack.is(bs, start, hs), update.open(bs, start, hs))

# A pack fits exactly when the fresh program does
# -----------------------------------------------

def pack.fresh(+bs: Fs(), +start: Fs(), +hs: Rl.Objects(), +most: U32, +sized: M.Sized(bs), +full: Z.Full(bs)) -> {Ff.Fit(Fl.First(Update(bs, start, hs), most)) == Ff.Asks(bs, most) : Bool}:
  +boot = Fl.Boot(bs)
  +p = Rl.Body.pieces(boot)
  Ff.pack.fits(Ff.Free(bs), Nt.Nat.fits(Fi.End(Fl.Tail(bs), p)), bs, Ff.Room.of(bs), sized, full, start, hs, most, {==}, {==}, {==}, Fl.boot.ends(boot, Width(bs), Fl.Tail(bs)))

# the step of a pack does not look at the program before
def Shift(d: Ed.Delta) -> Bool:
  match d:
    case Ed.Delta{_, _, _, s, _}:
      s

def write.shift(+j: Nat, +b: Cd.Body, d: Ed.Delta) -> {Shift(Ed.Delta.write(j, b, d)) == Shift(d) : Bool}:
  match d:
    case Ed.Delta{_, _, _, _, _}:
      {==}

def put.shift(m: Maybe<&2, Nat>, +k: S.Name(), +b: Cd.Body, +n: U32, d: Ed.Delta) -> {Shift(Ed.Delta.put.at(m, k, b, n, d)) == Shift(d) : Bool}:
  match m d:
    case Some{+j} +e:
      write.shift(j, b, e)
    case None{} Ed.Delta{_, _, _, _, _}:
      {==}

def one.shift(x: Rl.Fragment, +names: R.Names(), d: Ed.Delta) -> {Shift(Ed.Delta.put.body(x, names, d)) == Shift(d) : Bool}:
  match x d:
    case Rl.Fragment{+i, +n, +k, +ws} Ed.Delta{+ps, +ls, +bs, +s, +js}:
      +f = Rl.Fragment.fn(i)
      +key = Lk.Fn.key(f)
      put.shift(Ed.Places.slot(ps, key), key, Cd.Body.of(f, k, Rl.Fragment.words(ws, names)), U32.from_nat(n), Ed.Delta{ps, Lk.Labels.words(ws, ls), bs, s, js})

def all.shift(xs: P.Fs(), +names: R.Names(), +d: Ed.Delta) -> {Shift(Ed.Delta.put.bodies(xs, names, d)) == Shift(d) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +d1 = Ed.Delta.put.body(x, names, d)
      Equal.trans(Bool, Shift(Ed.Delta.put.bodies(rest, names, d1)), Shift(d1), Shift(d), all.shift(rest, names, d1), one.shift(x, names, d))

def finish.same(d: Ed.Delta, +ot: Nat, +oc: Nat, +others: List<&2, List<&2, Word(8n)>>, empty: Bool, +plan: Rl.Plan, +most: U32, +e: {Shift(d) == True{} : Bool}) ->
  {Ff.Fit(Ed.Step.finish(d, ot, oc, others, empty, Lk.Box{}, plan, most)) == Ff.Fit(Ed.Step.finish(d, 8n, 0n, Nil{}, True{}, Lk.Box{}, plan, most)) : Bool}:
  match d empty:
    case Ed.Delta{+ps, +ls, +bs, +s, +js} True{}:
      {==}
    case Ed.Delta{+ps, +ls, +bs, +s, +js} False{}:
      +end = Ff.Fit(Ed.Step.finish(Ed.Delta{ps, ls, bs, s, js}, 8n, 0n, Nil{}, True{}, Lk.Box{}, plan, most))
      %Equal.sym(Bool, s, True{}, e) : {Ff.Fit(Ed.Step.finish(Ed.Delta{ps, ls, bs, _, js}, ot, oc, others, False{}, Lk.Box{}, plan, most)) == Ff.Fit(Ed.Step.finish(Ed.Delta{ps, ls, bs, _, js}, 8n, 0n, Nil{}, True{}, Lk.Box{}, plan, most)) : Bool}
      {==}

def of.same(b: Bool, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +start: Fs(), +hs: Rl.Objects(), +ps: Pl.Places, +ls: Lb.Labels, +bs: Ed.Bodies.Tree(), +ot: Nat, +empty: Bool, +most: U32) ->
  {Ff.Fit(Ed.Step.install(Ct.If(~Rl.Update, b, u => Rl.Update{Rl.Plan{start, hs, Rl.Store{names, cl, t, count}}, True{}, Rl.Changes.list(0n, count, js)}, u => Rl.Update.duplicate{}), ps, ls, bs, ot, empty, Lk.Box{}, most)) ==
    Ff.Fit(Fl.First(Ct.If(~Rl.Update, b, u => Rl.Update{Rl.Plan{start, hs, Rl.Store{names, cl, t, count}}, True{}, Rl.Changes.list(0n, count, js)}, u => Rl.Update.duplicate{}), most)) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +none : Ed.Delta = Ed.Delta{Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, True{}, Nil{}}
      finish.same(Ed.Delta.put.bodies(Rl.Changes.list(0n, count, js), names, none), ot, Ed.Places.count(ps), Lb.Labels.others(ls), empty, Rl.Plan{start, hs, Rl.Store{names, cl, t, count}}, most,
        all.shift(Rl.Changes.list(0n, count, js), names, none))

def any.same(d: Dn(), +start: Fs(), +hs: Rl.Objects(), +ps: Pl.Places, +ls: Lb.Labels, +bs: Ed.Bodies.Tree(), +ot: Nat, +empty: Bool, +most: U32) ->
  {Ff.Fit(Ed.Step.install(Rl.Update.of(d, start, hs, True{}, 0n), ps, ls, bs, ot, empty, Lk.Box{}, most)) == Ff.Fit(Fl.First(Rl.Update.of(d, start, hs, True{}, 0n), most)) : Bool}:
  match d:
    case Rl.Relocation.duplicate{}:
      {==}
    case Rl.Relocation{Rl.Store{+names, +cl, +t, +count}, +js}:
      of.same(Nt.Nat.fits(count), names, cl, t, count, js, start, hs, ps, ls, bs, ot, empty, most)

# FACT: a turn that packs fits exactly when the fresh program does
def pack.fits(+bs: Fs(), +start: Fs(), +hs: Rl.Objects(), +ps: Pl.Places, +ls: Lb.Labels, +t: Ed.Bodies.Tree(), +ot: Nat, +empty: Bool, +most: U32, +sized: M.Sized(bs), +full: Z.Full(bs)) ->
  {Ff.Fit(Ed.Step.install(Update(bs, start, hs), ps, ls, t, ot, empty, Lk.Box{}, most)) == Ff.Asks(bs, most) : Bool}:
  Equal.trans(Bool, Ff.Fit(Ed.Step.install(Update(bs, start, hs), ps, ls, t, ot, empty, Lk.Box{}, most)), Ff.Fit(Fl.First(Update(bs, start, hs), most)), Ff.Asks(bs, most), any.same(Packed(bs), start, hs, ps, ls, t, ot, empty, most), pack.fresh(bs, start, hs, most, sized, full))

# The row of a pack
# -----------------

# the name k has the index i
def Named(d: Dn(), +k: S.Name(), +i: Nat) -> Data:
  match d:
    case Rl.Relocation.duplicate{}:
      Unit
    case Rl.Relocation{Rl.Store{names, _, _, _}, _}:
      {Nm.Trie.get(Nat, k, names) == Some{i} : Maybe<&2, Nat>}

def write.named(+j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +k: S.Name(), +i: Nat, h: {Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, Sp.Key(b), Some{j}, names)) == Some{i} : Maybe<&2, Nat>}) ->
  Named(Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, cl, t, count, js), k, i):
  +c = Tc.Held(j, w, p, b)
  %Equal.sym(Dn(), Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, cl, t, count, js), Fi.Store.at(Nm.Trie.set(Nat, Sp.Key(b), Some{j}, names), Tc.Added(b, j, cl), Rl.Table.set.u32(t, U32.from_nat(j), c), count, So.Changed(c, js)),
    So.write.held(j, w, p, b, names, cl, t, count, js)) : Named(_, k, i)
  h

def other.name(c: Bool, +k: S.Name(), +q: S.Name(), +names: R.Names(), +i: Nat, +e: {Sd.Name.is_eq(k, q) == c : Bool}, +h: {Nm.Trie.get(Nat, k, names) == Some{i} : Maybe<&2, Nat>}, +no: {Nm.Trie.get(Nat, q, names) == None{} : Maybe<&2, Nat>}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      K.none.some(Nat, {True{} == False{} : Bool}, i, K.sym_trans(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, names), None{}, Some{i}, no, (%Np.name.eq(k, q, e) : {Nm.Trie.get(Nat, _, names) == Some{i} : Maybe<&2, Nat>}; h)))
    case False{}:
      {==}

def set.other(+b: Cd.Body, +j: Nat, +names: R.Names(), +k: S.Name(), +i: Nat, +h: {Nm.Trie.get(Nat, k, names) == Some{i} : Maybe<&2, Nat>}, +no: {Sd.Name.is_eq(k, Sp.Key(b)) == False{} : Bool}) -> {Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, Sp.Key(b), Some{j}, names)) == Some{i} : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, Sp.Key(b), Some{j}, names)), Nm.Trie.get(Nat, k, names), Some{i}, Np.get.other(Nat, k, Sp.Key(b), Some{j}, names, no), h)

def place.named(m: Maybe<&2, Rl.Cell>, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +k: S.Name(), +i: Nat, +h: {Nm.Trie.get(Nat, k, names) == Some{i} : Maybe<&2, Nat>}, +no: {Sd.Name.is_eq(k, Sp.Key(b)) == False{} : Bool}) ->
  Named(Fu.Placed(m, b, names, cl, t, count, js), k, i):
  match m:
    case None{}:
      write.named(count, R.Size(b), Fu.Ps(b), b, names, cl, t, Nat.add(count, Fu.Ps(b)), T.Merge(js, Rl.Callers.get(cl, Sp.Key(b))), k, i, set.other(b, count, names, k, i, h, no))
    case Some{Rl.Cell{+j, +w, +p, +o}}:
      write.named(j, w, p, b, names, cl, t, count, T.Merge(js, Rl.Callers.get(cl, Sp.Key(b))), k, i, set.other(b, j, names, k, i, h, no))

def new.named.if(m: Maybe<&2, Nat>, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +k: S.Name(), +i: Nat, +h: {Nm.Trie.get(Nat, k, names) == Some{i} : Maybe<&2, Nat>}, +e: {Nm.Trie.get(Nat, Sp.Key(b), names) == m : Maybe<&2, Nat>}) ->
  Named(Ct.If(~Dn(), Maybe.is_none(&2, Nat, m), u => Fu.Placed(Fu.Room(t, R.Size(b), Fu.Ps(b)), b, names, cl, t, count, js), u => Rl.Relocation.duplicate{}), k, i):
  match m:
    case None{}:
      place.named(Fu.Room(t, R.Size(b), Fu.Ps(b)), b, names, cl, t, count, js, k, i, h, other.name(Sd.Name.is_eq(k, Sp.Key(b)), k, Sp.Key(b), names, i, {==}, h, e))
    case Some{_}:
      Unit{}

def new.named(+b: Cd.Body, d: Dn(), +k: S.Name(), +i: Nat, h: Named(d, k, i)) -> Named(Ru.New(b, d), k, i):
  match d:
    case Rl.Relocation.duplicate{}:
      Unit{}
    case Rl.Relocation{Rl.Store{+names, +cl, +t, +count}, +js}:
      new.named.if(Nm.Trie.get(Nat, Sp.Key(b), names), b, names, cl, t, count, js, k, i, h, {==})

def news.named(bs: Fs(), +d: Dn(), +k: S.Name(), +i: Nat, h: Named(d, k, i)) -> Named(Rl.Relocation.news(bs, d), k, i):
  match bs:
    case Nil{}:
      h
    case Con{+b, +rest}:
      news.named(rest, Ru.New(b, d), k, i, new.named(b, d, k, i, h))

def alone.named(+bs: Fs()) -> Named(Alone(bs), St.Key(), 0n):
  +boot = Fl.Boot(bs)
  %St.boot.key(bs) : Named(Alone(bs), _, 0n)
  write.named(0n, Width(bs), Fu.Ps(boot), boot, Nm.Trie.empty{}, Nm.Trie.empty{}, Bt.MonTree.none{}, Fu.Ps(boot), Bt.BitTree.none{}, Sp.Key(boot), 0n, Np.get.same(Nat, Sp.Key(boot), Some{0n}, Nm.Trie.empty{}))

# a wide cell has few pieces for its words
def boot.thin(z: Bool, +w: Nat, +b: Cd.Body, h: Fu.Slim(z, b), le: {Nat.is_le(R.Size(b), w) == True{} : Bool}) -> Fu.Thin(z, [Tc.Held(0n, w, Fu.Ps(b), b)]):
  match z:
    case False{}:
      Unit{}
    case True{}:
      (K.le.trans(Fu.Ps(b), Nat.double(R.Size(b)), Nat.double(w), h, K.double.le(R.Size(b), w, le)), Unit{})

def boot.width(+bs: Fs()) -> {Nat.is_le(R.Size(Fl.Boot(bs)), Width(bs)) == True{} : Bool}:
  B.width.le(Ff.Room.of(bs), Lk.Frames.pages(Fl.Top(bs)))

# boot alone is a row
def alone.has(+z: Bool, +bs: Fs(), +n: Nat, +sn: P.Small(n), +ok: Fu.Ok(z, Fl.Boot(bs)), +le: Z.Le(Fu.Ps(Fl.Boot(bs)), n)) -> Fu.Has<Alone(bs), z, Nil{}, Nm.Trie.empty{}, [Fl.Boot(bs)]>:
  +b = Fl.Boot(bs)
  +w = Width(bs)
  +p = Fu.Ps(b)
  Fu.Has{[Tc.Held(0n, w, p, b)],
    Sp.st.end(Nil{}, w, p, b, Nm.Trie.empty{}, Nm.Trie.empty{}, 0n, Bt.BitTree.none{}, So.small.of(p, n, sn, le), {==}, Tc.Trace.none{{==}, {==}, {==}}, {==}, Ss.Path.none{{==}}, Unit{}, Nil{}, Nm.Trie.empty{}, None{}, Unit{}, Unit{}, {==},
      Fu.fits.of(b, w, p, K.p2.fst(M.Sized([b]), Fu.Slim(z, b), ok), boot.width(bs), K.le.refl(p))),
    boot.thin(z, w, b, K.p2.snd(M.Sized([b]), Fu.Slim(z, b), ok), boot.width(bs)), (Rp.All([Tc.Held(0n, w, p, b)]), {==}), Od.refl([b])}

# FACT: a pack that ends well has all functions
def pack.has(+z: Bool, +bs: Fs(), +n: Nat, +sn: P.Small(n), +ob: Fu.Ok(z, Fl.Boot(bs)), +ot: Fe.Oks(z, Fl.Tail(bs)), +good: Ru.Good(Packed(bs), n)) -> Fu.Has<Packed(bs), z, Nil{}, Nm.Trie.empty{}, Ff.Whole(bs)>:
  +b = Fl.Boot(bs)
  +first = Ru.news.good(Fl.Tail(bs), Alone(bs), n, good)
  Fu.has.order(Packed(bs), z, Nil{}, Nm.Trie.empty{}, Od.Cat(Fl.Tail(bs), [b]), Ff.Whole(bs), Fe.news.st(Fl.Tail(bs), Alone(bs), z, Nil{}, Nm.Trie.empty{}, [b], n, sn, ot,
      alone.has(z, bs, n, sn, ob, Ru.write.count(0n, Width(bs), Fu.Ps(b), b, Nm.Trie.empty{}, Nm.Trie.empty{}, Bt.MonTree.none{}, Fu.Ps(b), Bt.BitTree.none{}, n, first)), Ru.news.go(Fl.Tail(bs), Alone(bs), n, good)),
    Od.then(Od.Cat(Fl.Tail(bs), [b]), Con{b, Od.Cat(Fl.Tail(bs), Nil{})}, Ff.Whole(bs), Od.sym(Con{b, Od.Cat(Fl.Tail(bs), Nil{})}, Od.Cat(Fl.Tail(bs), [b]), Od.move(Fl.Tail(bs), b, Nil{})),
      (%Equal.sym(Fs(), Od.Cat(Fl.Tail(bs), Nil{}), Fl.Tail(bs), K.app.nil(Cd.Body, Fl.Tail(bs))) : Od.Ord(Con{b, _}, Ff.Whole(bs)); Od.refl(Ff.Whole(bs)))))
