# lanes: the words of the task after the lane showed
# ==================================================
#
# N.Task.words after a turn that shows, from the same before it: the frames that the lane noted get entries, up to eight with its own work, and the others stay noted. xs: the new entries, zs: what stays noted. The list of all
# watched frames is the same, and so are the words 20 and 21; the word 45 counts all of them now. The word 44 may go on over one closed entry when the lane saves (skip). The links of the entries are a premise (./lanes_shows_entries.bend), as are the two clauses of the memory
# (./lanes_shows_list.bend and ./lanes_shows_watched.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/spots_far.bend as Sf
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl

def Entries() -> Data:
  List<&2, S.Entry>

def Noteds() -> Data:
  List<&2, S.Noted>

def Frs() -> Data:
  List<&2, S.Frames()>

# The lists
# ---------

# the frame that the lane noted for this entry
def Of(x: Rl.New) -> S.Noted:
  match x:
    case Rl.New.offer{o, fs, _, _, _, _, _}:
      S.Noted{S.Offer.frame(o), fs}
    case Rl.New.closed{f, fs, _, _, _, _, _}:
      S.Noted{f, fs}

def All(xs: Rl.News(), zs: Noteds()) -> Noteds():
  match xs:
    case Nil{}:
      zs
    case Con{x, rest}:
      Con{Of(x), All(rest, zs)}

def Es(es: Entries(), +xs: Rl.News(), +a: Nat) -> Entries():
  List.append(&2, S.Entry, es, Rl.Entries(xs, a))

def new.con(x: Rl.New, +a: Nat, +more: Entries(), +rest: Noteds(), +zs: Noteds(), h: {S.Watched.entries(more, S.Watched.noted(zs)) == S.Watched.noted(rest) : Frs()}) -> {S.Watched.entries(Con{Rl.New.entry(x, a), more}, S.Watched.noted(zs)) == S.Watched.noted(Con{Of(x), rest}) : Frs()}:
  match x:
    case Rl.New.offer{S.Offer{+f, +b}, +fs, _, _, _, _, _}:
      Equal.cong(Frs(), Frs(), q => Con{Con{f, fs}, q}, S.Watched.entries(more, S.Watched.noted(zs)), S.Watched.noted(rest), h)
    case Rl.New.closed{+f, +fs, _, _, _, _, _}:
      Equal.cong(Frs(), Frs(), q => Con{Con{f, fs}, q}, S.Watched.entries(more, S.Watched.noted(zs)), S.Watched.noted(rest), h)

def new.same(xs: Rl.News(), +a: Nat, +zs: Noteds()) -> {S.Watched.entries(Rl.Entries(xs, a), S.Watched.noted(zs)) == S.Watched.noted(All(xs, zs)) : Frs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +b = Rs.Next(Rl.New.one(x), a)
      new.con(x, a, Rl.Entries(rest, b), All(rest, zs), zs, new.same(rest, b, zs))

# LEMMA: all frames that the lane watches, in their order
def frames.same(es: Entries(), +xs: Rl.News(), +a: Nat, +zs: Noteds()) -> {S.Watched.entries(Es(es, xs, a), S.Watched.noted(zs)) == S.Watched.entries(es, S.Watched.noted(All(xs, zs))) : Frs()}:
  match es:
    case Nil{}:
      new.same(xs, a, zs)
    case Con{+e, +more}:
      Equal.cong(Frs(), Frs(), q => Con{S.Entry.watch(e), q}, S.Watched.entries(Es(more, xs, a), S.Watched.noted(zs)), S.Watched.entries(more, S.Watched.noted(All(xs, zs))), frames.same(more, xs, a, zs))

def Len(es: Entries()) -> Nat:
  List.length(&2, S.Entry, es)

def Lens(xs: Noteds()) -> Nat:
  List.length(&2, S.Noted, xs)

def len.new(xs: Rl.News(), +a: Nat, +zs: Noteds()) -> {Nat.add(Len(Rl.Entries(xs, a)), Lens(zs)) == Lens(All(xs, zs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +b = Rs.Next(Rl.New.one(x), a)
      Equal.cong(Nat, Nat, q => 1n+q, Nat.add(Len(Rl.Entries(rest, b)), Lens(zs)), Lens(All(rest, zs)), len.new(rest, b, zs))

def len.all(es: Entries(), +xs: Rl.News(), +a: Nat, +zs: Noteds()) -> {Nat.add(Len(Es(es, xs, a)), Lens(zs)) == Nat.add(Len(es), Lens(All(xs, zs))) : Nat}:
  match es:
    case Nil{}:
      len.new(xs, a, zs)
    case Con{+e, +more}:
      Equal.cong(Nat, Nat, q => 1n+q, Nat.add(Len(Es(more, xs, a)), Lens(zs)), Nat.add(Len(more), Lens(All(xs, zs))), len.all(more, xs, a, zs))

# LEMMA: and how many they are
def count.same(+own: Maybe<&2, S.Own>, +es: Entries(), +xs: Rl.News(), +a: Nat, +zs: Noteds()) -> {N.Task.count(own, Es(es, xs, a), zs) == N.Task.count(own, es, All(xs, zs)) : Nat}:
  +o = S.Own.count(own)
  %Equal.sym(Nat, Nat.add(Nat.add(o, Len(Es(es, xs, a))), Lens(zs)), Nat.add(o, Nat.add(Len(Es(es, xs, a)), Lens(zs))), K.add.assoc(o, Len(Es(es, xs, a)), Lens(zs))) : {_ == Nat.add(Nat.add(o, Len(es)), Lens(All(xs, zs))) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(o, Len(es)), Lens(All(xs, zs))), Nat.add(o, Nat.add(Len(es), Lens(All(xs, zs)))), K.add.assoc(o, Len(es), Lens(All(xs, zs)))) : {Nat.add(o, Nat.add(Len(Es(es, xs, a)), Lens(zs))) == _ : Nat}
  Equal.cong(Nat, Nat, q => Nat.add(o, q), Nat.add(Len(Es(es, xs, a)), Lens(zs)), Nat.add(Len(es), Lens(All(xs, zs))), len.all(es, xs, a, zs))

# The counts
# ----------

def wait.new(xs: Rl.News(), +a: Nat) -> N.Entries.wait(Rl.Entries(xs, a)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Rl.New.offer{+o, +fs, +m, +c, +fl, +fh, +fw}, +rest}:
      wait.new(rest, Rs.Next(Rl.New.one(Rl.New.offer{o, fs, m, c, fl, fh, fw}), a))
    case Con{Rl.New.closed{+f, +fs, +m, +c, +fl, +fh, +fw}, +rest}:
      wait.new(rest, Rs.Next(Rl.New.one(Rl.New.closed{f, fs, m, c, fl, fh, fw}), a))

def wait.app(os: Entries(), +ys: Entries(), h: N.Entries.wait(os), g: N.Entries.wait(ys)) -> N.Entries.wait(List.append(&2, S.Entry, os, ys)):
  match os h:
    case Nil{} _:
      g
    case Con{S.Entry{_, _, S.Phase.open{}, _}, rest} t:
      wait.app(rest, ys, t, g)
    case Con{S.Entry.closed{_, _}, rest} t:
      wait.app(rest, ys, t, g)
    case Con{S.Entry{_, _, S.Phase.given{}, _}, _} e:
      match e:
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, _} e:
      match e:

# whether frames stay noted: then there are eight entries
def Full(+k: Nat, zs: Noteds()) -> Data:
  match zs:
    case Nil{}:
      Unit
    case Con{_, _}:
      {k == N.Offers.most() : Nat}

# the word 45 is the word 20 now
def ripe(+k: Nat, zs: Noteds(), +v: Mm.Buffers, +two: Nat, +fits: Pc.Fits(Nat.add(k, Lens(zs))), l20: S.Link.is(v, two, 20, Gr.U(Nat.add(k, Lens(zs)))), f: Full(k, zs)) ->
  Gc.Alt({Gr.U(Nat.add(k, Lens(zs))) == Gr.U(k) : U32}, Gc.And({k == N.Offers.most() : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(v, two, 20, y), Gc.And(S.Yes(U32.is_le(8, Gr.U(Nat.add(k, Lens(zs))))), S.Yes(U32.is_le(Gr.U(Nat.add(k, Lens(zs))), y))))))):
  match zs f:
    case Nil{} _:
      Inl{Equal.cong(Nat, U32, q => Gr.U(q), Nat.add(k, 0n), k, K.add.zero(k))}
    case Con{+z, +rest} +e:
      +n = Nat.add(k, 1n+Lens(rest))
      Inr{(e, (Gr.U(n), (l20, (Sf.le(8n, n, {==}, fits, (%e : Gc.Le(_, n); K.le.add(k, 1n+Lens(rest)))), Sf.le(n, n, fits, fits, K.le.refl(n))))))}

# fc counts the entries before the first one that may be open, with the own work: none of them is open, and nobody has one of the others. As N.Entries.count says it of the word 44
def Marks(+o: Nat, +es: Entries(), +fc: U32) -> Data:
  Hp.Ex(Entries(), ds => Hp.Ex(Entries(), os => Gc.And({es == List.append(&2, S.Entry, ds, os) : Entries()}, Gc.And({S.Entries.open(ds) == Nil{} : List<&2, Nat>}, Gc.And(N.Entries.wait(os), {fc == Gr.U(Nat.add(o, Len(ds))) : U32})))))

# LEMMA: the new entries go behind them
def marks(+u: Mm.Buffers, +two: Nat, +o: Nat, +es: Entries(), +xs: Rl.News(), +a: Nat, +fc: U32, +l44: S.Link.is(u, two, 44, fc), h: N.Entries.count(u, two, o, es)) -> Marks(o, Es(es, xs, a), fc):
  (+ds, (+os, (+e, (+op, (w, (_, (h44, _))))))) = h
  +ys = Rl.Entries(xs, a)
  (ds, (List.append(&2, S.Entry, os, ys), (Equal.trans(Entries(), Es(es, xs, a), List.append(&2, S.Entry, List.append(&2, S.Entry, ds, os), ys), List.append(&2, S.Entry, ds, List.append(&2, S.Entry, os, ys)), Equal.cong(Entries(), Entries(), q => List.append(&2, S.Entry, q, ys), es, List.append(&2, S.Entry, ds, os), e), K.app.assoc(S.Entry, ds, os, ys)),
    (op, (wait.app(os, ys, w, wait.new(xs, a)), K.some.inj(U32, fc, Gr.U(Nat.add(o, Len(ds))), Equal.trans(Maybe<&2, U32>, Some{fc}, S.Link(u, two, 44), Some{Gr.U(Nat.add(o, Len(ds)))}, Equal.sym(Maybe<&2, U32>, S.Link(u, two, 44), Some{fc}, l44), h44)))))))

# LAW: v: the buffers after the turn, where the word 45 is the word 20
def counts(+v: Mm.Buffers, +two: Nat, +o: Nat, +es: Entries(), +zs: Noteds(), +fc: U32, +l44: S.Link.is(v, two, 44, fc), +le: Gc.Le(Nat.add(o, Len(es)), N.Offers.most()), +fits: Pc.Fits(Nat.add(Nat.add(o, Len(es)), Lens(zs))),
  +l20: S.Link.is(v, two, 20, Gr.U(Nat.add(Nat.add(o, Len(es)), Lens(zs)))), +l45: S.Link.is(v, two, 45, Gr.U(Nat.add(Nat.add(o, Len(es)), Lens(zs)))), +f: Full(Nat.add(o, Len(es)), zs), h: Marks(o, es, fc)) -> N.Entries.count(v, two, o, es):
  (+ds, (+os, (e, (op, (w, +ef))))) = h
  +k = Nat.add(o, Len(es))
  (ds, (os, (e, (op, (w, (le, ((%ef : S.Link.is(v, two, 44, _); l44), (Gr.U(Nat.add(k, Lens(zs))), (l45, ripe(k, zs, v, two, fits, l20, f))))))))))

# The save goes on over a closed entry
# ------------------------------------

# an offer has a record, and that is not at 0
def Ids(es: Entries()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Ids(rest)
    case Con{S.Entry{+id, _, _, _}, rest}:
      Gc.And({U32.is_eq(S.Bytes(id), 0) == False{} : Bool}, Ids(rest))

def ids.end(ds: Entries(), +os: Entries(), h: Ids(List.append(&2, S.Entry, ds, os))) -> Ids(os):
  match ds h:
    case Nil{} g:
      g
    case Con{S.Entry.closed{_, _}, rest} g:
      ids.end(rest, os, g)
    case Con{S.Entry{_, _, _, _}, rest} Tuple{_, g}:
      ids.end(rest, os, g)

# the links of the last entries
def offers.end(ds: Entries(), +os: Entries(), +v: Mm.Buffers, +two: Nat, +n: Nat, h: S.Offers.at(List.append(&2, S.Entry, ds, os), v, two, Gr.U(Rl.Rec(n)))) -> S.Offers.at(os, v, two, Gr.U(Rl.Rec(Nat.add(n, Len(ds))))):
  match ds h:
    case Nil{} g:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : S.Offers.at(os, v, two, Gr.U(Rl.Rec(_)))
      g
    case Con{S.Entry.closed{_, _}, +rest} Tuple{_, g}:
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) : S.Offers.at(os, v, two, Gr.U(Rl.Rec(_)))
      offers.end(rest, os, v, two, 1n+n, (%Rl.next(n) : S.Offers.at(List.append(&2, S.Entry, rest, os), v, two, _); g))
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{_, g}:
      %Equal.sym(Nat, Nat.add(n, 1n+Len(rest)), 1n+Nat.add(n, Len(rest)), K.add.succ(n, Len(rest))) : S.Offers.at(os, v, two, Gr.U(Rl.Rec(_)))
      offers.end(rest, os, v, two, 1n+n, (%Rl.next(n) : S.Offers.at(List.append(&2, S.Entry, rest, os), v, two, _); g))

def Is.nil(xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{_, _}:
      Empty

def con.no(-T: Data, +id: Nat, +xs: List<&2, Nat>, e: {Con{id, xs} == Nil{} : List<&2, Nat>}) -> T:
  Empty.absurd(T, (%Equal.sym(List<&2, Nat>, Con{id, xs}, Nil{}, e) : Is.nil(_); Unit{}))

def open.app(ds: Entries(), +os: Entries(), h: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, g: {S.Entries.open(os) == Nil{} : List<&2, Nat>}) -> {S.Entries.open(List.append(&2, S.Entry, ds, os)) == Nil{} : List<&2, Nat>}:
  match ds h:
    case Nil{} _:
      g
    case Con{S.Entry{+id, _, S.Phase.open{}, _}, +rest} e:
      con.no({Con{id, S.Entries.open(List.append(&2, S.Entry, rest, os))} == Nil{} : List<&2, Nat>}, id, S.Entries.open(rest), e)
    case Con{S.Entry{_, _, S.Phase.given{}, _}, rest} e:
      open.app(rest, os, e, g)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, rest} e:
      open.app(rest, os, e, g)
    case Con{S.Entry.closed{_, _}, rest} e:
      open.app(rest, os, e, g)

def len.app(ds: Entries(), +os: Entries()) -> {Len(List.append(&2, S.Entry, ds, os)) == Nat.add(Len(ds), Len(os)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, q => 1n+q, Len(List.append(&2, S.Entry, rest, os)), Nat.add(Len(rest), Len(os)), len.app(rest, os))

def lt.no(-T: Data, +x: U32, +h: {U32.is_lt(x, x) == True{} : Bool}) -> T:
  K.ft(T, Equal.trans(Bool, True{}, U32.is_lt(x, x), False{}, Equal.sym(Bool, U32.is_lt(x, x), True{}, h), Q.lt.not(x, x, h)))

# with no entry behind them the lane does not go on: they are all, or eight
def none(+n: Nat, zs: Noteds(), +fc: U32, +ef: {fc == Gr.U(n) : U32}, a: {U32.is_lt(fc, Gr.U(Nat.add(n, Lens(zs)))) == True{} : Bool}, b: {U32.is_lt(fc, 8) == True{} : Bool}, f: Full(n, zs)) -> Empty:
  match zs a f:
    case Nil{} a _:
      lt.no(Empty, fc, (%Equal.sym(U32, fc, Gr.U(n), ef) : {U32.is_lt(fc, _) == True{} : Bool}; %K.add.zero(n) : {U32.is_lt(fc, Gr.U(_)) == True{} : Bool}; a))
    case Con{_, _} _ e:
      lt.no(Empty, fc, (%Equal.sym(U32, fc, 8, Equal.trans(U32, fc, Gr.U(n), 8, ef, Equal.cong(Nat, U32, q => Gr.U(q), n, 8n, e))) : {U32.is_lt(fc, _) == True{} : Bool}; b))

def at.rec(+n: Nat) -> {U32.add(64, U32.shln(Gr.U(n), 1n)) == Gr.U(Rl.Rec(n)) : U32}:
  %Equal.sym(U32, U32.shln(Gr.U(n), 1n), Gr.U(Nat.double(n)), Rl.shift(n)) : {U32.add(64, _) == Gr.U(Rl.Rec(n)) : U32}
  Equal.sym(U32, Gr.U(Rl.Rec(n)), U32.add(64, Gr.U(Nat.double(n))), Gr.nat(64n, Nat.double(n)))

def more(+ds: Entries(), +f: Fl.Frame, +fs: S.Frames(), +rest: Entries(), +es: Entries(), +o: Nat, +fc: U32, e: {es == List.append(&2, S.Entry, ds, Con{S.Entry.closed{f, fs}, rest}) : Entries()}, op: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, w: N.Entries.wait(rest), ef: {fc == Gr.U(Nat.add(o, Len(ds))) : U32}) -> Marks(o, es, U32.add(fc, 1)):
  +x = {S.Entry.closed{f, fs} : S.Entry}
  +ds2 = List.append(&2, S.Entry, ds, [x])
  +n = Nat.add(o, Len(ds))
  (ds2, (rest, (Equal.trans(Entries(), es, List.append(&2, S.Entry, ds, Con{x, rest}), List.append(&2, S.Entry, ds2, rest), e, Equal.sym(Entries(), List.append(&2, S.Entry, ds2, rest), List.append(&2, S.Entry, ds, Con{x, rest}), K.app.assoc(S.Entry, ds, [x], rest))),
    (open.app(ds, [x], op, {==}), (w, (%Equal.sym(U32, fc, Gr.U(n), ef) : {U32.add(_, 1) == Gr.U(Nat.add(o, Len(ds2))) : U32}; %Gr.nat(n, 1n) : {_ == Gr.U(Nat.add(o, Len(ds2))) : U32};
      Equal.cong(Nat, U32, q => Gr.U(q), Nat.add(n, 1n), Nat.add(o, Len(ds2)), Equal.trans(Nat, Nat.add(n, 1n), Nat.add(o, Nat.add(Len(ds), 1n)), Nat.add(o, Len(ds2)), K.add.assoc(o, Len(ds), 1n),
        Equal.cong(Nat, Nat, q => Nat.add(o, q), Nat.add(Len(ds), 1n), Len(ds2), Equal.sym(Nat, Len(ds2), Nat.add(Len(ds), 1n), len.app(ds, [x])))))))))))

def skip.of(os: Entries(), +ds: Entries(), +es: Entries(), +zs: Noteds(), +v: Mm.Buffers, +two: Nat, +o: Nat, +fc: U32, +e: {es == List.append(&2, S.Entry, ds, os) : Entries()}, +op: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, w: N.Entries.wait(os), +ef: {fc == Gr.U(Nat.add(o, Len(ds))) : U32}, id: Ids(os),
  of: S.Offers.at(os, v, two, Gr.U(Rl.Rec(Nat.add(o, Len(ds))))), rz: S.Link.is(v, two, Gr.U(Rl.Rec(Nat.add(o, Len(ds)))), 0), a: {U32.is_lt(fc, Gr.U(Nat.add(Nat.add(o, Len(es)), Lens(zs)))) == True{} : Bool}, b: {U32.is_lt(fc, 8) == True{} : Bool}, f: Full(Nat.add(o, Len(es)), zs)) -> Marks(o, es, U32.add(fc, 1)):
  match os w id of:
    case Nil{} _ _ _:
      +z = {Equal.trans(Nat, Len(es), Len(List.append(&2, S.Entry, ds, Nil{})), Len(ds), Equal.cong(Entries(), Nat, q => Len(q), es, List.append(&2, S.Entry, ds, Nil{}), e), Equal.trans(Nat, Len(List.append(&2, S.Entry, ds, Nil{})), Nat.add(Len(ds), 0n), Len(ds), len.app(ds, Nil{}), K.add.zero(Len(ds)))) : {Len(es) == Len(ds) : Nat}}
      Empty.absurd(Marks(o, es, U32.add(fc, 1)), none(Nat.add(o, Len(ds)), zs, fc, ef, (%z : {U32.is_lt(fc, Gr.U(Nat.add(Nat.add(o, _), Lens(zs)))) == True{} : Bool}; a), b, (%z : Full(Nat.add(o, _), zs); f)))
    case Con{S.Entry.closed{+g, +fs}, +rest} w1 _ _:
      more(ds, g, fs, rest, es, o, fc, e, op, w1, ef)
    case Con{S.Entry{+i, _, +p, _}, _} _ Tuple{ne, _} Tuple{Tuple{x, _}, _}:
      K.ft(Marks(o, es, U32.add(fc, 1)), Equal.trans(Bool, True{}, U32.is_eq(S.Bytes(i), 0), False{}, (%Equal.sym(U32, S.Bytes(i), 0, K.some.inj(U32, S.Bytes(i), 0, Equal.trans(Maybe<&2, U32>, Some{S.Bytes(i)}, S.Link(v, two, Gr.U(Rl.Rec(Nat.add(o, Len(ds))))), Some{0}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, Gr.U(Rl.Rec(Nat.add(o, Len(ds))))), Some{S.Bytes(i)}, x), rz))) : {True{} == U32.is_eq(_, 0) : Bool}; {==}), ne))

# LAW: G.Skip of ../../Machine/group.bend, when the entry fc is there and has no record
def skip(+es: Entries(), +zs: Noteds(), +v: Mm.Buffers, +two: Nat, +o: Nat, +fc: U32, +ids: Ids(es), +of: S.Offers.at(es, v, two, Gr.U(Rl.Rec(o))), +rz: S.Link.is(v, two, U32.add(64, U32.shln(fc, 1n)), 0), +a: {U32.is_lt(fc, Gr.U(Nat.add(Nat.add(o, Len(es)), Lens(zs)))) == True{} : Bool}, +b: {U32.is_lt(fc, 8) == True{} : Bool}, +f: Full(Nat.add(o, Len(es)), zs),
  h: Marks(o, es, fc)) -> Marks(o, es, U32.add(fc, 1)):
  (+ds, (+os, (+e, (+op, (w, +ef))))) = h
  +n = Nat.add(o, Len(ds))
  skip.of(os, ds, es, zs, v, two, o, fc, e, op, w, ef, ids.end(ds, os, (%e : Ids(_); ids)), offers.end(ds, os, v, two, o, (%e : S.Offers.at(_, v, two, Gr.U(Rl.Rec(o))); of)), (%at.rec(n) : S.Link.is(v, two, _, 0); %ef : S.Link.is(v, two, U32.add(64, U32.shln(_, 1n)), 0); rz), a, b, f)

# The task
# --------

# LEMMA: when the word 44 stays
def join(+u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +c: Ss.Call, +own: Bool, +fs: Frs(), +e20: {S.Link(v, two, 20) == S.Link(u, two, 20) : Maybe<&2, U32>}, +e21: {S.Link(v, two, 21) == S.Link(u, two, 21) : Maybe<&2, U32>}, +e44: {S.Link(v, two, 44) == S.Link(u, two, 44) : Maybe<&2, U32>}, h: N.Join.now(u, two, c, own, fs)) -> N.Join.now(v, two, c, own, fs):
  match h:
    case Inl{Tuple{a, Tuple{Tuple{+x, Tuple{b, Tuple{d, p}}}, en}}}:
      Inl{(Equal.trans(Maybe<&2, U32>, S.Link(v, two, 21), S.Link(u, two, 21), Some{1}, e21, a), ((x, (Equal.trans(Maybe<&2, U32>, S.Link(v, two, 20), S.Link(u, two, 20), Some{x}, e20, b), (Equal.trans(Maybe<&2, U32>, S.Link(v, two, 44), S.Link(u, two, 44), Some{x}, e44, d), p))), en))}
    case Inr{Tuple{a, b}}:
      Inr{(Equal.trans(Maybe<&2, U32>, S.Link(v, two, 21), S.Link(u, two, 21), Some{0}, e21, a), b)}

def owned(+own: Maybe<&2, S.Own>, +b: Bool, +es: Entries(), +xs: Rl.News(), +a: Nat, +zs: Noteds()) -> {S.Watched.own(own, b, S.Watched.entries(Es(es, xs, a), S.Watched.noted(zs))) == S.Watched.own(own, b, S.Watched.entries(es, S.Watched.noted(All(xs, zs)))) : Frs()}:
  Equal.cong(Frs(), Frs(), q => S.Watched.own(own, b, q), S.Watched.entries(Es(es, xs, a), S.Watched.noted(zs)), S.Watched.entries(es, S.Watched.noted(All(xs, zs))), frames.same(es, xs, a, zs))

# LAW. room and watch: the two clauses of the memory after the turn, on the list as it was
def words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: Entries(), +xs: Rl.News(), +a: Nat, +zs: Noteds(), +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +s: S.Space, +s2: S.Space,
  +e20: {S.Link(v, two, 20) == S.Link(u, two, 20) : Maybe<&2, U32>}, +fc: U32, +l44: S.Link.is(v, two, 44, fc), +mk: Marks(S.Own.count(own), Es(es, xs, a), fc), +e45: {S.Link(v, two, 45) == S.Link(u, two, 20) : Maybe<&2, U32>},
  +le: Gc.Le(Nat.add(S.Own.count(own), Len(Es(es, xs, a))), N.Offers.most()), +fits: Pc.Fits(N.Task.count(own, es, All(xs, zs))), +f: Full(Nat.add(S.Own.count(own), Len(Es(es, xs, a))), zs), ow: S.Own.at(own, v, two), of: S.Offers.at(Es(es, xs, a), v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  jn: N.Join.now(v, two, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(All(xs, zs))))), jg: N.Join.given(v, two, Es(es, xs, a)), room: N.Room.now(k, s2, N.Task.count(own, es, All(xs, zs))), watch: N.Watched.at(S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(All(xs, zs)))), k, S.Space.lay(s2), shown2, S.Space.watch(s2, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))),
  h: N.Task.words(own, c, w, es, All(xs, zs), Nil{}, u, two, S.Cells{m, shown, notes, ss}, s)) -> N.Task.words(own, c, w, Es(es, xs, a), zs, Nil{}, v, two, S.Cells{k, shown2, notes2, ss2}, s2):
  (_, (l20, _)) = h
  +o = S.Own.count(own)
  +n = N.Task.count(own, es, All(xs, zs))
  +n2 = N.Task.count(own, Es(es, xs, a), zs)
  +en = {count.same(own, es, xs, a, zs) : {n2 == n : Nat}}
  +ez = K.add.zero(n)
  +b = S.Call.is_own(own, c)
  +fs = S.Watched.own(own, b, S.Watched.entries(es, S.Watched.noted(All(xs, zs))))
  +fs2 = S.Watched.own(own, b, S.Watched.entries(Es(es, xs, a), S.Watched.noted(zs)))
  +ef = {owned(own, b, es, xs, a, zs) : {fs2 == fs : Frs()}}
  +u20 = {(%ez : S.Link.is(u, two, 20, Gr.U(_)); l20) : S.Link.is(u, two, 20, Gr.U(n))}
  +m20 = {(%Equal.sym(Nat, n2, n, en) : S.Link.is(v, two, 20, Gr.U(_)); Equal.trans(Maybe<&2, U32>, S.Link(v, two, 20), S.Link(u, two, 20), Some{Gr.U(n)}, e20, u20)) : S.Link.is(v, two, 20, Gr.U(n2))}
  +m45 = {(%Equal.sym(Nat, n2, n, en) : S.Link.is(v, two, 45, Gr.U(_)); Equal.trans(Maybe<&2, U32>, S.Link(v, two, 45), S.Link(u, two, 20), Some{Gr.U(n)}, e45, u20)) : S.Link.is(v, two, 45, Gr.U(n2))}
  (counts(v, two, o, Es(es, xs, a), zs, fc, l44, le, (%Equal.sym(Nat, n2, n, en) : Pc.Fits(_); fits), m20, m45, f, mk), ((%Equal.sym(Nat, Nat.add(n2, 0n), n2, K.add.zero(n2)) : S.Link.is(v, two, 20, Gr.U(_)); m20), (ow, (of,
    (((%Equal.sym(Frs(), fs2, fs, ef) : N.Join.now(v, two, c, b, _); jn), jg), ((%Equal.sym(Nat, n2, n, en) : N.Room.now(k, s2, _); room),
      (%Equal.sym(Frs(), fs2, fs, ef) : N.Watched.at(_, k, S.Space.lay(s2), shown2, S.Space.watch(s2, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))); watch)))))))
