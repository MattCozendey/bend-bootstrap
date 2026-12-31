# lanes: the words of the task after the lane showed
# ==================================================
#
# N.Task.words after a turn that shows, from the same before it: the frames that the lane noted get entries, up to eight with its own work, and the others stay noted. xs: the new entries, zs: what stays noted. The list of all
# watched frames is the same, and so are the words 20, 21 and 44; the word 45 counts all of them now. The links of the entries are a premise (./lanes_shows_entries.bend), as are the two clauses of the memory
# (./lanes_shows_list.bend and ./lanes_shows_watched.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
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

# LAW: v: the buffers after the turn; the word 44 is the same as before, and the word 45 is the word 20
def counts(+u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +o: Nat, +es: Entries(), +xs: Rl.News(), +a: Nat, +zs: Noteds(), +e44: {S.Link(v, two, 44) == S.Link(u, two, 44) : Maybe<&2, U32>}, +le: Gc.Le(Nat.add(o, Len(Es(es, xs, a))), N.Offers.most()), +fits: Pc.Fits(Nat.add(Nat.add(o, Len(Es(es, xs, a))), Lens(zs))),
  +l20: S.Link.is(v, two, 20, Gr.U(Nat.add(Nat.add(o, Len(Es(es, xs, a))), Lens(zs)))), +l45: S.Link.is(v, two, 45, Gr.U(Nat.add(Nat.add(o, Len(Es(es, xs, a))), Lens(zs)))), +f: Full(Nat.add(o, Len(Es(es, xs, a))), zs), h: N.Entries.count(u, two, o, es)) -> N.Entries.count(v, two, o, Es(es, xs, a)):
  (+ds, (+os, (+e, (+op, (w, (_, (l44, _))))))) = h
  +ys = Rl.Entries(xs, a)
  +k = Nat.add(o, Len(Es(es, xs, a)))
  (ds, (List.append(&2, S.Entry, os, ys), (Equal.trans(Entries(), Es(es, xs, a), List.append(&2, S.Entry, List.append(&2, S.Entry, ds, os), ys), List.append(&2, S.Entry, ds, List.append(&2, S.Entry, os, ys)), Equal.cong(Entries(), Entries(), q => List.append(&2, S.Entry, q, ys), es, List.append(&2, S.Entry, ds, os), e), K.app.assoc(S.Entry, ds, os, ys)),
    (op, (wait.app(os, ys, w, wait.new(xs, a)), (le, (Equal.trans(Maybe<&2, U32>, S.Link(v, two, 44), S.Link(u, two, 44), Some{Gr.U(Nat.add(o, Len(ds)))}, e44, l44), (Gr.U(Nat.add(k, Lens(zs))), (l45, ripe(k, zs, v, two, fits, l20, f))))))))))

# The task
# --------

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
  +e20: {S.Link(v, two, 20) == S.Link(u, two, 20) : Maybe<&2, U32>}, +e21: {S.Link(v, two, 21) == S.Link(u, two, 21) : Maybe<&2, U32>}, +e44: {S.Link(v, two, 44) == S.Link(u, two, 44) : Maybe<&2, U32>}, +e45: {S.Link(v, two, 45) == S.Link(u, two, 20) : Maybe<&2, U32>},
  +le: Gc.Le(Nat.add(S.Own.count(own), Len(Es(es, xs, a))), N.Offers.most()), +fits: Pc.Fits(N.Task.count(own, es, All(xs, zs))), +f: Full(Nat.add(S.Own.count(own), Len(Es(es, xs, a))), zs), ow: S.Own.at(own, v, two), of: S.Offers.at(Es(es, xs, a), v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  room: N.Room.now(k, s2, N.Task.count(own, es, All(xs, zs))), watch: N.Watched.at(S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(All(xs, zs)))), k, S.Space.lay(s2), shown2, S.Space.watch(s2, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))),
  h: N.Task.words(own, c, w, es, All(xs, zs), Nil{}, u, two, S.Cells{m, shown, notes, ss}, s)) -> N.Task.words(own, c, w, Es(es, xs, a), zs, Nil{}, v, two, S.Cells{k, shown2, notes2, ss2}, s2):
  (hc, (l20, (_, (_, (hj, _))))) = h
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
  (counts(u, v, two, o, es, xs, a, zs, e44, le, (%Equal.sym(Nat, n2, n, en) : Pc.Fits(_); fits), m20, m45, f, hc), ((%Equal.sym(Nat, Nat.add(n2, 0n), n2, K.add.zero(n2)) : S.Link.is(v, two, 20, Gr.U(_)); m20), (ow, (of,
    ((%Equal.sym(Frs(), fs2, fs, ef) : N.Join.now(v, two, c, b, _); join(u, v, two, c, b, fs, e20, e21, e44, hj)), ((%Equal.sym(Nat, n2, n, en) : N.Room.now(k, s2, _); room),
      (%Equal.sym(Frs(), fs2, fs, ef) : N.Watched.at(_, k, S.Space.lay(s2), shown2, S.Space.watch(s2, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))); watch)))))))
