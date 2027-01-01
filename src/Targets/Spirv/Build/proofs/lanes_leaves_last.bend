import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ./lanes_jump_tasks.bend as J
import ./lanes_leaves_near.bend as Nr
import ./lanes_leaves_open.bend as Lo
import ./lanes_leaves_tasks.bend as Lt
import ./lanes_live.bend as V
import ./lanes_more_count.bend as Mco
import ./lanes_next_means.bend as Me2
import ./lanes_now.bend as N
import ./lanes_shows_task.bend as Ta
import ./lanes_state.bend as S
import ./lanes_tasks_above.bend as B
import ../../Machine/proofs/passes_count.bend as Pc

# The last entry of a lane whose next jump is the call beside
# ===========================================================
#
# The word 21 is not 0 (Join.now of ./lanes_now.bend). LEMMA counts: then the lane noted nothing, and no offer of it is open, since the words 20 and 44 are the same. LEMMA ends: it has no entry, or the call gives its value to the frame that the last entry
# watches. LEMMA entering: when the last entry is a given one (Last.given), the lane is Entering (./lanes_leaves_open.bend).
#
# Last.given does not follow from the state as it stands. FACT self: the call may give its value to the frame that an entry of the phase 2 watches too. The machine sets the word 21 only at the phase 1 (Back of ../../Machine/group.bend).

def Es() -> Data:
  List<&2, S.Entry>

def Bs() -> Data:
  Mm.Buffers

def Notes() -> Data:
  List<&2, S.Noted>

# Nothing is noted, and nothing is open
# -------------------------------------

def none(+o: Nat, +d: Nat, +s: Nat, +x: Nat, +y: Nat, +h: Gc.Le(Nat.add(Nat.add(Nat.add(o, Nat.add(d, s)), x), y), Nat.add(o, d))) -> Gc.And(Gc.Le(s, 0n), Gc.And(Gc.Le(x, 0n), Gc.Le(y, 0n))):
  +ts = {[Li.Two{Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{3n}}, Li.E.v{4n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}] : List<&2, Li.Two>}
  (Li.le([o, d, s, x, y], ts, Li.E.v{2n}, Li.E.k{0n}, (h, Unit{}), {==}), (Li.le([o, d, s, x, y], ts, Li.E.v{3n}, Li.E.k{0n}, (h, Unit{}), {==}), Li.le([o, d, s, x, y], ts, Li.E.v{4n}, Li.E.k{0n}, (h, Unit{}), {==})))

def notes.nil(xs: Notes(), h: Gc.Le(List.length(&2, S.Noted, xs), 0n)) -> {xs == Nil{} : Notes()}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} h:
      K.ff({Con{x, rest} == Nil{} : Notes()}, h)

def halfs.nil(ys: N.Halfs(), h: Gc.Le(List.length(&2, N.Half, ys), 0n)) -> {ys == Nil{} : N.Halfs()}:
  match ys h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} h:
      K.ff({Con{x, rest} == Nil{} : N.Halfs()}, h)

def opens(os: Es(), h: Gc.Le(Ta.Len(os), 0n)) -> {S.Entries.open(os) == Nil{} : List<&2, Nat>}:
  match os h:
    case Nil{} _:
      {==}
    case Con{+e, +rest} h:
      K.ff({S.Entries.open(Con{e, rest}) == Nil{} : List<&2, Nat>}, h)

# how many frames the lane watches
def Many(+own: Maybe<&2, S.Own>, +es: Es(), +xs: Notes(), +ys: N.Halfs()) -> Nat:
  Nat.add(N.Task.count(own, es, xs), List.length(&2, N.Half, ys))

def Quiet(+es: Es(), +xs: Notes(), +ys: N.Halfs()) -> Data:
  Gc.And({xs == Nil{} : Notes()}, Gc.And({ys == Nil{} : N.Halfs()}, {S.Entries.open(es) == Nil{} : List<&2, Nat>}))

def quiet.at(+v: Bs(), +two: Nat, +own: Maybe<&2, S.Own>, +ds: Es(), +os: Es(), +xs: Notes(), +ys: N.Halfs(), +x: U32, +op: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, +le: Gc.Le(Nat.add(S.Own.count(own), Ta.Len(List.append(&2, S.Entry, ds, os))), 8n), +l44: S.Link.is(v, two, 44, Gr.U(Nat.add(S.Own.count(own), Ta.Len(ds)))),
  +k20: S.Link.is(v, two, 20, Gr.U(Many(own, List.append(&2, S.Entry, ds, os), xs, ys))), +a: S.Link.is(v, two, 20, x), +b: S.Link.is(v, two, 44, x), +f: Pc.Fits(Many(own, List.append(&2, S.Entry, ds, os), xs, ys))) -> Quiet(List.append(&2, S.Entry, ds, os), xs, ys):
  +o = S.Own.count(own)
  +d = Ta.Len(ds)
  +s = Ta.Len(os)
  +nx = List.length(&2, S.Noted, xs)
  +ny = List.length(&2, N.Half, ys)
  +el = {Ta.len.app(ds, os) : {Ta.Len(List.append(&2, S.Entry, ds, os)) == Nat.add(d, s) : Nat}}
  +ld = {K.le.trans(Nat.add(o, d), Nat.add(o, Nat.add(d, s)), 24n, K.le.mono(o, d, Nat.add(d, s), K.le.add(d, s)), K.le.trans(Nat.add(o, Nat.add(d, s)), 8n, 24n, (%el : Gc.Le(Nat.add(o, _), 8n); le), {==})) : Gc.Le(Nat.add(o, d), 24n)}
  +u = {Equal.trans(U32, Gr.U(Many(own, List.append(&2, S.Entry, ds, os), xs, ys)), x, Gr.U(Nat.add(o, d)), Mco.some(S.Link(v, two, 20), Gr.U(Many(own, List.append(&2, S.Entry, ds, os), xs, ys)), x, k20, a), Mco.some(S.Link(v, two, 44), x, Gr.U(Nat.add(o, d)), b, l44)) : {Gr.U(Many(own, List.append(&2, S.Entry, ds, os), xs, ys)) == Gr.U(Nat.add(o, d)) : U32}}
  +q = {Mco.nat.same(Many(own, List.append(&2, S.Entry, ds, os), xs, ys), Nat.add(o, d), f, Mco.fits(Nat.add(o, d), ld), u) : {Many(own, List.append(&2, S.Entry, ds, os), xs, ys) == Nat.add(o, d) : Nat}}
  +z = {none(o, d, s, nx, ny, (%el : Gc.Le(Nat.add(Nat.add(Nat.add(o, _), nx), ny), Nat.add(o, d)); (%q : Gc.Le(Many(own, List.append(&2, S.Entry, ds, os), xs, ys), _); K.le.refl(Many(own, List.append(&2, S.Entry, ds, os), xs, ys))))) : Gc.And(Gc.Le(s, 0n), Gc.And(Gc.Le(nx, 0n), Gc.Le(ny, 0n)))}
  +z2 = {K.p2.snd(Gc.Le(s, 0n), Gc.And(Gc.Le(nx, 0n), Gc.Le(ny, 0n)), z) : Gc.And(Gc.Le(nx, 0n), Gc.Le(ny, 0n))}
  (notes.nil(xs, K.p2.fst(Gc.Le(nx, 0n), Gc.Le(ny, 0n), z2)), (halfs.nil(ys, K.p2.snd(Gc.Le(nx, 0n), Gc.Le(ny, 0n), z2)), Ta.open.app(ds, os, op, opens(os, K.p2.fst(Gc.Le(s, 0n), Gc.And(Gc.Le(nx, 0n), Gc.Le(ny, 0n)), z)))))

# LEMMA
def counts(+v: Bs(), +two: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +xs: Notes(), +ys: N.Halfs(), c: N.Entries.count(v, two, S.Own.count(own), es), j: N.Joined(v, two), +k20: S.Link.is(v, two, 20, Gr.U(Many(own, es, xs, ys))), +f: Pc.Fits(Many(own, es, xs, ys))) -> Quiet(es, xs, ys):
  match c j:
    case Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{+op, Tuple{_, Tuple{+le, Tuple{+l44, _}}}}}}} Tuple{+x, Tuple{+a, Tuple{+b, _}}}:
      +es2 = List.append(&2, S.Entry, ds, os)
      %Equal.sym(Es(), es, es2, e) : Quiet(_, xs, ys)
      quiet.at(v, two, own, ds, os, xs, ys, x, op, (%e : Gc.Le(Nat.add(S.Own.count(own), Ta.Len(_)), 8n); le), l44, (%e : S.Link.is(v, two, 20, Gr.U(Many(own, _, xs, ys))); k20), a, b, (%e : Pc.Fits(Many(own, _, xs, ys)); f))

# The last entry
# --------------

# what the word 21 says when it is not 0
def Enters(+v: Bs(), +two: Nat, +c: Ss.Call, +xs: List<&2, S.Frames()>) -> Data:
  Gc.And(N.Joined(v, two), S.Call.enters(c, N.Frames.last(xs, None{})))

def joined(+v: Bs(), +two: Nat, +c: Ss.Call, +b: Bool, +xs: List<&2, S.Frames()>, +z: U32, +a: S.Link.is(v, two, 21, z), +ne: {U32.is_ne(z, 0) == True{} : Bool}, h: N.Join.now(v, two, c, b, xs)) -> Enters(v, two, c, xs):
  match h:
    case Inl{Tuple{_, e}}:
      e
    case Inr{Tuple{+q, _}}:
      K.ff(Enters(v, two, c, xs), (%Mco.some(S.Link(v, two, 21), z, 0, a, q) : {U32.is_ne(_, 0) == True{} : Bool}; ne))

def Last.given(+es: Es()) -> Data:
  Gc.Alt({es == Nil{} : Es()}, Hp.Ex(Es(), as => Hp.Ex(Nat, id => Hp.Ex(Nt.Fn, g => Hp.Ex(Fl.Val, vs => Hp.Ex(Nc.Beside, b => Hp.Ex(S.Frames(), fs => {es == Nr.Snoc(as, Nr.Last(id, g, vs, b, fs)) : Es()})))))))

# FACT. An entry of the phase 2 watches the frame of the call beside that the lane runs, and a call may give its value to this frame
def self(+id: Nat, +o: S.Offer, +b: Nc.Beside, +g: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +js: S.Frames(), +fs: S.Frames(), +q: {Nc.Beside.frames(b, fs) == Con{Fl.Frame{g, vs}, js} : S.Frames()}) -> S.Call.enters(Nr.Enter(g, vs, x, js), N.Frames.last(S.Watched.own(None{}, False{}, S.Watched.entries([S.Entry{id, o, S.Phase.self{b}, fs}], Nil{})), None{})):
  q

def last.snoc(as: Es(), +z: S.Entry, +d: Maybe<&2, S.Frames()>) -> {N.Frames.last(S.Watched.entries(Nr.Snoc(as, z), Nil{}), d) == Some{S.Entry.watch(z)} : Maybe<&2, S.Frames()>}:
  match as:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      last.snoc(rest, z, Some{S.Entry.watch(e)})

def last.own(own: Maybe<&2, S.Own>, +k: Bool, +as: Es(), +z: S.Entry) -> {N.Frames.last(S.Watched.own(own, k, S.Watched.entries(Nr.Snoc(as, z), Nil{})), None{}) == Some{S.Entry.watch(z)} : Maybe<&2, S.Frames()>}:
  match own k:
    case None{} _:
      last.snoc(as, z, None{})
    case Some{S.Own{_, S.Offer{+f, _}, +fs}} True{}:
      last.snoc(as, z, Some{Con{f, fs}})
    case Some{S.Own{_, S.Offer{_, +b}, +fs}} False{}:
      last.snoc(as, z, Some{Nc.Beside.frames(b, fs)})

def enter.of(+g: Nt.Fn, +vs: Fl.Val, +fs: S.Frames(), +c: Ss.Call, h: Lt.Gives(c, Con{Fl.Frame{g, vs}, fs})) -> Hp.Ex(Fl.Val, x => {c == Nr.Enter(g, vs, x, fs) : Ss.Call}):
  h

def entering.of(+own: Maybe<&2, S.Own>, +c: Ss.Call, +as: Es(), +id: Nat, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +fs: S.Frames(), h: Hp.Ex(Fl.Val, x => {c == Nr.Enter(g, vs, x, fs) : Ss.Call}), +l: Gc.Le(N.Entries.deep(as, S.Own.depth(own)), List.length(&2, Fl.Frame, fs))) -> Lo.Entering(own, c, Nr.Snoc(as, Nr.Last(id, g, vs, b, fs))):
  (+x, +q) = h
  (as, (id, (g, (vs, (b, (x, (fs, ({==}, (q, l)))))))))

# LEMMA
def entering(+bs: S.Blocks(), +s: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +k: Bool, +as: Es(), +id: Nat, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +fs: S.Frames(),
  m: J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, c, Nr.Snoc(as, Nr.Last(id, g, vs, b, fs)))), +h: S.Call.enters(c, N.Frames.last(S.Watched.own(own, k, S.Watched.entries(Nr.Snoc(as, Nr.Last(id, g, vs, b, fs)), Nil{})), None{}))) -> Lo.Entering(own, c, Nr.Snoc(as, Nr.Last(id, g, vs, b, fs))):
  +z = Nr.Last(id, g, vs, b, fs)
  entering.of(own, c, as, id, g, vs, b, fs, enter.of(g, vs, fs, c, Lt.gives(c, Con{Fl.Frame{g, vs}, fs}, (%last.own(own, k, as, z) : S.Call.enters(c, _); h))), Nr.low.of(bs, s, xs, ys, ss, ck, own, l, c, as, z, m))
