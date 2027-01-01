# The first lane away at the work of an offer: the second half of Work.start
# ==========================================================================
#
# From Busies of ./lanes_away_busy.bend, the two records (./lanes_away_needs.bend) and works of work_away_record.bend. When nobody needs the work it failed, and the pass is at its end (case 10). When the lane wishes a stop it goes home
# (case 9, ./lanes_away_homes.bend). Else it has turns, and what is left of the pass is Dt.Last (Onward, case 8).

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as Aq
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/park_look_text.bend as Lk
import ../../Machine/proofs/work_away.bend as Aw
import ../../Machine/proofs/work_start_text.bend as W
import ./lanes_away_homes.bend as Ho
import ./lanes_away_wants.bend as Wn
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_away_left.bend as Lf
import ../../Machine/proofs/work_away_pass.bend as Ap
import ../../Machine/proofs/work_away_record.bend as Wr
import ../../Machine/proofs/work_over_text.bend as P
import ../../Machine/proofs/work_start.bend as Ws
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_busy.bend as Bu
import ./lanes_away_front.bend as Af
import ./lanes_away_kept.bend as Ak
import ./lanes_away_look.bend as Al
import ./lanes_away_marks.bend as Mr
import ./lanes_away_middle.bend as Am
import ./lanes_away_needs.bend as Ne
import ./lanes_away_own.bend as Ow
import ./lanes_away_rests.bend as Ar
import ./lanes_away_same.bend as Sa
import ./lanes_left_found.bend as Fo
import ./lanes_links.bend as Ln
import ./lanes_note_areas.bend as Nr
import ./lanes_owner_start.bend as Lo
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

def Xs() -> Data:
  List<&2, U32>

def nine(b: Bool, +two: Nat, +id: Nat) -> {A.Has(Ar.Rs(two, id), 2n, U32.add(9, Me.Bit(b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the cells of the own work. y: 0 when somebody needs it
def cells(+two: Nat, +cs: Mm.Buffers, +id: Nat, +b: Bool, +y: U32, +l: S.Link.is(cs, two, G.At.own(), S.Bytes(id)), +h: S.Note.is(cs, id, U32.add(9, Me.Bit(b)), y)) -> V.All(Lf.Own(b, y), P.Areas(Ar.Half(two), id), 0, cs):
  ((%Equal.sym(U32, A.Real(A.Ptr{2n, 0}, Ar.Rs(two, id)), S.Bytes(id), Tk.ptr(two, id)) : V.Holds(1n, G.At.own(), _, Ar.Rs(two, id), 0, cs); Ar.link(cs, two, id, G.At.own(), S.Bytes(id), l, {==})),
    (Tk.note(cs, two, 0n, id, U32.add(9, Me.Bit(b)), y, h, nine(b, two, id)), Unit{}))

# it has turns. y: what its own record says. cs: the memory behind the last part
def Onward(+v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +two: Nat, +b: Bool, +pk: U32, +q: Bool, +own: Nat) -> Data:
  Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, y => Hp.Ex(U32, gr => Gc.And(Gc.And({U32.is_ne(y, 0) == False{} : Bool}, Bt.Vars.has(Ap.Runs(us, y, Ar.Half(two), own), Ma.Run(), 1)), Gc.And({T.Code(Dt.Rest(), 0, v0, b0) == T.Code(Dt.Last(), 0, Ap.Runs(us, y, Ar.Half(two), own), cs) : Maybe<&2, Me.St>}, Gc.And(Sa.Same(ds, cs), Ho.Rich(two, cs, gr)))))))

# its work failed
def Fails(+v0: Xs(), +b0: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And({T.Code(Dt.Rest(), 0, v0, b0) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Bt.Vars.has(ys, Ma.Run(), 0))))

# THE END OF THE SECOND HALF. us, ds: the variables and the memory before it
def Ends(+v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +two: Nat, +b: Bool, +pk: U32, +q: Bool, +own: Nat) -> Data:
  Gc.Alt(Fails(v0, b0), Gc.Alt(Ho.Comes(v0, b0, two), Onward(v0, b0, us, ds, two, b, pk, q, own)))

def fails.at(o: Bool, +q: Bool, +e: {o == True{} : Bool}, +v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +b: Bool, +x: U32, +idle: U32, +solo: U32, +pk: U32, h: Ap.Lands(o, q, 0, v0, b0, ws, cs, links, rec, 0, b, x, idle, solo, pk)) -> Fails(v0, b0):
  match o e h:
    case True{} _ Tuple{+run, Tuple{_, Tuple{_, +rn}}}:
      (ws, (cs, (run, rn)))
    case False{} e _:
      K.ff(Fails(v0, b0), e)

def fails.of(+v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +links: Nat, +own: Nat, +id: Nat, +b: Bool, +y: U32, +p: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +e: {U32.is_ne(y, 0) == True{} : Bool}, h: Ap.At(0, v0, b0, us, ds, links, own, id, 0, b, y, p, q, x, idle, solo, p)) -> Fails(v0, b0):
  match h:
    case Tuple{+cs, Tuple{_, Tuple{_, Tuple{_, +l}}}}:
      fails.at(U32.is_ne(y, 0), q, e, v0, b0, Ap.Runs(us, y, links, own), cs, links, id, b, x, idle, solo, p, l)

def onward(+v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +two: Nat, +b: Bool, +p: U32, +own: Nat, +id: Nat, +x: U32, +idle: U32, +solo: U32, +y: U32, +gr: U32, +o: Bool, +eo: {o == False{} : Bool}, +e: {U32.is_ne(y, 0) == o : Bool}, +sm: Sw.Small(two), +fo: A.Areas.fine(P.Areas(Ar.Half(two), own)), +r: L.Room(us), +ha: L.Has.all(Aw.Facts(0, b, p, False{}, Ar.Half(two), id), us), +ao: V.All(P.Words(b, y, 1), P.Areas(Ar.Half(two), own), 0, ds), +ri: Ho.Rich(two, ds, gr),
    h: Hp.Ex(Mm.Buffers, cs => Gc.And(Aw.Ran(us, ds, cs, Ar.Half(two), own, y, 0), Ap.Lands(False{}, False{}, 0, v0, b0, Ap.Runs(us, y, Ar.Half(two), own), cs, Ar.Half(two), id, 0, b, x, idle, solo, p)))) -> Onward(v0, b0, us, ds, two, b, p, False{}, own):
  match h:
    case Tuple{+cs, Tuple{+run, Tuple{+e1, Tuple{_, +rn}}}}:
      (cs, (y, (gr, ((Equal.trans(Bool, U32.is_ne(y, 0), o, False{}, e, eo), rn), (e1, (Sa.ran(two, own, b, y, p, False{}, us, ds, cs, fo, r, ha, ao, run), Ho.rich.runs(two, own, b, y, p, False{}, us, ds, cs, gr, sm, fo, r, ha, ao, run, ri)))))))

def at.of(o: Bool, +eo: {o == False{} : Bool}, +v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +links: Nat, +own: Nat, +id: Nat, +b: Bool, +y: U32, +p: U32, +x: U32, +idle: U32, +solo: U32, +e: {U32.is_ne(y, 0) == o : Bool}, h: Ap.At(0, v0, b0, us, ds, links, own, id, 0, b, y, p, False{}, x, idle, solo, p)) ->
    Hp.Ex(Mm.Buffers, cs => Gc.And(Aw.Ran(us, ds, cs, links, own, y, 0), Ap.Lands(False{}, False{}, 0, v0, b0, Ap.Runs(us, y, links, own), cs, links, id, 0, b, x, idle, solo, p))):
  match h:
    case Tuple{+cs, Tuple{+run, Tuple{_, Tuple{_, +l}}}}:
      (cs, (run, (%Equal.trans(Bool, U32.is_ne(y, 0), o, False{}, e, eo) : Ap.Lands(_, False{}, 0, v0, b0, Ap.Runs(us, y, links, own), cs, links, id, 0, b, x, idle, solo, p); l)))

def which(o: Bool, q: Bool, +v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +two: Nat, +b: Bool, +p: U32, +own: Nat, +id: Nat, +x: U32, +idle: U32, +solo: U32, +y: U32, +sa: U32, +gr: U32, +e: {U32.is_ne(y, 0) == o : Bool}, +sm: Sw.Small(two), +e0: {T.Code(G.Work.start(), 0, v0, b0) == T.Code(P.Part(), 0, us, ds) : Maybe<&2, Me.St>}, +pz: {U32.is_ne(p, 0) == True{} : Bool}, +fo: A.Areas.fine(P.Areas(Ar.Half(two), own)), +fr: A.Areas.fine(Lk.Areas(Ar.Half(two), id)), +ki: Wr.Kin(Ar.Half(two), own, id), +r: L.Room(us), +kp: L.Has.all(Ho.Keep(), us),
    +ha: L.Has.all(Aw.Facts(0, b, p, q, Ar.Half(two), id), us), +ao: V.All(P.Words(b, y, 1), P.Areas(Ar.Half(two), own), 0, ds), +lk: Al.Look(two, ds, b, id, x, idle, solo, p), +al: V.All(Lk.Words(b, x, idle, solo, p), Lk.Areas(Ar.Half(two), id), 0, ds), +rg: {Me.Read(ds, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +ri: Ho.Rich(two, ds, gr), h: Ap.At(0, v0, b0, us, ds, Ar.Half(two), own, id, 0, b, y, p, q, x, idle, solo, p)) -> Ends(v0, b0, us, ds, two, b, p, q, own):
  match o q e ha h:
    case True{} +q +e _ h:
      Inl{fails.of(v0, b0, us, ds, Ar.Half(two), own, id, b, y, p, q, x, idle, solo, e, h)}
    case False{} True{} +e +ha h:
      Inr{Inl{Ho.homes.at(v0, b0, us, ds, two, b, p, own, id, x, idle, solo, y, sa, gr, sm, e, e0, pz, fo, fr, ki, r, kp, ha, ao, al, rg, ri, h)}}
    case False{} False{} +e +ha h:
      Inr{Inr{onward(v0, b0, us, ds, two, b, p, own, id, x, idle, solo, y, gr, False{}, {==}, e, sm, fo, r, ha, ao, ri, at.of(False{}, {==}, v0, b0, us, ds, Ar.Half(two), own, id, b, y, p, x, idle, solo, e, h))}}

# LEMMA. sa: where the room starts. gr: the checkpoint
def ends.aged(+v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +two: Nat, +b: Bool, +p: U32, +k: Nat, +g: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +own: Nat, +y: U32, +sa: U32, +gr: U32, +id: Nat, +x: U32, +idle: U32, +solo: U32, +sm: Sw.Small(two), +e0: Ap.Seconds(0, v0, b0, us, ds), +pz: {U32.is_ne(p, 0) == True{} : Bool}, +l17: S.Link.is(ds, two, 17, 1), +lo: S.Link.is(ds, two, G.At.own(), S.Bytes(own)), +fo: A.Area.fits(Nr.Rec(own)), +ny: S.Note.is(ds, own, U32.add(9, Me.Bit(b)), y),
    +rg: {Me.Read(ds, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +ki: Ne.Kin(two, own, id), +lk: Al.Look(two, ds, b, id, x, idle, solo, p), +ri: Ho.Rich(two, ds, gr), +hr: Am.Aged(two, b, p, k, g, 0, ea, rv, q, fr, pc, us), h: Am.Aged(two, b, p, k, g, 0, ea, rv, q, fr, pc, us)) -> Ends(v0, b0, us, ds, two, b, p, q, own):
  match h:
    case (+r, (Tuple{+me, +st}, Tuple{+sg, +la})):
      +links = Ar.Half(two)
      +f1 = {Fo.fine(two, own, sm, fo) : A.Areas.fine(P.Areas(links, own))}
      +f2 = {Ar.fits(two, ds, b, id, x, idle, solo, p, sm, lk) : A.Areas.fine(Lk.Areas(links, id))}
      +ha = {Ar.facts.aged(us, two, id, b, p, k, g, 0, ea, rv, q, fr, pc, (me, st), (sg, la)) : L.Has.all(Aw.Facts(0, b, p, q, links, id), us)}
      +a17 = {Ar.link(ds, two, own, 17, 1, l17, {==}) : V.Holds(1n, 17, 1, P.Areas(links, own), 0, ds)}
      +ao = {cells(two, ds, own, b, y, lo, ny) : V.All(Lf.Own(b, y), P.Areas(links, own), 0, ds)}
      +al = {Ar.words(two, ds, b, id, x, idle, solo, p, lk) : V.All(Lk.Words(b, x, idle, solo, p), Lk.Areas(links, id), 0, ds)}
      +e1 = {Ws.stays()(us)(ds)(links)(0)(0)(0)(p)(1)(Ar.lent(p, pz))({==})(Ln.fine(two, sm))(r)(Ap.facts.start(0, b, p, q, links, id, 0, us, me, ha))((a17, Unit{})) : {T.Code(W.Second(), 0, us, ds) == T.Code(P.Part(), 0, us, ds) : Maybe<&2, Me.St>}}
      which(U32.is_ne(y, 0), q, v0, b0, us, ds, two, b, p, own, id, x, idle, solo, y, sa, gr, {==}, sm, Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), 0, v0, b0), T.Code(W.Second(), 0, us, ds), T.Code(P.Part(), 0, us, ds), e0, e1), pz, f1, f2, ki, r, Ho.keep.aged(two, b, p, k, g, ea, rv, q, fr, pc, us, hr), ha, (a17, ao), lk, al, rg, ri,
        Wr.works(v0, b0, us, ds, links, own, id, 0, 0, b, 0, y, p, q, x, idle, solo, p, sa, e0, Ar.lent(p, pz), pz, f1, f2, ki, Ln.fine(two, sm), r, sg, me, ha, a17, ao, al, rg))

def ends(+v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +two: Nat, +b: Bool, +p: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +own: Nat, +y: U32, +sa: U32, +gr: U32, +id: Nat, +x: U32, +idle: U32, +solo: U32, +sm: Sw.Small(two), +e0: Ap.Seconds(0, v0, b0, us, ds), +pz: {U32.is_ne(p, 0) == True{} : Bool}, +l17: S.Link.is(ds, two, 17, 1), +lo: S.Link.is(ds, two, G.At.own(), S.Bytes(own)), +fo: A.Area.fits(Nr.Rec(own)), +ny: S.Note.is(ds, own, U32.add(9, Me.Bit(b)), y),
    +rg: {Me.Read(ds, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +ki: Ne.Kin(two, own, id), +lk: Al.Look(two, ds, b, id, x, idle, solo, p), +ri: Ho.Rich(two, ds, gr), +hr: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us), h: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> Ends(v0, b0, us, ds, two, b, p, q, own):
  ends.aged(v0, b0, us, ds, two, b, p, k, k, ea, rv, q, fr, pc, own, y, sa, gr, id, x, idle, solo, sm, e0, pz, l17, lo, fo, ny, rg, ki, lk, ri, hr, h)

# the checkpoint, and that there are no arrays
def rich(+two: Nat, +gr: U32, +e: Lo.End, +kk: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +sm: Sw.Small(two), +en: {Am.Many(e) == True{} : Bool}, +n: Ak.Near(e, kk, two, bs, cs), +w: Mr.Wrote(two, cs, ds), +l: S.Link.is(bs, two, G.At.ground(), gr), h: Wn.Has(bs, gr)) -> Ho.Rich(two, ds, gr):
  match h:
    case Tuple{+z, +nz}:
      (Mr.link(two, cs, ds, G.At.ground(), gr, sm, {==}, w, Ak.link(e, kk, two, 124n, G.At.ground(), gr, bs, cs, sm, {==}, {==}, Wn.ground.free(e, two, en), n, l)),
        (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 0), Me.Read(cs, 2, 0), Some{0}, Mr.read(two, cs, ds, 2, 0, {==}, w), Wn.arrays.near(e, kk, two, bs, cs, sm, n, z)), nz))

# The pass, up to the end of the second half
# ------------------------------------------

# e, kk, cs, ws: the start of the pass and what there is at Work.start. ds, us: behind the first half
def Worked(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +own: Nat) -> Data:
  Hp.Ex(Nat, f => Hp.Ex(U32, w => Hp.Ex(Lo.End, e => Hp.Ex(Nat, kk => Hp.Ex(Mm.Buffers, cs => Hp.Ex(Bool, q => Hp.Ex(U32, fr => Hp.Ex(Xs(), ws => Hp.Ex(Mm.Buffers, ds => Gc.And(Bu.Half(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, ds),
    Hp.Ex(Xs(), us => Gc.And(Gc.And(Bt.Vars.has(us, G.Fc(), Gr.U(Nat.add(f, Aq.Gives(xs, 0n)))), Gc.And(Le.Enough(us), Am.Ready(two, b, pk, k, 0, ea, rv, q, fr, Pt.Piece.of(cl), us))), Gc.And(Sa.Same(bs, ds), Ends(ws, cs, us, ds, two, b, pk, q, own))))))))))))))

def many(+two: Nat, +b: Bool, +pk: U32, +pc: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs(), h: Af.Front(two, b, pk, pc, k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws)) -> {Am.Many(e) == True{} : Bool}:
  match h:
    case Tuple{Tuple{_, Tuple{Tuple{+m, _}, _}}, _}:
      m

def over(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs(), +ds: Mm.Buffers, +own: Nat, +id: Nat, +x: U32, +idle: U32, +solo: U32, +y: U32, +sa: U32, +gr: U32, +sm: Sw.Small(two), +h8: Gc.Le(Nat.add(Aq.Gives(xs, 0n), f), 8n), +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +l17: S.Link.is(bs, two, 17, 1), +lo: S.Link.is(bs, two, G.At.own(), S.Bytes(own)), +fo: A.Area.fits(Nr.Rec(own)), +ny: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), y),
    +rg: {Me.Read(bs, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +ki: Ne.Kin(two, own, id), +lk: Al.Look(two, bs, b, id, x, idle, solo, pk), +lg: S.Link.is(bs, two, G.At.ground(), gr), +ha: Wn.Has(bs, gr), +hh: Bu.Half(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, ds), h: Bu.Half(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, ds)) -> Worked(two, b, pk, cl, k, ea, rv, vs, bs, xs, ep, own):
  match h:
    case Tuple{+front, Tuple{+mk, Tuple{+us, Tuple{+run, Tuple{+hf, Tuple{+en, +rd}}}}}}:
      +n = {Bu.near(two, b, pk, Pt.Piece.of(cl), k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, front) : Ak.Near(e, kk, two, bs, cs)}
      +mn = {many(two, b, pk, Pt.Piece.of(cl), k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, front) : {Am.Many(e) == True{} : Bool}}
      +fs = {Ak.frees(e, two, mn) : Ak.Frees(e, two)}
      +f2 = {K.p2.fst(Gc.And(Ak.Free(e, two, 17), Ak.Free(e, two, 102)), Gc.And(Gc.And(Ak.Free(e, two, 119), Ak.Free(e, two, 120)), Gc.And(Ak.Free(e, two, 121), Ak.Free(e, two, 122))), fs) : Gc.And(Ak.Free(e, two, 17), Ak.Free(e, two, 102))}
      +wr = {Mr.wrote(Aq.Gives(xs, 0n), f, two, cs, ds, h8, mk) : Mr.Wrote(two, cs, ds)}
      (f, (w, (e, (kk, (cs, (q, (fr, (ws, (ds, (hh, (us, ((hf, (en, rd)), (Sa.then(bs, cs, ds, Sa.near(e, kk, two, bs, cs, sm, n), Sa.marks(two, cs, ds, sm, wr)), ends(ws, cs, us, ds, two, b, pk, k, ea, rv, q, fr, Pt.Piece.of(cl), own, y, sa, gr, id, x, idle, solo, sm, Ws.goes.of(ws, cs, us, ds, 0, run), pz,
        Mr.link(two, cs, ds, 17, 1, sm, {==}, wr, Ak.link(e, kk, two, 17n, 17, 1, bs, cs, sm, {==}, {==}, K.p2.fst(Ak.Free(e, two, 17), Ak.Free(e, two, 102), f2), n, l17)),
        Mr.link(two, cs, ds, G.At.own(), S.Bytes(own), sm, {==}, wr, Ak.link(e, kk, two, 102n, G.At.own(), S.Bytes(own), bs, cs, sm, {==}, {==}, K.p2.snd(Ak.Free(e, two, 17), Ak.Free(e, two, 102), f2), n, lo)),
        fo, Mr.note(two, cs, ds, own, U32.add(9, Me.Bit(b)), y, wr, Ak.note(e, kk, two, own, U32.add(9, Me.Bit(b)), y, bs, cs, sm, n, ny)), Mr.reg(two, cs, ds, sa, sm, wr, Ak.reg(e, kk, two, sa, bs, cs, sm, n, rg)), ki,
        Mr.look(two, b, id, x, idle, solo, pk, cs, ds, sm, wr, Ak.look(e, kk, two, b, id, x, idle, solo, pk, bs, cs, sm, n, fs, lk)), rich(two, gr, e, kk, bs, cs, ds, sm, mn, n, wr, lg, ha), rd, rd))))))))))))))
