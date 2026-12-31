import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./cells.bend as C
import ./ones.bend as On
import ./park_look.bend as Pk
import ./park_look_text.bend as Lk
import ./spares.bend as Sp
import ./work_over.bend as Wo
import ./work_over_text.bend as P
import ./work_whole.bend as Ww

# The first lane, away from its place, at the end of Work.start
# =============================================================
#
# The last part of Work.start (P.Part) with Park.look behind it, as one run. Nothing failed before. The lane has no work (rests), or it works (works).
# q: it wishes a stop. x: what the record says that its program waits for, in the bank b; idle, solo, parked: as in ./park_look_text.bend.

# Whether it looks
# ----------------

def looks.rest(+sd: U32, q: Bool, +e: {U32.is_ne(sd, 0) == True{} : Bool}) -> {U32.is_ne(P.Look(sd, 0, 0, Me.Bit(q)), 0) == True{} : Bool}:
  match q:
    case True{}:
      %Equal.sym(Bool, U32.is_ne(sd, 0), True{}, e) : {U32.is_ne(U32.and(U32.and(Me.Bit(_), 1), 1), 0) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_ne(sd, 0), True{}, e) : {U32.is_ne(U32.and(U32.and(Me.Bit(_), 1), 1), 0) == True{} : Bool}
      {==}

# a lane that works looks only when it wishes a stop
def looks.work(+sd: U32, q: Bool, +e: {U32.is_ne(sd, 0) == True{} : Bool}) -> {U32.is_ne(P.Look(sd, 0, 1, Me.Bit(q)), 0) == q : Bool}:
  match q:
    case True{}:
      %Equal.sym(Bool, U32.is_ne(sd, 0), True{}, e) : {U32.is_ne(U32.and(U32.and(Me.Bit(_), 1), 1), 0) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_ne(sd, 0), True{}, e) : {U32.is_ne(U32.and(U32.and(Me.Bit(_), 1), 0), 0) == False{} : Bool}
      {==}

# one whose work failed does not
def looks.over(+sd: U32, q: Bool, +e: {U32.is_ne(sd, 0) == True{} : Bool}) -> {U32.is_ne(P.Look(sd, 1, 0, Me.Bit(q)), 0) == False{} : Bool}:
  match q:
    case True{}:
      %Equal.sym(Bool, U32.is_ne(sd, 0), True{}, e) : {U32.is_ne(U32.and(U32.and(Me.Bit(_), 0), 1), 0) == False{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_ne(sd, 0), True{}, e) : {U32.is_ne(U32.and(U32.and(Me.Bit(_), 0), 1), 0) == False{} : Bool}
      {==}

# The look
# --------

# v: the question. LEMMA: a run that comes to Park.look ends as this one does
def looked(+m: Maybe<&2, Me.St>, +v: U32, +n: U32, +ws: List<&2, U32>, +cs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +e: {m == T.Code(P.Next(v), n, ws, cs) : Maybe<&2, Me.St>}, +hv: {U32.is_ne(v, 0) == True{} : Bool},
    +fi: A.Areas.fine(Lk.Areas(links, rec)), +r: L.Room(ws), +ha: L.Has.all(V.Un(Lk.Facts(s, b, wish), Lk.Areas(links, rec)), ws), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, cs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j)) ->
      R.Ends(m, Lk.After(b, x, wish, U32.add(idle, 1), solo, parked), ws, Lk.Facts(s, b, wish), cs, Lk.Areas(links, rec), s, i, j):
  %Equal.sym(Maybe<&2, Me.St>, m, T.Code(P.Next(v), n, ws, cs), e) : R.Ends(_, Lk.After(b, x, wish, U32.add(idle, 1), solo, parked), ws, Lk.Facts(s, b, wish), cs, Lk.Areas(links, rec), s, i, j)
  %Equal.sym(Bool, U32.is_ne(v, 0), True{}, hv) : R.Ends(T.Code(Bool.pick(Sh.Code, _, G.Park.look(), Ma.End()), n, ws, cs), Lk.After(b, x, wish, U32.add(idle, 1), solo, parked), ws, Lk.Facts(s, b, wish), cs, Lk.Areas(links, rec), s, i, j)
  Pk.proven()(ws)(cs)(links)(rec)(s)(n)(b)(x)(wish)(idle)(solo)(parked)(i)(j)(fi)(r)(ha)(al)(mi)

# or it ends there
def ended(+m: Maybe<&2, Me.St>, +v: U32, +n: U32, +ws: List<&2, U32>, +cs: Mm.Buffers, +e: {m == T.Code(P.Next(v), n, ws, cs) : Maybe<&2, Me.St>}, +hv: {U32.is_ne(v, 0) == False{} : Bool}) -> {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, m, T.Code(P.Next(v), n, ws, cs), Some{Me.St{ws, cs}}, e,
    (%Equal.sym(Bool, U32.is_ne(v, 0), False{}, hv) : {T.Code(Bool.pick(Sh.Code, _, G.Park.look(), Ma.End()), n, ws, cs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}; {==}))

# Without work
# ------------

def Off() -> L.Sets():
  [L.Known{Ma.Run(), 0}]

# the facts of the last part, in the areas of the look
def Facts(+s: U32, +b: Bool, +sd: U32, +q: Bool, +links: Nat, +rec: Nat) -> L.Sets():
  V.Un(P.Facts(s, b, sd, 0, Me.Bit(q)), Lk.Areas(links, rec))

def facts.look(+s: U32, +b: Bool, +sd: U32, +q: Bool, +links: Nat, +rec: Nat, +vs: List<&2, U32>, h: L.Has.all(Facts(s, b, sd, q, links, rec), vs)) -> L.Has.all(V.Un(Lk.Facts(s, b, Me.Bit(q)), Lk.Areas(links, rec)), vs):
  match h:
    case (+a, (+c, (+d, (_, (_, (+w, _)))))):
      (a, (c, (d, (w, Unit{}))))

# LEMMA. d: what the link 17 says, not 1. The lane has no turn, and it looks at its place
def rests(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +d: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +hd: {U32.is_eq(d, 1) == False{} : Bool}, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fi: A.Areas.fine(Lk.Areas(links, rec)), +fw: A.Areas.fine(P.Areas.few(links)), +r: L.Room(vs),
    +ha: L.Has.all(Facts(s, b, sd, q, links, rec), vs), +a17: V.Holds(1n, 17, d, Lk.Areas(links, rec), s, bs), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j)) ->
      R.Ends(T.Code(P.Part(), n, vs, bs), Lk.After(b, x, Me.Bit(q), U32.add(idle, 1), solo, parked), L.Puts(Off(), vs), Lk.Facts(s, b, Me.Bit(q)), bs, Lk.Areas(links, rec), s, i, j):
  +ws = L.Puts(Off(), vs)
  looked(T.Code(P.Part(), n, vs, bs), P.Look(sd, 0, 0, Me.Bit(q)), n, ws, bs, links, rec, s, b, x, Me.Bit(q), idle, solo, parked, i, j,
    Wo.idles()(vs)(bs)(links)(s)(n)(b)(d)(sd)(0)(Me.Bit(q))(hd)(fw)(r)(ha)((a17, Unit{})), looks.rest(sd, q, hs), fi, L.room.puts(Off(), vs, r),
    L.keep(V.Un(Lk.Facts(s, b, Me.Bit(q)), Lk.Areas(links, rec)), Off(), [Ma.Run()], vs, r, {==}, {==}, facts.look(s, b, sd, q, links, rec, vs, ha), ({==}, ({==}, ({==}, ({==}, Unit{}))))), al, mi)

# At work
# -------

# the record of the own work, and the one that the program waits for
def Four(+links: Nat, +own: Nat, +rec: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, own, 12}, A.Area{False{}, rec, 12}]

def fine.own(+links: Nat, +own: Nat, +rec: Nat, h: A.Areas.fine(Four(links, own, rec))) -> A.Areas.fine(P.Areas(links, own)):
  match h:
    case (a, ((b, (c, _)), (d, ((e, _), (f, _))))):
      (a, ((b, (c, Unit{})), (d, ((e, Unit{}), (f, (Unit{}, Unit{}))))))

def fine.rec(+links: Nat, +own: Nat, +rec: Nat, h: A.Areas.fine(Four(links, own, rec))) -> A.Areas.fine(Lk.Areas(links, rec)):
  match h:
    case (a, ((b, (_, (c, _))), (d, ((_, (e, _)), (_, (_, (f, _))))))):
      (a, ((b, (c, Unit{})), (d, ((e, Unit{}), (f, (Unit{}, Unit{}))))))

# the word q of the area r is none of the three that the last part of the work knows
def Off3(+links: Nat, +own: Nat, +rec: Nat, +s: U32, +b: Bool, +y: U32, +r: Nat, +q: U32) -> Data:
  R.Miss(P.Words(b, y, 1), P.Areas(links, own), s, A.Buf(Four(links, own, rec), r), A.Addr(Four(links, own, rec), s, r, q))

def link(+links: Nat, +own: Nat, +rec: Nat, +s: U32, +b: Bool, +y: U32, +q: U32, +fi: A.Areas.fine(Four(links, own, rec)), +hq: {A.Has(Four(links, own, rec), 1n, q) == True{} : Bool}, +h9: {A.Has(Four(links, own, rec), 2n, U32.add(9, Me.Bit(b))) == True{} : Bool}, +e17: {V.Same(1n, 17, 1n, q) == False{} : Bool}, +eo: {V.Same(1n, G.At.own(), 1n, q) == False{} : Bool}) ->
    Off3(links, own, rec, s, b, y, 1n, q):
  +rs = Four(links, own, rec)
  (R.apart(rs, s, 1n, 17, 1n, q, fi, {==}, hq, e17), (R.apart(rs, s, 1n, G.At.own(), 1n, q, fi, {==}, hq, eo), (R.apart(rs, s, 2n, U32.add(9, Me.Bit(b)), 1n, q, fi, h9, hq, {==}), Unit{})))

def record(+links: Nat, +own: Nat, +rec: Nat, +s: U32, +b: Bool, +y: U32, +q: U32, +fi: A.Areas.fine(Four(links, own, rec)), +hq: {A.Has(Four(links, own, rec), 3n, q) == True{} : Bool}, +h9: {A.Has(Four(links, own, rec), 2n, U32.add(9, Me.Bit(b))) == True{} : Bool}) -> Off3(links, own, rec, s, b, y, 3n, q):
  +rs = Four(links, own, rec)
  (R.apart(rs, s, 1n, 17, 3n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 1n, G.At.own(), 3n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 2n, U32.add(9, Me.Bit(b)), 3n, q, fi, h9, hq, {==}), Unit{})))

def nine(+links: Nat, +own: Nat, +rec: Nat, b: Bool) -> {A.Has(Four(links, own, rec), 2n, U32.add(9, Me.Bit(b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def two(+links: Nat, +own: Nat, +rec: Nat, b: Bool) -> {A.Has(Four(links, own, rec), 3n, U32.add(2, Me.Bit(b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# y: what the record of the own work says, not 0 when nobody needs it
def Sets(+y: U32, +links: Nat, +own: Nat) -> L.Sets():
  V.Un(P.Sets(U32.is_ne(y, 0)), P.Areas(links, own))

def Ran(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +own: Nat, +y: U32, +n: U32) -> Data:
  {R.Run(P.Runs(), n, Nil{}, vs, bs, P.Areas(links, own)) == Some{Me.St{L.Puts(Sets(y, links, own), vs), cs}} : Maybe<&2, Me.St>}

# a word that is none of the three stays
def stays(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +own: Nat, +s: U32, +n: U32, +b: Bool, +y: U32, +sd: U32, +wish: U32, +i: U32, +j: U32, +fi: A.Areas.fine(P.Areas(links, own)), +r: L.Room(vs), +ha: L.Has.all(V.Un(P.Facts(s, b, sd, 0, wish), P.Areas(links, own)), vs), +al: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs), +e: Ran(vs, bs, cs, links, own, y, n), +mi: R.Miss(P.Words(b, y, 1), P.Areas(links, own), s, i, j)) -> C.Kept(bs, cs, i, j):
  On.stays.of(R.Run(P.Runs(), n, Nil{}, vs, bs, P.Areas(links, own)), P.Sets(U32.is_ne(y, 0)), P.Words(b, y, Bool.pick(U32, U32.is_ne(y, 0), 5, 1)), vs, P.Facts(s, b, sd, 0, wish), bs, cs, P.Areas(links, own), s, i, j, e, Wo.runs(vs, bs, links, own, s, n, b, y, sd, 0, wish, i, j, fi, r, ha, al, mi))

# all that Park.look reads is as before
def words(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +y: U32, +sd: U32, +wish: U32, +x: U32, +idle: U32, +solo: U32, +parked: U32, +fi: A.Areas.fine(Four(links, own, rec)), +r: L.Room(vs), +ha: L.Has.all(V.Un(P.Facts(s, b, sd, 0, wish), P.Areas(links, own)), vs), +ao: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs), +e: Ran(vs, bs, cs, links, own, y, n), al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs)) ->
    V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, cs):
  match al:
    case (+a1, (+a2, (+a3, (+a4, (+a5, _))))):
      +rs = Four(links, own, rec)
      +ls = Lk.Areas(links, rec)
      +f2 = fine.own(links, own, rec, fi)
      +h9 = nine(links, own, rec, b)
      +ws = U32.add(2, Me.Bit(b))
      (Ww.on(ls, s, 1n, G.At.wait(), A.Real(A.Ptr{2n, 0}, ls), bs, cs, stays(vs, bs, cs, links, own, s, n, b, y, sd, wish, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.wait()), f2, r, ha, ao, e, link(links, own, rec, s, b, y, G.At.wait(), fi, {==}, h9, {==}, {==})), a1),
        (Ww.on(ls, s, 1n, G.At.idle(), idle, bs, cs, stays(vs, bs, cs, links, own, s, n, b, y, sd, wish, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.idle()), f2, r, ha, ao, e, link(links, own, rec, s, b, y, G.At.idle(), fi, {==}, h9, {==}, {==})), a2),
          (Ww.on(ls, s, 1n, G.At.solo(), solo, bs, cs, stays(vs, bs, cs, links, own, s, n, b, y, sd, wish, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.solo()), f2, r, ha, ao, e, link(links, own, rec, s, b, y, G.At.solo(), fi, {==}, h9, {==}, {==})), a3),
            (Ww.on(ls, s, 1n, G.At.park(), parked, bs, cs, stays(vs, bs, cs, links, own, s, n, b, y, sd, wish, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.park()), f2, r, ha, ao, e, link(links, own, rec, s, b, y, G.At.park(), fi, {==}, h9, {==}, {==})), a4),
              (Ww.on(ls, s, 2n, ws, x, bs, cs, stays(vs, bs, cs, links, own, s, n, b, y, sd, wish, A.Buf(rs, 3n), A.Addr(rs, s, 3n, ws), f2, r, ha, ao, e, record(links, own, rec, s, b, y, ws, fi, two(links, own, rec, b), h9)), a5), Unit{})))))

# Whether it goes on after the work: only when somebody needs the work, and the lane wishes a stop
def Goes(+y: U32, +q: Bool) -> Bool:
  Bool.not(U32.is_ne(y, 0)) && q

def goes(o: Bool, +sd: U32, +q: Bool, +hs: {U32.is_ne(sd, 0) == True{} : Bool}) -> {U32.is_ne(P.Look.after(o, sd, 0, Me.Bit(q)), 0) == (Bool.not(o) && q) : Bool}:
  match o:
    case True{}:
      looks.over(sd, q, hs)
    case False{}:
      looks.work(sd, q, hs)

# THE END. cs: the memory after the question whether somebody needs the work. It has the words us and ps, and any other word (i, j) as before
def Land(go: Bool, +m: Maybe<&2, Me.St>, +ws: List<&2, U32>, +cs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +b: Bool, +x: U32, +q: Bool, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32) -> Data:
  match go:
    case True{}:
      R.Ends(m, Lk.After(b, x, Me.Bit(q), U32.add(idle, 1), solo, parked), ws, Lk.Facts(s, b, Me.Bit(q)), cs, Lk.Areas(links, rec), s, i, j)
    case False{}:
      {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}

def land(go: Bool, +m: Maybe<&2, Me.St>, +v: U32, +n: U32, +ws: List<&2, U32>, +cs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +b: Bool, +x: U32, +q: Bool, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +e: {m == T.Code(P.Next(v), n, ws, cs) : Maybe<&2, Me.St>}, +hv: {U32.is_ne(v, 0) == go : Bool},
    +fi: A.Areas.fine(Lk.Areas(links, rec)), +r: L.Room(ws), +ha: L.Has.all(V.Un(Lk.Facts(s, b, Me.Bit(q)), Lk.Areas(links, rec)), ws), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, cs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j)) -> Land(go, m, ws, cs, links, rec, s, b, x, q, idle, solo, parked, i, j):
  match go hv:
    case True{} +h:
      looked(m, v, n, ws, cs, links, rec, s, b, x, Me.Bit(q), idle, solo, parked, i, j, e, h, fi, r, ha, al, mi)
    case False{} +h:
      ended(m, v, n, ws, cs, e, h)

# the facts of the look after the question
def facts.after(o: Bool, +s: U32, +b: Bool, +sd: U32, +q: Bool, +links: Nat, +own: Nat, +rec: Nat, +vs: List<&2, U32>, +r: L.Room(vs), +ha: L.Has.all(Facts(s, b, sd, q, links, rec), vs)) -> L.Has.all(V.Un(Lk.Facts(s, b, Me.Bit(q)), Lk.Areas(links, rec)), L.Puts(V.Un(P.Sets(o), P.Areas(links, own)), vs)):
  match o:
    case True{}:
      L.keep(V.Un(Lk.Facts(s, b, Me.Bit(q)), Lk.Areas(links, rec)), V.Un(P.Sets(True{}), P.Areas(links, own)), [Ma.Run(), G.Fail()], vs, r, {==}, {==}, facts.look(s, b, sd, q, links, rec, vs, ha), ({==}, ({==}, ({==}, ({==}, Unit{})))))
    case False{}:
      L.keep(V.Un(Lk.Facts(s, b, Me.Bit(q)), Lk.Areas(links, rec)), V.Un(P.Sets(False{}), P.Areas(links, own)), [Ma.Run()], vs, r, {==}, {==}, facts.look(s, b, sd, q, links, rec, vs, ha), ({==}, ({==}, ({==}, ({==}, Unit{})))))

def Works(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2(Ran(vs, bs, cs, links, own, y, n), K.P2(R.Sure(P.Sets(U32.is_ne(y, 0)), vs, P.Facts(s, b, sd, 0, Me.Bit(q)), P.Words(b, y, Bool.pick(U32, U32.is_ne(y, 0), 5, 1)), cs, P.Areas(links, own), s),
    Land(Goes(y, q), T.Code(P.Part(), n, vs, bs), L.Puts(Sets(y, links, own), vs), cs, links, rec, s, b, x, q, idle, solo, parked, i, j)))>

def works.from(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fi: A.Areas.fine(Four(links, own, rec)), +r: L.Room(vs), +ha: L.Has.all(Facts(s, b, sd, q, links, rec), vs), +ao: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs),
    +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j), u: R.Ends(R.Run(P.Runs(), n, Nil{}, vs, bs, P.Areas(links, own)), P.After(b, y, U32.is_ne(y, 0)), vs, P.Facts(s, b, sd, 0, Me.Bit(q)), bs, P.Areas(links, own), s, 2, 0)) -> Works(vs, bs, links, own, rec, s, n, b, y, sd, q, x, idle, solo, parked, i, j):
  match u:
    case (+cs, (+run, (+su, _))):
      +o = U32.is_ne(y, 0)
      +ws = L.Puts(Sets(y, links, own), vs)
      +f2 = fine.own(links, own, rec, fi)
      (cs, (run, (su, land(Goes(y, q), T.Code(P.Part(), n, vs, bs), P.Look.after(o, sd, 0, Me.Bit(q)), n, ws, cs, links, rec, s, b, x, q, idle, solo, parked, i, j,
        Wo.next(vs, bs, cs, links, own, s, n, b, y, sd, 0, Me.Bit(q), f2, r, run, su), goes(o, sd, q, hs), fine.rec(links, own, rec, fi), L.room.puts(Sets(y, links, own), vs, r), facts.after(o, s, b, sd, q, links, own, rec, vs, r, ha),
        words(vs, bs, cs, links, own, rec, s, n, b, y, sd, Me.Bit(q), x, idle, solo, parked, fi, r, ha, ao, run, al), mi))))

# LEMMA. The lane is at work. It goes on when somebody needs the work and it wishes no stop; it goes back when it wishes one; and it is done when nobody needs the work
def works(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +own: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +y: U32, +sd: U32, +q: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fi: A.Areas.fine(Four(links, own, rec)), +r: L.Room(vs), +ha: L.Has.all(Facts(s, b, sd, q, links, rec), vs), +ao: V.All(P.Words(b, y, 1), P.Areas(links, own), s, bs),
    +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j)) -> Works(vs, bs, links, own, rec, s, n, b, y, sd, q, x, idle, solo, parked, i, j):
  works.from(vs, bs, links, own, rec, s, n, b, y, sd, q, x, idle, solo, parked, i, j, hs, fi, r, ha, ao, al, mi,
    Wo.runs(vs, bs, links, own, s, n, b, y, sd, 0, Me.Bit(q), 2, 0, fine.own(links, own, rec, fi), r, ha, ao, Sp.misses(P.Words(b, y, 1), P.Areas(links, own), s)))
