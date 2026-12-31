import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ./writes.bend as Wr
import ./lets.bend as L
import ./cells.bend as C
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./ones.bend as On
import ./sizes.bend as Sz

# From one memory to another, by runs that write only a few words
# ===============================================================
#
# That each other word stays is a function, and a function is used once. Here it is a fact instead (Near), from which `kept` gives any word, as often as one likes.

# the run of c from bs gives cs. ps, p1: the known words before and after; those that differ are in wr
def Ran(+c: Sh.Code, +n: U32, +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +rs: A.Areas(), +s: U32, +wr: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  K.P2({R.Run(c, n, Nil{}, vs, bs, rs) == Some{Me.St{L.Puts(V.Un(u1, rs), vs), cs}} : Maybe<&2, Me.St>}, K.P2(R.Sure(Nil{}, vs, fs, ps, bs, rs, s), K.P2({R.Go(c, Nil{}, fs, ps, rs) == Some{R.State{u1, p1}} : Maybe<&2, R.State>}, K.P2(On.Same.but(ps, p1, wr), K.P2(V.All(p1, rs, s, cs), K.P2(L.Room(vs), {Sz.Plain(c) == True{} : Bool}))))))

def One(+rs: A.Areas(), +s: U32, +wr: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(Sh.Code, c => Hp.Ex(U32, n => Hp.Ex(V.Facts(), u1 => Hp.Ex(List<&2, U32>, vs => Hp.Ex(V.Facts(), fs => Hp.Ex(V.Cells(), ps => Hp.Ex(V.Cells(), p1 => Ran(c, n, u1, vs, fs, ps, p1, rs, s, wr, bs, cs))))))))

def one.kept(+rs: A.Areas(), +s: U32, +wr: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +fi: A.Areas.fine(rs), +b: U32, +j: U32, +mi: R.Miss(wr, rs, s, b, j), h: One(rs, s, wr, bs, cs)) -> C.Kept(bs, cs, b, j):
  match h:
    case (+c, (+n, (+u1, (+vs, (+fs, (+ps, (+p1, (+run, (+su, (+go, (+sb, (+al, (+r, +pl))))))))))))):
      (On.stays.but(c, n, Nil{}, u1, vs, fs, ps, p1, bs, rs, s, wr, cs, b, j, r, fi, su, go, run, sb, mi, al), Sz.sizes(c, b, pl)(n)(vs)(bs)(L.Puts(V.Un(u1, rs), vs))(cs)(run))

# each word of the list us is one of ws
def Subs(us: V.Cells(), +ws: V.Cells()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{V.Cell{+r, +q, _}, rest}:
      K.P2({V.Find(ws, r, q) == Some{A.Num{0}} : Maybe<&2, A.Val>}, Subs(rest, ws))

def subs(us: V.Cells(), +ws: V.Cells(), +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +mi: R.Miss(ws, rs, s, b, j), h: Subs(us, ws)) -> R.Miss(us, rs, s, b, j):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{V.Cell{+r, +q, _}, +rest} Tuple{e, t}:
      (R.miss.found(ws, r, q, A.Num{0}, rs, s, b, j, mi, e), subs(rest, ws, rs, s, b, j, mi, t))

# FROM bs TO cs BY k RUNS, which write no other words than those of ws
def Near(k: Nat, +rs: A.Areas(), +s: U32, +ws: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match k:
    case 0n:
      {bs == cs : Mm.Buffers}
    case 1n+p:
      Hp.Ex(Mm.Buffers, ds => Hp.Ex(V.Cells(), us => K.P2(Subs(us, ws), K.P2(One(rs, s, us, bs, ds), Near(p, rs, s, ws, ds, cs)))))

def kept.then(+bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, h: C.Kept(bs, ds, b, j), g: C.Kept(ds, cs, b, j)) -> C.Kept(bs, cs, b, j):
  match h g:
    case Tuple{e, f} Tuple{e2, f2}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, b, j), Me.Read(ds, b, j), Me.Read(bs, b, j), e2, e), Equal.trans(Maybe<&2, U32>, Wr.Size(cs, b), Wr.Size(ds, b), Wr.Size(bs, b), f2, f))

# THE WORD j OF THE BUFFER b, none of ws, STAYS, and each buffer is as long as before
def kept(k: Nat, +rs: A.Areas(), +s: U32, +ws: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +fi: A.Areas.fine(rs), +b: U32, +j: U32, +mi: R.Miss(ws, rs, s, b, j), h: Near(k, rs, s, ws, bs, cs)) -> C.Kept(bs, cs, b, j):
  match k h:
    case 0n e:
      %e : C.Kept(bs, _, b, j)
      ({==}, {==})
    case 1n+(+p) Tuple{+ds, (+us, (su, (o, t)))}:
      kept.then(bs, ds, cs, b, j, one.kept(rs, s, us, bs, ds, fi, b, j, subs(us, ws, rs, s, b, j, mi, su), o), kept(p, rs, s, ws, ds, cs, fi, b, j, mi, t))

# one after the other
def then(k: Nat, +m: Nat, +rs: A.Areas(), +s: U32, +ws: V.Cells(), +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, h: Near(k, rs, s, ws, bs, ds), g: Near(m, rs, s, ws, ds, cs)) -> Near(Nat.add(k, m), rs, s, ws, bs, cs):
  match k h:
    case 0n e:
      %Equal.sym(Mm.Buffers, bs, ds, e) : Near(m, rs, s, ws, _, cs)
      g
    case 1n+(+p) Tuple{+es, (+us, (su, (o, t)))}:
      (es, (us, (su, (o, then(p, m, rs, s, ws, es, ds, cs, t, g)))))

# A RUN, as a fact: its memory, what is known there, and what d does after it
def Runs(+c: Sh.Code, +d: Sh.Code, +n: U32, +u1: V.Facts(), +vs: List<&2, U32>, +p1: V.Cells(), +rs: A.Areas(), +s: U32, +wr: V.Cells(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, cs => K.P2(One(rs, s, wr, bs, cs), K.P2({R.Run(c, n, Nil{}, vs, bs, rs) == Some{Me.St{L.Puts(V.Un(u1, rs), vs), cs}} : Maybe<&2, Me.St>}, K.P2({R.Run(T.Then(c, d), n, Nil{}, vs, bs, rs) == R.Run(d, n, u1, vs, cs, rs) : Maybe<&2, Me.St>}, V.All(p1, rs, s, cs)))))

def runs.of(+c: Sh.Code, +d: Sh.Code, +n: U32, +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +rs: A.Areas(), +s: U32, +wr: V.Cells(), +bs: Mm.Buffers, +r: L.Room(vs), +su: R.Sure(Nil{}, vs, fs, ps, bs, rs, s), +pl: {Sz.Plain(c) == True{} : Bool}, +sb: On.Same.but(ps, p1, wr), +h: {R.Go(c, Nil{}, fs, ps, rs) == Some{R.State{u1, p1}} : Maybe<&2, R.State>}, x: On.Whole(c, d, n, Nil{}, u1, vs, fs, p1, bs, rs, s)) -> Runs(c, d, n, u1, vs, p1, rs, s, wr, bs):
  match x:
    case (+cs, (+run, (goes, (_, (_, (_, +al)))))):
      (cs, ((c, (n, (u1, (vs, (fs, (ps, (p1, (run, (su, (h, (sb, (al, (r, pl))))))))))))), (run, (goes, al))))

def runs(+c: Sh.Code, +d: Sh.Code, +n: U32, +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +rs: A.Areas(), +s: U32, +wr: V.Cells(), +bs: Mm.Buffers, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(Nil{}, vs, fs, ps, bs, rs, s), +w: {T.Is.whole(c) == True{} : Bool}, +pl: {Sz.Plain(c) == True{} : Bool}, +sb: On.Same.but(ps, p1, wr), +h: {R.Go(c, Nil{}, fs, ps, rs) == Some{R.State{u1, p1}} : Maybe<&2, R.State>}) -> Runs(c, d, n, u1, vs, p1, rs, s, wr, bs):
  runs.of(c, d, n, u1, vs, fs, ps, p1, rs, s, wr, bs, r, su, pl, sb, h, On.whole(c, n, Nil{}, u1, vs, fs, ps, p1, bs, rs, s, d, r, fi, su, w, h))
