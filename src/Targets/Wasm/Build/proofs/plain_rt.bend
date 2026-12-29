# Build: the runtime of a program, with the functions that start it
# =================================================================
#
# Bend evaluates four numbers of the runtime (status.bend). One of them says that its functions
# have fewer than 2^16 bytes. The start of a program depends on the kind of main only.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as Ax
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../Flat/proofs/start.bend as Fs
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/source.bend as Se
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/proofs/object.bend as Oj
import ../../../../Compiler/Build/impl.bend as Bd
import ./status_code.bend as Sc
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ./status_fits.bend as Sf
import ./status.bend as St
import ./walk_sound.bend as Ws

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Any runtime
# -----------

# what the object of a runtime takes
def Small(+o: Ob.Obj) -> Data:
  K.P2({Nat.is_le(Lk.Obj.count(o), 255n) == True{} : Bool}, K.P2({Nat.is_le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), 127n) == True{} : Bool}, K.P2({So.Bodies.low(Oj.Obj.bs(o), 32768) == True{} : Bool}, {N.fits(17n, So.Bodies.room(Oj.Obj.bs(o))) == True{} : Bool})))

def made(+fs: List<&2, Em.Body>, +c: {Nat.is_le(List.length(&2, Em.Body, fs), 255n) == True{} : Bool}, +l: {Nat.is_le(So.Funs.labs(fs), 127n) == True{} : Bool}, +t: {So.Funs.low(fs, 32768) == True{} : Bool}, +b: {N.fits(17n, Sm.Funs.most(fs)) == True{} : Bool}) -> Small(Ws.Made(fs)):
  +o = {Ob.Obj.empty() : Ob.Obj}
  +n = List.length(&2, Em.Body, fs)
  +r = So.Funs.room(fs)
  ((%Equal.sym(Nat, Lk.Obj.count(Ws.Made(fs)), List.length(&2, Ob.Body, Oj.Obj.bs(Ws.Made(fs))), St.count.bs(Ws.Made(fs))) : {Nat.is_le(_, 255n) == True{} : Bool};
      (%Equal.sym(Nat, List.length(&2, Ob.Body, Oj.Obj.bs(Ws.Made(fs))), Nat.add(n, 0n), So.adds.count(fs, o)) : {Nat.is_le(_, 255n) == True{} : Bool};
        (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Nat.is_le(_, 255n) == True{} : Bool}; c))),
    ((%Equal.sym(Nat, Sc.Trie.count(Ob.Place, Lk.Obj.labels(Ws.Made(fs))), Sc.Tabs.labs(Oj.Obj.tabs(Ws.Made(fs))), Sf.labels.is(Ws.Made(fs))) : {Nat.is_le(_, 127n) == True{} : Bool};
        K.le.trans(Sc.Tabs.labs(Oj.Obj.tabs(Ws.Made(fs))), Nat.add(So.Funs.labs(fs), 0n), 127n, So.adds.labs(fs, o), (%Equal.sym(Nat, Nat.add(So.Funs.labs(fs), 0n), So.Funs.labs(fs), K.add.zero(So.Funs.labs(fs))) : {Nat.is_le(_, 127n) == True{} : Bool}; l))),
      (So.adds.low(fs, o, 32768, t, {==}),
        (%Equal.sym(Nat, So.Bodies.room(Oj.Obj.bs(Ws.Made(fs))), Nat.add(r, 0n), So.adds.room(fs, o)) : {N.fits(17n, _) == True{} : Bool};
          (%Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : {N.fits(17n, _) == True{} : Bool}; N.fits.le(17n, r, Sm.Funs.most(fs), St.funs.le(fs), b))))))

# whether the functions gs can come to a runtime that is Few (status.bend)
def Little(+gs: List<&2, Em.Body>) -> Bool:
  Bool.and(Nat.is_le(List.length(&2, Em.Body, gs), 8n), Bool.and(So.Funs.low(gs, 32768), Bool.and(Nat.is_le(So.Funs.labs(gs), 8n), Nat.is_lt(Sm.Funs.most(gs), 16384n))))

# a runtime of less than 2^16 + 2^15 + 2^14 and less than 2^14 more fit into 17 bits
def sum.fits(+a: Nat, +b: Nat, +ha: {Nat.is_lt(a, 114688n) == True{} : Bool}, +hb: {Nat.is_lt(b, 16384n) == True{} : Bool}) -> {N.fits(17n, Nat.add(a, b)) == True{} : Bool}:
  +le = {St.le.room(1n+a, b, 16384n, 131072n, K.lt.weak(b, 16384n, hb), K.le.mono(16384n, 1n+a, 114688n, K.lt.le(a, 114688n, ha))) : {Nat.is_le(1n+Nat.add(a, b), 131072n) == True{} : Bool}}
  Ax.fits.lt(17n, Nat.add(a, b), K.le.lt(Nat.add(a, b), 131072n, le))

# the runtime fs with the few functions gs
def both(+fs: List<&2, Em.Body>, +gs: List<&2, Em.Body>, +h: {St.Few(fs) == True{} : Bool}, +m: {St.Small(Sm.Funs.most(fs)) == True{} : Bool}, +g: {Little(gs) == True{} : Bool}) -> Small(Ws.Made(St.Both(fs, gs))):
  +a1 = Nat.is_le(8n+List.length(&2, Em.Body, fs), 255n)
  +a2 = So.Funs.low(fs, 32768)
  +a3 = Nat.is_le(8n+So.Funs.labs(fs), 127n)
  +a4 = St.Small(Sm.Funs.most(fs))
  +b1 = Nat.is_le(List.length(&2, Em.Body, gs), 8n)
  +b2 = So.Funs.low(gs, 32768)
  +b3 = Nat.is_le(So.Funs.labs(gs), 8n)
  +b4 = Nat.is_lt(Sm.Funs.most(gs), 16384n)
  +h2 = {K.and.r(a1, Bool.and(a2, Bool.and(a3, a4)), h) : {Bool.and(a2, Bool.and(a3, a4)) == True{} : Bool}}
  +h3 = {K.and.r(a2, Bool.and(a3, a4), h2) : {Bool.and(a3, a4) == True{} : Bool}}
  +g2 = {K.and.r(b1, Bool.and(b2, Bool.and(b3, b4)), g) : {Bool.and(b2, Bool.and(b3, b4)) == True{} : Bool}}
  +g3 = {K.and.r(b2, Bool.and(b3, b4), g2) : {Bool.and(b3, b4) == True{} : Bool}}
  made(St.Both(fs, gs),
    (%Equal.sym(Nat, List.length(&2, Em.Body, St.Both(fs, gs)), Nat.add(List.length(&2, Em.Body, fs), List.length(&2, Em.Body, gs)), St.app.count(fs, gs)) : {Nat.is_le(_, 255n) == True{} : Bool};
      St.le.room(List.length(&2, Em.Body, fs), List.length(&2, Em.Body, gs), 8n, 255n, K.and.l(b1, Bool.and(b2, Bool.and(b3, b4)), g), K.and.l(a1, Bool.and(a2, Bool.and(a3, a4)), h))),
    (%Equal.sym(Nat, So.Funs.labs(St.Both(fs, gs)), Nat.add(So.Funs.labs(fs), So.Funs.labs(gs)), St.app.labs(fs, gs)) : {Nat.is_le(_, 127n) == True{} : Bool};
      St.le.room(So.Funs.labs(fs), So.Funs.labs(gs), 8n, 127n, K.and.l(b3, b4, g3), K.and.l(a3, a4, h3))),
    St.app.low(fs, gs, 32768, K.and.l(a2, Bool.and(a3, a4), h2), K.and.l(b2, Bool.and(b3, b4), g2)),
    (%Equal.sym(Nat, Sm.Funs.most(St.Both(fs, gs)), Nat.add(Sm.Funs.most(fs), Sm.Funs.most(gs)), St.app.most(fs, gs)) : {N.fits(17n, _) == True{} : Bool};
      sum.fits(Sm.Funs.most(fs), Sm.Funs.most(gs), m, K.and.r(b3, b4, g3))))

# The start
# ---------

# the functions that start a program, for what is known of main (g), and the two exports
def Start.of(+ns: Nm.Trie<Fc.Info>, +g: Maybe<&2, Nv.Sig>) -> List<&2, Em.Body>:
  List.append(&2, Em.Body, Oj.Funs.put(Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), ns, Fs.Start.code(g)))), Ws.Ends())

def start.little(+ns: Nm.Trie<Fc.Info>, g: Maybe<&2, Nv.Sig>) -> {Little(Start.of(ns, g)) == True{} : Bool}:
  match g:
    case Some{Nv.Sig.fun{_}}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case None{}:
      {==}

# The runtime
# -----------

def runtime.small() -> {St.Small(Sm.Funs.most(Oj.Funs.put(Rt.Runtime.funs()))) == True{} : Bool}:
  St.few.small(Oj.Funs.put(Rt.Runtime.funs()), St.runtime.few())

# One by one
# ----------

def small.count(+o: Ob.Obj, h: Small(o)) -> {Nat.is_le(Lk.Obj.count(o), 255n) == True{} : Bool}:
  (a, _) = h
  a

def small.labs(+o: Ob.Obj, h: Small(o)) -> {Nat.is_le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), 127n) == True{} : Bool}:
  (_, r) = h
  (a, _) = r
  a

def small.low(+o: Ob.Obj, h: Small(o)) -> {So.Bodies.low(Oj.Obj.bs(o), 32768) == True{} : Bool}:
  (_, r) = h
  (_, r2) = r
  (a, _) = r2
  a

def small.room(+o: Ob.Obj, h: Small(o)) -> {N.fits(17n, So.Bodies.room(Oj.Obj.bs(o))) == True{} : Bool}:
  (_, r) = h
  (_, r2) = r
  (_, a) = r2
  a
