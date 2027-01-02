# Build: the runtime of a program, with the functions that start it
# =================================================================
#
# Bend evaluates four numbers of the runtime (status.bend). One of them says that its functions
# have fewer than 2^16 bytes. The start of a program depends on the kind of main only.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/access.bend as Ax
import ../../../Names/impl.bend as Nm
import ../../../Naive/impl.bend as Nv
import ../../../Face/impl.bend as Fc
import ../../../Flat/impl.bend as Fa
import ../../Flat/proofs/start.bend as Fs
import ../../Emit/impl.bend as Em
import ../../../Runtime/impl.bend as Rt
import ../../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/proofs/object.bend as Oj
import ./status_code.bend as Sc
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ./status_fits.bend as Sf
import ./status.bend as St
import ./walk_sound.bend as Ws

# Any runtime
# -----------

# what the object of a runtime takes
def Small(+o: Ob.Obj) -> Data:
  K.P2(K.Yes(Nat.is_le(Lk.Obj.count(o), 255n)), K.P2(K.Yes(Nat.is_le(Sc.count.labels(o), 127n)), K.P2(K.Yes(So.Bodies.low(Oj.Obj.bs(o), 32768)), K.Yes(N.fits(17n, So.Bodies.room(Oj.Obj.bs(o)))))))

# whether the functions gs can come to a runtime that is Few (status.bend)
def Little(+gs: List<&2, Em.Body>) -> Bool:
  Bool.and(Nat.is_le(List.length(&2, Em.Body, gs), 8n), Bool.and(So.Funs.low(gs, 32768), Bool.and(Nat.is_le(So.Funs.labs(gs), 8n), Nat.is_lt(Sm.Funs.most(gs), 16384n))))

# the runtime fs with the few functions gs
def both(+fs: List<&2, Em.Body>, +gs: List<&2, Em.Body>, +h: K.Yes(St.Few(fs)), +m: K.Yes(St.Small(Sm.Funs.most(fs))), +g: K.Yes(Little(gs))) -> Small(Ws.Made(St.Both(fs, gs))):
  +t1 = St.Both(fs, gs)
  -t4 = List.length(&2, Ob.Body, Oj.Obj.bs(Ws.Made(t1)))
  +a1 = Nat.is_le(8n+List.length(&2, Em.Body, fs), 255n)
  +a2 = So.Funs.low(fs, 32768)
  +a3 = Nat.is_le(8n+So.Funs.labs(fs), 127n)
  +a4 = St.Small(Sm.Funs.most(fs))
  -t2 = Bool.and(a3, a4)
  +b1 = Nat.is_le(List.length(&2, Em.Body, gs), 8n)
  +b2 = So.Funs.low(gs, 32768)
  +b3 = Nat.is_le(So.Funs.labs(gs), 8n)
  +b4 = Nat.is_lt(Sm.Funs.most(gs), 16384n)
  -t3 = Bool.and(b3, b4)
  +h2 = {K.and.r(a1, Bool.and(a2, t2), h) : K.Yes(Bool.and(a2, t2))}
  +h3 = {K.and.r(a2, t2, h2) : K.Yes(t2)}
  +g2 = {K.and.r(b1, Bool.and(b2, t3), g) : K.Yes(Bool.and(b2, t3))}
  +g3 = {K.and.r(b2, t3, g2) : K.Yes(t3)}
  +o = {Ob.Obj.empty() : Ob.Obj}
  +n = List.length(&2, Em.Body, t1)
  +r = So.Funs.room(t1)
  ((%Equal.sym(Nat, Lk.Obj.count(Ws.Made(t1)), t4, St.count.bs(Ws.Made(t1))) : K.Yes(Nat.is_le(_, 255n)); (%Equal.sym(Nat, t4, Nat.add(n, 0n), So.adds.count(t1, o)) : K.Yes(Nat.is_le(_, 255n)); (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : K.Yes(Nat.is_le(_, 255n)); (%Equal.sym(Nat, List.length(&2, Em.Body, t1), Nat.add(List.length(&2, Em.Body, fs), List.length(&2, Em.Body, gs)), St.app.count(fs, gs)) : K.Yes(Nat.is_le(_, 255n)); St.le.room(List.length(&2, Em.Body, fs), List.length(&2, Em.Body, gs), 8n, 255n, K.and.l(b1, Bool.and(b2, t3), g), K.and.l(a1, Bool.and(a2, t2), h)))))), ((%Equal.sym(Nat, Sc.Trie.count(Ob.Place, Lk.Obj.labels(Ws.Made(t1))), Sc.Tabs.labs(Oj.Obj.tabs(Ws.Made(t1))), Sf.labels.is(Ws.Made(t1))) : K.Yes(Nat.is_le(_, 127n)); K.le.trans(Sc.Tabs.labs(Oj.Obj.tabs(Ws.Made(t1))), Nat.add(So.Funs.labs(t1), 0n), 127n, So.adds.labs(t1, o), (%Equal.sym(Nat, Nat.add(So.Funs.labs(t1), 0n), So.Funs.labs(t1), K.add.zero(So.Funs.labs(t1))) : K.Yes(Nat.is_le(_, 127n)); (%Equal.sym(Nat, So.Funs.labs(t1), Nat.add(So.Funs.labs(fs), So.Funs.labs(gs)), St.app.labs(fs, gs)) : K.Yes(Nat.is_le(_, 127n)); St.le.room(So.Funs.labs(fs), So.Funs.labs(gs), 8n, 127n, K.and.l(b3, b4, g3), K.and.l(a3, a4, h3)))))), (So.adds.low(t1, o, 32768, St.app.low(fs, gs, 32768, K.and.l(a2, t2, h2), K.and.l(b2, t3, g2)), {==}), (%Equal.sym(Nat, So.Bodies.room(Oj.Obj.bs(Ws.Made(t1))), Nat.add(r, 0n), So.adds.room(t1, o)) : K.Yes(N.fits(17n, _)); (%Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : K.Yes(N.fits(17n, _)); N.fits.le(17n, r, Sm.Funs.most(t1), St.funs.le(t1), (%Equal.sym(Nat, Sm.Funs.most(t1), Nat.add(Sm.Funs.most(fs), Sm.Funs.most(gs)), St.app.most(fs, gs)) : K.Yes(N.fits(17n, _)); (+le = {St.le.room(1n+Sm.Funs.most(fs), Sm.Funs.most(gs), 16384n, 131072n, K.lt.weak(Sm.Funs.most(gs), 16384n, K.and.r(b3, b4, g3)), K.le.mono(16384n, 1n+Sm.Funs.most(fs), 114688n, K.lt.le(Sm.Funs.most(fs), 114688n, m))) : K.Yes(Nat.is_le(1n+Nat.add(Sm.Funs.most(fs), Sm.Funs.most(gs)), 131072n))}; Ax.fits.lt(17n, Nat.add(Sm.Funs.most(fs), Sm.Funs.most(gs)), K.le.lt(Nat.add(Sm.Funs.most(fs), Sm.Funs.most(gs)), 131072n, le))))))))))

# The start
# ---------

# the functions that start a program, for what is known of main (g), and the two exports
def Start.of(+ns: Nm.Trie<Fc.Info>, +g: Maybe<&2, Nv.Sig>) -> List<&2, Em.Body>:
  List.append(&2, Em.Body, Oj.Funs.put(Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), ns, Fs.Start.code(g)))), Ws.Ends())

def start.little(+ns: Nm.Trie<Fc.Info>, g: Maybe<&2, Nv.Sig>) -> K.Yes(Little(Start.of(ns, g))):
  match g:
    case Some{Nv.Sig.fun{_}}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case None{}:
      {==}

# The runtime
# -----------

def runtime.small() -> K.Yes(St.Small(Sm.Funs.most(Oj.Funs.put(Rt.Runtime.funs())))):
  +t1 = Oj.Funs.put(Rt.Runtime.funs())
  +a1 = Nat.is_le(8n+List.length(&2, Em.Body, t1), 255n)
  +a2 = So.Funs.low(t1, 32768)
  +a3 = Nat.is_le(8n+So.Funs.labs(t1), 127n)
  +a4 = St.Small(Sm.Funs.most(t1))
  K.and.r(a3, a4, K.and.r(a2, Bool.and(a3, a4), K.and.r(a1, Bool.and(a2, Bool.and(a3, a4)), St.runtime.few())))

# One by one
# ----------

def small.count(+o: Ob.Obj, h: Small(o)) -> K.Yes(Nat.is_le(Lk.Obj.count(o), 255n)):
  (a, _) = h
  a

def small.labs(+o: Ob.Obj, h: Small(o)) -> K.Yes(Nat.is_le(Sc.count.labels(o), 127n)):
  (_, r) = h
  (a, _) = r
  a

def small.low(+o: Ob.Obj, h: Small(o)) -> K.Yes(So.Bodies.low(Oj.Obj.bs(o), 32768)):
  (_, r) = h
  (_, r2) = r
  (a, _) = r2
  a

def small.room(+o: Ob.Obj, h: Small(o)) -> K.Yes(N.fits(17n, So.Bodies.room(Oj.Obj.bs(o)))):
  (_, r) = h
  (_, r2) = r
  (_, a) = r2
  a
