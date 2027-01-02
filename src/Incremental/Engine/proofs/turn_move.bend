# The engine: a load or an edit keeps the turns
# =============================================
#
# A move changes nothing of the last program but the defs that it marks (Alike). A home whose
# def has no mark after the move had none before it (quiet), and keeps its object.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./sets.bend as St
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
# the proof of a law that is used here
import ./tab_laws.bend as Ta
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ../../../Demand/terms.bend as Te

def Name() -> Data:
  List<&2, Word(8n)>

# a set with more names has the ones that it had
def adds.quiet(js: List<&2, Name()>, +s: En.Picked, +k: Name(), +h: K.No(En.Picked.has(En.Picked.adds(js, s), k))) -> K.No(En.Picked.has(s, k)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      {\{True: _ => h2 => h2; \{False: \{En.Picked: _ => +t => +h2 => By.bool.of(Sd.Name.is_eq(k, j), b2 => K.No(Te.is_some.of2(k, t)), e => K.ft(K.No(Te.is_some.of2(k, t)), (%Np.get.same(Unit, j, Some{Unit{}}, t) : K.No(Maybe.is_some(&2, Unit, _)); %Np.name.eq(k, j, e) : K.No(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Te.set.of2(j, t)))); h2)), e => (%Np.get.other(Unit, k, j, Some{Unit{}}, t, e) : K.No(Maybe.is_some(&2, Unit, _)); h2)); \{}}; \{}}} : @b3: Bool -> @s2: En.Picked -> @+h2: K.No(En.Picked.has(En.Picked.if(b3, j, s2), k)) -> K.No(En.Picked.has(s2, k))}(En.Picked.has(s, j), s, adds.quiet(rest, En.Picked.add(j, s), k, h))

# The last program
# ----------------

# a and b differ in their marks at most, and b has no mark that a does not have
def Alike(-a: En.Last, -b: En.Last) -> Data:
  K.P2({En.Last.linked(a) == En.Last.linked(b) : Lk.Linked}, K.P2({En.Last.homes(a) == En.Last.homes(b) : Lk.Homes<Bui.Seen>}, K.P2({En.Last.rank(a) == En.Last.rank(b) : Nat},
    K.P2({En.Last.start(a) == En.Last.start(b) : List<&2, Nt.Home>}, {En.Last.odd(a) == En.Last.odd(b) : List<&2, Nt.Home>}))))

def alike.changed(-js: List<&2, Name()>, la: En.Last) -> Alike(En.Last.changed(js, la), la):
  match la:
    case En.Last{_, _, _, _, _, _}:
      ({==}, ({==}, ({==}, ({==}, {==}))))

def alike.trans(-a: En.Last, -b: En.Last, -c: En.Last, p: Alike(a, b), q: Alike(b, c)) -> Alike(a, c):
  (p1, r1) = p
  (p2, r2) = r1
  (p3, r3) = r2
  (p4, p5) = r3
  (q1, s1) = q
  (q2, s2) = s1
  (q3, s3) = s2
  (q4, q5) = s3
  (Equal.trans(Lk.Linked, En.Last.linked(a), En.Last.linked(b), En.Last.linked(c), p1, q1), (Equal.trans(Lk.Homes<Bui.Seen>, En.Last.homes(a), En.Last.homes(b), En.Last.homes(c), p2, q2),
    (Equal.trans(Nat, En.Last.rank(a), En.Last.rank(b), En.Last.rank(c), p3, q3), (Equal.trans(List<&2, Nt.Home>, En.Last.start(a), En.Last.start(b), En.Last.start(c), p4, q4),
      (%q5 : {En.Last.odd(a) == _ : List<&2, Nt.Home>}; p5)))))

def quiet.changed(+js: List<&2, Name()>, la: En.Last, +k: Name(), h: K.No(En.Picked.has(En.Last.changes(En.Last.changed(js, la)), k))) -> K.No(En.Picked.has(En.Last.changes(la), k)):
  match la:
    case En.Last{_, _, _, _, _, +ch}:
      adds.quiet(js, ch, k, h)

# b is a with some defs marked, twice
def Moved(-b: En.Last, -a: En.Last) -> Data:
  Sigma<&2, &2, List<&2, Name()>, js => Sigma<&2, &2, List<&2, Name()>, ks => {b == En.Last.changed(ks, En.Last.changed(js, a)) : En.Last}>>

def moved(+m: Mv.Move, +st: En.Engine) -> Moved(En.Engine.last(Mv.Move.run(m, st)), En.Engine.last(st)):
  +t2 = En.Engine.known(st)
  +r = En.Diff.of(Mv.Move.names(m, st), En.Engine.defs(st), Bd.Known.sigs(t2), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), En.Diff{En.Picked.empty(), En.Picked.empty()})
  +ts = Mv.Move.types(m, st)
  +a = En.Facts.move(En.Types.same(Mv.Move.names(m, st), En.Engine.types(st), ts), Mv.Move.names(m, st), ts, Bd.Known.found(t2), En.Facts.kept(En.Engine.facts(st)))
  +t3 = Sd.Bool.is_eq(En.Answer.fd(a), Bd.Known.found(t2))
  +t1 = En.Engine.redo(t3, En.Engine.again(r, st), st, Mv.Move.defs(m, st))
  (t1, (En.Picked.names(En.Users.all(En.Ifaces.changed(En.Ifaces.redo(t1, En.Engine.defs(st), Mv.Move.defs(m, st), En.Answer.fd(a), t3, Mv.Move.sigs(m, st), En.Diff.sigs(r), En.Ifaces{Bd.Known.ifaces(t2), Nil{}})), En.Engine.users(st), En.Picked.empty())), {==}))

def moved.alike(-b: En.Last, +a: En.Last, h: Moved(b, a)) -> Alike(b, a):
  (+js, r) = h
  (+ks, e) = r
  +t1 = En.Last.changed(js, a)
  %Equal.sym(En.Last, b, En.Last.changed(ks, t1), e) : Alike(_, a)
  alike.trans(En.Last.changed(ks, t1), t1, a, alike.changed(ks, t1), alike.changed(js, a))

# the marks are a set that adds has made
def changed.good(+js: List<&2, Name()>, la: En.Last, g: St.Good(En.Last.changes(la))) -> St.Good(En.Last.changes(En.Last.changed(js, la))):
  match la:
    case En.Last{_, _, _, _, _, +ch}:
      St.adds.good(js, ch, g)

# One home
# --------

# what Stays says, by its parts
def Held(+i: Nt.Home, +o: Ob.Obj, +hs: Lk.Homes<Bui.Seen>, +ss: List<&2, Nt.Home>, b: Bool, +st: En.Engine) -> Data:
  K.P2({Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, hs)) == Some{o} : G.Obj()}, K.P2(K.Yes(En.Seen.is_held(Lk.Homes.get(Bui.Seen, i, hs), i, hs, ss)),
    La.Unless(b, K.P2({En.Engine.object(i, st) == Some{o} : G.Obj()}, K.Yes(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), hs, En.Engine.defs(st)))))))

def there(js: List<&2, Nt.Home>, +hs: Lk.Homes<Bui.Seen>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Bk.Def>, h: K.Yes(En.Homes.are_there(js, hs, ds)), f: La.Free(js, ds, es)) -> K.Yes(En.Homes.are_there(js, hs, es)):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      (f1, f2) = f
      +t3 = Bui.Homes.has(Bui.Seen, j, hs)
      -t2 = En.Homes.are_there(rest, hs, ds)
      +t1 = En.Home.is_free(j, es)
      +a = Bool.or(t3, En.Home.is_free(j, ds))
      +c = Bool.or(t3, t1)
      +g = {h : K.Yes(Bool.and(a, t2))}
      K.and.i(c, En.Homes.are_there(rest, hs, es), {\{True: _ => h2 => f3 => {==}; \{False: \{True: h2 => f3 => f3; \{False: h2 => f3 => K.ff(K.Yes(t1), h2); \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> @h2: K.Yes(Bool.or(b2, c2)) -> @f3: La.Unless(Bool.not(c2), K.Yes(t1)) -> K.Yes(Bool.or(b2, t1))}(t3, En.Home.is_free(j, ds), K.and.l(a, t2, g), f1),
        there(rest, hs, ds, es, K.and.r(a, t2, g), f2))

# what a home has in the engine st, when the homes hs are there
def Has(+i: Nt.Home, +o: Ob.Obj, +hs: Lk.Homes<Bui.Seen>, +st: En.Engine) -> Data:
  K.P2({En.Engine.object(i, st) == Some{o} : G.Obj()}, K.Yes(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), hs, En.Engine.defs(st))))

# the engine before the move m, and after it
def Old(+n: Op.Seed, +h: Op.Ops()) -> En.Engine:
  Op.run(h, n)

def New(+n: Op.Seed, +h: Op.Ops(), +m: Mv.Move) -> En.Engine:
  Op.run(Con{Op.Op.move{m}, h}, n)

def last.moved(+n: Op.Seed, +h: Op.Ops(), +m: Mv.Move) -> Moved(En.Engine.last(New(n, h, m)), En.Engine.last(Old(n, h))):
  moved(m, Old(n, h))

def stay(g: G.Reg(), +n: Op.Seed, +h: Op.Ops(), +m: Mv.Move, +a: Alike(En.Engine.last(New(n, h, m)), En.Engine.last(Old(n, h))), s: La.Stay(g, En.Engine.last(Old(n, h)), Old(n, h))) -> La.Stay(g, En.Engine.last(New(n, h, m)), New(n, h, m)):
  match g:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (x, y) = s
      +t4 = En.Home.name(i)
      +t3 = En.Engine.last(New(n, h, m))
      +t2 = En.Engine.last(Old(n, h))
      +t5 = En.Picked.has(En.Last.changes(t2), t4)
      ({\{Tuple: _ => \{Tuple: eh => \{Tuple: _ => \{Tuple: es => _ => (+la = t2; +t1 = En.Last.homes(la); -t7 = Has(i, o, t1, New(n, h, m)); -t6 = Has(i, o, t1, Old(n, h)); +lb = t3; +b = En.Picked.has(En.Last.changes(lb), t4); %Equal.sym(Lk.Homes<Bui.Seen>, En.Last.homes(lb), t1, eh) : Held(i, o, _, En.Last.start(lb), b, New(n, h, m)); %Equal.sym(List<&2, Nt.Home>, En.Last.start(lb), En.Last.start(la), es) : Held(i, o, t1, _, b, New(n, h, m)); {\{Tuple: a3 => \{Tuple: b4 => c => (a3, (b4, By.bool.of(En.Picked.has(En.Last.changes(t3), t4), b3 => La.Unless(b3, t7), +e => Unit{}, +e => {\{Tuple: has => t => {\{Tuple: a2 => f => (a2, there(Ob.Obj.homes(o, Nil{}), t1, En.Engine.defs(Old(n, h)), En.Engine.defs(New(n, h, m)), t, f)); \{}} : @q2: K.P2({En.Engine.object(i, New(n, h, m)) == Some{o} : G.Obj()}, La.Free(Ob.Obj.homes(o, Nil{}), En.Engine.defs(Old(n, h)), En.Engine.defs(New(n, h, m)))) -> t7}(La.a_quiet_def_stays(n, h, m, i, o, has, e)); \{}} : @g2: t6 -> t7}(By.bool(t5, b2 => @e2: K.No(b2) -> @h2: La.Unless(b2, t6) -> t6, e2 => h2 => K.ft(t6, e2), e2 => h2 => h2)({\{Tuple: +js => \{Tuple: ks => e3 => quiet.changed(js, t2, t4, quiet.changed(ks, En.Last.changed(js, t2), t4, (%e3 : K.No(En.Picked.has(En.Last.changes(_), t4)); e))); \{}}; \{}} : @h3: Moved(t3, t2) -> K.No(t5)}(last.moved(n, h, m)))(c))))); \{}}; \{}} : @g3: Held(i, o, t1, En.Last.start(la), t5, Old(n, h)) -> Held(i, o, t1, En.Last.start(la), En.Picked.has(En.Last.changes(t3), t4), New(n, h, m))}(x)); \{}}; \{}}; \{}}; \{}} : @a4: Alike(t3, t2) -> La.Stays(i, o, t3, New(n, h, m))}(a), stay(rest, n, h, m, a, y))

# Turns
# -----

def kept(ts: Tn.Turns(), +n: Op.Seed, +h: Op.Ops(), +m: Mv.Move, +a: Alike(En.Engine.last(New(n, h, m)), En.Engine.last(Old(n, h))), k: La.Kept.in(ts, En.Engine.last(Old(n, h)), Old(n, h))) -> La.Kept.in(ts, En.Engine.last(New(n, h, m)), New(n, h, m)):
  match ts:
    case Nil{}:
      (_, r1) = a
      (_, r2) = r1
      (er, _) = r2
      %k : {En.Last.rank(En.Engine.last(New(n, h, m))) == _ : Nat}
      er
    case Con{+t, +rest}:
      (el, r1) = a
      (eh, r2) = r1
      (_, r3) = r2
      (es, eo) = r3
      (k1, q1) = k
      (k2, q2) = q1
      (k3, q3) = q2
      (k4, q4) = q3
      (kg, q5) = q4
      (k5, k6) = q5
      +ts0 = {ts : Tn.Turns()}
      +la = En.Engine.last(Old(n, h))
      +lb = En.Engine.last(New(n, h, m))
      (Equal.trans(Lk.Linked, En.Last.linked(lb), En.Last.linked(la), Tn.Turns.linked(ts0), el, k1), (k2,
        ((%Equal.sym(List<&2, Nt.Home>, En.Last.odd(lb), En.Last.odd(la), eo) : Tn.Odd(Tn.Turns.homes(ts0), _); k3), (Equal.trans(List<&2, Nt.Home>, En.Last.start(lb), En.Last.start(la), Ob.Obj.homes(Tn.Turn.runtime(t), Nil{}), es, k4),
          ({\{Tuple: +js => \{Tuple: +ks => e => (%Equal.sym(En.Last, lb, En.Last.changed(ks, En.Last.changed(js, la)), e) : St.Good(En.Last.changes(_)); changed.good(ks, En.Last.changed(js, la), changed.good(js, la, kg))); \{}}; \{}} : @h2: Moved(lb, la) -> St.Good(En.Last.changes(lb))}(last.moved(n, h, m)), ((%Equal.sym(Lk.Homes<Bui.Seen>, En.Last.homes(lb), En.Last.homes(la), eh) : La.Table(_, Tn.Turns.homes(ts0)); k5), stay(Tn.Turns.homes(ts0), n, h, m, a, k6)))))))

def La.a_move_keeps_the_turns(n, h, m, ts, k):
  kept(ts, n, h, m, moved.alike(En.Engine.last(New(n, h, m)), En.Engine.last(Old(n, h)), last.moved(n, h, m)), k)
