# Naive: a def that gets the list of its arguments
# ================================================
#
# The code of a def starts with this list. It knows of the first argument, and
# learns of the others when its walk needs them.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./walk.bend as W
import ./arity.bend as Ar
import ./pend.bend as Pd
import ./mask.bend as Mk
import ./kwt.bend as Kt
import ./kwb.bend as Kb
import ./sigs.bend as Sg
import ./state.bend as S
import ./state2.bend as S2

# The arguments in their order
# ----------------------------

# the arguments R, the last one first, and then Y
def rv(R: Gh.G, Y: List<&2, Pd.FI>) -> List<&2, Pd.FI>:
  match R:
    case Gh.G.arg{q, a, b}:
      rv(b, Con{Pd.FI{q, a}, Y})
    case _:
      Y

# Eval's list of them
def rv.args(R: Gh.G, +Y: List<&2, Pd.FI>) -> {Gh.rapp(Gh.xa(R), Pd.agx(Pd.ay(Y))) == Pd.agx(Pd.ay(rv(R, Y))) : List<&2, El.Arg>}:
  match R:
    case Gh.G.arg{+q, +a, +b}:
      rv.args(b, Con{Pd.FI{q, a}, Y})
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}

def app.assoc(a: Cd.Val, -x: Cd.Val, -y: Cd.Val, -c: Cd.Val) ->
  {Cd.Val.append(Cd.Val.append(a, Cd.Val.con{x, Cd.Val.con{y, Cd.Val.nil{}}}), c) == Cd.Val.append(a, Cd.Val.con{x, Cd.Val.con{y, c}}) : Cd.Val}:
  match a:
    case Cd.Val.con{+z, +r}:
      Equal.cong(Cd.Val, Cd.Val, v => Cd.Val.con{z, v}, Cd.Val.append(Cd.Val.append(r, Cd.Val.con{x, Cd.Val.con{y, Cd.Val.nil{}}}), c), Cd.Val.append(r, Cd.Val.con{x, Cd.Val.con{y, c}}), app.assoc(r, x, y, c))
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

# the machine's list of them
def rv.vals(R: Gh.G, +Y: List<&2, Pd.FI>, +sg: Nm.Trie<Nv.Sig>) -> {Cd.Val.append(Gh.vl(sg, R), Pd.plx(sg, Pd.ay(Y))) == Pd.plx(sg, Pd.ay(rv(R, Y))) : Cd.Val}:
  match R:
    case Gh.G.arg{+q, +a, +b}:
      Equal.trans(Cd.Val, Cd.Val.append(Cd.Val.append(Gh.vl(sg, b), N.ar(Cd.Quan.is_dead(q), Gh.val(sg, a), Cd.Val.nil{})), Pd.plx(sg, Pd.ay(Y))),
        Cd.Val.append(Gh.vl(sg, b), Pd.plx(sg, Pd.ay(Con{Pd.FI{q, a}, Y}))), Pd.plx(sg, Pd.ay(rv(b, Con{Pd.FI{q, a}, Y}))),
        app.assoc(Gh.vl(sg, b), N.fl(Cd.Quan.is_dead(q)), Gh.val(sg, a), Pd.plx(sg, Pd.ay(Y))), rv.vals(b, Con{Pd.FI{q, a}, Y}, sg))
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}

def rv.ok(R: Gh.G, -Y: List<&2, Pd.FI>, -ds: List<&2, Bk.Def>, h: Gh.wa(R, ds), g: Pd.XOk(Pd.ay(Y), True{}, ds)) -> Pd.XOk(Pd.ay(rv(R, Y)), True{}, ds):
  match R:
    case Gh.G.arg{+q, +a, +b}:
      (hq, ha, hb) = h
      rv.ok(b, Con{Pd.FI{q, a}, Y}, ds, hb, ((hq, ha), g))
    case Gh.G.lab{_}:
      g
    case Gh.G.rfl{}:
      g
    case Gh.G.opq{_}:
      g
    case Gh.G.tup{_, _, _}:
      g
    case Gh.G.bad{_}:
      g
    case Gh.G.ref{_, _}:
      g
    case Gh.G.fun{_, _}:
      g
    case Gh.G.par{_, _, _, _, _}:
      g
    case Gh.G.thk{_, _}:
      g
    case Gh.G.nil{}:
      g
    case Gh.G.con{_, _, _}:
      g

# Y, then z
def snc(Y: List<&2, Pd.FI>, z: Pd.FI) -> List<&2, Pd.FI>:
  match Y:
    case Nil{}:
      [z]
    case Con{y, rest}:
      Con{y, snc(rest, z)}

def rv.snc(R: Gh.G, +Y: List<&2, Pd.FI>, +z: Pd.FI) -> {rv(R, snc(Y, z)) == snc(rv(R, Y), z) : List<&2, Pd.FI>}:
  match R:
    case Gh.G.arg{+q, +a, +b}:
      rv.snc(b, Con{Pd.FI{q, a}, Y}, z)
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}

def ini.snc(Y: List<&2, Pd.FI>, +y: Pd.FI, +z: Pd.FI) -> {Kt.ini(snc(Y, z), y) == Con{y, Y} : List<&2, Pd.FI>}:
  match Y:
    case Nil{}:
      {==}
    case Con{+y2, +rest}:
      Equal.cong(List<&2, Pd.FI>, List<&2, Pd.FI>, l => Con{y, l}, Kt.ini(snc(rest, z), y2), Con{y2, rest}, ini.snc(rest, y2, z))

# the walk needs the last argument z
def hl.of(M: List<&2, Pd.FI>, +z: Pd.FI, +q1: Bk.Quan, +x1: Gh.G, +v: Bk.Term, -k: List<&2, Word(8n)>, h: {Ar.is_leaf(W.WP(v, Nil{}, Pd.agx(Pd.ay(Con{Pd.FI{q1, x1}, M})))) == False{} : Bool}) ->
  Kt.HL(snc(M, z), Some{k}, v, Gh.G.nil{}, Pd.Pn.args{[Pd.AI{False{}, q1, x1}]}):
  match M:
    case Nil{}:
      h
    case Con{+y2, +r}:
      %Equal.sym(List<&2, Pd.FI>, Kt.ini(snc(r, z), y2), Con{y2, r}, ini.snc(r, y2, z)) : {Ar.is_leaf(W.WP(v, Nil{}, Pd.ag(Pd.Pn.args{[Pd.AI{False{}, q1, x1}]}, _))) == False{} : Bool}
      h

# The call
# --------

# the def k of the body v gets the arguments A: it starts its walk, and gets to
# its end
type CK<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term, -A: Gh.G, -kf: List<&2, Cd.Frame>, -F: Nat> is Data:
  CK{s0: Cd.Step, t0: Bk.Term, w0: Nat, k0: K.KR1(Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf), s0),
    r: Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), Some{k}, Gh.vl(Nv.Sigs.of(ds), A), s0, t0, w0, S2.rwp(v, A), kf, F>}

def mw.free(+u: Bk.Term, -es: Gh.G, +a: Pd.AI, +xs: List<&2, Pd.AI>, -Y: List<&2, Pd.FI>, -F: Nat, -w: Nat, ht: {El.Term.takes(u) == True{} : Bool}) -> Kb.Mw(u, es, Pd.Pn.args{Con{a, xs}}, Y, F, w):
  %Equal.sym(Bool, El.Term.takes(u), True{}, ht) : Gh.Imp(Bool.or(Bool.not(_), False{}), {w == Kt.uwP(u, es, Pd.Pn.args{Con{a, xs}}, Y, F) : Nat})
  {==}

# the machine enters the code of the def
def call.in(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +Z: Cd.Val, +kf: List<&2, Cd.Frame>, hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: {Nv.Term.is_fun(v) == True{} : Bool},
  +q1: Bk.Quan, +x1: Gh.G, +Y: List<&2, Pd.FI>, ez: {Z == Pd.plx(Nv.Sigs.of(ds), Pd.ay(Con{Pd.FI{q1, x1}, Y})) : Cd.Val}) ->
  K.KR1(Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Z, kf), Pd.stP(Nv.Sigs.of(ds), v, Gh.G.nil{}, Some{k}, Z, Y, Pd.Pn.args{[Pd.AI{False{}, q1, x1}]}, kf)):
  +sg = Nv.Sigs.of(ds)
  +kd = Nv.Book.code(ds)
  +o = Pd.OU(sg, v, Gh.G.nil{}, Some{k}, L.arg0())
  %Equal.sym(Cd.Val, P.pick(N.ms(o), Cd.Val.nil{}), Cd.Val.nil{}, Mk.le.pick(N.ms(o), Mk.ms.le(v, sg, Nil{}, Some{k}, None{}, L.arg0()))) :
    K.KR1(kd, Cd.Step.call(Cd.Def.find(kd, k), Z, kf), N.St(Nv.Out.code(o), N.en2(Z, _, Pd.plx(sg, Pd.ay(Con{Pd.FI{q1, x1}, Y}))), kf))
  %ez : K.KR1(kd, Cd.Step.call(Cd.Def.find(kd, k), Z, kf), N.St(Nv.Out.code(o), N.en2(Z, Cd.Val.nil{}, _), kf))
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(kd, k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(sg, k, v)}}, Sg.find.fun(ds, k, v, hb, ht)) :
    K.KR1(kd, Cd.Step.call(_, Z, kf), N.St(Nv.Out.code(o), N.en2(Z, Cd.Val.nil{}, Z), kf))
  (0n, {==})

def call.go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +kf: List<&2, Cd.Frame>, +F: Nat, hd: S.DefOk(ds, k, v), hr: Gh.wa(Gh.G.arg{q, a, R}, ds),
  +q1: Bk.Quan, +x1: Gh.G, +Y: List<&2, Pd.FI>, +el: {rv(Gh.G.arg{q, a, R}, Nil{}) == Con{Pd.FI{q1, x1}, Y} : List<&2, Pd.FI>}, hl: Kt.HL(Y, Some{k}, v, Gh.G.nil{}, Pd.Pn.args{[Pd.AI{False{}, q1, x1}]})) -> CK<ds, k, v, Gh.G.arg{q, a, R}, kf, F>:
  (+hb, +ht) = hd
  +sg = Nv.Sigs.of(ds)
  +kd = Nv.Book.code(ds)
  +A = {Gh.G.arg{q, a, R} : Gh.G}
  +Z = Gh.vl(sg, A)
  +p = {Pd.Pn.args{[Pd.AI{False{}, q1, x1}]} : Pd.Pn}
  +s0 = Pd.stP(sg, v, Gh.G.nil{}, Some{k}, Z, Y, p, kf)
  +t0 = El.Term.spine(Pd.ag(p, Y), El.Term.subst(v, Nil{}, 0n))
  +w0 = Kt.uwP(v, Gh.G.nil{}, p, Y, F)
  CK{s0, t0, w0,
    call.in(ds, k, v, Z, kf, hb, ht, q1, x1, Y, (%el : {Z == Pd.plx(sg, Pd.ay(_)) : Cd.Val}; rv.vals(R, [Pd.FI{q, a}], sg) : {Z == Pd.plx(sg, Pd.ay(Con{Pd.FI{q1, x1}, Y})) : Cd.Val})),
    (%Equal.sym(List<&2, El.Arg>, Gh.rapp(Gh.xa(A), Nil{}), Pd.ag(p, Y), (%el : {Gh.rapp(Gh.xa(A), Nil{}) == Pd.agx(Pd.ay(_)) : List<&2, El.Arg>}; rv.args(A, Nil{}) : {Gh.rapp(Gh.xa(A), Nil{}) == Pd.ag(p, Y) : List<&2, El.Arg>})) :
        Kt.KW<ds, sg, kd, Some{k}, Z, s0, t0, w0, W.WP(v, Nil{}, _), kf, F>;
      Kb.kw(v, ds, sg, kd, Some{k}, Z, Y, kf, F, w0, Gh.G.nil{}, p, {==}, (%el : Pd.XOk(Pd.ay(_), True{}, ds); rv.ok(A, Nil{}, ds, hr, {==}) : Pd.POk(p, Y, True{}, ds)), {==}, Kb.mw.is(v, Gh.G.nil{}, p, Y, F), {==}, hl)
      : Kt.KW<ds, sg, kd, Some{k}, Z, s0, t0, w0, S2.rwp(v, A), kf, F>)}

def call.of(M: List<&2, Pd.FI>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +kf: List<&2, Cd.Frame>, +F: Nat, hd: S.DefOk(ds, k, v), hr: Gh.wa(Gh.G.arg{q, a, R}, ds),
  hn: {Ar.is_leaf(S2.rwp(v, R)) == False{} : Bool}, +e: {rv(R, Nil{}) == M : List<&2, Pd.FI>}) -> CK<ds, k, v, Gh.G.arg{q, a, R}, kf, F>:
  match M:
    case Nil{}:
      call.go(ds, k, v, q, a, R, kf, F, hd, hr, q, a, Nil{},
        Equal.trans(List<&2, Pd.FI>, rv(R, [Pd.FI{q, a}]), snc(rv(R, Nil{}), Pd.FI{q, a}), [Pd.FI{q, a}], rv.snc(R, Nil{}, Pd.FI{q, a}), Equal.cong(List<&2, Pd.FI>, List<&2, Pd.FI>, l => snc(l, Pd.FI{q, a}), rv(R, Nil{}), Nil{}, e)), {==})
    case Con{Pd.FI{+q1, +x1}, +M2}:
      +M1 = {Con{Pd.FI{q1, x1}, M2} : List<&2, Pd.FI>}
      call.go(ds, k, v, q, a, R, kf, F, hd, hr, q1, x1, snc(M2, Pd.FI{q, a}),
        Equal.trans(List<&2, Pd.FI>, rv(R, [Pd.FI{q, a}]), snc(rv(R, Nil{}), Pd.FI{q, a}), snc(M1, Pd.FI{q, a}), rv.snc(R, Nil{}, Pd.FI{q, a}), Equal.cong(List<&2, Pd.FI>, List<&2, Pd.FI>, l => snc(l, Pd.FI{q, a}), rv(R, Nil{}), M1, e)),
        hl.of(M2, Pd.FI{q, a}, q1, x1, v, k,
          (%e : {Ar.is_leaf(W.WP(v, Nil{}, Pd.agx(Pd.ay(_)))) == False{} : Bool};
            (%rv.args(R, Nil{}) : {Ar.is_leaf(W.WP(v, Nil{}, _)) == False{} : Bool}; hn : {Ar.is_leaf(W.WP(v, Nil{}, Pd.agx(Pd.ay(rv(R, Nil{}))))) == False{} : Bool})
            : {Ar.is_leaf(W.WP(v, Nil{}, Pd.agx(Pd.ay(M1)))) == False{} : Bool})))

# a call of the def k with the arguments R and then a, when it needs a
def call(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +kf: List<&2, Cd.Frame>, +F: Nat, hd: S.DefOk(ds, k, v), hr: Gh.wa(Gh.G.arg{q, a, R}, ds),
  hn: {Ar.is_leaf(S2.rwp(v, R)) == False{} : Bool}) -> CK<ds, k, v, Gh.G.arg{q, a, R}, kf, F>:
  call.of(rv(R, Nil{}), ds, k, v, q, a, R, kf, F, hd, hr, hn, {==})
