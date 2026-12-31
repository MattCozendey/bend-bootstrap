# The first part of Enter, as Enter.law asks for it
# =================================================
#
# ./lanes_begin.bend and ./lanes_again.bend give the run of Fresh and Clean, for the first work of a lane in an epoch and for a later one. Enter.law of ./lanes_enter.bend asks for the run of Begin, where a lane that is not
# the first one does both, and that of the variables only T has changed.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_enter.bend as E
import ./lanes_jumps.bend as J
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc

def Xs() -> Data:
  List<&2, U32>

def May() -> Data:
  Maybe<&2, Me.St>

def then.id(m: May()) -> {Me.St.then(m, ws => cs => Some{Me.St{ws, cs}}) == m : May()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

# a question whose answer is yes
def when(+a: Sh.Code, +vs: Xs(), +v: Mm.Buffers, +m: U32, +hm: S.Vars.has(vs, G.Me(), m), +nz: {U32.is_ne(m, 0) == True{} : Bool}) -> {Me.Code.run(G.When(G.V(G.Me()), a), 0, 0, 0, vs, v) == Me.Code.run(a, 0, 0, 0, vs, v) : May()}:
  +r = Me.Code.run(a, 0, 0, 0, vs, v)
  +z = {Some{Me.St{vs, v}} : May()}
  +end = r
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Me(), 0), Some{m}, hm) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(May(), U32.is_ne(x, 0), r, z), ws => cs => Some{Me.St{ws, cs}})) == end : May()}
  %Equal.sym(Bool, U32.is_ne(m, 0), True{}, nz) : {Me.St.then(Bool.pick(May(), _, r, z), ws => cs => Some{Me.St{ws, cs}}) == end : May()}
  then.id(r)

# a helper gets its memory and then cleans it
def helper(+vs: Xs(), +v: Mm.Buffers, +m: U32, +hm: S.Vars.has(vs, G.Me(), m), +nz: {U32.is_ne(m, 0) == True{} : Bool}) -> {Me.Code.run(E.Begin(), 0, 0, 0, vs, v) == Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 0, 0, 0, vs, v) : May()}:
  Equal.cong(May(), May(), x => Me.St.then(x, ws => cs => Me.Code.run(G.Clean(), 0, 0, 0, ws, cs)), Me.Code.run(G.When(G.V(G.Me()), G.Fresh()), 0, 0, 0, vs, v), Me.Code.run(G.Fresh(), 0, 0, 0, vs, v), when(G.Fresh(), vs, v, m, hm, nz))

# the variables after it. o: where the old space starts
def Out(+o: U32, +vs: Xs()) -> Xs():
  Le.Puts([Le.Known{G.T(), U32.add(o, Cc.Slack8())}, Le.Known{G.T(), o}], vs)

def rel.of(+lo: U32, +pc: U32, +rel: U32, +vs: Xs(), h: Le.Has.all(Fc.Known(lo, pc, rel), vs)) -> Le.Has.all(Cc.Known(rel), vs):
  (_, (_, a)) = h
  a

# LEMMA. run: `first` or `later`, whose variables have Lo, Piece and Rel put in once more
def begin(+vs: Xs(), +v: Mm.Buffers, +u: Mm.Buffers, +m: U32, +lo: U32, +pc: U32, +rel: U32, +o: U32, +hm: S.Vars.has(vs, G.Me(), m), +nz: {U32.is_ne(m, 0) == True{} : Bool}, +kn: Le.Has.all(Fc.Known(lo, pc, rel), vs),
  +run: {Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 0, 0, 0, Le.Puts(Fc.Known(lo, pc, rel), vs), v) == Some{Me.St{Le.Puts(Cc.Frozen.vars(o, Cc.Known(rel)), Le.Puts(Fc.Known(lo, pc, rel), vs)), u}} : May()}) -> K.P2(J.Runs(E.Begin(), vs, v, Out(o, vs), u), J.Sets(vs, Out(o, vs), [G.T()])):
  +e1 = {Le.selfs(Fc.Known(lo, pc, rel), vs, kn) : {Le.Puts(Fc.Known(lo, pc, rel), vs) == vs : Xs()}}
  +e2 = {Le.selfs(Cc.Known(rel), vs, rel.of(lo, pc, rel, vs, kn)) : {Le.Puts(Cc.Known(rel), vs) == vs : Xs()}}
  +r1 = {(%e1 : {Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 0, 0, 0, _, v) == Some{Me.St{Le.Puts(Cc.Frozen.vars(o, Cc.Known(rel)), _), u}} : May()}; run) : {Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 0, 0, 0, vs, v) == Some{Me.St{Out(o, Le.Puts(Cc.Known(rel), vs)), u}} : May()}}
  +r2 = {(%e2 : {Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 0, 0, 0, vs, v) == Some{Me.St{Out(o, _), u}} : May()}; r1) : {Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 0, 0, 0, vs, v) == Some{Me.St{Out(o, vs), u}} : May()}}
  (Equal.trans(May(), Me.Code.run(E.Begin(), 0, 0, 0, vs, v), Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 0, 0, 0, vs, v), Some{Me.St{Out(o, vs), u}}, helper(vs, v, m, hm, nz), r2), ([Le.Known{G.T(), U32.add(o, Cc.Slack8())}, Le.Known{G.T(), o}], ({==}, ({==}, {==}))))
