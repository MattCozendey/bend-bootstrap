# At a sure jump of the kind calls no late value is there
# =======================================================
#
# The kind calls says that after Before the lane neither begins to look which forks are there nor took a late value. LEMMA learns: then it has not to look at this jump (J.Jump.learns is no). LEMMA lates: and the first bit of Late.var is 0.
# All runs here are those of the lane on its slice, from y: after the mark. When a late value may be there, Late must come to its end: this is Ends, which Late.law of ./lanes_behind_late.bend gives.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/names.bend as Nm
import ../../Machine/proofs/passes_code.bend as P
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/rows.bend as Ro
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/spares.bend as Sa
import ../../Machine/proofs/words.bend as Wo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_before.bend as Be
import ./lanes_behind_slot.bend as Sl
import ./lanes_calls_deed.bend as Cd
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_last_jump.bend as Lj
import ./lanes_learn_before.bend as Lb
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Go(+c: Sh.Code, +n: U32, +ws: Vs(), +m: Mm.Buffers) -> End():
  L.Does(c, n, Me.St{ws, m})

# Steps
# -----

def then.end(m: End()) -> {Me.St.then(m, ws => ds => Some{Me.St{ws, ds}}) == m : End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

def Said(+t: Sh.Exp, +n: U32, +ws: Vs(), +m: Mm.Buffers, +x: U32) -> Data:
  {Vd.On(t, n, Me.St{ws, m}) == Some{x} : Maybe<&2, U32>}

def chosen(q: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +ws: Vs(), +m: Mm.Buffers, +x: U32, +h: Said(t, n, ws, m, x), +e: {U32.is_ne(x, 0) == q : Bool}) ->
  {Go(Sh.Code.if{t, a, b, d}, n, ws, m) == Me.St.then(Bool.pick(End(), q, Go(a, n, ws, m), Go(b, n, ws, m)), us => cs => Go(d, n, us, cs)) : End()}:
  %e : {Go(Sh.Code.if{t, a, b, d}, n, ws, m) == Me.St.then(Bool.pick(End(), _, Go(a, n, ws, m), Go(b, n, ws, m)), us => cs => Go(d, n, us, cs)) : End()}
  %Equal.sym(Maybe<&2, U32>, Vd.On(t, n, Me.St{ws, m}), Some{x}, h) : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(End(), U32.is_ne(y, 0), Go(a, n, ws, m), Go(b, n, ws, m)), us => cs => Go(d, n, us, cs))) == Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Go(a, n, ws, m), Go(b, n, ws, m)), us => cs => Go(d, n, us, cs)) : End()}
  {==}

def yes(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +n: U32, +ws: Vs(), +m: Mm.Buffers, +x: U32, +h: Said(t, n, ws, m, x), +e: {U32.is_ne(x, 0) == True{} : Bool}) -> {Go(Sh.Code.if{t, a, b, Ma.End()}, n, ws, m) == Go(a, n, ws, m) : End()}:
  Equal.trans(End(), Go(Sh.Code.if{t, a, b, Ma.End()}, n, ws, m), Me.St.then(Go(a, n, ws, m), us => cs => Some{Me.St{us, cs}}), Go(a, n, ws, m), chosen(True{}, t, a, b, Ma.End(), n, ws, m, x, h, e), then.end(Go(a, n, ws, m)))

def no(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +n: U32, +ws: Vs(), +m: Mm.Buffers, +x: U32, +h: Said(t, n, ws, m, x), +e: {U32.is_ne(x, 0) == False{} : Bool}) -> {Go(Sh.Code.if{t, a, b, Ma.End()}, n, ws, m) == Go(b, n, ws, m) : End()}:
  Equal.trans(End(), Go(Sh.Code.if{t, a, b, Ma.End()}, n, ws, m), Me.St.then(Go(b, n, ws, m), us => cs => Some{Me.St{us, cs}}), Go(b, n, ws, m), chosen(False{}, t, a, b, Ma.End(), n, ws, m, x, h, e), then.end(Go(b, n, ws, m)))

# a changes nothing
def seq(+a: Sh.Code, +d: Sh.Code, +n: U32, +ws: Vs(), +m: Mm.Buffers, h: {Go(a, n, ws, m) == Some{Me.St{ws, m}} : End()}) -> {Go(G.Seq(a, d), n, ws, m) == Go(d, n, ws, m) : End()}:
  %Equal.sym(End(), Go(a, n, ws, m), Some{Me.St{ws, m}}, h) : {Me.St.then(_, us => cs => Go(d, n, us, cs)) == Go(d, n, ws, m) : End()}
  {==}

# What the lane has
# -----------------

# ws: a jump with its keys, when Before asks for its frame
def Keyed(+ws: Vs(), +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: U32, +q: U32, +k: U32, +o: U32) -> Data:
  Gc.And(Vd.Vals(ws, xl, xh, yl, yh, w), Gc.And(S.Vars.has(ws, G.On(), o), Gc.And(Gc.And(S.Vars.has(ws, G.Late.var(), q), S.Vars.has(ws, Ma.Left(), k)), Gc.And(S.Vars.has(ws, G.Join(), 0), Gc.And(S.Vars.has(ws, G.Goes(), 1), Gc.And(S.Vars.has(ws, G.Taken(), 0), S.Vars.has(ws, G.Fail(), 0)))))))

def both.zero(+b: Bool, +o: U32, +e: {b == False{} : Bool}) -> {U32.is_ne(U32.and(1, U32.and(o, Me.Bit(b))), 0) == False{} : Bool}:
  %Equal.sym(Bool, b, False{}, e) : {U32.is_ne(U32.and(1, U32.and(o, Me.Bit(_))), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(o, 0), 0, Be.none(o)) : {U32.is_ne(U32.and(1, _), 0) == False{} : Bool}
  {==}

def bit.no(+b: Bool, +e: {b == False{} : Bool}) -> {U32.is_ne(Me.Bit(b), 0) == False{} : Bool}:
  Wo.bit.no(b, e)

def to(+n: U32, +ws: Vs(), +m: Mm.Buffers, +hc: S.Vars.has(ws, Ma.Code(), J.Goto())) -> Said(G.Op.is(Ma.Op.goto_one{}), n, ws, m, 1):
  Sc.eval.op(Sh.Bin.eq{}, G.V(Ma.Code()), G.K(J.Goto()), n, ws, m, J.Goto(), J.Goto(), 1, hc, {==}, {==})

# the end of a turn: not here
def ends(+n: U32, +ws: Vs(), +m: Mm.Buffers, +yl: U32, +o: U32, +hc: S.Vars.has(ws, Ma.Code(), J.Goto()), +ho: S.Vars.has(ws, G.On(), o), +hl: S.Vars.has(ws, G.KL(), yl), +e: {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}) -> {Go(Be.Ends(), n, ws, m) == Some{Me.St{ws, m}} : End()}:
  +b = {U32.is_eq(yl, G.Bottom.bytes()) : Bool}
  +t2 = {Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())) : Sh.Exp}
  no(Ma.And(Be.To(), Ma.And(G.V(G.On()), t2)), G.When(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()),
    G.Seq(G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.off())), G.Mode.put(G.Mode.none(), Ma.End())), G.When(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Ma.Let(G.Wish(), G.K(2), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Tops())))))), Ma.End(), n, ws, m, U32.and(1, U32.and(o, Me.Bit(b))),
    Sc.eval.op(Sh.Bin.and{}, Be.To(), Ma.And(G.V(G.On()), t2), n, ws, m, 1, U32.and(o, Me.Bit(b)), U32.and(1, U32.and(o, Me.Bit(b))), to(n, ws, m, hc),
      Sc.eval.op(Sh.Bin.and{}, G.V(G.On()), t2, n, ws, m, o, Me.Bit(b), U32.and(o, Me.Bit(b)), ho, Sc.eval.op(Sh.Bin.eq{}, G.V(G.KL()), G.K(G.Bottom.bytes()), n, ws, m, yl, G.Bottom.bytes(), Me.Bit(b), hl, {==}, {==}), {==}), {==}),
    both.zero(b, o, e))

# the value goes back to a frame that the lane does not watch: nothing has to do with forks
def back(+n: U32, +ws: Vs(), +m: Mm.Buffers, +yl: U32, +w: U32, +hj: S.Vars.has(ws, G.Join(), 0), +hl: S.Vars.has(ws, G.KL(), yl), +hw: S.Vars.has(ws, G.Watch(), w), +e: {U32.is_eq(yl, w) == False{} : Bool}) -> {Go(G.Back(), n, ws, m) == Some{Me.St{ws, m}} : End()}:
  +a = {Ma.Let(G.Join(), G.K(0), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.GiveUp(), G.Seq(G.Pop(), G.Top.late()), Ma.End()}) : Sh.Code}
  +d = {Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(1)), Ma.Let(G.Join(), G.K(1), Ma.End()), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.Finish(), G.Pop(), Ma.End()}, Ma.End()} : Sh.Code}
  +t = {Ma.Eq(G.V(G.KL()), G.V(G.Watch())) : Sh.Exp}
  Equal.trans(End(), Go(G.Back(), n, ws, m), Go(G.When(t, d), n, ws, m), Some{Me.St{ws, m}}, seq(G.When(G.V(G.Join()), a), G.When(t, d), n, ws, m, no(G.V(G.Join()), a, Ma.End(), n, ws, m, 0, hj, {==})),
    no(t, d, Ma.End(), n, ws, m, Me.Bit(U32.is_eq(yl, w)), Vd.eq.vars(G.KL(), G.Watch(), n, ws, m, yl, w, hl, hw), bit.no(U32.is_eq(yl, w), e)))

def comes(+n: U32, +ws: Vs(), +m: Mm.Buffers, +xl: U32, +yl: U32, +hc: S.Vars.has(ws, Ma.Code(), J.Goto()), +hx: S.Vars.has(ws, Ma.XL(), xl), +hl: S.Vars.has(ws, G.KL(), yl), +rd: {Me.Read(m, 1, U32.shrn(yl, 2n)) == Some{xl} : Maybe<&2, U32>}) -> Said(Be.Comes(), n, ws, m, 1):
  +at = {(%Equal.sym(Maybe<&2, U32>, Vd.On(Ma.Shr(G.V(G.KL()), 2), n, Me.St{ws, m}), Some{U32.shrn(yl, 2n)}, Vd.place(n, ws, m, yl, hl)) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(m, 1, j)) == Some{xl} : Maybe<&2, U32>}; rd) : Said(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, n, ws, m, xl)}
  Sc.eval.op(Sh.Bin.and{}, Be.To(), Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, ws, m, 1, 1, 1, to(n, ws, m, hc), Sc.eval.op(Sh.Bin.eq{}, Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X(), n, ws, m, xl, xl, 1, at, hx, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Me.Bit(z)}, U32.is_eq(xl, xl), True{}, Q.eq.same(xl))), {==})

def looks(+n: U32, +ws: Vs(), +m: Mm.Buffers, +q: U32, +k: U32, +hq: S.Vars.has(ws, G.Late.var(), q), +hk: S.Vars.has(ws, Ma.Left(), k)) -> Said(Be.Learns(), n, ws, m, U32.and(U32.shrn(q, 1n), Me.Bit(U32.is_ne(k, 0)))):
  Sc.eval.op(Sh.Bin.and{}, Ma.Shr(G.V(G.Late.var()), 1), Ma.Ne(G.V(Ma.Left()), G.K(0)), n, ws, m, U32.shrn(q, 1n), Me.Bit(U32.is_ne(k, 0)), U32.and(U32.shrn(q, 1n), Me.Bit(U32.is_ne(k, 0))),
    Sc.eval.op(Sh.Bin.shr{}, G.V(G.Late.var()), G.K(1), n, ws, m, q, 1, U32.shrn(q, 1n), hq, {==}, Be.shr1(q)), Sc.eval.op(Sh.Bin.ne{}, G.V(Ma.Left()), G.K(0), n, ws, m, k, 0, Me.Bit(U32.is_ne(k, 0)), hk, {==}, {==}), {==})

def framed(+n: U32, +ws: Vs(), +m: Mm.Buffers, +yh: U32, +hh: S.Vars.has(ws, G.KH(), yh), +f: {J.Jump.is_frame(yh) == True{} : Bool}) -> {Go(Be.Goes(), n, ws, m) == Go(Be.Framed(), n, ws, m) : End()}:
  yes(G.IsFrame(G.V(G.KH())), Be.Framed(), Ma.End(), n, ws, m, Me.Bit(J.Jump.is_frame(yh)), Vd.frame(n, ws, m, yh, hh), Wo.bit.yes(J.Jump.is_frame(yh), f))

def first(+n: U32, +ws: Vs(), +m: Mm.Buffers, +xh: U32, +hc: S.Vars.has(ws, Ma.Code(), J.Goto()), +h: S.Vars.has(ws, Ma.XHi(), xh), +e: {U32.is_eq(xh, 1920) == False{} : Bool}) -> {Go(Lb.Fifth(), n, ws, m) == Go(Be.Rest(), n, ws, m) : End()}:
  no(Be.First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Be.Rest(), n, ws, m, Me.Bit(U32.is_eq(xh, 1920)), Vd.with.goto(Ma.XHi(), 1920, n, ws, m, xh, hc, h), bit.no(U32.is_eq(xh, 1920), e))

# up to the frame
def up(+n: U32, +ws: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: U32, +q: U32, +k: U32, +o: U32, h: Keyed(ws, xl, xh, yl, yh, w, q, k, o), f: Cd.Facts(m, xl, xh, yl, yh, w)) -> {Go(Lb.Fifth(), n, ws, m) == Go(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), n, ws, m) : End()}:
  match h f:
    case Tuple{Tuple{+hc, Tuple{_, Tuple{+hh, Tuple{+hl, _}}}}, Tuple{+ho, _}} Tuple{_, Tuple{_, Tuple{_, Tuple{+e1, +e2}}}}:
      Equal.trans(End(), Go(Lb.Fifth(), n, ws, m), Go(Be.Rest(), n, ws, m), Go(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), n, ws, m), first(n, ws, m, xh, hc, hh, e1), seq(Be.Ends(), G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), n, ws, m, ends(n, ws, m, yl, o, hc, ho, hl, e2)))

# A late value may be there: the code comes to Late
def one(+n: U32, +ws: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: U32, +k: U32, +o: U32, h: Keyed(ws, xl, xh, yl, yh, w, 1, k, o), f: Cd.Facts(m, xl, xh, yl, yh, w)) -> {Go(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), n, ws, m) == Go(G.Late(), n, ws, m) : End()}:
  match h f:
    case Tuple{Tuple{+hc, Tuple{+hx, Tuple{_, Tuple{+hl, Tuple{+hh, +hw}}}}}, Tuple{_, Tuple{Tuple{+hq, +hk}, Tuple{+hj, Tuple{+hg, Tuple{+ht, +hf}}}}}} Tuple{+fr, Tuple{+ne, Tuple{+rd, _}}}:
      +d = {G.When(Be.Lates(), G.Late()) : Sh.Code}
      +st = {Some{Me.St{ws, m}} : End()}
      +ways = {Equal.trans(End(), Go(Be.Ways(), n, ws, m), Go(G.Back(), n, ws, m), st, yes(Be.Comes(), G.Back(), G.Under(), n, ws, m, 1, comes(n, ws, m, xl, yl, hc, hx, hl, rd), {==}), back(n, ws, m, yl, w, hj, hl, hw, ne)) : {Go(Be.Ways(), n, ws, m) == st : End()}}
      +fd = {Equal.trans(End(), Go(Be.Framed(), n, ws, m), Go(Be.Ways(), n, ws, m), st, no(Be.Learns(), G.Learn(), Be.Ways(), n, ws, m, U32.and(0, Me.Bit(U32.is_ne(k, 0))), looks(n, ws, m, 1, k, hq, hk), Be.zero.and(Me.Bit(U32.is_ne(k, 0)))), ways) : {Go(Be.Framed(), n, ws, m) == st : End()}}
      +gs = {Equal.trans(End(), Go(Be.Goes(), n, ws, m), Go(Be.Framed(), n, ws, m), st, framed(n, ws, m, yh, hh, fr), fd) : {Go(Be.Goes(), n, ws, m) == st : End()}}
      Equal.trans(End(), Go(G.Seq(Be.Goes(), d), n, ws, m), Go(d, n, ws, m), Go(G.Late(), n, ws, m), seq(Be.Goes(), d, n, ws, m, gs),
        yes(Be.Lates(), G.Late(), Ma.End(), n, ws, m, 1, Sc.eval.op(Sh.Bin.and{}, G.V(G.Goes()), Ma.Lt(G.Changed(), Ma.And(G.V(G.Late.var()), G.K(1))), n, ws, m, 1, 1, 1, hg,
          Sc.eval.op(Sh.Bin.lt{}, G.Changed(), Ma.And(G.V(G.Late.var()), G.K(1)), n, ws, m, 0, 1, 1, Sc.eval.op(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), n, ws, m, 0, 0, 0, ht, hf, {==}), Sc.eval.op(Sh.Bin.and{}, G.V(G.Late.var()), G.K(1), n, ws, m, 1, 1, 1, hq, {==}, {==}), {==}), {==}), {==}))

# The lane has to look
# --------------------

# after Learn
def Looked(+yl: U32, +yh: U32, +p: U32) -> Le.Sets():
  [Le.Known{G.Taken(), 1}, Le.Known{Ma.Many.var(), 0}, Le.Known{Ma.Next(), p}, Le.Known{G.Stage(), 12}, Le.Known{G.Ent(), 0}, Le.Known{G.J(), 0}, Le.Known{G.KF(), 0}, Le.Known{G.CH(), yh}, Le.Known{G.CL(), yl}, Le.Known{G.Late.var(), 0}]

def learn(+n: U32, +ws: Vs(), +m: Mm.Buffers, +yl: U32, +yh: U32, +p: U32, +r: Le.Room(ws), +hl: S.Vars.has(ws, G.KL(), yl), +hh: S.Vars.has(ws, G.KH(), yh), +hp: S.Vars.has(ws, Ma.Pc(), p)) -> {Go(G.Learn(), n, ws, m) == Some{Me.St{Le.Puts(Looked(yl, yh, p), ws), m}} : End()}:
  +kn = {[Le.Known{G.KL(), yl}, Le.Known{G.KH(), yh}, Le.Known{Ma.Pc(), p}] : Le.Sets()}
  +self = {Le.selfs(kn, ws, (hl, (hh, (hp, Unit{})))) : {Le.Puts(kn, ws) == ws : Vs()}}
  +us = {List.append(&2, Le.Known, Looked(yl, yh, p), kn) : Le.Sets()}
  %self : {Go(G.Learn(), n, _, m) == Some{Me.St{Le.Puts(Looked(yl, yh, p), _), m}} : End()}
  Ro.row(G.Group.slice(G.Learn()), n, kn, ws, Nil{}, m, Ro.Env{us, Nil{}}, r, {==}, {==}, Unit{}, {==})

def two(+n: U32, +ws: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: U32, +k: U32, +o: U32, +p: U32, +r: Le.Room(ws), +hp: S.Vars.has(ws, Ma.Pc(), p), +more: {U32.is_ne(k, 0) == True{} : Bool}, h: Keyed(ws, xl, xh, yl, yh, w, 2, k, o), f: Cd.Facts(m, xl, xh, yl, yh, w)) ->
  {Go(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), n, ws, m) == Some{Me.St{Le.Puts(Looked(yl, yh, p), ws), m}} : End()}:
  match h f:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+hl, Tuple{+hh, _}}}}}, Tuple{_, Tuple{Tuple{+hq, +hk}, Tuple{_, Tuple{+hg, Tuple{_, +hf}}}}}} Tuple{+fr, _}:
      +d = {G.When(Be.Lates(), G.Late()) : Sh.Code}
      +us = {Le.Puts(Looked(yl, yh, p), ws) : Vs()}
      +st = {Some{Me.St{us, m}} : End()}
      +fd = {Equal.trans(End(), Go(Be.Framed(), n, ws, m), Go(G.Learn(), n, ws, m), st, yes(Be.Learns(), G.Learn(), Be.Ways(), n, ws, m, U32.and(1, Me.Bit(U32.is_ne(k, 0))), looks(n, ws, m, 2, k, hq, hk), (%Equal.sym(Bool, U32.is_ne(k, 0), True{}, more) : {U32.is_ne(U32.and(1, Me.Bit(_)), 0) == True{} : Bool}; {==})), learn(n, ws, m, yl, yh, p, r, hl, hh, hp)) : {Go(Be.Framed(), n, ws, m) == st : End()}}
      +gs = {Equal.trans(End(), Go(Be.Goes(), n, ws, m), Go(Be.Framed(), n, ws, m), st, framed(n, ws, m, yh, hh, fr), fd) : {Go(Be.Goes(), n, ws, m) == st : End()}}
      +ks = {Looked(yl, yh, p) : Le.Sets()}
      Equal.trans(End(), Go(G.Seq(Be.Goes(), d), n, ws, m), Go(d, n, us, m), st, (%Equal.sym(End(), Go(Be.Goes(), n, ws, m), st, gs) : {Me.St.then(_, zs => cs => Go(d, n, zs, cs)) == Go(d, n, us, m) : End()}; {==}),
        no(Be.Lates(), G.Late(), Ma.End(), n, us, m, 0, Sc.eval.op(Sh.Bin.and{}, G.V(G.Goes()), Ma.Lt(G.Changed(), Ma.And(G.V(G.Late.var()), G.K(1))), n, us, m, 1, 0, 0, Le.knows(ks, ws, G.Goes(), 1, r, {==}, hg),
          Sc.eval.op(Sh.Bin.lt{}, G.Changed(), Ma.And(G.V(G.Late.var()), G.K(1)), n, us, m, 1, 0, 0, Sc.eval.op(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), n, us, m, 1, 0, 1, Le.knows(ks, ws, G.Taken(), 1, r, {==}, {==}), Le.knows(ks, ws, G.Fail(), 0, r, {==}, hf), {==}),
            Sc.eval.op(Sh.Bin.and{}, G.V(G.Late.var()), G.K(1), n, us, m, 0, 1, 0, Le.knows(ks, ws, G.Late.var(), 0, r, {==}, {==}), {==}, {==}), {==}), {==}), {==}))

# From the mark
# -------------

# y: after the mark. d: what PD has; o: whether the lane has to do with forks; p: where the instruction is
def Ready(+ys: Vs(), +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +q: U32, +k: U32, +p: U32) -> Data:
  Gc.And(Gc.And(S.Vars.has(ys, Ma.Code(), J.Goto()), Gc.And(S.Vars.has(ys, Ma.XL(), xl), Gc.And(S.Vars.has(ys, Ma.XHi(), xh), Gc.And(S.Vars.has(ys, Ma.YL(), yl), Gc.And(S.Vars.has(ys, Ma.YHi(), yh), S.Vars.has(ys, Ma.PD(), d)))))),
    Gc.And(Gc.And(S.Vars.has(ys, G.Late.var(), q), Gc.And(S.Vars.has(ys, Ma.Left(), k), S.Vars.has(ys, Ma.Pc(), p))), Gc.And(S.Vars.has(ys, Ma.Sp(), 1), Gc.And(S.Vars.has(ys, G.Join(), 0), Gc.And(S.Vars.has(ys, G.Fail(), 0), S.Vars.has(ys, G.Watch(), w))))))

def pc.of(+ys: Vs(), +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +q: U32, +k: U32, +p: U32, h: Ready(ys, xl, xh, yl, yh, d, w, q, k, p)) -> S.Vars.has(ys, Ma.Pc(), p):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{_, hp}}, _}}:
      hp

def late.of(+ys: Vs(), +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +q: U32, +k: U32, +p: U32, h: Ready(ys, xl, xh, yl, yh, d, w, q, k, p)) -> S.Vars.has(ys, G.Late.var(), q):
  match h:
    case Tuple{_, Tuple{Tuple{hq, _}, _}}:
      hq

def Zs(+ys: Vs()) -> Vs():
  Lj.Start(ys)

# the variables with the keys
def Ws(+ys: Vs(), +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32) -> Vs():
  Le.Puts(Be.Us4(Zs(ys), J.Goto(), xl, xh, yl, yh, d, q, k), Zs(ys))

def Long(+ys: Vs()) -> Data:
  {List.length(&2, U32, ys) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}

def zs.long(+ys: Vs(), +l: Long(ys)) -> Long(Zs(ys)):
  Jo.long.sets(ys, Zs(ys), Jo.Begun(), l, Jo.start(ys))

def kept(+ys: Vs(), +i: U32, +x: U32, +l: Long(ys), +f: {Bt.Numbers.has(Jo.Begun(), i) == False{} : Bool}, +h: S.Vars.has(ys, i, x)) -> S.Vars.has(Zs(ys), i, x):
  T.sets.stay(ys, Zs(ys), Jo.Begun(), i, x, T.room(ys, l), f, Jo.start(ys), h)

def keyed(+ys: Vs(), +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +q: U32, +k: U32, +p: U32, +l: Long(ys), h: Ready(ys, xl, xh, yl, yh, d, w, q, k, p)) -> Keyed(Ws(ys, xl, xh, yl, yh, d, q, k), xl, xh, yl, yh, w, q, k, T.D(Zs(ys), G.On())):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+hj, Tuple{+hf, +hw}}}}}:
      +vs = {Zs(ys) : Vs()}
      +us = {Be.Us4(vs, J.Goto(), xl, xh, yl, yh, d, q, k) : Le.Sets()}
      +r = {T.room(vs, zs.long(ys, l)) : Le.Room(vs)}
      ((Le.knows(us, vs, Ma.Code(), J.Goto(), r, {==}, {==}), (Le.knows(us, vs, Ma.XL(), xl, r, {==}, {==}), (Le.knows(us, vs, Ma.XHi(), xh, r, {==}, {==}), (Le.knows(us, vs, G.KL(), yl, r, {==}, {==}), (Le.knows(us, vs, G.KH(), yh, r, {==}, {==}), Le.knows(us, vs, G.Watch(), w, r, {==}, kept(ys, G.Watch(), w, l, {==}, hw))))))),
        (Le.knows(us, vs, G.On(), T.D(vs, G.On()), r, {==}, {==}), ((Le.knows(us, vs, G.Late.var(), q, r, {==}, {==}), Le.knows(us, vs, Ma.Left(), k, r, {==}, {==})), (Le.knows(us, vs, G.Join(), 0, r, {==}, kept(ys, G.Join(), 0, l, {==}, hj)),
          (Le.knows(us, vs, G.Goes(), 1, r, {==}, {==}), (Le.knows(us, vs, G.Taken(), 0, r, {==}, Jo.taken(ys, T.room(ys, l))), Le.knows(us, vs, G.Fail(), 0, r, {==}, kept(ys, G.Fail(), 0, l, {==}, hf))))))))

# the run of Before is that of its first test on, with the keys
def begin(+n: U32, +ys: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +q: U32, +k: U32, +p: U32, +l: Long(ys), h: Ready(ys, xl, xh, yl, yh, d, w, q, k, p)) -> {Go(L.Before.code(), n, ys, m) == Go(Lb.Fifth(), n, Ws(ys, xl, xh, yl, yh, d, q, k), m) : End()}:
  match h:
    case Tuple{Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, +h6}}}}}, Tuple{Tuple{+h7, Tuple{+h8, _}}, Tuple{+hs, _}}}:
      +vs = {Zs(ys) : Vs()}
      +r = {T.room(vs, zs.long(ys, l)) : Le.Room(vs)}
      +u0 = {Be.Us0(vs, J.Goto(), xl, xh, yl, yh, d, q, k) : Le.Sets()}
      +ws = {Ws(ys, xl, xh, yl, yh, d, q, k) : Vs()}
      +self = {Le.selfs(u0, vs, (kept(ys, Ma.Code(), J.Goto(), l, {==}, h1), (kept(ys, Ma.XL(), xl, l, {==}, h2), (kept(ys, Ma.XHi(), xh, l, {==}, h3), (kept(ys, Ma.YL(), yl, l, {==}, h4), (kept(ys, Ma.YHi(), yh, l, {==}, h5), (kept(ys, Ma.PD(), d, l, {==}, h6), (T.held(vs, G.On(), r, {==}), (kept(ys, G.Late.var(), q, l, {==}, h7), (kept(ys, Ma.Left(), k, l, {==}, h8), Unit{})))))))))) : {Le.Puts(u0, vs) == vs : Vs()}}
      Equal.trans(End(), Go(L.Before.code(), n, ys, m), Go(G.Before(), n, vs, m), Go(Lb.Fifth(), n, ws, m), yes(G.Safe(), G.Before(), Ma.End(), n, vs, m, 1, Sc.eval.op(Sh.Bin.eq{}, G.V(Ma.Sp()), G.K(1), n, vs, m, 1, 1, 1, kept(ys, Ma.Sp(), 1, l, {==}, hs), {==}, {==}), {==}),
        (%self : {Go(G.Before(), n, _, m) == Go(Lb.Fifth(), n, ws, m) : End()}; Lb.lead(n, vs, m, J.Goto(), xl, xh, yl, yh, d, q, k, r)))

def ahead(+n: U32, +ys: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +q: U32, +k: U32, +p: U32, +l: Long(ys), +h: Ready(ys, xl, xh, yl, yh, d, w, q, k, p), +f: Cd.Facts(m, xl, xh, yl, yh, w)) -> {Go(L.Before.code(), n, ys, m) == Go(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), n, Ws(ys, xl, xh, yl, yh, d, q, k), m) : End()}:
  +ws = {Ws(ys, xl, xh, yl, yh, d, q, k) : Vs()}
  Equal.trans(End(), Go(L.Before.code(), n, ys, m), Go(Lb.Fifth(), n, ws, m), Go(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), n, ws, m), begin(n, ys, m, xl, xh, yl, yh, d, w, q, k, p, l, h), up(n, ws, m, xl, xh, yl, yh, w, q, k, T.D(Zs(ys), G.On()), keyed(ys, xl, xh, yl, yh, d, w, q, k, p, l, h), f))

# What the kind says against it
# -----------------------------

def is.val(+e: Sh.Exp, +n: U32, +x: Me.St, +a: U32, +b: Bool, +l: Tl.Long(x), +h: {Me.Exp.eval(Ma.Lane.exp(~(u => i => G.Group.index(u, i)), e), n, C.St.vs(x), C.St.bs(x)) == Some{a} : Maybe<&2, U32>}, +e1: {U32.is_ne(a, 0) == b : Bool}) -> {L.Is(e, n, x) == b : Bool}:
  Equal.trans(Bool, L.Is(e, n, x), U32.is_ne(a, 0), b, Equal.cong(U32, Bool, z => U32.is_ne(z, 0), L.Ask(e, n, x), a, Tl.ask.is(e, n, x, a, l, h)), e1)

def at.stage(+n: U32, +z: Me.St, +l: Tl.Long(z), +h: L.Var(z, G.Stage(), 12)) -> {Kd.Learns(n, z) == True{} : Bool}:
  is.val(Ma.Eq(G.V(G.Stage()), G.K(12)), n, z, 1, True{}, l, Tl.eq.val(G.V(G.Stage()), 12, n, z, 12, h), {==})

def late.yes(+n: U32, +x: Me.St, +z: Me.St, +lx: Tl.Long(x), +lz: Tl.Long(z), +hx: L.Var(x, G.Late.var(), 1), +hz: L.Var(z, G.Late.var(), 0)) -> {Kd.Late(n, x, z) == True{} : Bool}:
  %Equal.sym(Bool, L.Is(G.V(G.Late.var()), n, x), True{}, is.val(G.V(G.Late.var()), n, x, 1, True{}, lx, hx, {==})) : {(_ && Bool.not(L.Is(G.V(G.Late.var()), n, z))) == True{} : Bool}
  %Equal.sym(Bool, L.Is(G.V(G.Late.var()), n, z), False{}, is.val(G.V(G.Late.var()), n, z, 0, False{}, lz, hz, {==})) : {(True{} && Bool.not(_)) == True{} : Bool}
  {==}

def clash(-A: Data, +b: Bool, +y: {b == True{} : Bool}, +n: {b == False{} : Bool}) -> A:
  K.ft(A, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, y), n))

# only 0
def only.if(b: Bool, +x: U32, +e: {U32.is_eq(x, 0) == b : Bool}, h: P.Yes(Bool.or(b, False{}))) -> {x == 0 : U32}:
  match b:
    case True{}:
      Q.eq.of(x, 0, e)
    case False{}:
      K.ff({x == 0 : U32}, h)

def only(m: Maybe<&2, U32>, h: P.Yes(P.Among([0], m))) -> {m == Some{0} : Maybe<&2, U32>}:
  match m h:
    case None{} h:
      K.ff({None{} == Some{0} : Maybe<&2, U32>}, h)
    case Some{+x} h:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, x, 0, only.if(U32.is_eq(x, 0), x, {==}, h))

# Late begins with 0 in Late.var, and never puts anything else there
def Next(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.set{_, _, d}:
      d
    case _:
      Ma.End()

def after(+n: U32, +ws: Vs(), +m: Mm.Buffers, +z: Me.St, +r: Le.Room(ws), h: {Go(G.Late(), n, ws, m) == Some{z} : End()}) -> L.Var(z, G.Late.var(), 0):
  only(Me.At(U32, C.St.vs(z), G.Late.var(), 0), P.stays(G.Group.slice(Next(G.Late())), n, 0, 0, G.Late.var(), [0], Me.With(U32, ws, G.Late.var(), 0, 0), m, z, h, {==},
    (%Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, ws, G.Late.var(), 0, 0), G.Late.var(), 0), Some{0}, Le.with.same(ws, G.Late.var(), 0, 0, Le.there(ws, G.Late.var(), r, {==}))) : P.Yes(P.Among([0], _)); {==})))

# Both facts
# ----------

def Free(+q: U32, +k: U32) -> Data:
  Gc.And({J.Jump.learns(q, k) == False{} : Bool}, {U32.and(q, 1) == 0 : U32})

# when Before ends in z
def ends.in(+n: U32, +y: Me.St, +z: Me.St, h: {L.Does(L.Before.code(), n, y) == Some{z} : End()}) -> {Kd.Before(n, y) == z : Me.St}:
  Equal.cong(End(), Me.St, a => L.From(a, y), L.Does(L.Before.code(), n, y), Some{z}, h)

def ws.long(+ys: Vs(), +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32, +l: Long(ys)) -> Long(Ws(ys, xl, xh, yl, yh, d, q, k)):
  Equal.trans(Nat, List.length(&2, U32, Ws(ys, xl, xh, yl, yh, d, q, k)), List.length(&2, U32, Zs(ys)), Nat.add(U32.to_nat(G.Vars()), 2n), T.puts.len(Be.Us4(Zs(ys), J.Goto(), xl, xh, yl, yh, d, q, k), Zs(ys)), zs.long(ys, l))

# a turn is left, and the lane has to look
def looked(+n: U32, +ys: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +k: U32, +p: U32, +l: Long(ys), +h: Ready(ys, xl, xh, yl, yh, d, w, 2, k, p), +f: Cd.Facts(m, xl, xh, yl, yh, w), +more: {U32.is_ne(k, 0) == True{} : Bool}) -> {Kd.Learns(n, Kd.Before(n, Me.St{ys, m})) == True{} : Bool}:
  +ws = {Ws(ys, xl, xh, yl, yh, d, 2, k) : Vs()}
  +lw = {ws.long(ys, xl, xh, yl, yh, d, 2, k, l) : Long(ws)}
  +r = {T.room(ws, lw) : Le.Room(ws)}
  +z = {Me.St{Le.Puts(Looked(yl, yh, p), ws), m} : Me.St}
  +lz = {Equal.trans(Nat, List.length(&2, U32, Le.Puts(Looked(yl, yh, p), ws)), List.length(&2, U32, ws), Nat.add(U32.to_nat(G.Vars()), 2n), T.puts.len(Looked(yl, yh, p), ws), lw) : Tl.Long(z)}
  +hp = {Le.knows(Be.Us4(Zs(ys), J.Goto(), xl, xh, yl, yh, d, 2, k), Zs(ys), Ma.Pc(), p, T.room(Zs(ys), zs.long(ys, l)), {==}, kept(ys, Ma.Pc(), p, l, {==}, pc.of(ys, xl, xh, yl, yh, d, w, 2, k, p, h))) : S.Vars.has(ws, Ma.Pc(), p)}
  %Equal.sym(Me.St, Kd.Before(n, Me.St{ys, m}), z, ends.in(n, Me.St{ys, m}, z, Equal.trans(End(), Go(L.Before.code(), n, ys, m), Go(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), n, ws, m), Some{z}, ahead(n, ys, m, xl, xh, yl, yh, d, w, 2, k, p, l, h, f),
    two(n, ws, m, xl, xh, yl, yh, w, k, T.D(Zs(ys), G.On()), p, r, hp, more, keyed(ys, xl, xh, yl, yh, d, w, 2, k, p, l, h), f)))) : {Kd.Learns(n, _) == True{} : Bool}
  at.stage(n, z, lz, Le.knows(Looked(yl, yh, p), ws, G.Stage(), 12, r, {==}, {==}))

# a late value may be there, and Late comes to its end z
def took(+n: U32, +ys: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +k: U32, +p: U32, +z: Me.St, +l: Long(ys), +h: Ready(ys, xl, xh, yl, yh, d, w, 1, k, p), +f: Cd.Facts(m, xl, xh, yl, yh, w), +e: {Go(G.Late(), n, Ws(ys, xl, xh, yl, yh, d, 1, k), m) == Some{z} : End()}) ->
  {Kd.Late(n, Kd.Keys(n, Me.St{ys, m}), Kd.Before(n, Me.St{ys, m})) == True{} : Bool}:
  +y = {Me.St{ys, m} : Me.St}
  +ws = {Ws(ys, xl, xh, yl, yh, d, 1, k) : Vs()}
  +r = {T.room(ws, ws.long(ys, xl, xh, yl, yh, d, 1, k, l)) : Le.Room(ws)}
  +eb = {ends.in(n, y, z, Equal.trans(End(), Go(L.Before.code(), n, ys, m), Go(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), n, ws, m), Some{z}, ahead(n, ys, m, xl, xh, yl, yh, d, w, 1, k, p, l, h, f),
    Equal.trans(End(), Go(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), n, ws, m), Go(G.Late(), n, ws, m), Some{z}, one(n, ws, m, xl, xh, yl, yh, w, k, T.D(Zs(ys), G.On()), keyed(ys, xl, xh, yl, yh, d, w, 1, k, p, l, h), f), e))) : {Kd.Before(n, y) == z : Me.St}}
  late.yes(n, Kd.Keys(n, y), Kd.Before(n, y), Vd.len.keys(n, y, l), Tl.len(L.Before.code(), n, y, l),
    Equal.trans(Maybe<&2, U32>, Me.At(U32, C.St.vs(Kd.Keys(n, y)), G.Late.var(), 0), Me.At(U32, ys, G.Late.var(), 0), Some{1}, Tl.keeps(L.Keys.code(), n, y, G.Late.var(), {==}), late.of(ys, xl, xh, yl, yh, d, w, 1, k, p, h)),
    (%Equal.sym(Me.St, Kd.Before(n, y), z, eb) : L.Var(_, G.Late.var(), 0); after(n, ws, m, z, r, e)))

def free.two(b: Bool, +n: U32, +ys: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +k: U32, +p: U32, +l: Long(ys), +h: Ready(ys, xl, xh, yl, yh, d, w, 2, k, p), +f: Cd.Facts(m, xl, xh, yl, yh, w), +e: {U32.is_ne(k, 0) == b : Bool}, +a: {Kd.Learns(n, Kd.Before(n, Me.St{ys, m})) == False{} : Bool}) -> Free(2, k):
  match b:
    case True{}:
      clash(Free(2, k), Kd.Learns(n, Kd.Before(n, Me.St{ys, m})), looked(n, ys, m, xl, xh, yl, yh, d, w, k, p, l, h, f, e), a)
    case False{}:
      (e, {==})

# q is 0, 1 or 2
def Some.late(+q: U32) -> Data:
  Gc.Alt({q == 0 : U32}, Gc.Alt({q == 1 : U32}, {q == 2 : U32}))

# Late comes to its end, when there is something to look for
def Comes(+n: U32, +ys: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32) -> Type:
  {q == 1 : U32} -> Hp.Ex(Me.St, z => {Go(G.Late(), n, Ws(ys, xl, xh, yl, yh, d, q, k), m) == Some{z} : End()})

def free.one(+n: U32, +ys: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +k: U32, +p: U32, +l: Long(ys), +h: Ready(ys, xl, xh, yl, yh, d, w, 1, k, p), +f: Cd.Facts(m, xl, xh, yl, yh, w), e: Hp.Ex(Me.St, z => {Go(G.Late(), n, Ws(ys, xl, xh, yl, yh, d, 1, k), m) == Some{z} : End()}), +b: {Kd.Late(n, Kd.Keys(n, Me.St{ys, m}), Kd.Before(n, Me.St{ys, m})) == False{} : Bool}) -> Free(1, k):
  match e:
    case Tuple{+z, +e1}:
      clash(Free(1, k), Kd.Late(n, Kd.Keys(n, Me.St{ys, m}), Kd.Before(n, Me.St{ys, m})), took(n, ys, m, xl, xh, yl, yh, d, w, k, p, z, l, h, f, e1), b)

# LEMMA
def free(+n: U32, +ys: Vs(), +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +w: U32, +q: U32, +k: U32, +p: U32, +l: Long(ys), +h: Ready(ys, xl, xh, yl, yh, d, w, q, k, p), +f: Cd.Facts(m, xl, xh, yl, yh, w), c: Comes(n, ys, m, xl, xh, yl, yh, d, q, k), s: Some.late(q), +a: {Kd.Learns(n, Kd.Before(n, Me.St{ys, m})) == False{} : Bool}, +b: {Kd.Late(n, Kd.Keys(n, Me.St{ys, m}), Kd.Before(n, Me.St{ys, m})) == False{} : Bool}) -> Free(q, k):
  match s:
    case Inl{+e}:
      %Equal.sym(U32, q, 0, e) : Free(_, k)
      ({==}, {==})
    case Inr{Inl{+e}}:
      %Equal.sym(U32, q, 1, e) : Free(_, k)
      free.one(n, ys, m, xl, xh, yl, yh, d, w, k, p, l, (%e : Ready(ys, xl, xh, yl, yh, d, w, _, k, p); h), f, (%e : Hp.Ex(Me.St, z => {Go(G.Late(), n, Ws(ys, xl, xh, yl, yh, d, _, k), m) == Some{z} : End()}); c(e)), b)
    case Inr{Inr{+e}}:
      %Equal.sym(U32, q, 2, e) : Free(_, k)
      free.two(U32.is_ne(k, 0), n, ys, m, xl, xh, yl, yh, d, w, k, p, l, (%e : Ready(ys, xl, xh, yl, yh, d, w, _, k, p); h), f, {==}, a)

# In the turn
# -----------

def Op() -> Ma.Op:
  Ma.Op.goto_one{}

# after the mark
def Mark(+n: U32, +x: Me.St) -> Me.St:
  Kd.Op(Op(), n, Kd.Fetched(n, x))

def quiet.of(e: End(), +x: Me.St, h: @+ws: Vs() -> @+cs: Mm.Buffers -> {e == Some{Me.St{ws, cs}} : End()} -> {cs == C.St.bs(x) : Mm.Buffers}) -> {C.St.bs(L.From(e, x)) == C.St.bs(x) : Mm.Buffers}:
  match e:
    case None{}:
      {==}
    case Some{Me.St{+ws, +cs}}:
      h(ws)(cs)({==})

# code that writes nothing
def quiet(+c: Sh.Code, +n: U32, +x: Me.St, +w: {Sa.Quiet(c) == True{} : Bool}) -> {C.St.bs(L.From(L.Does(c, n, x), x)) == C.St.bs(x) : Mm.Buffers}:
  quiet.of(L.Does(c, n, x), x, Sa.quiet(c, w)(n)(C.St.vs(x))(C.St.bs(x)))

# an operation that leaves Goes set did nothing else than to set it
# ------------------------------------------------------------------

def goes.val(+n: U32, +x: Me.St, +a: U32, +l: Tl.Long(x), +h: L.Var(x, G.Goes(), a)) -> {L.Is(G.V(G.Goes()), n, x) == U32.is_ne(a, 0) : Bool}:
  is.val(G.V(G.Goes()), n, x, a, U32.is_ne(a, 0), l, h, {==})

# z: the buffers are bs, and the variable i is as in us
def Left(+i: U32, +us: Vs(), +bs: Mm.Buffers, +z: Me.St) -> Data:
  Gc.And({C.St.bs(z) == bs : Mm.Buffers}, {Me.At(U32, C.St.vs(z), i, 0) == Me.At(U32, us, i, 0) : Maybe<&2, U32>})

def ends.to(+c: Sh.Code, +n: U32, +x: Me.St, +z: Me.St, h: {L.Does(c, n, x) == Some{z} : End()}) -> {L.From(L.Does(c, n, x), x) == z : Me.St}:
  Equal.cong(End(), Me.St, a => L.From(a, x), L.Does(c, n, x), Some{z}, h)

def Last(+o: Ma.Op) -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Goes()), G.K(0)), Ma.Op.code(o))

def asked(+n: U32, +us: Vs(), +cs: Mm.Buffers, +l: Long(us)) -> Said(Ma.Eq(G.V(G.Goes()), G.K(0)), n, us, cs, Me.Bit(U32.is_eq(T.D(us, G.Goes()), 0))):
  Sc.eval.op(Sh.Bin.eq{}, G.V(G.Goes()), G.K(0), n, us, cs, T.D(us, G.Goes()), 0, Me.Bit(U32.is_eq(T.D(us, G.Goes()), 0)), T.held(us, G.Goes(), T.room(us, l), {==}), {==}, {==})

# the operation runs in the turn itself: then Goes is 0
def last.yes(+o: Ma.Op, +n: U32, +us: Vs(), +cs: Mm.Buffers, +z: Me.St, +l: Long(us), +w: {Nm.Never(Ma.Op.code(o), G.Goes()) == True{} : Bool}, +e: {U32.is_eq(T.D(us, G.Goes()), 0) == True{} : Bool}, +run: {Go(Last(o), n, us, cs) == Some{z} : End()}) -> L.Var(z, G.Goes(), 0):
  +a = {T.D(us, G.Goes()) : U32}
  +x = {Me.St{us, cs} : Me.St}
  +r = {Equal.trans(End(), Go(Ma.Op.code(o), n, us, cs), Go(Last(o), n, us, cs), Some{z}, Equal.sym(End(), Go(Last(o), n, us, cs), Go(Ma.Op.code(o), n, us, cs), yes(Ma.Eq(G.V(G.Goes()), G.K(0)), Ma.Op.code(o), Ma.End(), n, us, cs, Me.Bit(U32.is_eq(a, 0)), asked(n, us, cs, l), Wo.bit.yes(U32.is_eq(a, 0), e))), run) : {Go(Ma.Op.code(o), n, us, cs) == Some{z} : End()}}
  +k = {(%ends.to(Ma.Op.code(o), n, x, z, r) : {Me.At(U32, C.St.vs(_), G.Goes(), 0) == Me.At(U32, us, G.Goes(), 0) : Maybe<&2, U32>}; Tl.keeps(Ma.Op.code(o), n, x, G.Goes(), w)) : {Me.At(U32, C.St.vs(z), G.Goes(), 0) == Me.At(U32, us, G.Goes(), 0) : Maybe<&2, U32>}}
  %Q.eq.of(a, 0, e) : L.Var(z, G.Goes(), _)
  Equal.trans(Maybe<&2, U32>, Me.At(U32, C.St.vs(z), G.Goes(), 0), Me.At(U32, us, G.Goes(), 0), Some{a}, k, T.held(us, G.Goes(), T.room(us, l), {==}))

def last.no(+i: U32, +o: Ma.Op, +n: U32, +us: Vs(), +cs: Mm.Buffers, +z: Me.St, +l: Long(us), +e: {U32.is_eq(T.D(us, G.Goes()), 0) == False{} : Bool}, +run: {Go(Last(o), n, us, cs) == Some{z} : End()}) -> Left(i, us, cs, z):
  +x = {Me.St{us, cs} : Me.St}
  +q = {K.some.inj(Me.St, x, z, Equal.trans(End(), Some{x}, Go(Last(o), n, us, cs), Some{z}, Equal.sym(End(), Go(Last(o), n, us, cs), Some{x}, no(Ma.Eq(G.V(G.Goes()), G.K(0)), Ma.Op.code(o), Ma.End(), n, us, cs, Me.Bit(U32.is_eq(T.D(us, G.Goes()), 0)), asked(n, us, cs, l), Wo.bit.no(U32.is_eq(T.D(us, G.Goes()), 0), e))), run)) : {x == z : Me.St}}
  %q : Left(i, us, cs, _)
  ({==}, {==})

# us: with the mark
def last.if(b: Bool, +i: U32, +o: Ma.Op, +n: U32, +us: Vs(), +cs: Mm.Buffers, +z: Me.St, +l: Long(us), +w: {Nm.Never(Ma.Op.code(o), G.Goes()) == True{} : Bool}, +e: {U32.is_eq(T.D(us, G.Goes()), 0) == b : Bool}, +run: {Go(Last(o), n, us, cs) == Some{z} : End()}, +go: {L.Is(G.V(G.Goes()), n, z) == True{} : Bool}, +lz: Tl.Long(z)) -> Left(i, us, cs, z):
  match b:
    case True{}:
      clash(Left(i, us, cs, z), L.Is(G.V(G.Goes()), n, z), go, goes.val(n, z, 0, lz, last.yes(o, n, us, cs, z, l, w, e, run)))
    case False{}:
      last.no(i, o, n, us, cs, z, l, e, run)

def Fork(+l: Sh.Exp, +h: Sh.Exp) -> Sh.Code:
  G.When(Ma.And(G.IsFrame(h), Ma.Eq(G.V(G.Goes()), G.K(0))), Ma.Let(G.Goes(), Ma.And(G.Flags(l), G.K(1)), Ma.End()))

def longs(+c: Sh.Code, +n: U32, +x: Me.St, +z: Me.St, +l: Tl.Long(x), h: {L.Does(c, n, x) == Some{z} : End()}) -> Tl.Long(z):
  %ends.to(c, n, x, z, h) : Tl.Long(_)
  Tl.len(c, n, x, l)

def left.then(+i: U32, +xs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +z: Me.St, +a: {Me.At(U32, ws, i, 0) == Me.At(U32, xs, i, 0) : Maybe<&2, U32>}, +b: {cs == bs : Mm.Buffers}, h: Left(i, ws, cs, z)) -> Left(i, xs, bs, z):
  match h:
    case Tuple{p, q}:
      (Equal.trans(Mm.Buffers, C.St.bs(z), cs, bs, p, b), Equal.trans(Maybe<&2, U32>, Me.At(U32, C.St.vs(z), i, 0), Me.At(U32, ws, i, 0), Me.At(U32, xs, i, 0), q, a))

def marked.end(+i: U32, +o: Ma.Op, +l: Sh.Exp, +h: Sh.Exp, +n: U32, +us: Vs(), +bs: Mm.Buffers, +z: Me.St, +lg: Long(us), +w: {Nm.Never(Ma.Op.code(o), G.Goes()) == True{} : Bool}, +wi: {Nm.Never(Fork(l, h), i) == True{} : Bool}, +go: {L.Is(G.V(G.Goes()), n, z) == True{} : Bool}, +lz: Tl.Long(z), +ws: Vs(), +cs: Mm.Buffers, +p: {Go(Fork(l, h), n, us, bs) == Some{Me.St{ws, cs}} : End()}, +q: {Go(Last(o), n, ws, cs) == Some{z} : End()}) -> Left(i, us, bs, z):
  +x = {Me.St{us, bs} : Me.St}
  left.then(i, us, bs, ws, cs, z, (%ends.to(Fork(l, h), n, x, Me.St{ws, cs}, p) : {Me.At(U32, C.St.vs(_), i, 0) == Me.At(U32, us, i, 0) : Maybe<&2, U32>}; Tl.keeps(Fork(l, h), n, x, i, wi)), Sa.quiet(Fork(l, h), {==})(n)(us)(bs)(ws)(cs)(p),
    last.if(U32.is_eq(T.D(ws, G.Goes()), 0), i, o, n, ws, cs, z, longs(Fork(l, h), n, x, Me.St{ws, cs}, lg, p), w, {==}, q, go, lz))

def marked.go(+i: U32, +o: Ma.Op, +l: Sh.Exp, +h: Sh.Exp, +n: U32, +us: Vs(), +bs: Mm.Buffers, +z: Me.St, +lg: Long(us), +w: {Nm.Never(Ma.Op.code(o), G.Goes()) == True{} : Bool}, +wi: {Nm.Never(Fork(l, h), i) == True{} : Bool}, +run: {Go(G.Seq(Fork(l, h), Last(o)), n, us, bs) == Some{z} : End()}, +go: {L.Is(G.V(G.Goes()), n, z) == True{} : Bool}, +lz: Tl.Long(z)) -> Left(i, us, bs, z):
  Lb.seq(Left(i, us, bs, z), G.Group.slice(Fork(l, h)), G.Group.slice(Last(o)), n, us, bs, z, run, +ws => +cs => +p => +q => marked.end(i, o, l, h, n, us, bs, z, lg, w, wi, go, lz, ws, cs, p, q))

def marked.some(+i: U32, +o: Ma.Op, +l: Sh.Exp, +h: Sh.Exp, +n: U32, +xs: Vs(), +bs: Mm.Buffers, +z: Me.St, +x: U32, +ne: {U32.is_eq(G.Goes(), i) == False{} : Bool}, g: Left(i, Me.With(U32, xs, G.Goes(), 0, x), bs, z)) -> Left(i, xs, bs, z):
  left.then(i, xs, bs, Me.With(U32, xs, G.Goes(), 0, x), bs, z, Le.with.other(xs, G.Goes(), i, 0, x, ne), {==}, g)

# LEMMA. m: the mark
def marked(m: Maybe<&2, U32>, +i: U32, +o: Ma.Op, +l: Sh.Exp, +h: Sh.Exp, +n: U32, +xs: Vs(), +bs: Mm.Buffers, +z: Me.St, +lg: Long(xs), +w: {Nm.Never(Ma.Op.code(o), G.Goes()) == True{} : Bool}, +wi: {Nm.Never(Fork(l, h), i) == True{} : Bool}, +ne: {U32.is_eq(G.Goes(), i) == False{} : Bool}, run: {Maybe.bind(&2, U32, Me.St, m, x => Go(G.Seq(Fork(l, h), Last(o)), n, Me.With(U32, xs, G.Goes(), 0, x), bs)) == Some{z} : End()}, +go: {L.Is(G.V(G.Goes()), n, z) == True{} : Bool}, +lz: Tl.Long(z)) -> Left(i, xs, bs, z):
  match m:
    case None{}:
      K.none.some(Me.St, (Left(i, xs, bs, z)), z, run)
    case Some{+x}:
      marked.some(i, o, l, h, n, xs, bs, z, x, ne, marked.go(i, o, l, h, n, Me.With(U32, xs, G.Goes(), 0, x), bs, z, Equal.trans(Nat, List.length(&2, U32, Me.With(U32, xs, G.Goes(), 0, x)), List.length(&2, U32, xs), Nat.add(U32.to_nat(G.Vars()), 2n), T.puts.len([Le.Known{G.Goes(), x}], xs), lg), w, wi, run, go, lz))

def To.also() -> Sh.Exp:
  Ma.Join(Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes()))))

def Asks(+also: Sh.Exp) -> Sh.Exp:
  Ma.Join(also, Ma.Join(G.V(G.Join()), Ma.Join(G.V(G.Late.var()), Ma.Join(G.Due(), G.Soon()))))

def op.left(e: End(), +i: U32, +n: U32, +x: Me.St, +l: Tl.Long(x), +wi: {Nm.Never(Fork(Ma.Y(), Ma.YH()), i) == True{} : Bool}, +ne: {U32.is_eq(G.Goes(), i) == False{} : Bool}, +q: {L.Does(G.Group.op(Op()), n, x) == e : End()}, go: {L.Is(G.V(G.Goes()), n, L.From(e, x)) == True{} : Bool}) -> Left(i, C.St.vs(x), C.St.bs(x), L.From(e, x)):
  match e:
    case None{}:
      ({==}, {==})
    case Some{+z}:
      marked(Vd.On(Asks(To.also()), n, x), i, Op(), Ma.Y(), Ma.YH(), n, C.St.vs(x), C.St.bs(x), z, l, {==}, wi, ne, q, go, longs(G.Group.op(Op()), n, x, z, l, q))

# LEMMA. the lane goes on by Jumps, so up to the mark it wrote nothing, and a variable that neither the head nor the mark sets stays
def mark.left(+i: U32, +n: U32, +x: Me.St, +l: Tl.Long(x), +wi: {Nm.Never(Fork(Ma.Y(), Ma.YH()), i) == True{} : Bool}, +w2: {Nm.Never(L.Fetch.code(), i) == True{} : Bool}, +ne: {U32.is_eq(G.Goes(), i) == False{} : Bool}, +go: {L.Is(G.V(G.Goes()), n, Mark(n, x)) == True{} : Bool}) -> Left(i, C.St.vs(x), C.St.bs(x), Mark(n, x)):
  +z = Kd.Fetched(n, x)
  left.then(i, C.St.vs(x), C.St.bs(x), C.St.vs(z), C.St.bs(z), Mark(n, x), Tl.keeps(L.Fetch.code(), n, x, i, w2), quiet(L.Fetch.code(), n, x, {==}), op.left(L.Does(G.Group.op(Op()), n, z), i, n, z, Tl.len(L.Fetch.code(), n, x, l), wi, ne, {==}, go))

def mark.bufs(+n: U32, +x: Me.St, +l: Tl.Long(x), +go: {L.Is(G.V(G.Goes()), n, Mark(n, x)) == True{} : Bool}) -> {C.St.bs(Mark(n, x)) == C.St.bs(x) : Mm.Buffers}:
  K.p2.fst({C.St.bs(Mark(n, x)) == C.St.bs(x) : Mm.Buffers}, {Me.At(U32, C.St.vs(Mark(n, x)), Ma.Fp(), 0) == Me.At(U32, C.St.vs(x), Ma.Fp(), 0) : Maybe<&2, U32>}, mark.left(Ma.Fp(), n, x, l, {==}, {==}, {==}, go))

def mark.at(+n: U32, +x: Me.St, +l: Tl.Long(x), +go: {L.Is(G.V(G.Goes()), n, Mark(n, x)) == True{} : Bool}, +i: U32, +wi: {Nm.Never(Fork(Ma.Y(), Ma.YH()), i) == True{} : Bool}, +w2: {Nm.Never(L.Fetch.code(), i) == True{} : Bool}, +ne: {U32.is_eq(G.Goes(), i) == False{} : Bool}) -> {Me.At(U32, C.St.vs(Mark(n, x)), i, 0) == Me.At(U32, C.St.vs(x), i, 0) : Maybe<&2, U32>}:
  K.p2.snd({C.St.bs(Mark(n, x)) == C.St.bs(x) : Mm.Buffers}, {Me.At(U32, C.St.vs(Mark(n, x)), i, 0) == Me.At(U32, C.St.vs(x), i, 0) : Maybe<&2, U32>}, mark.left(i, n, x, l, wi, w2, ne, go))

def mark.long(+n: U32, +x: Me.St, +l: Tl.Long(x)) -> Tl.Long(Mark(n, x)):
  Vd.len.op(Op(), n, Kd.Fetched(n, x), Tl.len(L.Fetch.code(), n, x, l))

# the keys set nothing that Late reads
def same.at(+ys: Vs(), +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32, +l: Long(ys), +i: U32, +x: Me.St, +ok: Le.Yes(Le.Ok(i)), +f: {Bt.Numbers.has(Jo.Begun(), i) == False{} : Bool}, +g: {Le.Look(Be.Us4(Zs(ys), J.Goto(), xl, xh, yl, yh, d, q, k), Zs(ys), i) == Me.At(U32, Zs(ys), i, 0) : Maybe<&2, U32>},
  +e: {Me.At(U32, ys, i, 0) == Me.At(U32, C.St.vs(x), i, 0) : Maybe<&2, U32>}) -> {Me.At(U32, Ws(ys, xl, xh, yl, yh, d, q, k), i, 0) == Me.At(U32, C.St.vs(x), i, 0) : Maybe<&2, U32>}:
  +a = T.D(ys, i)
  +h = {T.held(ys, i, T.room(ys, l), ok) : S.Vars.has(ys, i, a)}
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Ws(ys, xl, xh, yl, yh, d, q, k), i, 0), Some{a}, Me.At(U32, C.St.vs(x), i, 0),
    Le.knows(Be.Us4(Zs(ys), J.Goto(), xl, xh, yl, yh, d, q, k), Zs(ys), i, a, T.room(Zs(ys), zs.long(ys, l)), {==}, Equal.trans(Maybe<&2, U32>, Le.Look(Be.Us4(Zs(ys), J.Goto(), xl, xh, yl, yh, d, q, k), Zs(ys), i), Me.At(U32, Zs(ys), i, 0), Some{a}, g, kept(ys, i, a, l, f, h))),
    Equal.trans(Maybe<&2, U32>, Some{a}, Me.At(U32, ys, i, 0), Me.At(U32, C.St.vs(x), i, 0), Equal.sym(Maybe<&2, U32>, Me.At(U32, ys, i, 0), Some{a}, h), e))

def W(+y: Me.St, +q: U32, +k: U32) -> Vs():
  Ws(C.St.vs(y), Tl.D(y, Ma.XL()), Tl.D(y, Ma.XHi()), Tl.D(y, Ma.YL()), Tl.D(y, Ma.YHi()), Tl.D(y, Ma.PD()), q, k)

def same(+n: U32, +x: Me.St, +l: Tl.Long(x), +go: {L.Is(G.V(G.Goes()), n, Mark(n, x)) == True{} : Bool}, +q: U32, +k: U32) -> Sl.Same(Sl.Reads(), Me.St{W(Mark(n, x), q, k), C.St.bs(Mark(n, x))}, x):
  +y = Mark(n, x)
  +ys = {C.St.vs(y) : Vs()}
  +ly = {mark.long(n, x, l) : Long(ys)}
  +a = {Tl.D(y, Ma.XL()) : U32}
  +b = {Tl.D(y, Ma.XHi()) : U32}
  +c = {Tl.D(y, Ma.YL()) : U32}
  +d = {Tl.D(y, Ma.YHi()) : U32}
  +e = {Tl.D(y, Ma.PD()) : U32}
  (same.at(ys, a, b, c, d, e, q, k, ly, G.Rel(), x, {==}, {==}, {==}, mark.at(n, x, l, go, G.Rel(), {==}, {==}, {==})), (same.at(ys, a, b, c, d, e, q, k, ly, G.Base(), x, {==}, {==}, {==}, mark.at(n, x, l, go, G.Base(), {==}, {==}, {==})), (same.at(ys, a, b, c, d, e, q, k, ly, G.Fc(), x, {==}, {==}, {==}, mark.at(n, x, l, go, G.Fc(), {==}, {==}, {==})),
    (same.at(ys, a, b, c, d, e, q, k, ly, G.Ready(), x, {==}, {==}, {==}, mark.at(n, x, l, go, G.Ready(), {==}, {==}, {==})), (same.at(ys, a, b, c, d, e, q, k, ly, G.Phase(), x, {==}, {==}, {==}, mark.at(n, x, l, go, G.Phase(), {==}, {==}, {==})), (same.at(ys, a, b, c, d, e, q, k, ly, Ma.Fp(), x, {==}, {==}, {==}, mark.at(n, x, l, go, Ma.Fp(), {==}, {==}, {==})), Unit{}))))))

# a late value may be there (1): then the search for it comes to its end, from each state y of the turn that has the memory of x
def Ends(+h: L.Here, +x: Me.St) -> Type:
  @+y: Me.St -> L.Var(x, G.Late.var(), 1) -> Tl.Long(y) -> {C.St.bs(y) == C.St.bs(x) : Mm.Buffers} -> Sl.Same(Sl.Reads(), y, x) -> Hp.Ex(Me.St, z => {L.Does(G.Late(), L.Here.n(h), y) == Some{z} : Maybe<&2, Me.St>})

def comes.in(+h: L.Here, +x: Me.St, runs: Ends(h, x), +l: Tl.Long(x), +go: {L.Is(G.V(G.Goes()), L.Here.n(h), Mark(L.Here.n(h), x)) == True{} : Bool}, +q: U32, +k: U32, +hq: L.Var(x, G.Late.var(), q), +e: {q == 1 : U32}) -> Hp.Ex(Me.St, z => {Go(G.Late(), L.Here.n(h), W(Mark(L.Here.n(h), x), q, k), C.St.bs(Mark(L.Here.n(h), x))) == Some{z} : End()}):
  +y = Mark(L.Here.n(h), x)
  runs(Me.St{W(y, q, k), C.St.bs(y)})(%e : L.Var(x, G.Late.var(), _); hq)(ws.long(C.St.vs(y), Tl.D(y, Ma.XL()), Tl.D(y, Ma.XHi()), Tl.D(y, Ma.YL()), Tl.D(y, Ma.YHi()), Tl.D(y, Ma.PD()), q, k, mark.long(L.Here.n(h), x, l)))(mark.bufs(L.Here.n(h), x, l, go))(same(L.Here.n(h), x, l, go, q, k))

def comes.to(+h: L.Here, +x: Me.St, runs: Ends(h, x), +l: Tl.Long(x), +go: {L.Is(G.V(G.Goes()), L.Here.n(h), Mark(L.Here.n(h), x)) == True{} : Bool}, +q: U32, +k: U32, +hq: L.Var(x, G.Late.var(), q)) ->
  {q == 1 : U32} -> Hp.Ex(Me.St, z => {Go(G.Late(), L.Here.n(h), W(Mark(L.Here.n(h), x), q, k), C.St.bs(Mark(L.Here.n(h), x))) == Some{z} : End()}):
  e => comes.in(h, x, runs, l, go, q, k, hq, e)
