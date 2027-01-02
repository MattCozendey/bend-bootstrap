# Build: the module that ends at once with a status
# =================================================
#
# It is a program without homes, whose runtime has one more function: it returns the status.
# Four numbers of the functions that Emit makes of the runtime are small: Bend evaluates them
# (Few). So the program fits (status_fits.bend), and Status.module is its module.

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/limits.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../Runtime/impl.bend as Rt
import ../../../Select/proofs/spec.bend as Ss
import ../../../Select/proofs/source.bend as Se
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/spec.bend as Ls
import ../../Link/proofs/object.bend as Oj
import ../../../Build/proofs/kit.bend as K
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./walk_sound.bend as Ws
import ./status_code.bend as Sc
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ./status_fits.bend as Sf
import ../impl.bend as Bui
import ../../../Runtime/program.bend as Rup
import ../program.bend as Bup
import ./status_labs.bend as Sta
import ./status_sums.bend as Sta2
import ../../Link/proofs/num_func.bend as Num
import ../../Link/proofs/num_labels.bend as Num2
import ../../../Select/proofs/terms.bend as Te

# Small runtimes
# --------------

# less than 2^16. A checker compares two numbers at once, but N.fits counts up to the number
def Small(n: Nat) -> Bool:
  Nat.is_lt(n, 114688n)

# whether an object of the functions fs is small enough for none.fits, with room for 8 more
# functions. It has fewer than 2^16 bytes, which plain_rt.bend needs too
def Few(+fs: List<&2, Em.Body>) -> Bool:
  Bool.and(Nat.is_le(8n+List.length(&2, Em.Body, fs), 255n), Bool.and(So.Funs.low(fs, 32768), Bool.and(Nat.is_le(8n+So.Funs.labs(fs), 127n), Small(Sm.Funs.most(fs)))))

# whether the functions gs take no more than this room
def Little(+gs: List<&2, Em.Body>) -> Bool:
  Bool.and(Nat.is_le(List.length(&2, Em.Body, gs), 8n), Bool.and(So.Funs.low(gs, 32768), Bool.and(Nat.is_le(So.Funs.labs(gs), 8n), Nat.is_le(Sm.Funs.most(gs), 400n))))

def Fs() -> Data:
  List<&2, Em.Body>

def Both(xs: Fs(), ys: Fs()) -> Fs():
  List.append(&2, Em.Body, xs, ys)

def app.count(xs: Fs(), +ys: Fs()) -> {List.length(&2, Em.Body, Both(xs, ys)) == Nat.add(List.length(&2, Em.Body, xs), List.length(&2, Em.Body, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %app.count(rest, ys) : {1n+List.length(&2, Em.Body, Both(rest, ys)) == 1n+_ : Nat}
      {==}

def app.low(xs: Fs(), +ys: Fs(), +n: U32, +h: Kt.Yes(So.Funs.low(xs, n)), g: Kt.Yes(So.Funs.low(ys, n))) -> Kt.Yes(So.Funs.low(Both(xs, ys), n)):
  match xs:
    case Nil{}:
      g
    case Con{Em.Body{+t, _, _}, +rest}:
      Kt.and.i(U32.is_lt(t, n), So.Funs.low(Both(rest, ys), n), Kt.and.l(U32.is_lt(t, n), So.Funs.low(rest, n), h), app.low(rest, ys, n, Kt.and.r(U32.is_lt(t, n), So.Funs.low(rest, n), h), g))

def app.labs(xs: Fs(), +ys: Fs()) -> {So.Funs.labs(Both(xs, ys)) == Nat.add(So.Funs.labs(xs), So.Funs.labs(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      -t1 = Nat.add(Sc.Fun.labs(x), So.Funs.labs(Both(rest, ys)))
      %Equal.sym(Nat, Nat.add(Nat.add(Sc.Fun.labs(x), So.Funs.labs(rest)), So.Funs.labs(ys)), Nat.add(Sc.Fun.labs(x), Nat.add(So.Funs.labs(rest), So.Funs.labs(ys))), Kt.add.assoc(Sc.Fun.labs(x), So.Funs.labs(rest), So.Funs.labs(ys))) :
        {t1 == _ : Nat}
      %app.labs(rest, ys) : {t1 == Nat.add(Sc.Fun.labs(x), _) : Nat}
      {==}

def app.most(xs: Fs(), +ys: Fs()) -> {Sm.Funs.most(Both(xs, ys)) == Nat.add(Sm.Funs.most(xs), Sm.Funs.most(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      -t1 = Nat.add(Sm.Fun.most(x), Sm.Funs.most(Both(rest, ys)))
      %Equal.sym(Nat, Nat.add(Nat.add(Sm.Fun.most(x), Sm.Funs.most(rest)), Sm.Funs.most(ys)), Nat.add(Sm.Fun.most(x), Nat.add(Sm.Funs.most(rest), Sm.Funs.most(ys))), Kt.add.assoc(Sm.Fun.most(x), Sm.Funs.most(rest), Sm.Funs.most(ys))) :
        {t1 == _ : Nat}
      %app.most(rest, ys) : {t1 == Nat.add(Sm.Fun.most(x), _) : Nat}
      {==}

def funs.le(fs: List<&2, Em.Body>) -> Kt.Yes(Nat.is_le(So.Funs.room(fs), Sm.Funs.most(fs))):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Kt.both.le(Lk.Sized.room(Sc.Fun.size(f)), So.Funs.room(rest), Sm.Fun.most(f), Sm.Funs.most(rest), Sm.fun.le(f), funs.le(rest))

def count.bs(o: Ob.Obj) -> {Lk.Obj.count(o) == List.length(&2, Ob.Body, Oj.Obj.bs(o)) : Nat}:
  match o:
    case Ob.Obj{_, _, _, _}:
      {==}

# a + b is at most the bound of c + a, when b is at most c
def le.room(+a: Nat, +b: Nat, +c: Nat, +m: Nat, h: Kt.Yes(Nat.is_le(b, c)), g: Kt.Yes.of6(c, a, m)) -> Kt.Yes.of6(a, b, m):
  Kt.le.trans(Nat.add(a, b), Nat.add(a, c), m, Kt.le.mono(a, b, c, h), (%Kt.add.comm(c, a) : Kt.Yes(Nat.is_le(_, m)); g))

# FACT: the same for the functions fs, which are few, and the little functions gs
def both.fit(+fs: List<&2, Em.Body>, +gs: List<&2, Em.Body>, +h: Kt.Yes(Few(fs)), +g: Kt.Yes(Little(gs))) -> Kt.Yes(Lk.Linked.fits(Nu.Parts.linked(Ws.Made(Both(fs, gs)), Nil{}))):
  +t1 = Ws.Made(Both(fs, gs))
  +a1 = Nat.is_le(8n+List.length(&2, Em.Body, fs), 255n)
  +a2 = So.Funs.low(fs, 32768)
  +a3 = Nat.is_le(8n+So.Funs.labs(fs), 127n)
  +a4 = Small(Sm.Funs.most(fs))
  -t2 = Bool.and(a3, a4)
  +b1 = Nat.is_le(List.length(&2, Em.Body, gs), 8n)
  +b2 = So.Funs.low(gs, 32768)
  +b3 = Nat.is_le(So.Funs.labs(gs), 8n)
  +b4 = Nat.is_le(Sm.Funs.most(gs), 400n)
  -t3 = Bool.and(b3, b4)
  +h2 = {Kt.and.r(a1, Bool.and(a2, t2), h) : Kt.Yes(Bool.and(a2, t2))}
  +h3 = {Kt.and.r(a2, t2, h2) : Kt.Yes(t2)}
  +g2 = {Kt.and.r(b1, Bool.and(b2, t3), g) : Kt.Yes(Bool.and(b2, t3))}
  +g3 = {Kt.and.r(b2, t3, g2) : Kt.Yes(t3)}
  +m = Sm.Funs.most(fs)
  +k = Sm.Funs.most(gs)
  +o = {Ob.Obj.empty() : Ob.Obj}
  +n = List.length(&2, Em.Body, Both(fs, gs))
  +r = So.Funs.room(Both(fs, gs))
  Sf.none.fits(t1, (%Equal.sym(Nat, Lk.Obj.count(t1), List.length(&2, Ob.Body, Oj.Obj.bs(t1)), count.bs(t1)) : Kt.Yes(Nat.is_le(_, 255n)); %Equal.sym(Nat, List.length(&2, Ob.Body, Oj.Obj.bs(t1)), Nat.add(n, 0n), So.adds.count(Both(fs, gs), o)) : Kt.Yes(Nat.is_le(_, 255n)); %Equal.sym(Nat, Nat.add(n, 0n), n, Kt.add.zero(n)) : Kt.Yes(Nat.is_le(_, 255n)); (%Equal.sym(Nat, List.length(&2, Em.Body, Both(fs, gs)), Nat.add(List.length(&2, Em.Body, fs), List.length(&2, Em.Body, gs)), app.count(fs, gs)) : Kt.Yes(Nat.is_le(_, 255n)); le.room(List.length(&2, Em.Body, fs), List.length(&2, Em.Body, gs), 8n, 255n, Kt.and.l(b1, Bool.and(b2, t3), g), Kt.and.l(a1, Bool.and(a2, t2), h)))), So.adds.low(Both(fs, gs), o, 32768, app.low(fs, gs, 32768, Kt.and.l(a2, t2, h2), Kt.and.l(b2, t3, g2)), {==}), Kt.le.trans(Sc.Tabs.labs(Oj.Obj.tabs(t1)), Nat.add(So.Funs.labs(Both(fs, gs)), 0n), 127n, So.adds.labs(Both(fs, gs), o), (%Equal.sym(Nat, Nat.add(So.Funs.labs(Both(fs, gs)), 0n), So.Funs.labs(Both(fs, gs)), Kt.add.zero(So.Funs.labs(Both(fs, gs)))) : Kt.Yes(Nat.is_le(_, 127n)); (%Equal.sym(Nat, So.Funs.labs(Both(fs, gs)), Nat.add(So.Funs.labs(fs), So.Funs.labs(gs)), app.labs(fs, gs)) : Kt.Yes(Nat.is_le(_, 127n)); le.room(So.Funs.labs(fs), So.Funs.labs(gs), 8n, 127n, Kt.and.l(b3, b4, g3), Kt.and.l(a3, a4, h3))))), (%Equal.sym(Nat, So.Bodies.room(Oj.Obj.bs(t1)), Nat.add(r, 0n), So.adds.room(Both(fs, gs), o)) : Kt.Yes(Nt.Nat.fits(65n+_)); %Equal.sym(Nat, Nat.add(r, 0n), r, Kt.add.zero(r)) : Kt.Yes(Nt.Nat.fits(65n+_)); Li.fits.le(65n+r, 65n+Sm.Funs.most(Both(fs, gs)), funs.le(Both(fs, gs)), (%Equal.sym(Nat, Sm.Funs.most(Both(fs, gs)), Nat.add(m, k), app.most(fs, gs)) : Kt.Yes(Nt.Nat.fits(65n+_)); (+f = {A.fits.lt(17n, m, Kt.lt.le.lt(m, 114688n, 131072n, Kt.and.r(a3, a4, h3), {==})) : Kt.Yes(N.fits(17n, m))}; Li.fits.back(65n+Nat.add(m, k), N.fits.more(19n, 13n, 65n+Nat.add(m, k), U.fits.sum(65n, Nat.add(m, k), 18n, {==}, U.fits.sum(m, k, 17n, f, N.fits.le(17n, k, 400n, Kt.and.r(b3, b4, g3), {==}))))))))))

# Programs that end at once
# -------------------------

# the function that starts one, which ends with the status s
def Status.start(s: Nt.Wd) -> List<&2, Nt.Fun>:
  [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{s}}}]

# its functions but for the runtime
def Status.rest(s: Nt.Wd) -> List<&2, Em.Body>:
  List.append(&2, Em.Body, Oj.Funs.put(Status.start(s)), Ws.Ends())

def status.own(+rt: Ob.Obj, +s: Nt.Wd) -> {Lk.Runtime.with(rt, Status.start(s)) == Bui.Status.runtime(rt, s) : Ob.Obj}:
  {==}

def status.linked(+rt: Ob.Obj, +s: Nt.Wd) -> {Bui.Status.linked(rt, s) == Nu.Parts.linked(Bui.Status.runtime(rt, s), Nil{}) : Lk.Linked}:
  Wb.linked.eq(Bui.Status.linked(rt, s), Nu.Parts.linked(Bui.Status.runtime(rt, s), Nil{}), ({==}, ({==}, ({==}, ({==}, {==})))))

def runtime.few() -> Kt.Yes(Few(Oj.Funs.put(Rt.Runtime.funs()))):
  %Equal.sym(List<&2, Nt.Fun>, Rt.Runtime.funs(), Te.of.main(), Se.runtime.eq()) : Kt.Yes(Few(Oj.Funs.put(_)))
  {==}

def rest.little(none: Bool) -> Kt.Yes(Little(Status.rest(Ss.Status.word(none)))):
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

# a program that fits has its bytes as its module
def module.bytes(+l: Lk.Linked, h: Kt.Yes(Lk.Linked.fits(l))) -> {Lk.Linked.module(l) == Some{Lk.Linked.bytes(l)} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Lk.Linked.module(l), Lk.Linked.module.if(Lk.Linked.fits(l), l), {==}) : {_ == Some{Lk.Linked.bytes(l)} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Bool, Lk.Linked.fits(l), True{}, h) : {Lk.Linked.module.if(_, l) == Some{Lk.Linked.bytes(l)} : Maybe<&2, List<&2, Word(8n)>>}
  {==}

# FACT: the module that ends at once with s is that of its program. rs: the runtime
def own.module(+rs: List<&2, Nt.Fun>, +s: Nt.Wd, h: Kt.Yes(Few(Oj.Funs.put(rs))), g: Kt.Yes(Little(Status.rest(s)))) ->
  {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), s), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(rs), s)} : Maybe<&2, List<&2, Word(8n)>>}:
  +t3 = Oj.Funs.put(rs)
  +t2 = Bui.Status.linked(Ob.Obj.of(rs), s)
  +t1 = Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), s), Nil{})
  %Equal.sym(List<&2, Word(8n)>, Bui.Status.module(Ob.Obj.of(rs), s), Lk.Linked.bytes(t2), Kt.heads.eq(Word(8n), Bui.Status.module(Ob.Obj.of(rs), s), Lk.Linked.bytes(t2), {==})) :
    {Lk.Linked.module(t1) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Lk.Linked, t2, t1, status.linked(Ob.Obj.of(rs), s)) :
    {Lk.Linked.module(t1) == Some{Lk.Linked.bytes(_)} : Maybe<&2, List<&2, Word(8n)>>}
  module.bytes(t1,
    (%status.own(Ob.Obj.of(rs), s) : Kt.Yes(Lk.Linked.fits(Nu.Parts.linked(_, Nil{})));
      %Ws.with.made(rs, Status.start(s)) : Kt.Yes(Lk.Linked.fits(Nu.Parts.linked(_, Nil{})));
      %Equal.sym(List<&2, Em.Body>, List.append(&2, Em.Body, Oj.Funs.put(Status.start(s)), Ws.Ends()), Status.rest(s), {==}) : Kt.Yes(Lk.Linked.fits(Nu.Parts.linked(Ws.Made(List.append(&2, Em.Body, t3, _)), Nil{})));
      %Equal.sym(List<&2, Em.Body>, List.append(&2, Em.Body, t3, Status.rest(s)), Both(t3, Status.rest(s)), {==}) : Kt.Yes(Lk.Linked.fits(Nu.Parts.linked(Ws.Made(_), Nil{})));
      both.fit(t3, Status.rest(s), h, g)))

# the program as Link and Select speak of it
def status.source(+none: Bool) -> {Rup.Source{Rt.Runtime.funs(), Status.start(Ss.Status.word(none)), Nil{}} == Ss.Status.source(none) : Rup.Source}:
  Se.source.same(Rup.Source{Rt.Runtime.funs(), Status.start(Ss.Status.word(none)), Nil{}}, Ss.Status.source(none), ({==}, ({==}, {==})))

def objs.nil() -> {Nil{} == Ls.Parts.objs(Nil{}) : List<&2, Nu.Part>}:
  {==}

# LAW
def Bup.module.status(none):
  +s = Ss.Status.word(none)
  +c = {Rup.Source{Rt.Runtime.funs(), Status.start(s), Nil{}} : Rup.Source}
  %status.source(none) : {Ls.Source.module(_) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %Wp.source.module(c) : {_ == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %Wp.source.linked(Rt.Runtime.funs(), Status.start(s), Nil{}) : {Lk.Linked.module(_) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %objs.nil() : {Lk.Linked.module(Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(Rt.Runtime.funs()), Status.start(s)), _)) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Ob.Obj, Lk.Runtime.with(Ob.Obj.of(Rt.Runtime.funs()), Status.start(s)), Bui.Status.runtime(Ob.Obj.of(Rt.Runtime.funs()), s), status.own(Ob.Obj.of(Rt.Runtime.funs()), s)) :
    {Lk.Linked.module(Nu.Parts.linked(_, Nil{})) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), s)} : Maybe<&2, List<&2, Word(8n)>>}
  own.module(Rt.Runtime.funs(), s, runtime.few(), rest.little(none))
