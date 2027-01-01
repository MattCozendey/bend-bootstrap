# Build: the module that ends at once with a status
# =================================================
#
# It is a program without homes, whose runtime has one more function: it returns the status.
# Four numbers of the functions that Emit makes of the runtime are small: Bend evaluates them
# (Few). So the program fits (status_fits.bend), and Status.module is its module.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Compiler/Native/proofs/limits.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Select/proofs/source.bend as Se
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/spec.bend as Ls
import ../../Link/proofs/object.bend as Oj
import ../../../../Compiler/Build/proofs/kit.bend as K
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./walk_sound.bend as Ws
import ./status_code.bend as Sc
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ./status_fits.bend as Sf
import ../impl.bend as Bui
import ../../../shared/build.bend as Tb
import ../../../../Compiler/Runtime/program.bend as Rup
import ../program.bend as Bup
import ../../../../Shared/proofs/nums.bend as Nms

# Small runtimes
# --------------

# less than 2^16. A checker compares two numbers at once, but N.fits counts up to the number
def Small(n: Nat) -> Bool:
  Nat.is_lt(n, Nms.n114688())

# whether an object of the functions fs is small enough for none.fits, with room for 8 more
# functions. It has fewer than 2^16 bytes, which plain_rt.bend needs too
def Few(+fs: List<&2, Em.Body>) -> Bool:
  Bool.and(Nat.is_le(8n+List.length(&2, Em.Body, fs), Nms.n255()), Bool.and(So.Funs.low(fs, 32768), Bool.and(Nat.is_le(8n+So.Funs.labs(fs), Nms.n127()), Small(Sm.Funs.most(fs)))))

# whether the functions gs take no more than this room
def Little(+gs: List<&2, Em.Body>) -> Bool:
  Bool.and(Nat.is_le(List.length(&2, Em.Body, gs), 8n), Bool.and(So.Funs.low(gs, 32768), Bool.and(Nat.is_le(So.Funs.labs(gs), 8n), Nat.is_le(Sm.Funs.most(gs), Nms.n400()))))

def Fs() -> Data:
  List<&2, Em.Body>

def Both(xs: Fs(), ys: Fs()) -> Fs():
  List.append(&2, Em.Body, xs, ys)

def app.count(xs: Fs(), +ys: Fs()) -> {List.length(&2, Em.Body, Both(xs, ys)) == Nat.add(List.length(&2, Em.Body, xs), List.length(&2, Em.Body, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Em.Body, Both(rest, ys)), Nat.add(List.length(&2, Em.Body, rest), List.length(&2, Em.Body, ys)), app.count(rest, ys))

def app.low(xs: Fs(), +ys: Fs(), +n: U32, +h: {So.Funs.low(xs, n) == True{} : Bool}, g: {So.Funs.low(ys, n) == True{} : Bool}) -> {So.Funs.low(Both(xs, ys), n) == True{} : Bool}:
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
      %Equal.sym(Nat, Nat.add(Nat.add(Sc.Fun.labs(x), So.Funs.labs(rest)), So.Funs.labs(ys)), Nat.add(Sc.Fun.labs(x), Nat.add(So.Funs.labs(rest), So.Funs.labs(ys))), Kt.add.assoc(Sc.Fun.labs(x), So.Funs.labs(rest), So.Funs.labs(ys))) :
        {Nat.add(Sc.Fun.labs(x), So.Funs.labs(Both(rest, ys))) == _ : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(Sc.Fun.labs(x), n), So.Funs.labs(Both(rest, ys)), Nat.add(So.Funs.labs(rest), So.Funs.labs(ys)), app.labs(rest, ys))

def app.most(xs: Fs(), +ys: Fs()) -> {Sm.Funs.most(Both(xs, ys)) == Nat.add(Sm.Funs.most(xs), Sm.Funs.most(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Nat, Nat.add(Nat.add(Sm.Fun.most(x), Sm.Funs.most(rest)), Sm.Funs.most(ys)), Nat.add(Sm.Fun.most(x), Nat.add(Sm.Funs.most(rest), Sm.Funs.most(ys))), Kt.add.assoc(Sm.Fun.most(x), Sm.Funs.most(rest), Sm.Funs.most(ys))) :
        {Nat.add(Sm.Fun.most(x), Sm.Funs.most(Both(rest, ys))) == _ : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(Sm.Fun.most(x), n), Sm.Funs.most(Both(rest, ys)), Nat.add(Sm.Funs.most(rest), Sm.Funs.most(ys)), app.most(rest, ys))

def funs.le(fs: List<&2, Em.Body>) -> {Nat.is_le(So.Funs.room(fs), Sm.Funs.most(fs)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Sm.le.two(Lk.Sized.room(Sc.Fun.size(f)), Sm.Fun.most(f), So.Funs.room(rest), Sm.Funs.most(rest), Sm.fun.le(f), funs.le(rest))

def count.bs(o: Ob.Obj) -> {Lk.Obj.count(o) == List.length(&2, Ob.Body, Oj.Obj.bs(o)) : Nat}:
  match o:
    case Ob.Obj{_, _, _, _}:
      {==}

# a program without homes fits when its runtime is made of the functions fs
def made.fits(+fs: List<&2, Em.Body>, +c: {Nat.is_le(List.length(&2, Em.Body, fs), Nms.n255()) == True{} : Bool}, +t: {So.Funs.low(fs, 32768) == True{} : Bool}, +l: {Nat.is_le(So.Funs.labs(fs), Nms.n127()) == True{} : Bool}, +b: {Nt.Nat.fits(65n+Sm.Funs.most(fs)) == True{} : Bool}) ->
  {Lk.Linked.fits(Nu.Parts.linked(Ws.Made(fs), Nil{})) == True{} : Bool}:
  +o = {Ob.Obj.empty() : Ob.Obj}
  +n = List.length(&2, Em.Body, fs)
  +r = So.Funs.room(fs)
  Sf.none.fits(Ws.Made(fs),
    (%Equal.sym(Nat, Lk.Obj.count(Ws.Made(fs)), List.length(&2, Ob.Body, Oj.Obj.bs(Ws.Made(fs))), count.bs(Ws.Made(fs))) : {Nat.is_le(_, Nms.n255()) == True{} : Bool};
      %Equal.sym(Nat, List.length(&2, Ob.Body, Oj.Obj.bs(Ws.Made(fs))), Nat.add(n, 0n), So.adds.count(fs, o)) : {Nat.is_le(_, Nms.n255()) == True{} : Bool};
      %Equal.sym(Nat, Nat.add(n, 0n), n, Kt.add.zero(n)) : {Nat.is_le(_, Nms.n255()) == True{} : Bool}; c),
    So.adds.low(fs, o, 32768, t, {==}),
    Kt.le.trans(Sc.Tabs.labs(Oj.Obj.tabs(Ws.Made(fs))), Nat.add(So.Funs.labs(fs), 0n), Nms.n127(), So.adds.labs(fs, o),
      (%Equal.sym(Nat, Nat.add(So.Funs.labs(fs), 0n), So.Funs.labs(fs), Kt.add.zero(So.Funs.labs(fs))) : {Nat.is_le(_, Nms.n127()) == True{} : Bool}; l)),
    (%Equal.sym(Nat, So.Bodies.room(Oj.Obj.bs(Ws.Made(fs))), Nat.add(r, 0n), So.adds.room(fs, o)) : {Nt.Nat.fits(65n+_) == True{} : Bool};
      %Equal.sym(Nat, Nat.add(r, 0n), r, Kt.add.zero(r)) : {Nt.Nat.fits(65n+_) == True{} : Bool};
      Li.fits.le(65n+r, 65n+Sm.Funs.most(fs), funs.le(fs), b)))

# a + b is at most the bound of c + a, when b is at most c
def le.room(+a: Nat, +b: Nat, +c: Nat, +m: Nat, h: {Nat.is_le(b, c) == True{} : Bool}, g: {Nat.is_le(Nat.add(c, a), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, b), m) == True{} : Bool}:
  Kt.le.trans(Nat.add(a, b), Nat.add(a, c), m, Kt.le.mono(a, b, c, h), (%Kt.add.comm(c, a) : {Nat.is_le(_, m) == True{} : Bool}; g))

# 65 bytes, a runtime of less than 2^16 + 2^15 + 2^14 and at most 400 more
def most.fits(+m: Nat, +k: Nat, h: {Small(m) == True{} : Bool}, g: {Nat.is_le(k, Nms.n400()) == True{} : Bool}) -> {Nt.Nat.fits(65n+Nat.add(m, k)) == True{} : Bool}:
  +f = {A.fits.lt(Nms.n17(), m, Kt.lt.le.lt(m, Nms.n114688(), Nms.n131072(), h, {==})) : {N.fits(Nms.n17(), m) == True{} : Bool}}
  Li.fits.back(65n+Nat.add(m, k), N.fits.more(Nms.n19(), 13n, 65n+Nat.add(m, k), U.fits.sum(Nms.n65(), Nat.add(m, k), Nms.n18(), {==}, U.fits.sum(m, k, Nms.n17(), f, N.fits.le(Nms.n17(), k, Nms.n400(), g, {==})))))

# FACT: the same for the functions fs, which are few, and the little functions gs
def both.fit(+fs: List<&2, Em.Body>, +gs: List<&2, Em.Body>, +h: {Few(fs) == True{} : Bool}, +g: {Little(gs) == True{} : Bool}) -> {Lk.Linked.fits(Nu.Parts.linked(Ws.Made(Both(fs, gs)), Nil{})) == True{} : Bool}:
  +a1 = Nat.is_le(8n+List.length(&2, Em.Body, fs), Nms.n255())
  +a2 = So.Funs.low(fs, 32768)
  +a3 = Nat.is_le(8n+So.Funs.labs(fs), Nms.n127())
  +a4 = Small(Sm.Funs.most(fs))
  +b1 = Nat.is_le(List.length(&2, Em.Body, gs), 8n)
  +b2 = So.Funs.low(gs, 32768)
  +b3 = Nat.is_le(So.Funs.labs(gs), 8n)
  +b4 = Nat.is_le(Sm.Funs.most(gs), Nms.n400())
  +h2 = {Kt.and.r(a1, Bool.and(a2, Bool.and(a3, a4)), h) : {Bool.and(a2, Bool.and(a3, a4)) == True{} : Bool}}
  +h3 = {Kt.and.r(a2, Bool.and(a3, a4), h2) : {Bool.and(a3, a4) == True{} : Bool}}
  +g2 = {Kt.and.r(b1, Bool.and(b2, Bool.and(b3, b4)), g) : {Bool.and(b2, Bool.and(b3, b4)) == True{} : Bool}}
  +g3 = {Kt.and.r(b2, Bool.and(b3, b4), g2) : {Bool.and(b3, b4) == True{} : Bool}}
  +m = Sm.Funs.most(fs)
  +k = Sm.Funs.most(gs)
  made.fits(Both(fs, gs),
    (%Equal.sym(Nat, List.length(&2, Em.Body, Both(fs, gs)), Nat.add(List.length(&2, Em.Body, fs), List.length(&2, Em.Body, gs)), app.count(fs, gs)) : {Nat.is_le(_, Nms.n255()) == True{} : Bool};
      le.room(List.length(&2, Em.Body, fs), List.length(&2, Em.Body, gs), 8n, Nms.n255(), Kt.and.l(b1, Bool.and(b2, Bool.and(b3, b4)), g), Kt.and.l(a1, Bool.and(a2, Bool.and(a3, a4)), h))),
    app.low(fs, gs, 32768, Kt.and.l(a2, Bool.and(a3, a4), h2), Kt.and.l(b2, Bool.and(b3, b4), g2)),
    (%Equal.sym(Nat, So.Funs.labs(Both(fs, gs)), Nat.add(So.Funs.labs(fs), So.Funs.labs(gs)), app.labs(fs, gs)) : {Nat.is_le(_, Nms.n127()) == True{} : Bool};
      le.room(So.Funs.labs(fs), So.Funs.labs(gs), 8n, Nms.n127(), Kt.and.l(b3, b4, g3), Kt.and.l(a3, a4, h3))),
    (%Equal.sym(Nat, Sm.Funs.most(Both(fs, gs)), Nat.add(m, k), app.most(fs, gs)) : {Nt.Nat.fits(65n+_) == True{} : Bool};
      most.fits(m, k, Kt.and.r(a3, a4, h3), Kt.and.r(b3, b4, g3))))

# Programs that end at once
# -------------------------

# the function that starts one, which ends with the status s
def Status.start(s: Nt.Wd) -> List<&2, Nt.Fun>:
  Tb.Status.funs(s)

# its functions but for the runtime
def Status.rest(s: Nt.Wd) -> List<&2, Em.Body>:
  List.append(&2, Em.Body, Oj.Funs.put(Status.start(s)), Ws.Ends())

def status.own(+rt: Ob.Obj, +s: Nt.Wd) -> {Lk.Runtime.with(rt, Status.start(s)) == Bui.Status.runtime(rt, s) : Ob.Obj}:
  {==}

def status.linked(+rt: Ob.Obj, +s: Nt.Wd) -> {Bui.Status.linked(rt, s) == Nu.Parts.linked(Bui.Status.runtime(rt, s), Nil{}) : Lk.Linked}:
  Wb.linked.eq(Bui.Status.linked(rt, s), Nu.Parts.linked(Bui.Status.runtime(rt, s), Nil{}), ({==}, ({==}, ({==}, ({==}, {==})))))

def status.bytes(+rt: Ob.Obj, +s: Nt.Wd) -> {Bui.Status.module(rt, s) == Lk.Linked.bytes(Bui.Status.linked(rt, s)) : List<&2, Word(8n)>}:
  Kt.heads.eq(Word(8n), Bui.Status.module(rt, s), Lk.Linked.bytes(Bui.Status.linked(rt, s)), {==})

# the runtime is small, for each layout y of the memory. With a variable for y no checker
# evaluates its addresses: the kernel in Lean would count up to each of them
def layout.few(+y: Rt.Layout) -> {Few(Oj.Funs.put(Rt.Runtime.funs.of(y))) == True{} : Bool}:
  {==}

def runtime.few() -> {Few(Oj.Funs.put(Rt.Runtime.funs(~Tune.layout()))) == True{} : Bool}:
  %Equal.sym(List<&2, Nt.Fun>, Rt.Runtime.funs(~Tune.layout()), Rt.Runtime.funs.of(Tune.layout()), Se.runtime.eq.at(~Tune.layout(), Tune.layout(), {==})) : {Few(Oj.Funs.put(_)) == True{} : Bool}
  layout.few(Tune.layout())

# the last number alone (plain_rt.bend)
def few.small(+fs: List<&2, Em.Body>, h: {Few(fs) == True{} : Bool}) -> {Small(Sm.Funs.most(fs)) == True{} : Bool}:
  +a1 = Nat.is_le(8n+List.length(&2, Em.Body, fs), Nms.n255())
  +a2 = So.Funs.low(fs, 32768)
  +a3 = Nat.is_le(8n+So.Funs.labs(fs), Nms.n127())
  +a4 = Small(Sm.Funs.most(fs))
  Kt.and.r(a3, a4, Kt.and.r(a2, Bool.and(a3, a4), Kt.and.r(a1, Bool.and(a2, Bool.and(a3, a4)), h)))

def rest.little(none: Bool) -> {Little(Status.rest(Ss.Status.word(none))) == True{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

# The module
# ----------

def module.of(+l: Lk.Linked) -> {Lk.Linked.module(l) == Lk.Linked.module.if(Lk.Linked.fits(l), l) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def module.true(+l: Lk.Linked) -> {Lk.Linked.module.if(True{}, l) == Some{Lk.Linked.bytes(l)} : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

# a program that fits has its bytes as its module
def module.bytes(+l: Lk.Linked, h: {Lk.Linked.fits(l) == True{} : Bool}) -> {Lk.Linked.module(l) == Some{Lk.Linked.bytes(l)} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Lk.Linked.module(l), Lk.Linked.module.if(Lk.Linked.fits(l), l), module.of(l)) : {_ == Some{Lk.Linked.bytes(l)} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Bool, Lk.Linked.fits(l), True{}, h) : {Lk.Linked.module.if(_, l) == Some{Lk.Linked.bytes(l)} : Maybe<&2, List<&2, Word(8n)>>}
  module.true(l)

def rest.is(+s: Nt.Wd) -> {List.append(&2, Em.Body, Oj.Funs.put(Status.start(s)), Ws.Ends()) == Status.rest(s) : List<&2, Em.Body>}:
  {==}

def both.is(+fs: List<&2, Em.Body>, +gs: List<&2, Em.Body>) -> {List.append(&2, Em.Body, fs, gs) == Both(fs, gs) : List<&2, Em.Body>}:
  {==}

# FACT: the module that ends at once with s is that of its program. rs: the runtime
def own.module(+rs: List<&2, Nt.Fun>, +s: Nt.Wd, h: {Few(Oj.Funs.put(rs)) == True{} : Bool}, g: {Little(Status.rest(s)) == True{} : Bool}) ->
  {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), s), Nil{})) == Some{Bui.Status.module(Ob.Obj.of(rs), s)} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(List<&2, Word(8n)>, Bui.Status.module(Ob.Obj.of(rs), s), Lk.Linked.bytes(Bui.Status.linked(Ob.Obj.of(rs), s)), status.bytes(Ob.Obj.of(rs), s)) :
    {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), s), Nil{})) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Lk.Linked, Bui.Status.linked(Ob.Obj.of(rs), s), Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), s), Nil{}), status.linked(Ob.Obj.of(rs), s)) :
    {Lk.Linked.module(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), s), Nil{})) == Some{Lk.Linked.bytes(_)} : Maybe<&2, List<&2, Word(8n)>>}
  module.bytes(Nu.Parts.linked(Bui.Status.runtime(Ob.Obj.of(rs), s), Nil{}),
    (%status.own(Ob.Obj.of(rs), s) : {Lk.Linked.fits(Nu.Parts.linked(_, Nil{})) == True{} : Bool};
      %Ws.with.made(rs, Status.start(s)) : {Lk.Linked.fits(Nu.Parts.linked(_, Nil{})) == True{} : Bool};
      %Equal.sym(List<&2, Em.Body>, List.append(&2, Em.Body, Oj.Funs.put(Status.start(s)), Ws.Ends()), Status.rest(s), rest.is(s)) : {Lk.Linked.fits(Nu.Parts.linked(Ws.Made(List.append(&2, Em.Body, Oj.Funs.put(rs), _)), Nil{})) == True{} : Bool};
      %Equal.sym(List<&2, Em.Body>, List.append(&2, Em.Body, Oj.Funs.put(rs), Status.rest(s)), Both(Oj.Funs.put(rs), Status.rest(s)), both.is(Oj.Funs.put(rs), Status.rest(s))) : {Lk.Linked.fits(Nu.Parts.linked(Ws.Made(_), Nil{})) == True{} : Bool};
      both.fit(Oj.Funs.put(rs), Status.rest(s), h, g)))

# the program as Link and Select speak of it
def status.source(+none: Bool) -> {Rup.Source{Rt.Runtime.funs(~Tune.layout()), Status.start(Ss.Status.word(none)), Nil{}} == Ss.Status.source(~Tune.layout(), none) : Rup.Source}:
  Se.source.same(Rup.Source{Rt.Runtime.funs(~Tune.layout()), Status.start(Ss.Status.word(none)), Nil{}}, Ss.Status.source(~Tune.layout(), none), ({==}, ({==}, {==})))

def objs.nil() -> {Nil{} == Ls.Parts.objs(Nil{}) : List<&2, Nu.Part>}:
  {==}

# LAW
def Bup.module.status(none):
  +s = Ss.Status.word(none)
  +c = {Rup.Source{Rt.Runtime.funs(~Tune.layout()), Status.start(s), Nil{}} : Rup.Source}
  %status.source(none) : {Ls.Source.module(_) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %Wp.source.module(c) : {_ == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %Wp.source.linked(Rt.Runtime.funs(~Tune.layout()), Status.start(s), Nil{}) : {Lk.Linked.module(_) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %objs.nil() : {Lk.Linked.module(Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Status.start(s)), _)) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Ob.Obj, Lk.Runtime.with(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Status.start(s)), Bui.Status.runtime(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), s), status.own(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), s)) :
    {Lk.Linked.module(Nu.Parts.linked(_, Nil{})) == Some{Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), s)} : Maybe<&2, List<&2, Word(8n)>>}
  own.module(Rt.Runtime.funs(~Tune.layout()), s, runtime.few(), rest.little(none))
