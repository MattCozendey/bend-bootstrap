# Build: the module that ends at once with a status
# =================================================
#
# It is a program without homes, whose runtime has one more function: it returns the status.
# Bend evaluates four numbers of the functions that Emit makes of the runtime (Few). So the
# program fits (status_fits.bend), and Status.module is its module.

import Base
import ../../shared/wasm/kit.bend as Kt
import ../../shared/wasm/limits.bend as Li
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Runtime/impl.bend as Rt
import ../../Select/proofs/spec.bend as Ss
import ../../Select/proofs/source.bend as Se
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/spec.bend as Ls
import ../../Link/proofs/object.bend as Oj
import ../impl.bend as Bd
import ../program.bend as Bp
import ./kit.bend as K
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./walk_sound.bend as Ws
import ./status_code.bend as Sc
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ./status_fits.bend as Sf

# Small runtimes
# --------------

# whether an object of the functions fs is small enough for none.fits
def Few(+fs: List<&2, Em.Body>) -> Bool:
  Bool.and(Nat.is_le(List.length(&2, Em.Body, fs), 255n), Bool.and(So.Funs.low(fs, 32768), Bool.and(Nat.is_le(So.Funs.labs(fs), 127n), Nt.Nat.fits(65n+Sm.Funs.most(fs)))))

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

# FACT: a program without homes fits when its runtime is made of such functions
def made.fits(+fs: List<&2, Em.Body>, +h: {Few(fs) == True{} : Bool}) -> {Lk.Linked.fits(Nu.Parts.linked(Ws.Made(fs), Nil{})) == True{} : Bool}:
  +o = {Ob.Obj.empty() : Ob.Obj}
  +n = List.length(&2, Em.Body, fs)
  +a1 = Nat.is_le(n, 255n)
  +a2 = So.Funs.low(fs, 32768)
  +a3 = Nat.is_le(So.Funs.labs(fs), 127n)
  +a4 = Nt.Nat.fits(65n+Sm.Funs.most(fs))
  +h2 = {Kt.and.r(a1, Bool.and(a2, Bool.and(a3, a4)), h) : {Bool.and(a2, Bool.and(a3, a4)) == True{} : Bool}}
  +h3 = {Kt.and.r(a2, Bool.and(a3, a4), h2) : {Bool.and(a3, a4) == True{} : Bool}}
  +r = So.Funs.room(fs)
  Sf.none.fits(Ws.Made(fs),
    (%Equal.sym(Nat, Lk.Obj.count(Ws.Made(fs)), List.length(&2, Ob.Body, Oj.Obj.bs(Ws.Made(fs))), count.bs(Ws.Made(fs))) : {Nat.is_le(_, 255n) == True{} : Bool};
      %Equal.sym(Nat, List.length(&2, Ob.Body, Oj.Obj.bs(Ws.Made(fs))), Nat.add(n, 0n), So.adds.count(fs, o)) : {Nat.is_le(_, 255n) == True{} : Bool};
      %Equal.sym(Nat, Nat.add(n, 0n), n, Kt.add.zero(n)) : {Nat.is_le(_, 255n) == True{} : Bool}; Kt.and.l(a1, Bool.and(a2, Bool.and(a3, a4)), h)),
    So.adds.low(fs, o, 32768, Kt.and.l(a2, Bool.and(a3, a4), h2), {==}),
    Kt.le.trans(Sc.Tabs.labs(Oj.Obj.tabs(Ws.Made(fs))), Nat.add(So.Funs.labs(fs), 0n), 127n, So.adds.labs(fs, o),
      (%Equal.sym(Nat, Nat.add(So.Funs.labs(fs), 0n), So.Funs.labs(fs), Kt.add.zero(So.Funs.labs(fs))) : {Nat.is_le(_, 127n) == True{} : Bool}; Kt.and.l(a3, a4, h3))),
    (%Equal.sym(Nat, So.Bodies.room(Oj.Obj.bs(Ws.Made(fs))), Nat.add(r, 0n), So.adds.room(fs, o)) : {Nt.Nat.fits(65n+_) == True{} : Bool};
      %Equal.sym(Nat, Nat.add(r, 0n), r, Kt.add.zero(r)) : {Nt.Nat.fits(65n+_) == True{} : Bool};
      Li.fits.le(65n+r, 65n+Sm.Funs.most(fs), funs.le(fs), Kt.and.r(a3, a4, h3))))

# Programs that end at once
# -------------------------

# the function that starts one, which ends with the status s
def Status.start(s: Nt.Wd) -> List<&2, Nt.Fun>:
  [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{s}}}]

# its functions, with the runtime rs
def Status.funs(rs: List<&2, Nt.Fun>, s: Nt.Wd) -> List<&2, Em.Body>:
  List.append(&2, Em.Body, Oj.Funs.put(rs), List.append(&2, Em.Body, Oj.Funs.put(Status.start(s)), Ws.Ends()))

def status.own(+rt: Ob.Obj, +s: Nt.Wd) -> {Lk.Runtime.with(rt, Status.start(s)) == Bd.Status.runtime(rt, s) : Ob.Obj}:
  {==}

def status.linked(+rt: Ob.Obj, +s: Nt.Wd) -> {Bd.Status.linked(rt, s) == Nu.Parts.linked(Bd.Status.runtime(rt, s), Nil{}) : Lk.Linked}:
  Wb.linked.eq(Bd.Status.linked(rt, s), Nu.Parts.linked(Bd.Status.runtime(rt, s), Nil{}), ({==}, ({==}, ({==}, ({==}, {==})))))

def status.bytes(+rt: Ob.Obj, +s: Nt.Wd) -> {Bd.Status.module(rt, s) == Lk.Linked.bytes(Bd.Status.linked(rt, s)) : List<&2, Word(8n)>}:
  {==}

# the runtime of a compile is small
def runtime.few(none: Bool) -> {Few(Status.funs(Rt.Runtime.funs(), Ss.Status.word(none))) == True{} : Bool}:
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

# FACT: the module that ends at once with s is that of its program. rs: the runtime
def own.module(+rs: List<&2, Nt.Fun>, +s: Nt.Wd, h: {Few(Status.funs(rs, s)) == True{} : Bool}) ->
  {Lk.Linked.module(Nu.Parts.linked(Bd.Status.runtime(Ob.Obj.of(rs), s), Nil{})) == Some{Bd.Status.module(Ob.Obj.of(rs), s)} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(List<&2, Word(8n)>, Bd.Status.module(Ob.Obj.of(rs), s), Lk.Linked.bytes(Bd.Status.linked(Ob.Obj.of(rs), s)), status.bytes(Ob.Obj.of(rs), s)) :
    {Lk.Linked.module(Nu.Parts.linked(Bd.Status.runtime(Ob.Obj.of(rs), s), Nil{})) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Lk.Linked, Bd.Status.linked(Ob.Obj.of(rs), s), Nu.Parts.linked(Bd.Status.runtime(Ob.Obj.of(rs), s), Nil{}), status.linked(Ob.Obj.of(rs), s)) :
    {Lk.Linked.module(Nu.Parts.linked(Bd.Status.runtime(Ob.Obj.of(rs), s), Nil{})) == Some{Lk.Linked.bytes(_)} : Maybe<&2, List<&2, Word(8n)>>}
  module.bytes(Nu.Parts.linked(Bd.Status.runtime(Ob.Obj.of(rs), s), Nil{}),
    (%status.own(Ob.Obj.of(rs), s) : {Lk.Linked.fits(Nu.Parts.linked(_, Nil{})) == True{} : Bool};
      %Ws.with.made(rs, Status.start(s)) : {Lk.Linked.fits(Nu.Parts.linked(_, Nil{})) == True{} : Bool}; made.fits(Status.funs(rs, s), h)))

# the program as Link and Select speak of it
def status.source(+none: Bool) -> {Ls.Source{Rt.Runtime.funs(), Status.start(Ss.Status.word(none)), Nil{}} == Ss.Status.source(none) : Ls.Source}:
  Se.source.same(Ls.Source{Rt.Runtime.funs(), Status.start(Ss.Status.word(none)), Nil{}}, Ss.Status.source(none), ({==}, ({==}, {==})))

def objs.nil() -> {Nil{} == Ls.Parts.objs(Nil{}) : List<&2, Nu.Part>}:
  {==}

# LAW
def Bp.module.status(none):
  +s = Ss.Status.word(none)
  +c = {Ls.Source{Rt.Runtime.funs(), Status.start(s), Nil{}} : Ls.Source}
  %status.source(none) : {Ls.Source.module(_) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %Wp.source.module(c) : {_ == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %Wp.source.linked(Rt.Runtime.funs(), Status.start(s), Nil{}) : {Lk.Linked.module(_) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %objs.nil() : {Lk.Linked.module(Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(Rt.Runtime.funs()), Status.start(s)), _)) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), s)} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Ob.Obj, Lk.Runtime.with(Ob.Obj.of(Rt.Runtime.funs()), Status.start(s)), Bd.Status.runtime(Ob.Obj.of(Rt.Runtime.funs()), s), status.own(Ob.Obj.of(Rt.Runtime.funs()), s)) :
    {Lk.Linked.module(Nu.Parts.linked(_, Nil{})) == Some{Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), s)} : Maybe<&2, List<&2, Word(8n)>>}
  own.module(Rt.Runtime.funs(), s, runtime.few(none))
