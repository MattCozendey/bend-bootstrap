# When a program does not fit, a host gets the plain one, or the status program
# =============================================================================

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/build.bend as Tb
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../edit.bend as Ed
import ../host.bend as Ho
import ../impl.bend as Lk
import ../spec.bend as Spc
import ./bytes_same.bend as St
import ./edit.bend as J
import ./first_fits.bend as Ff
import ./order.bend as Od

def Code() -> Data:
  Maybe<&2, List<&2, U32>>

def Bytes() -> Data:
  List<&2, Word(8n)>

# a program that is there has its header
def Headed(m: Code()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}}:
      Unit
    case Some{_}:
      {False{} == True{} : Bool}

def pick.headed(b: Bool, +w0: U32, +w1: U32, +w2: U32, +w3: U32, +w4: U32, +rest: List<&2, U32>) ->
  Headed(Bool.pick(Code(), b, Some{Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, rest}}}}}}, None{})):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def label.headed(ok: Bool, +all: Od.Fns(), +ps: Pl.Places, +ls: Lb.Labels, +n: U32, +lim: U32) ->
  Headed(Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code.if(ok, all, ps, ls, n), ws => Lk.Code.fit.in(ws, lim))):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      +rest = Lk.Bodies.link(all, ps, ls)
      pick.headed(Nat.is_le(5n+List.length(&2, U32, rest), U32.to_nat(lim)), U32.or(Ma.Op.number(Ma.Op.go{}), 1280), 0, 0, 6, U32.mul(2, n), rest)

def placed.headed(m: Maybe<&2, Pl.Places>, +all: Od.Fns(), +n: U32, +lim: U32) ->
  Headed(Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code.placed(m, all, n), ws => Lk.Code.fit.in(ws, lim))):
  match m:
    case None{}:
      Unit{}
    case Some{+ps}:
      +ls = Lk.Labels.of(all, Lb.Labels.none())
      label.headed(Lk.Labels.fit(ls), all, ps, ls, n, lim)

def go.headed(ok: Bool, +regs: List<&2, Nt.Wd>, +bs: Od.Fns(), +n: U32, +lim: U32) -> Headed(Lk.Program.code.go(ok, regs, bs, n, lim)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      +all : Od.Fns() = Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(n)), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}
      placed.headed(Lk.Bodies.unique(all, Pl.Places.none()), all, n, lim)

def box.headed(+bs: Od.Fns(), +most: U32) -> Headed(Lk.Program.code.box(Lk.Box{}, bs, most)):
  go.headed(Ff.Top.fits(bs, most), Lk.Box.regs(Lk.Box{}), bs, U32.from_nat(Lk.Bodies.top(bs, 8n)), Ff.Lim())

# The host
# --------

def Got(+ps: List<&2, Ed.Patch>, +h: Ho.Host) -> Bytes():
  Ho.Host.bytes(Ho.Host.applies(ps, h))

# a host with the patches of a program has its bytes
def code.got(ws: List<&2, U32>, +h: Ho.Host, e: Headed(Some{ws})) -> {Got(Ed.Code.patches(Lk.Box{}, ws), h) == C.Code.bytes.box(Lk.Box{}, ws) : Bytes()}:
  match ws:
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+f, +rest}}}}}:
      +code : List<&2, U32> = Con{a, Con{b, Con{c, Con{d, Con{f, rest}}}}}
      Equal.trans(Bytes(), Got(Ed.Code.patches(Lk.Box{}, code), h), Spc.Code.bytes.box(Lk.Box{}, code), C.Code.bytes.box(Lk.Box{}, code),
        K.p2.snd({Ho.Host.code(Ho.Host.applies(Ed.Code.patches(Lk.Box{}, code), h)) == code : List<&2, U32>}, {Got(Ed.Code.patches(Lk.Box{}, code), h) == Spc.Code.bytes.box(Lk.Box{}, code) : Bytes()},
          J.code.patches.sound(Lk.Box{}, a, b, c, d, f, rest, h)), St.code.bytes.box.same(Lk.Box{}, code))
    case Nil{}:
      K.ff({Got(Ed.Code.patches(Lk.Box{}, Nil{}), h) == C.Code.bytes.box(Lk.Box{}, Nil{}) : Bytes()}, e)
    case Con{+a, Nil{}}:
      K.ff({Got(Ed.Code.patches(Lk.Box{}, [a]), h) == C.Code.bytes.box(Lk.Box{}, [a]) : Bytes()}, e)
    case Con{+a, Con{+b, Nil{}}}:
      K.ff({Got(Ed.Code.patches(Lk.Box{}, [a, b]), h) == C.Code.bytes.box(Lk.Box{}, [a, b]) : Bytes()}, e)
    case Con{+a, Con{+b, Con{+c, Nil{}}}}:
      K.ff({Got(Ed.Code.patches(Lk.Box{}, [a, b, c]), h) == C.Code.bytes.box(Lk.Box{}, [a, b, c]) : Bytes()}, e)
    case Con{+a, Con{+b, Con{+c, Con{+d, Nil{}}}}}:
      K.ff({Got(Ed.Code.patches(Lk.Box{}, [a, b, c, d]), h) == C.Code.bytes.box(Lk.Box{}, [a, b, c, d]) : Bytes()}, e)

def Sent(m: Code()) -> Maybe<&2, Bytes()>:
  Maybe.map(&2, List<&2, U32>, Bytes(), ws => C.Code.bytes.box(Lk.Box{}, ws), m)

# the patches of the last program that is there
def Last(m: Code(), n: Code()) -> List<&2, Ed.Patch>:
  match m:
    case Some{ws}:
      Ed.Code.patches(Lk.Box{}, ws)
    case None{}:
      Ed.Code.patches(Lk.Box{}, Maybe.default(&2, List<&2, U32>, n, Nil{}))

def last.got(m: Code(), n: Code(), +h: Ho.Host, hm: Headed(m), hn: Headed(n), e: {Maybe.is_some(&2, List<&2, U32>, n) == True{} : Bool}) ->
  {Got(Last(m, n), h) == Maybe.default(&2, Bytes(), Sent(m), Maybe.default(&2, Bytes(), Sent(n), Nil{})) : Bytes()}:
  match m n:
    case Some{+ws} _:
      code.got(ws, h, hm)
    case None{} Some{+ws}:
      code.got(ws, h, hn)
    case None{} None{}:
      K.ff({Got(Ed.Code.patches(Lk.Box{}, Nil{}), h) == Nil{} : Bytes()}, e)

# The status program
# ------------------

def funs.app(fs: List<&2, Nt.Fun>, +r: Od.Fns()) -> {Od.Cat(C.Obj.of(fs), r) == C.Funs.bodies(fs, r) : Od.Fns()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(Od.Fns(), Od.Fns(), l => Con{Cd.Fun.body(f), l}, Od.Cat(C.Obj.of(rest), r), C.Funs.bodies(rest, r), funs.app(rest, r))

def Status(+rs: List<&2, Nt.Fun>) -> Code():
  Lk.Program.code.box(Lk.Box{}, C.Funs.bodies(rs, C.Obj.of(Tb.Status.funs(Nt.Status.memory()))), C.Locals.few())

# The plain program
# -----------------

def plain.last(m: Code(), +rt: Od.Fns()) ->
  {Ed.Plain.of(m, Lk.Box{}, rt) == Last(m, Lk.Program.code.box(Lk.Box{}, Od.Cat(rt, C.Obj.of(Tb.Status.funs(Nt.Status.memory()))), C.Locals.few())) : List<&2, Ed.Patch>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def Plain(+rs: List<&2, Nt.Fun>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> Code():
  Lk.Program.code.box(Lk.Box{}, C.Book.bodies.of(rs, ds, kn), C.Locals.most.of(Lk.Box{}))

def ladder(+rs: List<&2, Nt.Fun>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +h: Ho.Host, e: {Maybe.is_some(&2, List<&2, U32>, Status(rs)) == True{} : Bool}) ->
  {Got(Ed.Plain.of(Lk.Program.code.box(Lk.Box{}, C.Start.bodies(Od.Cat(C.Obj.of(rs), C.Obj.of(Bd.Start.funs(kn))), Bd.Book{ds, kn}), C.Locals.most.of(Lk.Box{})), Lk.Box{}, C.Obj.of(rs)), h) ==
    Maybe.default(&2, Bytes(), Sent(Plain(rs, ds, kn)), Maybe.default(&2, Bytes(), Sent(Status(rs)), Nil{})) : Bytes()}:
  +x = C.Obj.of(Bd.Start.funs(kn))
  +y = C.Obj.of(Tb.Status.funs(Nt.Status.memory()))
  +rt = C.Obj.of(rs)
  +end = Maybe.default(&2, Bytes(), Sent(Plain(rs, ds, kn)), Maybe.default(&2, Bytes(), Sent(Status(rs)), Nil{}))
  %Equal.sym(Od.Fns(), Od.Cat(rt, x), C.Funs.bodies(rs, x), funs.app(rs, x)) :
    {Got(Ed.Plain.of(Lk.Program.code.box(Lk.Box{}, C.Start.bodies(_, Bd.Book{ds, kn}), C.Locals.most.of(Lk.Box{})), Lk.Box{}, rt), h) == end : Bytes()}
  %Equal.sym(List<&2, Ed.Patch>, Ed.Plain.of(Plain(rs, ds, kn), Lk.Box{}, rt), Last(Plain(rs, ds, kn), Lk.Program.code.box(Lk.Box{}, Od.Cat(rt, y), C.Locals.few())), plain.last(Plain(rs, ds, kn), rt)) :
    {Got(_, h) == end : Bytes()}
  %Equal.sym(Od.Fns(), Od.Cat(rt, y), C.Funs.bodies(rs, y), funs.app(rs, y)) : {Got(Last(Plain(rs, ds, kn), Lk.Program.code.box(Lk.Box{}, _, C.Locals.few())), h) == end : Bytes()}
  last.got(Plain(rs, ds, kn), Status(rs), h, box.headed(C.Book.bodies.of(rs, ds, kn), C.Locals.most.of(Lk.Box{})), box.headed(C.Funs.bodies(rs, y), C.Locals.few()), e)
