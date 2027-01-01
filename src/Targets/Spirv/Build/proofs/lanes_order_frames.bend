import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../../shared/word.bend as Wo
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/touched.bend as Td
import ../../Machine/proofs/wait.bend as Wa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_follow.bend as F
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_turns_order.bend as Oo
import Base

# The frames that the steps of the model make, and the forks of the lane beside them
# ==================================================================================
#
# Turn.half of ./lanes_now.bend reads the flags of the new frame in the memory. The lane may have pages that the model has not, so the flags may be there for the lane alone: then the lane pushes a fork and the model does not. So Frames names each new frame of the model, with flags
# or without, and reads no buffer. LEMMA forks: the forks that the lane pushes are some of them, in their order. LEMMA pushed: what holds of the order of the frames holds of the forks.

def Mu() -> Data:
  Maybe<&2, U32>

def Code() -> Sh.Exp:
  Ma.Eq(Ma.V(Ma.Code()), Ma.K(Ma.Op.number(Ma.Op.new{})))

def High() -> Sh.Exp:
  G.IsFrame(Ma.V(Ma.RH()))

def Vars.frame(+vs: List<&2, U32>, +m: Mm.Buffers) -> N.Halfs():
  N.Half.if(N.Turn.is_fork(Me.Exp.eval(Ma.And(Code(), High()), 0, vs, m)), vs)

def Cfg.frame(d: Md.Cfg) -> N.Halfs():
  match d:
    case Md.Cfg.on{+vs, +m, _, _}:
      Vars.frame(vs, m)
    case _:
      Nil{}

# after the turn from c to d. The end of a dispatch is no turn
def Run.frame(run: Mu(), +d: Md.Cfg) -> N.Halfs():
  match run:
    case Some{0}:
      Nil{}
    case Some{_}:
      Cfg.frame(d)
    case None{}:
      Nil{}

def Cfg.made(c: Md.Cfg, +d: Md.Cfg) -> N.Halfs():
  match c:
    case Md.Cfg.on{vs, _, _, _}:
      Run.frame(Me.At(U32, vs, 0, 0), d)
    case _:
      Nil{}

def One(+c: Md.Cfg, +most: U32) -> N.Halfs():
  Bool.pick(N.Halfs(), Mk.Cfg.mark(c), Nil{}, Cfg.made(c, Su.Step(c, most)))

# of the first k steps from c on, the first one first. At a mark the machine makes no cell
def Frames(k: Nat, +c: Md.Cfg, +most: U32) -> N.Halfs():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      List.append(&2, N.Half, One(c, most), Frames(p, Mk.Step(c, most), most))

# Some of a list, in its order
# ----------------------------

def Part(+gs: N.Halfs(), ks: N.Halfs()) -> Data:
  match ks:
    case Nil{}:
      {gs == Nil{} : N.Halfs()}
    case Con{+k, +rest}:
      Gc.Alt(Hp.Ex(N.Halfs(), g => Gc.And({gs == Con{k, g} : N.Halfs()}, Part(g, rest))), Part(gs, rest))

def part.nil(ks: N.Halfs()) -> Part(Nil{}, ks):
  match ks:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Inr{part.nil(rest)}

def part.same(ks: N.Halfs()) -> Part(ks, ks):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Inl{(rest, ({==}, part.same(rest)))}

def Cat(+gs: N.Halfs(), +ks: N.Halfs()) -> N.Halfs():
  List.append(&2, N.Half, gs, ks)

def part.cat(ks: N.Halfs(), +gs: N.Halfs(), +hs: N.Halfs(), +ls: N.Halfs(), h: Part(gs, ks), +t: Part(hs, ls)) -> Part(Cat(gs, hs), Cat(ks, ls)):
  match ks h:
    case Nil{} e:
      %Equal.sym(N.Halfs(), gs, Nil{}, e) : Part(Cat(_, hs), ls)
      t
    case Con{+k, +rest} Inl{Tuple{+g, Tuple{e, p}}}:
      %Equal.sym(N.Halfs(), gs, Con{k, g}, e) : Part(Cat(_, hs), Con{k, Cat(rest, ls)})
      Inl{(Cat(g, hs), ({==}, part.cat(rest, g, hs, ls, p, t)))}
    case Con{+k, +rest} Inr{p}:
      Inr{part.cat(rest, gs, hs, ls, p, t)}

def skip(gs: N.Halfs(), +a: Nat, +as: List<&2, Nat>, +n: Lr.Nums, h: Oo.Pushed(as, n, gs)) -> Oo.Pushed(Con{a, as}, n, gs):
  match gs h:
    case Nil{} _:
      Unit{}
    case Con{_, _} h:
      Inr{h}

# LEMMA: the order of a list is the order of each part
def pushed(as: List<&2, Nat>, +n: Lr.Nums, +ks: N.Halfs(), +gs: N.Halfs(), h: Oo.Pushed(as, n, ks), +p: Part(gs, ks)) -> Oo.Pushed(as, n, gs):
  match as ks h p:
    case Nil{} Nil{} _ e:
      %Equal.sym(N.Halfs(), gs, Nil{}, e) : Oo.Pushed(Nil{}, n, _)
      Unit{}
    case Nil{} Con{_, _} h _:
      Empty.absurd(Oo.Pushed(Nil{}, n, gs), h)
    case Con{+a, +rest} Nil{} _ e:
      %Equal.sym(N.Halfs(), gs, Nil{}, e) : Oo.Pushed(Con{a, rest}, n, _)
      Unit{}
    case Con{+a, +rest} Con{+k, +ks0} Inl{Tuple{at, h0}} Inl{Tuple{+g, Tuple{e, p0}}}:
      %Equal.sym(N.Halfs(), gs, Con{k, g}, e) : Oo.Pushed(Con{a, rest}, n, _)
      Inl{(at, pushed(rest, n, ks0, g, h0, p0))}
    case Con{+a, +rest} Con{+k, +ks0} Inl{Tuple{_, h0}} Inr{p0}:
      skip(gs, a, rest, n, pushed(rest, n, ks0, gs, h0, p0))
    case Con{+a, +rest} Con{+k, +ks0} Inr{h0} p0:
      skip(gs, a, rest, n, pushed(rest, n, Con{k, ks0}, gs, h0, p0))

# A turn: the frame and its flags
# -------------------------------

def Both(a: Mu(), +b: Mu()) -> Mu():
  Maybe.bind(&2, U32, U32, a, +i => Maybe.bind(&2, U32, U32, b, j => Me.Bin.eval(Sh.Bin.and{}, i, j)))

def Bits(x: Mu()) -> Data:
  Gc.Alt({x == None{} : Mu()}, Gc.Alt({x == Some{0} : Mu()}, {x == Some{1} : Mu()}))

def bits.if(b: Bool) -> Bits(Some{Me.Bit(b)}):
  match b:
    case True{}:
      Inr{Inr{{==}}}
    case False{}:
      Inr{Inl{{==}}}

def bits(x: Mu(), +c: U32) -> Bits(Maybe.bind(&2, U32, U32, x, +n => Maybe.bind(&2, U32, U32, Some{c}, k => Me.Bin.eval(Sh.Bin.eq{}, n, k)))):
  match x:
    case None{}:
      Inl{{==}}
    case Some{n}:
      bits.if(U32.is_eq(n, c))

def zero(x: Mu()) -> Gc.Alt({Both(Some{0}, x) == None{} : Mu()}, {Both(Some{0}, x) == Some{0} : Mu()}):
  match x:
    case None{}:
      Inl{{==}}
    case Some{+y}:
      Inr{Equal.cong(U32, Mu(), z => Some{z}, U32.and(0, y), 0, Wa.zero.and(y))}

def half.sub(z: Bool, +ws: List<&2, U32>) -> Part(N.Half.if(z, ws), N.Half.if(True{}, ws)):
  match z:
    case True{}:
      part.same(N.Half.if(True{}, ws))
    case False{}:
      part.nil(N.Half.if(True{}, ws))

def off(+x: Mu(), +ws: List<&2, U32>, +ks: N.Halfs(), h: Gc.Alt({x == None{} : Mu()}, {x == Some{0} : Mu()})) -> Part(N.Half.if(N.Turn.is_fork(x), ws), ks):
  match h:
    case Inl{e}:
      %Equal.sym(Mu(), x, None{}, e) : Part(N.Half.if(N.Turn.is_fork(_), ws), ks)
      part.nil(ks)
    case Inr{e}:
      %Equal.sym(Mu(), x, Some{0}, e) : Part(N.Half.if(N.Turn.is_fork(_), ws), ks)
      part.nil(ks)

def off.in(+x: Mu(), +ws: List<&2, U32>, +ks: N.Halfs(), h: Gc.Alt({x == None{} : Mu()}, {x == Some{0} : Mu()})) -> Part(N.Half.if(N.Turn.is_fork(Both(Some{1}, x)), ws), ks):
  match h:
    case Inl{e}:
      %Equal.sym(Mu(), x, None{}, e) : Part(N.Half.if(N.Turn.is_fork(Both(Some{1}, _)), ws), ks)
      part.nil(ks)
    case Inr{e}:
      %Equal.sym(Mu(), x, Some{0}, e) : Part(N.Half.if(N.Turn.is_fork(Both(Some{1}, _)), ws), ks)
      part.nil(ks)

def half.one(+b: Mu(), +f: Mu(), +ws: List<&2, U32>, tb: Bits(b)) -> Part(N.Half.if(N.Turn.is_fork(Both(Some{1}, Both(b, f))), ws), N.Half.if(N.Turn.is_fork(Both(Some{1}, b)), ws)):
  match tb:
    case Inl{e}:
      %Equal.sym(Mu(), b, None{}, e) : Part(N.Half.if(N.Turn.is_fork(Both(Some{1}, Both(_, f))), ws), N.Half.if(N.Turn.is_fork(Both(Some{1}, _)), ws))
      {==}
    case Inr{Inl{e}}:
      %Equal.sym(Mu(), b, Some{0}, e) : Part(N.Half.if(N.Turn.is_fork(Both(Some{1}, Both(_, f))), ws), N.Half.if(N.Turn.is_fork(Both(Some{1}, _)), ws))
      off.in(Both(Some{0}, f), ws, Nil{}, zero(f))
    case Inr{Inr{e}}:
      %Equal.sym(Mu(), b, Some{1}, e) : Part(N.Half.if(N.Turn.is_fork(Both(Some{1}, Both(_, f))), ws), N.Half.if(N.Turn.is_fork(Both(Some{1}, _)), ws))
      half.sub(N.Turn.is_fork(Both(Some{1}, Both(Some{1}, f))), ws)

def half.of(+a: Mu(), +b: Mu(), +f: Mu(), +ws: List<&2, U32>, ta: Bits(a), tb: Bits(b)) -> Part(N.Half.if(N.Turn.is_fork(Both(a, Both(b, f))), ws), N.Half.if(N.Turn.is_fork(Both(a, b)), ws)):
  match ta:
    case Inl{e}:
      %Equal.sym(Mu(), a, None{}, e) : Part(N.Half.if(N.Turn.is_fork(Both(_, Both(b, f))), ws), N.Half.if(N.Turn.is_fork(Both(_, b)), ws))
      {==}
    case Inr{Inl{e}}:
      %Equal.sym(Mu(), a, Some{0}, e) : Part(N.Half.if(N.Turn.is_fork(Both(_, Both(b, f))), ws), N.Half.if(N.Turn.is_fork(Both(_, b)), ws))
      off(Both(Some{0}, Both(b, f)), ws, N.Half.if(N.Turn.is_fork(Both(Some{0}, b)), ws), zero(Both(b, f)))
    case Inr{Inr{e}}:
      %Equal.sym(Mu(), a, Some{1}, e) : Part(N.Half.if(N.Turn.is_fork(Both(_, Both(b, f))), ws), N.Half.if(N.Turn.is_fork(Both(_, b)), ws))
      half.one(b, f, ws, tb)

# the fork behind a turn is its frame, or there is none
def half(+ws: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers) -> Part(N.Turn.half(ws, u), Vars.frame(ws, m)):
  half.of(Me.Exp.eval(Code(), 0, ws, u), Me.Exp.eval(High(), 0, ws, u), Me.Exp.eval(G.Flags(Ma.V(Ma.RL())), 0, ws, u), ws, bits(Me.At(U32, ws, Ma.Code(), 0), Ma.Op.number(Ma.Op.new{})), bits(Me.Exp.eval(Ma.Shr(Ma.V(Ma.RH()), 7), 0, ws, u), Wo.Kind.frame()))

# One step
# --------

def Of.if(ok: Bool, h: Mu(), l: Mu()) -> N.Halfs():
  match ok:
    case True{}:
      N.Half.of(l, h)
    case False{}:
      Nil{}

def of.is(ok: Bool, +ws: List<&2, U32>) -> {N.Half.if(ok, ws) == Of.if(ok, Me.At(U32, ws, Ma.RH(), 0), Me.At(U32, ws, Ma.RL(), 0)) : N.Halfs()}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

# a list whose variables Code, RH and RL are these
def Of(c: Mu(), +h: Mu(), +l: Mu()) -> N.Halfs():
  Of.if(N.Turn.is_fork(Both(Maybe.bind(&2, U32, U32, c, +n => Maybe.bind(&2, U32, U32, Some{Ma.Op.number(Ma.Op.new{})}, k => Me.Bin.eval(Sh.Bin.eq{}, n, k))),
    Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, h, +n => Maybe.bind(&2, U32, U32, Some{7}, k => Me.Bin.eval(Sh.Bin.shr{}, n, k))), +n => Maybe.bind(&2, U32, U32, Some{Wo.Kind.frame()}, k => Me.Bin.eval(Sh.Bin.eq{}, n, k))))), h, l)

def At(+ws: List<&2, U32>) -> N.Halfs():
  Of(Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, ws, Ma.RH(), 0), Me.At(U32, ws, Ma.RL(), 0))

def at(+ws: List<&2, U32>, +m: Mm.Buffers) -> {Vars.frame(ws, m) == At(ws) : N.Halfs()}:
  of.is(N.Turn.is_fork(Me.Exp.eval(Ma.And(Code(), High()), 0, ws, m)), ws)

# a turn stops the machine only in its variable Run
def stop(+ws: List<&2, U32>, +m: Mm.Buffers) -> {Vars.frame(Me.With(U32, ws, Ma.Run(), 0, 0), m) == Vars.frame(ws, m) : N.Halfs()}:
  +us = Me.With(U32, ws, Ma.Run(), 0, 0)
  +c = {Td.with.other(ws, Ma.Run(), Ma.Code(), 0, 0, {==}) : {Me.At(U32, us, Ma.Code(), 0) == Me.At(U32, ws, Ma.Code(), 0) : Mu()}}
  +h = {Td.with.other(ws, Ma.Run(), Ma.RH(), 0, 0, {==}) : {Me.At(U32, us, Ma.RH(), 0) == Me.At(U32, ws, Ma.RH(), 0) : Mu()}}
  +l = {Td.with.other(ws, Ma.Run(), Ma.RL(), 0, 0, {==}) : {Me.At(U32, us, Ma.RL(), 0) == Me.At(U32, ws, Ma.RL(), 0) : Mu()}}
  Equal.trans(N.Halfs(), Vars.frame(us, m), At(us), Vars.frame(ws, m), at(us, m), (%Equal.sym(N.Halfs(), Vars.frame(ws, m), At(ws), at(ws, m)) : {At(us) == _ : N.Halfs()};
    %Equal.sym(Mu(), Me.At(U32, us, Ma.Code(), 0), Me.At(U32, ws, Ma.Code(), 0), c) : {Of(_, Me.At(U32, us, Ma.RH(), 0), Me.At(U32, us, Ma.RL(), 0)) == At(ws) : N.Halfs()};
    %Equal.sym(Mu(), Me.At(U32, us, Ma.RH(), 0), Me.At(U32, ws, Ma.RH(), 0), h) : {Of(Me.At(U32, ws, Ma.Code(), 0), _, Me.At(U32, us, Ma.RL(), 0)) == At(ws) : N.Halfs()};
    %Equal.sym(Mu(), Me.At(U32, us, Ma.RL(), 0), Me.At(U32, ws, Ma.RL(), 0), l) : {Of(Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, ws, Ma.RH(), 0), _) == At(ws) : N.Halfs()};
    {==}))

def shut(short: Bool, +ws: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest) -> {Cfg.frame(Su.Shut(short, Md.Cfg.on{ws, m, b, r})) == Vars.frame(ws, m) : N.Halfs()}:
  match short:
    case True{}:
      stop(ws, m)
    case False{}:
      {==}

# No mark at a turn: a step with the cells counts no turn of the dispatch
def Left(c: Md.Cfg) -> Maybe<&2, Nat>:
  match c:
    case Md.Cfg.on{_, _, b, _}:
      Some{b}
    case _:
      None{}

def left.shut(short: Bool, +ws: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest) -> {Left(Su.Shut(short, Md.Cfg.on{ws, m, b, r})) == Some{b} : Maybe<&2, Nat>}:
  match short:
    case True{}:
      {==}
    case False{}:
      {==}

def succ.no(b: Nat, e: {Nat.is_eq(1n+b, b) == True{} : Bool}) -> Empty:
  match b:
    case 0n:
      K.ff(Empty, e)
    case 1n+p:
      succ.no(p, e)

def nat.same(b: Nat) -> {Nat.is_eq(b, b) == True{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+p:
      nat.same(p)

def other.nat(+b: Nat, e: {Some{1n+b} == Some{b} : Maybe<&2, Nat>}) -> Empty:
  +q = {K.some.inj(Nat, 1n+b, b, e) : {1n+b == b : Nat}}
  succ.no(b, (%Equal.sym(Nat, 1n+b, b, q) : {Nat.is_eq(_, b) == True{} : Bool}; nat.same(b)))

def none.nat(+b: Nat, e: {None{} == Some{b} : Maybe<&2, Nat>}) -> Empty:
  K.none.some(Nat, Empty, b, e)

def ends.no(x: Maybe<&2, Me.St>, +us: List<&2, U32>, +b: Nat, +r: Md.Rest, e: {Left(Mk.Ends(x, us, 1n+b, r)) == Some{b} : Maybe<&2, Nat>}) -> Empty:
  match x:
    case Some{Me.St{_, _}}:
      other.nat(b, e)
    case None{}:
      none.nat(b, e)

def mark.if(ok: Bool, +x: Maybe<&2, Me.St>, +us: List<&2, U32>, +b: Nat, +r: Md.Rest, e: {Left(Su.Turn.if(ok, Mk.Ends(x, us, 1n+b, r))) == Some{b} : Maybe<&2, Nat>}) -> Empty:
  match ok:
    case True{}:
      ends.no(x, us, b, r, e)
    case False{}:
      none.nat(b, e)

def mark.no(mk: Bool, +us: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +d: Md.Cfg, e: {Left(Bool.pick(Md.Cfg, mk, Mk.Mark(Md.Cfg.on{us, m, 1n+b, r}), d)) == Some{b} : Maybe<&2, Nat>}) -> {mk == False{} : Bool}:
  match mk:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, mark.if(Mk.Calm(Me.Read(m, 0, 0)), Mk.Turn(us, m), us, b, Mk.Taken(r), e))

# the frame of a turn of the model, from the variables us to ws
def one(+most: U32, +c: Md.Cfg, +us: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +ws: List<&2, U32>, +m2: Mm.Buffers, +ec: {c == Md.Cfg.on{us, m, 1n+b, r} : Md.Cfg}, +es: {Mk.Step(c, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}, +go: S.Vars.has(us, Ma.Run(), 1)) -> {One(c, most) == Vars.frame(ws, m2) : N.Halfs()}:
  +z : Md.Cfg = Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r})
  +c0 : Md.Cfg = Md.Cfg.on{us, m, 1n+b, r}
  +es0 = {(%ec : {Mk.Step(_, most) == z : Md.Cfg}; es) : {Mk.Step(c0, most) == z : Md.Cfg}}
  +no = {mark.no(Mk.Cfg.mark(c0), us, m, b, r, Su.Step(c0, most), Equal.trans(Maybe<&2, Nat>, Left(Mk.Step(c0, most)), Left(z), Some{b}, Equal.cong(Md.Cfg, Maybe<&2, Nat>, x => Left(x), Mk.Step(c0, most), z, es0), left.shut(Su.Short(us, most), ws, m2, b, r))) : {Mk.Cfg.mark(c0) == False{} : Bool}}
  +st = {(%no : {Bool.pick(Md.Cfg, _, Mk.Mark(c0), Su.Step(c0, most)) == z : Md.Cfg}; es0) : {Su.Step(c0, most) == z : Md.Cfg}}
  %Equal.sym(Md.Cfg, c, c0, ec) : {One(_, most) == Vars.frame(ws, m2) : N.Halfs()}
  %Equal.sym(Bool, Mk.Cfg.mark(c0), False{}, no) : {Bool.pick(N.Halfs(), _, Nil{}, Cfg.made(c0, Su.Step(c0, most))) == Vars.frame(ws, m2) : N.Halfs()}
  %Equal.sym(Md.Cfg, Su.Step(c0, most), z, st) : {Cfg.made(c0, _) == Vars.frame(ws, m2) : N.Halfs()}
  %Equal.sym(Mu(), Me.At(U32, us, 0, 0), Some{1}, go) : {Run.frame(_, z) == Vars.frame(ws, m2) : N.Halfs()}
  shut(Su.Short(us, most), ws, m2, b, r)

def heeds.run(+waits: Bool, +us: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, h: F.Heeds(waits, Md.Cfg.on{us, m, b, r})) -> S.Vars.has(us, Ma.Run(), 1):
  (_, (go, _)) = h
  go

def heeded(+waits: Bool, c: Md.Cfg, +us: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +ec: {c == Md.Cfg.on{us, m, b, r} : Md.Cfg}, h: F.Heeds(waits, c)) -> S.Vars.has(us, Ma.Run(), 1):
  heeds.run(waits, us, m, b, r, (%ec : F.Heeds(waits, _); h))

def turn.of(+two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +ws: List<&2, U32>, +m2: Mm.Buffers, e: {One(c, most) == Vars.frame(ws, m2) : N.Halfs()}, o: Tr.One(d1, u, N.Turn.half(ws, u), d2, w, gs)) ->
  Gc.And(Gc.And({d1 == d2 : S.Cpu}, {u == w : Mm.Buffers}), Part(gs, One(c, most))):
  (e1, (e2, +e3)) = o
  ((e1, e2), (%e3 : Part(_, One(c, most)); %Equal.sym(N.Halfs(), One(c, most), Vars.frame(ws, m2), e) : Part(N.Turn.half(ws, u), _); half(ws, u, m2)))

# the turn of the lane beside it pushes this frame, or nothing
def turn(+two: Nat, +most: U32, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +he: F.Heeds(waits, c), h: F.Turn.both(two, most, c, d, v, d1, u), t: Tr.Step(Tr.Act.turn{}, two, d, v, d2, w, gs)) -> Gc.And(Gc.And({d1 == d2 : S.Cpu}, {u == w : Mm.Buffers}), Part(gs, One(c, most))):
  (+us, (+m, (+b, (+r, (+ws, (+m2, ((+ec, +es), ((+fr, +cp), ((_, +ru), _))))))))) = h
  turn.of(two, most, c, d, v, d1, u, d2, w, gs, ws, m2, one(most, c, us, m, b, r, ws, m2, ec, es, heeded(waits, c, us, m, 1n+b, r, ec, he)), Tr.step.one(Tr.Act.turn{}, two, d, v, d1, u, N.Turn.half(ws, u), d2, w, gs, (F.Full(us, most), (ws, (fr, (ru, (cp, {==}))))), t))

# The way
# -------

def Sub(+ss: F.Sides(), +c: Md.Cfg, +most: U32, +hs: N.Halfs()) -> Data:
  Part(hs, Frames(F.Model.steps(ss), c, most))

def Ways(+ss: F.Sides(), +two: Nat, +most: U32, +last: Bool, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  @+waits: Bool -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+hs: N.Halfs() -> F.Par(ss, two, most, waits, last, c, d, v, c2, d2, w) -> Tr.Track(F.Lane.acts(ss), two, d, v, d2, w, hs) -> Sub(ss, c, most, hs)

def moved(+as: Tr.Acts(), +two: Nat, +a: S.Cpu, +x: Mm.Buffers, +b: S.Cpu, +y: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), e1: {a == b : S.Cpu}, e2: {x == y : Mm.Buffers}, t: Tr.Track(as, two, b, y, d2, w, ks)) -> Tr.Track(as, two, a, x, d2, w, ks):
  %Equal.sym(S.Cpu, a, b, e1) : Tr.Track(as, two, _, x, d2, w, ks)
  %Equal.sym(Mm.Buffers, x, y, e2) : Tr.Track(as, two, b, _, d2, w, ks)
  t

# both go on: gs are some of fs, and ks of the frames behind
def on(+hs: N.Halfs(), +gs: N.Halfs(), +ks: N.Halfs(), +fs: N.Halfs(), +ls: N.Halfs(), +e: {hs == Cat(gs, ks) : N.Halfs()}, p: Part(gs, fs), +q: Part(ks, ls)) -> Part(hs, Cat(fs, ls)):
  %Equal.sym(N.Halfs(), hs, Cat(gs, ks), e) : Part(_, Cat(fs, ls))
  part.cat(fs, gs, ks, ls, p, q)

def quiet(+gs: N.Halfs(), +fs: N.Halfs(), e: {gs == Nil{} : N.Halfs()}) -> Part(gs, fs):
  %Equal.sym(N.Halfs(), gs, Nil{}, e) : Part(_, fs)
  part.nil(fs)

def step.turn(+rest: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d1: S.Cpu, +u: Mm.Buffers, +e1: S.Cpu, +y: Mm.Buffers, +gs: N.Halfs(), +ks: N.Halfs(), +q: {hs == Cat(gs, ks) : N.Halfs()}, p: F.Par(rest, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w), t: Tr.Track(F.Lane.acts(rest), two, e1, y, d2, w, ks),
  go: Ways(rest, two, most, last, c2, d2, w), h: Gc.And(Gc.And({d1 == e1 : S.Cpu}, {u == y : Mm.Buffers}), Part(gs, One(c, most)))) -> Part(hs, Cat(One(c, most), Frames(F.Model.steps(rest), Mk.Step(c, most), most))):
  ((a, b), o) = h
  on(hs, gs, ks, One(c, most), Frames(F.Model.steps(rest), Mk.Step(c, most), most), q, o, go(False{})(Mk.Step(c, most))(d1)(u)(ks)(p)(moved(F.Lane.acts(rest), two, d1, u, e1, y, d2, w, ks, a, b, t)))

# an act of the lane that pushes nothing, beside a step of the model
def step.still(+rest: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d1: S.Cpu, +u: Mm.Buffers, +e1: S.Cpu, +y: Mm.Buffers, +gs: N.Halfs(), +ks: N.Halfs(), +wt: Bool, +q: {hs == Cat(gs, ks) : N.Halfs()}, p: F.Par(rest, two, most, wt, last, Mk.Step(c, most), d1, u, c2, d2, w), t: Tr.Track(F.Lane.acts(rest), two, e1, y, d2, w, ks),
  go: Ways(rest, two, most, last, c2, d2, w), h: Gc.And({e1 == d1 : S.Cpu}, Gc.And({y == u : Mm.Buffers}, {gs == Nil{} : N.Halfs()}))) -> Part(hs, Cat(One(c, most), Frames(F.Model.steps(rest), Mk.Step(c, most), most))):
  (a, (b, o)) = h
  on(hs, gs, ks, One(c, most), Frames(F.Model.steps(rest), Mk.Step(c, most), most), q, quiet(gs, One(c, most), o), go(wt)(Mk.Step(c, most))(d1)(u)(ks)(p)(moved(F.Lane.acts(rest), two, d1, u, e1, y, d2, w, ks, Equal.sym(S.Cpu, e1, d1, a), Equal.sym(Mm.Buffers, y, u, b), t)))

# the host beside no step of the model
def step.rest(+rest: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +u: Mm.Buffers, +e1: S.Cpu, +y: Mm.Buffers, +gs: N.Halfs(), +ks: N.Halfs(), +q: {hs == Cat(gs, ks) : N.Halfs()}, p: F.Par(rest, two, most, waits, last, c, d, u, c2, d2, w), t: Tr.Track(F.Lane.acts(rest), two, e1, y, d2, w, ks),
  go: Ways(rest, two, most, last, c2, d2, w), h: Gc.And({e1 == d : S.Cpu}, Gc.And({y == u : Mm.Buffers}, {gs == Nil{} : N.Halfs()}))) -> Part(hs, Frames(F.Model.steps(rest), c, most)):
  (a, (b, o)) = h
  on(hs, gs, ks, Nil{}, Frames(F.Model.steps(rest), c, most), q, o, go(waits)(c)(d)(u)(ks)(p)(moved(F.Lane.acts(rest), two, d, u, e1, y, d2, w, ks, Equal.sym(S.Cpu, e1, d, a), Equal.sym(Mm.Buffers, y, u, b), t)))

# LEMMA: the lane pushes some of the frames that the model makes beside it, in their order
def forks(ss: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: F.Par(ss, two, most, waits, last, c, d, v, c2, d2, w), t: Tr.Track(F.Lane.acts(ss), two, d, v, d2, w, hs)) -> Sub(ss, c, most, hs):
  match ss h t:
    case Nil{} _ Tuple{_, Tuple{_, e}}:
      e
    case Con{F.Side.turn{}, +rest} Tuple{_, Tuple{+d1, Tuple{+u, Tuple{Tuple{Tuple{b, +he}, _}, p}}}} Tuple{+e1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{s, Tuple{+q, tr}}}}}}:
      step.turn(rest, two, most, waits, last, c, d, v, c2, d2, w, hs, d1, u, e1, y, gs, ks, q, p, tr, +a1 => +a2 => +a3 => +a4 => +a5 => a6 => a7 => forks(rest, two, most, a1, last, a2, a3, a4, c2, d2, w, a5, a6, a7), turn(two, most, waits, c, d, v, d1, u, e1, y, gs, he, b, s))
    case Con{F.Side.bulk{+d1, +u}, +rest} Tuple{_, Tuple{_, p}} Tuple{+e1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{Tuple{s, _}, Tuple{+q, tr}}}}}}:
      step.still(rest, two, most, waits, last, c, d, v, c2, d2, w, hs, d1, u, e1, y, gs, ks, False{}, q, p, tr, +a1 => +a2 => +a3 => +a4 => +a5 => a6 => a7 => forks(rest, two, most, a1, last, a2, a3, a4, c2, d2, w, a5, a6, a7), s)
    case Con{F.Side.front{+d1, +u}, +rest} Tuple{_, Tuple{_, p}} Tuple{+e1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{Tuple{s, _}, Tuple{+q, tr}}}}}}:
      step.still(rest, two, most, waits, last, c, d, v, c2, d2, w, hs, d1, u, e1, y, gs, ks, False{}, q, p, tr, +a1 => +a2 => +a3 => +a4 => +a5 => a6 => a7 => forks(rest, two, most, a1, last, a2, a3, a4, c2, d2, w, a5, a6, a7), s)
    case Con{F.Side.end{}, +rest} Tuple{_, Tuple{_, p}} tr:
      on(hs, Nil{}, hs, One(c, most), Frames(F.Model.steps(rest), Mk.Step(c, most), most), {==}, part.nil(One(c, most)), forks(rest, two, most, waits, last, Mk.Step(c, most), d, v, c2, d2, w, hs, p, tr))
    case Con{F.Side.ask{+u, _}, +rest} Tuple{_, Tuple{_, Tuple{_, p}}} Tuple{+e1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{Tuple{s, _}, Tuple{+q, tr}}}}}}:
      step.still(rest, two, most, waits, last, c, d, v, c2, d2, w, hs, d, u, e1, y, gs, ks, True{}, q, p, tr, +a1 => +a2 => +a3 => +a4 => +a5 => a6 => a7 => forks(rest, two, most, a1, last, a2, a3, a4, c2, d2, w, a5, a6, a7), s)
    case Con{F.Side.rest{+u}, +rest} Tuple{_, Tuple{_, Tuple{_, p}}} Tuple{+e1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{Tuple{s, _}, Tuple{+q, tr}}}}}}:
      step.rest(rest, two, most, waits, last, c, d, v, c2, d2, w, hs, u, e1, y, gs, ks, q, p, tr, +a1 => +a2 => +a3 => +a4 => +a5 => a6 => a7 => forks(rest, two, most, a1, last, a2, a3, a4, c2, d2, w, a5, a6, a7), s)
