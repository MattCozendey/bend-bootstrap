# The way as a walk of the lane, with its forks
# =============================================
#
# LAW Track.law of ./lanes_hops_law.bend: each side that the lane does is a step of Track, and a turn that pushes a fork keeps the rule, which names its address.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/wait.bend as Wa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_follow.bend as F
import ./lanes_follow_swells.bend as Sw
import ./lanes_hops.bend as Ho
import ./lanes_hops_law.bend as Hl
import ./lanes_hops_more.bend as Hm
import ./lanes_hops_step.bend as Hq
import ./lanes_hops_turn.bend as Ht
import ./lanes_now.bend as N
import ./lanes_pushes.bend as Pu
import ./lanes_scans.bend as Sc
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Lows() -> Data:
  Maybe<&2, List<&2, U32>>

# What the walk does not say yet
# ------------------------------

def Made.end(e: R.End()) -> Bool:
  match e:
    case Some{Me.St{+ws, +m}}:
      Mo.Made(ws, m)
    case None{}:
      True{}

def Turn.made(+us: Tr.Vs(), +m: Mm.Buffers) -> Bool:
  Made.end(R.Run(Ma.Turn(), 0, 0, us, m))

# of each step that is a turn, as More.at of ./lanes_hops_more.bend
def Made.at(c: Md.Cfg, +most: U32) -> Data:
  match c:
    case Md.Cfg.on{+us, +m, +b, +r}:
      Gc.Alt({Mk.Cfg.mark(Md.Cfg.on{us, m, b, r}) == True{} : Bool}, Gc.Alt({Me.At(U32, us, Ma.Run(), 0) == Some{0} : Maybe<&2, U32>}, {Turn.made(F.Full(us, most), F.Sees(us, m, r, most)) == True{} : Bool}))
    case _:
      Unit

def All.made(n: Nat, +c: Md.Cfg, +most: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Made.at(c, most), All.made(p, Mk.Step(c, most), most))

# of each step of a path
def Made.law() -> Type:
  @+n: Nat -> @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+c: Md.Cfg -> Hl.Path(ev, q, ak, a, x, b, n, c) -> All.made(n, c, I.Env.most(ev))

# The fork of a turn
# ------------------

def has.fork(fs: Lows(), +zo: Ck.Rule, +hop: Bool, +lo: U32, +hi: Maybe<&2, U32>, h: Yes(Qr.Rule.has(Qr.Rule{fs, zo, hop}, lo))) -> Ho.Forked(fs, N.Half.of(Some{lo}, hi)):
  match fs hi:
    case None{} _:
      Unit{}
    case Some{+ls} None{}:
      {==}
    case Some{+ls} Some{_}:
      K.and.i(My.Among(ls, lo), True{}, h, {==})

def no.fork(fs: Lows()) -> Ho.Forked(fs, Nil{}):
  match fs:
    case None{}:
      Unit{}
    case Some{_}:
      {==}

def low.fork(x: Maybe<&2, U32>, +hi: Maybe<&2, U32>, +fs: Lows(), +zo: Ck.Rule, +hop: Bool, h: Yes(Qr.Low.has(Qr.Rule{fs, zo, hop}, x))) -> Ho.Forked(fs, N.Half.of(x, hi)):
  match x:
    case None{}:
      no.fork(fs)
    case Some{+lo}:
      has.fork(fs, zo, hop, lo, hi, h)

def fork.if(b: Bool, +ws: Tr.Vs(), +fs: Lows(), +zo: Ck.Rule, +hop: Bool, h: Yes(Bool.or(Bool.not(b), Qr.Low.has(Qr.Rule{fs, zo, hop}, Me.At(U32, ws, Ma.RL(), 0))))) -> Ho.Forked(fs, N.Half.if(b, ws)):
  match b:
    case True{}:
      low.fork(Me.At(U32, ws, Ma.RL(), 0), Me.At(U32, ws, Ma.RH(), 0), fs, zo, hop, h)
    case False{}:
      no.fork(fs)

# a machine that stops behind its turn has pushed the same fork
def shut.fine(short: Bool, ws: Tr.Vs(), +q: Qr.Rule, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, h: Yes(Qr.Cfg.fine(q, Su.Shut(short, Md.Cfg.on{ws, m, b, r})))) -> Yes(Qr.Vars.fine(q, ws, m)):
  match short ws:
    case False{} _:
      h
    case True{} Nil{}:
      h
    case True{} Con{_, _}:
      h

# the fork expression, of the operation, the kind of the pointer and the flags of its cell
def Test(+c: Maybe<&2, U32>, +k: Maybe<&2, U32>, +f: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, c, +n => Me.Bin.eval(Sh.Bin.eq{}, n, 49)), +x => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, k, +n => Me.Bin.eval(Sh.Bin.eq{}, n, 12)), +y => Maybe.bind(&2, U32, U32, f, z => Me.Bin.eval(Sh.Bin.and{}, y, z))), y => Me.Bin.eval(Sh.Bin.and{}, x, y)))

def Tested(+c: Maybe<&2, U32>, +k: Maybe<&2, U32>, +f: Maybe<&2, U32>) -> Bool:
  N.Turn.is_fork(Test(c, k, f))

def Sort(+ws: Tr.Vs(), +m: Mm.Buffers) -> Maybe<&2, U32>:
  Me.Exp.eval(Ma.Shr(Ma.V(Ma.RH()), 7), 0, ws, m)

def Flags(+ws: Tr.Vs(), +m: Mm.Buffers) -> Maybe<&2, U32>:
  Me.Exp.eval(G.Flags(Ma.V(Ma.RL())), 0, ws, m)

def is.test(+ws: Tr.Vs(), +m: Mm.Buffers, +u: Mm.Buffers) -> {Me.Exp.eval(N.Turn.forks(), 0, ws, u) == Test(Me.At(U32, ws, Ma.Code(), 0), Sort(ws, m), Flags(ws, u)) : Maybe<&2, U32>}:
  {==}

# what the first one is, the second one is too
def Same(f: Maybe<&2, U32>, +g: Maybe<&2, U32>) -> Data:
  match f:
    case None{}:
      Unit
    case Some{+z}:
      {g == Some{z} : Maybe<&2, U32>}

def reads.at(x: Maybe<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +lo: N.Longer(m, u, 1), +j: U32, +e: {Me.Read(m, 1, j) == x : Maybe<&2, U32>}) -> Same(x, Me.Read(u, 1, j)):
  match x:
    case None{}:
      Unit{}
    case Some{+z}:
      Sc.longer(1, m, u, lo, j, z, e)

def both.kinds(+n: U32, +f: Maybe<&2, U32>, +g: Maybe<&2, U32>, b: Bool, +e: {U32.is_eq(n, 12) == b : Bool}, h: Yes(Mo.Then(Mo.Is(Some{Me.Bit(U32.is_eq(n, 12))}, 1), Maybe.is_some(&2, U32, f))), +l: Same(f, g)) -> Gc.Alt({Tested(Some{49}, Some{n}, g) == False{} : Bool}, {f == g : Maybe<&2, U32>}):
  match f g b h l:
    case _ None{} False{} _ _:
      Inl{{==}}
    case _ Some{+z} False{} _ _:
      Inl{(%Equal.sym(Bool, U32.is_eq(n, 12), False{}, e) : {N.Turn.is_fork(Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Some{Me.Bit(_)}, +y => Maybe.bind(&2, U32, U32, Some{z}, z2 => Me.Bin.eval(Sh.Bin.and{}, y, z2))), y => Me.Bin.eval(Sh.Bin.and{}, 1, y))) == False{} : Bool};
        (%Equal.sym(U32, U32.and(0, z), 0, Wa.zero.and(z)) : {N.Turn.is_fork(Some{U32.and(1, _)}) == False{} : Bool}; {==}))}
    case None{} +g0 True{} +h0 _:
      K.ff(Gc.Alt({Tested(Some{49}, Some{n}, g0) == False{} : Bool}, {None{} == g0 : Maybe<&2, U32>}), (%e : Yes(Mo.Then(Mo.Is(Some{Me.Bit(_)}, 1), False{})); h0))
    case Some{+z} +g0 True{} _ +l0:
      Inr{Equal.sym(Maybe<&2, U32>, g0, Some{z}, l0)}

def both.codes(+n: U32, k: Maybe<&2, U32>, +f: Maybe<&2, U32>, +g: Maybe<&2, U32>, b: Bool, +e: {U32.is_eq(n, 49) == b : Bool}, h: Yes(Mo.Then(Mo.Op.same(Some{n}, Ma.Op.new{}) && Mo.Is(Maybe.bind(&2, U32, U32, k, +x => Me.Bin.eval(Sh.Bin.eq{}, x, 12)), 1), Maybe.is_some(&2, U32, f))), +l: Same(f, g)) ->
  Gc.Alt({Tested(Some{n}, k, g) == False{} : Bool}, {f == g : Maybe<&2, U32>}):
  match k b h:
    case +k0 False{} _:
      Inl{Pu.code.no(False{}, n, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, k0, +x => Me.Bin.eval(Sh.Bin.eq{}, x, 12)), +y => Maybe.bind(&2, U32, U32, g, z => Me.Bin.eval(Sh.Bin.and{}, y, z))), e, {==})}
    case None{} True{} _:
      Inl{(%Equal.sym(Bool, U32.is_eq(n, 49), True{}, e) : {N.Turn.is_fork(Maybe.bind(&2, U32, U32, Some{Me.Bit(_)}, +x => None{})) == False{} : Bool}; {==})}
    case Some{+x} True{} +h0:
      +en = {Q.eq.of(n, 49, e) : {n == 49 : U32}}
      %Equal.sym(U32, n, 49, en) : Gc.Alt({Tested(Some{_}, Some{x}, g) == False{} : Bool}, {f == g : Maybe<&2, U32>})
      both.kinds(x, f, g, U32.is_eq(x, 12), {==}, (%en : Yes(Mo.Then(Mo.Op.same(Some{_}, Ma.Op.new{}) && Mo.Is(Some{Me.Bit(U32.is_eq(x, 12))}, 1), Maybe.is_some(&2, U32, f))); h0), l)

# the turn pushes no fork, or both machines find the same flags
def both.flags(c: Maybe<&2, U32>, +k: Maybe<&2, U32>, +f: Maybe<&2, U32>, +g: Maybe<&2, U32>, h: Yes(Mo.Then(Mo.Op.same(c, Ma.Op.new{}) && Mo.Is(Maybe.bind(&2, U32, U32, k, +x => Me.Bin.eval(Sh.Bin.eq{}, x, 12)), 1), Maybe.is_some(&2, U32, f))), +l: Same(f, g)) -> Gc.Alt({Tested(c, k, g) == False{} : Bool}, {f == g : Maybe<&2, U32>}):
  match c:
    case None{}:
      Inl{{==}}
    case Some{+n}:
      both.codes(n, k, f, g, U32.is_eq(n, 49), {==}, h, l)

def reads(+ws: Tr.Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +lo: N.Longer(m, u, 1), x: Maybe<&2, U32>) -> Same(Maybe.bind(&2, U32, U32, x, j => Me.Read(m, 1, j)), Maybe.bind(&2, U32, U32, x, j => Me.Read(u, 1, j))):
  match x:
    case None{}:
      Unit{}
    case Some{+j}:
      reads.at(Me.Read(m, 1, j), m, u, lo, j, {==})

def fork.by(+ws: Tr.Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +q: Qr.Rule, h: Yes(Qr.Vars.fine(q, ws, m)), a: Gc.Alt({Tested(Me.At(U32, ws, Ma.Code(), 0), Sort(ws, m), Flags(ws, u)) == False{} : Bool}, {Flags(ws, m) == Flags(ws, u) : Maybe<&2, U32>})) ->
  Yes(Bool.or(Bool.not(N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, ws, u))), Qr.Low.has(q, Me.At(U32, ws, Ma.RL(), 0)))):
  match a:
    case Inl{+e}:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(N.Turn.forks(), 0, ws, u), Test(Me.At(U32, ws, Ma.Code(), 0), Sort(ws, m), Flags(ws, u)), is.test(ws, m, u)) : Yes(Bool.or(Bool.not(N.Turn.is_fork(_)), Qr.Low.has(q, Me.At(U32, ws, Ma.RL(), 0))))
      %Equal.sym(Bool, Tested(Me.At(U32, ws, Ma.Code(), 0), Sort(ws, m), Flags(ws, u)), False{}, e) : Yes(Bool.or(Bool.not(_), Qr.Low.has(q, Me.At(U32, ws, Ma.RL(), 0))))
      {==}
    case Inr{+e}:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(N.Turn.forks(), 0, ws, u), Test(Me.At(U32, ws, Ma.Code(), 0), Sort(ws, m), Flags(ws, u)), is.test(ws, m, u)) : Yes(Bool.or(Bool.not(N.Turn.is_fork(_)), Qr.Low.has(q, Me.At(U32, ws, Ma.RL(), 0))))
      %e : Yes(Bool.or(Bool.not(N.Turn.is_fork(Test(Me.At(U32, ws, Ma.Code(), 0), Sort(ws, m), _))), Qr.Low.has(q, Me.At(U32, ws, Ma.RL(), 0))))
      %is.test(ws, m, m) : Yes(Bool.or(Bool.not(N.Turn.is_fork(_)), Qr.Low.has(q, Me.At(U32, ws, Ma.RL(), 0))))
      %Pu.fork.same(Me.Exp.eval(N.Turn.forks(), 0, ws, m)) : Yes(Bool.or(Bool.not(_), Qr.Low.has(q, Me.At(U32, ws, Ma.RL(), 0))))
      h

def fork.fine(+ws: Tr.Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +q: Qr.Rule, +mk: Yes(Mo.Made(ws, m)), +lo: N.Longer(m, u, 1), h: Yes(Qr.Vars.fine(q, ws, m))) -> Yes(Bool.or(Bool.not(N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, ws, u))), Qr.Low.has(q, Me.At(U32, ws, Ma.RL(), 0)))):
  fork.by(ws, m, u, q, h, both.flags(Me.At(U32, ws, Ma.Code(), 0), Sort(ws, m), Flags(ws, m), Flags(ws, u), mk, reads(ws, m, u, lo, Me.Exp.eval(Ma.Add(Ma.Shr(Ma.V(Ma.RL()), 2), Ma.K(1)), 0, ws, m))))

def kept.at(+fs: Lows(), +zo: Ck.Rule, +hop: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +u: Mm.Buffers, +h1: S.Vars.has(us, Ma.Run(), 1), +mk: {Mk.Cfg.mark(Md.Cfg.on{us, m, 1n+b, r}) == False{} : Bool},
  +e: {Mk.Step(Md.Cfg.on{us, m, 1n+b, r}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}, +k: Yes(Kt.Step.kept(Qr.Rule{fs, zo, hop}, Md.Cfg.on{us, m, 1n+b, r}, most)), +ma: Yes(Mo.Made(ws, m2)), +lo: N.Longer(m2, u, 1)) -> Ho.Forked(fs, N.Turn.half(ws, u)):
  +q = {Qr.Rule{fs, zo, hop} : Qr.Rule}
  +d = Su.Step(Md.Cfg.on{us, m, 1n+b, r}, most)
  +vs = F.Full(us, most)
  +z = F.Sees(us, m, r, most)
  +es = {(%mk : {Bool.pick(Md.Cfg, _, Mk.Mark(Md.Cfg.on{us, m, 1n+b, r}), d) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}; e) : {d == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}}
  +g = {(%mk : Yes(Bool.pick(Bool, _, Mk.Mark.may(zo, Md.Cfg.on{us, m, 1n+b, r}, Mk.Mark(Md.Cfg.on{us, m, 1n+b, r})), Qr.Guard(q, Md.Cfg.on{us, m, 1n+b, r}, d, most))); k) : Yes(Qr.Guard(q, Md.Cfg.on{us, m, 1n, r}, d, most))}
  +g2 = {(%h1 : Yes(Qr.Run.fine(_, Qr.Asks.fine(us, m), Qr.Vars.may(q, Mk.Chosen(us, m, r), vs, z), q, d)); g) : Yes(Qr.Vars.may(q, Mk.Chosen(us, m, r), vs, z) && Qr.Cfg.fine(q, d))}
  fork.if(N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, ws, u)), ws, fs, zo, hop,
    fork.fine(ws, m2, u, q, ma, lo, shut.fine(Su.Short(us, most), ws, q, m2, b, r, (%es : Yes(Qr.Cfg.fine(q, _)); K.and.r(Qr.Vars.may(q, Mk.Chosen(us, m, r), vs, z), Qr.Cfg.fine(q, d), g2)))))

# a step of the lane, and its forks are at addresses that are in fs
def Did(+fs: Lows(), +a: Tr.Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Ho.Forked(fs, gs)))

def made.of(+us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +h1: S.Vars.has(us, Ma.Run(), 1), +mk: {Mk.Cfg.mark(Md.Cfg.on{us, m, b, r}) == False{} : Bool}, +run: {R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most)) == Some{Me.St{ws, m2}} : R.End()}, h: Made.at(Md.Cfg.on{us, m, b, r}, most)) -> Yes(Mo.Made(ws, m2)):
  match h:
    case Inl{+e}:
      K.ff(Yes(Mo.Made(ws, m2)), (%mk : {_ == True{} : Bool}; e))
    case Inr{Inl{+e}}:
      K.ff(Yes(Mo.Made(ws, m2)), (%K.some.inj(U32, 1, 0, (%h1 : {_ == Some{0} : Maybe<&2, U32>}; e)) : {U32.is_eq(_, 1) == True{} : Bool}; {==}))
    case Inr{Inr{+e}}:
      (%run : Yes(Made.end(_)); e)

def longer.of(short: Bool, +two: Nat, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +d1: S.Cpu, +u: Mm.Buffers, h: F.Meets(two, most, False{}, Su.Shut(short, Md.Cfg.on{ws, m2, b, r}), d1, u)) -> N.Longer(m2, u, 1):
  match short h:
    case True{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+lo, _}}}}}:
      lo
    case False{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+lo, _}}}}}:
      lo

def heeds.run(+waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, h: F.Heeds(waits, Md.Cfg.on{us, m, b, r})) -> S.Vars.has(us, Ma.Run(), 1):
  (_, (e, _)) = h
  e

def run.of(+two: Nat, +vs: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, h: N.Turned(two, vs, v, ws, u)) -> {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}:
  (_, e) = h
  e

def turned(+fs: Lows(), +zo: Ck.Rule, +hop: Bool, +two: Nat, +most: U32, +waits: Bool, c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +ec: {c == Md.Cfg.on{us, m, 1n+b, r} : Md.Cfg}, +tz: N.Turned(two, F.Full(us, most), F.Sees(us, m, r, most), ws, m2), ma: Made.at(c, most), me: F.Meets(two, most, False{}, Mk.Step(c, most), d1, u),
  hd: F.Heeds(waits, c), +es: {Mk.Step(c, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}, k: Yes(Kt.Step.kept(Qr.Rule{fs, zo, hop}, c, most))) -> Ho.Forked(fs, N.Turn.half(ws, u)):
  +hd1 = {(%ec : F.Heeds(waits, _); hd) : F.Heeds(waits, Md.Cfg.on{us, m, 1n+b, r})}
  +e1 = {(%ec : {Mk.Step(_, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}; es) : {Mk.Step(Md.Cfg.on{us, m, 1n+b, r}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}}
  +h1 = {heeds.run(waits, us, m, 1n+b, r, hd1) : S.Vars.has(us, Ma.Run(), 1)}
  +mk = {Ht.no.mark(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n+b, r}), us, m, b, r, most, ws, m2, r, e1) : {Mk.Cfg.mark(Md.Cfg.on{us, m, 1n+b, r}) == False{} : Bool}}
  +run = {run.of(two, F.Full(us, most), F.Sees(us, m, r, most), ws, m2, tz) : {R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most)) == Some{Me.St{ws, m2}} : R.End()}}
  kept.at(fs, zo, hop, us, m, b, r, most, ws, m2, u, h1, mk, e1, (%ec : Yes(Kt.Step.kept(Qr.Rule{fs, zo, hop}, _, most)); k), made.of(us, m, 1n+b, r, most, ws, m2, h1, mk, run, (%ec : Made.at(_, most); ma)), longer.of(Su.Short(us, most), two, most, ws, m2, b, r, d1, u, (%es : F.Meets(two, most, False{}, _, d1, u); me)))

def turn(+fs: Lows(), +zo: Ck.Rule, +hop: Bool, +two: Nat, +most: U32, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, t: F.Turn.both(two, most, c, d, v, d1, u), ma: Made.at(c, most), me: F.Meets(two, most, False{}, Mk.Step(c, most), d1, u), hd: F.Heeds(waits, c), k: Yes(Kt.Step.kept(Qr.Rule{fs, zo, hop}, c, most))) -> Did(fs, Tr.Act.turn{}, two, d, v, d1, u):
  (+us, (+m, (+b, (+r, (+ws, (+m2, ((+ec, +es), ((+f, +c1), ((+tz, +tv), _))))))))) = t
  (N.Turn.half(ws, u), ((F.Full(us, most), (ws, (f, (tv, (c1, {==}))))), turned(fs, zo, hop, two, most, waits, c, d, v, d1, u, us, m, b, r, ws, m2, ec, tz, ma, me, hd, es, k)))

# The steps together
# ------------------

def Goal(+fs: Lows(), +as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(N.Halfs(), hs => Gc.And(Tr.Track(as, two, d, v, d2, w, hs), Ho.Forked(fs, hs)))

def in.app(+ls: List<&2, U32>, gs: N.Halfs(), +ks: N.Halfs(), a: Yes(Ho.Forked.in(ls, gs)), +b: Yes(Ho.Forked.in(ls, ks))) -> Yes(Ho.Forked.in(ls, List.append(&2, N.Half, gs, ks))):
  match gs a:
    case Nil{} _:
      b
    case Con{N.Half{+lo, _}, +rest} +h:
      K.and.i(My.Among(ls, lo), Ho.Forked.in(ls, List.append(&2, N.Half, rest, ks)), K.and.l(My.Among(ls, lo), Ho.Forked.in(ls, rest), h), in.app(ls, rest, ks, K.and.r(My.Among(ls, lo), Ho.Forked.in(ls, rest), h), b))

def app(fs: Lows(), +gs: N.Halfs(), +ks: N.Halfs(), a: Ho.Forked(fs, gs), b: Ho.Forked(fs, ks)) -> Ho.Forked(fs, List.append(&2, N.Half, gs, ks)):
  match fs:
    case None{}:
      Unit{}
    case Some{+ls}:
      in.app(ls, gs, ks, a, b)

def on(+fs: Lows(), +a: Tr.Act, +as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, h: Did(fs, a, two, d, v, d1, u), g: Goal(fs, as, two, d1, u, d2, w)) -> Goal(fs, Con{a, as}, two, d, v, d2, w):
  (+gs, (+s, +f1)) = h
  (+ks, (+t, +f2)) = g
  (List.append(&2, N.Half, gs, ks), ((d1, (u, (gs, (ks, (s, ({==}, t)))))), app(fs, gs, ks, f1, f2)))

def put(+fs: Lows(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, h: N.Break.puts(v, u, two)) -> Did(fs, Tr.Act.host{u}, two, d, v, d, u):
  (Nil{}, ((({==}, ({==}, {==})), h), no.fork(fs)))

def bulk(+fs: Lows(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{})) -> Did(fs, Tr.Act.bulk{d1, u}, two, d, v, d1, u):
  (Nil{}, (h, no.fork(fs)))

def bulk.step(+two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: F.Bulk.both(two, most, c, d, v, d1, u)) -> Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (s, _)))))))))) = h
  s

def front.step(+two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: F.Front.both(two, most, c, d, v, d1, u)) -> Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}):
  (_, (s, _)) = h
  s

def end(+fs: Lows(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, e: {d2 == d : S.Cpu}, f: {w == v : Mm.Buffers}) -> Goal(fs, Nil{}, two, d, v, d2, w):
  (Nil{}, ((e, (f, {==})), no.fork(fs)))

# The clause comes from Turn.more
# ------------------------------

def ends(e: R.End(), +a: Mo.Asks, +vs: Tr.Vs(), +u: Mm.Buffers, h: {Mo.Ask.end(e, a, vs, u) == True{} : Bool}) -> {Made.end(e) == True{} : Bool}:
  match e:
    case None{}:
      {==}
    case Some{Me.St{+ws, +m}}:
      K.and.r(Mo.Ask(a, vs, u, ws, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u)), Mo.Made(ws, m), K.and.l(Mo.Ask(a, vs, u, ws, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u)) && Mo.Made(ws, m), Qr.Asks.fine(ws, m), h))

def more(inside: Bool, +ak: Mo.Asks, +us: Tr.Vs(), +m: Mm.Buffers, h: Hm.Turn.more(inside, ak, us, m)) -> {Mo.Turn.more(ak, us, m) == True{} : Bool}:
  match inside h:
    case True{} Tuple{a, _}:
      a
    case False{} a:
      a

def does(inside: Bool, +ak: Mo.Asks, +us: Tr.Vs(), +m: Mm.Buffers, +most: U32, h: Hm.Turn.does(inside, ak, us, m, most)) -> Hm.Turn.more(inside, ak, us, m):
  (a, _) = h
  a

def at(+inside: Bool, +ak: Mo.Asks, c: Md.Cfg, +most: U32, h: Hm.More.at(inside, ak, c, most)) -> Made.at(c, most):
  match c h:
    case Md.Cfg.on{_, _, _, _} Tuple{Inl{a}, _}:
      Inl{a}
    case Md.Cfg.on{_, _, _, _} Tuple{Inr{Inl{a}}, _}:
      Inr{Inl{a}}
    case Md.Cfg.on{+us, +m, +b, +r} Tuple{Inr{Inr{a}}, _}:
      Inr{Inr{ends(R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most)), ak, F.Full(us, most), F.Sees(us, m, r, most), more(inside, ak, F.Full(us, most), F.Sees(us, m, r, most), does(inside, ak, F.Full(us, most), F.Sees(us, m, r, most), most, a)))}}
    case Md.Cfg.bad{} _:
      Unit{}
    case Md.Cfg.end{_} _:
      Unit{}

def path(n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, h: Hm.Path(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c)) -> All.made(n, c, I.Env.most(ev)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+m) Inl{Tuple{Tuple{_, +mo}, +h1}}:
      (at(True{}, ak, c, I.Env.most(ev), mo), path(m, ak, nr, a, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)), h1))
    case 1n+(+m) Inr{Tuple{+p, Tuple{_, Tuple{+g, Tuple{+vs, Tuple{+t, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{_, +mo}, +h1}}}}}}}}}:
      (at(False{}, ak, c, I.Env.most(ev), mo), path(m, ak, nr, a, ev, p, g, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev)), h1))

def of.spot(+n: Nat, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, x: Ho.Spot, +b: Nt.Ins, +c: Md.Cfg, h: Hl.Path(ev, q, ak, a, x, b, n, c)) -> All.made(n, c, I.Env.most(ev)):
  match x:
    case Ho.Spot{+nf, +f, +us, +st, +oks}:
      path(n, ak, q, a, ev, nf, f, b, us, st, oks, c, h)

def made() -> Made.law():
  +n => +ev => +q => +ak => +a => +x => +b => +c => h => of.spot(n, ev, q, ak, a, x, b, c, h)

# the path of the lane's step: it keeps one of the two rules, and the path goes on
def Keeps(+nr: Ck.Rule, +c: Md.Cfg, +most: U32) -> Data:
  Hp.Ex(Bool, hop => Yes(Kt.Step.kept(Qr.Rule{Iq.Forks(nr), nr, hop}, c, most)))

def all(n: Nat, +nr: Ck.Rule, +c: Md.Cfg, +most: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Keeps(nr, c, most), all(p, nr, Mk.Step(c, most), most))

def keeps(n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, h: Hm.Path(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c)) -> all(n, nr, c, I.Env.most(ev)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+m) Inl{Tuple{Tuple{+k, _}, +h1}}:
      ((False{}, k), keeps(m, ak, nr, a, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)), h1))
    case 1n+(+m) Inr{Tuple{+p, Tuple{+how, Tuple{+g, Tuple{+vs, Tuple{+t, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{Tuple{_, Tuple{Tuple{_, +k}, _}}, _}, +h1}}}}}}}}}:
      ((True{}, k), keeps(m, ak, nr, a, ev, p, g, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev)), h1))

def turn.by(+nr: Ck.Rule, +two: Nat, +most: U32, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, t: F.Turn.both(two, most, c, d, v, d1, u), me: F.Meets(two, most, False{}, Mk.Step(c, most), d1, u), ma: Made.at(c, most), hd: F.Heeds(waits, c), k: Keeps(nr, c, most)) -> Did(Iq.Forks(nr), Tr.Act.turn{}, two, d, v, d1, u):
  (+hop, +h) = k
  turn(Iq.Forks(nr), nr, hop, two, most, waits, c, d, v, d1, u, t, ma, me, hd, h)

# LEMMA
def walk(ss: F.Sides(), +nr: Ck.Rule, +two: Nat, +most: U32, +waits: Bool, +la: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, ks: all(F.Model.steps(ss), nr, c, most), ms: All.made(F.Model.steps(ss), c, most), par: F.Par(ss, two, most, waits, la, c, d, v, c2, d2, w)) -> Goal(Iq.Forks(nr), F.Lane.acts(ss), two, d, v, d2, w):
  match ss ks ms par:
    case Nil{} _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{+e, +f}}}}:
      end(Iq.Forks(nr), two, d, v, d2, w, e, f)
    case Con{F.Side.turn{}, +rest} Tuple{+k, +ks1} Tuple{+ma, +ms1} Tuple{_, Tuple{+d1, Tuple{+u, Tuple{Tuple{Tuple{+t, +hd}, _}, +par1}}}}:
      on(Iq.Forks(nr), Tr.Act.turn{}, F.Lane.acts(rest), two, d, v, d1, u, d2, w, turn.by(nr, two, most, waits, c, d, v, d1, u, t, Sw.par.meets(rest, two, most, False{}, la, Mk.Step(c, most), d1, u, c2, d2, w, par1), ma, hd, k), walk(rest, nr, two, most, False{}, la, Mk.Step(c, most), d1, u, c2, d2, w, ks1, ms1, par1))
    case Con{F.Side.bulk{+d1, +u}, +rest} Tuple{_, +ks1} Tuple{_, +ms1} Tuple{_, Tuple{Tuple{+t, _}, +par1}}:
      on(Iq.Forks(nr), Tr.Act.bulk{d1, u}, F.Lane.acts(rest), two, d, v, d1, u, d2, w, bulk(Iq.Forks(nr), two, d, v, d1, u, bulk.step(two, most, c, d, v, d1, u, t)), walk(rest, nr, two, most, False{}, la, Mk.Step(c, most), d1, u, c2, d2, w, ks1, ms1, par1))
    case Con{F.Side.front{+d1, +u}, +rest} Tuple{_, +ks1} Tuple{_, +ms1} Tuple{_, Tuple{Tuple{+t, _}, +par1}}:
      on(Iq.Forks(nr), Tr.Act.bulk{d1, u}, F.Lane.acts(rest), two, d, v, d1, u, d2, w, bulk(Iq.Forks(nr), two, d, v, d1, u, front.step(two, most, c, d, v, d1, u, t)), walk(rest, nr, two, most, False{}, la, Mk.Step(c, most), d1, u, c2, d2, w, ks1, ms1, par1))
    case Con{F.Side.end{}, +rest} Tuple{_, +ks1} Tuple{_, +ms1} Tuple{_, Tuple{_, +par1}}:
      walk(rest, nr, two, most, waits, la, Mk.Step(c, most), d, v, c2, d2, w, ks1, ms1, par1)
    case Con{F.Side.ask{+u, _}, +rest} Tuple{_, +ks1} Tuple{_, +ms1} Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+bp, _}, _}, +par1}}}:
      on(Iq.Forks(nr), Tr.Act.host{u}, F.Lane.acts(rest), two, d, v, d, u, d2, w, put(Iq.Forks(nr), two, d, v, u, bp), walk(rest, nr, two, most, True{}, la, Mk.Step(c, most), d, u, c2, d2, w, ks1, ms1, par1))
    case Con{F.Side.rest{+u}, +rest} +ks1 +ms1 Tuple{_, Tuple{_, Tuple{+bp, +par1}}}:
      on(Iq.Forks(nr), Tr.Act.host{u}, F.Lane.acts(rest), two, d, v, d, u, d2, w, put(Iq.Forks(nr), two, d, v, u, bp), walk(rest, nr, two, most, waits, la, c, d, u, c2, d2, w, ks1, ms1, par1))

def spot(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, x: Ho.Spot, +b: Nt.Ins, +n: Nat, +c: Md.Cfg, h: Hl.Path(ev, q, ak, a, x, b, n, c)) -> all(n, q, c, I.Env.most(ev)):
  match x:
    case Ho.Spot{+nf, +f, +us, +st, +oks}:
      keeps(n, ak, q, a, ev, nf, f, b, us, st, oks, c, h)

def joined(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, j: Hl.Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w), made: Made.law()) -> Goal(Iq.Forks(q), bs, Hq.Two(ev), d, v, d2, w):
  (+ss, (+la, ((+e1, +e2), (+pa, ((_, +par), _))))) = j
  %e1 : Goal(Iq.Forks(q), _, Hq.Two(ev), d, v, d2, w)
  walk(ss, q, Hq.Two(ev), I.Env.most(ev), False{}, la, c, d, v, Mk.Steps(n, c, I.Env.most(ev)), d2, w, (%Equal.sym(Nat, F.Model.steps(ss), n, e2) : all(_, q, c, I.Env.most(ev)); spot(ev, q, ak, a, x, b, n, c, pa)), (%Equal.sym(Nat, F.Model.steps(ss), n, e2) : All.made(_, c, I.Env.most(ev)); made(n)(ev)(q)(ak)(a)(x)(b)(c)(pa)), par)

# LAW
def track() -> Hl.Track.law():
  +ev => +q => +ak => +a => +x => +b => +n => +bs => +c => +d => +v => +d2 => +w => j => _ => joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w, j, made())
