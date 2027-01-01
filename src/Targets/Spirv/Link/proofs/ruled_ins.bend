import Base
import ./valid.bend as Va
import ../../../../Shared/proofs/max.bend as Mx
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./step.bend as Sp
import ./contracts.bend as Ic
import ./rel.bend as Re
import ./alike.bend as Al
import ./frames.bend as Fr
import ./block.bend as Bl
import ./nums.bend as Ln
import ./ruled_host_step.bend as Hsq
import ./exp.bend as Ex
import ./ruled_exp.bend as Exq
import ./cells.bend as Ce
import ./grow.bend as Gw
import ./control.bend as Ct
import ./session.bend as Ss
import ./ins_step.bend as Is
import ./ruled_ins_step.bend as Isq
import ./ruled_lead.bend as Ldq
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ./layout.bend as Ly
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/proofs/checked_at.bend as Cat
import ../../Machine/proofs/host/rule.bend as Qr
import ./ruled_ops.bend as Qo
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_plain.bend as Cp
import ../../Machine/proofs/may.bend as My
import ./ins.bend as Own
import ./ruled_keep.bend as Kq

# Generated from ins.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

# the rule for the machine: the addresses of the forks as low halves of pointers
def Lows(as: List<&2, Nat>) -> List<&2, U32>:
  match as:
    case Nil{}:
      Nil{}
    case Con{+a, rest}:
      Con{Cd.Low8(a), Lows(rest)}

def Forks(nr: Ck.Rule) -> Maybe<&2, List<&2, U32>>:
  match nr:
    case Ck.Rule{_, _, _, _, Some{as}, _}:
      Some{Lows(as)}
    case Ck.Rule{_, _, _, _, None{}, _}:
      None{}

# the rule of the turns inside the body of a function: none of them goes to a function at the depth 1
def Host(+nr: Ck.Rule) -> Qr.Rule:
  Qr.Rule{Forks(nr), nr, False{}}

# and the rule of the turn that goes there
def Hop(+nr: Ck.Rule) -> Qr.Rule:
  Qr.Rule{Forks(nr), nr, True{}}

# the functions of the collector that have a mark, and those that Rt.scan calls, are the ones of the runtime
def Runs(+fs: List<&2, Nt.Fun>) -> Data:
  K.P2(K.P2({Nt.Fun.find(fs, Nt.Fn.rt{9n}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}, K.P2({Nt.Fun.find(fs, Nt.Fn.rt{10n}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}, {Nt.Fun.find(fs, Nt.Fn.rt{103n}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>})),
    K.P2({Nt.Fun.find(fs, Nt.Fn.rt{11n}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, {Nt.Fun.find(fs, Nt.Fn.rt{12n}) == Some{Nt.Fun{Nt.Fn.rt{12n}, 2n, Rl.Slide.code()}} : Maybe<&2, Nt.Fun>}))

# the rule asks about the marks, and the program has these functions
def Ask(+nr: Ck.Rule, +fs: List<&2, Nt.Fun>) -> Data:
  K.P2({Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}, Runs(fs))

def ask.mark(+nr: Ck.Rule, +fs: List<&2, Nt.Fun>, h: Ask(nr, fs)) -> {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}:
  (a, _) = h
  a

def ask.has(+nr: Ck.Rule, +fs: List<&2, Nt.Fun>, h: Ask(nr, fs)) -> Runs(fs):
  (_, a) = h
  a

# The premises of a run: those of the link without a rule; no cell is half moved; the rule asks about the marks; and a callee is not at the depth 1, where a jump would go to the next function of a call (Qr.Rule.hops)
def EnvOk(+nr: Ck.Rule, +ev: Own.Env, +cl: Own.Cal, +m: Mm.Buffers, +d: Nat) -> Data:
  K.P2(Own.EnvOk(ev, cl, m, d), K.P2(Kq.Done(m), K.P2(Ask(nr, Own.Env.fs(ev)), Li.Le(1n, Own.Cal.sp(cl)))))

def eo.of(+nr: Ck.Rule, +ev: Own.Env, +cl: Own.Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(nr, ev, cl, m, d)) -> Own.EnvOk(ev, cl, m, d):
  (a, _) = eo
  a

def eo.done(+nr: Ck.Rule, +ev: Own.Env, +cl: Own.Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(nr, ev, cl, m, d)) -> Kq.Done(m):
  (_, (a, _)) = eo
  a

def eo.marks(+nr: Ck.Rule, +ev: Own.Env, +cl: Own.Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(nr, ev, cl, m, d)) -> Ask(nr, Own.Env.fs(ev)):
  (_, (_, (a, _))) = eo
  a

def eo.low(+nr: Ck.Rule, +ev: Own.Env, +cl: Own.Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(nr, ev, cl, m, d)) -> Li.Le(1n, Own.Cal.sp(cl)):
  (_, (_, (_, a))) = eo
  a

# LEMMA
def low.not(s: Nat, h: Li.Le(1n, s), g: Li.Le(s, 15n)) -> {Bool.not(U32.is_eq(U32.from_nat(1n+s), 1)) == True{} : Bool}:
  match s h g:
    case 0n h0 _:
      K.ff({Bool.not(U32.is_eq(U32.from_nat(1n), 1)) == True{} : Bool}, h0)
    case 1n _ _:
      {==}
    case 2n _ _:
      {==}
    case 3n _ _:
      {==}
    case 4n _ _:
      {==}
    case 5n _ _:
      {==}
    case 6n _ _:
      {==}
    case 7n _ _:
      {==}
    case 8n _ _:
      {==}
    case 9n _ _:
      {==}
    case 10n _ _:
      {==}
    case 11n _ _:
      {==}
    case 12n _ _:
      {==}
    case 13n _ _:
      {==}
    case 14n _ _:
      {==}
    case 15n _ _:
      {==}
    case 16n+p _ g0:
      K.ff({Bool.not(U32.is_eq(U32.from_nat(17n+p), 1)) == True{} : Bool}, g0)

def eo.jumps(+nr: Ck.Rule, +ev: Own.Env, +cl: Own.Cal, +m: Mm.Buffers, +d: Nat, +eo: EnvOk(nr, ev, cl, m, d)) -> {Bool.not(U32.is_eq(U32.from_nat(1n+Own.Cal.sp(cl)), 1)) == True{} : Bool}:
  low.not(Own.Cal.sp(cl), eo.low(nr, ev, cl, m, d, eo),
    Li.le([d, Own.Cal.sp(cl)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{15n}}], Li.E.v{1n}, Li.E.k{15n}, (Own.env_ok.hd_sp(ev, cl, m, d, eo.of(nr, ev, cl, m, d, eo)), Unit{}), {==}))

def eo.same3(+nr: Ck.Rule, +ev: Own.Env, +cl: Own.Cal, +m: Mm.Buffers, +m1: Mm.Buffers, +d: Nat, +s3: Kq.Same3(m, m1), eo: EnvOk(nr, ev, cl, m, d)) -> EnvOk(nr, ev, cl, m1, d):
  (a, (b, c)) = eo
  (Own.env_ok.same3(ev, cl, m, m1, d, Kq.code(m, m1, s3), a), (Kq.done(m, m1, s3, b), c))

# the marks are those of Rt.scan and of Rt.slide
def bulk.rt(u: Nat) -> {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == Ck.Is.bulk(Nt.Fn.rt{u}) : Bool}:
  match u:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n+v:
      {==}

# a function that such a rule lets run has no mark
def bulk.at(f: Nt.Fn) -> {Ly.Fn.is_bulk(f) == Ck.Is.bulk(f) : Bool}:
  match f:
    case Nt.Fn.rt{u}:
      bulk.rt(u)
    case Nt.Fn.def{a, b, c}:
      {==}

def marked.is(nr: Ck.Rule, +f: Nt.Fn, h: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}) -> {Ck.Marked(nr, f) == Ly.Fn.is_bulk(f) : Bool}:
  match nr h:
    case Ck.Rule{_, _, _, _, _, True{}} _:
      Equal.sym(Bool, Ly.Fn.is_bulk(f), Ck.Is.bulk(f), bulk.at(f))
    case Ck.Rule{_, _, _, _, _, False{}} x:
      K.ff({False{} == Ly.Fn.is_bulk(f) : Bool}, x)

def plain.if(b: Bool, +x: Maybe<&2, Nt.Fun>, +y: Nt.Fun, h: {Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, x) == Some{y} : Maybe<&2, Nt.Fun>}) -> {b == False{} : Bool}:
  match b h:
    case True{} x0:
      K.none.some(Nt.Fun, {True{} == False{} : Bool}, y, x0)
    case False{} _:
      {==}

def plain.no(+nr: Ck.Rule, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +y: Nt.Fun, +m: Ask(nr, fs), h: {Ck.Plain.find(nr, fs, f) == Some{y} : Maybe<&2, Nt.Fun>}) -> {Ly.Fn.is_bulk(f) == False{} : Bool}:
  Equal.trans(Bool, Ly.Fn.is_bulk(f), Ck.Marked(nr, f), False{}, Equal.sym(Bool, Ck.Marked(nr, f), Ly.Fn.is_bulk(f), marked.is(nr, f, ask.mark(nr, fs, m))), plain.if(Ck.Marked(nr, f), Nt.Fun.find(fs, f), y, h))

# The steps of a run
# ------------------

# hp: as many as a call of a function with a mark may take
# of a call, when p more of them may be in each other
def BoundPrev(+hp: Nat, nf: Nat, +fs: List<&2, Nt.Fun>) -> Nat:
  match nf:
    case 0n: 0n
    case 1n+p: Nat.add(Own.MaxFunBound.go(fs, BoundPrev(hp, p, fs)), hp)

def CalBound(+hp: Nat, +p: Nat, +fs: List<&2, Nt.Fun>) -> Nat:
  BoundPrev(hp, 1n+p, fs)

def InsBound(+hp: Nat, +nf: Nat, c: Nt.Ins, +fs: List<&2, Nt.Fun>) -> Nat:
  Own.InsBound.go(c, BoundPrev(hp, nf, fs))

def fn.bound.find(+hp: Nat, +nf: Nat, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +f0: Nt.Fn, +ar0: Nat, +body0: Nt.Ins, hfind: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f0, ar0, body0}} : Maybe<&2, Nt.Fun>}) -> L.Le(InsBound(hp, nf, body0, fs), CalBound(hp, nf, fs)):
  +a = Own.MaxFunBound.go(fs, BoundPrev(hp, nf, fs))
  K.le.trans(InsBound(hp, nf, body0, fs), a, Nat.add(a, hp), Own.max_fun_bound.find(fs, f, f0, ar0, body0, BoundPrev(hp, nf, fs), hfind), K.le.add(a, hp))

def among.if(b: Bool, +o: Bool, +c: Bool, +a: Nat, +h: Nat, +eb: {Nat.is_eq(a, h) == b : Bool}, +e: {(b || o) == True{} : Bool}, r: {o == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(U32.is_eq(Cd.Low8(a), Cd.Low8(h)), c) == True{} : Bool}:
  match b:
    case True{}:
      %K.eq.nat(a, h, eb) : {Bool.or(U32.is_eq(Cd.Low8(a), Cd.Low8(_)), c) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(Cd.Low8(a), Cd.Low8(a)), True{}, Q.eq.same(Cd.Low8(a))) : {Bool.or(_, c) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, c, True{}, r(e)) : {Bool.or(U32.is_eq(Cd.Low8(a), Cd.Low8(h)), _) == True{} : Bool}
      K.or.t(U32.is_eq(Cd.Low8(a), Cd.Low8(h)))

def among(as: List<&2, Nat>, +h: Nat, e: {Ck.Among(as, h) == True{} : Bool}) -> {My.Among(Lows(as), Cd.Low8(h)) == True{} : Bool}:
  match as e:
    case Nil{} o:
      o
    case Con{+a, +rest} +o:
      among.if(Nat.is_eq(a, h), Ck.Among(rest, h), My.Among(Lows(rest), Cd.Low8(h)), a, h, {==}, o, r => among(rest, h, r))

# a cell that the rule of the run allows is one that the rule for the machine allows
def cell.host(+nr: Ck.Rule, +t: Nt.Cell, +h: Nat, e: {Ck.Fork.ok(nr, t, h) == True{} : Bool}) -> {Qo.Cell.ok(Host(nr), t, h) == True{} : Bool}:
  match nr t e:
    case Ck.Rule{_, _, _, _, Some{+as}, _} Nt.Cell.frame{} o:
      among(as, h, o)
    case Ck.Rule{_, _, _, _, None{}, _} Nt.Cell.frame{} _:
      {==}
    case Ck.Rule{_, _, _, _, _, _} Nt.Cell.ctor{_, _} _:
      {==}
    case Ck.Rule{_, _, _, _, _, _} Nt.Cell.pair{_} _:
      {==}
    case Ck.Rule{_, _, _, _, _, _} Nt.Cell.con{} _:
      {==}
    case Ck.Rule{_, _, _, _, _, _} Nt.Cell.fun{} _:
      {==}
    case Ck.Rule{_, _, _, _, _, _} Nt.Cell.exp{} _:
      {==}

# an expression that has a value under the rule has it without the rule
def plain(+nr: Ck.Rule, +e: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd, +h: {Ck.Exp.run(nr, e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}:
  Cp.use(Nt.Wd, Ck.Exp.run(nr, e, vs, ws, gs, pg), Nt.Exp.run(e, vs, ws, gs, pg), w, Cp.exp(e, nr, vs, ws, gs, pg), h)

def plains(+nr: Ck.Rule, +es: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: List<&2, Nt.Wd>, +h: {Ck.Exp.runs(nr, es, vs, ws, gs, pg) == Some{w} : Maybe<&2, List<&2, Nt.Wd>>}) -> {Nt.Exp.runs(es, vs, ws, gs, pg) == Some{w} : Maybe<&2, List<&2, Nt.Wd>>}:
  Cp.use(List<&2, Nt.Wd>, Ck.Exp.runs(nr, es, vs, ws, gs, pg), Nt.Exp.runs(es, vs, ws, gs, pg), w, Cp.exps(es, nr, vs, ws, gs, pg), h)

def Has(+b: Nat, +pg: Nat) -> Bool:
  Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n))

def Room(+ct: Nt.Cell, +vals: List<&2, Nt.Wd>, +h: Nat, +pg: Nat) -> Bool:
  Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(ct, Nv.Wds.length(vals), vals)

# the test of the rule and the one of Native, as one
def stored.and(q: Bool, +k: Bool, +b: Nat, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>) ->
  {Bool.pick(Maybe<&2, Nt.State>, q, Nt.State.store.if(k, b, w, ws, gs, pg, max, oks), None{}) == Nt.State.store.if(q && k, b, w, ws, gs, pg, max, oks) : Maybe<&2, Nt.State>}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def stored(+nr: Ck.Rule, +ok: Bool, +b: Nat, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, -f: Nt.State -> Nt.Res, +e: {Ck.Put.ok(nr, b) && Has(b, pg) == ok : Bool}) ->
  {Nt.Res.state(Ck.State.store(nr, Nt.State{ws, gs, pg, max, oks}, b, w), f) == Nt.Res.state(Nt.State.store.if(ok, b, w, ws, gs, pg, max, oks), f) : Nt.Res}:
  %e : {Nt.Res.state(Ck.State.store(nr, Nt.State{ws, gs, pg, max, oks}, b, w), f) == Nt.Res.state(Nt.State.store.if(_, b, w, ws, gs, pg, max, oks), f) : Nt.Res}
  Equal.cong(Maybe<&2, Nt.State>, Nt.Res, z => Nt.Res.state(z, f), Ck.State.store(nr, Nt.State{ws, gs, pg, max, oks}, b, w), Nt.State.store.if(Ck.Put.ok(nr, b) && Has(b, pg), b, w, ws, gs, pg, max, oks),
    stored.and(Ck.Put.ok(nr, b), Has(b, pg), b, w, ws, gs, pg, max, oks))

def stored.byte(+nr: Ck.Rule, +ok: Bool, +b: Nat, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, -f: Nt.State -> Nt.Res, +e: {Ck.Byte.ok(nr, b) && Has(b, pg) == ok : Bool}) ->
  {Nt.Res.state(Ck.State.byte(nr, Nt.State{ws, gs, pg, max, oks}, b, w), f) == Nt.Res.state(Nt.State.store.if(ok, b, w, ws, gs, pg, max, oks), f) : Nt.Res}:
  %e : {Nt.Res.state(Ck.State.byte(nr, Nt.State{ws, gs, pg, max, oks}, b, w), f) == Nt.Res.state(Nt.State.store.if(_, b, w, ws, gs, pg, max, oks), f) : Nt.Res}
  Equal.cong(Maybe<&2, Nt.State>, Nt.Res, z => Nt.Res.state(z, f), Ck.State.byte(nr, Nt.State{ws, gs, pg, max, oks}, b, w), Nt.State.store.if(Ck.Byte.ok(nr, b) && Has(b, pg), b, w, ws, gs, pg, max, oks),
    stored.and(Ck.Byte.ok(nr, b), Has(b, pg), b, w, ws, gs, pg, max, oks))

def made.and(q: Bool, +k: Bool, +ct: Nt.Cell, +vals: List<&2, Nt.Wd>, +h: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>) ->
  {Bool.pick(Nt.Made, q, Nt.State.cell.if(k, ct, vals, h, ws, gs, pg, max, oks), Nt.Made.wrong{}) == Nt.State.cell.if(q && k, ct, vals, h, ws, gs, pg, max, oks) : Nt.Made}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def made(+nr: Ck.Rule, +ok: Bool, +ct: Nt.Cell, +vals: List<&2, Nt.Wd>, +h: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, -f: Nt.Wd -> Nt.State -> Nt.Res, +e: {Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)) && Room(ct, vals, h, pg) == ok : Bool}) ->
  {Nt.Res.made(Ck.State.cell(nr, Nt.State{ws, Con{Nt.Wd.adr{h}, gs}, pg, max, oks}, ct, vals), f) == Nt.Res.made(Nt.State.cell.if(ok, ct, vals, h, ws, gs, pg, max, oks), f) : Nt.Res}:
  %e : {Nt.Res.made(Ck.State.cell(nr, Nt.State{ws, Con{Nt.Wd.adr{h}, gs}, pg, max, oks}, ct, vals), f) == Nt.Res.made(Nt.State.cell.if(_, ct, vals, h, ws, gs, pg, max, oks), f) : Nt.Res}
  Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, f), Ck.State.cell(nr, Nt.State{ws, Con{Nt.Wd.adr{h}, gs}, pg, max, oks}, ct, vals), Nt.State.cell.if(Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)) && Room(ct, vals, h, pg), ct, vals, h, ws, gs, pg, max, oks),
    made.and(Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)), Room(ct, vals, h, pg), ct, vals, h, ws, gs, pg, max, oks))

def picked(b: Bool, +a: Nt.Made, +e: {a == Nt.Made.wrong{} : Nt.Made}) -> {Bool.pick(Nt.Made, b, a, Nt.Made.wrong{}) == Nt.Made.wrong{} : Nt.Made}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

def CallWrong(+nr: Ck.Rule, +w: Maybe<&2, Bool>, +max: Nat, +nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +fs: List<&2, Nt.Fun>, +gs: List<&2, Maybe<&2, Nat>>, +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(Ic.OpenAllTrue(w, gs, oks),
    {Ck.Ins.run(nr, nf, body, vs_args, Nt.State{ws, gs_r, pg, max, oks}, fs) == Nt.Res.wrong{} : Nt.Res})

def CallMore(+nr: Ck.Rule, +w: Maybe<&2, Bool>, +max: Nat, +nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +fs: List<&2, Nt.Fun>, -c: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, -qs: Md.Bytes(), +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(Ic.OpenAllTrue(w, gs, oks),
    {Ck.Ins.run(nr, nf, body, vs_args, Nt.State{ws, gs_r, pg, max, oks}, fs) == Nt.Res.more{} : Nt.Res})

def CallTrap(+nr: Ck.Rule, +w: Maybe<&2, Bool>, +max: Nat, +bound: Nat, +nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +fs: List<&2, Nt.Fun>, -c: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, -qs: Md.Bytes(), +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(Ic.OpenAllTrue(w, gs, oks),
    K.P2({Ck.Ins.run(nr, nf, body, vs_args, Nt.State{ws, gs_r, pg, max, oks}, fs) == Nt.Res.trap{} : Nt.Res},
      Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), Hsq.Stop(Host(nr), c, k, Oc.Outcome.no_result{}, qs, most))>))

def steps.add2(+nr: Ck.Rule, +k1: Nat, +k2: Nat, +k3: Nat, +c: Md.Cfg, +most: U32) ->
  {Sure.Steps(Host(nr), Nat.add(Nat.add(k1, k2), k3), c, most) == Sure.Steps(Host(nr), k3, Sure.Steps(Host(nr), k2, Sure.Steps(Host(nr), k1, c, most), most), most) : Md.Cfg}:
  Equal.trans(Md.Cfg, Sure.Steps(Host(nr), Nat.add(Nat.add(k1, k2), k3), c, most),
    Sure.Steps(Host(nr), k3, Sure.Steps(Host(nr), Nat.add(k1, k2), c, most), most),
    Sure.Steps(Host(nr), k3, Sure.Steps(Host(nr), k2, Sure.Steps(Host(nr), k1, c, most), most), most),
    Hsq.steps.add(Host(nr), Nat.add(k1, k2), k3, c, most),
    Equal.cong(Md.Cfg, Md.Cfg, z => Sure.Steps(Host(nr), k3, z, most), Sure.Steps(Host(nr), Nat.add(k1, k2), c, most),
      Sure.Steps(Host(nr), k2, Sure.Steps(Host(nr), k1, c, most), most), Hsq.steps.add(Host(nr), k1, k2, c, most)))

def Mch.step(+nr: Ck.Rule, +mc: Own.Mch, +ev: Own.Env, +k: Nat, +m1: Mm.Buffers, +gs1: List<&2, Maybe<&2, Nat>>) -> Own.Mch:
  Own.Mch{Sure.Steps(Host(nr), k, Own.Mch.cfg(mc), Own.Env.most(ev)), m1, gs1}

def Mch.step0(+nr: Ck.Rule, +mc: Own.Mch, +ev: Own.Env, +k: Nat, +m1: Mm.Buffers) -> Own.Mch:
  Own.Mch{Sure.Steps(Host(nr), k, Own.Mch.cfg(mc), Own.Env.most(ev)), m1, Own.Mch.gs(mc)}

def ExpRun(+nr: Ck.Rule, +e: Nt.Exp, +vs: List<&2, Nt.Wd>, +st: Own.St) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.run(nr, e, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st))

def ExpsRun(+nr: Ck.Rule, +es: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>, +st: Own.St) -> Maybe<&2, List<&2, Nt.Wd>>:
  Ck.Exp.runs(nr, es, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st))

def TestRun(+nr: Ck.Rule, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +st: Own.St) -> Maybe<&2, Bool>:
  Nt.Exp.test.run(o, ExpRun(nr, x, vs, st), ExpRun(nr, y, vs, st))

def InsRun(+nr: Ck.Rule, +nf: Nat, +c: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: Own.St, +ev: Own.Env, +oks: List<&2, Bool>) -> Nt.Res:
  Ck.Ins.run(nr, nf, c, vs, Own.St.nt(st, ev, oks), Own.Env.fs(ev))

def Step5R(+nr: Ck.Rule, +b: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +out: Cd.Out, +mc: Own.Mch) -> Data:
  Isq.Step5(Host(nr), b, Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank, out,
    Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev))

def ExecRet(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +ev: Own.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +oks: List<&2, Bool>) -> Type:
  +sp0 = Own.Cal.sp(cl)
  Sigma<&2, &1, Nt.Wd, w_out => Sigma<&2, &1, List<&2, Nt.Wd>, ws2 => Sigma<&2, &1, List<&2, Nt.Wd>, gs_r2 => Sigma<&2, &1, Nat, pg2 =>
    Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m2 => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 =>
      Ce.P2T(
        K.P2(L.Le(k, bound),
          K.P2(Gw.GrantsKept(Own.Mch.gs(mc), gs2),
            K.P2(Ic.OpenAllTrue(Md.Says(Own.Env.most(ev)), Own.Mch.gs(mc), oks),
              K.P2(Kq.Same3(Own.Mch.m(mc), m2),
                K.P2(Ss.StateInv(Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), ws2, gs_r2, pg2, Md.Max(Own.Env.most(ev)),
                       Nt.Wds.snoc(Own.Cal.vs(cl), w_out), Own.Cal.cs(cl), Own.Cal.bank(cl), m2, Own.Env.most(ev)),
                  Aw.At(Sure.Steps(Host(nr), k, Own.Mch.cfg(mc), Own.Env.most(ev)), m2, U32.add(Own.Cal.pc(cl), 4),
                    U32.from_nat(Fr.Fp(sp0, Own.Env.top(ev), Own.Cal.bank(cl))),
                    U32.from_nat(Fr.Alt(sp0, Own.Env.top(ev), Own.Cal.bank(cl))),
                    U32.from_nat(sp0), Own.Env.two(ev), 4294967295, gs2, Own.Env.xs(ev), Own.Env.qs(ev))))))),
        @+tail: List<&2, Bool> ->
          {InsRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks, tail)) ==
           Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, Md.Max(Own.Env.most(ev)), tail}} : Nt.Res})>>>>>>>

def ExecOut(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +ev: Own.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks =>
    Either<&2, &1, CallWrong(nr, Md.Says(Own.Env.most(ev)), Md.Max(Own.Env.most(ev)), nf, body, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Own.Env.fs(ev), Own.Mch.gs(mc), Own.Env.most(ev), oks),
      Either<&2, &1, CallMore(nr, Md.Says(Own.Env.most(ev)), Md.Max(Own.Env.most(ev)), nf, body, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Own.Env.fs(ev), Own.Mch.cfg(mc), Own.Mch.gs(mc), Own.Env.qs(ev), Own.Env.most(ev), oks),
        Either<&2, &1, CallTrap(nr, Md.Says(Own.Env.most(ev)), Md.Max(Own.Env.most(ev)), bound, nf, body, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Own.Env.fs(ev), Own.Mch.cfg(mc), Own.Mch.gs(mc), Own.Env.qs(ev), Own.Env.most(ev), oks),
          ExecRet(nr, bound, nf, ev, cl, body, vs, st, mc, oks)>>>>

def with.step5(+nr: Ck.Rule, +b: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +r: Cd.Out, +mc: Own.Mch, R: Type,
  st5: Step5R(nr, b, ev, cl, bank, vs, st, r, mc),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> L.Le(k1, b) -> Kq.Same3(Own.Mch.m(mc), m1) ->
    Own.Blk(ev, r, m1, pc1, kc1) -> Own.SI(ev, cl, bank, vs, st, m1) -> Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k1, m1), pc1) -> R) -> R:
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))) = st5
  k(k1)(m1)(pc1)(kc1)(hk1)(s3_1)(hb1)(hsi1)(at1)

def with.ret5(+nr: Ck.Rule, +b: Nat, +ev: Own.Env, +cl: Own.Cal, +w_out: Nt.Wd, +st: Own.St, +mc: Own.Mch, R: Type,
  rt: Isq.RetOut5(Host(nr), b, Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st),
    Nt.Wds.snoc(Own.Cal.vs(cl), w_out), Own.Cal.cs(cl), Own.Cal.bank(cl), Own.Cal.pc(cl),
    Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> L.Le(k1, b) -> Kq.Same3(Own.Mch.m(mc), m1) ->
    Ss.StateInv(Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Md.Max(Own.Env.most(ev)),
      Nt.Wds.snoc(Own.Cal.vs(cl), w_out), Own.Cal.cs(cl), Own.Cal.bank(cl), m1, Own.Env.most(ev)) ->
    Aw.At(Sure.Steps(Host(nr), k1, Own.Mch.cfg(mc), Own.Env.most(ev)), m1, U32.add(Own.Cal.pc(cl), 4),
      U32.from_nat(Fr.Fp(Own.Cal.sp(cl), Own.Env.top(ev), Own.Cal.bank(cl))),
      U32.from_nat(Fr.Alt(Own.Cal.sp(cl), Own.Env.top(ev), Own.Cal.bank(cl))),
      U32.from_nat(Own.Cal.sp(cl)), Own.Env.two(ev), 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)) -> R) -> R:
  (+k1, (+m1, (+hk1, (s3_1, (hsi1, at1))))) = rt
  k(k1)(m1)(hk1)(s3_1)(hsi1)(at1)

def with.call5(+nr: Ck.Rule, +b: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +ws_args: List<&2, Nt.Wd>, +st: Own.St,
  +at_f: U32, +d0: Cd.Out, +mc: Own.Mch, R: Type,
  co: Isq.CallOut5(Host(nr), b, Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, Nv.Wds.length(vs), d0,
    Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> L.Le(1n, k1) -> L.Le(k1, b) -> Kq.Same3(Own.Mch.m(mc), m1) ->
    Own.Dat(Own.Cal.push(cl, pc_c, bank, vs), m1) ->
    Own.Blk(ev, d0, m1, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st, m1) ->
    Own.AtF(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1)) -> R) -> R:
  (+k1, (+m1, (+pc_c, (+kc_a, (+hge1, (+hk1, (+s3_1, (hdat_c, (hb_1, (hsi_1, at_1)))))))))) = co
  k(k1)(m1)(pc_c)(kc_a)(hge1)(hk1)(s3_1)(hdat_c)(hb_1)(hsi_1)(at_1)

def with.jump5(+nr: Ck.Rule, +b: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +ws_args: List<&2, Nt.Wd>, +st: Own.St, +at_f: U32, +mc: Own.Mch, R: Type,
  jo: Isq.JumpOut5(Host(nr), b, Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, Own.Cal.saved(cl), bank, at_f,
    Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> L.Le(1n, k1) -> L.Le(k1, b) -> Kq.Same3(Own.Mch.m(mc), m1) ->
    Own.SI(ev, cl, Bool.not(bank), ws_args, st, m1) ->
    Own.AtF(ev, cl, Bool.not(bank), Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1)) -> R) -> R:
  (+k1, (+m1, (+hge1, (+hk1, (+s3_1, (hsi_1, at_1)))))) = jo
  k(k1)(m1)(hge1)(hk1)(s3_1)(hsi_1)(at_1)

def iwo_step5.iwo(+nr: Ck.Rule, +b: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +o1: Cd.Out, +o2: Cd.Out, +mc: Own.Mch,
  p: K.P2(Own.Iwo(ev, o1), Step5R(nr, b, ev, cl, bank, vs, st, o2, mc))) -> Own.Iwo(ev, o1):
  (h, _) = p
  h

def iwo_step5.st(+nr: Ck.Rule, +b: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +o1: Cd.Out, +o2: Cd.Out, +mc: Own.Mch,
  p: K.P2(Own.Iwo(ev, o1), Step5R(nr, b, ev, cl, bank, vs, st, o2, mc))) -> Step5R(nr, b, ev, cl, bank, vs, st, o2, mc):
  (_, s) = p
  s

def exps_eval.len(+nr: Ck.Rule, +es: List<&2, Nt.Exp>, +ws_args: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  p: K.P2({Nv.Wds.length(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Isq.ExpsEval(Host(nr), es, ws_args, vs, ws, gs_r, pg))) ->
  {Nv.Wds.length(ws_args) == List.length(&2, Nt.Exp, es) : Nat}:
  (h, _) = p
  h

def exps_eval.ev(+nr: Ck.Rule, +es: List<&2, Nt.Exp>, +ws_args: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  p: K.P2({Nv.Wds.length(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Isq.ExpsEval(Host(nr), es, ws_args, vs, ws, gs_r, pg))) ->
  Isq.ExpsEval(Host(nr), es, ws_args, vs, ws, gs_r, pg):
  (_, h) = p
  h

def test.run.eq(+nr: Ck.Rule, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +st: Own.St,
  +xw: Nt.Wd, +yw: Nt.Wd, +res: Maybe<&2, Bool>,
  evx: {ExpRun(nr, x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>},
  evy: {ExpRun(nr, y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  et: {Nt.Test.run(o, xw, yw) == res : Maybe<&2, Bool>}) ->
  {TestRun(nr, o, x, y, vs, st) == res : Maybe<&2, Bool>}:
  Equal.trans(Maybe<&2, Bool>, TestRun(nr, o, x, y, vs, st), Nt.Exp.test.run(o, Some{xw}, Some{yw}), res,
    K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, a => b => Nt.Exp.test.run(o, a, b),
      ExpRun(nr, x, vs, st), Some{xw}, ExpRun(nr, y, vs, st), Some{yw}, evx, evy), et)

def out.wrong(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +ev: Own.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch,
  ew: {InsRun(nr, nf, body, vs, st, ev, Nil{}) == Nt.Res.wrong{} : Nt.Res}) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  (Nil{}, Inl{(Is.open_all_true.nil(Own.Env.most(ev), Own.Mch.gs(mc)), ew)})

def out.more.at(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool,
  +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +k: Nat, +m1: Mm.Buffers, +pc1: U32,
  +hk: L.Le(nf, k),
  em: {InsRun(nr, nf, body, vs, st, ev, Nil{}) == Nt.Res.more{} : Nt.Res},
  at: Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k, m1), pc1)) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  (Nil{}, Inr{Inl{(Is.open_all_true.nil(Own.Env.most(ev), Own.Mch.gs(mc)), em)}})

def out.trap(+nr: Ck.Rule, +b1: Nat, +bound: Nat, +nf: Nat, +ev: Own.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch,
  +hle: L.Le(b1, bound),
  et: {InsRun(nr, nf, body, vs, st, ev, Nil{}) == Nt.Res.trap{} : Nt.Res},
  tr: Isq.TrapOut5(Host(nr), b1, Own.Mch.cfg(mc), Own.Env.qs(ev), Own.Env.most(ev))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  (+k, (+hk, hend)) = tr
  (Nil{}, Inr{Inr{Inl{(Is.open_all_true.nil(Own.Env.most(ev), Own.Mch.gs(mc)), (et, (k, (K.le.trans(k, b1, bound, hk, hle), hend))))}}})

def out.ret(+nr: Ck.Rule, +b1: Nat, +bound: Nat, +nf: Nat, +ev: Own.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +w_out: Nt.Wd,
  +hle: L.Le(b1, bound),
  er: @+tail: List<&2, Bool> -> {InsRun(nr, nf, body, vs, st, ev, tail) == Nt.Res.ret{w_out, Own.St.nt(st, ev, tail)} : Nt.Res},
  rt: Isq.RetOut5(Host(nr), b1, Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st),
    Nt.Wds.snoc(Own.Cal.vs(cl), w_out), Own.Cal.cs(cl), Own.Cal.bank(cl), Own.Cal.pc(cl),
    Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  (+k, (+m2, (+hk, (s3, (hsi2, at2))))) = rt
  (Nil{}, Inr{Inr{Inr{(w_out, (Own.St.ws(st), (Own.St.gs_r(st), (Own.St.pg(st), (k, (m2, (Own.Mch.gs(mc),
    ((K.le.trans(k, b1, bound, hk, hle), (Gw.grants.kept.same(Own.Mch.gs(mc)), (Is.open_all_true.nil(Own.Env.most(ev), Own.Mch.gs(mc)), (s3, (hsi2, at2))))),
     er))))))))}}})

def out.lift_ex(+nr: Ck.Rule, +b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +nf2: Nat, +ev: Own.Env, +cl: Own.Cal,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +st: Own.St, +st2: Own.St, +mc: Own.Mch, +k1: Nat, +m1: Mm.Buffers, +gs1: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(Own.Mch.m(mc), m1),
  +hmore: L.Le(nf, Nat.add(k1, nf2)),
  +hgr1: Gw.GrantsKept(Own.Mch.gs(mc), gs1), +ho1: Ic.OpenAllTrue(Md.Says(Own.Env.most(ev)), Own.Mch.gs(mc), oks1),
  erun: @+tail: List<&2, Bool> ->
    {InsRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks1, tail)) == InsRun(nr, nf2, body2, vs2, st2, ev, tail) : Nt.Res},
  sub: ExecOut(nr, b2, nf2, ev, cl, body2, vs2, st2, Mch.step(nr, mc, ev, k1, m1, gs1))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  match sub:
    case Tuple{+oks2, Inl{Tuple{ho2, ew}}}:
      (List.append(&2, Bool, oks1, oks2), Inl{(Own.open_all.app(Own.Env.most(ev), Own.Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
        Equal.trans(Nt.Res, InsRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks1, oks2)),
          InsRun(nr, nf2, body2, vs2, st2, ev, oks2), Nt.Res.wrong{}, erun(oks2), ew))})
    case Tuple{+oks2, Inr{Inl{Tuple{ho2, em}}}}:
      (List.append(&2, Bool, oks1, oks2), Inr{Inl{(Own.open_all.app(Own.Env.most(ev), Own.Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
        Equal.trans(Nt.Res, InsRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks1, oks2)),
          InsRun(nr, nf2, body2, vs2, st2, ev, oks2), Nt.Res.more{}, erun(oks2), em))}})
    case Tuple{+oks2, Inr{Inr{Inl{Tuple{ho2, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (List.append(&2, Bool, oks1, oks2), Inr{Inr{Inl{(Own.open_all.app(Own.Env.most(ev), Own.Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
        (Equal.trans(Nt.Res, InsRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks1, oks2)),
          InsRun(nr, nf2, body2, vs2, st2, ev, oks2), Nt.Res.trap{}, erun(oks2), et),
         (Nat.add(k1, k2), (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
           Hsq.stop.after(Host(nr), k1, k2, Own.Mch.cfg(mc), Oc.Outcome.no_result{}, Own.Env.qs(ev), Own.Env.most(ev), hend)))))}}})
    case Tuple{+oks2, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws3, Tuple{+gs_r3, Tuple{+pg3, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr2, Tuple{ho2, Tuple{s3_2, Tuple{hsi2, at2}}}}}, er}}}}}}}}}}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      +sp0 = Own.Cal.sp(cl)
      (oks, Inr{Inr{Inr{(w_out, (ws3, (gs_r3, (pg3, (Nat.add(k1, k2), (m2, (gs2,
        ((K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
          (Ss.grants.kept.trans(Own.Mch.gs(mc), gs1, gs2, hgr1, hgr2),
           (Own.open_all.app(Own.Env.most(ev), Own.Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
            (Kq.then(Own.Mch.m(mc), m1, m2, s3_2, s3_1),
             (hsi2,
              %Equal.sym(Md.Cfg, Sure.Steps(Host(nr), Nat.add(k1, k2), Own.Mch.cfg(mc), Own.Env.most(ev)),
                Sure.Steps(Host(nr), k2, Sure.Steps(Host(nr), k1, Own.Mch.cfg(mc), Own.Env.most(ev)), Own.Env.most(ev)), Hsq.steps.add(Host(nr), k1, k2, Own.Mch.cfg(mc), Own.Env.most(ev))) :
                Aw.At(_, m2, U32.add(Own.Cal.pc(cl), 4), U32.from_nat(Fr.Fp(sp0, Own.Env.top(ev), Own.Cal.bank(cl))),
                  U32.from_nat(Fr.Alt(sp0, Own.Env.top(ev), Own.Cal.bank(cl))), U32.from_nat(sp0), Own.Env.two(ev), 4294967295, gs2, Own.Env.xs(ev), Own.Env.qs(ev));
              at2))))),
         +tail =>
           Equal.trans(Nt.Res,
             InsRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks, tail)),
             InsRun(nr, nf2, body2, vs2, st2, ev, List.append(&2, Bool, oks2, tail)),
             Nt.Res.ret{w_out, Nt.State{ws3, gs_r3, pg3, Md.Max(Own.Env.most(ev)), tail}},
             (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, oks, tail), List.append(&2, Bool, oks1, List.append(&2, Bool, oks2, tail)), Own.list.app.assoc(oks1, oks2, tail)) :
               {InsRun(nr, nf, body, vs, st, ev, _) == InsRun(nr, nf2, body2, vs2, st2, ev, List.append(&2, Bool, oks2, tail)) : Nt.Res};
              erun(List.append(&2, Bool, oks2, tail))),
             er(tail))))))))))}}})

def out.lift(+nr: Ck.Rule, +b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +nf2: Nat, +ev: Own.Env, +cl: Own.Cal,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +st: Own.St, +st2: Own.St, +mc: Own.Mch, +k1: Nat, +m1: Mm.Buffers,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(Own.Mch.m(mc), m1),
  +hmore: L.Le(nf, Nat.add(k1, nf2)),
  erun: @+oks: List<&2, Bool> -> {InsRun(nr, nf, body, vs, st, ev, oks) == InsRun(nr, nf2, body2, vs2, st2, ev, oks) : Nt.Res},
  sub: ExecOut(nr, b2, nf2, ev, cl, body2, vs2, st2, Mch.step0(nr, mc, ev, k1, m1))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  out.lift_ex(nr, b1, b2, bound, nf, nf2, ev, cl, body, body2, vs, vs2, st, st2, mc, k1, m1, Own.Mch.gs(mc), Nil{},
    hle, hk1, s3_1, hmore, Gw.grants.kept.same(Own.Mch.gs(mc)), Is.open_all_true.nil(Own.Env.most(ev), Own.Mch.gs(mc)), erun, sub)

def out.lift_grow(+nr: Ck.Rule, +b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +ev: Own.Env, +cl: Own.Cal,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +st: Own.St, +st2: Own.St, +mc: Own.Mch, +k1: Nat, +m1: Mm.Buffers, +gs1: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(Own.Mch.m(mc), m1),
  +hgr1: Gw.GrantsKept(Own.Mch.gs(mc), gs1), +ho1: Ic.OpenAllTrue(Md.Says(Own.Env.most(ev)), Own.Mch.gs(mc), oks1),
  erun: @+tail: List<&2, Bool> -> {InsRun(nr, nf, body, vs, st, ev, List.append(&2, Bool, oks1, tail)) == InsRun(nr, nf, body2, vs2, st2, ev, tail) : Nt.Res},
  sub: ExecOut(nr, b2, nf, ev, cl, body2, vs2, st2, Mch.step(nr, mc, ev, k1, m1, gs1))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  out.lift_ex(nr, b1, b2, bound, nf, nf, ev, cl, body, body2, vs, vs2, st, st2, mc, k1, m1, gs1, oks1,
    hle, hk1, s3_1, Li.le([nf, k1], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}), hgr1, ho1, erun, sub)

def out.weaken(+nr: Ck.Rule, +b1: Nat, +b2: Nat, +nf: Nat, +ev: Own.Env, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch,
  +hle: L.Le(b1, b2), sub: ExecOut(nr, b1, nf, ev, cl, body, vs, st, mc)) ->
  ExecOut(nr, b2, nf, ev, cl, body, vs, st, mc):
  match sub:
    case Tuple{+oks, Inl{hw}}: (oks, Inl{hw})
    case Tuple{+oks, Inr{Inl{hm}}}: (oks, Inr{Inl{hm}})
    case Tuple{+oks, Inr{Inr{Inl{Tuple{ho, Tuple{et, Tuple{+k, Tuple{+hk, hend}}}}}}}}:
      (oks, Inr{Inr{Inl{(ho, (et, (k, (K.le.trans(k, b1, b2, hk, hle), hend))))}}})
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk, rest}, er}}}}}}}}}}}}:
      (oks, Inr{Inr{Inr{(w_out, (ws2, (gs_r2, (pg2, (k, (m2, (gs2, ((K.le.trans(k, b1, b2, hk, hle), rest), er))))))))}}})

def out.back(+nr: Ck.Rule, +b: Nat, +nf: Nat, +ev: Own.Env, +f: Nt.Fn, +cl: Own.Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch,
  sub: ExecOut(nr, b, nf, Own.Env.at(ev, f), cl, body, vs, st, mc)) -> ExecOut(nr, b, nf, ev, cl, body, vs, st, mc):
  match sub:
    case Tuple{+oks, Inl{hw}}: (oks, Inl{hw})
    case Tuple{+oks, Inr{Inl{hm}}}: (oks, Inr{Inl{hm}})
    case Tuple{+oks, Inr{Inr{Inl{ht}}}}: (oks, Inr{Inr{Inl{ht}}})
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{hk, Tuple{hg, Tuple{ho, Tuple{h3, Tuple{Tuple{hi, more}, hat}}}}}, er}}}}}}}}}}}}:
      (oks, Inr{Inr{Inr{(w_out, (ws2, (gs_r2, (pg2, (k, (m2, (gs2, ((hk, (hg, (ho, (h3, ((
        Al.inv.like(Own.Env.top(ev), Own.Env.two(ev), Nt.State{ws2, gs_r2, pg2, Md.Max(Own.Env.most(ev)), Nil{}}, Nt.Wds.snoc(Own.Cal.vs(cl), w_out), Own.Cal.cs(cl), Own.Cal.bank(cl),
          Own.Env.ps(ev), Own.Env.ls(ev), Re.Marks.at(Own.Env.ms(ev), f), Own.Env.ms(ev), Al.like.back(Own.Env.ms(ev), f), m2, hi), more), hat))))), er))))))))}}})

def out.chain_call(+nr: Ck.Rule, +b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +st: Own.St, +pc_call: U32, +mc: Own.Mch, +k1: Nat, +m1: Mm.Buffers,
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, b_d)), bound), +hge1: L.Le(1n, k1), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(Own.Mch.m(mc), m1),
  erun: @+oks: List<&2, Bool> ->
    {InsRun(nr, 1n+p, body, vs, st, ev, oks) ==
     Nt.Res.then(InsRun(nr, p, body_f, vs_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))) : Nt.Res},
  sub_f: ExecOut(nr, b_cal, p, ev, Own.Cal.push(cl, pc_call, bank, vs), body_f, vs_args, st, Mch.step0(nr, mc, ev, k1, m1)),
  cont_d: @+w_out: Nt.Wd -> @+st2: Own.St -> @+k2: Nat -> @+m2: Mm.Buffers -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(m1, m2) -> Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m1), ev, k2, m2, gs2), U32.add(pc_call, 4)) ->
    ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m1), ev, k2, m2, gs2))) ->
  ExecOut(nr, bound, 1n+p, ev, cl, body, vs, st, mc):
  match sub_f:
    case Tuple{+oks1, Inl{Tuple{ho1, ew}}}:
      (oks1, Inl{(ho1, Equal.trans(Nt.Res, InsRun(nr, 1n+p, body, vs, st, ev, oks1),
        Nt.Res.then(InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
        Nt.Res.wrong{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.wrong{}, ew)))})
    case Tuple{+oks1, Inr{Inl{Tuple{ho1, em}}}}:
      (oks1, Inr{Inl{(ho1, Equal.trans(Nt.Res, InsRun(nr, 1n+p, body, vs, st, ev, oks1),
        Nt.Res.then(InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
        Nt.Res.more{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.more{}, em)))}})
    case Tuple{+oks1, Inr{Inr{Inl{Tuple{ho1, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (oks1, Inr{Inr{Inl{(ho1, (Equal.trans(Nt.Res, InsRun(nr, 1n+p, body, vs, st, ev, oks1),
        Nt.Res.then(InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
        Nt.Res.trap{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.trap{}, et)),
        (Nat.add(k1, k2),
          (K.le.trans(Nat.add(k1, k2), Nat.add(b1, Nat.add(b_cal, b_d)), bound,
            Li.le([k1, b1, k2, b_cal, b_d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}, (hk1, (hk2, Unit{})), {==}), hle),
           Hsq.stop.after(Host(nr), k1, k2, Own.Mch.cfg(mc), Oc.Outcome.no_result{}, Own.Env.qs(ev), Own.Env.most(ev), hend)))))}}})
    case Tuple{+oks1, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr1, Tuple{ho1, Tuple{+s3_2, Tuple{hsi2, at2}}}}}, er_f}}}}}}}}}}}}:
      +st2 : Own.St = Own.St{ws2, gs_r2, pg2}
      +k12 = Nat.add(k1, k2)
      sub_d = cont_d(w_out)(st2)(k2)(m2)(gs2)(s3_2)(hsi2)(at2)
      sub_d2 : ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, mc, ev, k12, m2, gs2)) =
        (%Equal.sym(Md.Cfg, Sure.Steps(Host(nr), k12, Own.Mch.cfg(mc), Own.Env.most(ev)), Sure.Steps(Host(nr), k2, Sure.Steps(Host(nr), k1, Own.Mch.cfg(mc), Own.Env.most(ev)), Own.Env.most(ev)), Hsq.steps.add(Host(nr), k1, k2, Own.Mch.cfg(mc), Own.Env.most(ev))) :
          ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Own.Mch{_, m2, gs2}); sub_d)
      +hle_d = K.le.trans(Nat.add(Nat.add(b1, b_cal), b_d), Nat.add(b1, Nat.add(b_cal, b_d)), bound,
        Li.le([b1, b_cal, b_d], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==}), hle)
      out.lift_grow(nr, Nat.add(b1, b_cal), b_d, bound, 1n+p, ev, cl, body, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k12, m2, gs2, oks1,
        hle_d, Ct.le.add(k1, b1, k2, b_cal, hk1, hk2), Kq.then(Own.Mch.m(mc), m1, m2, s3_2, s3_1), hgr1, ho1,
        +tail => Equal.trans(Nt.Res, InsRun(nr, 1n+p, body, vs, st, ev, List.append(&2, Bool, oks1, tail)),
          Nt.Res.then(InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          InsRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, tail), erun(List.append(&2, Bool, oks1, tail)),
          Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
            InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), Nt.Res.ret{w_out, Own.St.nt(st2, ev, tail)}, er_f(tail))),
        sub_d2)

def out.chain_fix.ret_check(+nr: Ck.Rule, tb: Maybe<&2, Bool>,
  +b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins, +q0: Cd.Out,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +st: Own.St, +st2: Own.St, +w_out: Nt.Wd,
  +pc_call: U32, +kc_tr: U32, +mc: Own.Mch, +k1: Nat, +k2: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +etb: {Nt.Test.run(Nt.Test.none{}, w_out, w_out) == tb : Maybe<&2, Bool>},
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound),
  +hk12: L.Le(Nat.add(k1, k2), Nat.add(b1, b_cal)), +s3_12: Kq.Same3(Own.Mch.m(mc), m2),
  +hgr1: Gw.GrantsKept(Own.Mch.gs(mc), gs2), +ho1: Ic.OpenAllTrue(Md.Says(Own.Env.most(ev)), Own.Mch.gs(mc), oks1),
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), Own.Env.top(ev)),
  +hvs2_top: Li.Le(1n+Nv.Wds.length(Own.Cal.vs(cl)), Own.Env.top(ev)),
  +hsp: Li.Le(2n+Own.Cal.sp(cl), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(Own.Env.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(Own.Env.n(ev))),
  hdat2: Own.Dat(cl, m2),
  +hsi2: Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2),
  hb_tr2: Own.Blk(ev, Own.FixTr(Nv.Wds.length(vs), q0), m2, U32.add(pc_call, 4), kc_tr),
  at2: Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_call, 4)),
  erun: @+oks: List<&2, Bool> ->
    {InsRun(nr, 1n+p, body, vs, st, ev, oks) ==
     Nt.Res.need(InsRun(nr, p, body_f, vs_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))) : Nt.Res},
  er_f: @+tail: List<&2, Bool> ->
    {InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)) == Nt.Res.ret{w_out, Own.St.nt(st2, ev, tail)} : Nt.Res},
  cont_d: @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 ->
    Kq.Same3(m2, m3) -> Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m3) -> Own.Blk(ev, q0, m3, pc3, kc3) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), ev, k3, m3, gs2), pc3) ->
    ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), ev, k3, m3, gs2))) ->
  ExecOut(nr, bound, 1n+p, ev, cl, body, vs, st, mc):
  match tb etb:
    case None{} enone:
      +er_f0 : {InsRun(nr, p, body_f, vs_args, st, ev, oks1) == Nt.Res.ret{w_out, Own.St.nt(st2, ev, Nil{})} : Nt.Res} =
        (%K.app.nil(Bool, oks1) : {InsRun(nr, p, body_f, vs_args, st, ev, _) == Nt.Res.ret{w_out, Own.St.nt(st2, ev, Nil{})} : Nt.Res}; er_f(Nil{}))
      (oks1, Inl{(ho1, K.trans3(Nt.Res, InsRun(nr, 1n+p, body, vs, st, ev, oks1),
        Nt.Res.need(InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
        Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, Own.St.nt(st2, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
        Nt.Res.wrong{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.ret{w_out, Own.St.nt(st2, ev, Nil{})}, er_f0),
        Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.need.if(z, w_out, Own.St.nt(st2, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          Nt.Test.run(Nt.Test.none{}, w_out, w_out), None{}, enone)))})
    case Some{True{}} +etrue:
      with.ret5(nr, 4n, ev, cl, Nt.Status.none(), st2, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2),
        ExecOut(nr, bound, 1n+p, ev, cl, body, vs, st, mc),
        Isq.step.fix.none_check(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st2), Own.St.gs_r(st2), Own.St.pg(st2), vs, w_out,
          Own.Cal.pc(cl), Own.Cal.bank(cl), Own.Cal.vs(cl), Own.Cal.cs(cl), bank, q0, True{},
          Sure.Steps(Host(nr), k2, Sure.Steps(Host(nr), k1, Own.Mch.cfg(mc), Own.Env.most(ev)), Own.Env.most(ev)), m2, U32.add(pc_call, 4), kc_tr, 4294967295,
          gs2, Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), hvs_top, hvs2_top, hsp, hbool, hu, etrue, hdat2, hsi2, hb_tr2, at2),
        +k3 => +m3 => +hk3 => s3_3 => hsi3 => at3 =>
          +k12 = Nat.add(k1, k2)
          +sp0 = Own.Cal.sp(cl)
          +hk_tot = K.le.trans(Nat.add(k12, k3), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([k12, b1, b_cal, k3, b_d], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.Two{Li.E.v{3n}, Li.E.k{4n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{4n}, Li.E.v{4n}}}}, (hk12, (hk3, Unit{})), {==}), hle)
          (oks1, Inr{Inr{Inr{(Nt.Status.none(), (Own.St.ws(st2), (Own.St.gs_r(st2), (Own.St.pg(st2), (Nat.add(k12, k3), (m3, (gs2,
            ((hk_tot, (hgr1, (ho1, (Kq.then(Own.Mch.m(mc), m2, m3, s3_3, s3_12),
              (hsi3,
               %Equal.sym(Md.Cfg, Sure.Steps(Host(nr), Nat.add(k12, k3), Own.Mch.cfg(mc), Own.Env.most(ev)),
                 Sure.Steps(Host(nr), k3, Sure.Steps(Host(nr), k2, Sure.Steps(Host(nr), k1, Own.Mch.cfg(mc), Own.Env.most(ev)), Own.Env.most(ev)), Own.Env.most(ev)),
                 steps.add2(nr, k1, k2, k3, Own.Mch.cfg(mc), Own.Env.most(ev))) :
                 Aw.At(_, m3, U32.add(Own.Cal.pc(cl), 4), U32.from_nat(Fr.Fp(sp0, Own.Env.top(ev), Own.Cal.bank(cl))),
                   U32.from_nat(Fr.Alt(sp0, Own.Env.top(ev), Own.Cal.bank(cl))), U32.from_nat(sp0), Own.Env.two(ev), 4294967295, gs2, Own.Env.xs(ev), Own.Env.qs(ev));
               at3))))),
             +tail => K.trans3(Nt.Res, InsRun(nr, 1n+p, body, vs, st, ev, List.append(&2, Bool, oks1, tail)),
               Nt.Res.need(InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
               Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, Own.St.nt(st2, ev, tail), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
               Nt.Res.ret{Nt.Status.none(), Own.St.nt(st2, ev, tail)}, erun(List.append(&2, Bool, oks1, tail)),
               Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
                 InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), Nt.Res.ret{w_out, Own.St.nt(st2, ev, tail)}, er_f(tail)),
               Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.need.if(z, w_out, Own.St.nt(st2, ev, tail), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
                 Nt.Test.run(Nt.Test.none{}, w_out, w_out), Some{True{}}, etrue))))))))))}}}))
    case Some{False{}} +efalse:
      with.step5(nr, 2n, ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, q0, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2),
        ExecOut(nr, bound, 1n+p, ev, cl, body, vs, st, mc),
        Isq.step.fix.none_check(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st2), Own.St.gs_r(st2), Own.St.pg(st2), vs, w_out,
          Own.Cal.pc(cl), Own.Cal.bank(cl), Own.Cal.vs(cl), Own.Cal.cs(cl), bank, q0, False{},
          Sure.Steps(Host(nr), k2, Sure.Steps(Host(nr), k1, Own.Mch.cfg(mc), Own.Env.most(ev)), Own.Env.most(ev)), m2, U32.add(pc_call, 4), kc_tr, 4294967295,
          gs2, Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), hvs_top, hvs2_top, hsp, hbool, hu, efalse, hdat2, hsi2, hb_tr2, at2),
        +k3 => +m3 => +pc3 => +kc3 => +hk3 => +s3_3 => hb3 => hsi3 => at3 =>
          +k123 = Nat.add(Nat.add(k1, k2), k3)
          sub_d = cont_d(k3)(m3)(pc3)(kc3)(s3_3)(hsi3)(hb3)(at3)
          sub_d2 : ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, mc, ev, k123, m3, gs2)) =
            (%Equal.sym(Md.Cfg, Sure.Steps(Host(nr), k123, Own.Mch.cfg(mc), Own.Env.most(ev)),
              Sure.Steps(Host(nr), k3, Sure.Steps(Host(nr), k2, Sure.Steps(Host(nr), k1, Own.Mch.cfg(mc), Own.Env.most(ev)), Own.Env.most(ev)), Own.Env.most(ev)),
              steps.add2(nr, k1, k2, k3, Own.Mch.cfg(mc), Own.Env.most(ev))) :
              ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Own.Mch{_, m3, gs2}); sub_d)
          +hle_d = K.le.trans(Nat.add(Nat.add(Nat.add(b1, b_cal), 4n), b_d), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([b1, b_cal, b_d], [], Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{4n}}, Li.E.v{2n}},
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.v{2n}}}}, Unit{}, {==}), hle)
          out.lift_grow(nr, Nat.add(Nat.add(b1, b_cal), 4n), b_d, bound, 1n+p, ev, cl, body, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k123, m3, gs2, oks1,
            hle_d, Ct.le.add(Nat.add(k1, k2), Nat.add(b1, b_cal), k3, 4n, hk12, K.le.trans(k3, 2n, 4n, hk3, {==})),
            Kq.then(Own.Mch.m(mc), m2, m3, s3_3, s3_12), hgr1, ho1,
            +tail => K.trans3(Nt.Res, InsRun(nr, 1n+p, body, vs, st, ev, List.append(&2, Bool, oks1, tail)),
              Nt.Res.need(InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
              Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, Own.St.nt(st2, ev, tail), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
              InsRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, tail), erun(List.append(&2, Bool, oks1, tail)),
              Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
                InsRun(nr, p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), Nt.Res.ret{w_out, Own.St.nt(st2, ev, tail)}, er_f(tail)),
              Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.need.if(z, w_out, Own.St.nt(st2, ev, tail), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
                Nt.Test.run(Nt.Test.none{}, w_out, w_out), Some{False{}}, efalse)),
            sub_d2))

def out.chain_fix(+nr: Ck.Rule, +b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins, +q0: Cd.Out,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +st: Own.St, +pc_call: U32, +kc_tr: U32, +mc: Own.Mch, +k1: Nat, +m1: Mm.Buffers,
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound),
  +hge1: L.Le(1n, k1), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(Own.Mch.m(mc), m1),
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), Own.Env.top(ev)),
  +hvs2_top: Li.Le(1n+Nv.Wds.length(Own.Cal.vs(cl)), Own.Env.top(ev)),
  +hsp: Li.Le(2n+Own.Cal.sp(cl), Nu.n16()), +hbool: Ln.Bools(Ex.Nums.ls(Own.Env.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(Own.Env.n(ev))),
  hdat1: Own.Dat(cl, m1), hb_tr1: Own.Blk(ev, Own.FixTr(Nv.Wds.length(vs), q0), m1, U32.add(pc_call, 4), kc_tr),
  erun: @+oks: List<&2, Bool> ->
    {InsRun(nr, 1n+p, body, vs, st, ev, oks) ==
     Nt.Res.need(InsRun(nr, p, body_f, vs_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))) : Nt.Res},
  sub_f: ExecOut(nr, b_cal, p, ev, Own.Cal.push(cl, pc_call, bank, vs), body_f, vs_args, st, Mch.step0(nr, mc, ev, k1, m1)),
  cont_d: @+w_out: Nt.Wd -> @+st2: Own.St -> @+k2: Nat -> @+k3: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(m1, m2) -> Kq.Same3(m2, m3) -> Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m3) -> Own.Blk(ev, q0, m3, pc3, kc3) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m1), ev, k2, m2, gs2), ev, k3, m3, gs2), pc3) ->
    ExecOut(nr, b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m1), ev, k2, m2, gs2), ev, k3, m3, gs2))) ->
  ExecOut(nr, bound, 1n+p, ev, cl, body, vs, st, mc):
  match sub_f:
    case Tuple{+oks1, Inl{Tuple{ho1, ew}}}:
      (oks1, Inl{(ho1, Equal.trans(Nt.Res, InsRun(nr, 1n+p, body, vs, st, ev, oks1),
        Nt.Res.need(InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
        Nt.Res.wrong{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.wrong{}, ew)))})
    case Tuple{+oks1, Inr{Inl{Tuple{ho1, em}}}}:
      (oks1, Inr{Inl{(ho1, Equal.trans(Nt.Res, InsRun(nr, 1n+p, body, vs, st, ev, oks1),
        Nt.Res.need(InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
        Nt.Res.more{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.more{}, em)))}})
    case Tuple{+oks1, Inr{Inr{Inl{Tuple{ho1, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (oks1, Inr{Inr{Inl{(ho1, (Equal.trans(Nt.Res, InsRun(nr, 1n+p, body, vs, st, ev, oks1),
        Nt.Res.need(InsRun(nr, p, body_f, vs_args, st, ev, oks1), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
        Nt.Res.trap{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          InsRun(nr, p, body_f, vs_args, st, ev, oks1), Nt.Res.trap{}, et)),
        (Nat.add(k1, k2),
          (K.le.trans(Nat.add(k1, k2), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([k1, b1, k2, b_cal, b_d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.k{4n}, Li.E.v{4n}}}}, (hk1, (hk2, Unit{})), {==}), hle),
           Hsq.stop.after(Host(nr), k1, k2, Own.Mch.cfg(mc), Oc.Outcome.no_result{}, Own.Env.qs(ev), Own.Env.most(ev), hend)))))}}})
    case Tuple{+oks1, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr1, Tuple{ho1, Tuple{+s3_2, Tuple{hsi2, at2}}}}}, er_f}}}}}}}}}}}}:
      +st2 : Own.St = Own.St{ws2, gs_r2, pg2}
      out.chain_fix.ret_check(nr, Nt.Test.run(Nt.Test.none{}, w_out, w_out),
        b1, b_cal, b_d, bound, p, ev, cl, bank, body, body_f, d_ins, q0, vs, vs_args, st, st2, w_out,
        pc_call, kc_tr, mc, k1, k2, m2, gs2, oks1, {==}, hle, Ct.le.add(k1, b1, k2, b_cal, hk1, hk2),
        Kq.then(Own.Mch.m(mc), m1, m2, s3_2, s3_1), hgr1, ho1, hvs_top, hvs2_top, hsp, hbool, hu,
        Own.dat.same3(cl, m1, m2, Kq.code(m1, m2, s3_2), hdat1), hsi2,
        Kq.block(Ex.Out.xs(Own.FixTr(Nv.Wds.length(vs), q0)), Own.Env.n(ev), m1, m2, U32.add(pc_call, 4), kc_tr, s3_2, hb_tr1),
        at2, erun, er_f,
        +k3 => +m3 => +pc3 => +kc3 => s3_3 => hsi3 => hb3 => at3 => cont_d(w_out)(st2)(k2)(k3)(m2)(m3)(pc3)(kc3)(gs2)(s3_2)(s3_3)(hsi3)(hb3)(at3))

def exec.step_go.peel(+nr: Ck.Rule, +q0: Cd.Out, +m0: Cd.Out, +ev: Own.Env, +cl: Own.Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +k: Nat, +m1: Mm.Buffers,
  +hk: L.Le(k, 2n), +s3: Kq.Same3(Own.Mch.m(mc), m1), +hsi1: Own.SI(ev, cl, bank, vs, st, m1),
  at1: Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k, m1), Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0))),
  peel: Sigma<&2, &2, U32, kc1 => Own.Blk(ev, q0, m1, Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), kc1)>) ->
  Step5R(nr, 2n, ev, cl, bank, vs, st, q0, mc):
  (+kc1, hbq1) = peel
  (k, (m1, (Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), (kc1, (hk, (s3, (hbq1, (hsi1, at1))))))))

def exec.step_go.of(+nr: Ck.Rule, +q0: Cd.Out, +m0: Cd.Out, +ev: Own.Env, +cl: Own.Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32,
  pmq: Ex.Peel(m0, q0), +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  +hb: Own.Blk(ev, Cd.Go(Cd.Out.count(q0), m0), Own.Mch.m(mc), pc, kc),
  jr: Exq.JumpRes(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.nt(st, ev, Nil{}), vs, Own.Cal.saved(cl), bank,
    Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), 2n,
    Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev))) ->
  Step5R(nr, 2n, ev, cl, bank, vs, st, q0, mc):
  (+k, (+m1, (hk, (+s3, (sm, (_, (_, (hi1, at1)))))))) = jr
  +go_o = Cd.Go(Cd.Out.count(q0), m0)
  +hsi1 = Is.state_inv.of_exp(Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Md.Max(Own.Env.most(ev)),
    vs, vs, Own.Cal.saved(cl), bank, Own.Mch.m(mc), m1, Own.Env.most(ev), sm, hi1, hsi)
  +hb1 = Kq.block(Ex.Out.xs(go_o), Own.Env.n(ev), Own.Mch.m(mc), m1, pc, kc, s3, hb)
  exec.step_go.peel(nr, q0, m0, ev, cl, bank, vs, st, mc, pc, k, m1, hk, s3, hsi1, at1,
    Ex.peel.trans(go_o, m0, q0, Ex.peel.go(Cd.Out.count(q0), m0), pmq)(Own.Env.n(ev))(m1)(pc)(kc)(hb1))

def exec.step_go(+nr: Ck.Rule, +q0: Cd.Out, +m0: Cd.Out, +ev: Own.Env, +cl: Own.Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32,
  +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)), +htop: Li.Le(1n, Own.Env.top(ev)), +hsp: Li.Le(2n+Own.Cal.sp(cl), Nu.n16()),
  pmq: Ex.Peel(m0, q0), +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  +hb: Own.Blk(ev, Cd.Go(Cd.Out.count(q0), m0), Own.Mch.m(mc), pc, kc), at: Own.AtF(ev, cl, bank, mc, pc)) ->
  Step5R(nr, 2n, ev, cl, bank, vs, st, q0, mc):
  exec.step_go.of(nr, q0, m0, ev, cl, bank, vs, st, mc, pc, kc, pmq, hsi, hb,
    Exq.go.step(Host(nr), Cd.Out.count(q0), m0, Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.nt(st, ev, Nil{}), vs, Own.Cal.saved(cl), bank,
      Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev),
      Ic.state_inv.gs8(Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Md.Max(Own.Env.most(ev)), vs, Own.Cal.saved(cl), bank, Own.Mch.m(mc), Own.Env.most(ev), hsi),
      hvs_top, htop, hsp,
      Ic.state_inv.inv(Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Md.Max(Own.Env.most(ev)), vs, Own.Cal.saved(cl), bank, Own.Mch.m(mc), Own.Env.most(ev), hsi), hb, at))

def step5.to_out(+nr: Ck.Rule, +b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +st: Own.St, +st2: Own.St,
  +r: Cd.Out, +mc: Own.Mch, +hle: L.Le(Nat.add(b1, b2), bound),
  erun: @+oks: List<&2, Bool> -> {InsRun(nr, nf, body, vs, st, ev, oks) == InsRun(nr, nf, body2, vs2, st2, ev, oks) : Nt.Res},
  st5: Step5R(nr, b1, ev, cl, bank, vs2, st2, r, mc),
  go: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Kq.Same3(Own.Mch.m(mc), m1) -> Own.Blk(ev, r, m1, pc1, kc1) -> Own.SI(ev, cl, bank, vs2, st2, m1) ->
    Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k1, m1), pc1) ->
    ExecOut(nr, b2, nf, ev, cl, body2, vs2, st2, Mch.step0(nr, mc, ev, k1, m1))) ->
  ExecOut(nr, bound, nf, ev, cl, body, vs, st, mc):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))) = st5
  out.lift(nr, b1, b2, bound, nf, nf, ev, cl, body, body2, vs, vs2, st, st2, mc, k1, m1, hle, hk1, s3_1,
    Li.le([nf, k1], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}), erun,
    go(k1)(m1)(pc1)(kc1)(s3_1)(hb1)(hsi1)(at1))

def ins.run.let(+nr: Ck.Rule, nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.let{e, d}, ls, s, fs) == Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Ck.Ins.run(nr, nf, d, Nt.Wds.snoc(ls, w), s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.if(+nr: Ck.Rule, nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Nt.Res.if(Ck.State.test(nr, s, o, x, y, ls), u => Ck.Ins.run(nr, nf, h, ls, s, fs), u => Ck.Ins.run(nr, nf, m, ls, s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.cell(+nr: Ck.Rule, nf: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.cell{t, es, d}, ls, s, fs) == Nt.Res.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Ck.Ins.run(nr, nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.store(+nr: Ck.Rule, nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.store{a, i, e, d}, ls, s, fs) == Nt.Res.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, nf, d, ls, s2, fs)))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.set(+nr: Ck.Rule, nf: Nat, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.set{i, e, d}, ls, s, fs) == Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Ck.Ins.run(nr, nf, d, ls, Nt.State.set(s, i, w), fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.put(+nr: Ck.Rule, nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.put{a, x, e, d}, ls, s, fs) == Nt.Res.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), p => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, p, b), s2 => Ck.Ins.run(nr, nf, d, ls, s2, fs)))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.grow(+nr: Ck.Rule, nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.grow{e, d}, ls, s, fs) == Nt.Res.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(nr, nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_get(+nr: Ck.Rule, nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.flat_get{e, d}, ls, s, fs) == Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Ck.Ins.run(nr, nf, d, Nt.Wds.snoc(ls, w), s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_set(+nr: Ck.Rule, nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.flat_set{a, e, d}, ls, s, fs) == Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ck.Ins.run(nr, nf, d, ls, s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_grow(+nr: Ck.Rule, nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.flat_grow{e, d}, ls, s, fs) == Nt.Res.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(nr, nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.ret(+nr: Ck.Rule, nf: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.ret{e}, ls, s, fs) == Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.ret{w, s}) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.trap(+nr: Ck.Rule, nf: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Nt.Ins.trap{}, ls, s, fs) == Nt.Res.trap{} : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.fix.none(+nr: Ck.Rule, nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins,
  +ls: List<&2, Nt.Wd>, +st: Own.St, +ev: Own.Env, +oks: List<&2, Bool>,
  h: {TestRun(nr, o, x, y, ls, st) == None{} : Maybe<&2, Bool>}) ->
  {InsRun(nr, nf, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, st, ev, oks) == Nt.Res.wrong{} : Nt.Res}:
  match nf:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(nr, a, ls, st), w => InsRun(nr, 0n, d, Nt.Wds.snoc(ls, w), st, ev, oks), _ => Nt.Res.more{}),
        TestRun(nr, o, x, y, ls, st), None{}, h)
    case 1n+p:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(nr, a, ls, st), w => InsRun(nr, 1n+p, d, Nt.Wds.snoc(ls, w), st, ev, oks),
        _ => Nt.Res.words(ExpsRun(nr, es, ls, st), +ws0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws0)),
          b => Nt.Res.need(InsRun(nr, p, b, ws0, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, Own.Env.fs(ev)))))),
        TestRun(nr, o, x, y, ls, st), None{}, h)

def ins.run.fix.true(+nr: Ck.Rule, nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins,
  +ls: List<&2, Nt.Wd>, +st: Own.St, +ev: Own.Env, +oks: List<&2, Bool>,
  h: {TestRun(nr, o, x, y, ls, st) == Some{True{}} : Maybe<&2, Bool>}) ->
  {InsRun(nr, nf, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, st, ev, oks) ==
   Nt.Res.word(ExpRun(nr, a, ls, st), w => InsRun(nr, nf, d, Nt.Wds.snoc(ls, w), st, ev, oks)) : Nt.Res}:
  match nf:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(nr, a, ls, st), w => InsRun(nr, 0n, d, Nt.Wds.snoc(ls, w), st, ev, oks), _ => Nt.Res.more{}),
        TestRun(nr, o, x, y, ls, st), Some{True{}}, h)
    case 1n+p:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(nr, a, ls, st), w => InsRun(nr, 1n+p, d, Nt.Wds.snoc(ls, w), st, ev, oks),
        _ => Nt.Res.words(ExpsRun(nr, es, ls, st), +ws0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws0)),
          b => Nt.Res.need(InsRun(nr, p, b, ws0, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, Own.Env.fs(ev)))))),
        TestRun(nr, o, x, y, ls, st), Some{True{}}, h)

def state.cell.gs.split(+nr: Ck.Rule, gs_r: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +ct: Nt.Cell, +vals: List<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, h => Sigma<&2, &2, List<&2, Nt.Wd>, gs_rest => {gs_r == Con{Nt.Wd.adr{h}, gs_rest} : List<&2, Nt.Wd>}>>,
    {Ck.State.cell(nr, Nt.State{ws, gs_r, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>:
  match gs_r:
    case Nil{}: Inr{picked(Ck.Cell.ok(nr, ct, Ck.State.next(Nt.State{ws, Nil{}, pg, max, oks}), List.length(&2, Nt.Wd, vals)), Nt.State.cell(Nt.State{ws, Nil{}, pg, max, oks}, ct, vals), {==})}
    case Con{+w, +gs_rest}:
      Own.with.split(Nat, h0 => {w == Nt.Wd.adr{h0} : Nt.Wd},
        {Nt.State.cell(Nt.State{ws, Con{w, gs_rest}, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made},
        Either<&2, &2, Sigma<&2, &2, Nat, h => Sigma<&2, &2, List<&2, Nt.Wd>, gs_r0 => {Con{w, gs_rest} == Con{Nt.Wd.adr{h}, gs_r0} : List<&2, Nt.Wd>}>>,
          {Ck.State.cell(nr, Nt.State{ws, Con{w, gs_rest}, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>,
        Own.wd.split.adr(w, Nt.Made, x => Nt.State.cell(Nt.State{ws, Con{x, gs_rest}, pg, max, oks}, ct, vals), Nt.Made.wrong{}, {==}),
        +h0 => ew => Inl{(h0, (gs_rest, Equal.cong(Nt.Wd, List<&2, Nt.Wd>, z => Con{z, gs_rest}, w, Nt.Wd.adr{h0}, ew)))},
        er => Inr{picked(Ck.Cell.ok(nr, ct, Ck.State.next(Nt.State{ws, Con{w, gs_rest}, pg, max, oks}), List.length(&2, Nt.Wd, vals)), Nt.State.cell(Nt.State{ws, Con{w, gs_rest}, pg, max, oks}, ct, vals), er)})

def GoSnoc(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +d_ins: Nt.Ins, +r: Cd.Out, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +mc: Own.Mch) -> Type:
  @+w: Nt.Wd -> @+st2: Own.St -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> @+gs1: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(Own.Mch.m(mc), m1) -> Own.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w), m1, pc1, kc1) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w), st2, m1) -> Own.AtF(ev, cl, bank, Mch.step(nr, mc, ev, k1, m1, gs1), pc1) ->
    ExecOut(nr, InsBound(hp, nf, d_ins, Own.Env.fs(ev)), nf, ev, cl, d_ins, Nt.Wds.snoc(vs, w), st2, Mch.step(nr, mc, ev, k1, m1, gs1))

def GoSame(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +d_ins: Nt.Ins, +r: Cd.Out, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +mc: Own.Mch) -> Type:
  @+st2: Own.St -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Kq.Same3(Own.Mch.m(mc), m1) -> Own.PostOut(ev, Cd.Ins.code(d_ins, Nv.Wds.length(vs), r), m1, pc1, kc1) ->
    Own.SI(ev, cl, bank, vs, st2, m1) -> Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k1, m1), pc1) ->
    ExecOut(nr, InsBound(hp, nf, d_ins, Own.Env.fs(ev)), nf, ev, cl, d_ins, vs, st2, Mch.step0(nr, mc, ev, k1, m1))

def GoCallee(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +u: Nat) -> Type:
  @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 -> @+f0: Nt.Fn -> @+ar: Nat -> {Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>} ->
    EnvOk(nr, ev, Own.Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev))) ->
    Own.CodeOk(Own.Env.at(ev, Nt.Fn.rt{u}), body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, ws_args, m1, U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev))) ->
    Own.SI(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st, m1) ->
    Own.AtF(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1)) ->
    ExecOut(nr, InsBound(hp, p, body_f, Own.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), body_f, ws_args, st, Mch.step0(nr, mc, ev, k1, m1))

# what the run under the rule gives for a call of the function u with the code b
def CallRun(+nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +xs: List<&2, Nt.Wd>, +st: Own.St, +ev: Own.Env, +oks: List<&2, Bool>) -> Nt.Res:
  +fs = Own.Env.fs(ev)
  Ck.Call.run(nr, Nt.Fn.rt{u}, xs, Own.St.nt(st, ev, oks), Nt.Ins.run(p, b, xs, Own.St.nt(st, ev, oks), fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs))

def call.if(b: Bool, +o: Ck.Rule, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: {b == False{} : Bool}) -> {Ck.Call.if(b, o, f, ws, s, all, go) == go(ws)(s) : Nt.Res}:
  match b h:
    case True{} x:
      K.ft({Ck.Call.if(True{}, o, f, ws, s, all, go) == go(ws)(s) : Nt.Res}, x)
    case False{} _:
      {==}

def call.plain(+nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +xs: List<&2, Nt.Wd>, +st: Own.St, +ev: Own.Env, +oks: List<&2, Bool>, +m: Ask(nr, Own.Env.fs(ev)), nb: {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == False{} : Bool}) ->
  {CallRun(nr, p, u, b, xs, st, ev, oks) == InsRun(nr, p, b, xs, st, ev, oks) : Nt.Res}:
  +fs = Own.Env.fs(ev)
  call.if(Ck.Marked(nr, Nt.Fn.rt{u}), nr, Nt.Fn.rt{u}, xs, Own.St.nt(st, ev, oks), Nt.Ins.run(p, b, xs, Own.St.nt(st, ev, oks), fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs),
    Equal.trans(Bool, Ck.Marked(nr, Nt.Fn.rt{u}), Ly.Fn.is_bulk(Nt.Fn.rt{u}), False{}, marked.is(nr, Nt.Fn.rt{u}, ask.mark(nr, fs, m)), nb))

# A call of a function with a mark, from its first word on to the word behind the call: the run is wrong, or it is too short, or the lane comes back with what it gives. cl: the frame of the callee
def MarkOut(+nr: Ck.Rule, +bound: Nat, +p: Nat, +ev: Own.Env, +cl: Own.Cal, +u: Nat, +body: Nt.Ins, +ws: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch) -> Type:
  +sp0 = Own.Cal.sp(cl)
  Either<&2, &1, {CallRun(nr, p, u, body, ws, st, ev, Nil{}) == Nt.Res.wrong{} : Nt.Res}, Either<&2, &1, {CallRun(nr, p, u, body, ws, st, ev, Nil{}) == Nt.Res.more{} : Nt.Res},
    Sigma<&2, &1, Nt.Wd, w_out => Sigma<&2, &1, List<&2, Nt.Wd>, ws2 => Sigma<&2, &1, List<&2, Nt.Wd>, gs_r2 => Sigma<&2, &1, Nat, pg2 => Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m2 => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 =>
      Ce.P2T(
        K.P2(K.P2(L.Le(k, bound), Gw.GrantsKept(Own.Mch.gs(mc), gs2)), K.P2(Kq.Same3(Own.Mch.m(mc), m2),
          K.P2(Ss.StateInv(Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), ws2, gs_r2, pg2, Md.Max(Own.Env.most(ev)), Nt.Wds.snoc(Own.Cal.vs(cl), w_out), Own.Cal.cs(cl), Own.Cal.bank(cl), m2, Own.Env.most(ev)),
            Aw.At(Sure.Steps(Host(nr), k, Own.Mch.cfg(mc), Own.Env.most(ev)), m2, U32.add(Own.Cal.pc(cl), 4),
              U32.from_nat(Fr.Fp(sp0, Own.Env.top(ev), Own.Cal.bank(cl))), U32.from_nat(Fr.Alt(sp0, Own.Env.top(ev), Own.Cal.bank(cl))), U32.from_nat(sp0), Own.Env.two(ev), 4294967295, gs2, Own.Env.xs(ev), Own.Env.qs(ev))))),
        @+oks: List<&2, Bool> -> {CallRun(nr, p, u, body, ws, st, ev, oks) == Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, Md.Max(Own.Env.most(ev)), oks}} : Nt.Res})>>>>>>>>>

def GoMark(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +u: Nat) -> Type:
  {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == True{} : Bool} -> @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+to_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 -> @+f0: Nt.Fn -> @+ar: Nat ->
    {Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>} -> Re.Place.at(Own.Env.n(ev), Nt.Fn.rt{u}, at_f) -> Ly.Lead(Nt.Fn.rt{u}, m1, at_f, to_f) ->
    EnvOk(nr, ev, Own.Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev))) ->
    Own.CodeOk(Own.Env.at(ev, Nt.Fn.rt{u}), body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, ws_args, m1, U32.add(to_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev))) ->
    Own.SI(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st, m1) ->
    Own.AtF(ev, Own.Cal.push(cl, pc_c, bank, vs), False{}, Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1)) ->
    MarkOut(nr, CalBound(hp, p, Own.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), u, body_f, ws_args, st, Mch.step0(nr, mc, ev, k1, m1))

def Wants(w: Maybe<&2, Nt.Fn>, +g: Nt.Fn) -> Data:
  match w:
    case Some{f}:
      {g == f : Nt.Fn}
    case None{}:
      Unit

# w: the function that the jump names, and none for a goto
def GoTail(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +st: Own.St, +mc: Own.Mch, +w: Maybe<&2, Nt.Fn>) -> Type:
  @+ws_args: List<&2, Nt.Wd> -> @+g: Nt.Fn -> @+body_g: Nt.Ins -> @+at_g: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_g: U32 -> Wants(w, g) -> @+f0: Nt.Fn -> @+ar: Nat -> {Nt.Fun.find(Own.Env.fs(ev), g) == Some{Nt.Fun{f0, ar, body_g}} : Maybe<&2, Nt.Fun>} -> {Ly.Fn.is_bulk(g) == False{} : Bool} ->
    EnvOk(nr, ev, cl, m1, Nt.Fn.depth(g, Own.Env.ds(ev))) ->
    Own.CodeOk(Own.Env.at(ev, g), body_g, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, ws_args, m1, U32.add(at_g, 1), kc_g, Nt.Fn.depth(g, Own.Env.ds(ev))) ->
    Own.SI(ev, cl, Bool.not(bank), ws_args, st, m1) ->
    Own.AtF(ev, cl, Bool.not(bank), Mch.step0(nr, mc, ev, k1, m1), U32.add(at_g, 1)) ->
    ExecOut(nr, InsBound(hp, p, body_g, Own.Env.fs(ev)), p, ev, cl, body_g, ws_args, st, Mch.step0(nr, mc, ev, k1, m1))

def exec.let.of(+nr: Ck.Rule, +hp: Nat, me: Maybe<&2, Nt.Wd>, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw: Own.Iwo(ev, Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.let{e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.let{e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.let{e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.let{e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.let{e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(nr, e, vs, st), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.let(nr, nf, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+w} +esome:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +_tu11 = Ex.out.top.exp(e, t, t, d0)
      +h1t = Own.le2.fst(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0)), Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0)), _tu11)
      +hdt = Own.le2.snd(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0)), Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0)), _tu11)
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0)), Own.Env.top(ev), h1t, htop_o)
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0)), Own.Env.top(ev), hdt, htop_o)
      +_tu12 = Isq.step.let(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank,
        e, w, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
        hvs_top, htop_o, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hve, esome, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(nr, Ex.Exp.budget(e), ev, cl, bank, Nt.Wds.snoc(vs, w), st, d0, d0, mc, _tu12)
      st5 = iwo_step5.st(nr, Ex.Exp.budget(e), ev, cl, bank, Nt.Wds.snoc(vs, w), st, d0, d0, mc, _tu12)
      step5.to_out(nr, Ex.Exp.budget(e), InsBound(hp, nf, d_ins, Own.Env.fs(ev)), InsBound(hp, nf, Nt.Ins.let{e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.let{e, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w), st, st, d0, mc, K.le.refl(InsBound(hp, nf, Nt.Ins.let{e, d_ins}, Own.Env.fs(ev))),
        +oks => Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.let{e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(ExpRun(nr, e, vs, st), w0 => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w0), st, ev, oks)),
          InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks),
          ins.run.let(nr, nf, e, d_ins, vs, Own.St.nt(st, ev, oks), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w0 => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w0), st, ev, oks)),
            ExpRun(nr, e, vs, st), Some{w}, esome)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 =>
          go_d(w)(st)(k1)(m1)(pc1)(kc1)(Own.Mch.gs(mc))(s3)(Own.post.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, hvs1, htd, hiw_d, hb1))(hsi1)(at1))

def exec.if.branch(+nr: Ck.Rule, +hp: Nat, res: Bool, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch,
  +evx: {ExpRun(nr, x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {ExpRun(nr, y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +evt: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +ht_h0: Own.BTop(ev, Cd.Ins.code(h_ins, Nv.Wds.length(vs), Cd.Ins.code(m_ins, Nv.Wds.length(vs), r))),
  +hiw_h0: Own.Iwo(ev, Cd.Ins.code(h_ins, Nv.Wds.length(vs), Cd.Ins.code(m_ins, Nv.Wds.length(vs), r))),
  st5: Step5R(nr, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st,
    Bool.pick(Cd.Out, res, Cd.Ins.code(h_ins, Nv.Wds.length(vs), Cd.Ins.code(m_ins, Nv.Wds.length(vs), r)),
      Cd.Ins.code(m_ins, Nv.Wds.length(vs), r)), mc),
  go_h: GoSame(nr, hp, nf, h_ins, Cd.Ins.code(m_ins, Nv.Wds.length(vs), r), ev, cl, bank, vs, mc),
  go_m: GoSame(nr, hp, nf, m_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc):
  match res evt st5:
    case True{} +et st0:
      +t = Nv.Wds.length(vs)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      +h0 = Cd.Ins.code(h_ins, t, Cd.Ins.code(m_ins, t, r))
      +et_st = test.run.eq(nr, o, x, y, vs, st, xw, yw, Some{True{}}, evx, evy, et)
      step5.to_out(nr, bt, InsBound(hp, nf, h_ins, Own.Env.fs(ev)), InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Own.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.if{o, x, y, h_ins, m_ins}, h_ins, vs, vs, st, st, h0, mc,
        Ct.le.add(bt, bt, InsBound(hp, nf, h_ins, Own.Env.fs(ev)), Nat.max(InsBound(hp, nf, h_ins, Own.Env.fs(ev)), InsBound(hp, nf, m_ins, Own.Env.fs(ev))),
          K.le.refl(bt), Mx.max.l(InsBound(hp, nf, h_ins, Own.Env.fs(ev)), InsBound(hp, nf, m_ins, Own.Env.fs(ev)))),
        +oks => Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, oks),
          Nt.Res.if(TestRun(nr, o, x, y, vs, st), _ => InsRun(nr, nf, h_ins, vs, st, ev, oks), _ => InsRun(nr, nf, m_ins, vs, st, ev, oks)),
          InsRun(nr, nf, h_ins, vs, st, ev, oks),
          ins.run.if(nr, nf, o, x, y, h_ins, m_ins, vs, Own.St.nt(st, ev, oks), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => InsRun(nr, nf, h_ins, vs, st, ev, oks), _ => InsRun(nr, nf, m_ins, vs, st, ev, oks)),
            TestRun(nr, o, x, y, vs, st), Some{True{}}, et_st)),
        st0, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_h(st)(k1)(m1)(pc1)(kc1)(s3)((ht_h0, (hiw_h0, hb1)))(hsi1)(at1))
    case False{} +ef st0:
      +t = Nv.Wds.length(vs)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      +m0 = Cd.Ins.code(m_ins, t, r)
      +h0 = Cd.Ins.code(h_ins, t, m0)
      +ef_st = test.run.eq(nr, o, x, y, vs, st, xw, yw, Some{False{}}, evx, evy, ef)
      +ht_m0 = K.le.trans(Ex.Out.top(m0), Ex.Out.top(h0), Own.Env.top(ev), Is.out.top.ins_code.ge(h_ins, t, m0), ht_h0)
      +hiw_m0 = Is.iwo.drop_ins_code(h_ins, t, m0, Own.Env.n(ev), hiw_h0)
      step5.to_out(nr, bt, InsBound(hp, nf, m_ins, Own.Env.fs(ev)), InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Own.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.if{o, x, y, h_ins, m_ins}, m_ins, vs, vs, st, st, m0, mc,
        Ct.le.add(bt, bt, InsBound(hp, nf, m_ins, Own.Env.fs(ev)), Nat.max(InsBound(hp, nf, h_ins, Own.Env.fs(ev)), InsBound(hp, nf, m_ins, Own.Env.fs(ev))),
          K.le.refl(bt), Mx.max.r(InsBound(hp, nf, h_ins, Own.Env.fs(ev)), InsBound(hp, nf, m_ins, Own.Env.fs(ev)))),
        +oks => Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, oks),
          Nt.Res.if(TestRun(nr, o, x, y, vs, st), _ => InsRun(nr, nf, h_ins, vs, st, ev, oks), _ => InsRun(nr, nf, m_ins, vs, st, ev, oks)),
          InsRun(nr, nf, m_ins, vs, st, ev, oks),
          ins.run.if(nr, nf, o, x, y, h_ins, m_ins, vs, Own.St.nt(st, ev, oks), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => InsRun(nr, nf, h_ins, vs, st, ev, oks), _ => InsRun(nr, nf, m_ins, vs, st, ev, oks)),
            TestRun(nr, o, x, y, vs, st), Some{False{}}, ef_st)),
        st0, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_m(st)(k1)(m1)(pc1)(kc1)(s3)((ht_m0, (hiw_m0, hb1)))(hsi1)(at1))

def exec.if.test(+nr: Ck.Rule, +hp: Nat, mt: Maybe<&2, Bool>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emt: {Nt.Test.run(o, xw, yw) == mt : Maybe<&2, Bool>},
  +evx: {ExpRun(nr, x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {ExpRun(nr, y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_h: GoSame(nr, hp, nf, h_ins, Cd.Ins.code(m_ins, Nv.Wds.length(vs), r), ev, cl, bank, vs, mc),
  go_m: GoSame(nr, hp, nf, m_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc):
  match mt emt:
    case None{} enone:
      +ew = test.run.eq(nr, o, x, y, vs, st, xw, yw, None{}, evx, evy, enone)
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, Nil{}),
          Nt.Res.if(TestRun(nr, o, x, y, vs, st), _ => InsRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nr, nf, m_ins, vs, st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.if(nr, nf, o, x, y, h_ins, m_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => InsRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nr, nf, m_ins, vs, st, ev, Nil{})),
            TestRun(nr, o, x, y, vs, st), None{}, ew)))
    case Some{+res} +eres:
      +t = Nv.Wds.length(vs)
      +m0 = Cd.Ins.code(m_ins, t, r)
      +h0 = Cd.Ins.code(h_ins, t, m0)
      +_tu13 = Isq.step.test(Host(nr), o, x, y, h0, m0, xw, yw, res, Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st),
        vs, Own.Cal.saved(cl), bank, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
        Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
        hvo, hvx, hvy, evx, evy, eres, hiw, hsi, Is.peel.ins_code(h_ins, t, m0), hb, at)
      +hiw_h0 = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st, h0, Bool.pick(Cd.Out, res, h0, m0), mc, _tu13)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st, h0, Bool.pick(Cd.Out, res, h0, m0), mc, _tu13)
      exec.if.branch(nr, hp, res, nf, o, x, y, h_ins, m_ins, r, xw, yw, ev, cl, bank, vs, st, mc, evx, evy, eres,
        Own.top.of_test(ev, o, x, y, t, h0, m0, htop_o), hiw_h0, st5, go_h, go_m)

def exec.if.of(+nr: Ck.Rule, +hp: Nat, mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emx: {ExpRun(nr, x, vs, st) == mx : Maybe<&2, Nt.Wd>}, emy: {ExpRun(nr, y, vs, st) == my : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_h: GoSame(nr, hp, nf, h_ins, Cd.Ins.code(m_ins, Nv.Wds.length(vs), r), ev, cl, bank, vs, mc),
  go_m: GoSame(nr, hp, nf, m_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc):
  match mx my emx emy:
    case None{} _ ex _:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, Nil{}),
          Nt.Res.if(TestRun(nr, o, x, y, vs, st), _ => InsRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nr, nf, m_ins, vs, st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.if(nr, nf, o, x, y, h_ins, m_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.if(Nt.Exp.test.run(o, z, ExpRun(nr, y, vs, st)), _ => InsRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nr, nf, m_ins, vs, st, ev, Nil{})),
            ExpRun(nr, x, vs, st), None{}, ex)))
    case Some{+xw} None{} ex ey:
      +et = K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, a => b => Nt.Exp.test.run(o, a, b),
        ExpRun(nr, x, vs, st), Some{xw}, ExpRun(nr, y, vs, st), None{}, ex, ey)
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, Nil{}),
          Nt.Res.if(TestRun(nr, o, x, y, vs, st), _ => InsRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nr, nf, m_ins, vs, st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.if(nr, nf, o, x, y, h_ins, m_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => InsRun(nr, nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nr, nf, m_ins, vs, st, ev, Nil{})),
            TestRun(nr, o, x, y, vs, st), None{}, et)))
    case Some{+xw} Some{+yw} ex ey:
      exec.if.test(nr, hp, Nt.Test.run(o, xw, yw), nf, o, x, y, h_ins, m_ins, r, xw, yw, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, ex, ey, eo, hvs_top, htop_o, hvo, hvx, hvy, hiw, hsi, hb, at, go_h, go_m)

def exec.cell.ok(+nr: Ck.Rule, +hp: Nat, ok: Bool, +nf: Nat, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +vals: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)) && Room(ct, vals, h, pg) == ok : Bool},
  +evws: {ExpsRun(nr, es, vs, Own.St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hv: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi: Own.SI(ev, cl, bank, vs, Own.St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, Own.St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}, mc):
  match ok eok:
    case False{} ef:
      +st : Own.St = Own.St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nr, nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(ExpsRun(nr, es, vs, st), xs0 => Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
          Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, Nil{}), ct, vals), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.cell(nr, nf, ct, es, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
            ExpsRun(nr, es, vs, st), Some{vals}, evws),
          made(nr, False{}, ct, vals, h, ws, gs_rest, pg, Md.Max(Own.Env.most(ev)), Nil{}, w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)), ef)))
    case True{} +et:
      +ek = K.and.r(Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)), Room(ct, vals, h, pg), et)
      +hq = cell.host(nr, ct, h, K.and.l(Ck.Fork.ok(nr, ct, h), Ck.Puts.ok(nr, h, List.length(&2, Nt.Wd, vals)), K.and.l(Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)), Room(ct, vals, h, pg), et)))
      +st : Own.St = Own.St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +h12 = K.and.l(Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), Nt.Cell.fits(ct, Nv.Wds.length(vals), vals), ek)
      +hfits = K.and.r(Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), Nt.Cell.fits(ct, Nv.Wds.length(vals), vals), ek)
      +hgt1 = K.and.l(Nat.is_lt(1n, h), Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), h12)
      +hlen = K.and.r(Nat.is_lt(1n, h), Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), h12)
      +_tu14 = Isq.exps.runs.eval(Host(nr), es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vals, evws)
      +elen_v = exps_eval.len(nr, es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, _tu14)
      +hev = exps_eval.ev(nr, es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, _tu14)
      +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, t, d0)
      +ht_gn = K.le.trans(Ex.Out.top(gnew), Ex.Out.top(Cd.Cell.put(ct, es, t, d0)), Own.Env.top(ev), Is.out.top.cell_fields.ge(ct, es, t, gnew), htop_o)
      +_tu15 = Is.out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, t, d0)
      +g1 = Own.le2.fst(1n+t, Ex.Out.top(gnew), Ex.Out.top(d0), Ex.Out.top(gnew), _tu15)
      +gd = Own.le2.snd(1n+t, Ex.Out.top(gnew), Ex.Out.top(d0), Ex.Out.top(gnew), _tu15)
      +w_out : Nt.Wd = Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}
      +st2 : Own.St = Own.St{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg}
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(gnew), Own.Env.top(ev), g1, ht_gn)
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(gnew), Own.Env.top(ev), gd, ht_gn)
      +_tu16 = Isq.step.cell(Host(nr), ct, es, vals, Own.Env.n(ev), Own.Env.top(ev), ws, h, gs_rest, pg, vs, Own.Cal.saved(cl), bank, d0,
        Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
        hvs_top, htop_o, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
        hv, elen_v, hev, hgt1, hlen, hfits, hiw, hsi, hb, at, hq, K.and.r(Ck.Fork.ok(nr, ct, h), Ck.Puts.ok(nr, h, List.length(&2, Nt.Wd, vals)), K.and.l(Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)), Room(ct, vals, h, pg), et)))
      +hiw_d = iwo_step5.iwo(nr, Is.CellBudget(es), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, d0, d0, mc, _tu16)
      st5 = iwo_step5.st(nr, Is.CellBudget(es), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, d0, d0, mc, _tu16)
      step5.to_out(nr, Is.CellBudget(es), InsBound(hp, nf, d_ins, Own.Env.fs(ev)), InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.cell{ct, es, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, d0, mc, K.le.refl(InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, Own.Env.fs(ev))),
        +oks => K.trans3(Nt.Res, InsRun(nr, nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, oks),
          Nt.Res.words(ExpsRun(nr, es, vs, st), xs0 => Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, oks), ct, xs0), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
          Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, oks), ct, vals), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
          InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, oks),
          ins.run.cell(nr, nf, ct, es, d_ins, vs, Own.St.nt(st, ev, oks), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, oks), ct, xs0), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
            ExpsRun(nr, es, vs, st), Some{vals}, evws),
          made(nr, True{}, ct, vals, h, ws, gs_rest, pg, Md.Max(Own.Env.most(ev)), oks, w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)), et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 =>
          go_d(w_out)(st2)(k1)(m1)(pc1)(kc1)(Own.Mch.gs(mc))(s3)(Own.post.snoc(ev, d_ins, r, vs, w_out, m1, pc1, kc1, hvs1, htd, hiw_d, hb1))(hsi1)(at1))

def exec.cell.of(+nr: Ck.Rule, +hp: Nat, mws: Maybe<&2, List<&2, Nt.Wd>>, +nf: Nat, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  +emws: {ExpsRun(nr, es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hv: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(ExpsRun(nr, es, vs, st), xs0 => Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.cell(nr, nf, ct, es, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
            ExpsRun(nr, es, vs, st), None{}, enone)))
    case Some{+vals} +evws:
      Own.with.split2(Nat, List<&2, Nt.Wd>, h => gs_rest => {Own.St.gs_r(st) == Con{Nt.Wd.adr{h}, gs_rest} : List<&2, Nt.Wd>},
        {Ck.State.cell(nr, Own.St.nt(st, ev, Nil{}), ct, vals) == Nt.Made.wrong{} : Nt.Made},
        ExecOut(nr, InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc),
        state.cell.gs.split(nr, Own.St.gs_r(st), Own.St.ws(st), Own.St.pg(st), Md.Max(Own.Env.most(ev)), Nil{}, ct, vals),
        +h => +gs_rest => +egs =>
          +est : {st == Own.St{Own.St.ws(st), Con{Nt.Wd.adr{h}, gs_rest}, Own.St.pg(st)} : Own.St} =
            Equal.trans(Own.St, st, Own.St{Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st)}, Own.St{Own.St.ws(st), Con{Nt.Wd.adr{h}, gs_rest}, Own.St.pg(st)},
              Own.st.eta(st), Equal.cong(List<&2, Nt.Wd>, Own.St, g => Own.St{Own.St.ws(st), g, Own.St.pg(st)}, Own.St.gs_r(st), Con{Nt.Wd.adr{h}, gs_rest}, egs))
          %Equal.sym(Own.St, st, Own.St{Own.St.ws(st), Con{Nt.Wd.adr{h}, gs_rest}, Own.St.pg(st)}, est) :
            ExecOut(nr, InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, _, mc)
          exec.cell.ok(nr, hp, Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)) && Room(ct, vals, h, Own.St.pg(st)),
            nf, ct, es, d_ins, r, vals, h, gs_rest, ev, cl, bank, vs, Own.St.ws(st), Own.St.pg(st), mc, pc, kc, d, {==},
            (%est : {ExpsRun(nr, es, vs, _) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>}; evws),
            eo, hvs_top, htop_o, hv, hiw, (%est : Own.SI(ev, cl, bank, vs, _, Own.Mch.m(mc)); hsi), hb, at, go_d),
        er =>
          out.wrong(nr, InsBound(hp, nf, Nt.Ins.cell{ct, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc,
            K.trans3(Nt.Res, InsRun(nr, nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, Nil{}),
              Nt.Res.words(ExpsRun(nr, es, vs, st), xs0 => Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
              Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, Nil{}), ct, vals), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
              Nt.Res.wrong{}, ins.run.cell(nr, nf, ct, es, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
              Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Ck.State.cell(nr, Own.St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                ExpsRun(nr, es, vs, st), Some{vals}, evws),
              Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
                Ck.State.cell(nr, Own.St.nt(st, ev, Nil{}), ct, vals), Nt.Made.wrong{}, er))))

def exec.store.ok(+nr: Ck.Rule, +hp: Nat, ok: Bool, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +b: Nat, +ew: Nt.Wd, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Ck.Put.ok(nr, b) && Has(b, Own.St.pg(st)) == ok : Bool},
  +eva: {ExpRun(nr, a, vs, st) == Some{aw} : Maybe<&2, Nt.Wd>}, +eplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +eve: {ExpRun(nr, e, vs, st) == Some{ew} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(ExpRun(nr, a, vs, st), i), Nt.Wd.plus(Some{aw}, i), Some{b},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), ExpRun(nr, a, vs, st), Some{aw}, eva), eplus)
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, InsRun(nr, nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(ExpRun(nr, a, vs, st), i), b0 => Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b0, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
          Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
          Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b, ew), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.store(nr, nf, a, i, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b0, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
            Nt.Wd.plus(ExpRun(nr, a, vs, st), i), Some{b}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
            ExpRun(nr, e, vs, st), Some{ew}, eve),
          stored(nr, False{}, b, ew, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Md.Max(Own.Env.most(ev)), Nil{}, s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)), ef)))
    case True{} +et:
      +ek = K.and.r(Ck.Put.ok(nr, b), Has(b, Own.St.pg(st)), et)
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(ExpRun(nr, a, vs, st), i), Nt.Wd.plus(Some{aw}, i), Some{b},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), ExpRun(nr, a, vs, st), Some{aw}, eva), eplus)
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +u = Cd.Exp.next(a, False{}, t)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), i, d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.need(e, True{}, u, p1)), Own.Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, True{}, u, p1))); Is.out.top.need.ge(e, True{}, u, p1)),
        K.le.trans(Ex.Out.top(Cd.Exp.need(e, True{}, u, p1)), Ex.Out.top(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, t, r)), Own.Env.top(ev), Is.out.top.need.ge(a, False{}, t, Cd.Exp.need(e, True{}, u, p1)), htop_o))
      +st2 = Own.St.set_ws(st, Nt.Wds.set(Own.St.ws(st), b, ew))
      +_tu18 = Isq.step.store(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank,
        a, i, e, aw, b, ew, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
        Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
        hva, hve, eva, eve, eplus, K.and.l(Nt.Mem.has(b, Own.St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), ek),
        Own.bool.not_eq.false(b, K.and.r(Nt.Mem.has(b, Own.St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), ek)), hiw, hsi, hb, at, K.and.l(Ck.Put.ok(nr, b), Has(b, Own.St.pg(st)), et))
      +hiw_d = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu18)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu18)
      step5.to_out(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), InsBound(hp, nf, d_ins, Own.Env.fs(ev)), InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.store{a, i, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, Own.Env.fs(ev))),
        +oks => K.trans4(Nt.Res, InsRun(nr, nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, oks),
          Nt.Res.adr(Nt.Wd.plus(ExpRun(nr, a, vs, st), i), b0 => Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, oks), b0, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
          Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, oks), b, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
          Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, oks), b, ew), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
          InsRun(nr, nf, d_ins, vs, st2, ev, oks), ins.run.store(nr, nf, a, i, e, d_ins, vs, Own.St.nt(st, ev, oks), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, oks), b0, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
            Nt.Wd.plus(ExpRun(nr, a, vs, st), i), Some{b}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, oks), b, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
            ExpRun(nr, e, vs, st), Some{ew}, eve),
          stored(nr, True{}, b, ew, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Md.Max(Own.Env.most(ev)), oks, s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)), et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def exec.store.e(+nr: Ck.Rule, +hp: Nat, me: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +b: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eva: {ExpRun(nr, a, vs, st) == Some{aw} : Maybe<&2, Nt.Wd>}, +eplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(ExpRun(nr, a, vs, st), i), Nt.Wd.plus(Some{aw}, i), Some{b},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), ExpRun(nr, a, vs, st), Some{aw}, eva), eplus)
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nr, nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(ExpRun(nr, a, vs, st), i), b0 => Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b0, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
          Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.store(nr, nf, a, i, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b0, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
            Nt.Wd.plus(ExpRun(nr, a, vs, st), i), Some{b}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
            ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+ew} eve:
      exec.store.ok(nr, hp, Ck.Put.ok(nr, b) && Has(b, Own.St.pg(st)), nf, a, i, e, d_ins, r, aw, b, ew, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eva, eplus, eve, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d)

def exec.store.plus(+nr: Ck.Rule, +hp: Nat, mp: Maybe<&2, Nat>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emp: {Nt.Wd.plus(Some{aw}, i) == mp : Maybe<&2, Nat>}, +eva: {ExpRun(nr, a, vs, st) == Some{aw} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match mp emp:
    case None{} enone:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(ExpRun(nr, a, vs, st), i), Nt.Wd.plus(Some{aw}, i), None{},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), ExpRun(nr, a, vs, st), Some{aw}, eva), enone)
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(ExpRun(nr, a, vs, st), i), b0 => Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b0, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.store(nr, nf, a, i, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b0, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
            Nt.Wd.plus(ExpRun(nr, a, vs, st), i), None{}, ep)))
    case Some{+b} eplus:
      exec.store.e(nr, hp, ExpRun(nr, e, vs, st), nf, a, i, e, d_ins, r, aw, b, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eva, eplus, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d)

def exec.store.of(+nr: Ck.Rule, +hp: Nat, ma: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  ema: {ExpRun(nr, a, vs, st) == ma : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match ma ema:
    case None{} enone:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.store{a, i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(ExpRun(nr, a, vs, st), i), b0 => Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b0, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.store(nr, nf, a, i, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.adr(Nt.Wd.plus(z, i), b0 => Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Ck.State.store(nr, Own.St.nt(st, ev, Nil{}), b0, w), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
            ExpRun(nr, a, vs, st), None{}, enone)))
    case Some{+aw} eva:
      exec.store.plus(nr, hp, Nt.Wd.plus(Some{aw}, i), nf, a, i, e, d_ins, r, aw, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eva, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d)

def exec.set.of(+nr: Ck.Rule, +hp: Nat, me: Maybe<&2, Nt.Wd>, +nf: Nat, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +hi8: {Va.Reg.is_set(i) == True{} : Bool}, +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.set{i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.set{i, e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.set{i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.set{i, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.set{i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(nr, e, vs, st), w => InsRun(nr, nf, d_ins, vs, Own.St.set_gs(st, Nt.Wds.set(Own.St.gs_r(st), i, w)), ev, Nil{})),
          Nt.Res.wrong{}, ins.run.set(nr, nf, i, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => InsRun(nr, nf, d_ins, vs, Own.St.set_gs(st, Nt.Wds.set(Own.St.gs_r(st), i, w)), ev, Nil{})),
            ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+w} +esome:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +p1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, t), d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, t, r)), Own.Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, True{}, t, p1))); Is.out.top.need.ge(e, True{}, t, p1)), htop_o)
      +st2 = Own.St.set_gs(st, Nt.Wds.set(Own.St.gs_r(st), i, w))
      +_tu19 = Isq.step.set(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank,
        i, e, w, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
        hi8, Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
        hve, esome, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, vs, st2, d0, d0, mc, _tu19)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, vs, st2, d0, d0, mc, _tu19)
      step5.to_out(nr, Nat.add(Ex.Exp.budget(e), 2n), InsBound(hp, nf, d_ins, Own.Env.fs(ev)), InsBound(hp, nf, Nt.Ins.set{i, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.set{i, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(InsBound(hp, nf, Nt.Ins.set{i, e, d_ins}, Own.Env.fs(ev))),
        +oks => Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.set{i, e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(ExpRun(nr, e, vs, st), w0 => InsRun(nr, nf, d_ins, vs, Own.St.set_gs(st, Nt.Wds.set(Own.St.gs_r(st), i, w0)), ev, oks)),
          InsRun(nr, nf, d_ins, vs, st2, ev, oks), ins.run.set(nr, nf, i, e, d_ins, vs, Own.St.nt(st, ev, oks), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w0 => InsRun(nr, nf, d_ins, vs, Own.St.set_gs(st, Nt.Wds.set(Own.St.gs_r(st), i, w0)), ev, oks)),
            ExpRun(nr, e, vs, st), Some{w}, esome)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def put.place.eq(+nr: Ck.Rule, +a: Nt.Exp, +x: Nt.Exp, +vs: List<&2, Nt.Wd>, +st: Own.St, +a0: Nat, +off: Nat, +b: Nat, +j: Nat,
  eva: {ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  evx: {ExpRun(nr, x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place}) ->
  {Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)) == Some{Nt.Place{b, j}} : Maybe<&2, Nt.Place>}:
  Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), Some{Nt.Place.of(off, a0)}, Some{Nt.Place{b, j}},
    K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, u => v => Nt.Wd.place(u, v),
      ExpRun(nr, a, vs, st), Some{Nt.Wd.adr{a0}}, ExpRun(nr, x, vs, st), Some{Nt.Wd.num{off}}, eva, evx),
    Equal.cong(Nt.Place, Maybe<&2, Nt.Place>, p0 => Some{p0}, Nt.Place.of(off, a0), Nt.Place{b, j}, epl))

def exec.put.ok(+nr: Ck.Rule, +hp: Nat, ok: Bool, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Ck.Byte.ok(nr, b) && Has(b, Own.St.pg(st)) == ok : Bool},
  +eva: {ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {ExpRun(nr, x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +eve: {ExpRun(nr, e, vs, st) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +eraw: {Nt.Raw.put(j, Nt.Mem.get(Own.St.ws(st), b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      +ep = put.place.eq(nr, a, x, vs, st, a0, off, b, j, eva, evx, epl)
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.put(nr, nf, a, x, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          K.trans4(Nt.Res,
            Nt.Res.place(Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
            Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
            Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), Nt.Place{b, j}, byte), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
            Nt.Res.state(Ck.State.byte(nr, Own.St.nt(st, ev, Nil{}), b, w_new), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
              Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), Some{Nt.Place{b, j}}, ep),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
              ExpRun(nr, e, vs, st), Some{Nt.Wd.word{8n, byte}}, eve),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Ck.State.put.of(nr, z, Own.St.nt(st, ev, Nil{}), b), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
              Nt.Raw.put(j, Nt.Mem.get(Own.St.ws(st), b), byte), Some{w_new}, eraw),
            stored.byte(nr, False{}, b, w_new, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Md.Max(Own.Env.most(ev)), Nil{}, s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)), ef))))
    case True{} +et:
      +ek = K.and.r(Ck.Byte.ok(nr, b), Has(b, Own.St.pg(st)), et)
      +ep = put.place.eq(nr, a, x, vs, st, a0, off, b, j, eva, evx, epl)
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +u = Cd.Exp.next(a, True{}, t)
      +ok2 = Cd.Exp.ok2(a, True{}, t)
      +p2 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0n, d0)
      +n2 = Cd.Exp.need(e, True{}, 1n+t, p2)
      +g1 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2)
      +nx = Cd.Exp.need(x, ok2, u, g1)
      +ht_g1 = K.le.trans(Ex.Out.top(g1), Ex.Out.top(nx), Own.Env.top(ev), Is.out.top.need.ge(x, ok2, u, g1),
        K.le.trans(Ex.Out.top(nx), Ex.Out.top(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, t, r)), Own.Env.top(ev), Is.out.top.need.ge(a, True{}, t, nx), htop_o))
      +ht_n2 = K.le.trans(Ex.Out.top(n2), Ex.Out.top(g1), Own.Env.top(ev),
        K.p2.snd(Li.Le(1n+t, Ex.Out.top(g1)), Li.Le(Ex.Out.top(n2), Ex.Out.top(g1)), Is.out.top.give.ge(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2)), ht_g1)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(n2), Own.Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0, Cd.Word32.k{0}}) : Li.Le(_, Ex.Out.top(n2)); Is.out.top.need.ge(e, True{}, 1n+t, p2)), ht_n2)
      +st2 = Own.St.set_ws(st, Nt.Wds.set(Own.St.ws(st), b, w_new))
      +_tu20 = Isq.step.put(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank,
        a, x, e, a0, off, b, j, byte, w_new, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
        Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
        hva, hvx, hve, eva, evx, eve, epl, K.and.l(Nt.Mem.has(b, Own.St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), ek),
        Own.bool.not_eq.false(b, K.and.r(Nt.Mem.has(b, Own.St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), ek)), eraw, hiw, hsi, hb, at, K.and.l(Ck.Byte.ok(nr, b), Has(b, Own.St.pg(st)), et))
      +hiw_d = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), ev, cl, bank, vs, st2, d0, d0, mc, _tu20)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), ev, cl, bank, vs, st2, d0, d0, mc, _tu20)
      step5.to_out(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))),
        InsBound(hp, nf, d_ins, Own.Env.fs(ev)), InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.put{a, x, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, Own.Env.fs(ev))),
        +oks => Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, oks),
          Nt.Res.place(Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, oks), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
          InsRun(nr, nf, d_ins, vs, st2, ev, oks), ins.run.put(nr, nf, a, x, e, d_ins, vs, Own.St.nt(st, ev, oks), Own.Env.fs(ev)),
          K.trans4(Nt.Res,
            Nt.Res.place(Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, oks), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
            Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, oks), Nt.Place{b, j}, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
            Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, oks), Nt.Place{b, j}, byte), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
            Nt.Res.state(Ck.State.byte(nr, Own.St.nt(st, ev, oks), b, w_new), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
            InsRun(nr, nf, d_ins, vs, st2, ev, oks),
            Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, oks), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
              Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), Some{Nt.Place{b, j}}, ep),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, oks), Nt.Place{b, j}, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
              ExpRun(nr, e, vs, st), Some{Nt.Wd.word{8n, byte}}, eve),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Ck.State.put.of(nr, z, Own.St.nt(st, ev, oks), b), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
              Nt.Raw.put(j, Nt.Mem.get(Own.St.ws(st), b), byte), Some{w_new}, eraw),
            stored.byte(nr, True{}, b, w_new, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Md.Max(Own.Env.most(ev)), oks, s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)), et))),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def exec.put.raw(+nr: Ck.Rule, +hp: Nat, mr: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n),
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emr: {Nt.Raw.put(j, Nt.Mem.get(Own.St.ws(st), b), byte) == mr : Maybe<&2, Nt.Wd>},
  +eva: {ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {ExpRun(nr, x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +eve: {ExpRun(nr, e, vs, st) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match mr emr:
    case None{} enone:
      +ep = put.place.eq(nr, a, x, vs, st, a0, off, b, j, eva, evx, epl)
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, InsRun(nr, nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
          Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
          Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), Nt.Place{b, j}, byte), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.put(nr, nf, a, x, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
            Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), Some{Nt.Place{b, j}}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
            ExpRun(nr, e, vs, st), Some{Nt.Wd.word{8n, byte}}, eve),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Ck.State.put.of(nr, z, Own.St.nt(st, ev, Nil{}), b), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
            Nt.Raw.put(j, Nt.Mem.get(Own.St.ws(st), b), byte), None{}, enone)))
    case Some{+w_new} eraw:
      exec.put.ok(nr, hp, Ck.Byte.ok(nr, b) && Has(b, Own.St.pg(st)), nf, a, x, e, d_ins, r, a0, off, b, j, byte, w_new,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eva, evx, epl, eve, eraw, eo, hvs_top, htop_o, hva, hvx, hve, hiw, hsi, hb, at, go_d)

def exec.put.e(+nr: Ck.Rule, +hp: Nat, pl: Nt.Place, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  sp: Either<&2, &2, Sigma<&2, &2, Word(8n), byte => {ExpRun(nr, e, vs, st) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>}>,
    {Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), Nt.Place.of(off, a0), by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))) == Nt.Res.wrong{} : Nt.Res}>,
  epl: {Nt.Place.of(off, a0) == pl : Nt.Place},
  +eva: {ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {ExpRun(nr, x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match pl sp epl:
    case Nt.Place{+b, +j} Inl{Tuple{+byte, eve}} epl0:
      exec.put.raw(nr, hp, Nt.Raw.put(j, Nt.Mem.get(Own.St.ws(st), b), byte), nf, a, x, e, d_ins, r, a0, off, b, j, byte,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eva, evx, epl0, eve, eo, hvs_top, htop_o, hva, hvx, hve, hiw, hsi, hb, at, go_d)
    case _ Inr{er} _:
      +ep = K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, u => v => Nt.Wd.place(u, v),
        ExpRun(nr, a, vs, st), Some{Nt.Wd.adr{a0}}, ExpRun(nr, x, vs, st), Some{Nt.Wd.num{off}}, eva, evx)
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nr, nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
          Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), Nt.Place.of(off, a0), by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.put(nr, nf, a, x, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
            Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), Some{Nt.Place.of(off, a0)}, ep), er))

def exec.put.of(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, a0 => Sigma<&2, &2, Nat, off => K.P2({ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}, {ExpRun(nr, x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)) == None{} : Maybe<&2, Nt.Place>}>,
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match sp:
    case Inl{Tuple{+a0, Tuple{+off, Tuple{eva, evx}}}}:
      exec.put.e(nr, hp, Nt.Place.of(off, a0), nf, a, x, e, d_ins, r, a0, off, ev, cl, bank, vs, st, mc, pc, kc, d,
        Own.res.byte.split(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), Nt.Place.of(off, a0), by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
        {==}, eva, evx, eo, hvs_top, htop_o, hva, hvx, hve, hiw, hsi, hb, at, go_d)
    case Inr{ep}:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.put{a, x, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.put(nr, nf, a, x, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(ExpRun(nr, e, vs, st), by => Nt.Res.state(Ck.State.put(nr, Own.St.nt(st, ev, Nil{}), p0, by), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))))),
            Nt.Wd.place(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), None{}, ep)))

def ins.run.grow_any(+nr: Ck.Rule, is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Ck.Ins.run(nr, nf, Own.GrowIns(is_flat, e, d), ls, s, fs) == Nt.Res.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Own.GrowFn(is_flat, s, k), w => s2 => Ck.Ins.run(nr, nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match is_flat:
    case False{}: ins.run.grow(nr, nf, e, d, ls, s, fs)
    case True{}: ins.run.flat_grow(nr, nf, e, d, ls, s, fs)

def grow.bound.le(+hp: Nat, is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +fs: List<&2, Nt.Fun>) ->
  L.Le(Nat.add(Nat.add(Ex.Exp.budget(e), Nu.n23()), InsBound(hp, nf, d_ins, fs)), InsBound(hp, nf, Own.GrowIns(is_flat, e, d_ins), fs)):
  match is_flat:
    case False{}: K.le.refl(InsBound(hp, nf, Nt.Ins.grow{e, d_ins}, fs))
    case True{}: K.le.refl(InsBound(hp, nf, Nt.Ins.flat_grow{e, d_ins}, fs))

def exec.grow.run(+nr: Ck.Rule, +hp: Nat, +is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +xv: Nat,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch,
  +eve: {ExpRun(nr, e, vs, st) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hvs1: Li.Le(1n+Nv.Wds.length(vs), Own.Env.top(ev)),
  +ht_d0: Own.BTop(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
  gst: Ce.P2T(Own.Iwo(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
    Isq.GrowStep5(Host(nr), Nat.add(Ex.Exp.budget(e), Nu.n23()), Own.Env.n(ev), Own.Env.top(ev), Own.St.gs_r(st), vs, Own.Cal.saved(cl), bank, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r),
      Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev),
      oks => Own.GrowFn(is_flat, Own.St.nt(st, ev, oks), xv))),
  go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Own.GrowIns(is_flat, e, d_ins), Own.Env.fs(ev)), nf, ev, cl, Own.GrowIns(is_flat, e, d_ins), vs, st, mc):
  (+hiw_d, (+oks1, (+w_out, (+ws2, (+pg2, (+gs1, ((+hgr1, (+ho1, (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))))), emade))))))) = gst
  +st2 : Own.St = Own.St{ws2, Own.St.gs_r(st), pg2}
  out.lift_grow(nr, Nat.add(Ex.Exp.budget(e), Nu.n23()), InsBound(hp, nf, d_ins, Own.Env.fs(ev)), InsBound(hp, nf, Own.GrowIns(is_flat, e, d_ins), Own.Env.fs(ev)),
    nf, ev, cl, Own.GrowIns(is_flat, e, d_ins), d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k1, m1, gs1, oks1,
    grow.bound.le(hp, is_flat, nf, e, d_ins, Own.Env.fs(ev)), hk1, s3_1, hgr1, ho1,
    +tail => K.trans3(Nt.Res, InsRun(nr, nf, Own.GrowIns(is_flat, e, d_ins), vs, st, ev, List.append(&2, Bool, oks1, tail)),
      Nt.Res.num(ExpRun(nr, e, vs, st), k => Nt.Res.made(Own.GrowFn(is_flat, Own.St.nt(st, ev, List.append(&2, Bool, oks1, tail)), k), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
      Nt.Res.made(Own.GrowFn(is_flat, Own.St.nt(st, ev, List.append(&2, Bool, oks1, tail)), xv), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
      InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, tail),
      ins.run.grow_any(nr, is_flat, nf, e, d_ins, vs, Own.St.nt(st, ev, List.append(&2, Bool, oks1, tail)), Own.Env.fs(ev)),
      Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.num(z, k => Nt.Res.made(Own.GrowFn(is_flat, Own.St.nt(st, ev, List.append(&2, Bool, oks1, tail)), k), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
        ExpRun(nr, e, vs, st), Some{Nt.Wd.num{xv}}, eve),
      Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
        Own.GrowFn(is_flat, Own.St.nt(st, ev, List.append(&2, Bool, oks1, tail)), xv), Nt.Made{w_out, Own.St.nt(st2, ev, tail)}, emade(tail))),
    go_d(w_out)(st2)(k1)(m1)(pc1)(kc1)(gs1)(s3_1)(Own.post.snoc(ev, d_ins, r, vs, w_out, m1, pc1, kc1, hvs1, ht_d0, hiw_d, hb1))(hsi1)(at1))

def exec.grow.step(+nr: Ck.Rule, +hp: Nat, is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +xv: Nat,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eve: {ExpRun(nr, e, vs, st) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Own.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool}, +hask: {Va.Exp.is_asked(Re.Nums.has_host(Own.Env.n(ev)), e) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Own.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Own.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Own.GrowIns(is_flat, e, d_ins), Own.Env.fs(ev)), nf, ev, cl, Own.GrowIns(is_flat, e, d_ins), vs, st, mc):
  match is_flat htop_o hiw hb:
    case False{} +ht0 +hi0 hb0:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.grow{e, d_ins}, t, r)), Own.Env.top(ev), Is.out.top.need.ge(e, False{}, t, g0), ht0)
      +_tu21 = Is.out.top.grow.ge(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +g1 = Own.le3.b(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu21)
      +gd = Own.le3.c(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu21)
      exec.grow.run(nr, hp, False{}, nf, e, d_ins, r, xv, ev, cl, bank, vs, st, mc, eve,
        K.le.trans(1n+t, Ex.Out.top(g0), Own.Env.top(ev), g1, ht_g0), K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), Own.Env.top(ev), gd, ht_g0),
        Isq.step.grow(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank, e, xv, d0,
          Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
          Own.env_ok.most(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hask, hvs_top, ht0, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
          hve, eve, hi0, hsi, hb0, at), go_d)
    case True{} +ht0 +hi0 hb0:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_grow{e, d_ins}, t, r)), Own.Env.top(ev), Is.out.top.need.ge(e, False{}, t, g0), ht0)
      +_tu22 = Is.out.top.grow.ge(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +g1 = Own.le3.b(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu22)
      +gd = Own.le3.c(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu22)
      exec.grow.run(nr, hp, True{}, nf, e, d_ins, r, xv, ev, cl, bank, vs, st, mc, eve,
        K.le.trans(1n+t, Ex.Out.top(g0), Own.Env.top(ev), g1, ht_g0), K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), Own.Env.top(ev), gd, ht_g0),
        Isq.step.flat_grow(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank, e, xv, d0,
          Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
          Own.env_ok.most(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hask, hvs_top, ht0, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
          hve, eve, hi0, hsi, hb0, at), go_d)

def exec.grow.of(+nr: Ck.Rule, +hp: Nat, +is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Own.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool}, +hask: {Va.Exp.is_asked(Re.Nums.has_host(Own.Env.n(ev)), e) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Own.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Own.GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Own.GrowIns(is_flat, e, d_ins), Own.Env.fs(ev)), nf, ev, cl, Own.GrowIns(is_flat, e, d_ins), vs, st, mc):
  Own.with.split(Nat, k => {ExpRun(nr, e, vs, st) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>},
    {Nt.Res.num(ExpRun(nr, e, vs, st), k => Nt.Res.made(Own.GrowFn(is_flat, Own.St.nt(st, ev, Nil{}), k), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))) == Nt.Res.wrong{} : Nt.Res},
    ExecOut(nr, InsBound(hp, nf, Own.GrowIns(is_flat, e, d_ins), Own.Env.fs(ev)), nf, ev, cl, Own.GrowIns(is_flat, e, d_ins), vs, st, mc),
    Own.res.num.split(ExpRun(nr, e, vs, st), k => Nt.Res.made(Own.GrowFn(is_flat, Own.St.nt(st, ev, Nil{}), k), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
    +xv => +eve => exec.grow.step(nr, hp, is_flat, nf, e, d_ins, r, xv, ev, cl, bank, vs, st, mc, pc, kc, d, eve, eo, hvs_top, htop_o, hve, hask, hiw, hsi, hb, at, go_d),
    er =>
      out.wrong(nr, InsBound(hp, nf, Own.GrowIns(is_flat, e, d_ins), Own.Env.fs(ev)), nf, ev, cl, Own.GrowIns(is_flat, e, d_ins), vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Own.GrowIns(is_flat, e, d_ins), vs, st, ev, Nil{}),
          Nt.Res.num(ExpRun(nr, e, vs, st), k => Nt.Res.made(Own.GrowFn(is_flat, Own.St.nt(st, ev, Nil{}), k), w => s2 => Ck.Ins.run(nr, nf, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.grow_any(nr, is_flat, nf, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)), er)))

def exec.flat_get.ok(+nr: Ck.Rule, +hp: Nat, ok: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +a0: Nat,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))) == ok : Bool},
  +eve: {ExpRun(nr, e, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nr, nf, Nt.Ins.flat_get{e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, e, vs, st)), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
          Nt.Res.word(Nt.Flat.get.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))), Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), a0), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
          Nt.Res.wrong{}, ins.run.flat_get(nr, nf, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(Nt.Flat.get(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), z), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            ExpRun(nr, e, vs, st), Some{Nt.Wd.adr{a0}}, eve),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.word(Nt.Flat.get.if(k, Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), a0), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, t, r)), Own.Env.top(ev), Is.out.top.need.ge(e, True{}, t, g0), htop_o)
      +_tu23 = Is.out.top.give.ge(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0)
      +g1 = Own.le2.fst(1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu23)
      +gd = Own.le2.snd(1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu23)
      +w_out = Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at())), a0), Nt.Flat.word())
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(g0), Own.Env.top(ev), g1, ht_g0)
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), Own.Env.top(ev), gd, ht_g0)
      +_tu24 = Isq.step.flat_get(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank,
        e, a0, w_out, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
        hvs_top, htop_o, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hve, eve, et, {==}, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st, d0, d0, mc, _tu24)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st, d0, d0, mc, _tu24)
      step5.to_out(nr, Nat.add(Ex.Exp.budget(e), 2n), InsBound(hp, nf, d_ins, Own.Env.fs(ev)), InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.flat_get{e, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st, d0, mc, K.le.refl(InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, Own.Env.fs(ev))),
        +oks => K.trans3(Nt.Res, InsRun(nr, nf, Nt.Ins.flat_get{e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, e, vs, st)), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
          Nt.Res.word(Nt.Flat.get.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))), Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), a0), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
          InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w_out), st, ev, oks), ins.run.flat_get(nr, nf, e, d_ins, vs, Own.St.nt(st, ev, oks), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(Nt.Flat.get(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), z), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
            ExpRun(nr, e, vs, st), Some{Nt.Wd.adr{a0}}, eve),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.word(Nt.Flat.get.if(k, Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), a0), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))), True{}, et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 =>
          go_d(w_out)(st)(k1)(m1)(pc1)(kc1)(Own.Mch.gs(mc))(s3)(Own.post.snoc(ev, d_ins, r, vs, w_out, m1, pc1, kc1, hvs1, htd, hiw_d, hb1))(hsi1)(at1))

def exec.flat_get.of(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc):
  Own.with.split(Nat, a0 => {ExpRun(nr, e, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
    {Nt.Flat.get(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, e, vs, st)) == None{} : Maybe<&2, Nt.Wd>},
    ExecOut(nr, InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc),
    Own.flat.get.split(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, e, vs, st)),
    +a0 => eve =>
      exec.flat_get.ok(nr, hp, Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))), nf, e, d_ins, r, a0,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eve, eo, hvs_top, htop_o, hve, hiw, hsi, hb, at, go_d),
    efg =>
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.flat_get{e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.flat_get{e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, e, vs, st)), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
          Nt.Res.wrong{}, ins.run.flat_get(nr, nf, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            Nt.Flat.get(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, e, vs, st)), None{}, efg))))

def exec.flat_set.ok(+nr: Ck.Rule, +hp: Nat, ok: Bool, +nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +a0: Nat, +ew: Nt.Wd,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))) == ok : Bool},
  +eve: {ExpRun(nr, e, vs, st) == Some{ew} : Maybe<&2, Nt.Wd>}, +eva: {ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, InsRun(nr, nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), w), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), ew), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))), Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), a0, ew), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.flat_set(nr, nf, a, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), w), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
            ExpRun(nr, e, vs, st), Some{ew}, eve),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), z, ew), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
            ExpRun(nr, a, vs, st), Some{Nt.Wd.adr{a0}}, eva),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(k, Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), a0, ew), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +u = Cd.Exp.next(a, True{}, t)
      +ok2 = Cd.Exp.ok2(a, True{}, t)
      +p1 = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0n, d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.need(e, ok2, u, p1)), Own.Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0, Cd.Word32.k{0}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, ok2, u, p1))); Is.out.top.need.ge(e, ok2, u, p1)),
        K.le.trans(Ex.Out.top(Cd.Exp.need(e, ok2, u, p1)), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, t, r)), Own.Env.top(ev), Is.out.top.need.ge(a, True{}, t, Cd.Exp.need(e, ok2, u, p1)), htop_o))
      +ws2 = Nt.Wds.set(Own.St.ws(st), Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at())), a0, ew), Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))})
      +st2 = Own.St.set_ws(st, ws2)
      +_tu25 = Isq.step.flat_set(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank,
        a, e, a0, ew, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
        Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
        hva, hve, eva, eve, et, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu25)
      st5 = iwo_step5.st(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu25)
      step5.to_out(nr, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), InsBound(hp, nf, d_ins, Own.Env.fs(ev)), InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.flat_set{a, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, Own.Env.fs(ev))),
        +oks => K.trans4(Nt.Res, InsRun(nr, nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), w), Own.St.nt(st, ev, oks)), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), ew), Own.St.nt(st, ev, oks)), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))), Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), a0, ew), Own.St.nt(st, ev, oks)), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
          InsRun(nr, nf, d_ins, vs, st2, ev, oks), ins.run.flat_set(nr, nf, a, e, d_ins, vs, Own.St.nt(st, ev, oks), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), w), Own.St.nt(st, ev, oks)), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
            ExpRun(nr, e, vs, st), Some{ew}, eve),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), z, ew), Own.St.nt(st, ev, oks)), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
            ExpRun(nr, a, vs, st), Some{Nt.Wd.adr{a0}}, eva),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(k, Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), a0, ew), Own.St.nt(st, ev, oks)), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))), True{}, et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def exec.flat_set.of(+nr: Ck.Rule, +hp: Nat, me: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eme: {ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d: GoSame(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), w), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.flat_set(nr, nf, a, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), w), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
            ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+ew} +eve:
      Own.with.split(Nat, a0 => {ExpRun(nr, a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
        {Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), ew) == None{} : Maybe<&2, Nt.Wd>},
        ExecOut(nr, InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc),
        Own.flat.set.split(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), ew),
        +a0 => eva =>
          exec.flat_set.ok(nr, hp, Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()))), nf, a, e, d_ins, r, a0, ew,
            ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eve, eva, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d),
        efs =>
          out.wrong(nr, InsBound(hp, nf, Nt.Ins.flat_set{a, e, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc,
            K.trans3(Nt.Res, InsRun(nr, nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, Nil{}),
              Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), w), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
              Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), ew), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
              Nt.Res.wrong{}, ins.run.flat_set(nr, nf, a, e, d_ins, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), w), Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev)))),
                ExpRun(nr, e, vs, st), Some{ew}, eve),
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(z, Own.St.nt(st, ev, Nil{})), s2 => Ck.Ins.run(nr, nf, d_ins, vs, s2, Own.Env.fs(ev))),
                Nt.Flat.set(Nt.Mem.get(Own.St.ws(st), Nt.Flat.at()), ExpRun(nr, a, vs, st), ew), None{}, efs))))

def exec.ret.of(+nr: Ck.Rule, +hp: Nat, me: Maybe<&2, Nt.Wd>, +nf: Nat, +e: Nt.Exp, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.ret{e}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.ret{e}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.ret{e}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.ret{e}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.ret{e}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.ret{e}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.ret{w, Own.St.nt(st, ev, Nil{})}), Nt.Res.wrong{},
          ins.run.ret(nr, nf, e, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.ret{w, Own.St.nt(st, ev, Nil{})}), ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+we} +eve:
      +t = Nv.Wds.length(vs)
      out.ret(nr, Nat.add(Ex.Exp.budget(e), 2n), InsBound(hp, nf, Nt.Ins.ret{e}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc, we,
        K.le.refl(Nat.add(Ex.Exp.budget(e), 2n)),
        +tail => Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.ret{e}, vs, st, ev, tail),
          Nt.Res.word(ExpRun(nr, e, vs, st), w => Nt.Res.ret{w, Own.St.nt(st, ev, tail)}), Nt.Res.ret{we, Own.St.nt(st, ev, tail)},
          ins.run.ret(nr, nf, e, vs, Own.St.nt(st, ev, tail), Own.Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.ret{w, Own.St.nt(st, ev, tail)}), ExpRun(nr, e, vs, st), Some{we}, eve)),
        Isq.ret.code5(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.pc(cl), Own.Cal.bank(cl), Own.Cal.vs(cl), Own.Cal.cs(cl), bank,
          e, we, t, r, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
          K.le.refl(t), hvs_top, htop_o, Own.env_ok.hvc(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
          Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hve, eve, Own.env_ok.dat(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hiw, hsi, hb, at))

def exec.trap(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +r: Cd.Out, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.trap{}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc), at: Own.AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.trap{}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.trap{}, vs, st, mc):
  out.trap(nr, 3n, InsBound(hp, nf, Nt.Ins.trap{}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.trap{}, vs, st, mc,
    {==}, ins.run.trap(nr, nf, vs, Own.St.nt(st, ev, Nil{}), Own.Env.fs(ev)),
    Isq.step.trap(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank, r,
      Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev),
      Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hsi, hb, at))

# behind a call of a function with a mark
def back.call(+nr: Ck.Rule, +hp: Nat, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out, +ws_args: List<&2, Nt.Wd>, +body_f: Nt.Ins, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch,
  +k1: Nat, +m1: Mm.Buffers, +pc_c: U32, +kc_a: U32, +one: {True{} == True{} : Bool}, +hk1: L.Le(k1, Ct.Exps.budget(es)), +s3_1: Kq.Same3(Own.Mch.m(mc), m1), +hvs1: Li.Le(1n+Nv.Wds.length(vs), Own.Env.top(ev)),
  +ht: Own.BTop(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), +hiw: Own.Iwo(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), +hb: Own.Blk(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r), m1, U32.add(pc_c, 4), kc_a),
  erun: @+oks: List<&2, Bool> -> {InsRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks) == Nt.Res.then(CallRun(nr, p, u, body_f, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))) : Nt.Res},
  o: MarkOut(nr, CalBound(hp, p, Own.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), u, body_f, ws_args, st, Mch.step0(nr, mc, ev, k1, m1)),
  go_d: @+w_out: Nt.Wd -> @+st2: Own.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(Own.Mch.m(mc), m2) -> Own.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match o:
    case Inl{e}:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, Nil{}), Nt.Res.then(CallRun(nr, p, u, body_f, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))), Nt.Res.wrong{}, erun(Nil{}),
          Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))), CallRun(nr, p, u, body_f, ws_args, st, ev, Nil{}), Nt.Res.wrong{}, e)))
    case Inr{Inl{e}}:
      (Nil{}, Inr{Inl{(Is.open_all_true.nil(Own.Env.most(ev), Own.Mch.gs(mc)),
        Equal.trans(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, Nil{}), Nt.Res.then(CallRun(nr, p, u, body_f, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))), Nt.Res.more{}, erun(Nil{}),
          Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))), CallRun(nr, p, u, body_f, ws_args, st, ev, Nil{}), Nt.Res.more{}, e)))}})
    case Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{Tuple{+hk2, +kg}, Tuple{+s3_2, Tuple{hsi2, at2}}}, er}}}}}}}}}}:
      +st2 : Own.St = Own.St{ws2, gs_r2, pg2}
      +k12 = Nat.add(k1, k2)
      +bd = InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev))
      sub_d = go_d(w_out)(st2)(k1)(k2)(m2)(pc_c)(kc_a)(gs2)(Kq.then(Own.Mch.m(mc), m1, m2, s3_2, s3_1))(
        Own.post.snoc(ev, d_ins, r, vs, w_out, m2, U32.add(pc_c, 4), kc_a, hvs1, ht, hiw, Kq.block(Ex.Out.xs(Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), Own.Env.n(ev), m1, m2, U32.add(pc_c, 4), kc_a, s3_2, hb)))(hsi2)(at2)
      sub_d2 : ExecOut(nr, bd, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, mc, ev, k12, m2, gs2)) =
        (%Equal.sym(Md.Cfg, Sure.Steps(Host(nr), k12, Own.Mch.cfg(mc), Own.Env.most(ev)), Sure.Steps(Host(nr), k2, Sure.Steps(Host(nr), k1, Own.Mch.cfg(mc), Own.Env.most(ev)), Own.Env.most(ev)), Hsq.steps.add(Host(nr), k1, k2, Own.Mch.cfg(mc), Own.Env.most(ev))) :
          ExecOut(nr, bd, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Own.Mch{_, m2, gs2}); sub_d)
      out.lift_ex(nr, Nat.add(Ct.Exps.budget(es), CalBound(hp, p, Own.Env.fs(ev))), bd, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k12, m2, gs2, Nil{},
        Li.le([Ct.Exps.budget(es), CalBound(hp, p, Own.Env.fs(ev)), bd], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==}),
        Ct.le.add(k1, Ct.Exps.budget(es), k2, CalBound(hp, p, Own.Env.fs(ev)), hk1, hk2), Kq.then(Own.Mch.m(mc), m1, m2, s3_2, s3_1),
        K.le.right(k12, 1n+p), kg, Is.open_all_true.nil(Own.Env.most(ev), Own.Mch.gs(mc)),
        +oks => Equal.trans(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks), Nt.Res.then(CallRun(nr, p, u, body_f, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))), InsRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, oks), erun(oks),
          Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))), CallRun(nr, p, u, body_f, ws_args, st, ev, oks), Nt.Res.ret{w_out, Own.St.nt(st2, ev, oks)}, er(oks))),
        sub_d2)

def exec.call.plain(+nr: Ck.Rule, +hp: Nat, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  +et: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == True{} : Bool}, +nb: {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == False{} : Bool},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: Own.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(Own.Mch.m(mc), m2) -> Own.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
    +t = Nv.Wds.length(vs)
    +sp0 = Own.Cal.sp(cl)
    +d0 = Cd.Ins.code(d_ins, 1n+t, r)
    +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
    Own.with.prog_lead(ev, Own.Mch.m(mc), Nt.Fn.rt{u}, f0, ar, body_f,
      ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc),
      Own.lookup.prog_env(ev, Own.Mch.m(mc), Nt.Fn.rt{u}, f0, ar, body_f, Own.env_ok.pe(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hfind),
      +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => hl_f => +hb_f =>
        +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d, hd_lt)
        +hd_sp = Own.env_ok.hd_sp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo))
        +hsp_call : Li.Le(3n+sp0, Nu.n16()) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d, sp0],
            [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
            Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.k{Nu.n16()}, (hd_le, (hd_sp, Unit{})), {==})
        +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), 2n+sp0), 15n) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d, sp0],
            [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
            Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
        +hev = exps_eval.ev(nr, es, ws_args, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Isq.exps.runs.eval(Host(nr), es, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, evws))
        +ab = Own.args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
        +hlen_ws = Own.le2.fst(Nv.Wds.length(ws_args), Own.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
        +hlim_ws = Own.le2.snd(Nv.Wds.length(ws_args), Own.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
        +cg = Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0)
        +hvs1 = K.le.trans(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Own.Env.top(ev),
          Own.le2.fst(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), cg), htop_o)
        +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Own.Env.top(ev),
          Own.le2.snd(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), cg), htop_o)
        +hiw_d0 = Is.iwo.drop_call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0, Own.Env.n(ev), hiw)
        +co0 = Isq.call.put5(Host(nr), es, ws_args, Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank, K.le.of_zero(Own.Cal.sp(cl)),
          Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
          Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hsp_call,
          Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hves, hev, hiw, hsi, Unit{}, hb, at)
        co : Isq.CallOut5(Host(nr), Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, t, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)) =
          (%Own.number.fn.eq(Own.Env.n(ev), Nt.Fn.rt{u}, at_f, hpl_f) : Isq.CallOut5(Host(nr), Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, _, t, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)); co0)
        c2 : Isq.CallOut5(Host(nr), Nat.add(Ct.Exps.budget(es), 2n), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, to_f, t, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)) =
          Ldq.call.of(Host(nr), Nt.Fn.rt{u}, to_f, Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, t, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev),
            Own.env_ok.top4(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hlen_ws, hsp_call, nb, eo.done(nr, ev, cl, Own.Mch.m(mc), d, eo), hl_f, co)
        with.call5(nr, Nat.add(Ct.Exps.budget(es), 2n), ev, cl, bank, vs, ws_args, st, to_f, d0, mc,
          ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc), c2,
          +k1 => +m1 => +pc_c => +kc_a => +hge1 => +hk1 => +s3_1 => hdat_c => hbd_1 => hsi_1 => at_1 =>
            +eo_cal : EnvOk(nr, ev, Own.Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev))) =
              ((Own.env_ok.most(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
               (Ss.prog_env.same3(Own.Env.c(ev), Own.Env.ds(ev), Own.Env.top(ev), Own.Env.ps(ev), Own.Env.ls(ev), Own.Env.ms(ev), Own.Mch.m(mc), m1, Kq.code(Own.Mch.m(mc), m1, s3_1), Own.env_ok.pe(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo))),
                (hdat_c, (hvs1, hd_sp_f)))), (Kq.done(Own.Mch.m(mc), m1, s3_1, eo.done(nr, ev, cl, Own.Mch.m(mc), d, eo)), (eo.marks(nr, ev, cl, Own.Mch.m(mc), d, eo), K.le.add(1n, Own.Cal.sp(cl)))))
            sub_f = out.weaken(nr, InsBound(hp, p, body_f, Own.Env.fs(ev)), CalBound(hp, p, Own.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), body_f, ws_args, st, Mch.step0(nr, mc, ev, k1, m1),
              fn.bound.find(hp, p, Own.Env.fs(ev), Nt.Fn.rt{u}, f0, ar, body_f, hfind),
              go_callee(ws_args)(body_f)(to_f)(pc_c)(k1)(m1)(Own.ProgBodyKc(body_f, Nv.Wds.length(ws_args), to_f))(f0)(ar)(hfind)(eo_cal)(
                Own.prog_body.code_ok(Own.Env.at(ev, Nt.Fn.rt{u}), Own.Mch.m(mc), m1, Nt.Fn.rt{u}, ar, body_f, to_f, ws_args, Kq.code(Own.Mch.m(mc), m1, s3_1), ear, hvi_f, htop_f, hiw_f, hb_f))(hsi_1)(at_1))
            out.chain_call(nr, Nat.add(Ct.Exps.budget(es), 2n), CalBound(hp, p, Own.Env.fs(ev)), InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)), InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)),
              p, ev, cl, bank, Nt.Ins.call{u, es, d_ins}, body_f, d_ins, vs, ws_args, st, pc_c, mc, k1, m1,
              K.le.refl(InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev))), hge1, hk1, s3_1,
              +oks => Equal.trans(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks), Nt.Res.then(CallRun(nr, p, u, body_f, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))), Nt.Res.then(InsRun(nr, p, body_f, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
                K.trans3(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks),
                Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                Nt.Res.then(CallRun(nr, p, u, body_f, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
                Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), +b => Nt.Res.then(CallRun(nr, p, u, b, xs0, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
                  ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
                Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                  Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                  Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))), CallRun(nr, p, u, body_f, ws_args, st, ev, oks), InsRun(nr, p, body_f, ws_args, st, ev, oks),
                  call.plain(nr, p, u, body_f, ws_args, st, ev, oks, eo.marks(nr, ev, cl, Own.Mch.m(mc), d, eo), nb))),
              sub_f,
              +w_out => +st2 => +k2 => +m2 => +gs2 => +s3_2 => hsi2 => at2 =>
                go_d(w_out)(st2)(k1)(k2)(m2)(pc_c)(kc_a)(gs2)(Kq.then(Own.Mch.m(mc), m1, m2, s3_2, s3_1))(
                  Own.post.snoc(ev, d_ins, r, vs, w_out, m2, U32.add(pc_c, 4), kc_a, hvs1, ht_d0, hiw_d0,
                    Kq.block(Ex.Out.xs(d0), Own.Env.n(ev), m1, m2, U32.add(pc_c, 4), kc_a, s3_2, hbd_1)))(hsi2)(at2))))

def exec.call.bulk(+nr: Ck.Rule, +hp: Nat, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  +et: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == True{} : Bool}, +eb: {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == True{} : Bool},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: Own.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(Own.Mch.m(mc), m2) -> Own.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
    +t = Nv.Wds.length(vs)
    +sp0 = Own.Cal.sp(cl)
    +d0 = Cd.Ins.code(d_ins, 1n+t, r)
    +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
    Own.with.prog_lead(ev, Own.Mch.m(mc), Nt.Fn.rt{u}, f0, ar, body_f,
      ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc),
      Own.lookup.prog_env(ev, Own.Mch.m(mc), Nt.Fn.rt{u}, f0, ar, body_f, Own.env_ok.pe(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hfind),
      +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => hl_f => +hb_f =>
        +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d, hd_lt)
        +hd_sp = Own.env_ok.hd_sp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo))
        +hsp_call : Li.Le(3n+sp0, Nu.n16()) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d, sp0],
            [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
            Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.k{Nu.n16()}, (hd_le, (hd_sp, Unit{})), {==})
        +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), 2n+sp0), 15n) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d, sp0],
            [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
            Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
        +hev = exps_eval.ev(nr, es, ws_args, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), Isq.exps.runs.eval(Host(nr), es, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, evws))
        +ab = Own.args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
        +hlen_ws = Own.le2.fst(Nv.Wds.length(ws_args), Own.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
        +hlim_ws = Own.le2.snd(Nv.Wds.length(ws_args), Own.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
        +cg = Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0)
        +hvs1 = K.le.trans(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Own.Env.top(ev),
          Own.le2.fst(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), cg), htop_o)
        +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Own.Env.top(ev),
          Own.le2.snd(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), cg), htop_o)
        +hiw_d0 = Is.iwo.drop_call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0, Own.Env.n(ev), hiw)
        +co0 = Isq.call.put5(Host(nr), es, ws_args, Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank, K.le.of_zero(Own.Cal.sp(cl)),
          Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
          Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hsp_call,
          Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hves, hev, hiw, hsi, Unit{}, hb, at)
        co : Isq.CallOut5(Host(nr), Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, t, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)) =
          (%Own.number.fn.eq(Own.Env.n(ev), Nt.Fn.rt{u}, at_f, hpl_f) : Isq.CallOut5(Host(nr), Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, _, t, d0, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)); co0)
        with.call5(nr, Ct.Exps.budget(es), ev, cl, bank, vs, ws_args, st, at_f, d0, mc,
          ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc), co,
          +k1 => +m1 => +pc_c => +kc_a => +hge1 => +hk1 => +s3_1 => hdat_c => hbd_1 => hsi_1 => at_1 =>
            +eo_cal : EnvOk(nr, ev, Own.Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev))) =
              ((Own.env_ok.most(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
               (Ss.prog_env.same3(Own.Env.c(ev), Own.Env.ds(ev), Own.Env.top(ev), Own.Env.ps(ev), Own.Env.ls(ev), Own.Env.ms(ev), Own.Mch.m(mc), m1, Kq.code(Own.Mch.m(mc), m1, s3_1), Own.env_ok.pe(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo))),
                (hdat_c, (hvs1, hd_sp_f)))), (Kq.done(Own.Mch.m(mc), m1, s3_1, eo.done(nr, ev, cl, Own.Mch.m(mc), d, eo)), (eo.marks(nr, ev, cl, Own.Mch.m(mc), d, eo), K.le.add(1n, Own.Cal.sp(cl)))))
            back.call(nr, hp, p, u, es, d_ins, r, ws_args, body_f, ev, cl, bank, vs, st, mc, k1, m1, pc_c, kc_a, {==}, hk1, s3_1, hvs1, ht_d0, hiw_d0, hbd_1,
              +oks => K.trans3(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks),
                Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                Nt.Res.then(CallRun(nr, p, u, body_f, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
                Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), +b => Nt.Res.then(CallRun(nr, p, u, b, xs0, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
                  ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
                Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                  Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                  Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
              go_mark(eb)(ws_args)(body_f)(at_f)(to_f)(pc_c)(k1)(m1)(Own.ProgBodyKc(body_f, Nv.Wds.length(ws_args), to_f))(f0)(ar)(hfind)(hpl_f)(Ldq.lead.same(u, Own.Mch.m(mc), m1, at_f, to_f, s3_1, hl_f))(eo_cal)(
                Own.prog_body.code_ok(Own.Env.at(ev, Nt.Fn.rt{u}), Own.Mch.m(mc), m1, Nt.Fn.rt{u}, ar, body_f, to_f, ws_args, Kq.code(Own.Mch.m(mc), m1, s3_1), ear, hvi_f, htop_f, hiw_f, hb_f))(hsi_1)(at_1),
              go_d)))

def exec.call.way(+nr: Ck.Rule, +hp: Nat, b: Bool, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  +et: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == True{} : Bool}, eb: {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == b : Bool},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: Own.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(Own.Mch.m(mc), m2) -> Own.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match b eb:
    case True{} e:
      exec.call.bulk(nr, hp, p, u, es, d_ins, r, ws_args, f0, ar, body_f, ev, cl, bank, vs, st, mc, pc, kc, d, et, e, evws, hfind, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_mark, go_d)
    case False{} e:
      exec.call.plain(nr, hp, p, u, es, d_ins, r, ws_args, f0, ar, body_f, ev, cl, bank, vs, st, mc, pc, kc, d, et, e, evws, hfind, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_mark, go_d)

def exec.call.arity(+nr: Ck.Rule, +hp: Nat, ok: Bool, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: Own.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(Own.Mch.m(mc), m2) -> Own.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), +b => Nt.Res.then(CallRun(nr, p, u, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
            ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
            Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
            Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef)))
    case True{} et:
      exec.call.way(nr, hp, Ly.Fn.is_bulk(Nt.Fn.rt{u}), p, u, es, d_ins, r, ws_args, f0, ar, body_f, ev, cl, bank, vs, st, mc, pc, kc, d, et, {==}, evws, hfind, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_mark, go_d)

def exec.call.find(+nr: Ck.Rule, +hp: Nat, mf: Maybe<&2, Nt.Fun>, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emf: {Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}) == mf : Maybe<&2, Nt.Fun>},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: Own.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(Own.Mch.m(mc), m2) -> Own.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), +b => Nt.Res.then(CallRun(nr, p, u, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
            ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), +b => Nt.Res.then(CallRun(nr, p, u, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
            Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.call.arity(nr, hp, Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, u, es, d_ins, r, ws_args, f0, ar, body_f,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, evws, hfind, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_mark, go_d)

def exec.call.of(+nr: Ck.Rule, +hp: Nat, mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emws: {ExpsRun(nr, es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, mc, u), go_mark: GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: Own.St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(Own.Mch.m(mc), m2) -> Own.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(nr, InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), +b => Nt.Res.then(CallRun(nr, p, u, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
          ExpsRun(nr, es, vs, st), None{}, enone))
    case Some{+ws_args} evws:
      exec.call.find(nr, hp, Nt.Fun.find(Own.Env.fs(ev), Nt.Fn.rt{u}), p, u, es, d_ins, r, ws_args, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_mark, go_d)

def exec.fix.true(+nr: Ck.Rule, +hp: Nat, ma: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  ema: {ExpRun(nr, a, vs, st) == ma : Maybe<&2, Nt.Wd>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Kq.Same3(Own.Mch.m(mc), m_t),
  +et_st: {TestRun(nr, o, x, y, vs, st) == Some{True{}} : Maybe<&2, Bool>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +ht_h0: Own.BTop(ev, Own.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_h0: Own.Iwo(ev, Own.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: Own.SI(ev, cl, bank, vs, st, m_t),
  hb_t: Own.Blk(ev, Own.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k_t, m_t), pc_t), go_d: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match ma ema:
    case None{} enone:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(nr, a, vs, st), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.fix.true(nr, nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{}, et_st),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})), ExpRun(nr, a, vs, st), None{}, enone)))
    case Some{+wa} +eva:
      +t = Nv.Wds.length(vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +m0 = Own.FixM0(u, es, t, q0)
      +gm = Own.FixGm(u, es, t, q0)
      +he = Ex.out.top.exp(a, t, t, gm)
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(Own.FixH0(a, u, es, t, q0)), Own.Env.top(ev),
        Own.le2.fst(1n+t, Ex.Out.top(Own.FixH0(a, u, es, t, q0)), Ex.Out.top(gm), Ex.Out.top(Own.FixH0(a, u, es, t, q0)), he), ht_h0)
      +ht_q0 = K.le.trans(Ex.Out.top(q0), Ex.Out.top(gm), Own.Env.top(ev), Is.oe.top(gm, q0, Own.fix.oe.gm_q(u, es, t, q0)),
        K.le.trans(Ex.Out.top(gm), Ex.Out.top(Own.FixH0(a, u, es, t, q0)), Own.Env.top(ev),
          Own.le2.snd(1n+t, Ex.Out.top(Own.FixH0(a, u, es, t, q0)), Ex.Out.top(gm), Ex.Out.top(Own.FixH0(a, u, es, t, q0)), he), ht_h0))
      +hsp = Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo))
      +vs2 = Nt.Wds.snoc(vs, wa)
      +st_let =
        Isq.step.let(Host(nr), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Own.Cal.saved(cl), bank,
          a, wa, gm, Sure.Steps(Host(nr), k_t, Own.Mch.cfg(mc), Own.Env.most(ev)), m_t, pc_t, kc_t, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
          hvs_top, ht_h0, hsp, Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hva, eva, hiw_h0, hsi_t, hb_t, at_t)
      +hiw_q0 = Is.oe.iwo(gm, q0, Own.fix.oe.gm_q(u, es, t, q0), Own.Env.n(ev),
        iwo_step5.iwo(nr, Ex.Exp.budget(a), ev, cl, bank, vs2, st, gm, gm, Mch.step0(nr, mc, ev, k_t, m_t), st_let))
      with.step5(nr, Ex.Exp.budget(a), ev, cl, bank, vs2, st, gm, Mch.step0(nr, mc, ev, k_t, m_t),
        ExecOut(nr, InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc),
        iwo_step5.st(nr, Ex.Exp.budget(a), ev, cl, bank, vs2, st, gm, gm, Mch.step0(nr, mc, ev, k_t, m_t), st_let),
        +k_a => +m_a => +pc_a => +kc_a => +hk_a => +s3_a => hb_a => hsi_a => at_a =>
          with.step5(nr, 2n, ev, cl, bank, vs2, st, q0, Mch.step0(nr, Mch.step0(nr, mc, ev, k_t, m_t), ev, k_a, m_a),
            ExecOut(nr, InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc),
            exec.step_go(nr, q0, m0, ev, cl, bank, vs2, st, Mch.step0(nr, Mch.step0(nr, mc, ev, k_t, m_t), ev, k_a, m_a), pc_a, kc_a,
              Own.snoc.valid_le(vs, wa, Own.Env.top(ev), hvs1), Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hsp, Is.oe.peel(m0, q0, Own.fix.oe.m_q(u, es, t, q0)), hsi_a, hb_a, at_a),
            +k_g => +m_g => +pc_g => +kc_g => +hk_g => +s3_g => hb_g => hsi_g => at_g =>
              +k_all = Nat.add(Nat.add(k_t, k_a), k_g)
              +s3_all = Kq.then(Own.Mch.m(mc), m_a, m_g, s3_g, Kq.then(Own.Mch.m(mc), m_t, m_a, s3_a, s3_t))
              +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
              +ba2 = Nat.add(Ex.Exp.budget(a), 2n)
              +b_cal = Nat.add(Nat.add(Ct.Exps.budget(es), 2n), Nat.add(BoundPrev(hp, nf, Own.Env.fs(ev)), 4n))
              +b1 = Nat.add(bt, ba2)
              +hk_all = Li.le([k_t, bt, k_a, Ex.Exp.budget(a), k_g],
                [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}, Li.Two{Li.E.v{4n}, Li.E.k{2n}}],
                Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{4n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.k{2n}}}, (hk_t, (hk_a, (hk_g, Unit{}))), {==})
              +hle = Li.le([bt, ba2, Nat.max(ba2, b_cal), InsBound(hp, nf, d_ins, Own.Env.fs(ev))], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}],
                Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{3n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (Mx.max.l(ba2, b_cal), Unit{}), {==})
              +at_all : Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k_all, m_g), pc_g) =
                (%Equal.sym(Md.Cfg, Sure.Steps(Host(nr), k_all, Own.Mch.cfg(mc), Own.Env.most(ev)),
                  Sure.Steps(Host(nr), k_g, Sure.Steps(Host(nr), k_a, Sure.Steps(Host(nr), k_t, Own.Mch.cfg(mc), Own.Env.most(ev)), Own.Env.most(ev)), Own.Env.most(ev)),
                  steps.add2(nr, k_t, k_a, k_g, Own.Mch.cfg(mc), Own.Env.most(ev))) :
                  Own.AtF(ev, cl, bank, Own.Mch{_, m_g, Own.Mch.gs(mc)}, pc_g); at_g)
              out.lift(nr, b1, InsBound(hp, nf, d_ins, Own.Env.fs(ev)), InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, nf, ev, cl,
                Nt.Ins.fix{o, x, y, a, u, es, d_ins}, d_ins, vs, vs2, st, st, mc, k_all, m_g, hle, hk_all, s3_all,
                Li.le([nf, k_all], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}),
                +oks => Equal.trans(Nt.Res, InsRun(nr, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, oks),
                  Nt.Res.word(ExpRun(nr, a, vs, st), w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
                  InsRun(nr, nf, d_ins, vs2, st, ev, oks), ins.run.fix.true(nr, nf, o, x, y, a, u, es, d_ins, vs, st, ev, oks, et_st),
                  Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => InsRun(nr, nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)), ExpRun(nr, a, vs, st), Some{wa}, eva)),
                go_d(wa)(st)(k_all)(m_g)(pc_g)(kc_g)(Own.Mch.gs(mc))(s3_all)(Own.post.snoc(ev, d_ins, r, vs, wa, m_g, pc_g, kc_g, hvs1, ht_q0, hiw_q0, hb_g))(hsi_g)(at_all))))

def FixFalseGoD(+nr: Ck.Rule, +hp: Nat, +p: Nat, +d_ins: Nt.Ins, +r: Cd.Out, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +mc: Own.Mch, +k_t: Nat) -> Type:
  @+w_out: Nt.Wd -> @+st2: Own.St -> @+k1: Nat -> @+k2: Nat -> @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Kq.Same3(Own.Mch.m(mc), m3) -> Own.PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m3, pc3, kc3) ->
    Own.SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m3) ->
    Own.AtF(ev, cl, bank, Mch.step(nr, Mch.step(nr, Mch.step(nr, Mch.step0(nr, mc, ev, k_t, m3), ev, k1, m3, Own.Mch.gs(mc)), ev, k2, m3, gs2), ev, k3, m3, gs2), pc3) ->
    ExecOut(nr, InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2,
      Mch.step(nr, Mch.step(nr, Mch.step(nr, Mch.step0(nr, mc, ev, k_t, m3), ev, k1, m3, Own.Mch.gs(mc)), ev, k2, m3, gs2), ev, k3, m3, gs2))

def exec.fix.false.arity(+nr: Ck.Rule, +hp: Nat, ok: Bool, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Kq.Same3(Own.Mch.m(mc), m_t),
  +ef_st: {TestRun(nr, o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo_t: EnvOk(nr, ev, cl, m_t, d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d) == True{} : Bool},
  +ht_m0: Own.BTop(ev, Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_m0: Own.Iwo(ev, Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: Own.SI(ev, cl, bank, vs, st, m_t),
  hb_t: Own.Blk(ev, Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k_t, m_t), pc_t),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, Mch.step0(nr, mc, ev, k_t, m_t), u),
  go_d: FixFalseGoD(nr, hp, p, d_ins, r, ev, cl, bank, vs, mc, k_t)) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
          Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => Nt.Res.need(InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(nr, a, vs, st), w => InsRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}),
            _ => Nt.Res.words(ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))))),
            TestRun(nr, o, x, y, vs, st), Some{False{}}, ef_st),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
            ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
            Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Res.need(InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
            Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +sp0 = Own.Cal.sp(cl)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +p1 = Own.FixP1(q0)
      +tr = Own.FixTr(t, q0)
      +m0 = Own.FixM0(u, es, t, q0)
      +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
      Own.with.prog_lead(ev, m_t, Nt.Fn.rt{u}, f0, ar, body_f,
        ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc),
        Own.lookup.prog_env(ev, m_t, Nt.Fn.rt{u}, f0, ar, body_f, Own.env_ok.pe(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), Cat.found(nr, Own.Env.fs(ev), Nt.Fn.rt{u}, Nt.Fun{f0, ar, body_f}, hfind)),
        +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => hl_f => +hb_f =>
          +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d, hd_lt)
          +hd_sp = Own.env_ok.hd_sp(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t))
          +hsp_call : Li.Le(3n+sp0, Nu.n16()) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.k{Nu.n16()}, (hd_le, (hd_sp, Unit{})), {==})
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), 2n+sp0), 15n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
          +hev = exps_eval.ev(nr, es, ws_args, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st),
            Isq.exps.runs.eval(Host(nr), es, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, evws))
          +ab = Own.args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
          +hlen_ws = Own.le2.fst(Nv.Wds.length(ws_args), Own.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +hlim_ws = Own.le2.snd(Nv.Wds.length(ws_args), Own.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +cg = Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr)
          +hvs1 = K.le.trans(1n+t, Ex.Out.top(m0), Own.Env.top(ev),
            Own.le2.fst(1n+t, Ex.Out.top(m0), Ex.Out.top(tr), Ex.Out.top(m0), cg), ht_m0)
          +ht_q0 = K.le.trans(Ex.Out.top(q0), Ex.Out.top(m0), Own.Env.top(ev), Is.oe.top(m0, q0, Own.fix.oe.m_q(u, es, t, q0)), ht_m0)
          +hiw_q0 = Is.oe.iwo(m0, q0, Own.fix.oe.m_q(u, es, t, q0), Own.Env.n(ev), hiw_m0)
          +mc_t = Mch.step0(nr, mc, ev, k_t, m_t)
          +co0 = Isq.call.put5(Host(nr), es, ws_args, Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank, K.le.of_zero(Own.Cal.sp(cl)),
            Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, tr, Own.Mch.cfg(mc_t), m_t, pc_t, kc_t, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
            Own.env_ok.top1(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), K.le.refl(t), hvs_top, ht_m0, hlen_ws, hlim_ws, hsp_call,
            Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), hves, hev, hiw_m0, hsi_t, Unit{}, hb_t, at_t)
          co : Isq.CallOut5(Host(nr), Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, t, tr, Own.Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)) =
            (%Own.number.fn.eq(Own.Env.n(ev), Nt.Fn.rt{u}, at_f, hpl_f) : Isq.CallOut5(Host(nr), Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, _, t, tr, Own.Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)); co0)
          c2 : Isq.CallOut5(Host(nr), Nat.add(Ct.Exps.budget(es), 2n), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, to_f, t, tr, Own.Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)) =
            Ldq.call.of(Host(nr), Nt.Fn.rt{u}, to_f, Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, ws_args, Own.Cal.saved(cl), bank, at_f, t, tr, Own.Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev),
              Own.env_ok.top4(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), hlen_ws, hsp_call, plain.no(nr, Own.Env.fs(ev), Nt.Fn.rt{u}, Nt.Fun{f0, ar, body_f}, eo.marks(nr, ev, cl, m_t, d, eo_t), hfind), eo.done(nr, ev, cl, m_t, d, eo_t), hl_f, co)
          with.call5(nr, Nat.add(Ct.Exps.budget(es), 2n), ev, cl, bank, vs, ws_args, st, to_f, tr, mc_t,
            ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc), c2,
            +k1 => +m1 => +pc_c => +kc_tr => +hge1 => +hk1 => +s3_1 => hdat_c => hb_tr1 => hsi_1 => at_1 =>
              +eo_cal : EnvOk(nr, ev, Own.Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev))) =
                ((Own.env_ok.most(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)),
                 (Ss.prog_env.same3(Own.Env.c(ev), Own.Env.ds(ev), Own.Env.top(ev), Own.Env.ps(ev), Own.Env.ls(ev), Own.Env.ms(ev), m_t, m1, Kq.code(m_t, m1, s3_1), Own.env_ok.pe(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t))),
                  (hdat_c, (hvs1, hd_sp_f)))), (Kq.done(m_t, m1, s3_1, eo.done(nr, ev, cl, m_t, d, eo_t)), (eo.marks(nr, ev, cl, m_t, d, eo_t), K.le.add(1n, Own.Cal.sp(cl)))))
              sub_f = out.weaken(nr, InsBound(hp, p, body_f, Own.Env.fs(ev)), CalBound(hp, p, Own.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), body_f, ws_args, st, Mch.step0(nr, mc_t, ev, k1, m1),
                fn.bound.find(hp, p, Own.Env.fs(ev), Nt.Fn.rt{u}, f0, ar, body_f, Cat.found(nr, Own.Env.fs(ev), Nt.Fn.rt{u}, Nt.Fun{f0, ar, body_f}, hfind)),
                go_callee(ws_args)(body_f)(to_f)(pc_c)(k1)(m1)(Own.ProgBodyKc(body_f, Nv.Wds.length(ws_args), to_f))(f0)(ar)(Cat.found(nr, Own.Env.fs(ev), Nt.Fn.rt{u}, Nt.Fun{f0, ar, body_f}, hfind))(eo_cal)(
                  Own.prog_body.code_ok(Own.Env.at(ev, Nt.Fn.rt{u}), m_t, m1, Nt.Fn.rt{u}, ar, body_f, to_f, ws_args, Kq.code(m_t, m1, s3_1), ear, hvi_f, htop_f, hiw_f, hb_f))(hsi_1)(at_1))
              +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
              +ba2 = Nat.add(Ex.Exp.budget(a), 2n)
              +b_cf = Nat.add(Nat.add(Ct.Exps.budget(es), 2n), Nat.add(CalBound(hp, p, Own.Env.fs(ev)), 4n))
              +b_rem = Nat.add(Nat.max(ba2, b_cf), InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)))
              +hle_rem = Li.le([Nat.add(Ct.Exps.budget(es), 2n), CalBound(hp, p, Own.Env.fs(ev)), Nat.max(ba2, b_cf), InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev))],
                [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{4n}}}, Li.E.v{2n}}],
                Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.v{3n}}}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}},
                (Mx.max.r(ba2, b_cf), Unit{}), {==})
              sub_rem = out.chain_fix(nr, Nat.add(Ct.Exps.budget(es), 2n), CalBound(hp, p, Own.Env.fs(ev)), InsBound(hp, 1n+p, d_ins, Own.Env.fs(ev)), b_rem,
                p, ev, cl, bank, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, body_f, d_ins, q0, vs, ws_args, st, pc_c, kc_tr, mc_t, k1, m1,
                hle_rem, hge1, hk1, s3_1, hvs1, Own.env_ok.hvc(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), Own.env_ok.hsp(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)),
                Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t)), Own.dat.same3(cl, m_t, m1, Kq.code(m_t, m1, s3_1), Own.env_ok.dat(ev, cl, m_t, d, eo.of(nr, ev, cl, m_t, d, eo_t))), hb_tr1,
                +oks => K.trans4(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, oks),
                  Nt.Res.words(ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
                  Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(nr, p, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                  Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => Nt.Res.need(InsRun(nr, p, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                  Nt.Res.need(InsRun(nr, p, body_f, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))),
                  Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(nr, a, vs, st), w => InsRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks),
                    _ => Nt.Res.words(ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))))),
                    TestRun(nr, o, x, y, vs, st), Some{False{}}, ef_st),
                  Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
                    ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
                  Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(nr, p, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                    Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Res.need(InsRun(nr, p, b, ws_args, st, ev, oks), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
                    Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                sub_f,
                +w_out => +st2 => +k2 => +k3 => +m2 => +m3 => +pc3 => +kc3 => +gs2 => s3_2 => s3_3 => hsi3 => hb3 => at3 =>
                  go_d(w_out)(st2)(k1)(k2)(k3)(m3)(pc3)(kc3)(gs2)(
                    Kq.then(Own.Mch.m(mc), m2, m3, s3_3, Kq.then(Own.Mch.m(mc), m1, m2, s3_2, Kq.then(Own.Mch.m(mc), m_t, m1, s3_1, s3_t))))(
                    Own.post.snoc(ev, d_ins, r, vs, w_out, m3, pc3, kc3, hvs1, ht_q0, hiw_q0, hb3))(hsi3)(at3))
              out.lift(nr, bt, b_rem, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, 1n+p, ev, cl,
                Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs, st, st, mc, k_t, m_t,
                K.le.refl(InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev))), hk_t, s3_t,
                Li.le([k_t, p], [], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==}),
                _ => {==}, sub_rem)))

def exec.fix.false.find(+nr: Ck.Rule, +hp: Nat, mf: Maybe<&2, Nt.Fun>, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  emf: {Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}) == mf : Maybe<&2, Nt.Fun>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Kq.Same3(Own.Mch.m(mc), m_t),
  +ef_st: {TestRun(nr, o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo_t: EnvOk(nr, ev, cl, m_t, d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d) == True{} : Bool},
  +ht_m0: Own.BTop(ev, Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_m0: Own.Iwo(ev, Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: Own.SI(ev, cl, bank, vs, st, m_t),
  hb_t: Own.Blk(ev, Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k_t, m_t), pc_t),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, Mch.step0(nr, mc, ev, k_t, m_t), u),
  go_d: FixFalseGoD(nr, hp, p, d_ins, r, ev, cl, bank, vs, mc, k_t)) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
          Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(nr, a, vs, st), w => InsRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}),
            _ => Nt.Res.words(ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))))),
            TestRun(nr, o, x, y, vs, st), Some{False{}}, ef_st),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
            ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(nr, p, b, ws_args, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))),
            Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.fix.false.arity(nr, hp, Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, o, x, y, a, u, es, d_ins, r, ws_args, f0, ar, body_f,
        ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d, {==}, hk_t, s3_t, ef_st, evws, hfind, eo_t, hvs_top, hves, hd_lt, ht_m0, hiw_m0, hsi_t, hb_t, at_t, go_callee, go_d)

def exec.fix.false.exps(+nr: Ck.Rule, +hp: Nat, mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  emws: {ExpsRun(nr, es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Kq.Same3(Own.Mch.m(mc), m_t),
  +ef_st: {TestRun(nr, o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>},
  +eo_t: EnvOk(nr, ev, cl, m_t, d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d) == True{} : Bool},
  +ht_m0: Own.BTop(ev, Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_m0: Own.Iwo(ev, Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: Own.SI(ev, cl, bank, vs, st, m_t),
  hb_t: Own.Blk(ev, Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k_t, m_t), pc_t),
  go_callee: GoCallee(nr, hp, p, ev, cl, bank, vs, st, Mch.step0(nr, mc, ev, k_t, m_t), u),
  go_d: FixFalseGoD(nr, hp, p, d_ins, r, ev, cl, bank, vs, mc, k_t)) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(nr, a, vs, st), w => InsRun(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}),
            _ => Nt.Res.words(ExpsRun(nr, es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev)))))),
            TestRun(nr, o, x, y, vs, st), Some{False{}}, ef_st),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(nr, p, b, xs0, st, ev, Nil{}), w => s2 => Ck.Ins.run(nr, 1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Own.Env.fs(ev))))),
            ExpsRun(nr, es, vs, st), None{}, enone)))
    case Some{+ws_args} evws:
      exec.fix.false.find(nr, hp, Ck.Plain.find(nr, Own.Env.fs(ev), Nt.Fn.rt{u}), p, o, x, y, a, u, es, d_ins, r, ws_args,
        ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d, {==}, hk_t, s3_t, ef_st, evws, eo_t, hvs_top, hves, hd_lt, ht_m0, hiw_m0, hsi_t, hb_t, at_t, go_callee, go_d)

def GoFixFalse(+nr: Ck.Rule, +hp: Nat, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +d: Nat) -> Type:
  @+p: Nat -> {nf == 1n+p : Nat} -> @+k_t: Nat -> @+m_t: Mm.Buffers -> @+pc_t: U32 -> @+kc_t: U32 ->
    L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))) -> Kq.Same3(Own.Mch.m(mc), m_t) ->
    {TestRun(nr, o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>} -> EnvOk(nr, ev, cl, m_t, d) ->
    Own.PostOut(ev, Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t) ->
    Own.SI(ev, cl, bank, vs, st, m_t) -> Own.AtF(ev, cl, bank, Mch.step0(nr, mc, ev, k_t, m_t), pc_t) ->
    ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc)

def exec.fix.branch(+nr: Ck.Rule, +hp: Nat, res: Bool, nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +d: Nat,
  +evx: {ExpRun(nr, x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {ExpRun(nr, y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +evt: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +ht_h0: Own.BTop(ev, Own.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_h0: Own.Iwo(ev, Own.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  st5: Step5R(nr, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st,
    Bool.pick(Cd.Out, res, Own.FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
      Own.FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))), mc),
  go_d_true: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc),
  go_false: GoFixFalse(nr, hp, nf, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, d)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match res nf evt st5 go_d_true go_false:
    case True{} +nf0 +et st0 gdt _:
      (+k_t, (+m_t, (+pc_t, (+kc_t, (+hk_t, (+s3_t, (hb_t, (hsi_t, at_t)))))))) = st0
      exec.fix.true(nr, hp, ExpRun(nr, a, vs, st), nf0, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d,
        {==}, hk_t, s3_t, test.run.eq(nr, o, x, y, vs, st, xw, yw, Some{True{}}, evx, evy, et), eo, hvs_top, hva, ht_h0, hiw_h0, hsi_t, hb_t, at_t, gdt)
    case False{} 0n +ef st0 _ _:
      (+k_t, (+m_t, (+pc_t, (_, (_, (_, (_, (_, at_t)))))))) = st0
      out.more.at(nr, InsBound(hp, 0n, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 0n, ev, cl, bank,
        Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc, k_t, m_t, pc_t, Li.le([k_t], [], Li.E.k{0n}, Li.E.v{0n}, Unit{}, {==}),
        Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(nr, a, vs, st), w => InsRun(nr, 0n, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}), _ => Nt.Res.more{}),
          TestRun(nr, o, x, y, vs, st), Some{False{}}, test.run.eq(nr, o, x, y, vs, st, xw, yw, Some{False{}}, evx, evy, ef)), at_t)
    case False{} 1n++p +ef st0 _ gfl:
      (+k_t, (+m_t, (+pc_t, (+kc_t, (+hk_t, (+s3_t, (hb_t, (hsi_t, at_t)))))))) = st0
      +t = Nv.Wds.length(vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +m0 = Own.FixM0(u, es, t, q0)
      +ht_m0 = K.le.trans(Ex.Out.top(m0), Ex.Out.top(Own.FixH0(a, u, es, t, q0)), Own.Env.top(ev), Is.oe.top(Own.FixH0(a, u, es, t, q0), m0, Own.fix.oe.h_m(a, u, es, t, q0)), ht_h0)
      +hiw_m0 = Is.oe.iwo(Own.FixH0(a, u, es, t, q0), m0, Own.fix.oe.h_m(a, u, es, t, q0), Own.Env.n(ev), hiw_h0)
      gfl(p)({==})(k_t)(m_t)(pc_t)(kc_t)(hk_t)(s3_t)(test.run.eq(nr, o, x, y, vs, st, xw, yw, Some{False{}}, evx, evy, ef))(
        eo.same3(nr, ev, cl, Own.Mch.m(mc), m_t, d, s3_t, eo))((ht_m0, (hiw_m0, hb_t)))(hsi_t)(at_t)

def exec.fix.test(+nr: Ck.Rule, +hp: Nat, mt: Maybe<&2, Bool>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emt: {Nt.Test.run(o, xw, yw) == mt : Maybe<&2, Bool>},
  +evx: {ExpRun(nr, x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {ExpRun(nr, y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool}, +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d_true: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc),
  go_false: GoFixFalse(nr, hp, nf, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, d)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mt emt:
    case None{} enone:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        ins.run.fix.none(nr, nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{}, test.run.eq(nr, o, x, y, vs, st, xw, yw, None{}, evx, evy, enone)))
    case Some{+res} +eres:
      +t = Nv.Wds.length(vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +m0 = Own.FixM0(u, es, t, q0)
      +gm = Own.FixGm(u, es, t, q0)
      +h0 = Own.FixH0(a, u, es, t, q0)
      +bo = Bool.pick(Cd.Out, res, h0, m0)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      phm = Ex.peel.trans(h0, gm, m0, Ex.peel.exp(a, t, t, gm), Ex.peel.go(Cd.Out.count(q0), m0))
      +_tu35 = Isq.step.test(Host(nr), o, x, y, h0, m0, xw, yw, res, Own.Env.n(ev), Own.Env.top(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st),
        vs, Own.Cal.saved(cl), bank, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
        Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hvs_top, htop_o, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
        hvo, hvx, hvy, evx, evy, eres, hiw, hsi, phm, hb, at)
      +hiw_h0 = iwo_step5.iwo(nr, bt, ev, cl, bank, vs, st, h0, bo, mc, _tu35)
      st5 = iwo_step5.st(nr, bt, ev, cl, bank, vs, st, h0, bo, mc, _tu35)
      exec.fix.branch(nr, hp, res, nf, o, x, y, a, u, es, d_ins, r, xw, yw, ev, cl, bank, vs, st, mc, d,
        evx, evy, eres, eo, hvs_top, hva, Own.top.of_test(ev, o, x, y, t, h0, m0, htop_o), hiw_h0, st5, go_d_true, go_false)

def exec.fix.of(+nr: Ck.Rule, +hp: Nat, mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emx: {ExpRun(nr, x, vs, st) == mx : Maybe<&2, Nt.Wd>}, emy: {ExpRun(nr, y, vs, st) == my : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool}, +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_d_true: GoSnoc(nr, hp, nf, d_ins, r, ev, cl, bank, vs, mc),
  go_false: GoFixFalse(nr, hp, nf, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, d)) ->
  ExecOut(nr, InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mx my emx emy:
    case None{} _ ex _:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        ins.run.fix.none(nr, nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{},
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, ExpRun(nr, y, vs, st)), ExpRun(nr, x, vs, st), None{}, ex)))
    case Some{+xw} None{} ex ey:
      out.wrong(nr, InsBound(hp, nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        ins.run.fix.none(nr, nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{},
          K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, u0 => v0 => Nt.Exp.test.run(o, u0, v0),
            ExpRun(nr, x, vs, st), Some{xw}, ExpRun(nr, y, vs, st), None{}, ex, ey)))
    case Some{+xw} Some{+yw} ex ey:
      exec.fix.test(nr, hp, Nt.Test.run(o, xw, yw), nf, o, x, y, a, u, es, d_ins, r, xw, yw, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, ex, ey, eo, hvs_top, htop_o, hvo, hvx, hvy, hva, hiw, hsi, hb, at, go_d_true, go_false)

def exec.jump.arity(+nr: Ck.Rule, +hp: Nat, ok: Bool, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Ck.Plain.find(nr, Own.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, Own.Env.ds(ev)), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoTail(nr, hp, p, ev, cl, bank, st, mc, Some{f})) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.jump{f, es}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), f), Nv.Wds.length(ws_args)), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), f), Nv.Wds.length(xs0)), b => InsRun(nr, p, b, xs0, st, ev, Nil{}))),
            ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
            Ck.Plain.find(nr, Own.Env.fs(ev), f), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
            Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +sp0 = Own.Cal.sp(cl)
      +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
      Own.with.prog_lead(ev, Own.Mch.m(mc), f, f0, ar, body_f,
        ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc),
        Own.lookup.prog_env(ev, Own.Mch.m(mc), f, f0, ar, body_f, Own.env_ok.pe(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Cat.found(nr, Own.Env.fs(ev), f, Nt.Fun{f0, ar, body_f}, hfind)),
        +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => hl_f => +hb_f =>
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(f, Own.Env.ds(ev)), 1n+sp0), 15n) =
            Li.le([Nt.Fn.depth(f, Own.Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (Own.env_ok.hd_sp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Unit{})), {==})
          +hev = exps_eval.ev(nr, es, ws_args, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st),
            Isq.exps.runs.eval(Host(nr), es, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, evws))
          +ab = Own.args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
          +hlen_ws = Own.le2.fst(Nv.Wds.length(ws_args), Own.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +hlim_ws = Own.le2.snd(Nv.Wds.length(ws_args), Own.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +jo0 = Isq.jump.last.same(Forks(nr), nr, False{}, Isq.How.jump{Cd.Word32.fn{f}, Isq.How.any(ws_args)}, Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, Own.Cal.saved(cl), bank, Re.Number(Own.Env.n(ev), Cd.Word32.fn{f}), Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev),
            Isq.jump.put5(Host(nr), False{}, es, ws_args, Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank,
            Cd.Word32.fn{f}, t, r, Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
            Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
            Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hves, hev, hiw, hsi, Unit{}, hb, at, eo.jumps(nr, ev, cl, Own.Mch.m(mc), d, eo)))
          jo : Isq.JumpOut5(Host(nr), Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, Own.Cal.saved(cl), bank, at_f, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)) =
            (%Own.number.fn.eq(Own.Env.n(ev), f, at_f, hpl_f) : Isq.JumpOut5(Host(nr), Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, Own.Cal.saved(cl), bank, _, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)); jo0)
          j2 : Isq.JumpOut5(Host(nr), Nat.add(Ct.Exps.budget(es), 2n), Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, Own.Cal.saved(cl), bank, to_f, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)) =
            Ldq.jump.of(Host(nr), f, to_f, Ct.Exps.budget(es), Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, Own.Cal.saved(cl), bank, at_f, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev),
              Own.env_ok.top4(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hlen_ws, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), plain.no(nr, Own.Env.fs(ev), f, Nt.Fun{f0, ar, body_f}, eo.marks(nr, ev, cl, Own.Mch.m(mc), d, eo), hfind), eo.done(nr, ev, cl, Own.Mch.m(mc), d, eo), hl_f, jo)
          with.jump5(nr, Nat.add(Ct.Exps.budget(es), 2n), ev, cl, bank, ws_args, st, to_f, mc,
            ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc), j2,
            +k1 => +m1 => +hge1 => +hk1 => +s3_1 => hsi_1 => at_1 =>
              +eo1 : EnvOk(nr, ev, cl, m1, Nt.Fn.depth(f, Own.Env.ds(ev))) =
                ((Own.env_ok.most(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
                 (Ss.prog_env.same3(Own.Env.c(ev), Own.Env.ds(ev), Own.Env.top(ev), Own.Env.ps(ev), Own.Env.ls(ev), Own.Env.ms(ev), Own.Mch.m(mc), m1, Kq.code(Own.Mch.m(mc), m1, s3_1), Own.env_ok.pe(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo))),
                  (Own.dat.same3(cl, Own.Mch.m(mc), m1, Kq.code(Own.Mch.m(mc), m1, s3_1), Own.env_ok.dat(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo))),
                   (Own.env_ok.hvc(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hd_sp_f)))), (Kq.done(Own.Mch.m(mc), m1, s3_1, eo.done(nr, ev, cl, Own.Mch.m(mc), d, eo)), (eo.marks(nr, ev, cl, Own.Mch.m(mc), d, eo), eo.low(nr, ev, cl, Own.Mch.m(mc), d, eo))))
              out.lift(nr, Nat.add(Ct.Exps.budget(es), 2n), InsBound(hp, p, body_f, Own.Env.fs(ev)), InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, Own.Env.fs(ev)), 1n+p, p, ev, cl,
                Nt.Ins.jump{f, es}, body_f, vs, ws_args, st, st, mc, k1, m1,
                Ct.le.add(Nat.add(Ct.Exps.budget(es), 2n), Nat.add(Ct.Exps.budget(es), 2n), InsBound(hp, p, body_f, Own.Env.fs(ev)), CalBound(hp, p, Own.Env.fs(ev)), K.le.refl(Nat.add(Ct.Exps.budget(es), 2n)), fn.bound.find(hp, p, Own.Env.fs(ev), f, f0, ar, body_f, Cat.found(nr, Own.Env.fs(ev), f, Nt.Fun{f0, ar, body_f}, hfind))),
                hk1, s3_1, Ct.le.add(1n, k1, p, p, hge1, K.le.refl(p)),
                +oks => K.trans3(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.jump{f, es}, vs, st, ev, oks),
                  Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), f), Nv.Wds.length(ws_args)), b => InsRun(nr, p, b, ws_args, st, ev, oks)),
                  Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => InsRun(nr, p, b, ws_args, st, ev, oks)),
                  InsRun(nr, p, body_f, ws_args, st, ev, oks),
                  Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), f), Nv.Wds.length(xs0)), b => InsRun(nr, p, b, xs0, st, ev, oks))),
                    ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
                  Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => InsRun(nr, p, b, ws_args, st, ev, oks)),
                    Ck.Plain.find(nr, Own.Env.fs(ev), f), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => InsRun(nr, p, b, ws_args, st, ev, oks)),
                    Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                go_callee(ws_args)(f)(body_f)(to_f)(k1)(m1)(Own.ProgBodyKc(body_f, Nv.Wds.length(ws_args), to_f))({==})(f0)(ar)(Cat.found(nr, Own.Env.fs(ev), f, Nt.Fun{f0, ar, body_f}, hfind))(plain.no(nr, Own.Env.fs(ev), f, Nt.Fun{f0, ar, body_f}, eo.marks(nr, ev, cl, Own.Mch.m(mc), d, eo), hfind))(eo1)(
                  Own.prog_body.code_ok(Own.Env.at(ev, f), Own.Mch.m(mc), m1, f, ar, body_f, to_f, ws_args, Kq.code(Own.Mch.m(mc), m1, s3_1), ear, hvi_f, htop_f, hiw_f, hb_f))(hsi_1)(at_1))))

def exec.jump.find(+nr: Ck.Rule, +hp: Nat, mf: Maybe<&2, Nt.Fun>, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emf: {Ck.Plain.find(nr, Own.Env.fs(ev), f) == mf : Maybe<&2, Nt.Fun>},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, Own.Env.ds(ev)), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoTail(nr, hp, p, ev, cl, bank, st, mc, Some{f})) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.jump{f, es}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), f), Nv.Wds.length(ws_args)), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), f), Nv.Wds.length(xs0)), b => InsRun(nr, p, b, xs0, st, ev, Nil{}))),
            ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
            Ck.Plain.find(nr, Own.Env.fs(ev), f), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.jump.arity(nr, hp, Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, f, es, r, ws_args, f0, ar, body_f,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, evws, hfind, eo, hvs_top, htop_o, hves, hd_le, hiw, hsi, hb, at, go_callee)

def exec.jump.of(+nr: Ck.Rule, +hp: Nat, mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emws: {ExpsRun(nr, es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, Own.Env.ds(ev)), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoTail(nr, hp, p, ev, cl, bank, st, mc, Some{f})) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.jump{f, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, Own.Env.fs(ev), f), Nv.Wds.length(xs0)), b => InsRun(nr, p, b, xs0, st, ev, Nil{}))),
          ExpsRun(nr, es, vs, st), None{}, enone))
    case Some{+ws_args} evws:
      exec.jump.find(nr, hp, Ck.Plain.find(nr, Own.Env.fs(ev), f), p, f, es, r, ws_args, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eo, hvs_top, htop_o, hves, hd_le, hiw, hsi, hb, at, go_callee)

def goto.run.eq(+nr: Ck.Rule, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>, +st: Own.St, +ev: Own.Env, +oks: List<&2, Bool>,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn,
  evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  eve: {ExpRun(nr, e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>},
  efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>}) ->
  {InsRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, oks) ==
   Nt.Res.goto(Ck.Plain.find(nr, Own.Env.fs(ev), g), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, oks)) : Nt.Res}:
  K.trans3(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, oks),
    Nt.Res.word(ExpRun(nr, e, vs, st), x0 => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, oks))),
    Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(wg)), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, oks)),
    Nt.Res.goto(Ck.Plain.find(nr, Own.Env.fs(ev), g), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, oks)),
    Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(ExpRun(nr, e, vs, st), x0 => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), b => InsRun(nr, p, b, xs0, st, ev, oks)))),
      ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
    Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, oks))),
      ExpRun(nr, e, vs, st), Some{wg}, eve),
    Equal.cong(Maybe<&2, Nt.Fn>, Nt.Res, z => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), z), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, oks)),
      Nt.Wd.fn(wg), Some{g}, efn))

# a function with an Ins.goto needs so much room that it is called by none
def goto.none(+cl: Own.Cal, +d: Nat, +h: Li.Le(14n, d), +g: Li.Le(Nat.add(d, 1n+Own.Cal.sp(cl)), 15n), +l: Li.Le(1n, Own.Cal.sp(cl))) -> {False{} == True{} : Bool}:
  Li.le([d, Own.Cal.sp(cl)], [Li.Two{Li.E.k{14n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{15n}}, Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.k{0n}, (h, (g, (l, Unit{}))), {==})

def exec.goto.arity(+nr: Ck.Rule, +hp: Nat, ok: Bool, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body_g: Nt.Ins,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {ExpRun(nr, e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>}, +efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>},
  +hfind: {Ck.Plain.find(nr, Own.Env.fs(ev), g) == Some{Nt.Fun{f0, ar, body_g}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Own.Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoTail(nr, hp, p, ev, cl, bank, st, mc, None{})) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match ok eok:
    case False{} +ef:
      +t = Nv.Wds.length(vs)
      +b1 = Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es))
      +_tu38 = Isq.exps.runs.eval(Host(nr), es, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, evws)
      +elen_ws = exps_eval.len(nr, es, ws_args, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), _tu38)
      +hev = exps_eval.ev(nr, es, ws_args, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), _tu38)
      Own.with.prog_lead(ev, Own.Mch.m(mc), g, f0, ar, body_g,
        ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc),
        Own.lookup.prog_env(ev, Own.Mch.m(mc), g, f0, ar, body_g, Own.env_ok.pe(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Cat.found(nr, Own.Env.fs(ev), g, Nt.Fun{f0, ar, body_g}, hfind)),
        +at_g => +hpl_g => +hlt_ar => _ => _ => _ => +hfat_g => _ => _ => _ =>
          +_tu39 = Own.any_takes.prog_env(ev, Own.Mch.m(mc), List.length(&2, Nt.Exp, es), Own.env_ok.pe(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hany)
          +hlt_es = Own.any_takes.lt(ev, List.length(&2, Nt.Exp, es), _tu39)
          +hle_es = Own.any_takes.le(ev, List.length(&2, Nt.Exp, es), _tu39)
          +hlen_ws : Li.Le(Nv.Wds.length(ws_args), Own.Env.top(ev)) =
            (%Equal.sym(Nat, Nv.Wds.length(ws_args), List.length(&2, Nt.Exp, es), elen_ws) : Li.Le(_, Own.Env.top(ev)); hle_es)
          +hlim_ws : Li.Le(Nv.Wds.length(ws_args), Nu.n32768()) =
            (%Equal.sym(Nat, Nv.Wds.length(ws_args), List.length(&2, Nt.Exp, es), elen_ws) : Li.Le(_, Nu.n32768());
             Li.le([List.length(&2, Nt.Exp, es)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n32768()}}], Li.E.v{0n}, Li.E.k{Nu.n32768()}, (K.lt.le(List.length(&2, Nt.Exp, es), Nu.n32768(), hlt_es), Unit{}), {==}))
          +hne_es : {Nat.is_eq(ar, List.length(&2, Nt.Exp, es)) == False{} : Bool} = (%elen_ws : {Nat.is_eq(ar, _) == False{} : Bool}; ef)
          +et = K.trans3(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
            Nt.Res.goto(Ck.Plain.find(nr, Own.Env.fs(ev), g), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
            Nt.Res.goto.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_g, b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
            Nt.Res.trap{}, goto.run.eq(nr, p, e, es, vs, st, ev, Nil{}, ws_args, wg, g, evws, eve, efn),
            Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
              Ck.Plain.find(nr, Own.Env.fs(ev), g), Some{Nt.Fun{f0, ar, body_g}}, hfind),
            Equal.cong(Bool, Nt.Res, k => Nt.Res.goto.if(k, body_g, b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
              Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef))
          out.trap(nr, b1, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
            K.le.trans(b1, Nat.add(b1, 2n), Nat.add(Nat.add(b1, 2n), CalBound(hp, p, Own.Env.fs(ev))), K.le.add(b1, 2n), K.le.add(Nat.add(b1, 2n), CalBound(hp, p, Own.Env.fs(ev)))), et,
            Isq.goto.put.wrong5(Host(nr), False{}, es, ws_args, Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank,
              e, wg, at_g, U32.from_nat(List.length(&2, Nt.Exp, es)), U32.from_nat(ar), t, r,
              Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
              Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
              Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hve, hves, eve, hev,
              +lo => +hi => hre => Own.wd.fn.elo(wg, Own.Env.n(ev), g, at_g, efn, hpl_g, lo, hi, hre),
              hfat_g, Own.u32.ne.of_nat_ne(ar, List.length(&2, Nt.Exp, es), hlt_ar, hlt_es, hne_es), hiw, hsi, Unit{}, hb, at, goto.none(cl, d, hd14, Own.env_ok.hd_sp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), eo.low(nr, ev, cl, Own.Mch.m(mc), d, eo)))))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +sp0 = Own.Cal.sp(cl)
      +b1 = Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es))
      +_tu38 = Isq.exps.runs.eval(Host(nr), es, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, evws)
      +elen_ws = exps_eval.len(nr, es, ws_args, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), _tu38)
      +hev = exps_eval.ev(nr, es, ws_args, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), _tu38)
      +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
      Own.with.prog_lead(ev, Own.Mch.m(mc), g, f0, ar, body_g,
        ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc),
        Own.lookup.prog_env(ev, Own.Mch.m(mc), g, f0, ar, body_g, Own.env_ok.pe(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Cat.found(nr, Own.Env.fs(ev), g, Nt.Fun{f0, ar, body_g}, hfind)),
        +at_g => +hpl_g => +hlt_ar => +hvi_g => +htop_g => +hiw_g => +hfat_g => +to_g => hl_g => +hb_g =>
          +hd_sp_g : Li.Le(Nat.add(Nt.Fn.depth(g, Own.Env.ds(ev)), 1n+sp0), 15n) =
            Li.le([Nt.Fn.depth(g, Own.Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.v{0n}, Li.E.k{14n}}, Li.Two{Li.E.k{14n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}, (Own.fn.depth.le14(g, Own.Env.ds(ev)), (hd14, (Own.env_ok.hd_sp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), Unit{}))), {==})
          +ear_es = Equal.trans(Nat, ar, Nv.Wds.length(ws_args), List.length(&2, Nt.Exp, es), ear, elen_ws)
          +_tu40 = Own.args.bounds(ev, ar, body_g, ws_args, ear, hlt_ar, htop_g)
          +hlen_ws = Own.le2.fst(Nv.Wds.length(ws_args), Own.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), _tu40)
          +hlim_ws = Own.le2.snd(Nv.Wds.length(ws_args), Own.Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), _tu40)
          +hfat_es : F.At(Own.Mch.m(mc), 3, at_g, U32.from_nat(List.length(&2, Nt.Exp, es))) = (%ear_es : F.At(Own.Mch.m(mc), 3, at_g, U32.from_nat(_)); hfat_g)
          jo : Isq.JumpOut5(Host(nr), b1, Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, Own.Cal.saved(cl), bank, at_g, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)) =
            Isq.jump.last.same(Forks(nr), nr, False{}, Isq.How.goto{wg, Isq.How.any(ws_args)}, b1, Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, Own.Cal.saved(cl), bank, at_g, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev),
            Isq.goto.put.ok5(Host(nr), False{}, es, ws_args, Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), vs, Nil{}, Own.Cal.saved(cl), bank,
              e, wg, at_g, U32.from_nat(List.length(&2, Nt.Exp, es)), t, r,
              Own.Mch.cfg(mc), Own.Mch.m(mc), pc, kc, 4294967295, Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev), Own.Env.most(ev), t,
              Own.env_ok.top1(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
              Own.env_ok.bools(ev), Own.env_ok.inj(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hve, hves, eve, hev,
              +lo => +hi => hre => Own.wd.fn.elo(wg, Own.Env.n(ev), g, at_g, efn, hpl_g, lo, hi, hre), hfat_es, hiw, hsi, Unit{}, hb, at, goto.none(cl, d, hd14, Own.env_ok.hd_sp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), eo.low(nr, ev, cl, Own.Mch.m(mc), d, eo))))
          j2 : Isq.JumpOut5(Host(nr), Nat.add(b1, 2n), Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, Own.Cal.saved(cl), bank, to_g, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev)) =
            Ldq.jump.of(Host(nr), g, to_g, b1, Own.Env.n(ev), Own.Env.top(ev), Own.Env.two(ev), Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), ws_args, Own.Cal.saved(cl), bank, at_g, Own.Mch.cfg(mc), Own.Mch.m(mc), 4294967295, Sp.Streams{Own.Mch.gs(mc), Own.Env.xs(ev), Own.Env.qs(ev)}, Own.Env.most(ev),
              Own.env_ok.top4(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hlen_ws, Own.env_ok.hsp(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), plain.no(nr, Own.Env.fs(ev), g, Nt.Fun{f0, ar, body_g}, eo.marks(nr, ev, cl, Own.Mch.m(mc), d, eo), hfind), eo.done(nr, ev, cl, Own.Mch.m(mc), d, eo), hl_g, jo)
          with.jump5(nr, Nat.add(b1, 2n), ev, cl, bank, ws_args, st, to_g, mc,
            ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc),
            j2,
            +k1 => +m1 => +hge1 => +hk1 => +s3_1 => hsi_1 => at_1 =>
              +eo1 : EnvOk(nr, ev, cl, m1, Nt.Fn.depth(g, Own.Env.ds(ev))) =
                ((Own.env_ok.most(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)),
                 (Ss.prog_env.same3(Own.Env.c(ev), Own.Env.ds(ev), Own.Env.top(ev), Own.Env.ps(ev), Own.Env.ls(ev), Own.Env.ms(ev), Own.Mch.m(mc), m1, Kq.code(Own.Mch.m(mc), m1, s3_1), Own.env_ok.pe(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo))),
                  (Own.dat.same3(cl, Own.Mch.m(mc), m1, Kq.code(Own.Mch.m(mc), m1, s3_1), Own.env_ok.dat(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo))),
                   (Own.env_ok.hvc(ev, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), hd_sp_g)))), (Kq.done(Own.Mch.m(mc), m1, s3_1, eo.done(nr, ev, cl, Own.Mch.m(mc), d, eo)), (eo.marks(nr, ev, cl, Own.Mch.m(mc), d, eo), eo.low(nr, ev, cl, Own.Mch.m(mc), d, eo))))
              out.lift(nr, Nat.add(b1, 2n), InsBound(hp, p, body_g, Own.Env.fs(ev)), InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, p, ev, cl,
                Nt.Ins.goto{e, es}, body_g, vs, ws_args, st, st, mc, k1, m1,
                Ct.le.add(Nat.add(b1, 2n), Nat.add(b1, 2n), InsBound(hp, p, body_g, Own.Env.fs(ev)), CalBound(hp, p, Own.Env.fs(ev)), K.le.refl(Nat.add(b1, 2n)), fn.bound.find(hp, p, Own.Env.fs(ev), g, f0, ar, body_g, Cat.found(nr, Own.Env.fs(ev), g, Nt.Fun{f0, ar, body_g}, hfind))),
                hk1, s3_1, Ct.le.add(1n, k1, p, p, hge1, K.le.refl(p)),
                +oks => K.trans3(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, oks),
                  Nt.Res.goto(Ck.Plain.find(nr, Own.Env.fs(ev), g), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, oks)),
                  Nt.Res.goto.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_g, b => InsRun(nr, p, b, ws_args, st, ev, oks)),
                  InsRun(nr, p, body_g, ws_args, st, ev, oks), goto.run.eq(nr, p, e, es, vs, st, ev, oks, ws_args, wg, g, evws, eve, efn),
                  Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, oks)),
                    Ck.Plain.find(nr, Own.Env.fs(ev), g), Some{Nt.Fun{f0, ar, body_g}}, hfind),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.goto.if(k, body_g, b => InsRun(nr, p, b, ws_args, st, ev, oks)),
                    Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                go_callee(ws_args)(g)(body_g)(to_g)(k1)(m1)(Own.ProgBodyKc(body_g, Nv.Wds.length(ws_args), to_g))(Unit{})(f0)(ar)(Cat.found(nr, Own.Env.fs(ev), g, Nt.Fun{f0, ar, body_g}, hfind))(plain.no(nr, Own.Env.fs(ev), g, Nt.Fun{f0, ar, body_g}, eo.marks(nr, ev, cl, Own.Mch.m(mc), d, eo), hfind))(eo1)(
                  Own.prog_body.code_ok(Own.Env.at(ev, g), Own.Mch.m(mc), m1, g, ar, body_g, to_g, ws_args, Kq.code(Own.Mch.m(mc), m1, s3_1), ear, hvi_g, htop_g, hiw_g, hb_g))(hsi_1)(at_1))))

def exec.goto.find(+nr: Ck.Rule, +hp: Nat, mf: Maybe<&2, Nt.Fun>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emf: {Ck.Plain.find(nr, Own.Env.fs(ev), g) == mf : Maybe<&2, Nt.Fun>},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {ExpRun(nr, e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>}, +efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Own.Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoTail(nr, hp, p, ev, cl, bank, st, mc, None{})) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
          Nt.Res.goto(Ck.Plain.find(nr, Own.Env.fs(ev), g), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
          Nt.Res.wrong{}, goto.run.eq(nr, p, e, es, vs, st, ev, Nil{}, ws_args, wg, g, evws, eve, efn),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
            Ck.Plain.find(nr, Own.Env.fs(ev), g), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_g}} hfind:
      exec.goto.arity(nr, hp, Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, e, es, r, ws_args, wg, g, f0, ar, body_g,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, evws, eve, efn, hfind, eo, hvs_top, htop_o, hve, hves, hany, hd14, hiw, hsi, hb, at, go_callee)

def exec.goto.fn(+nr: Ck.Rule, +hp: Nat, mg: Maybe<&2, Nt.Fn>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emg: {Nt.Wd.fn(wg) == mg : Maybe<&2, Nt.Fn>},
  +evws: {ExpsRun(nr, es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {ExpRun(nr, e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Own.Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoTail(nr, hp, p, ev, cl, bank, st, mc, None{})) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match mg emg:
    case None{} enone:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(nr, e, vs, st), x0 => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, Nil{}))),
          Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(wg)), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(ExpRun(nr, e, vs, st), x0 => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), b => InsRun(nr, p, b, xs0, st, ev, Nil{})))),
            ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, Nil{}))),
            ExpRun(nr, e, vs, st), Some{wg}, eve),
          Equal.cong(Maybe<&2, Nt.Fn>, Nt.Res, z => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), z), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, Nil{})),
            Nt.Wd.fn(wg), None{}, enone)))
    case Some{+g} efn:
      exec.goto.find(nr, hp, Ck.Plain.find(nr, Own.Env.fs(ev), g), p, e, es, r, ws_args, wg, g, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eve, efn, eo, hvs_top, htop_o, hve, hves, hany, hd14, hiw, hsi, hb, at, go_callee)

def exec.goto.of(+nr: Ck.Rule, +hp: Nat, mws: Maybe<&2, List<&2, Nt.Wd>>, me: Maybe<&2, Nt.Wd>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  emws: {ExpsRun(nr, es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>}, eme: {ExpRun(nr, e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Own.Env.top(ev)),
  +htop_o: Own.BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Own.Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Own.Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  hb: Own.Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), Own.Mch.m(mc), pc, kc),
  at: Own.AtF(ev, cl, bank, mc, pc), go_callee: GoTail(nr, hp, p, ev, cl, bank, st, mc, None{})) ->
  ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match mws me emws eme:
    case None{} _ enone _:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(ExpRun(nr, e, vs, st), x0 => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), b => InsRun(nr, p, b, xs0, st, ev, Nil{})))),
          ExpsRun(nr, es, vs, st), None{}, enone))
    case Some{+ws_args} None{} evws enone:
      out.wrong(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nr, 1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(nr, e, vs, st), x0 => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, Nil{}))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(ExpRun(nr, e, vs, st), x0 => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), b => InsRun(nr, p, b, xs0, st, ev, Nil{})))),
            ExpsRun(nr, es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Ck.Plain.named(nr, Own.Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(nr, p, b, ws_args, st, ev, Nil{}))),
            ExpRun(nr, e, vs, st), None{}, enone)))
    case Some{+ws_args} Some{+wg} evws eve:
      exec.goto.fn(nr, hp, Nt.Wd.fn(wg), p, e, es, r, ws_args, wg, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eve, eo, hvs_top, htop_o, hve, hves, hany, hd14, hiw, hsi, hb, at, go_callee)

def exec.sub(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: Own.Env, +f: Nt.Fn, +cl: Own.Cal, +bank: Bool, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +d: Nat,
  +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), si: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)),
  run: @+eo2: EnvOk(nr, Own.Env.at(ev, f), cl, Own.Mch.m(mc), d) -> @+si2: Own.SI(Own.Env.at(ev, f), cl, bank, vs, st, Own.Mch.m(mc)) -> ExecOut(nr, InsBound(hp, p, body, Own.Env.fs(ev)), p, Own.Env.at(ev, f), cl, body, vs, st, mc)) ->
  ExecOut(nr, InsBound(hp, p, body, Own.Env.fs(ev)), p, ev, cl, body, vs, st, mc):
  out.back(nr, InsBound(hp, p, body, Own.Env.fs(ev)), p, ev, f, cl, body, vs, st, mc,
    run((Own.env_ok.like(ev, f, cl, Own.Mch.m(mc), d, eo.of(nr, ev, cl, Own.Mch.m(mc), d, eo)), (eo.done(nr, ev, cl, Own.Mch.m(mc), d, eo), (eo.marks(nr, ev, cl, Own.Mch.m(mc), d, eo), eo.low(nr, ev, cl, Own.Mch.m(mc), d, eo)))))(Own.si.like(ev, f, cl, bank, vs, st, Own.Mch.m(mc), si)))

# The runs without a mark
# -----------------------

# Rt.copy, Rt.move and Rt.follow: the functions that Rt.scan calls, and that they call
def Kin(+u: Nat) -> Bool:
  Nat.is_eq(u, 9n) || (Nat.is_eq(u, 10n) || Nat.is_eq(u, 103n))

def Kin.fn(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.rt{+u}:
      Kin(u)
    case Nt.Fn.def{_, _, _}:
      False{}

# this code calls no others, and goes on with no others
def Clean(c: Nt.Ins) -> Bool:
  match c:
    case Nt.Ins.let{_, d}:
      Clean(d)
    case Nt.Ins.if{_, _, _, h, m}:
      Clean(h) && Clean(m)
    case Nt.Ins.cell{_, _, d}:
      Clean(d)
    case Nt.Ins.store{_, _, _, d}:
      Clean(d)
    case Nt.Ins.set{_, _, d}:
      Clean(d)
    case Nt.Ins.put{_, _, _, d}:
      Clean(d)
    case Nt.Ins.grow{_, d}:
      Clean(d)
    case Nt.Ins.flat_get{_, d}:
      Clean(d)
    case Nt.Ins.flat_set{_, _, d}:
      Clean(d)
    case Nt.Ins.flat_grow{_, d}:
      Clean(d)
    case Nt.Ins.call{+u, _, d}:
      Kin(u) && Clean(d)
    case Nt.Ins.fix{_, _, _, _, _, _, _}:
      False{}
    case Nt.Ins.jump{f, _}:
      Kin.fn(f)
    case Nt.Ins.goto{_, _}:
      False{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

def Clean.fun(f: Maybe<&2, Nt.Fun>) -> Bool:
  match f:
    case Some{Nt.Fun{_, _, b}}:
      Clean(b)
    case None{}:
      True{}

def Kins(+fs: List<&2, Nt.Fun>) -> Bool:
  Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{9n})) && (Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{10n})) && Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{103n})))

def kin.no(u: Nat, h: {Kin(u) == True{} : Bool}) -> {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == False{} : Bool}:
  match u h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n _:
      {==}
    case 10n _:
      {==}
    case 11n x:
      K.ff({Ly.Fn.is_bulk(Nt.Fn.rt{11n}) == False{} : Bool}, x)
    case 12n x:
      K.ff({Ly.Fn.is_bulk(Nt.Fn.rt{12n}) == False{} : Bool}, x)
    case 13n+v _:
      {==}

def kin.fun(+x: Maybe<&2, Nt.Fun>, +f0: Nt.Fn, +ar: Nat, +b: Nt.Ins, h: {Clean.fun(x) == True{} : Bool}, e: {x == Some{Nt.Fun{f0, ar, b}} : Maybe<&2, Nt.Fun>}) -> {Clean(b) == True{} : Bool}:
  (%e : {Clean.fun(_) == True{} : Bool}; h)

def kin.pick(q: Bool, +u: Nat, +n: Nat, -G: Type, hit: {u == n : Nat} -> G, miss: {Nat.is_eq(u, n) == False{} : Bool} -> G, +e: {Nat.is_eq(u, n) == q : Bool}) -> G:
  match q:
    case True{}:
      hit(K.eq.nat(u, n, e))
    case False{}:
      miss(e)

def kin.at(+u: Nat, +n: Nat, +fs: List<&2, Nt.Fun>, +f0: Nt.Fn, +ar: Nat, +b: Nt.Ins, +q: {u == n : Nat}, h: {Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{n})) == True{} : Bool}, e: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, b}} : Maybe<&2, Nt.Fun>}) -> {Clean(b) == True{} : Bool}:
  kin.fun(Nt.Fun.find(fs, Nt.Fn.rt{n}), f0, ar, b, h, (%q : {Nt.Fun.find(fs, Nt.Fn.rt{_}) == Some{Nt.Fun{f0, ar, b}} : Maybe<&2, Nt.Fun>}; e))

def kin.last(a: Bool, b: Bool, c: Bool, h: {(a || (b || c)) == True{} : Bool}, x: {a == False{} : Bool}, y: {b == False{} : Bool}) -> {c == True{} : Bool}:
  match a b x y:
    case False{} False{} _ _:
      h
    case True{} _ x0 _:
      K.ft({c == True{} : Bool}, x0)
    case False{} True{} _ y0:
      K.ft({c == True{} : Bool}, y0)

def kin.body(+u: Nat, +fs: List<&2, Nt.Fun>, +f0: Nt.Fn, +ar: Nat, +b: Nt.Ins, +h: {Kin(u) == True{} : Bool}, +ks: {Kins(fs) == True{} : Bool}, +e: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, b}} : Maybe<&2, Nt.Fun>}) -> {Clean(b) == True{} : Bool}:
  +a9 = Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{9n}))
  +a10 = Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{10n}))
  +a13 = Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{103n}))
  +r = K.and.r(a9, a10 && a13, ks)
  kin.pick(Nat.is_eq(u, 9n), u, 9n, {Clean(b) == True{} : Bool}, q => kin.at(u, 9n, fs, f0, ar, b, q, K.and.l(a9, a10 && a13, ks), e),
    +x => kin.pick(Nat.is_eq(u, 10n), u, 10n, {Clean(b) == True{} : Bool}, q => kin.at(u, 10n, fs, f0, ar, b, q, K.and.l(a10, a13, r), e),
      y => kin.at(u, 103n, fs, f0, ar, b, K.eq.nat(u, 103n, kin.last(Nat.is_eq(u, 9n), Nat.is_eq(u, 10n), Nat.is_eq(u, 103n), h, x, y)), K.and.r(a10, a13, r), e), {==}), {==})

def clean.is(+x: Maybe<&2, Nt.Fun>, +y: Nt.Fun, e: {x == Some{y} : Maybe<&2, Nt.Fun>}, h: {Clean.fun(Some{y}) == True{} : Bool}) -> {Clean.fun(x) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Nt.Fun>, x, Some{y}, e) : {Clean.fun(_) == True{} : Bool}
  h

def kins.has(+fs: List<&2, Nt.Fun>, h: Runs(fs)) -> {Kins(fs) == True{} : Bool}:
  ((a, (b, c)), _) = h
  K.and.i(Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{9n})), Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{10n})) && Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{103n})), clean.is(Nt.Fun.find(fs, Nt.Fn.rt{9n}), Rt.Fun.copy(), a, {==}),
    K.and.i(Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{10n})), Clean.fun(Nt.Fun.find(fs, Nt.Fn.rt{103n})), clean.is(Nt.Fun.find(fs, Nt.Fn.rt{10n}), Rt.Fun.move(), b, {==}), clean.is(Nt.Fun.find(fs, Nt.Fn.rt{103n}), Rt.Fun.follow(), c, {==})))

def kin.to(f: Nt.Fn, +fs: List<&2, Nt.Fun>, +f0: Nt.Fn, +ar: Nat, +b: Nt.Ins, h: {Kin.fn(f) == True{} : Bool}, +ks: {Kins(fs) == True{} : Bool}, e: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f0, ar, b}} : Maybe<&2, Nt.Fun>}) -> {Clean(b) == True{} : Bool}:
  match f h e:
    case Nt.Fn.rt{+u} x e0:
      kin.body(u, fs, f0, ar, b, x, ks, e0)
    case Nt.Fn.def{_, _, _} x _:
      K.ff({Clean(b) == True{} : Bool}, x)

def mark.none(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: Own.Env, +cl: Own.Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +u: Nat, nb: {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == False{} : Bool}) -> GoMark(nr, hp, p, ev, cl, bank, vs, st, mc, u):
  eb => +ws => +body_f => +at_f => +to_f => +pc_c => +k1 => +m1 => +kc_f => +f0 => +ar => _ => _ => _ => _ => _ => _ => _ =>
    K.ft(MarkOut(nr, CalBound(hp, p, Own.Env.fs(ev)), p, ev, Own.Cal.push(cl, pc_c, bank, vs), u, body_f, ws, st, Mch.step0(nr, mc, ev, k1, m1)), Equal.trans(Bool, True{}, Ly.Fn.is_bulk(Nt.Fn.rt{u}), False{}, Equal.sym(Bool, Ly.Fn.is_bulk(Nt.Fn.rt{u}), True{}, eb), nb))

def exec.none(+nr: Ck.Rule, +hp: Nat, nf: Nat, c: Nt.Ins, +r: Cd.Out, +ev: Own.Env, +cl: Own.Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: Own.St, +mc: Own.Mch, +pc: U32, +kc: U32, +d: Nat,
  +kn: {Kins(Own.Env.fs(ev)) == True{} : Bool}, +eo: EnvOk(nr, ev, cl, Own.Mch.m(mc), d), +co: Own.CodeOk(ev, c, r, vs, Own.Mch.m(mc), pc, kc, d),
  +hsi: Own.SI(ev, cl, bank, vs, st, Own.Mch.m(mc)), at: Own.AtF(ev, cl, bank, mc, pc), cn: {Clean(c) == True{} : Bool}) ->
  ExecOut(nr, InsBound(hp, nf, c, Own.Env.fs(ev)), nf, ev, cl, c, vs, st, mc):
  match nf c co cn:
    case +nf0 Nt.Ins.let{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      exec.let.of(nr, hp, ExpRun(nr, e, vs, st), nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hve, hvs_top, htop0, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), Own.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1, cn0))
    case +nf0 Nt.Ins.if{+o, +x, +y, +h_ins, +m_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} +cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), h_ins, t, fs, Own.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), m_ins, t, fs, Own.Env.ds(ev), d), hvi0)
      +hvm = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), h_ins, t, fs, Own.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), m_ins, t, fs, Own.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), h_ins, t, fs, Own.Env.ds(ev), d), v1)
      +hvh = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), h_ins, t, fs, Own.Env.ds(ev), d), v1)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v2)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v2)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v3)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v3)
      exec.if.of(nr, hp, ExpRun(nr, x, vs, st), ExpRun(nr, y, vs, st), nf0, o, x, y, h_ins, m_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, h_ins, Cd.Ins.code(m_ins, t, r), ev, cl, bank, vs, st2, Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), (hvh, (hvs_top, po)), hsi1, at1, K.and.l(Clean(h_ins), Clean(m_ins), cn0)),
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, m_ins, r, ev, cl, bank, vs, st2, Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), (hvm, (hvs_top, po)), hsi1, at1, K.and.r(Clean(h_ins), Clean(m_ins), cn0)))
    case +nf0 Nt.Ins.cell{+ct, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.all_valid(es, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      exec.cell.of(nr, hp, ExpsRun(nr, es, vs, st), nf0, ct, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), Own.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1, cn0))
    case +nf0 Nt.Ins.store{+a, +i, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, t, fs, Own.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, t, fs, Own.Env.ds(ev), d), hvi0)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      exec.store.of(nr, hp, ExpRun(nr, a, vs, st), nf0, a, i, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hva, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, vs, st2, Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1, cn0))
    case +nf0 Nt.Ins.set{+i, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Reg.is_set(i) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, t, fs, Own.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Reg.is_set(i) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, t, fs, Own.Env.ds(ev), d), hvi0)
      +hi8 = K.and.l(Va.Reg.is_set(i), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Reg.is_set(i), Va.Exp.is_valid(e, t), v1)
      exec.set.of(nr, hp, ExpRun(nr, e, vs, st), nf0, i, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, hi8, eo, hvs_top, htop0, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, vs, st2, Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1, cn0))
    case +nf0 Nt.Ins.put{+a, +x, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, t, fs, Own.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, t, fs, Own.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(e, t), v1)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(x, t), v2)
      +hvx = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(x, t), v2)
      exec.put.of(nr, hp, nf0, a, x, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        Own.wd.place.split(ExpRun(nr, a, vs, st), ExpRun(nr, x, vs, st)), eo, hvs_top, htop0, hva, hvx, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, vs, st2, Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1, cn0))
    case +nf0 Nt.Ins.grow{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hvq = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(Own.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(Own.Env.n(ev)), e), hvq)
      +hvd = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(Own.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      exec.grow.of(nr, hp, False{}, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, K.and.r(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(Own.Env.n(ev)), e), hvq), hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), Own.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1, cn0))
    case +nf0 Nt.Ins.flat_get{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      exec.flat_get.of(nr, hp, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), Own.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1, cn0))
    case +nf0 Nt.Ins.flat_set{+a, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, t, fs, Own.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, t, fs, Own.Env.ds(ev), d), hvi0)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      exec.flat_set.of(nr, hp, ExpRun(nr, e, vs, st), nf0, a, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hva, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, vs, st2, Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1, cn0))
    case +nf0 Nt.Ins.flat_grow{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hvq = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(Own.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(Own.Env.n(ev)), e), hvq)
      +hvd = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(Own.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      exec.grow.of(nr, hp, True{}, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, K.and.r(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(Own.Env.n(ev)), e), hvq), hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.none(nr, hp, nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m1, d, s3, eo), Own.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1, cn0))
    case +nf0 Nt.Ins.ret{+e} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} _:
      exec.ret.of(nr, hp, ExpRun(nr, e, vs, st), nf0, e, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hvi0, hiw0, hsi, hb0, at)
    case +nf0 Nt.Ins.trap{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, hb0}}}} _:
      exec.trap(nr, hp, nf0, r, ev, cl, bank, vs, st, mc, pc, kc, d, eo, hsi, hb0, at)
    case 0n Nt.Ins.call{+u, +es, +d_ins} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}} _:
      out.more.at(nr, InsBound(hp, 0n, Nt.Ins.call{u, es, d_ins}, Own.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.call{u, es, d_ins}, vs, st, mc, 0n, Own.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.call{+u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} +cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Own.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Own.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Own.Env.n(ev)), d_ins, 1n+t, fs, Own.Env.ds(ev), d), hvi0)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Own.Env.ds(ev), d), v1)
      +hcv = K.and.r(Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Own.Env.ds(ev), d), v1)
      +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), d), hcv)
      exec.call.of(nr, hp, ExpsRun(nr, es, vs, st), p, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hd_lt, hiw0, hsi, hb0, at,
        +ws_args => +body_f => +at_f => +pc_c => +k1 => +m1 => +kc_f => +f0 => +ar0 => +hf => eo1 => co1 => hsi_1 => at_1 =>
          exec.sub(nr, hp, p, ev, Nt.Fn.rt{u}, Own.Cal.push(cl, pc_c, bank, vs), False{}, body_f, ws_args, st, Mch.step0(nr, mc, ev, k1, m1), Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), eo1, hsi_1,
            +eo2 => +hsi2 => exec.none(nr, hp, p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, Own.Env.at(ev, Nt.Fn.rt{u}), Own.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st, Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, Own.Env.ds(ev)), kn, eo2, co1, hsi2, at_1, kin.body(u, Own.Env.fs(ev), f0, ar0, body_f, K.and.l(Kin(u), Clean(d_ins), cn0), kn, hf))),
        mark.none(nr, hp, p, ev, cl, bank, vs, st, mc, u, kin.no(u, K.and.l(Kin(u), Clean(d_ins), cn0))),
        +w_out => +st2 => +k1 => +k2 => +m2 => +pc_c => +kc_a => +gs2 => +s3 => pc0 => hsi2 => at2 =>
          exec.none(nr, hp, 1n+p, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, Mch.step(nr, Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4), kc_a, d, kn, eo.same3(nr, ev, cl, Own.Mch.m(mc), m2, d, s3, eo), Own.code_ok.snoc(ev, d_ins, r, vs, w_out, m2, U32.add(pc_c, 4), kc_a, d, hvd, pc0), hsi2, at2, K.and.r(Kin(u), Clean(d_ins), cn0)))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} _ cn0:
      K.ff(ExecOut(nr, InsBound(hp, 0n, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 0n, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc), cn0)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} _ cn0:
      K.ff(ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc), cn0)
    case 0n Nt.Ins.jump{+f, +es} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}} _:
      out.more.at(nr, InsBound(hp, 0n, Nt.Ins.jump{f, es}, Own.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.jump{f, es}, vs, st, mc, 0n, Own.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.jump{+f, +es} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}} +cn0:
      +fs = Own.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, Own.Env.ds(ev)), d), hvi0)
      +hd_le = K.and.r(Va.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, Own.Env.ds(ev)), d), hvi0)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), v1)
      exec.jump.of(nr, hp, ExpsRun(nr, es, vs, st), p, f, es, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hd_le, hiw0, hsi, hb0, at,
        +ws_args => +g => +body_f => +at_f => +k1 => +m1 => +kc_f => w => +f0 => +ar0 => +hf => _ => eo1 => co1 => hsi_1 => at_1 =>
          exec.sub(nr, hp, p, ev, g, cl, Bool.not(bank), body_f, ws_args, st, Mch.step0(nr, mc, ev, k1, m1), Nt.Fn.depth(g, Own.Env.ds(ev)), eo1, hsi_1,
            +eo2 => +hsi2 => exec.none(nr, hp, p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, Own.Env.at(ev, g), cl, Bool.not(bank), ws_args, st, Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(g, Own.Env.ds(ev)), kn, eo2, co1, hsi2, at_1, kin.to(g, Own.Env.fs(ev), f0, ar0, body_f, (%Equal.sym(Nt.Fn, g, f, w) : {Kin.fn(_) == True{} : Bool}; cn0), kn, hf))))
    case 0n Nt.Ins.goto{+e, +es} _ cn0:
      K.ff(ExecOut(nr, InsBound(hp, 0n, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 0n, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc), cn0)
    case 1n+(+p) Nt.Ins.goto{+e, +es} _ cn0:
      K.ff(ExecOut(nr, InsBound(hp, 1n+p, Nt.Ins.goto{e, es}, Own.Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc), cn0)
