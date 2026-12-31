# roles: a whole step of a main
# =============================
#
# From the bytes of the row to the pulse: the row (main_row.bend), the chain of the stretches (main_chain.bend), the numbers (main_paid.bend) and the pulse
# (main_pulse.bend). en: the steps up to Rt.run, b: those of a stretch.

import Base
import ../../target.bend as T
import ../../outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/Model/impl.bend as F
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../main.bend as Ma
import ./says_row.bend as Sr
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./steps.bend as Sp
import ./role_fine.bend as Rl
import ./goes_map.bend as Gm
import ./tail_run.bend as Tr
import ./main_row_spec.bend as Ms
import ./main_row.bend as Mw
import ./main_end_spec.bend as Me
import ./main_far.bend as Fa
import ./main_paid.bend as Pd
import ./main_pulse.bend as Pu
import ./main_chain.bend as Ch

# The bytes of a row
# ------------------

def names.le(ns: List<&2, U32>, +tail: T.Bytes()) -> Gc.Le(By.len(tail), By.len(Ro.Names.put(ns, tail))):
  match ns:
    case Nil{}: K.le.refl(By.len(tail))
    case Con{+n, +rest}: K.le.trans(By.len(tail), By.len(Ro.Names.put(rest, tail)), By.len(Ro.Names.put(Con{n, rest}, tail)), names.le(rest, tail), Sr.put.le(U32.to_nat(n), Ro.Names.put(rest, tail)))

def list.le(+ns: List<&2, U32>, +tail: T.Bytes()) -> Gc.Le(By.len(tail), By.len(Ro.Names.list(ns, tail))):
  K.le.trans(By.len(tail), By.len(Ro.Names.put(ns, tail)), By.len(Ro.Names.list(ns, tail)), names.le(ns, tail), Sr.put.le(List.length(&2, U32, ns), Ro.Names.put(ns, tail)))

def app.le(+bs: T.Bytes(), +tail: T.Bytes()) -> Gc.Le(By.len(tail), By.len(List.append(&2, Word(8n), bs, tail))):
  %Equal.sym(Nat, By.len(List.append(&2, Word(8n), bs, tail)), Nat.add(By.len(bs), By.len(tail)), K.len.app(Word(8n), bs, tail)) : Gc.Le(By.len(tail), _)
  L.le.up(By.len(bs), By.len(tail))

def bytes.le(+bs: T.Bytes(), +tail: T.Bytes()) -> Gc.Le(By.len(tail), By.len(Ro.Bytes.put(bs, tail))):
  K.le.trans(By.len(tail), By.len(List.append(&2, Word(8n), bs, tail)), By.len(Ro.Bytes.put(bs, tail)), app.le(bs, tail), Sr.put.le(Ro.size(bs), List.append(&2, Word(8n), bs, tail)))

def slices.le(ss: List<&2, Ro.Slice<T.Bytes()>>, +tail: T.Bytes()) -> Gc.Le(By.len(tail), By.len(Ro.Slices.put(ss, tail))):
  match ss:
    case Nil{}: K.le.refl(By.len(tail))
    case Con{Ro.Slice{+cell, +kids, +body}, +rest}:
      +y = Ro.Slices.put(rest, tail)
      +z = Ro.Bytes.put(body, y)
      K.le.trans(By.len(tail), By.len(y), By.len(Ro.Name.put(cell, Ro.Names.list(kids, z))), slices.le(rest, tail), K.le.trans(By.len(y), By.len(z), By.len(Ro.Name.put(cell, Ro.Names.list(kids, z))), bytes.le(body, y),
        K.le.trans(By.len(z), By.len(Ro.Names.list(kids, z)), By.len(Ro.Name.put(cell, Ro.Names.list(kids, z))), list.le(kids, z), Sr.put.le(U32.to_nat(cell), Ro.Names.list(kids, z)))))

def handle.le(h: Ro.Handle<T.Bytes()>, +tail: T.Bytes()) -> Gc.Le(By.len(tail), By.len(Ro.Handle.put(h, tail))):
  match h:
    case Ro.Handle{+root, +ss}:
      +y = Ro.Slices.put(ss, tail)
      +n = List.length(&2, Ro.Slice<T.Bytes()>, ss)
      K.le.trans(By.len(tail), By.len(y), By.len(Ro.Handle.put(Ro.Handle{root, ss}, tail)), slices.le(ss, tail), K.le.trans(By.len(y), By.len(F.Field.put(n, y)), By.len(Ro.Handle.put(Ro.Handle{root, ss}, tail)), Sr.put.le(n, y), Sr.put.le(U32.to_nat(root), F.Field.put(n, y))))

def tag.lt(+n: Nat, +y: T.Bytes(), +tail: T.Bytes(), +h: Gc.Le(By.len(tail), By.len(y))) -> Gc.Le(1n+By.len(tail), By.len(F.Field.put(n, y))):
  K.le.trans(1n+By.len(tail), 1n+By.len(y), By.len(F.Field.put(n, y)), h, Sr.put.some(n, y))

def held.le(+t: U32, +h: Ro.Handle<T.Bytes()>, +tail: T.Bytes()) -> Gc.Le(By.len(tail), By.len(Ro.Name.put(t, Ro.Handle.put(h, tail)))):
  K.le.trans(By.len(tail), By.len(Ro.Handle.put(h, tail)), By.len(Ro.Name.put(t, Ro.Handle.put(h, tail))), handle.le(h, tail), Sr.put.le(U32.to_nat(t), Ro.Handle.put(h, tail)))

def say.lt(s: Ro.Say<T.Bytes()>, +tail: T.Bytes()) -> Gc.Le(1n+By.len(tail), By.len(Ro.Say.put(s, tail))):
  match s:
    case Ro.Say.begin{+i}: tag.lt(1n, Ro.Bytes.put(i, tail), tail, bytes.le(i, tail))
    case Ro.Say.response{+i}: tag.lt(2n, Ro.Bytes.put(i, tail), tail, bytes.le(i, tail))
    case Ro.Say.submit{+t, +h}: tag.lt(3n, Ro.Name.put(t, Ro.Handle.put(h, tail)), tail, held.le(t, h, tail))
    case Ro.Say.cancel{+t}: tag.lt(4n, Ro.Name.put(t, tail), tail, Sr.put.le(U32.to_nat(t), tail))
    case Ro.Say.local{+t}: tag.lt(6n, Ro.Name.put(t, tail), tail, Sr.put.le(U32.to_nat(t), tail))
    case Ro.Say.value{+t, +h}: tag.lt(7n, Ro.Name.put(t, Ro.Handle.put(h, tail)), tail, held.le(t, h, tail))
    case Ro.Say.evict{+ns}: tag.lt(9n, Ro.Names.list(ns, tail), tail, list.le(ns, tail))
    case Ro.Say.welcome{+y}: Sr.put.some(Bool.pick(Nat, y, 11n, 12n), tail)

def Count(ss: List<&2, Ro.Say<T.Bytes()>>) -> Nat:
  List.length(&2, Ro.Say<T.Bytes()>, ss)

# FACT: a row has more bytes than commands
def says.lt(ss: List<&2, Ro.Say<T.Bytes()>>) -> Gc.Le(1n+Count(ss), By.len(Ro.Says.bytes(ss))):
  match ss:
    case Nil{}: Sr.put.some(0n, Nil{})
    case Con{+s, +rest}: K.le.trans(2n+Count(rest), 1n+By.len(Ro.Says.bytes(rest)), By.len(Ro.Say.put(s, Ro.Says.bytes(rest))), says.lt(rest), say.lt(s, Ro.Says.bytes(rest)))

# The steps before the chain
# --------------------------

def Row(~en: Sa.Role -> Nat -> Nat) -> Sa.Role -> Nat -> Nat:
  +r => +long => Nat.add(en(r)(long), Ms.Row.steps(long, Ms.Role.slots(r)))

# k: the commands, f: the steps that they leave
def row.fuel(+e: Nat, +long: Nat, +c: Nat, +k: Nat, +n: Nat, +f: Nat, +eq: {n == Nat.add(2n+k, f) : Nat}, +le: Gc.Le(1n+k, long)) -> Gc.Le(n, Nat.add(Nat.add(e, Ms.Row.steps(long, c)), f)):
  %Equal.sym(Nat, n, Nat.add(2n+k, f), eq) : Gc.Le(_, Nat.add(Nat.add(e, Ms.Row.steps(long, c)), f))
  +m = {Nat.mul(16n, long) : Nat}
  +up = {K.le.add(long, Nat.mul(15n, long)) : Gc.Le(long, m)}
  L.lin([e, m, c, k, f, long], L.P{L.P{L.C{2n}, L.V{3n}}, L.V{4n}}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.C{64n}, L.V{2n}}}}, L.V{4n}}, [L.F{L.P{L.C{1n}, L.V{3n}}, L.V{5n}}, L.F{L.V{5n}, L.V{1n}}], (le, (up, Unit{})), {==})

# Parts of Main.is_of
# -------------------

def of.good(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run)) -> Sp.Run.good(~limits, run):
  match run of:
    case Ro.Run{+q, +p, +i, +us} Tuple{Tuple{+good, _}, _}: good

def of.built(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run)) -> Ms.Main.built(Sp.Main.made(~memory, Sp.Run.prog(run)), names, r):
  match run of:
    case Ro.Run{+q, +p, +i, +us} Tuple{_, Tuple{_, Tuple{_, Tuple{+built, _}}}}: built

def role.max(~memory: Rt.Layout, ~limits: Cfg.Limits, q: Fs.Prog, +src: Rup.Source, +max: Nat) -> {Me.Role.max(Rl.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)) == max : Nat}:
  match q:
    case Fs.Prog{+st, +ps}: {==}

def of.max(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run)) -> {max == Me.Role.max(r) : Nat}:
  match run of:
    case Ro.Run{+q, +p, +i, +us} Tuple{_, Tuple{+er, _}}:
      %Equal.sym(Sa.Role, r, Rl.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), er) : {max == Me.Role.max(_) : Nat}
      Equal.sym(Nat, Me.Role.max(Rl.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)), max, role.max(~memory, ~limits, q, src, max))

# How the step ends
# -----------------

# what the row comes to, in the words of Act.law
def Rowed(+w: Ms.Built, +r: Sa.Role, +run: Ro.Run, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +ss: List<&2, Ro.Say<T.Bytes()>>, +h: Ss.Here, +n: Nat, +e: Nt.Res) -> Type:
  Either<Sigma<Nt.State, t => {e == Nt.Res.ret{Nt.Status.none(), t} : Nt.Res}>, Sigma<List<&2, Sa.Row>, qs => Sigma<Ss.Here, k => Sigma<Nat, f => {n == Nat.add(2n+Count(ss), f) : Nat} & {e == Sp.Role.call(r, z => Ma.Code.act(z), f, Nil{}, k) : Nt.Res} &
    Ms.Main.acts(w, r, run, u, p, s, qs, Ms.Says.input(ss), h, k) & Th.Mines.right(run, Sa.Rows.mines(qs))>>>>

def rowed(+w: Ms.Built, r: Sa.Role, +run: Ro.Run, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +ss: List<&2, Ro.Say<T.Bytes()>>, +h: Ss.Here, +n: Nat, +e: Nt.Res, g: Ms.Row.goes(w, r, run, u, p, s, rs, ss, h, n, e)) -> Rowed(w, r, run, u, p, s, ss, h, n, e):
  match r g:
    case Sa.Role{+x, +gs, +b, +sl, +cs, +q} Inl{z}: Inl{z}
    case Sa.Role{+x, +gs, +b, +sl, +cs, +q} Inr{Tuple{+qs, Tuple{+k, Tuple{+f, Tuple{+en, Tuple{+ee, Tuple{_, Tuple{+acts, mr}}}}}}}}: Inr{(qs, (k, (f, (en, (ee, (acts, mr))))))}

def ends.fate(~b: Sa.Role -> Nat, ~en: Sa.Role -> Nat -> Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +u: Ro.Talk, +y: Maybe<&2, Nat>, +due: Ro.Due, +long: Nat, +a: Sp.Far, +n: Nat, +m: Nat, +e: Nt.Res, wrong: Sp.Run.wrong(run) -> Empty, +enough: Pd.Enough(~Row(~en), ~b, y, due, r, run, long, n), +fuel: Gc.Le(n, Nat.add(Nat.add(en(r)(long), Ms.Row.steps(long, Ms.Role.slots(r))), m)),
  z: Ch.Ends(names, r, run, u, Me.Role.max(r), y, b(r), a, m, e)) -> Pu.Fate(names, r, run, u, a, due, e):
  match z:
    case Inl{Inl{+w}}: Empty.absurd(Pu.Fate(names, r, run, u, a, due, e), wrong(w))
    case Inl{Inr{Tuple{+em, +sh}}}: Inl{(em, Pd.short.not(~Row(~en), ~b, y, due, r, run, long, a, n, m, enough, fuel, sh))}
    case Inr{h}: Inr{h}

# LEMMA: from what the row comes to
def row.fate(~memory: Rt.Layout, ~limits: Cfg.Limits, ~b: Sa.Role -> Nat, ~en: Sa.Role -> Nat -> Nat, act: Sp.Act.law(~memory, ~limits, ~b), laws: (@+m: Nat -> Ch.Many(~memory, ~limits, ~b, m)), safe: Sp.Safe.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +ss: List<&2, Ro.Say<T.Bytes()>>, +h: Ss.Here, +due: Ro.Due, +y: Maybe<&2, Nat>, +kn: Fa.Known(y, run), +n: Nat, +enough: Pd.Enough(~Row(~en), ~b, y, due, r, run, Ro.size(Ro.Says.bytes(ss)), n), +e: Nt.Res, g: Rowed(Sp.Main.made(~memory, Sp.Run.prog(run)), r, run, u, p, s, ss, h, n, e)) -> Pu.Fate(names, r, run, u, Sp.Rests.far(p, s), due, e):
  match g:
    case Inl{Tuple{+z, +em}}: Inr{Inl{Inr{Inl{(z, em)}}}}
    case Inr{Tuple{+qs, Tuple{+k, Tuple{+f, Tuple{+eq, Tuple{+ee, Tuple{+acts, mr}}}}}}}:
      %Equal.sym(Nt.Res, e, Sp.Role.call(r, z => Ma.Code.act(z), f, Nil{}, k), ee) : Pu.Fate(names, r, run, u, Sp.Rests.far(p, s), due, _)
      ends.fate(~b, ~en, names, r, run, u, y, due, Ro.size(Ro.Says.bytes(ss)), Sp.Rests.far(p, s), n, f, Sp.Role.call(r, z => Ma.Code.act(z), f, Nil{}, k), w => safe(run)(of.good(~memory, ~limits, src, max, names, r, run, of))(w), enough,
        row.fuel(en(r)(Ro.size(Ro.Says.bytes(ss))), Ro.size(Ro.Says.bytes(ss)), Ms.Role.slots(r), Count(ss), n, f, eq, says.lt(ss)),
        (%of.max(~memory, ~limits, src, max, names, r, run, of) : Ch.Ends(names, r, run, u, _, y, b(r), Sp.Rests.far(p, s), f, Sp.Role.call(r, z => Ma.Code.act(z), f, Nil{}, k));
          Ch.after.row(~memory, ~limits, ~b, act, f, laws(f), src, max, names, r, run, of, u, y, kn, p, s, qs, Ms.Says.input(ss), h, k, acts, mr)))

# two names of one def
def funs.same(r: Sa.Role) -> {Ms.Role.funs(r) == Me.Role.funs(r) : List<&2, Nt.Fun>}:
  match r:
    case Sa.Role{_, _, _, _, _, _}: {==}

# LEMMA: from Rt.run, with steps for the row
def run.big(~memory: Rt.Layout, ~limits: Cfg.Limits, ~b: Sa.Role -> Nat, ~en: Sa.Role -> Nat -> Nat, act: Sp.Act.law(~memory, ~limits, ~b), laws: (@+m: Nat -> Ch.Many(~memory, ~limits, ~b, m)), safe: Sp.Safe.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +h: Ss.Here, +a: Nat, +steps: Ms.Main.steps(r, run, t, p, s, rs, h), mr: Th.Mines.right(run, Sa.Rows.mines(rs)), +hear: {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cl), +there: Ms.Row.there(Ms.Role.y(r), ss, a, h),
  +due: Ro.Due, +y: Maybe<&2, Nat>, +kn: Fa.Known(y, run), +n: Nat, +enough: Pd.Enough(~Row(~en), ~b, y, due, r, run, Ro.size(Ro.Says.bytes(ss)), n), +le: Gc.Le(Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r)), n)) -> Pu.Fate(names, r, run, u, Sp.Rests.far(p, s), due, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r))):
  row.fate(~memory, ~limits, ~b, ~en, act, laws, safe, src, max, names, r, run, of, u, p, s, ss, h, due, y, kn, n, enough, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r)),
    rowed(Sp.Main.made(~memory, Sp.Run.prog(run)), r, run, u, p, s, rs, ss, h, n, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r)), (%funs.same(r) : Ms.Row.goes(Sp.Main.made(~memory, Sp.Run.prog(run)), r, run, u, p, s, rs, ss, h, n, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), _)); Mw.is_right()(Sp.Main.made(~memory, Sp.Run.prog(run)))(names)(r)(of.built(~memory, ~limits, src, max, names, r, run, of))(run)(t)(p)(s)(rs)(h)(steps)(mr)(ss)(u)(cl)(hear)(hold)(a)(there)(n)(le))))

# fewer steps than the row can take: the step is not due, and it had too few or ends as with more
def run.few(~memory: Rt.Layout, ~limits: Cfg.Limits, ~b: Sa.Role -> Nat, ~en: Sa.Role -> Nat -> Nat, act: Sp.Act.law(~memory, ~limits, ~b), laws: (@+m: Nat -> Ch.Many(~memory, ~limits, ~b, m)), safe: Sp.Safe.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +h: Ss.Here, +a: Nat, +steps: Ms.Main.steps(r, run, t, p, s, rs, h), mr: Th.Mines.right(run, Sa.Rows.mines(rs)), +hear: {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cl), +there: Ms.Row.there(Ms.Role.y(r), ss, a, h),
  +due: Ro.Due, +n: Nat, +no: {Ro.Due.is_due(due) == False{} : Bool}, m: Gc.Alt({Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r)) == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(Nat.add(Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r)), n), Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r)) == Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res})) -> Pu.Fate(names, r, run, u, Sp.Rests.far(p, s), due, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r))):
  match m:
    case Inl{+em}: Inl{(em, no)}
    case Inr{+same}:
      %same : Pu.Fate(names, r, run, u, Sp.Rests.far(p, s), due, _)
      run.big(~memory, ~limits, ~b, ~en, act, laws, safe, src, max, names, r, run, of, t, u, p, s, rs, ss, cl, h, a, steps, mr, hear, hold, there, due, None{}, Unit{}, Nat.add(Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r)), n), no, K.le.add(Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r)), n))

def run.any(~memory: Rt.Layout, ~limits: Cfg.Limits, ~b: Sa.Role -> Nat, ~en: Sa.Role -> Nat -> Nat, act: Sp.Act.law(~memory, ~limits, ~b), laws: (@+m: Nat -> Ch.Many(~memory, ~limits, ~b, m)), safe: Sp.Safe.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +h: Ss.Here, +a: Nat, +steps: Ms.Main.steps(r, run, t, p, s, rs, h), mr: Th.Mines.right(run, Sa.Rows.mines(rs)), +hear: {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cl), +there: Ms.Row.there(Ms.Role.y(r), ss, a, h),
  +due: Ro.Due, +y: Maybe<&2, Nat>, +kn: Fa.Known(y, run), +n: Nat, +enough: Pd.Enough(~Row(~en), ~b, y, due, r, run, Ro.size(Ro.Says.bytes(ss)), n), d: Bool, +e: {Nat.is_lt(n, Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r))) == d : Bool}) -> Pu.Fate(names, r, run, u, Sp.Rests.far(p, s), due, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r))):
  match d e:
    case True{} +lt:
      run.few(~memory, ~limits, ~b, ~en, act, laws, safe, src, max, names, r, run, of, t, u, p, s, rs, ss, cl, h, a, steps, mr, hear, hold, there, due, n,
        Pd.row.not(~Row(~en), ~b, y, due, r, run, Ro.size(Ro.Says.bytes(ss)), n, enough, K.lt.le.lt(n, Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r)), Nat.add(en(r)(Ro.size(Ro.Says.bytes(ss))), Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r))), lt, L.le.up(en(r)(Ro.size(Ro.Says.bytes(ss))), Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r))))),
        Tr.fn.more(n, Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r)), Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r)))
    case False{} +no: run.big(~memory, ~limits, ~b, ~en, act, laws, safe, src, max, names, r, run, of, t, u, p, s, rs, ss, cl, h, a, steps, mr, hear, hold, there, due, y, kn, n, enough, K.lt.not(n, Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r)), no))

# The step
# --------

def Prog(~memory: Rt.Layout, +src: Rup.Source) -> Nt.Program:
  Rup.Source.program(~memory, src)

# LEMMA: from what the host does first
def enters(~memory: Rt.Layout, ~limits: Cfg.Limits, ~b: Sa.Role -> Nat, ~en: Sa.Role -> Nat -> Nat, act: Sp.Act.law(~memory, ~limits, ~b), laws: (@+m: Nat -> Ch.Many(~memory, ~limits, ~b, m)), safe: Sp.Safe.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State, +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, mr: Th.Mines.right(run, Sa.Rows.mines(rs)), +hear: {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cl),
  +due: Ro.Due, +y: Maybe<&2, Nat>, +kn: Fa.Known(y, run), +n: Nat, +enough: Pd.Enough(~Row(~en), ~b, y, due, r, run, Ro.size(Ro.Says.bytes(ss)), n), +fits: Pd.Fits(due, Pu.Most(Me.Role.max(r))), +w: Nt.Turn, g: Sp.Enters(Me.Role.funs(r), Ms.Role.y(r), ss, z => Ms.Main.steps(r, run, t, p, s, rs, z), en(r)(Ro.size(Ro.Says.bytes(ss))), n, w)) ->
  Pu.Right(~memory, names, r, run, u, Sp.Rests.far(p, s), due, Prog(~memory, src), st, w):
  match g:
    case Inl{+em}:
      %Equal.sym(Nt.Turn, w, Nt.Turn.memory{}, em) : Pu.Right(~memory, names, r, run, u, Sp.Rests.far(p, s), due, Prog(~memory, src), st, _)
      Gm.end.up(Oc.Outcome.out_of_memory{}, run, True{}, Ro.Due.is_due(due), u, {==})
    case Inr{Inl{Tuple{+em, +lt}}}:
      %Equal.sym(Nt.Turn, w, Nt.Turn.more{}, em) : Pu.Right(~memory, names, r, run, u, Sp.Rests.far(p, s), due, Prog(~memory, src), st, _)
      Gm.end.short(run, True{}, Ro.Due.is_due(due), u, Pd.row.not(~Row(~en), ~b, y, due, r, run, Ro.size(Ro.Says.bytes(ss)), n, enough, K.lt.le.lt(n, en(r)(Ro.size(Ro.Says.bytes(ss))), Nat.add(en(r)(Ro.size(Ro.Says.bytes(ss))), Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r))), lt, K.le.add(en(r)(Ro.size(Ro.Says.bytes(ss))), Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r))))))
    case Inr{Inr{Tuple{+h, Tuple{+a, Tuple{Tuple{+steps, +there}, +ew}}}}}:
      %Equal.sym(Nt.Turn, w, Ri.Status(Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r))), ew) : Pu.Right(~memory, names, r, run, u, Sp.Rests.far(p, s), due, Prog(~memory, src), st, _)
      Pu.pulse(~memory, names, r, run, u, Sp.Rests.far(p, s), due, Prog(~memory, src), st, fits, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Me.Role.funs(r)), run.any(~memory, ~limits, ~b, ~en, act, laws, safe, src, max, names, r, run, of, t, u, p, s, rs, ss, cl, h, a, steps, mr, hear, hold, there, due, y, kn, n, enough, Nat.is_lt(n, Ms.Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r))), {==}))

# FACT: A STEP OF A MAIN IS RIGHT. y: the steps of Flow that are enough for each turn, when they are known
def step(~memory: Rt.Layout, ~limits: Cfg.Limits, ~b: Sa.Role -> Nat, ~en: Sa.Role -> Nat -> Nat, enter: Sp.Main.enter.law(~memory, ~limits, ~en), act: Sp.Act.law(~memory, ~limits, ~b), laws: (@+m: Nat -> Ch.Many(~memory, ~limits, ~b, m)), safe: Sp.Safe.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State, before: Sp.Main.before(~memory, r, run, t, p, s, rs, st), mr: Th.Mines.right(run, Sa.Rows.mines(rs)), +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cl),
  +due: Ro.Due, +y: Maybe<&2, Nat>, +kn: Fa.Known(y, run), +n: Nat, +enough: Pd.Enough(~Row(~en), ~b, y, due, r, run, Ro.size(Ro.Says.bytes(ss)), n), +fits: Pd.Fits(due, Pu.Most(Me.Role.max(r)))) ->
  Pu.Right(~memory, names, r, run, u, Sp.Rests.far(p, s), due, Prog(~memory, src), st, Nt.Program.turn(n, Prog(~memory, src), Ro.Says.bytes(ss), st)):
  enters(~memory, ~limits, ~b, ~en, act, laws, safe, src, max, names, r, run, of, t, u, p, s, rs, st, ss, cl, mr, hear, hold, due, y, kn, n, enough, fits, Nt.Program.turn(n, Prog(~memory, src), Ro.Says.bytes(ss), st), enter(src, max, names, r, run, of, t, p, s, rs, st, before, ss, n))

# written out: the solver takes no template that nothing uses. Here with one step for each stretch
def Wasm.step(enter: Sp.Main.enter.law(~Tune.layout(), ~Tune.limits(), ~Sp.Two), act: Sp.Act.law(~Tune.layout(), ~Tune.limits(), ~Sp.One), laws: (@+m: Nat -> Ch.Many(~Tune.layout(), ~Tune.limits(), ~Sp.One, m)), safe: Sp.Safe.law(~Tune.limits()), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State, before: Sp.Main.before(~Tune.layout(), r, run, t, p, s, rs, st), mr: Th.Mines.right(run, Sa.Rows.mines(rs)), +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cl),
  +due: Ro.Due, +y: Maybe<&2, Nat>, +kn: Fa.Known(y, run), +n: Nat, +enough: Pd.Enough(~Row(~Sp.Two), ~Sp.One, y, due, r, run, Ro.size(Ro.Says.bytes(ss)), n), +fits: Pd.Fits(due, Pu.Most(Me.Role.max(r)))) ->
  Pu.Right(~Tune.layout(), names, r, run, u, Sp.Rests.far(p, s), due, Prog(~Tune.layout(), src), st, Nt.Program.turn(n, Prog(~Tune.layout(), src), Ro.Says.bytes(ss), st)):
  step(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, enter, act, laws, safe, src, max, names, r, run, of, t, u, p, s, rs, st, before, mr, ss, cl, hear, hold, due, y, kn, n, enough, fits)
