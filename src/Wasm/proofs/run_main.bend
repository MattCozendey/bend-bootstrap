import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../impl.bend as Wa
import ../i32/impl.bend as Old
import ../spec.bend as WS
import ./run_rel.bend as R
import ./run_lists.bend as Ls
import ./run_bytes.bend as By
import ./run_step.bend as St
import ./run_call.bend as Cl
import ./run_host.bend as H
import ./run_invoke.bend as Iv
import ./run_names.bend as Nm

# Run: the host
# =============
#
# The host's run (impl.bend: Wasm.run.instance) of an instance in the
# subset gives what the old one gives (Wasm/i32/impl.bend), as WS.Sim.outcome maps it.

# Facts
# -----

def len32.if.old(full: Bool, +xs: List<&2, Word(8n)>, +n: U32,
  ih: {Wa.Wasm.length32.go(xs, U32.inc(n)) == Old.Wasm.length32.go(xs, U32.inc(n)) : Maybe<&2, U32>}) ->
  {Wa.Wasm.length32.if(full, u => Wa.Wasm.length32.go(xs, U32.inc(n))) == Old.Wasm.length32.if(full, u => Old.Wasm.length32.go(xs, U32.inc(n))) : Maybe<&2, U32>}:
  match full:
    case True{}:
      {==}
    case False{}:
      ih

def len32.go.old(xs: List<&2, Word(8n)>, +n: U32) -> {Wa.Wasm.length32.go(xs, n) == Old.Wasm.length32.go(xs, n) : Maybe<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      len32.if.old(U32.is_eq(n, 4294967295), rest, n, len32.go.old(rest, U32.inc(n)))

# the export of the name, a memory, is memory 0
def index.zero.if(
  +m: List<&2, Word(8n)>, +r: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>, z: Bool, +ez: {Sd.Name.is_eq(m, name) == z : Bool},
  x: Sx.Wasm.Externidx, hx: H.ok.export(Sx.Wasm.Export{m, x}),
  h: {Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export.if(z, x, u => Wa.Wasm.export(r, name)))) == True{} : Bool},
  ih: @hr: {Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export(r, name))) == True{} : Bool} ->
    {Wa.Wasm.host.memory(Wa.Wasm.export(r, name)) == Some{0} : Maybe<&2, U32>}
) -> {Wa.Wasm.host.memory(Wa.Wasm.export.if(Sd.Name.is_eq(m, name), x, u => Wa.Wasm.export(r, name))) == Some{0} : Maybe<&2, U32>}:
  match z:
    case True{}:
      match x:
        case Sx.Wasm.Externidx.memory{y}:
          %Equal.sym(Bool, Sd.Name.is_eq(m, name), True{}, ez) :
            {Wa.Wasm.host.memory(Wa.Wasm.export.if(_, Sx.Wasm.Externidx.memory{y}, u => Wa.Wasm.export(r, name))) == Some{0} : Maybe<&2, U32>}
          %hx : {Some{y} == Some{_} : Maybe<&2, U32>}
          {==}
        case Sx.Wasm.Externidx.func{y}:
          Ls.ft({Wa.Wasm.host.memory(Wa.Wasm.export.if(Sd.Name.is_eq(m, name), Sx.Wasm.Externidx.func{y}, u => Wa.Wasm.export(r, name))) == Some{0} : Maybe<&2, U32>}, h)
        case Sx.Wasm.Externidx.table{y}:
          match hx:
        case Sx.Wasm.Externidx.global{y}:
          match hx:
        case Sx.Wasm.Externidx.tag{y}:
          match hx:
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, name), False{}, ez) :
        {Wa.Wasm.host.memory(Wa.Wasm.export.if(_, x, u => Wa.Wasm.export(r, name))) == Some{0} : Maybe<&2, U32>}
      ih(h)

def index.zero(es: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>, hes: H.ok.exports(es),
  h: {Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export(es, name))) == True{} : Bool}) ->
  {Wa.Wasm.host.memory(Wa.Wasm.export(es, name)) == Some{0} : Maybe<&2, U32>}:
  match es:
    case Nil{}:
      Ls.ft({None{} == Some{0} : Maybe<&2, U32>}, h)
    case Con{e, +r}:
      match e:
        case Sx.Wasm.Export{+m, x}:
          (hx, hr) = hes
          index.zero.if(m, r, name, Sd.Name.is_eq(m, name), {==}, x, hx, h, h2 => index.zero(r, name, hr, h2))

# The output
# ----------

def out.if.sim(ok: Bool, +b: Mm.Wasm.Bytes, +a: U32, +n: U32) ->
  {Wa.Wasm.run.output.if(ok, b, a, n) == WS.Sim.outcome(Old.Wasm.run.output.if(ok, R.old.bytes(b), a, n)) : Wa.Wasm.Outcome}:
  match ok:
    case True{}:
      %By.read.bytes.old(U32.to_nat(n), b, a) :
        {Wa.Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(n), b, a)} == Wa.Wasm.Outcome.result{_} : Wa.Wasm.Outcome}
      {==}
    case False{}:
      {==}

def out.n.sim(+p: U32, +a: U32, r: Ex.Wasm.Peek<U32>) ->
  {Wa.Wasm.run.output.n(p, a, r) == WS.Sim.outcome(Old.Wasm.run.output.n(p, a, By.old.peek(U32, r))) : Wa.Wasm.Outcome}:
  match r:
    case Ex.Wasm.Peek{+n, +b}:
      %By.fits.old(p, a, n) :
        {Wa.Wasm.run.output.if(Ex.Wasm.fits(p, a, n), b, a, n) == WS.Sim.outcome(Old.Wasm.run.output.if(_, R.old.bytes(b), a, n)) : Wa.Wasm.Outcome}
      out.if.sim(Ex.Wasm.fits(p, a, n), b, a, n)

def out.a.sim(+p: U32, r: Ex.Wasm.Peek<U32>) ->
  {Wa.Wasm.run.output.a(p, r) == WS.Sim.outcome(Old.Wasm.run.output.a(p, By.old.peek(U32, r))) : Wa.Wasm.Outcome}:
  match r:
    case Ex.Wasm.Peek{+a, +b}:
      %By.read32.old(b, 4) :
        {Wa.Wasm.run.output.n(p, a, Ex.Wasm.read32(b, 4)) == WS.Sim.outcome(Old.Wasm.run.output.n(p, a, _)) : Wa.Wasm.Outcome}
      out.n.sim(p, a, Ex.Wasm.read32(b, 4))

def out.at.sim(ok: Bool, +p: U32, +b: Mm.Wasm.Bytes) ->
  {Wa.Wasm.run.output.at(ok, p, b) == WS.Sim.outcome(Old.Wasm.run.output.at(ok, p, R.old.bytes(b))) : Wa.Wasm.Outcome}:
  match ok:
    case True{}:
      %By.read32.old(b, 0) :
        {Wa.Wasm.run.output.a(p, Ex.Wasm.read32(b, 0)) == WS.Sim.outcome(Old.Wasm.run.output.a(p, _)) : Wa.Wasm.Outcome}
      out.a.sim(p, Ex.Wasm.read32(b, 0))
    case False{}:
      {==}

def output.one(+L: U32, +gs: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes) ->
  {Wa.Wasm.run.output(Some{Mm.Wasm.Mem{False{}, pages, None{}, bytes}}) ==
    WS.Sim.outcome(Old.Wasm.run.output(Old.Wasm.Memory{Ex.Wasm.u32(pages), L, gs, R.old.bytes(bytes)})) : Wa.Wasm.Outcome}:
  +p = Ex.Wasm.u32(pages)
  %By.fits.old(p, 0, 8) :
    {Wa.Wasm.run.output.at(Ex.Wasm.fits(p, 0, 8), p, bytes) == WS.Sim.outcome(Old.Wasm.run.output.at(_, p, R.old.bytes(bytes))) : Wa.Wasm.Outcome}
  out.at.sim(Ex.Wasm.fits(p, 0, 8), p, bytes)

# the output, of the memory that the module exports, memory 0
def output.sim(
  +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}, hs: R.ok.store(s)
) -> {Wa.Wasm.run.output(Wa.Wasm.run.mem(Wa.Wasm.Instance{fx, s, cs})) ==
    WS.Sim.outcome(Old.Wasm.run.output(R.old.mem(R.lim(fx), s))) : Wa.Wasm.Outcome}:
  %Equal.sym(Maybe<&2, U32>, Wa.Wasm.host.index(fx), Some{0}, hidx) :
    {Wa.Wasm.run.output(Maybe.bind(&2, U32, Mm.Wasm.Mem, _, x => Ex.Wasm.Store.mem(s, x))) ==
      WS.Sim.outcome(Old.Wasm.run.output(R.old.mem(R.lim(fx), s))) : Wa.Wasm.Outcome}
  St.by.one(s2 => {Wa.Wasm.run.output(Ex.Wasm.Store.mem(s2, 0)) == WS.Sim.outcome(Old.Wasm.run.output(R.old.mem(R.lim(fx), s2))) : Wa.Wasm.Outcome},
    s, hs, tb => gl => el => da => xs => gs => bi => pages => bytes => output.one(R.lim(fx), gs, pages, bytes))

def status.sim(
  z0: Bool, z1: Bool, z2: Bool, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}, hs: R.ok.store(s)
) -> {Wa.Wasm.run.status(z0, z1, z2, Wa.Wasm.run.mem(Wa.Wasm.Instance{fx, s, cs})) ==
    WS.Sim.outcome(Old.Wasm.run.status(z0, z1, z2, R.old.mem(R.lim(fx), s))) : Wa.Wasm.Outcome}:
  match z0:
    case True{}:
      output.sim(fx, s, cs, hidx, hs)
    case False{}:
      match z1:
        case True{}:
          {==}
        case False{}:
          match z2:
            case True{}:
              {==}
            case False{}:
              {==}

# The calls
# ---------

def ran.c(
  +fx: Ex.Wasm.Fixed, c: Wa.Wasm.Call, hc: Cl.ok.call(c), +hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}
) -> {Wa.Wasm.run.ran(Wa.Wasm.invoked(c, fx)) == WS.Sim.outcome(Old.Wasm.run.ran(Old.Wasm.invoked(Cl.old.call(R.lim(fx), c), Iv.old.fixed(fx)))) : Wa.Wasm.Outcome}:
  match c:
    case Wa.Wasm.Call.done{rs, +s, +cs, n}:
      match rs:
        case Nil{}:
          {==}
        case Con{v, rr}:
          match v:
            case Sx.Wasm.Value.i32{+u}:
              (hrs, hs) = hc
              status.sim(U32.is_eq(u, 0), U32.is_eq(u, 1), U32.is_eq(u, 2), fx, s, cs, hidx, hs)
            case Sx.Wasm.Value.i64{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.f32{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.f64{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.v128{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.null{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.func{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.exn{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.extern{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
    case Wa.Wasm.Call.trap{s, cs}:
      {==}
    case Wa.Wasm.Call.exception{s, cs}:
      match hc:
    case Wa.Wasm.Call.out_of_stack{_, _}:
      {==}
    case Wa.Wasm.Call.not_done{}:
      {==}

def ran.k(
  +fx: Ex.Wasm.Fixed, +hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}, +c: Wa.Wasm.Call, co: Old.Wasm.Call, h: Cl.sim.call(R.lim(fx), c, co)
) -> {Wa.Wasm.run.ran(Wa.Wasm.invoked(c, fx)) == WS.Sim.outcome(Old.Wasm.run.ran(Old.Wasm.invoked(co, Iv.old.fixed(fx)))) : Wa.Wasm.Outcome}:
  (e, hc) = h
  %e : {Wa.Wasm.run.ran(Wa.Wasm.invoked(c, fx)) == WS.Sim.outcome(Old.Wasm.run.ran(Old.Wasm.invoked(_, Iv.old.fixed(fx)))) : Wa.Wasm.Outcome}
  ran.c(fx, c, hc, hidx)

# run(a, n), on the memory with the input written
def written.one(
  ok: Bool, +f: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +n: U32, +i: List<&2, Word(8n)>, +cs: List<&2, Nat>,
  +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hfx: Iv.ok.fixed(fx), +hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}
) -> {Wa.Wasm.run.written32(ok, f, Wa.Wasm.Instance{fx, St.one(tb, gl, el, da, xs, gs, bi, pages, bytes), cs},
      Mm.Wasm.Mem{False{}, pages, None{}, Ex.Wasm.write.bytes(i, a, bytes)}, a, n) ==
    WS.Sim.outcome(Old.Wasm.run.written(ok, f, Old.Wasm.Instance{Iv.old.fixed(fx),
      Old.Wasm.Memory{Ex.Wasm.u32(pages), R.lim(fx), gs, Old.Wasm.write.bytes(i, a, R.old.bytes(bytes))}, cs}, a, n)) : Wa.Wasm.Outcome}:
  match ok:
    case True{}:
      +b2 = Ex.Wasm.write.bytes(i, a, bytes)
      +s2 = St.one(tb, gl, el, da, xs, gs, bi, pages, b2)
      +args: List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]
      %Equal.sym(Maybe<&2, U32>, Wa.Wasm.host.index(fx), Some{0}, hidx) :
        {Wa.Wasm.run.ran(Wa.Wasm.invoke(f, Wa.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(St.one(tb, gl, el, da, xs, gs, bi, pages, bytes),
            Maybe.default(&2, U32, _, 0), Mm.Wasm.Mem{False{}, pages, None{}, b2}), cs}, Wa.Wasm.name.run(), args)) ==
          WS.Sim.outcome(Old.Wasm.run.ran(Old.Wasm.invoke(f, Old.Wasm.Instance{Iv.old.fixed(fx),
            Old.Wasm.Memory{Ex.Wasm.u32(pages), R.lim(fx), gs, Old.Wasm.write.bytes(i, a, R.old.bytes(bytes))}, cs}, Old.Wasm.name.run(), [a, n]))) : Wa.Wasm.Outcome}
      %By.write.bytes.old(i, a, bytes) :
        {Wa.Wasm.run.ran(Wa.Wasm.invoke(f, Wa.Wasm.Instance{fx, s2, cs}, Wa.Wasm.name.run(), args)) ==
          WS.Sim.outcome(Old.Wasm.run.ran(Old.Wasm.invoke(f, Old.Wasm.Instance{Iv.old.fixed(fx),
            Old.Wasm.Memory{Ex.Wasm.u32(pages), R.lim(fx), gs, _}, cs}, Old.Wasm.name.run(), [a, n]))) : Wa.Wasm.Outcome}
      Iv.invoke.sim(r => Wa.Wasm.run.ran(r), r => Old.Wasm.run.ran(r), f, fx, Wa.Wasm.name.run(), args, s2, cs, hfx,
        (Unit{}, (Unit{}, Unit{})), Unit{}, {==}, c => co => h => ran.k(fx, hidx, c, co, h))
    case False{}:
      {==}

# the input written from a, when it fits
def input.one(
  +f: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +n: U32, +i: List<&2, Word(8n)>, +cs: List<&2, Nat>,
  +tb: List<&2, Ex.Wasm.Tab>, +gl: List<&2, Sx.Wasm.Value>, +el: List<&2, List<&2, Sx.Wasm.Value>>, +da: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +gs: List<&2, Bool>, +bi: List<&2, Bool>, +pages: Word(64n), +bytes: Mm.Wasm.Bytes,
  hfx: Iv.ok.fixed(fx), +hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}
) -> {Wa.Wasm.run.input.of(Some{Mm.Wasm.Mem{False{}, pages, None{}, bytes}}, f, Wa.Wasm.Instance{fx, St.one(tb, gl, el, da, xs, gs, bi, pages, bytes), cs}, a, n, i) ==
    WS.Sim.outcome(Old.Wasm.run.input(f, Old.Wasm.Instance{Iv.old.fixed(fx), Old.Wasm.Memory{Ex.Wasm.u32(pages), R.lim(fx), gs, R.old.bytes(bytes)}, cs}, a, n, i)) : Wa.Wasm.Outcome}:
  +p = Ex.Wasm.u32(pages)
  %By.fits.old(p, a, n) :
    {Wa.Wasm.run.written32(Ex.Wasm.fits(p, a, n), f, Wa.Wasm.Instance{fx, St.one(tb, gl, el, da, xs, gs, bi, pages, bytes), cs},
        Mm.Wasm.Mem{False{}, pages, None{}, Ex.Wasm.write.bytes(i, a, bytes)}, a, n) ==
      WS.Sim.outcome(Old.Wasm.run.written(_, f, Old.Wasm.Instance{Iv.old.fixed(fx),
        Old.Wasm.Memory{p, R.lim(fx), gs, Old.Wasm.write.bytes(i, a, R.old.bytes(bytes))}, cs}, a, n)) : Wa.Wasm.Outcome}
  written.one(Ex.Wasm.fits(p, a, n), f, fx, a, n, i, cs, tb, gl, el, da, xs, gs, bi, pages, bytes, hfx, hidx)

def input.sim(
  +f: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +a: U32, +n: U32, +i: List<&2, Word(8n)>,
  +hfx: Iv.ok.fixed(fx), +hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}, hs: R.ok.store(s)
) -> {Wa.Wasm.run.input(f, Wa.Wasm.Instance{fx, s, cs}, a, n, i) ==
    WS.Sim.outcome(Old.Wasm.run.input(f, Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}, a, n, i)) : Wa.Wasm.Outcome}:
  %Equal.sym(Maybe<&2, U32>, Wa.Wasm.host.index(fx), Some{0}, hidx) :
    {Wa.Wasm.run.input.of(Maybe.bind(&2, U32, Mm.Wasm.Mem, _, x => Ex.Wasm.Store.mem(s, x)), f, Wa.Wasm.Instance{fx, s, cs}, a, n, i) ==
      WS.Sim.outcome(Old.Wasm.run.input(f, Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}, a, n, i)) : Wa.Wasm.Outcome}
  St.by.one(s2 => {Wa.Wasm.run.input.of(Ex.Wasm.Store.mem(s2, 0), f, Wa.Wasm.Instance{fx, s2, cs}, a, n, i) ==
      WS.Sim.outcome(Old.Wasm.run.input(f, Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s2), cs}, a, n, i)) : Wa.Wasm.Outcome},
    s, hs, tb => gl => el => da => xs => gs => bi => pages => bytes => input.one(f, fx, a, n, i, cs, tb, gl, el, da, xs, gs, bi, pages, bytes, hfx, hidx))

def alloced.if.sim(
  full: Bool, +f: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +a: U32, +n: U32, +i: List<&2, Word(8n)>,
  +hfx: Iv.ok.fixed(fx), +hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}, hs: R.ok.store(s)
) -> {Wa.Wasm.run.alloced.if(full, f, Wa.Wasm.Instance{fx, s, cs}, a, n, i) ==
    WS.Sim.outcome(Old.Wasm.run.alloced.if(full, f, Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}, a, n, i)) : Wa.Wasm.Outcome}:
  match full:
    case True{}:
      {==}
    case False{}:
      input.sim(f, fx, s, cs, a, n, i, hfx, hidx, hs)

def alloc.c(
  +f: Nat, +k: U32, +i: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +hfx: Iv.ok.fixed(fx), +hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>},
  c: Wa.Wasm.Call, hc: Cl.ok.call(c)
) -> {Wa.Wasm.run.alloced(Wa.Wasm.invoked(c, fx), f, k, i) ==
    WS.Sim.outcome(Old.Wasm.run.alloced(Old.Wasm.invoked(Cl.old.call(R.lim(fx), c), Iv.old.fixed(fx)), f, k, i)) : Wa.Wasm.Outcome}:
  match c:
    case Wa.Wasm.Call.done{rs, +s, +cs, +n}:
      match rs:
        case Nil{}:
          {==}
        case Con{v, rr}:
          match v:
            case Sx.Wasm.Value.i32{+a}:
              (hrs, hs) = hc
              alloced.if.sim(U32.is_eq(a, 4294967295), Nat.sub(f, n), fx, s, cs, a, k, i, hfx, hidx, hs)
            case Sx.Wasm.Value.i64{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.f32{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.f64{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.v128{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.null{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.func{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.exn{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
            case Sx.Wasm.Value.extern{_}:
              (hrs, hs) = hc
              (hv, hrr) = hrs
              match hv:
    case Wa.Wasm.Call.trap{s, cs}:
      {==}
    case Wa.Wasm.Call.exception{s, cs}:
      match hc:
    case Wa.Wasm.Call.out_of_stack{_, _}:
      {==}
    case Wa.Wasm.Call.not_done{}:
      {==}

def alloc.k(
  +f: Nat, +k: U32, +i: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +hfx: Iv.ok.fixed(fx), +hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>},
  +c: Wa.Wasm.Call, co: Old.Wasm.Call, h: Cl.sim.call(R.lim(fx), c, co)
) -> {Wa.Wasm.run.alloced(Wa.Wasm.invoked(c, fx), f, k, i) ==
    WS.Sim.outcome(Old.Wasm.run.alloced(Old.Wasm.invoked(co, Iv.old.fixed(fx)), f, k, i)) : Wa.Wasm.Outcome}:
  (e, hc) = h
  %e : {Wa.Wasm.run.alloced(Wa.Wasm.invoked(c, fx), f, k, i) ==
    WS.Sim.outcome(Old.Wasm.run.alloced(Old.Wasm.invoked(_, Iv.old.fixed(fx)), f, k, i)) : Wa.Wasm.Outcome}
  alloc.c(f, k, i, fx, hfx, hidx, c, hc)

def sized.sim(
  mk: Maybe<&2, U32>, +f: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>,
  +hfx: Iv.ok.fixed(fx), +hidx: {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}, +hs: R.ok.store(s)
) -> {Wa.Wasm.run.sized(mk, f, Wa.Wasm.Instance{fx, s, cs}, i) ==
    WS.Sim.outcome(Old.Wasm.run.sized(mk, f, Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}, i)) : Wa.Wasm.Outcome}:
  match mk:
    case None{}:
      {==}
    case Some{+k}:
      Iv.invoke.sim(r => Wa.Wasm.run.alloced(r, f, k, i), r => Old.Wasm.run.alloced(r, f, k, i), f, fx, Wa.Wasm.name.alloc(),
        [Sx.Wasm.Value.i32{k}], s, cs, hfx, (Unit{}, Unit{}), hs, {==}, c => co => h => alloc.k(f, k, i, fx, hfx, hidx, c, co, h))

# The instance
# ------------

# the old module exports what the host uses when the module does
def host.eq(fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +mem: Old.Wasm.Memory, +hfx: Iv.ok.fixed(fx)) ->
  {Old.Wasm.run.is_host(Old.Wasm.Instance{Iv.old.fixed(fx), mem, cs}) == Wa.Wasm.run.is_host(Wa.Wasm.Instance{fx, s, cs}) : Bool}:
  match fx:
    case Ex.Wasm.Fixed{m, +canon, +pages, +r}:
      match m:
        case Sx.Wasm.Module{+ts, +fs, +tb, +ms, +gl, +tg, +el, +ds, +st, +es}:
          (hts, h1) = hfx
          (hfs, h2) = h1
          (hes, hv) = h2
          +fx2: Ex.Wasm.Fixed = Ex.Wasm.Fixed{Sx.Wasm.Module{ts, fs, tb, ms, gl, tg, el, ds, st, es}, canon, pages, r}
          +k = U32.from_nat(List.length(&2, Old.Wasm.Func, R.old.funcs(fs)))
          +me = Maybe.is_some(&2, Old.Wasm.Limits, H.old.memory(ms))
          +oes = H.old.exports(es)
          +ots = R.old.types(ts)
          +ofs = R.old.funcs(fs)
          H.and3(Old.Wasm.export.has_memory(oes, Old.Wasm.name.memory()),
            Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export(es, Wa.Wasm.name.memory()))),
            Old.Wasm.func.is_type(ots, Old.Wasm.export.func(ofs, oes, Old.Wasm.name.alloc()), 1n, 1n),
            Wa.Wasm.host.func(fx2, Wa.Wasm.export(es, Wa.Wasm.name.alloc()), 1n, 1n),
            Old.Wasm.func.is_type(ots, Old.Wasm.export.func(ofs, oes, Old.Wasm.name.run()), 2n, 1n),
            Wa.Wasm.host.func(fx2, Wa.Wasm.export(es, Wa.Wasm.name.run()), 2n, 1n),
            H.hm(es, Wa.Wasm.name.memory(), hes, k, me, hv),
            H.ht.name(fx2, es, Wa.Wasm.name.alloc(), 1n, 1n, hts, hes, k, me, hv),
            H.ht.name(fx2, es, Wa.Wasm.name.run(), 2n, 1n, hts, hes, k, me, hv))

# the module exports its memory 0 as memory
def hidx.of(fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, hfx: Iv.ok.fixed(fx),
  h: {Wa.Wasm.run.is_host(Wa.Wasm.Instance{fx, s, cs}) == True{} : Bool}) -> {Wa.Wasm.host.index(fx) == Some{0} : Maybe<&2, U32>}:
  match fx:
    case Ex.Wasm.Fixed{m, +canon, +pages, +r}:
      match m:
        case Sx.Wasm.Module{+ts, +fs, +tb, +ms, +gl, +tg, +el, +ds, +st, +es}:
          (hts, h1) = hfx
          (hfs, h2) = h1
          (hes, hv) = h2
          +fx2: Ex.Wasm.Fixed = Ex.Wasm.Fixed{Sx.Wasm.Module{ts, fs, tb, ms, gl, tg, el, ds, st, es}, canon, pages, r}
          +a = Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export(es, Wa.Wasm.name.memory())))
          +b = Wa.Wasm.host.func(fx2, Wa.Wasm.export(es, Wa.Wasm.name.alloc()), 1n, 1n)
          +c = Wa.Wasm.host.func(fx2, Wa.Wasm.export(es, Wa.Wasm.name.run()), 2n, 1n)
          index.zero(es, Wa.Wasm.name.memory(), hes, Nm.and.l(a, b, Nm.and.l(Bool.and(a, b), c, h)))

def instance.if(
  z: Bool, +f: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>,
  ez: {Wa.Wasm.run.is_host(Wa.Wasm.Instance{fx, s, cs}) == z : Bool}, +hfx: Iv.ok.fixed(fx), +hs: R.ok.store(s)
) -> {Wa.Wasm.run.instance(z, f, Wa.Wasm.Instance{fx, s, cs}, i) ==
    WS.Sim.outcome(Old.Wasm.run.instance(z, f, Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}, i)) : Wa.Wasm.Outcome}:
  match z:
    case True{}:
      %len32.go.old(i, 0) :
        {Wa.Wasm.run.sized(Wa.Wasm.length32(i), f, Wa.Wasm.Instance{fx, s, cs}, i) ==
          WS.Sim.outcome(Old.Wasm.run.sized(_, f, Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}, i)) : Wa.Wasm.Outcome}
      sized.sim(Wa.Wasm.length32(i), f, fx, s, cs, i, hfx, hidx.of(fx, s, cs, hfx, ez), hs)
    case False{}:
      {==}

# the host's run of an instance of the subset gives what the old one gives
def instance.sim(
  +f: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>, +hfx: Iv.ok.fixed(fx), +hs: R.ok.store(s)
) -> {Wa.Wasm.run.instance(Wa.Wasm.run.is_host(Wa.Wasm.Instance{fx, s, cs}), f, Wa.Wasm.Instance{fx, s, cs}, i) ==
    WS.Sim.outcome(Old.Wasm.run.instance(Old.Wasm.run.is_host(Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}), f,
      Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}, i)) : Wa.Wasm.Outcome}:
  +oi: Old.Wasm.Instance = Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}
  +ni: Wa.Wasm.Instance = Wa.Wasm.Instance{fx, s, cs}
  %Equal.sym(Bool, Old.Wasm.run.is_host(oi), Wa.Wasm.run.is_host(ni), host.eq(fx, s, cs, R.old.mem(R.lim(fx), s), hfx)) :
    {Wa.Wasm.run.instance(Wa.Wasm.run.is_host(ni), f, ni, i) == WS.Sim.outcome(Old.Wasm.run.instance(_, f, oi, i)) : Wa.Wasm.Outcome}
  instance.if(Wa.Wasm.run.is_host(ni), f, fx, s, cs, i, {==}, hfx, hs)
