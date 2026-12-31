import Base
import ./layout_proof.bend as Lyt
import ../tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../Model/impl.bend as Sv
import ../../../Shared/proofs/kit.bend as Kp
import ../../../Shared/proofs/num.bend as Nm
import ../Model/shared/memory.bend as Mm
import ../Shader/proofs/meaning.bend as Me
import ../Shader/proofs/shader.bend as S
import ../Shader/proofs/lane.bend as L
import ../Machine/impl.bend as Ma
import ../Machine/group.bend as G
import ../Machine/proofs/run.bend as R
import ../Machine/proofs/wait.bend as Wa
import ../Machine/proofs/host/model.bend as Md
import ../Link/proofs/boot.bend as Bt
import ../Build/proofs/lanes_first.bend as Lf1
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rp
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Pr
import ../Link/impl.bend as Lk
import ../Link/spec.bend as Ls
import ../Link/proofs/coded.bend as Cdd
import ../Link/proofs/session_touched.bend as St
import ../Build/impl.bend as Sb
import ../Build/program.bend as Spb
import ../Build/proofs/lanes_behind.bend as Lb
import ../../shared/proofs/build.bend as Sbu
import ../../shared/proofs/modules.bend as Smo
import ./modules.bend as Mo
import ./build.bend as Bu

# What the compiler builds, in the module that counts and asks
# ============================================================
#
# LEMMA waits: the lemma B1 for each program that the compiler builds, from any bytes of a book: Wait.shader does what the machine does.
# LEMMA behind: the premise of B2 for each of them: the words of control behind the machine of the first lane are 0.
#
# Both stand on one fact of the builder (../Link/proofs/session_touched.bend) and on the law that a run of a valid program is never wrong.

# w are the words of a source that is valid and never wrong
def Good(w: Mo.Bytes()) -> Type:
  Sigma<&2, &1, Rp.Source, c => Cdd.Coded<c, w> & (Smo.Valued(~Tune.layout(), c) & (
    @+i: Mo.Bytes() -> @+rs: List<&2, Mo.Bytes()> -> @+m: Word(64n) -> @+f: Nat -> @+oks: List<&2, Bool> -> {Mo.Low.src(f, c, i, rs, m, oks) != Nt.End.wrong{} : Nt.End}))>

def status(+none: Bool, +most: U32, +w: Mo.Bytes(), +q: {Ls.Source.bytes(Ss.Status.source(~Tune.layout(), none), most) == Some{w} : Maybe<&2, Mo.Bytes()>}) -> Good(w):
  +c = Ss.Status.source(~Tune.layout(), none)
  (c, (Cdd.fresh(c, most, w, q), (Smo.valued(~Tune.layout(), c, Ss.a_status_is_valid(~Lyt.memory, none)),
    +i => +rs => +m => +f => +oks => k => Smo.not.wrong(Mo.Low.src(f, c, i, rs, m, oks), none, Mo.status.only(none, i, rs, f, m, oks), k))))

def prog(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +w: Mo.Bytes(), +made: Cdd.Coded<Ss.Prog.source(~Tune.layout(), ~Tune.limits(), p), w>, safe: @+i: Mo.Bytes() -> @+rs: List<&2, Mo.Bytes()> -> Fs.Safe(p, i, rs)) -> Good(w):
  (Ss.Prog.source(~Tune.layout(), ~Tune.limits(), p), (made, (Smo.valid(~Lyt.memory, ~Tune.limits(), p, ok),
    +i => +rs => +m => +f => +oks => Ss.a_run_is_never_wrong(~Lyt.memory, ~Tune.limits(), p, ok, i, rs, safe(i, rs), f, Ls.Pages(m), Mo.pages.fit(m), oks))))

def progs(+ds: List<&2, Bk.Def>, +p: Mo.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) -> Bu.Progs(ds, w => Good(w)):
  +s = Sbu.small(p, ds, read, few)
  m0 => hs => hok => most => v => made => w => coded => lim =>
    prog(Pr.Book.prog(~Tune.limits(), m0, ds, hs), Sbu.ok(~Tune.limits(), m0, ds, hs, hok, s), w, coded, i => rs => Pr.prog.safe(~Tune.limits(), m0, ds, hs, hok, i, rs))

def big() -> Good(Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(False{}))):
  status(False{}, Sb.Locals.few(), Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(False{})), Spb.program.status(False{}))

def good.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Good(Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, few, n, r)):
  match few r:
    case False{} r0:
      Bu.case.big(w => Good(w), n, r0, big())
    case True{} None{}:
      Bu.case.none(w => Good(w), n, status(True{}, Sb.Locals.few(), Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), Ss.Status.word(True{})), Spb.program.status(True{})))
    case True{} Some{+ds}:
      Bu.case.book(w => Good(w), n, ds, progs(ds, p, g, e), no => big())

# each program that the compiler builds
def good(+n: Nat, +p: Mo.Bytes()) -> Good(Sb.Bytes.build(n, p)):
  %Bu.form.build(n, p) : Good(_)
  good.of(n, p, Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

# The two lemmas
# --------------

def Waits(+p: Mo.Bytes()) -> Type:
  Sigma<&2, &1, List<&2, U32>, code => {p == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>} & (
      @+i: List<&2, Word(8n)> -> @+rs: Md.Bytes() -> @+m: Word(64n) -> @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> ->
        @+j: Nat -> @+d: Mm.Buffers -> @+b: Nat -> @+r: Md.Rest -> {Md.Steps(j, Md.Start(code, rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.On(Md.Load(d), b, r) : Md.Cfg} ->
        @+k: Nat -> @+vs: List<&2, U32> -> @+d2: Mm.Buffers -> L.Le(k, b) -> {S.Shader.run(Ma.Machine.shader(), k, 0, d) == Some{Me.St{vs, d2}} : R.End()} ->
        @+w: Mm.Buffers -> @+size: Nat -> @+a: Bool -> {Nm.fits(30n, size) == True{} : Bool} -> {Nat.is_le(64n, size) == True{} : Bool} -> Wa.Start(w, d, size, a) ->
          Sigma<&2, &2, Mm.Buffers, w2 => Kp.P2({S.Shader.run(G.Wait.shader(), k, 0, w) == Some{Me.St{vs, w2}} : R.End()}, Wa.Ends(w, w2, d2, size, Wa.Touched(k, d)))>)>

def Behind(+p: Mo.Bytes()) -> Type:
  Sigma<&2, &1, Nat, top => Sigma<&2, &1, List<&2, U32>, linked => {p == Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)) : List<&2, Word(8n)>} & (
        @+i: List<&2, Word(8n)> -> @+rs: Md.Bytes() -> @+m: Word(64n) -> @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> ->
          @+k: Nat -> @+d: Mm.Buffers -> @+b: Nat -> @+q: Md.Rest -> {Md.Steps(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.On(Md.Load(d), b, q) : Md.Cfg} ->
          @+us: List<&2, U32> -> @+d1: Mm.Buffers -> {Md.Load(d) == Some{Me.St{us, d1}} : Maybe<&2, Me.St>} ->
          @+w: Mm.Buffers -> @+size: Nat -> @+z: U32 -> {Nm.fits(30n, size) == True{} : Bool} -> Wa.Like(w, d, size, Wa.Asks()) -> Lf1.Fine(w, Nat.double(top), z) -> Lf1.Behind(w, Nat.double(top)))>>

def waits.code(+c: Rp.Source, +p: Mo.Bytes(), safe: @+i: Mo.Bytes() -> @+rs: List<&2, Mo.Bytes()> -> @+m: Word(64n) -> @+f: Nat -> @+oks: List<&2, Bool> -> {Mo.Low.src(f, c, i, rs, m, oks) != Nt.End.wrong{} : Nt.End}, h: St.Waits(c, p)) -> Waits(p):
  match h:
    case Tuple{+code, Tuple{e, go}}:
      (code, (e, +i => +rs => +m => +grows => +rounds => go(i)(rs)(m)(grows)(rounds)(+f => +oks => safe(i)(rs)(m)(f)(oks))))

def behind.code(+c: Rp.Source, +p: Mo.Bytes(), safe: @+i: Mo.Bytes() -> @+rs: List<&2, Mo.Bytes()> -> @+m: Word(64n) -> @+f: Nat -> @+oks: List<&2, Bool> -> {Mo.Low.src(f, c, i, rs, m, oks) != Nt.End.wrong{} : Nt.End}, h: Lb.Behinds(c, p)) -> Behind(p):
  match h:
    case Tuple{+top, Tuple{+linked, Tuple{e, go}}}:
      (top, (linked, (e, +i => +rs => +m => +grows => +rounds => go(i)(rs)(m)(grows)(rounds)(+f => +oks => safe(i)(rs)(m)(f)(oks)))))

def waits.of(+p: Mo.Bytes(), h: Good(p)) -> Waits(p):
  match h:
    case Tuple{+c, Tuple{+made, Tuple{(+ds, +val), safe}}}:
      waits.code(c, p, safe, St.waits(c, ds, p, Cdd.compiled(c, ds, p, val, made)))

def behind.of(+p: Mo.Bytes(), h: Good(p)) -> Behind(p):
  match h:
    case Tuple{+c, Tuple{+made, Tuple{(+ds, +val), safe}}}:
      behind.code(c, p, safe, Lb.behind(c, ds, p, Cdd.compiled(c, ds, p, val, made)))

# LEMMA B1
def waits(+n: Nat, +p: Mo.Bytes()) -> Waits(Sb.Bytes.build(n, p)):
  waits.of(Sb.Bytes.build(n, p), good(n, p))

# LEMMA B2, its premise
def behind(+n: Nat, +p: Mo.Bytes()) -> Behind(Sb.Bytes.build(n, p)):
  behind.of(Sb.Bytes.build(n, p), good(n, p))
