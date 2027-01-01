import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N0
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/u32.bend as Su
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fss
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/word.bend as Wo
import ../../Link/proofs/rel.bend as Lr
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ../group.bend as Gb
import ./lanes_below.bend as Be
import ./lanes_below_chain.bend as Bc
import ./lanes_below_header.bend as Bh
import ./lanes_below_marks.bend as Bm
import ./lanes_below_way.bend as Bw
import ./lanes_block.bend as Bl
import ./lanes_flag_fork.bend as Ff
import ./lanes_flag_quiet.bend as Fq
import ./lanes_hosted.bend as Ho
import ./lanes_marks.bend as M
import ./lanes_meets.bend as Mt
import ./lanes_names.bend as Na
import ./lanes_now.bend as N
import ./lanes_program.bend as Pr
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_walk.bend as Wk
import ./lanes_words.bend as Lw

# The flags in the headers that the function of a call writes
# ============================================================
#
# One body writes all frames that a call pushes, so their headers have the flags of this body. Wrote.law says so of the way from a call to the next one (a premise here). LEMMA flagged: then the flags 2 of these frames are what the block of the call marks.

def Fs() -> Data:
  S.Frames()

def Yes(+b: Bool) -> Data:
  {b == True{} : Bool}

# in v the frames us stand one behind the other from the address l on, and each header is the one that the body c has for it
def Written(us: Fs(), +n: Lr.Nums, +ms: Lw.Marks(), +c: Nt.Fn, +v: Mm.Buffers, +l: U32) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Fl.Frame{+g, +vs}, +rest}:
      Gc.And(Gc.And(Hp.Ex(Bool, b => Bm.Mark.in(ms, c, g, b)), {Me.Read(v, 1, Be.Spot(l, 1)) == Some{Lr.Flagged(n, c, g, Wo.High.hdr(2n+Fl.Val.length(vs)))} : Maybe<&2, U32>}),
        Hp.Ex(U32, k => Gc.And({Me.Read(v, 1, Be.Spot(l, 2)) == Some{k} : Maybe<&2, U32>}, Written(rest, n, ms, c, v, k))))

# the word of a pose that points to its frames
def Pose.word(a: Mt.Pose) -> Nt.Wd:
  match a:
    case Mt.Pose{_, w, _, _, _}:
      w

# PREMISE: a lane at the call of a block makes the steps of a way that comes to no function (In of ./lanes_hosted.bend), and one more turn, by which it is at the next call d. us: what the block pushed
def Wrote.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Mt.Pose -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+d: Mt.Pose -> @+hs: N.Halfs() -> @+a: Fl.Block -> @+us: Fs() -> @+lo: U32 -> @+hi: U32 ->
    Mt.Here(g, x, l, c, z, v, cs) -> Ho.In(as, False{}, l, g, z, v, zh, vh, hh) -> Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, vh, z2, u, Nil{}) -> Tr.Poor(l, N.Prog.two(g), zh, vh) -> {N.Enters(g, z2) == True{} : Bool} -> Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs) ->
      {Fl.Block.find(N.Prog.blocks(g), Ss.Call.fn(Mt.Pose.call(c))) == Some{a} : Maybe<&2, Fl.Block>} -> {S.Call.frames(Mt.Pose.call(d)) == P.On(us, Bl.Call.below(Mt.Pose.call(c))) : Fs()} -> Lw.Is(N.Prog.nums(g), N.Prog.marks(g), Pose.word(d), lo, hi) ->
        Written(us, N.Prog.nums(g), N.Prog.marks(g), Ss.Call.fn(Mt.Pose.call(c)), u, lo)

# The bits of one header
# ----------------------

# the flags that the body c gives to g, and a mark that says them
def First(+ms: Lw.Marks(), +c: Nt.Fn, +g: Nt.Fn, +r: U32) -> Data:
  Hp.Ex(Bool, a => Hp.Ex(Bool, b => Gc.And({r == Lr.Bits(a, b) : U32}, Bm.Mark.in(ms, c, g, b))))

def first.up(+d: Nt.Fn, +f: Nt.Fn, +a: Bool, +x: Bool, +rest: Lw.Marks(), +c: Nt.Fn, +g: Nt.Fn, +r: U32, h: First(rest, c, g, r)) -> First(Con{Lr.Mark{d, f, a, x}, rest}, c, g, r):
  (p, (q, (e, i))) = h
  (p, (q, (e, Inr{i})))

def and.true(a: Bool, b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} _:
      ha
    case True{} False{}:
      hb

def here(+d: Nt.Fn, +f: Nt.Fn, +c: Nt.Fn, +g: Nt.Fn, +ed: {d == c : Nt.Fn}, +ef: {f == g : Nt.Fn}) -> {Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(f, g)) == True{} : Bool}:
  and.true(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(f, g), (%ed : {Nt.Fn.is_eq(d, _) == True{} : Bool}; Sa.fn.refl(d)), (%ef : {Nt.Fn.is_eq(f, _) == True{} : Bool}; Sa.fn.refl(f)))

def first.at(z: Bool, +d: Nt.Fn, +f: Nt.Fn, +a: Bool, +x: Bool, +rest: Lw.Marks(), +c: Nt.Fn, +g: Nt.Fn, +o: U32, +ez: {Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(f, g)) == z : Bool}, +b: Bool, h: Bm.Mark.in(Con{Lr.Mark{d, f, a, x}, rest}, c, g, b), ih: Bm.Mark.in(rest, c, g, b) -> First(rest, c, g, Lr.Marks.find(rest, c, g, o))) ->
  First(Con{Lr.Mark{d, f, a, x}, rest}, c, g, Bool.pick(U32, z, Lr.Bits(a, x), Lr.Marks.find(rest, c, g, o))):
  match z h:
    case True{} _:
      (a, (x, ({==}, Inl{((Sa.fn.eq(d, c, K.and.l(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(f, g), ez)), Sa.fn.eq(f, g, K.and.r(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(f, g), ez))), {==})})))
    case False{} Inl{Tuple{Tuple{+ed, +ef}, _}}:
      K.ft(First(Con{Lr.Mark{d, f, a, x}, rest}, c, g, Lr.Marks.find(rest, c, g, o)), Equal.trans(Bool, True{}, Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(f, g)), False{}, Equal.sym(Bool, Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(f, g)), True{}, here(d, f, c, g, ed, ef)), ez))
    case False{} Inr{i}:
      first.up(d, f, a, x, rest, c, g, Lr.Marks.find(rest, c, g, o), ih(i))

def first(ms: Lw.Marks(), +c: Nt.Fn, +g: Nt.Fn, +b: Bool, +o: U32, h: Bm.Mark.in(ms, c, g, b)) -> First(ms, c, g, Lr.Marks.find(ms, c, g, o)):
  match ms:
    case Nil{}:
      Empty.absurd(First(Nil{}, c, g, o), h)
    case Con{Lr.Mark.at{_}, +rest}:
      first(rest, c, g, b, o, h)
    case Con{Lr.Mark.lane{}, +rest}:
      first(rest, c, g, b, o, h)
    case Con{Lr.Mark{+d, +f, +a, +x}, +rest}:
      +o2 = {Bool.pick(U32, Nt.Fn.is_eq(f, g), Lr.Bits(a, x), o) : U32}
      first.at(Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(f, g)), d, f, a, x, rest, c, g, o2, {==}, b, h, i => first(rest, c, g, b, o2, i))

def pick.two(a: Bool, b: Bool, +h: {Bool.pick(U32, a, 2, 0) == Bool.pick(U32, b, 2, 0) : U32}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Equal.cong(U32, Bool, z => U32.is_eq(z, 2), 2, 0, h)
    case False{} True{}:
      Equal.cong(U32, Bool, z => U32.is_eq(z, 2), 0, 2, h)

def last.of(-A: Data, -B: Data, -C: Data, h: Gc.And(A, Gc.And(B, C))) -> C:
  match h:
    case Tuple{_, Tuple{_, c}}:
      c

def flag.of(+x: U32, +a: Bool, +b: Bool, h: {Gb.High.is_frame(x) == True{} : Bool}) -> {U32.and(U32.or(x, Lr.Bits(a, b)), 2) == Bool.pick(U32, b, 2, 0) : U32}:
  last.of(M.Header(x, U32.or(x, Lr.Bits(a, b)), a, b), {U32.and(U32.or(x, Lr.Bits(a, b)), 1) == Bool.pick(U32, a, 1, 0) : U32}, {U32.and(U32.or(x, Lr.Bits(a, b)), 2) == Bool.pick(U32, b, 2, 0) : U32}, M.asks(x, U32.or(x, Lr.Bits(a, b)), a, b, M.flagged(x, a, b, h)))

# a header has room for its size
def Sized(us: Fs()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Fl.Frame{_, +vs}, +rest}:
      Gc.And(Gc.And(Yes(N0.fits(Nu.n18(), 2n+Fl.Val.length(vs))), Yes(U32.is_lt(0, U.U(2n+Fl.Val.length(vs))))), Sized(rest))

# c is a name with a fork, and the program has the block a for it
def Source(+y: Rt.Layout, +st: Fq.Bs(), +ps: Fq.Pts(), +c: Nt.Fn, +a: Fl.Block) -> Data:
  Gc.And(Gc.And(Na.Yes(Fss.Blocks.are_of(st, Nt.Home.rt{}, Fss.Prog.start())), Na.Yes(Fss.Parts.are_named(ps))), Gc.And({Fl.Block.find(Fq.Whole(st, ps), c) == Some{a} : Maybe<&2, Fl.Block>}, Ff.Forks(Pr.Marks(y, st, ps), c)))

def rule(+y: Rt.Layout, +st: Fq.Bs(), +ps: Fq.Pts(), +c: Nt.Fn, +a: Fl.Block, +f: Nt.Fn, +b: Bool, h: Source(y, st, ps, c, a), i: Bm.Mark.in(Pr.Marks(y, st, ps), c, f, b)) -> {b == Gb.Rejoins.has(Wk.Marks(a), f) : Bool}:
  ((+s, +n), (+e, +k)) = h
  Bm.marks(y, st, ps, c, f, b, a, s, n, e, k, i)

def flag.with(+y: Rt.Layout, +st: Fq.Bs(), +ps: Fq.Pts(), +a0: Fl.Block, +c: Nt.Fn, +g: Nt.Fn, +x: U32, +f: U32, +b: Bool, +r: U32, sr: Source(y, st, ps, c, a0), +hx: {Gb.High.is_frame(x) == True{} : Bool}, +e: {f == U32.or(x, r) : U32}, +q: {U32.and(f, 2) == Bool.pick(U32, b, 2, 0) : U32}, h: First(Pr.Marks(y, st, ps), c, g, r)) -> {b == Gb.Rejoins.has(Wk.Marks(a0), g) : Bool}:
  (+a, (+b2, (+er, i))) = h
  Equal.trans(Bool, b, b2, Gb.Rejoins.has(Wk.Marks(a0), g), pick.two(b, b2, Equal.trans(U32, Bool.pick(U32, b, 2, 0), U32.and(f, 2), Bool.pick(U32, b2, 2, 0), Equal.sym(U32, U32.and(f, 2), Bool.pick(U32, b, 2, 0), q),
    (%Equal.sym(U32, f, U32.or(x, r), e) : {U32.and(_, 2) == Bool.pick(U32, b2, 2, 0) : U32}; %Equal.sym(U32, r, Lr.Bits(a, b2), er) : {U32.and(U32.or(x, _), 2) == Bool.pick(U32, b2, 2, 0) : U32}; flag.of(x, a, b2, hx)))), rule(y, st, ps, c, a0, g, b2, sr, i))

def number(n: Lr.Nums, +c: Nt.Fn, +g: Nt.Fn, +x: U32, +h: {Gb.High.is_frame(x) == True{} : Bool}) -> {Lr.Flagged(n, c, g, x) == U32.or(x, Lr.Marks.bits(Lr.Nums.marks(n), c, g)) : U32}:
  match n:
    case Lr.Nums{+ps, +ls, +ms}:
      Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.or(x, Lr.Marks.bits(ms, c, g)), x), Gb.High.is_frame(x), True{}, h)

# The frames
# ----------

def same.word(+v: Mm.Buffers, +i: U32, +a: U32, +b: U32, +h: {Me.Read(v, 1, i) == Some{a} : Maybe<&2, U32>}, +k: {Me.Read(v, 1, i) == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, Me.Read(v, 1, i), Some{b}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 1, i), Some{a}, h), k))

# LEMMA
def flagged(tops: Fs(), rs: Be.Rows(), +below: Fs(), +e: Bc.Env, +w: Nt.Wd, +l: U32, +h: U32, +stop: U32, +n: Lr.Nums, +y0: Rt.Layout, +st: Fq.Bs(), +ps: Fq.Pts(), +c: Nt.Fn, +a0: Fl.Block, +en: {Lr.Nums.marks(n) == Pr.Marks(y0, st, ps) : Lw.Marks()}, +sr: Source(y0, st, ps, c, a0), y: Bw.Way(tops, rs, below, e, w, l, h, stop), z: Sized(tops), r: Written(tops, n, Pr.Marks(y0, st, ps), c, Bw.Env.buffer(e), l)) -> Bw.Flagged(tops, rs, Wk.Marks(a0)):
  match tops rs y z r:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{_, _} Nil{} o _ _:
      Empty.absurd(Unit, o)
    case Con{Fl.Frame{+g, +vs}, +more} Con{Be.Row{+f, +l1, +k1, +b}, +rest} Tuple{Tuple{_, Tuple{_, Tuple{Tuple{+rf, +q}, Tuple{+rl, _}}}}, Tuple{_, Tuple{+a, y1}}} Tuple{Tuple{+s1, +s2}, z1} Tuple{Tuple{Tuple{+b0, i}, +wf}, Tuple{+k, Tuple{+wl, r1}}}:
      +x = {Wo.High.hdr(2n+Fl.Val.length(vs)) : U32}
      +hx = {Bh.frame(2n+Fl.Val.length(vs), s1, s2) : {Gb.High.is_frame(x) == True{} : Bool}}
      +v = {Bw.Env.buffer(e) : Mm.Buffers}
      +ef = {Equal.trans(U32, f, Lr.Flagged(n, c, g, x), U32.or(x, Lr.Marks.bits(Pr.Marks(y0, st, ps), c, g)), same.word(v, Be.Spot(l, 1), f, Lr.Flagged(n, c, g, x), rf, wf), (%en : {Lr.Flagged(n, c, g, x) == U32.or(x, Lr.Marks.bits(_, c, g)) : U32}; number(n, c, g, x, hx))) : {f == U32.or(x, Lr.Marks.bits(Pr.Marks(y0, st, ps), c, g)) : U32}}
      (flag.with(y0, st, ps, a0, c, g, x, f, b, Lr.Marks.bits(Pr.Marks(y0, st, ps), c, g), sr, hx, ef, q, first(Pr.Marks(y0, st, ps), c, g, b0, Lr.Bits(False{}, False{}), i)),
        flagged(more, rest, below, e, Bc.Word.of(e, 1n+a), l1, k1, stop, n, y0, st, ps, c, a0, en, sr, y1, z1, (%same.word(v, Be.Spot(l, 2), k, l1, wl, rl) : Written(more, n, Pr.Marks(y0, st, ps), c, v, _); r1)))
