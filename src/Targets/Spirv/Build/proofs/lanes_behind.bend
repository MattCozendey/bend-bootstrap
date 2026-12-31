import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Qo
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/left.bend as Lf
import ../../Machine/proofs/may_answer.bend as My
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/may.bend as Hm
import ../../Machine/proofs/host/loads.bend as Ld
import ../../Machine/proofs/host/behind.bend as Bh
import ../../Link/spec.bend as Ls
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/decode_prog.bend as Dp
import ../../Link/proofs/ins_step.bend as Is
import ../../Link/proofs/session.bend as Ss
import ../../Link/proofs/session_touched.bend as St
import ../../Link/proofs/writes.bend as Wr
import ./lanes_first.bend as Lf1

# The words behind the machine of the first lane are 0
# ====================================================
#
# LEMMA behind: the premise `behind` of B2 (lanes_first.bend), for each program that the builder links and whose run in Native is never wrong. At the start of a dispatch, control of the first
# module is like that of the machine (../../Machine/proofs/wait.bend), and there no turn and no host wrote a word after the frames.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Zero() -> Lf.Wd():
  Some{Word.zero(Nu.n32())}

# A word after the frames
# -----------------------

def or.off(a: Bool, b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a h:
    case True{} h0:
      h0
    case False{} _:
      g

def past(+two: Nat, +i: Nat, +ft: Fn.Fits(two), +fi: Fn.Fits(i), +h: Gc.Le(Sl.Slice.links(two), i)) -> Lf.Past(U32.from_nat(two), Gr.U(i)):
  +fl = Nm.fits.le(Nu.n32(), Sl.Slice.links(two), i, h, fi)
  or.off(U32.is_lt(Gr.U(i), 128), U32.is_lt(Gr.U(i), My.End(U32.from_nat(two))),
    Fn.lt.no(i, 128n, fi, {==}, K.le.trans(128n, Sl.Slice.links(two), i, K.le.add(128n, Nat.mul(32n, two)), h)),
    (%Equal.sym(U32, U32.mul(U32.from_nat(two), 32), Gr.U(Nat.mul(two, 32n)), Wr.u32.mul.nat(two, 32n, ft)) : {U32.is_lt(Gr.U(i), U32.add(128, _)) == False{} : Bool};
     %Equal.sym(Nat, Nat.mul(two, 32n), Nat.mul(32n, two), Li.mul.flip(two, 32n)) : {U32.is_lt(Gr.U(i), U32.add(128, Gr.U(_))) == False{} : Bool};
     %Gr.nat(128n, Nat.mul(32n, two)) : {U32.is_lt(Gr.U(i), _) == False{} : Bool};
     Fn.lt.no(i, Sl.Slice.links(two), fi, fl, h)))

def small.if(b: Bool, +h: U32, +i: U32, +e: {U32.is_eq(h, i) == b : Bool}, +l: {U32.is_lt(i, 128) == False{} : Bool}, s: Yes(U32.is_lt(h, 128))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, U32.is_lt(i, 128), False{}, Equal.sym(Bool, U32.is_lt(i, 128), True{}, (%U.u32.eq(h, i, e) : Yes(U32.is_lt(_, 128)); s)), l)
    case False{}:
      {==}

def Low(hs: Wa.Words()) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{h, rest}:
      U32.is_lt(h, 128) && Low(rest)

# it is no word of the question
def not.asked(hs: Wa.Words(), +i: U32, +l: {U32.is_lt(i, 128) == False{} : Bool}, s: Yes(Low(hs))) -> {Wa.Words.has(hs, i) == False{} : Bool}:
  match hs s:
    case Nil{} _:
      {==}
    case Con{+h, +rest} +s0:
      or.off(U32.is_eq(h, i), Wa.Words.has(rest, i), small.if(U32.is_eq(h, i), h, i, {==}, l, K.and.l(U32.is_lt(h, 128), Low(rest), s0)), not.asked(rest, i, l, K.and.r(U32.is_lt(h, 128), Low(rest), s0)))

# The machine
# -----------

def there.if(b: Bool, +w: Word(Nu.n32()), +x: U32, h: {Bool.pick(Maybe<&2, U32>, b, Some{U32{w}}, None{}) == Some{x} : Maybe<&2, U32>}) -> {Some{w} == Some{Me.Word.of(x)} : Lf.Wd()}:
  match b h:
    case True{} h0:
      Equal.cong(U32, Lf.Wd(), y => Some{Me.Word.of(y)}, U32{w}, x, K.some.inj(U32, U32{w}, x, h0))
    case False{} h0:
      K.none.some(U32, {Some{w} == Some{Me.Word.of(x)} : Lf.Wd()}, x, h0)

def there(a: Maybe<&2, Mm.Buffer>, +i: U32, +x: U32, h: {Maybe.bind(&2, Mm.Buffer, U32, a, d => Me.Read.of(d, i)) == Some{x} : Maybe<&2, U32>}) -> {Lf.Raw.of(a, i) == Some{Me.Word.of(x)} : Lf.Wd()}:
  match a h:
    case None{} h0:
      K.none.some(U32, {None{} == Some{Me.Word.of(x)} : Lf.Wd()}, x, h0)
    case Some{+d} h0:
      there.if(Me.Has(d, i), Mm.Buffer.word(d, i), x, h0)

# the code says the size of the frames
def code.two.of(+two: U32, +linked: List<&2, U32>, h: De.Code(Bt.EntryCode(two, linked), Sv.Spirv.first(Bt.EntryCode(two, linked)), 0)) -> {Lf.Raw(Sv.Spirv.first(Bt.EntryCode(two, linked)), 3, 4) == Some{Me.Word.of(two)} : Lf.Wd()}:
  (_, (_, (_, (_, (h4, _))))) = h
  there(Mm.Buffers.at(Sv.Spirv.first(Bt.EntryCode(two, linked)), 3), 4, two, h4)

def code.two(+two: U32, +linked: List<&2, U32>, f: Dp.CodeFits(Bt.EntryCode(two, linked))) -> {Lf.Raw(Sv.Spirv.first(Bt.EntryCode(two, linked)), 3, 4) == Some{Me.Word.of(two)} : Lf.Wd()}:
  (+lim, (+el, +hl)) = f
  code.two.of(two, linked, Bt.first.code(Bt.EntryCode(two, linked), lim, (%Equal.sym(U32, lim, 1073725440, el) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hl))

# control starts with no word written
def first.zero(+code: List<&2, U32>, +i: U32) -> {Lf.Raw(Sv.Spirv.first(code), 0, i) == Zero() : Lf.Wd()}:
  %Equal.sym(Maybe<&2, Word(Nu.n32())>, Tr.Tree.get(Word(Nu.n32()), Tr.Tree.none{}, i), None{}, Tp.none(Word(Nu.n32()), i)) : {Some{Maybe.default(&2, Word(Nu.n32()), _, Word.zero(Nu.n32()))} == Zero() : Lf.Wd()}
  {==}

def kept.of(+c: Md.Cfg, +d: Mm.Buffers, +b: Nat, +q: Md.Rest, +us: List<&2, U32>, +d1: Mm.Buffers, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +at: {c == Md.On(Md.Load(d), b, q) : Md.Cfg}, +on: {Md.Load(d) == Some{Me.St{us, d1}} : Maybe<&2, Me.St>}, +h: Bh.Keep(c, two, j, r)) -> {Lf.Raw(d, 0, j) == r : Lf.Wd()}:
  +k = {(%on : Bh.Keep(Md.On(_, b, q), two, j, r); %at : Bh.Keep(_, two, j, r); h) : K.P2(Bh.Stay(d1, two, j, r), Bh.Size(us, two))}
  %{(%on : Ld.Keeps(_, d); Ld.loads(d)) : {d1 == d : Mm.Buffers}} : {Lf.Raw(_, 0, j) == r : Lf.Wd()}
  K.p2.fst({Lf.Raw(d1, 0, j) == r : Lf.Wd()}, {Lf.Raw(d1, 3, 4) == Some{two} : Lf.Wd()}, K.p2.fst(Bh.Stay(d1, two, j, r), Bh.Size(us, two), k))

def raw.at(+top: Nat, +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32, +k: Nat, +d: Mm.Buffers, +b: Nat, +q: Md.Rest, +us: List<&2, U32>, +d1: Mm.Buffers, +t24: {Nm.fits(Nu.n24(), top) == True{} : Bool}, +fits: Dp.CodeFits(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
  +may: {Hm.Steps.may(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins), most) == True{} : Bool}, +at: {Md.Steps(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins), most) == Md.On(Md.Load(d), b, q) : Md.Cfg}, +on: {Md.Load(d) == Some{Me.St{us, d1}} : Maybe<&2, Me.St>}, +i: Nat, +fi: Fn.Fits(i), +h: Gc.Le(Sl.Slice.links(Nat.double(top)), i)) -> {Lf.Raw(d, 0, Gr.U(i)) == Zero() : Lf.Wd()}:
  +two = U32.mul(2, U32.from_nat(top))
  +code = Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)
  +ft = Nm.fits.more(Nu.n25(), 7n, Nat.double(top), Qo.fits.double(top, Nu.n24(), t24))
  +p = {(%Equal.sym(U32, U32{Me.Word.of(two)}, two, W.of(two)) : Lf.Past(_, Gr.U(i)); %Equal.sym(U32, two, U32.from_nat(Nat.double(top)), Is.two.eq(top)) : Lf.Past(_, Gr.U(i)); past(Nat.double(top), i, ft, fi, h)) : Bh.Past(Me.Word.of(two), Gr.U(i))}
  kept.of(Md.Steps(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins), most), d, b, q, us, d1, Me.Word.of(two), Gr.U(i), Zero(), at, on,
    Bh.steps(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins), most, Me.Word.of(two), Gr.U(i), Zero(), p, may, Bh.next(Sv.Spirv.first(code), Md.Rest{rounds, grows, ins, Nil{}}, Me.Word.of(two), Gr.U(i), Zero(), p, (first.zero(code, Gr.U(i)), code.two(two, linked, fits)))))

# The first module
# ----------------

def is.zero.of(+w: Mm.Buffers, +d: Mm.Buffers, +size: Nat, +i: Nat, +room: {Nm.fits(Nu.n30(), size) == True{} : Bool}, +like: Wa.Like(w, d, size, Wa.Asks()), +low: {U32.is_lt(Gr.U(i), 128) == False{} : Bool}, +raw: {Lf.Raw(d, 0, Gr.U(i)) == Zero() : Lf.Wd()},
  h: Sigma<&2, &2, U32, x => {Me.Read(d, 0, Gr.U(i)) == Some{x} : Maybe<&2, U32>}>) -> Lf1.IsZero(w, i):
  (+x, +e) = h
  Wa.like.read(w, d, size, Wa.Asks(), Gr.U(i), 0, Nm.fits.more(Nu.n30(), 2n, size, room), like, not.asked(Wa.Asks(), Gr.U(i), low, {==}),
    Equal.trans(Maybe<&2, U32>, Me.Read(d, 0, Gr.U(i)), Some{x}, Some{0}, e, Equal.cong(U32, Maybe<&2, U32>, y => Some{y}, x, 0, Bh.raw.read(Mm.Buffers.at(d, 0), Gr.U(i), x, Word.zero(Nu.n32()), e, raw))))

def fine.small(+w: Mm.Buffers, +two: Nat, +z: U32, f: Lf1.Fine(w, two, z)) -> {Nm.fits(Nu.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}:
  (_, (_, s)) = f
  s

def is.zero(+w: Mm.Buffers, +d: Mm.Buffers, +size: Nat, +two: Nat, +z: U32, +i: Nat, +room: {Nm.fits(Nu.n30(), size) == True{} : Bool}, +like: Wa.Like(w, d, size, Wa.Asks()), +fine: Lf1.Fine(w, two, z), +hi: Gc.Le(1n+i, Nat.mul(64n, Sl.Slice.size(two))), +low: {U32.is_lt(Gr.U(i), 128) == False{} : Bool},
  +raw: {Lf.Raw(d, 0, Gr.U(i)) == Zero() : Lf.Wd()}) -> Lf1.IsZero(w, i):
  (+sz, +more) = fine
  +same = Equal.trans(Maybe<&2, U32>, W.Size(d, 0), Some{Gr.U(size)}, Some{z}, Wa.size.m(w, d, size, Wa.Asks(), like), Equal.trans(Maybe<&2, U32>, Some{Gr.U(size)}, W.Size(w, 0), Some{z}, Equal.sym(Maybe<&2, U32>, W.Size(w, 0), Some{Gr.U(size)}, Wa.size.of(w, d, size, Wa.Asks(), like)), sz))
  is.zero.of(w, d, size, i, room, like, low, raw, Lf1.read(d, two, z, i, (same, more), hi))

def blank.if(b: Bool, +p: Nat, +w: Mm.Buffers, +lo: Nat, +e: {Nat.is_lt(p, lo) == b : Bool}, g: Gc.Le(lo, p) -> Lf1.IsZero(w, p)) -> Gc.Alt({Nat.is_lt(p, lo) == True{} : Bool}, Lf1.IsZero(w, p)):
  match b:
    case True{}:
      Inl{e}
    case False{}:
      Inr{g(K.lt.not(p, lo, e))}

def blank(n: Nat, +top: Nat, +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32, +k: Nat, +d: Mm.Buffers, +b: Nat, +q: Md.Rest, +us: List<&2, U32>, +d1: Mm.Buffers, +t24: {Nm.fits(Nu.n24(), top) == True{} : Bool}, +fits: Dp.CodeFits(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
  +may: {Hm.Steps.may(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins), most) == True{} : Bool}, +at: {Md.Steps(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins), most) == Md.On(Md.Load(d), b, q) : Md.Cfg}, +on: {Md.Load(d) == Some{Me.St{us, d1}} : Maybe<&2, Me.St>}, +w: Mm.Buffers, +size: Nat, +z: U32, +room: {Nm.fits(Nu.n30(), size) == True{} : Bool}, +like: Wa.Like(w, d, size, Wa.Asks()), +fine: Lf1.Fine(w, Nat.double(top), z),
  +hn: Gc.Le(n, Nat.mul(64n, Sl.Slice.size(Nat.double(top))))) -> Lf1.Blank(n, Sl.Slice.links(Nat.double(top)), w):
  match n:
    case 0n:
      Unit{}
    case 1n++i:
      +two = Nat.double(top)
      +f30 = Nm.fits.le(Nu.n30(), i, Nat.mul(64n, Sl.Slice.size(two)), K.lt.weak(i, Nat.mul(64n, Sl.Slice.size(two)), K.le.lt(i, Nat.mul(64n, Sl.Slice.size(two)), hn)), fine.small(w, two, z, fine))
      +fi = Nm.fits.more(Nu.n30(), 2n, i, f30)
      (blank.if(Nat.is_lt(i, Sl.Slice.links(two)), i, w, Sl.Slice.links(two), {==}, +h =>
        is.zero(w, d, size, two, z, i, room, like, fine, hn, Fn.lt.no(i, 128n, fi, {==}, K.le.trans(128n, Sl.Slice.links(two), i, K.le.add(128n, Nat.mul(32n, two)), h)), raw.at(top, linked, rounds, grows, ins, most, k, d, b, q, us, d1, t24, fits, may, at, on, i, fi, h))),
       blank(i, top, linked, rounds, grows, ins, most, k, d, b, q, us, d1, t24, fits, may, at, on, w, size, z, room, like, fine, K.lt.weak(i, Nat.mul(64n, Sl.Slice.size(two)), K.le.lt(i, Nat.mul(64n, Sl.Slice.size(two)), hn))))

def Behinds(+c: Rp.Source, +p: List<&2, Word(8n)>) -> Type:
  Sigma<&2, &1, Nat, top => Sigma<&2, &1, List<&2, U32>, linked => {p == Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)) : List<&2, Word(8n)>} & (
        @+i: List<&2, Word(8n)> -> @+rs: Md.Bytes() -> @+m: Word(64n) -> @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> -> (@+f: Nat -> @+oks: List<&2, Bool> -> {Nt.Program.run(f, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks) != Nt.End.wrong{} : Nt.End}) ->
          @+k: Nat -> @+d: Mm.Buffers -> @+b: Nat -> @+q: Md.Rest -> {Md.Steps(k, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == Md.On(Md.Load(d), b, q) : Md.Cfg} ->
          @+us: List<&2, U32> -> @+d1: Mm.Buffers -> {Md.Load(d) == Some{Me.St{us, d1}} : Maybe<&2, Me.St>} ->
          @+w: Mm.Buffers -> @+size: Nat -> @+z: U32 -> {Nm.fits(Nu.n30(), size) == True{} : Bool} -> Wa.Like(w, d, size, Wa.Asks()) -> Lf1.Fine(w, Nat.double(top), z) -> Lf1.Behind(w, Nat.double(top)))>>

# LEMMA
def behind(+c: Rp.Source, +ds: List<&2, Nat>, +p: List<&2, Word(8n)>, comp: Ss.CompiledProg(c, ds, p)) -> Behinds(c, p):
  Ss.with.compiled(Behinds(c, p), c, ds, p, comp,
    +regs => +top => +ps => +ls => +linked => +eregs => _ => +elinked => +at_turn => +at_alloc => +at_run => +body_alloc => +body_run => +ew => +hlim => +ht8 => +ht24 => +p1 => +p2 => +p3 => +f1 => +f2 => +env => +hbl =>
      (top, (linked, (ew,
        +i => +rs => +m => +grows => +rounds => ne => +k => +d => +b => +q => +at => +us => +d1 => +on => +w => +size => +z => +room => +like => +fine =>
          blank(Nat.mul(64n, Sl.Slice.size(Nat.double(top))), top, linked, rounds, grows, Con{i, rs}, Sv.Spirv.most(m), k, d, b, q, us, d1, ht24, hlim,
            St.run.may(c, ds, regs, top, ps, ls, linked, eregs, elinked, at_turn, at_alloc, at_run, body_alloc, body_run, hlim, ht8, ht24, p1, p2, p3, f1, f2, env, hbl, i, rs, m, grows, rounds, k, ne), at, on,
            w, size, z, room, like, fine, K.le.refl(Nat.mul(64n, Sl.Slice.size(Nat.double(top)))))))))
