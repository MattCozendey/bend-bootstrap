import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/low.bend as Lo
import ../../shared/word.bend as Wo
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St

# Linked instruction blocks in buffer 3
# =====================================
#
# Block(xs, n, m, pc, kc) decouples the instruction stream (starting at pc, +4 per instr)
# from its constant pool (starting at kc, +size(mx)+size(my) per instr).
# Every buffer-3-preserving step (Lows, writes to buffers 0/1/2) preserves Block via Same3.

def Mode.consts(mx: Cd.Mode, my: Cd.Mode) -> U32:
  U32.add(Cd.Mode.size(mx), Cd.Mode.size(my))

def Block(xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Cd.Instr{o, x, y, e, d}, rest}:
      +at = U32.sub(kc, pc)
      +mx = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(mx))
      +my = Cd.Ref.mode(y, a2)
      K.P2(De.Code(De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc),
        K.P2(De.Code(De.Link.words(Cd.Mode.words(mx, Cd.Mode.words(my, Nil{})), n, Nil{}), m, kc),
          Block(rest, n, m, U32.add(pc, 4), U32.add(kc, Mode.consts(mx, my)))))

# Universal buffer-3 preservation
# -------------------------------

def Same3(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  {Mm.Buffers.at(m2, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}

def same3.read(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, same: Same3(m, m2)) ->
  {Me.Read(m2, 3, i) == Me.Read(m, 3, i) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, d => Maybe.bind(&2, Mm.Buffer, U32, d, c => Me.Read.of(c, i)),
    Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), same)

def same3.write.made(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers, +d: Mm.Buffer,
  +hne: {U32.is_eq(3, b) == False{} : Bool},
  hm: K.P2({Me.Has(d, j) == True{} : Bool}, {W.Written(m, b, j, v, d) == m2 : Mm.Buffers})) -> Same3(m, m2):
  (_, em) = hm
  %em : Same3(m, _)
  W.with.other(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(v)), 3, hne)

def same3.write.of(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  +hne: {U32.is_eq(3, b) == False{} : Bool},
  w: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, d => Me.Write.of(m, b, j, v, d)) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Same3(m, m2):
  match a:
    case None{}:
      K.none.some(Mm.Buffers, Same3(m, m2), m2, w)
    case Some{+d}:
      same3.write.made(m, b, j, v, m2, d, hne, W.made(Me.Has(d, j), W.Written(m, b, j, v, d), m2, w))

def same3.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: {U32.is_eq(3, b) == False{} : Bool}) -> Same3(m, m2):
  same3.write.of(Mm.Buffers.at(m, b), m, b, j, v, m2, hne, w)

def same3.put.of(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +hne: {U32.is_eq(3, b) == False{} : Bool}, f: W.First(m, b, j, l0, h0, m2)) -> Same3(m, m2):
  (+c, f1) = f
  (w1, w2) = f1
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(c, 3), Mm.Buffers.at(m, 3),
    same3.write(c, b, U32.add(j, 1), h0, m2, w2, hne), same3.write(m, b, j, l0, c, w1, hne))

def same3.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  p: W.Put(m, b, j, l0, h0, m2), +hne: {U32.is_eq(3, b) == False{} : Bool}) -> Same3(m, m2):
  same3.put.of(m, b, j, l0, h0, m2, hne, W.first(m, b, j, l0, h0, m2, p))

def same3.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) -> Same3(m, m2):
  match vs l:
    case Nil{} e:
      %e : Same3(m, _)
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3),
        same3.low(rest, m1, m2, more), same3.write(m, 0, i, x, m1, w, {==}))

def code.same3(ws: List<&2, U32>, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +same: Same3(m, m2), h: De.Code(ws, m, pc)) -> De.Code(ws, m2, pc):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{a, b}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, pc), Me.Read(m, 3, pc), Some{w}, same3.read(m, m2, pc, same), a),
       code.same3(rest, m, m2, U32.add(pc, 1), same, b))

# LAW: any operation that leaves buffer 3 unchanged preserves Block
def block.same3(xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +same: Same3(m, m2), h: Block(xs, n, m, pc, kc)) -> Block(xs, n, m2, pc, kc):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest} Tuple{hc, Tuple{hk, hr}}:
      +at = U32.sub(kc, pc)
      +mx = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(mx))
      +my = Cd.Ref.mode(y, a2)
      (code.same3(De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, m2, pc, same, hc),
       (code.same3(De.Link.words(Cd.Mode.words(mx, Cd.Mode.words(my, Nil{})), n, Nil{}), m, m2, kc, same, hk),
        block.same3(rest, n, m, m2, U32.add(pc, 4), U32.add(kc, Mode.consts(mx, my)), same, hr)))

# Linking and Code slice splitting
# --------------------------------

def link.words.app(ws: List<&2, Cd.Word32>, n: Re.Nums, +r: List<&2, U32>) ->
  {De.Link.words(ws, n, r) == List.append(&2, U32, De.Link.words(ws, n, Nil{}), r) : List<&2, U32>}:
  match ws n:
    case Nil{} Re.Nums{_, _}:
      {==}
    case Con{+w, +rest} Re.Nums{+ps, +ls}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => Con{Lk.Word32.number(w, ps, ls), t},
        Lk.Words.link(rest, ps, ls, r), List.append(&2, U32, Lk.Words.link(rest, ps, ls, Nil{}), r),
        link.words.app(rest, Re.Nums{ps, ls}, r))

def link.append(ws: List<&2, Cd.Word32>, +rs: List<&2, Cd.Word32>, n: Re.Nums, +tl: List<&2, U32>) ->
  {De.Link.words(List.append(&2, Cd.Word32, ws, rs), n, tl) == De.Link.words(ws, n, De.Link.words(rs, n, tl)) : List<&2, U32>}:
  match ws n:
    case Nil{} Re.Nums{_, _}:
      {==}
    case Con{+w, +rest} Re.Nums{+ps, +ls}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => Con{Lk.Word32.number(w, ps, ls), t},
        Lk.Words.link(List.append(&2, Cd.Word32, rest, rs), ps, ls, tl), Lk.Words.link(rest, ps, ls, Lk.Words.link(rs, ps, ls, tl)),
        link.append(rest, rs, Re.Nums{ps, ls}, tl))

def link.len(ws: List<&2, Cd.Word32>, n: Re.Nums, +r: List<&2, U32>) ->
  {List.length(&2, U32, De.Link.words(ws, n, r)) == Nat.add(List.length(&2, Cd.Word32, ws), List.length(&2, U32, r)) : Nat}:
  match ws n:
    case Nil{} Re.Nums{_, _}:
      {==}
    case Con{_, +rest} Re.Nums{+ps, +ls}:
      Equal.cong(Nat, Nat, k => 1n+k,
        List.length(&2, U32, Lk.Words.link(rest, ps, ls, r)), Nat.add(List.length(&2, Cd.Word32, rest), List.length(&2, U32, r)),
        link.len(rest, Re.Nums{ps, ls}, r))

def u32.add.zero(+pc: U32) -> {U32.add(pc, 0) == pc : U32}:
  Gr.eq([], [pc], Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.v{0n}, {==})

def u32.add.succ(+pc: U32, +k: Nat) -> {U32.add(U32.add(pc, 1), U32.from_nat(k)) == U32.add(pc, U32.from_nat(1n+k)) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(U32.add(pc, 1), _) == U32.add(pc, U32.from_nat(1n+k)) : U32}
  %Equal.sym(U32, U32.from_nat(1n+k), Gr.U(1n+k), N.u32.from(1n+k)) : {U32.add(U32.add(pc, 1), Gr.U(k)) == U32.add(pc, _) : U32}
  Gr.eq([k], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, {==})

def code.split.of(+w: U32, +rest: List<&2, U32>, +b: List<&2, U32>, +m: Mm.Buffers, +pc: U32,
  h0: F.At(m, 3, pc, w), r: K.P2(De.Code(rest, m, U32.add(pc, 1)), De.Code(b, m, U32.add(U32.add(pc, 1), U32.from_nat(List.length(&2, U32, rest)))))) ->
  K.P2(De.Code(Con{w, rest}, m, pc), De.Code(b, m, U32.add(pc, U32.from_nat(1n+List.length(&2, U32, rest))))):
  (ra, rb) = r
  ((h0, ra), (%u32.add.succ(pc, List.length(&2, U32, rest)) : De.Code(b, m, _); rb))

def code.split(a: List<&2, U32>, +b: List<&2, U32>, +m: Mm.Buffers, +pc: U32, h: De.Code(List.append(&2, U32, a, b), m, pc)) ->
  K.P2(De.Code(a, m, pc), De.Code(b, m, U32.add(pc, U32.from_nat(List.length(&2, U32, a))))):
  match a h:
    case Nil{} h0:
      (Unit{}, (%Equal.sym(U32, U32.add(pc, 0), pc, u32.add.zero(pc)) : De.Code(b, m, _); h0))
    case Con{+w, +rest} Tuple{h0, h1}:
      code.split.of(w, rest, b, m, pc, h0, code.split(rest, b, m, U32.add(pc, 1), h1))

# Ref -> O.Arg helpers
# --------------------

def u32.sub.cancel(+pc: U32, +kc: U32) -> {U32.add(pc, U32.sub(kc, pc)) == kc : U32}:
  Gr.eq([], [pc, kc], Gr.G.a{Gr.G.v{0n}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{0n}}}, Gr.G.v{1n}, {==})

def u32.sub.cancel.off(+pc: U32, +kc: U32, +s: U32) -> {U32.add(pc, U32.add(U32.sub(kc, pc), s)) == U32.add(kc, s) : U32}:
  Gr.eq([], [pc, kc, s], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.s{Gr.G.v{1n}, Gr.G.v{0n}}, Gr.G.v{2n}}}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}, {==})

# Ref.any{} reads pc+0 and pc+1 from buffer 3, already guaranteed by the 4-word instruction slice
def any.arg(+w0: U32, +w1: U32, +w2: U32, +w3: U32, +m: Mm.Buffers, +e: U32, +pc: U32, +fp: U32,
  hc: De.Code([w0, w1, w2, w3], m, pc)) ->
  O.Arg(O.Mode.const{}, 0, e, pc, fp, m, w0, w1):
  (h0, hc1) = hc
  (h1, _) = hc1
  (%Equal.sym(U32, U32.add(pc, 0), pc, u32.add.zero(pc)) : F.At(m, 3, _, w0); h0,
   %Equal.sym(U32, U32.add(U32.add(pc, 0), 1), U32.add(pc, 1), Equal.cong(U32, U32, x => U32.add(x, 1), U32.add(pc, 0), pc, u32.add.zero(pc))) : F.At(m, 3, _, w1); h1)

# Ref.const{lo, hi} at offset `at` with `pc + at == kc` reads from buffer 3 at kc and kc+1
def const.arg(+lo: Cd.Word32, +hi: Cd.Word32, +rest: List<&2, U32>, +n: Re.Nums, +m: Mm.Buffers, +at: U32, +e: U32, +pc: U32, +fp: U32, +kc: U32,
  +eq: {U32.add(pc, at) == kc : U32},
  hk: De.Code(De.Link.words([lo, hi], n, rest), m, kc)) ->
  O.Arg(O.Mode.const{}, at, e, pc, fp, m, Re.Number(n, lo), Re.Number(n, hi)):
  match n hk:
    case Re.Nums{+ps, +ls} Tuple{h0, Tuple{h1, _}}:
      (%Equal.sym(U32, U32.add(pc, at), kc, eq) : F.At(m, 3, _, Lk.Word32.number(lo, ps, ls)); h0,
       %Equal.sym(U32, U32.add(pc, at), kc, eq) : F.At(m, 3, U32.add(_, 1), Lk.Word32.number(hi, ps, ls)); h1)

# Local operand from St.Words
def local.arg.of(+k: Nat, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +w: Nt.Wd, +e: U32, +pc: U32, h: St.Has(n, w, m, 0, Nat.add(k, fp))) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, r => K.P2(Re.Is(n, w, l, r), O.Arg(O.Mode.local{}, U32.from_nat(k), e, pc, U32.from_nat(fp), m, l, r))>>:
  (+l, h1) = h
  (+r, h2) = h1
  (hr, hholds) = h2
  (l, (r, (hr, (%St.at.place(k, fp) : O.Two(m, 0, _, l, r); hholds))))

def local.arg(ls: List<&2, Nt.Wd>, +k: Nat, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +w: Nt.Wd, +e: U32, +pc: U32,
  h: St.Words(ls, n, m, 0, fp), hg: {List.get(&2, Nt.Wd, ls, k) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, r => K.P2(Re.Is(n, w, l, r), O.Arg(O.Mode.local{}, U32.from_nat(k), e, pc, U32.from_nat(fp), m, l, r))>>:
  local.arg.of(k, n, m, fp, w, e, pc, St.word.get(ls, k, n, m, 0, fp, w, h, hg))

# Register operand from St.Words(gs, ..., 8n)
def reg.arg.of(+k: Nat, +n: Re.Nums, +m: Mm.Buffers, +w: Nt.Wd, +e: U32, +pc: U32, +fp: U32, h: St.Has(n, w, m, 0, Nat.add(k, 8n))) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, r => K.P2(Re.Is(n, w, l, r), O.Arg(O.Mode.reg{}, U32.add(8, U32.from_nat(k)), e, pc, fp, m, l, r))>>:
  (+l, h1) = h
  (+r, h2) = h1
  (hr, hholds) = h2
  +ea = {(%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(U32.add(8, _), 0) == U32.from_nat(Nat.add(k, 8n)) : U32};
    %Equal.sym(U32, U32.from_nat(Nat.add(k, 8n)), Gr.U(Nat.add(k, 8n)), N.u32.from(Nat.add(k, 8n))) : {U32.add(U32.add(8, Gr.U(k)), 0) == _ : U32};
    Gr.eq([k], [], Gr.G.a{Gr.G.a{Gr.G.k{8}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.k{8n}}}, {==})) :
    {U32.add(U32.add(8, U32.from_nat(k)), 0) == U32.from_nat(Nat.add(k, 8n)) : U32}}
  (l, (r, (hr, (%Equal.sym(U32, U32.add(U32.add(8, U32.from_nat(k)), 0), U32.from_nat(Nat.add(k, 8n)), ea) : O.Two(m, 0, O.Left(_, 1n), l, r); hholds))))

def reg.arg(gs: List<&2, Nt.Wd>, +k: Nat, +n: Re.Nums, +m: Mm.Buffers, +w: Nt.Wd, +e: U32, +pc: U32, +fp: U32,
  h: St.Words(gs, n, m, 0, 8n), hg: {List.get(&2, Nt.Wd, gs, k) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, r => K.P2(Re.Is(n, w, l, r), O.Arg(O.Mode.reg{}, U32.add(8, U32.from_nat(k)), e, pc, fp, m, l, r))>>:
  reg.arg.of(k, n, m, w, e, pc, fp, St.word.get(gs, k, n, m, 0, 8n, w, h, hg))

# Constant Ref: every Wd.ref(w) is a Ref.const
def wd.ref.is_const(w: Nt.Wd) -> Sigma<&2, &2, Cd.Word32, wl => Sigma<&2, &2, Cd.Word32, wh => {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}>>:
  match w:
    case Nt.Wd.ptr{t, d, a, u}:
      (Cd.Word32.k{Cd.Low8(a)}, (Cd.Ptr.high(t, d, u), {==}))
    case Nt.Wd.ctor{k}:
      (Cd.Word32.k{0}, (Cd.Word32.high{k, 16}, {==}))
    case Nt.Wd.odd{k}:
      (Cd.Word32.k{0}, (Cd.Word32.high{k, 0}, {==}))
    case Nt.Wd.lab{k}:
      (Cd.Word32.label{k}, (Cd.Word32.k{Wo.High(Wo.Kind.lab(), 16)}, {==}))
    case Nt.Wd.rfl{}:
      (Cd.Word32.k{0}, (Cd.Word32.k{Wo.High(Wo.Kind.rfl(), 16)}, {==}))
    case Nt.Wd.opq{}:
      (Cd.Word32.k{0}, (Cd.Word32.k{Wo.High(Wo.Kind.opq(), 0)}, {==}))
    case Nt.Wd.nil{}:
      (Cd.Word32.k{0}, (Cd.Word32.k{Wo.High(Wo.Kind.nil(), 0)}, {==}))
    case Nt.Wd.nat{n}:
      (Cd.Word32.k{U32.from_nat(n)}, (Cd.Word32.k{Wo.High(Wo.Kind.nat(), 16)}, {==}))
    case Nt.Wd.word{+n, w0}:
      (Cd.Word32.k{U32{Sd.Word.resize(n, 32n, w0)}}, (Cd.Word32.k{Wo.High(Wo.Kind.word(n), 16)}, {==}))
    case Nt.Wd.u32{w0}:
      (Cd.Word32.k{U32{w0}}, (Cd.Word32.k{Wo.High(Wo.Kind.u32(), 16)}, {==}))
    case Nt.Wd.fun{f}:
      (Cd.Word32.fn{f}, (Cd.Word32.k{Wo.High(Wo.Kind.fun(), 0)}, {==}))
    case Nt.Wd.exp{f}:
      (Cd.Word32.fn{f}, (Cd.Word32.k{Wo.High(Wo.Kind.exp(), 0)}, {==}))
    case Nt.Wd.none{}:
      (Cd.Word32.k{4294967295}, (Cd.Word32.k{4294967295}, {==}))
    case Nt.Wd.hdr{n, f}:
      (Cd.Word32.fn{f}, (Cd.Word32.k{Wo.High.hdr(n)}, {==}))
    case Nt.Wd.fwd{a}:
      (Cd.Word32.k{Cd.Low8(a)}, (Cd.Word32.k{Wo.High(Wo.Kind.fwd(), 0)}, {==}))
    case Nt.Wd.adr{+a}:
      (Cd.Word32.k{U32.shln(U32.from_nat(a), 3n)}, (Cd.Word32.k{U32.shrn(U32.from_nat(a), 29n)}, {==}))
    case Nt.Wd.num{n}:
      (Cd.Word32.k{U32.from_nat(n)}, (Cd.Word32.k{0}, {==}))
    case Nt.Wd.slot{a, n}:
      (Cd.Word32.k{Cd.Low8(a)}, (Cd.Word32.k{U32.from_nat(n)}, {==}))
    case Nt.Wd.arr{a, s, k, u}:
      (Cd.Word32.k{Cd.Low8(a)}, (Cd.Word32.k{Wo.High(U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k))), Bool.pick(U32, u, 80, 16))}, {==}))
    case Nt.Wd.raw{_}:
      (Cd.Word32.k{0}, (Cd.Word32.k{0}, {==}))
    case Nt.Wd.flat{_, _}:
      (Cd.Word32.k{0}, (Cd.Word32.k{0}, {==}))

def whole.const.of(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +m: Mm.Buffers, +at: U32, +e: U32, +pc: U32, +fp: U32, +kc: U32, +rest: List<&2, U32>,
  +eq: {U32.add(pc, at) == kc : U32},
  hw: Re.Whole(n, w, lo, hi),
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(Cd.Wd.ref(w), at), Nil{}), n, rest), m, kc),
  hc: Sigma<&2, &2, Cd.Word32, wl => Sigma<&2, &2, Cd.Word32, wh => {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}>>) ->
  O.Arg(O.Mode.const{}, at, e, pc, fp, m, lo, hi):
  (_, (elo, ehi)) = hw
  (+wl, hc1) = hc
  (+wh, +er) = hc1
  +el = {(%er : {lo == Re.Lo(n, _) : U32}; elo) : {lo == Re.Number(n, wl) : U32}}
  +eh = {(%er : {hi == Re.Hi(n, _) : U32}; ehi) : {hi == Re.Number(n, wh) : U32}}
  +hk0 = {(%er : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(_, at), Nil{}), n, rest), m, kc); hk) : De.Code(De.Link.words([wl, wh], n, rest), m, kc)}
  %Equal.sym(U32, lo, Re.Number(n, wl), el) : O.Arg(O.Mode.const{}, at, e, pc, fp, m, _, hi)
  %Equal.sym(U32, hi, Re.Number(n, wh), eh) : O.Arg(O.Mode.const{}, at, e, pc, fp, m, Re.Number(n, wl), _)
  const.arg(wl, wh, rest, n, m, at, e, pc, fp, kc, eq, hk0)

def whole.const(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +m: Mm.Buffers, +at: U32, +e: U32, +pc: U32, +fp: U32, +kc: U32, +rest: List<&2, U32>,
  +eq: {U32.add(pc, at) == kc : U32},
  hw: Re.Whole(n, w, lo, hi),
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(Cd.Wd.ref(w), at), Nil{}), n, rest), m, kc)) ->
  O.Arg(O.Mode.const{}, at, e, pc, fp, m, lo, hi):
  whole.const.of(n, w, lo, hi, m, at, e, pc, fp, kc, rest, eq, hw, hk, wd.ref.is_const(w))
