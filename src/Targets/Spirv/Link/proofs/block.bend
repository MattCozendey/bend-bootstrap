import Base
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may.bend as My
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/host/low.bend as Lo
import ../../../shared/word.bend as Wo
import ../../Code/impl.bend as Cd
import ../../Build/group.bend as Bg
import ../impl.bend as Lk
import ./buffers.bend as Bf
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St
import ../../../../Shared/proofs/nums.bend as Nu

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
      K.P2(De.Code(De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e, d, Nil{}), n, Nil{}), m, pc),
        K.P2(De.Code(De.Link.words(Re.Pool(n, x, Re.Pool(n, y, Nil{})), n, Nil{}), m, kc),
          Block(rest, n, m, U32.add(pc, 4), U32.add(kc, Mode.consts(mx, my)))))

# an operation that is no jump has no mark
def op.same(d: Cd.Word32, +o: Ma.Op, +z: Bool, e: {Bg.Op.mark(o, z) == o : Ma.Op}) -> {Bg.Op.to(o, d, z) == o : Ma.Op}:
  match d:
    case Cd.Word32.k{_}: {==}
    case Cd.Word32.label{_}: {==}
    case Cd.Word32.high{_, _}: {==}
    case Cd.Word32.fn{Nt.Fn.rt{_}}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}}: e

# Universal buffer-3 preservation
# -------------------------------

def Same3(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  Bf.Same(m, m2, 3)

def same3.read(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, same: Same3(m, m2)) ->
  {Me.Read(m2, 3, i) == Me.Read(m, 3, i) : Maybe<&2, U32>}:
  Bf.read(m, m2, i, 3, same)

def same3.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: {U32.is_eq(3, b) == False{} : Bool}) -> Same3(m, m2):
  Bf.write(m, b, j, v, m2, 3, w, hne)

def same3.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  p: W.Put(m, b, j, l0, h0, m2), +hne: {U32.is_eq(3, b) == False{} : Bool}) -> Same3(m, m2):
  Bf.put(m, b, j, l0, h0, m2, 3, p, hne)

def same3.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) -> Same3(m, m2):
  Bf.low(vs, m, m2, 3, {==}, l)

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
      (code.same3(De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e, d, Nil{}), n, Nil{}), m, m2, pc, same, hc),
       (code.same3(De.Link.words(Re.Pool(n, x, Re.Pool(n, y, Nil{})), n, Nil{}), m, m2, kc, same, hk),
        block.same3(rest, n, m, m2, U32.add(pc, 4), U32.add(kc, Mode.consts(mx, my)), same, hr)))

# Linking and Code slice splitting
# --------------------------------

def link.words.app(ws: List<&2, Cd.Word32>, n: Re.Nums, +r: List<&2, U32>) ->
  {De.Link.words(ws, n, r) == List.append(&2, U32, De.Link.words(ws, n, Nil{}), r) : List<&2, U32>}:
  match ws n:
    case Nil{} Re.Nums{_, _, _}:
      {==}
    case Con{+w, +rest} Re.Nums{+ps, +ls, +ms}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => Con{Lk.Word32.number(w, ps, ls), t},
        Lk.Words.link(rest, ps, ls, r), List.append(&2, U32, Lk.Words.link(rest, ps, ls, Nil{}), r),
        link.words.app(rest, Re.Nums{ps, ls, ms}, r))

def link.append(ws: List<&2, Cd.Word32>, +rs: List<&2, Cd.Word32>, n: Re.Nums, +tl: List<&2, U32>) ->
  {De.Link.words(List.append(&2, Cd.Word32, ws, rs), n, tl) == De.Link.words(ws, n, De.Link.words(rs, n, tl)) : List<&2, U32>}:
  match ws n:
    case Nil{} Re.Nums{_, _, _}:
      {==}
    case Con{+w, +rest} Re.Nums{+ps, +ls, +ms}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => Con{Lk.Word32.number(w, ps, ls), t},
        Lk.Words.link(List.append(&2, Cd.Word32, rest, rs), ps, ls, tl), Lk.Words.link(rest, ps, ls, Lk.Words.link(rs, ps, ls, tl)),
        link.append(rest, rs, Re.Nums{ps, ls, ms}, tl))

def link.len(ws: List<&2, Cd.Word32>, n: Re.Nums, +r: List<&2, U32>) ->
  {List.length(&2, U32, De.Link.words(ws, n, r)) == Nat.add(List.length(&2, Cd.Word32, ws), List.length(&2, U32, r)) : Nat}:
  match ws n:
    case Nil{} Re.Nums{_, _, _}:
      {==}
    case Con{_, +rest} Re.Nums{+ps, +ls, +ms}:
      Equal.cong(Nat, Nat, k => 1n+k,
        List.length(&2, U32, Lk.Words.link(rest, ps, ls, r)), Nat.add(List.length(&2, Cd.Word32, rest), List.length(&2, U32, r)),
        link.len(rest, Re.Nums{ps, ls, ms}, r))

def pool.app(r: Cd.Ref, +n: Re.Nums, +tl: List<&2, Cd.Word32>) -> {Re.Pool(n, r, tl) == List.append(&2, Cd.Word32, Re.Pool(n, r, Nil{}), tl) : List<&2, Cd.Word32>}:
  match r:
    case Cd.Ref.const{_, _}: {==}
    case Cd.Ref.local{_}: {==}
    case Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.reg{_}: {==}
    case Cd.Ref.any{}: {==}

def pool.len(r: Cd.Ref, +at: U32, +n: Re.Nums, +tl: List<&2, Cd.Word32>) ->
  {U32.from_nat(List.length(&2, Cd.Word32, Re.Pool(n, r, tl))) == U32.add(Cd.Mode.size(Cd.Ref.mode(r, at)), U32.from_nat(List.length(&2, Cd.Word32, tl))) : U32}:
  match r:
    case Cd.Ref.local{_}:
      %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, tl)), Gr.U(List.length(&2, Cd.Word32, tl)), N.u32.from(List.length(&2, Cd.Word32, tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([List.length(&2, Cd.Word32, tl)], [], Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, {==})
    case Cd.Ref.const{_, _}:
      %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, tl)), Gr.U(List.length(&2, Cd.Word32, tl)), N.u32.from(List.length(&2, Cd.Word32, tl))) :
        {U32.from_nat(2n+List.length(&2, Cd.Word32, tl)) == U32.add(2, _) : U32}
      %Equal.sym(U32, U32.from_nat(2n+List.length(&2, Cd.Word32, tl)), Gr.U(2n+List.length(&2, Cd.Word32, tl)), N.u32.from(2n+List.length(&2, Cd.Word32, tl))) :
        {_ == U32.add(2, Gr.U(List.length(&2, Cd.Word32, tl))) : U32}
      Gr.eq([List.length(&2, Cd.Word32, tl)], [], Gr.G.n{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.k{2}, Gr.G.n{Li.E.v{0n}}}, {==})
    case Cd.Ref.cell{_, _}:
      %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, tl)), Gr.U(List.length(&2, Cd.Word32, tl)), N.u32.from(List.length(&2, Cd.Word32, tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([List.length(&2, Cd.Word32, tl)], [], Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, {==})
    case Cd.Ref.reg{_}:
      %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, tl)), Gr.U(List.length(&2, Cd.Word32, tl)), N.u32.from(List.length(&2, Cd.Word32, tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([List.length(&2, Cd.Word32, tl)], [], Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, {==})
    case Cd.Ref.any{}:
      %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, tl)), Gr.U(List.length(&2, Cd.Word32, tl)), N.u32.from(List.length(&2, Cd.Word32, tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([List.length(&2, Cd.Word32, tl)], [], Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, {==})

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
      (Unit{}, (%Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc)) : De.Code(b, m, _); h0))
    case Con{+w, +rest} Tuple{h0, h1}:
      code.split.of(w, rest, b, m, pc, h0, code.split(rest, b, m, U32.add(pc, 1), h1))

# Ref -> O.Arg helpers
# --------------------

def u32.sub.cancel(+pc: U32, +kc: U32) -> {U32.add(pc, U32.sub(kc, pc)) == kc : U32}:
  Gr.eq([], [pc, kc], Gr.G.a{Gr.G.v{0n}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{0n}}}, Gr.G.v{1n}, {==})

def u32.sub.cancel.off(+pc: U32, +kc: U32, +s: U32) -> {U32.add(pc, U32.add(U32.sub(kc, pc), s)) == U32.add(kc, s) : U32}:
  Gr.eq([], [pc, kc, s], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.s{Gr.G.v{1n}, Gr.G.v{0n}}, Gr.G.v{2n}}}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}, {==})

# Ref.any{} reads pc+0 and pc+1 from buffer 3, already guaranteed by the 4-word instruction slice
def any.arg(+two: U32, +w0: U32, +w1: U32, +w2: U32, +w3: U32, +m: Mm.Buffers, +e: U32, +pc: U32, +fp: U32,
  hc: De.Code([w0, w1, w2, w3], m, pc)) ->
  O.Arg(O.Mode.const{}, two, 0, e, pc, fp, m, w0, w1):
  (h0, hc1) = hc
  (h1, _) = hc1
  (%Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc)) : F.At(m, 3, _, w0); h0,
   %Equal.sym(U32, U32.add(U32.add(pc, 0), 1), U32.add(pc, 1), Equal.cong(U32, U32, x => U32.add(x, 1), U32.add(pc, 0), pc, H.u32.add.zero(pc))) : F.At(m, 3, _, w1); h1)

# Ref.const{lo, hi} at offset `at` with `pc + at == kc` reads from buffer 3 at kc and kc+1
def const.arg(+two: U32, +lo: Cd.Word32, +hi: Cd.Word32, +rest: List<&2, U32>, +n: Re.Nums, +m: Mm.Buffers, +at: U32, +e: U32, +pc: U32, +fp: U32, +kc: U32,
  +eq: {U32.add(pc, at) == kc : U32},
  hk: De.Code(De.Link.words([lo, hi], n, rest), m, kc)) ->
  O.Arg(O.Mode.const{}, two, at, e, pc, fp, m, Re.Number(n, lo), Re.Number(n, hi)):
  match n hk:
    case Re.Nums{+ps, +ls, +ms} Tuple{h0, Tuple{h1, _}}:
      (%Equal.sym(U32, U32.add(pc, at), kc, eq) : F.At(m, 3, _, Lk.Word32.number(lo, ps, ls)); h0,
       %Equal.sym(U32, U32.add(pc, at), kc, eq) : F.At(m, 3, U32.add(_, 1), Lk.Word32.number(hi, ps, ls)); h1)

# Local operand from St.Words
def local.arg.of(+two: U32, +k: Nat, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +w: Nt.Wd, +e: U32, +pc: U32, h: St.Has(n, w, m, 0, Nat.add(k, fp)), ok: My.Yes(My.Loads.in(two, St.At(Nat.add(k, fp))))) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, r => K.P2(Re.Is(n, w, l, r), O.Arg(O.Mode.local{}, two, U32.from_nat(k), e, pc, U32.from_nat(fp), m, l, r))>>:
  (+l, h1) = h
  (+r, h2) = h1
  (hr, hholds) = h2
  (l, (r, (hr, ((%St.at.place(k, fp) : My.Yes(My.Loads.in(two, _)); ok), (%St.at.place(k, fp) : O.Two(m, 0, _, l, r); hholds)))))

def local.arg(+two: U32, ls: List<&2, Nt.Wd>, +k: Nat, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +w: Nt.Wd, +e: U32, +pc: U32,
  h: St.Words(ls, n, m, 0, fp), hg: {List.get(&2, Nt.Wd, ls, k) == Some{w} : Maybe<&2, Nt.Wd>}, ok: My.Yes(My.Loads.in(two, St.At(Nat.add(k, fp))))) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, r => K.P2(Re.Is(n, w, l, r), O.Arg(O.Mode.local{}, two, U32.from_nat(k), e, pc, U32.from_nat(fp), m, l, r))>>:
  local.arg.of(two, k, n, m, fp, w, e, pc, St.word.get(ls, k, n, m, 0, fp, w, h, hg), ok)

# Register operand from St.Words(gs, ..., 8n)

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
      (Cd.Word32.k{U32{Sd.Word.resize(n, Nu.n32(), w0)}}, (Cd.Word32.k{Wo.High(Wo.Kind.word(n), 16)}, {==}))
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
      (Cd.Word32.k{U32.shln(U32.from_nat(a), 3n)}, (Cd.Word32.k{U32.shrn(U32.from_nat(a), Nu.n29())}, {==}))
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

