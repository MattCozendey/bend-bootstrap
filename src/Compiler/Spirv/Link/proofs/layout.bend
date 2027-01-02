import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../../../Shared/proofs/lin.bend as L
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ./decode.bend as De
import ./block.bend as Bl
import ./nums.bend as Ln

# Code-buffer layout: Instrs.words, Out.body, and Bodies.link
# ===========================================================
#
# Extracts Bl.Block from linked Instrs.words and Out.body, and extracts every body's linked
# De.Code slice from Bodies.link at its exact Places.of offset.

# List / linking helpers
# ----------------------

def link.len.nil(+ws: List<&2, Cd.Word32>, +n: Re.Nums) ->
  {List.length(&2, U32, De.Link.words(ws, n, Nil{})) == List.length(&2, Cd.Word32, ws) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, De.Link.words(ws, n, Nil{})),
    Nat.add(List.length(&2, Cd.Word32, ws), 0n), List.length(&2, Cd.Word32, ws),
    Bl.link.len(ws, n, Nil{}), K.add.zero(List.length(&2, Cd.Word32, ws)))

def modes.instr.len(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32) ->
  {List.length(&2, Cd.Word32, Cd.Modes.instr(mx, my, o, e, d, Nil{})) == 4n : Nat}:
  match mx my:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      {==}

def mode.words.len(r: Cd.Ref, +at: U32, +tl: List<&2, Cd.Word32>) ->
  {U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(r, at), tl))) == U32.add(Cd.Mode.size(Cd.Ref.mode(r, at)), U32.from_nat(List.length(&2, Cd.Word32, tl))) : U32}:
  match r:
    case Cd.Ref.local{_}:
      %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, tl)), Gr.U(List.length(&2, Cd.Word32, tl)), N.u32.from(List.length(&2, Cd.Word32, tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([List.length(&2, Cd.Word32, tl)], [], Gr.G.n{L.V{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{L.V{0n}}}, {==})
    case Cd.Ref.const{_, _}:
      %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, tl)), Gr.U(List.length(&2, Cd.Word32, tl)), N.u32.from(List.length(&2, Cd.Word32, tl))) :
        {U32.from_nat(2n+List.length(&2, Cd.Word32, tl)) == U32.add(2, _) : U32}
      %Equal.sym(U32, U32.from_nat(2n+List.length(&2, Cd.Word32, tl)), Gr.U(2n+List.length(&2, Cd.Word32, tl)), N.u32.from(2n+List.length(&2, Cd.Word32, tl))) :
        {_ == U32.add(2, Gr.U(List.length(&2, Cd.Word32, tl))) : U32}
      Gr.eq([List.length(&2, Cd.Word32, tl)], [], Gr.G.n{L.P{L.C{2n}, L.V{0n}}}, Gr.G.a{Gr.G.k{2}, Gr.G.n{L.V{0n}}}, {==})
    case Cd.Ref.cell{_, _}:
      %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, tl)), Gr.U(List.length(&2, Cd.Word32, tl)), N.u32.from(List.length(&2, Cd.Word32, tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([List.length(&2, Cd.Word32, tl)], [], Gr.G.n{L.V{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{L.V{0n}}}, {==})
    case Cd.Ref.reg{_}:
      %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, tl)), Gr.U(List.length(&2, Cd.Word32, tl)), N.u32.from(List.length(&2, Cd.Word32, tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([List.length(&2, Cd.Word32, tl)], [], Gr.G.n{L.V{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{L.V{0n}}}, {==})
    case Cd.Ref.any{}:
      %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, tl)), Gr.U(List.length(&2, Cd.Word32, tl)), N.u32.from(List.length(&2, Cd.Word32, tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([List.length(&2, Cd.Word32, tl)], [], Gr.G.n{L.V{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{L.V{0n}}}, {==})

def four.u32(+k: Nat) -> {U32.shln(U32.from_nat(k), 2n) == Gr.U(Q.times2(2n, k)) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.shln(_, 2n) == Gr.U(Q.times2(2n, k)) : U32}
  Nu.left(2n, k)

def four.succ(+k: Nat) -> {U32.shln(U32.from_nat(1n+k), 2n) == U32.add(4, U32.shln(U32.from_nat(k), 2n)) : U32}:
  %Equal.sym(U32, U32.shln(U32.from_nat(1n+k), 2n), Gr.U(Q.times2(2n, 1n+k)), four.u32(1n+k)) : {_ == U32.add(4, U32.shln(U32.from_nat(k), 2n)) : U32}
  %Equal.sym(U32, U32.shln(U32.from_nat(k), 2n), Gr.U(Q.times2(2n, k)), four.u32(k)) : {Gr.U(Q.times2(2n, 1n+k)) == U32.add(4, _) : U32}
  %Q.times2.out(1n, 1n+k) : {Gr.U(_) == U32.add(4, Gr.U(Q.times2(2n, k))) : U32}
  %Q.times2.out(0n, 1n+k) : {Gr.U(Nat.double(_)) == U32.add(4, Gr.U(Q.times2(2n, k))) : U32}
  %Q.times2.out(1n, k) : {Gr.U(Nat.double(Nat.double(1n+k))) == U32.add(4, Gr.U(_)) : U32}
  %Q.times2.out(0n, k) : {Gr.U(Nat.double(Nat.double(1n+k))) == U32.add(4, Gr.U(Nat.double(_))) : U32}
  Gr.eq([Nat.double(Nat.double(k))], [], Gr.G.n{L.P{L.C{4n}, L.V{0n}}}, Gr.G.a{Gr.G.k{4}, Gr.G.n{L.V{0n}}}, {==})

def instrs.block.after(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32},
  +efour: {U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n) == U32.add(4, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)) : U32},
  hins: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc),
  ih: K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), ks)), n, Nil{}), m, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n))),
    Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, 4), U32.sub(U32.add(U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at))), Cd.Mode.size(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))))), 4))))) ->
  K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))),
    Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, U32.add(pc, at))):
  (hks2, hbrest) = ih
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +mw = Cd.Mode.words(mx, Cd.Mode.words(my, Nil{}))
  +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
  +epc4 : {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)) == U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)) : U32} =
    (%Equal.sym(U32, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.add(4, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)), efour) :
      {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)) == U32.add(pc, _) : U32};
     Gr.eq([], [pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)],
       Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, {==}))
  +hks2a = {(%epc4 : De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks2), n, Nil{}), m, _); hks2) :
    De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks2), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)))}
  +hks2b = {(%Equal.trans(List<&2, U32>, De.Link.words(List.reverse(&2, Cd.Word32, ks2), n, Nil{}),
      De.Link.words(List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks), mw), n, Nil{}),
      List.append(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), De.Link.words(mw, n, Nil{})),
      Equal.cong(List<&2, Cd.Word32>, List<&2, U32>, zs => De.Link.words(zs, n, Nil{}), List.reverse(&2, Cd.Word32, ks2), List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks), mw), Equal.trans(List<&2, Cd.Word32>, List.reverse.go(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, mw, ks), Nil{}), List.reverse.go(&2, Cd.Word32, ks, List.append(&2, Cd.Word32, mw, Nil{})), List.append(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, ks, Nil{}), mw), K.rev.rev(Cd.Word32, mw, ks, Nil{}), Equal.trans(List<&2, Cd.Word32>, List.reverse.go(&2, Cd.Word32, ks, List.append(&2, Cd.Word32, mw, Nil{})), List.reverse.go(&2, Cd.Word32, ks, mw), List.append(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, ks, Nil{}), mw), Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs2 => List.reverse.go(&2, Cd.Word32, ks, zs2), List.append(&2, Cd.Word32, mw, Nil{}), mw, K.app.nil(Cd.Word32, mw)), Equal.sym(List<&2, Cd.Word32>, List.append(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, ks, Nil{}), mw), List.reverse.go(&2, Cd.Word32, ks, mw), K.rev.app(Cd.Word32, ks, Nil{}, mw))))),
      Equal.trans(List<&2, U32>, De.Link.words(List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks), mw), n, Nil{}),
        De.Link.words(List.reverse(&2, Cd.Word32, ks), n, De.Link.words(mw, n, Nil{})),
        List.append(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), De.Link.words(mw, n, Nil{})),
        Bl.link.append(List.reverse(&2, Cd.Word32, ks), mw, n, Nil{}),
        Bl.link.words.app(List.reverse(&2, Cd.Word32, ks), n, De.Link.words(mw, n, Nil{})))) :
    De.Code(_, m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))); hks2a) :
    De.Code(List.append(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), De.Link.words(mw, n, Nil{})), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)))}
  {\{Tuple: hks => hmw0 => (+mx2 = Cd.Ref.mode(x, at); +a22 = U32.add(at, Cd.Mode.size(mx2)); +my2 = Cd.Ref.mode(y, a22); +mw2 = Cd.Mode.words(mx2, Cd.Mode.words(my2, Nil{})); +at2 = U32.sub(U32.add(a22, Cd.Mode.size(my2)), 4); +elenk : {List.length(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})) == List.length(&2, Cd.Word32, ks) : Nat} = Equal.trans(Nat, List.length(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})), List.length(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks)), List.length(&2, Cd.Word32, ks), link.len.nil(List.reverse(&2, Cd.Word32, ks), n), Equal.trans(Nat, List.length(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, ks, Nil{})), Nat.add(List.length(&2, Cd.Word32, ks), 0n), List.length(&2, Cd.Word32, ks), K.rev.len(Cd.Word32, ks, Nil{}), K.add.zero(List.length(&2, Cd.Word32, ks)))); +ekc : {U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})))) == U32.add(pc, at) : U32} = (%Equal.sym(Nat, List.length(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})), List.length(&2, Cd.Word32, ks), elenk) : {U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(_)) == U32.add(pc, at) : U32}; %Equal.sym(U32, at, U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))), hat) : {U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, Cd.Word32, ks))) == U32.add(pc, _) : U32}; Gr.eq([], [pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}}, {==})); +esub : {at == U32.sub(U32.add(pc, at), pc) : U32} = Gr.eq([], [pc, at], Gr.G.v{1n}, Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{0n}}, {==}); +ekc2 : {U32.add(U32.add(pc, 4), at2) == U32.add(U32.add(pc, at), Bl.Mode.consts(mx2, my2)) : U32} = Gr.eq([], [pc, at, Cd.Mode.size(mx2), Cd.Mode.size(my2)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}, Gr.G.v{3n}}, Gr.G.k{4}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{2n}, Gr.G.v{3n}}}, {==}); +hmw = {(%ekc : De.Code(De.Link.words(mw2, n, Nil{}), m, _); hmw0) : De.Code(De.Link.words(mw2, n, Nil{}), m, U32.add(pc, at))}; +hb2 = {(%ekc2 : Bl.Block(rest, n, m, U32.add(pc, 4), _); hbrest) : Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, at), Bl.Mode.consts(mx2, my2)))}; (hks, %esub : K.P2(De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, _), Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _)))), Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc), K.P2(De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, _), Cd.Mode.words(Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _)))), Nil{})), n, Nil{}), m, U32.add(pc, at)), Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, at), Bl.Mode.consts(Cd.Ref.mode(x, _), Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _))))))))); (hins, (hmw, hb2)))); \{}} : @hsplit2: K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))), De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), n, Nil{}), m, U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})))))) -> K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))), Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, U32.add(pc, at)))}(Bl.code.split(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), De.Link.words(mw, n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), hks2b))

def instrs.block.go(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32},
  h: De.Code(De.Link.words(Cd.Instrs.words(xs, at, ks), n, Nil{}), m, pc)) ->
  K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))),
    Bl.Block(xs, n, m, pc, U32.add(pc, at))):
  match xs h:
    case Nil{} h0:
      ((%Equal.sym(U32, U32.add(pc, 0), pc, Bl.u32.add.zero(pc)) : De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, xs), m, _); h0), Unit{})
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest} h0:
      +mx = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(mx))
      +my = Cd.Ref.mode(y, a2)
      +mw = Cd.Mode.words(mx, Cd.Mode.words(my, Nil{}))
      +at2 = U32.sub(U32.add(a2, Cd.Mode.size(my)), 4)
      +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
      +ins = Cd.Modes.instr(mx, my, Ma.Op.number(o), e, d, Nil{})
      +rw = Cd.Instrs.words(rest, at2, ks2)
      +h0a = {(%Equal.trans(List<&2, U32>, De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(o), e, d, rw), n, Nil{}),
          De.Link.words(List.append(&2, Cd.Word32, ins, rw), n, Nil{}),
          List.append(&2, U32, De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{})),
          Equal.cong(List<&2, Cd.Word32>, List<&2, U32>, zs => De.Link.words(zs, n, Nil{}),
            Cd.Modes.instr(mx, my, Ma.Op.number(o), e, d, rw), List.append(&2, Cd.Word32, ins, rw),
            {\{Cd.Mode: _ => _ => _ => _ => \{Cd.Mode: _ => _ => _ => _ => {==}; \{}}; \{}} : @mx2: Cd.Mode -> @my2: Cd.Mode -> {Cd.Modes.instr(mx2, my2, Ma.Op.number(o), e, d, rw) == List.append(&2, Cd.Word32, Cd.Modes.instr(mx2, my2, Ma.Op.number(o), e, d, Nil{}), rw) : List<&2, Cd.Word32>}}(mx, my)),
          Equal.trans(List<&2, U32>, De.Link.words(List.append(&2, Cd.Word32, ins, rw), n, Nil{}),
            De.Link.words(ins, n, De.Link.words(rw, n, Nil{})),
            List.append(&2, U32, De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{})),
            Bl.link.append(ins, rw, n, Nil{}),
            Bl.link.words.app(ins, n, De.Link.words(rw, n, Nil{})))) :
        De.Code(_, m, pc); h0) : De.Code(List.append(&2, U32, De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{})), m, pc)}
      {\{Tuple: hins => hrest0 => (+mx3 = Cd.Ref.mode(x, at); +a22 = U32.add(at, Cd.Mode.size(mx3)); +my3 = Cd.Ref.mode(y, a22); +mw2 = Cd.Mode.words(mx3, Cd.Mode.words(my3, Nil{})); +at22 = U32.sub(U32.add(a22, Cd.Mode.size(my3)), 4); +ks22 = List.reverse.go(&2, Cd.Word32, mw2, ks); +ins2 = Cd.Modes.instr(mx3, my3, Ma.Op.number(o), e, d, Nil{}); +rw2 = Cd.Instrs.words(rest, at22, ks22); +elen4 : {List.length(&2, U32, De.Link.words(ins2, n, Nil{})) == 4n : Nat} = Equal.trans(Nat, List.length(&2, U32, De.Link.words(ins2, n, Nil{})), List.length(&2, Cd.Word32, ins2), 4n, link.len.nil(ins2, n), modes.instr.len(mx3, my3, Ma.Op.number(o), e, d)); +hrest = {(%elen4 : De.Code(De.Link.words(rw2, n, Nil{}), m, U32.add(pc, U32.from_nat(_))); hrest0) : De.Code(De.Link.words(rw2, n, Nil{}), m, U32.add(pc, 4))}; +emw : {U32.from_nat(List.length(&2, Cd.Word32, mw2)) == Bl.Mode.consts(mx3, my3) : U32} = Equal.trans(U32, U32.from_nat(List.length(&2, Cd.Word32, mw2)), U32.add(Cd.Mode.size(mx3), U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(my3, Nil{})))), U32.add(Cd.Mode.size(mx3), Cd.Mode.size(my3)), mode.words.len(x, at, Cd.Mode.words(my3, Nil{})), Equal.cong(U32, U32, z => U32.add(Cd.Mode.size(mx3), z), U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(my3, Nil{}))), Cd.Mode.size(my3), Equal.trans(U32, U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(my3, Nil{}))), U32.add(Cd.Mode.size(my3), 0), Cd.Mode.size(my3), mode.words.len(y, a22, Nil{}), Bl.u32.add.zero(Cd.Mode.size(my3))))); +eks2 : {U32.from_nat(List.length(&2, Cd.Word32, ks22)) == U32.add(Bl.Mode.consts(mx3, my3), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32} = Equal.trans(U32, U32.from_nat(List.length(&2, Cd.Word32, ks22)), U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw2), List.length(&2, Cd.Word32, ks))), U32.add(Bl.Mode.consts(mx3, my3), U32.from_nat(List.length(&2, Cd.Word32, ks))), Equal.cong(Nat, U32, k => U32.from_nat(k), List.length(&2, Cd.Word32, ks22), Nat.add(List.length(&2, Cd.Word32, mw2), List.length(&2, Cd.Word32, ks)), K.rev.len(Cd.Word32, mw2, ks)), Equal.trans(U32, U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw2), List.length(&2, Cd.Word32, ks))), U32.add(U32.from_nat(List.length(&2, Cd.Word32, mw2)), U32.from_nat(List.length(&2, Cd.Word32, ks))), U32.add(Bl.Mode.consts(mx3, my3), U32.from_nat(List.length(&2, Cd.Word32, ks))), (%Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, mw2)), Gr.U(List.length(&2, Cd.Word32, mw2)), N.u32.from(List.length(&2, Cd.Word32, mw2))) : {U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw2), List.length(&2, Cd.Word32, ks))) == U32.add(_, U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32}; %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, ks)), Gr.U(List.length(&2, Cd.Word32, ks)), N.u32.from(List.length(&2, Cd.Word32, ks))) : {U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw2), List.length(&2, Cd.Word32, ks))) == U32.add(Gr.U(List.length(&2, Cd.Word32, mw2)), _) : U32}; %Equal.sym(U32, U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw2), List.length(&2, Cd.Word32, ks))), Gr.U(Nat.add(List.length(&2, Cd.Word32, mw2), List.length(&2, Cd.Word32, ks))), N.u32.from(Nat.add(List.length(&2, Cd.Word32, mw2), List.length(&2, Cd.Word32, ks)))) : {_ == U32.add(Gr.U(List.length(&2, Cd.Word32, mw2)), Gr.U(List.length(&2, Cd.Word32, ks))) : U32}; Gr.nat(List.length(&2, Cd.Word32, mw2), List.length(&2, Cd.Word32, ks))), Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(List.length(&2, Cd.Word32, ks))), U32.from_nat(List.length(&2, Cd.Word32, mw2)), Bl.Mode.consts(mx3, my3), emw))); +efour = four.succ(List.length(&2, Cd.Instr, rest)); +hat2 : {at22 == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks22))) : U32} = (%Equal.sym(U32, at, U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))), hat) : {U32.sub(U32.add(U32.add(_, Cd.Mode.size(mx3)), Cd.Mode.size(my3)), 4) == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks22))) : U32}; %Equal.sym(U32, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.add(4, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)), efour) : {U32.sub(U32.add(U32.add(U32.add(_, U32.from_nat(List.length(&2, Cd.Word32, ks))), Cd.Mode.size(mx3)), Cd.Mode.size(my3)), 4) == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks22))) : U32}; %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, ks22)), U32.add(Bl.Mode.consts(mx3, my3), U32.from_nat(List.length(&2, Cd.Word32, ks))), eks2) : {U32.sub(U32.add(U32.add(U32.add(U32.add(4, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, Cd.Word32, ks))), Cd.Mode.size(mx3)), Cd.Mode.size(my3)), 4) == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), _) : U32}; Gr.eq([], [U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks)), Cd.Mode.size(mx3), Cd.Mode.size(my3)], Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.k{4}, Gr.G.v{0n}}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.v{3n}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{Gr.G.v{2n}, Gr.G.v{3n}}, Gr.G.v{1n}}}, {==})); instrs.block.after(o, x, y, e, d, rest, at, ks, n, m, pc, hat, efour, hins, instrs.block.go(rest, at22, ks22, n, m, U32.add(pc, 4), hat2, hrest))); \{}} : @hsplit2: K.P2(De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc), De.Code(De.Link.words(Cd.Instrs.words(rest, U32.sub(U32.add(U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at))), Cd.Mode.size(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))))), 4), List.reverse.go(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), ks)), n, Nil{}), m, U32.add(pc, U32.from_nat(List.length(&2, U32, De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(o), e, d, Nil{}), n, Nil{})))))) -> K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))), Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, U32.add(pc, at)))}(Bl.code.split(De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{}), m, pc, h0a))

# Out.body -> arity word + Bl.Block
# ---------------------------------

def Body.ws(b: Cd.Body) -> List<&2, Cd.Word32>:
  match b:
    case Cd.Body{_, _, _, ws}:
      ws

# LAW: Out.body in buffer 3 at at_f yields F.At for the arity word and Bl.Block for xs at at_f + 1
def out.body.block(+cnt: U32, +top: Nat, +xs: List<&2, Cd.Instr>, +f: Nt.Fn, +arity: Nat,
  +n: Re.Nums, +m: Mm.Buffers, +at_f: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, xs)) : U32},
  hc: De.Code(De.Link.words(Body.ws(Cd.Out.body(Cd.Out{cnt, top, xs}, f, arity)), n, Nil{}), m, at_f)) ->
  K.P2(F.At(m, 3, at_f, U32.from_nat(arity)),
    Bl.Block(xs, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n)))):
  match n hc:
    case Re.Nums{+ps, +ls} Tuple{ha, hrest}:
      +hrest2 = {(%ecnt :
        De.Code(De.Link.words(Cd.Instrs.words(xs, U32.shln(_, 2n), Nil{}), n, Nil{}), m, U32.add(at_f, 1)); hrest) :
        De.Code(De.Link.words(Cd.Instrs.words(xs, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), Nil{}), n, Nil{}), m, U32.add(at_f, 1))}
      (ha, (+hat = Equal.sym(U32, U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), 0), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), Bl.u32.add.zero(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))); {\{Tuple: _ => b => b; \{}} : @r2: K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, Nil{}), n, Nil{}), m, U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))), Bl.Block(xs, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n)))) -> Bl.Block(xs, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n)))}(instrs.block.go(xs, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), Nil{}, n, m, U32.add(at_f, 1), hat, hrest2))))

# Bodies.link -> per-body De.Code at Places.of offsets
# ----------------------------------------------------

# every body's stored word count matches the length of its words
def BodiesLen(bs: List<&2, Cd.Body>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{_, _, len, ws}, rest}:
      K.P2({len == U32.from_nat(List.length(&2, Cd.Word32, ws)) : U32}, BodiesLen(rest))

# every body's linked words sit in buffer 3 at its running Places.of offset from at
def BodiesCode(bs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +at: U32) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{_, _, len, ws}, rest}:
      K.P2(De.Code(De.Link.words(ws, n, Nil{}), m, at), BodiesCode(rest, n, m, U32.add(at, len)))

# LAW: Bodies.link in buffer 3 yields De.Code for every body in bs at its running Places.of offset
def bodies.link.at(bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +m: Mm.Buffers, +at: U32,
  hlen: BodiesLen(bs), hc: De.Code(Lk.Bodies.link(bs, ps, ls), m, at)) ->
  BodiesCode(bs, Re.Nums{ps, ls}, m, at):
  match bs hlen:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{_, _, +len, +ws}, +rest} Tuple{+elen, hlen_r}:
      +hca = {(%Bl.link.words.app(ws, Re.Nums{ps, ls}, Lk.Bodies.link(rest, ps, ls)) :
        De.Code(_, m, at); hc) : De.Code(List.append(&2, U32, De.Link.words(ws, Re.Nums{ps, ls}, Nil{}), Lk.Bodies.link(rest, ps, ls)), m, at)}
      {\{Tuple: hws => hrest0 => (+ecnt : {U32.from_nat(List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls}, Nil{}))) == len : U32} = Equal.trans(U32, U32.from_nat(List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls}, Nil{}))), U32.from_nat(List.length(&2, Cd.Word32, ws)), len, Equal.cong(Nat, U32, k => U32.from_nat(k), List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls}, Nil{})), List.length(&2, Cd.Word32, ws), link.len.nil(ws, Re.Nums{ps, ls})), Equal.sym(U32, len, U32.from_nat(List.length(&2, Cd.Word32, ws)), elen)); +hrest = {(%ecnt : De.Code(Lk.Bodies.link(rest, ps, ls), m, U32.add(at, _)); hrest0) : De.Code(Lk.Bodies.link(rest, ps, ls), m, U32.add(at, len))}; (hws, bodies.link.at(rest, ps, ls, m, U32.add(at, len), hlen_r, hrest))); \{}} : @hsplit2: K.P2(De.Code(De.Link.words(ws, Re.Nums{ps, ls}, Nil{}), m, at), De.Code(Lk.Bodies.link(rest, ps, ls), m, U32.add(at, U32.from_nat(List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls}, Nil{})))))) -> K.P2(De.Code(De.Link.words(ws, Re.Nums{ps, ls}, Nil{}), m, at), BodiesCode(rest, Re.Nums{ps, ls}, m, U32.add(at, len)))}(Bl.code.split(De.Link.words(ws, Re.Nums{ps, ls}, Nil{}), Lk.Bodies.link(rest, ps, ls), m, at, hca))

# Combined Place.at + De.Code per body
def BodyIn(+n: Re.Nums, +m: Mm.Buffers, b: Cd.Body) -> Data:
  match b:
    case Cd.Body{f, _, _, ws}:
      Sigma<&2, &2, U32, at_f => K.P2(Re.Place.at(n, f, at_f), De.Code(De.Link.words(ws, n, Nil{}), m, at_f))>

def BodiesIn(bs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(BodyIn(n, m, b), BodiesIn(rest, n, m))

def bodies.places.code(bs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +at: U32,
  hp: Ln.PlacesAt(bs, at, n), hc: BodiesCode(bs, n, m, at)) -> BodiesIn(bs, n, m):
  match bs hp hc:
    case Nil{} _ _:
      Unit{}
    case Con{Cd.Body{_, _, +len, _}, +rest} Tuple{hp0, hpr} Tuple{hc0, hcr}:
      ((at, (hp0, hc0)), bodies.places.code(rest, n, m, U32.add(at, len), hpr, hcr))

# LAW: Bodies.link with Places.of yields Place.at and De.Code at the same offset for every body
def bodies.link.places(+bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +m: Mm.Buffers,
  hlen: BodiesLen(bs), hdist: Ln.DistinctKeys(bs),
  hc: De.Code(Lk.Bodies.link(bs, Lk.Places.of(bs, at, t), ls), m, at)) ->
  BodiesIn(bs, Re.Nums{Lk.Places.of(bs, at, t), ls}, m):
  +ps = Lk.Places.of(bs, at, t)
  bodies.places.code(bs, Re.Nums{ps, ls}, m, at,
    Ln.places.of(bs, at, t, ls, hdist),
    bodies.link.at(bs, ps, ls, m, at, hlen, hc))
