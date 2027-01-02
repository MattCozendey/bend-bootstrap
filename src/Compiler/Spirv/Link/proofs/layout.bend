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
import ../../../../Shared/proofs/half.bend as Zhalf
import ./terms.bend as Te
import ../../Build/proofs/terms.bend as Te2

# Code-buffer layout: Instrs.words, Out.body, and Bodies.link
# ===========================================================
#
# Extracts Bl.Block from linked Instrs.words and Out.body, and extracts every body's linked
# De.Code slice from Bodies.link at its exact Places.of offset.

# List / linking helpers
# ----------------------

def from_nat.of2(tl: List<&2, Cd.Word32>) -> U32:
  U32.from_nat(Te.length.of4(tl))

def words.of2(ks: List<&2, Cd.Word32>, n: Re.Nums) -> List<&2, U32>:
  De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})

def shln.of2(rest: List<&2, Cd.Instr>) -> U32:
  U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)

def link.len.nil(+ws: List<&2, Cd.Word32>, +n: Re.Nums) ->
  {List.length(&2, U32, De.Link.words(ws, n, Nil{})) == Te.length.of4(ws) : Nat}:
  %K.add.zero(Te.length.of4(ws)) : {List.length(&2, U32, De.Link.words(ws, n, Nil{})) == _ : Nat}
  Bl.link.len(ws, n, Nil{})

def modes.instr.len(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32) ->
  {List.length(&2, Cd.Word32, Cd.Modes.instr(mx, my, o, e, d, Nil{})) == 4n : Nat}:
  match mx my:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      {==}

def mode.words.len(r: Cd.Ref, +at: U32, +tl: List<&2, Cd.Word32>) ->
  {U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(r, at), tl))) == U32.add(Cd.Mode.size(Cd.Ref.mode(r, at)), from_nat.of2(tl)) : U32}:
  match r:
    case Cd.Ref.local{_}:
      %Equal.sym(U32, from_nat.of2(tl), Gr.U(Te.length.of4(tl)), N.u32.from(Te.length.of4(tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([Te.length.of4(tl)], [], Gr.G.n{L.V{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{L.V{0n}}}, {==})
    case Cd.Ref.const{_, _}:
      %Equal.sym(U32, from_nat.of2(tl), Gr.U(Te.length.of4(tl)), N.u32.from(Te.length.of4(tl))) :
        {U32.from_nat(2n+Te.length.of4(tl)) == U32.add(2, _) : U32}
      %Equal.sym(U32, U32.from_nat(2n+Te.length.of4(tl)), Gr.U(2n+Te.length.of4(tl)), N.u32.from(2n+Te.length.of4(tl))) :
        {_ == U32.add(2, Gr.U(Te.length.of4(tl))) : U32}
      Gr.eq([Te.length.of4(tl)], [], Gr.G.n{L.P{L.C{2n}, L.V{0n}}}, Gr.G.a{Gr.G.k{2}, Gr.G.n{L.V{0n}}}, {==})
    case Cd.Ref.cell{_, _}:
      %Equal.sym(U32, from_nat.of2(tl), Gr.U(Te.length.of4(tl)), N.u32.from(Te.length.of4(tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([Te.length.of4(tl)], [], Gr.G.n{L.V{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{L.V{0n}}}, {==})
    case Cd.Ref.reg{_}:
      %Equal.sym(U32, from_nat.of2(tl), Gr.U(Te.length.of4(tl)), N.u32.from(Te.length.of4(tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([Te.length.of4(tl)], [], Gr.G.n{L.V{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{L.V{0n}}}, {==})
    case Cd.Ref.any{}:
      %Equal.sym(U32, from_nat.of2(tl), Gr.U(Te.length.of4(tl)), N.u32.from(Te.length.of4(tl))) :
        {_ == U32.add(0, _) : U32}
      Gr.eq([Te.length.of4(tl)], [], Gr.G.n{L.V{0n}}, Gr.G.a{Gr.G.k{0}, Gr.G.n{L.V{0n}}}, {==})

def four.u32(+k: Nat) -> {U32.shln(U32.from_nat(k), 2n) == Gr.U(Q.times2(2n, k)) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.shln(_, 2n) == Gr.U(Q.times2(2n, k)) : U32}
  Nu.left(2n, k)

def four.succ(+k: Nat) -> {U32.shln(U32.from_nat(1n+k), 2n) == U32.add(4, U32.shln(U32.from_nat(k), 2n)) : U32}:
  -t1 = Gr.U(Q.times2(2n, k))
  %Equal.sym(U32, U32.shln(U32.from_nat(1n+k), 2n), Gr.U(Q.times2(2n, 1n+k)), four.u32(1n+k)) : {_ == U32.add(4, U32.shln(U32.from_nat(k), 2n)) : U32}
  %Equal.sym(U32, U32.shln(U32.from_nat(k), 2n), t1, four.u32(k)) : {Gr.U(Q.times2(2n, 1n+k)) == U32.add(4, _) : U32}
  %Q.times2.out(1n, 1n+k) : {Gr.U(_) == U32.add(4, t1) : U32}
  %Q.times2.out(0n, 1n+k) : {Gr.U(Nat.double(_)) == U32.add(4, t1) : U32}
  %Q.times2.out(1n, k) : {Gr.U(Nat.double(Nat.double(1n+k))) == U32.add(4, Gr.U(_)) : U32}
  %Q.times2.out(0n, k) : {Gr.U(Nat.double(Nat.double(1n+k))) == U32.add(4, Gr.U(Nat.double(_))) : U32}
  Gr.eq([Nat.double(Nat.double(k))], [], Gr.G.n{L.P{L.C{4n}, L.V{0n}}}, Gr.G.a{Gr.G.k{4}, Gr.G.n{L.V{0n}}}, {==})

def instrs.block.after(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(shln.of2(rest), from_nat.of2(ks)) : U32},
  +efour: {shln.of2(rest) == U32.add(4, Te.shln.of2(rest)) : U32},
  hins: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Te.mode.mode(y, at, x), Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc),
  ih: K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Te.mode.mode(y, at, x), Nil{})), ks)), n, Nil{}), m, U32.add(U32.add(pc, 4), Te.shln.of2(rest))),
    Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, 4), U32.sub(U32.add(U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at))), Cd.Mode.size(Te.mode.mode(y, at, x))), 4))))) ->
  K.P2(De.Code(words.of2(ks, n), m, U32.add(pc, shln.of2(rest))),
    Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, U32.add(pc, at))):
  (hks2, hbrest) = ih
  -t12 = List.reverse.go(&2, Cd.Word32, ks, Nil{})
  +t10 = Te.shln.of2(rest)
  +t9: Gr.G = Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}
  -t8 = U32.add(pc, 4)
  +t7 = words.of2(ks, n)
  -t3 = U32.add(pc, at)
  -t2 = List.length(&2, U32, t7)
  +t1 = shln.of2(rest)
  -t11 = U32.add(U32.add(pc, t1), U32.from_nat(t2))
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +mw = Te2.words.words(mx, my)
  +t6 = De.Link.words(mw, n, Nil{})
  -t4 = De.Link.words(List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks), mw), n, Nil{})
  +ks2 = Te2.go.of2(mw, ks)
  +t5 = words.of2(ks2, n)
  +epc4 : {U32.add(t8, t10) == U32.add(pc, t1) : U32} =
    (%Equal.sym(U32, t1, U32.add(4, t10), efour) :
      {U32.add(t8, t10) == U32.add(pc, _) : U32};
     Gr.eq([], [pc, t10],
       Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, {==}))
  +hks2a = {(%epc4 : De.Code(t5, m, _); hks2) :
    De.Code(t5, m, U32.add(pc, t1))}
  +hks2b = {(%Equal.trans(List<&2, U32>, t5,
      t4,
      List.append(&2, U32, t7, t6),
      (%Equal.sym(List<&2, Cd.Word32>, List.append(&2, Cd.Word32, t12, mw), Te2.go.of2(ks, mw), K.rev.app(Cd.Word32, ks, Nil{}, mw)) : {t5 == De.Link.words(_, n, Nil{}) : List<&2, U32>}; %K.app.nil(Cd.Word32, mw) : {t5 == De.Link.words(List.reverse.go(&2, Cd.Word32, ks, _), n, Nil{}) : List<&2, U32>}; %K.rev.rev(Cd.Word32, mw, ks, Nil{}) : {t5 == De.Link.words(_, n, Nil{}) : List<&2, U32>}; {==}),
      (%Bl.link.words.app(List.reverse(&2, Cd.Word32, ks), n, t6) : {t4 == _ : List<&2, U32>}; Bl.link.append(List.reverse(&2, Cd.Word32, ks), mw, n, Nil{}))) :
    De.Code(_, m, U32.add(pc, t1)); hks2a) :
    De.Code(List.append(&2, U32, t7, t6), m, U32.add(pc, t1))}
  {\{Tuple: hks => hmw0 => (+mx2 = Cd.Ref.mode(x, at); +a22 = U32.add(at, Cd.Mode.size(mx2)); +my2 = Cd.Ref.mode(y, a22); +mw2 = Te2.words.words(mx2, my2); +at2 = Te2.sub.of2(a22, my2); +elenk : {t2 == Te.length.of4(ks) : Nat} = Equal.trans(Nat, t2, List.length(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks)), Te.length.of4(ks), link.len.nil(List.reverse(&2, Cd.Word32, ks), n), (%K.add.zero(Te.length.of4(ks)) : {List.length(&2, Cd.Word32, t12) == _ : Nat}; K.rev.len(Cd.Word32, ks, Nil{}))); +ekc : {t11 == t3 : U32} = (%Equal.sym(Nat, t2, Te.length.of4(ks), elenk) : {U32.add(U32.add(pc, t1), U32.from_nat(_)) == t3 : U32}; %Equal.sym(U32, at, U32.add(t1, from_nat.of2(ks)), hat) : {U32.add(U32.add(pc, t1), from_nat.of2(ks)) == U32.add(pc, _) : U32}; Gr.eq([], [pc, t1, from_nat.of2(ks)], Gr.G.a{t9, Gr.G.v{2n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}}, {==})); +esub : {at == U32.sub(t3, pc) : U32} = Gr.eq([], [pc, at], Gr.G.v{1n}, Gr.G.s{t9, Gr.G.v{0n}}, {==}); +ekc2 : {U32.add(t8, at2) == U32.add(t3, Bl.Mode.consts(mx2, my2)) : U32} = Gr.eq([], [pc, at, Cd.Mode.size(mx2), Cd.Mode.size(my2)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}, Gr.G.v{3n}}, Gr.G.k{4}}}, Gr.G.a{t9, Gr.G.a{Gr.G.v{2n}, Gr.G.v{3n}}}, {==}); +hmw = {(%ekc : De.Code(De.Link.words(mw2, n, Nil{}), m, _); hmw0) : De.Code(De.Link.words(mw2, n, Nil{}), m, t3)}; +hb2 = {(%ekc2 : Bl.Block(rest, n, m, t8, _); hbrest) : Bl.Block(rest, n, m, t8, U32.add(t3, Bl.Mode.consts(mx2, my2)))}; (hks, %esub : K.P2(De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, _), Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _)))), Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc), K.P2(De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, _), Cd.Mode.words(Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _)))), Nil{})), n, Nil{}), m, t3), Bl.Block(rest, n, m, t8, U32.add(t3, Bl.Mode.consts(Cd.Ref.mode(x, _), Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _))))))))); (hins, (hmw, hb2)))); \{}} : @hsplit2: K.P2(De.Code(t7, m, U32.add(pc, t1)), De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Te.mode.mode(y, at, x), Nil{})), n, Nil{}), m, t11)) -> K.P2(De.Code(t7, m, U32.add(pc, t1)), Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, t3))}(Bl.code.split(t7, t6, m, U32.add(pc, t1), hks2b))

def instrs.block.go(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(Te.shln.of2(xs), from_nat.of2(ks)) : U32},
  h: De.Code(De.Link.words(Cd.Instrs.words(xs, at, ks), n, Nil{}), m, pc)) ->
  K.P2(De.Code(words.of2(ks, n), m, U32.add(pc, Te.shln.of2(xs))),
    Bl.Block(xs, n, m, pc, U32.add(pc, at))):
  match xs h:
    case Nil{} h0:
      ((%Equal.sym(U32, U32.add(pc, 0), pc, Zhalf.u32.add.zero(pc)) : De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, xs), m, _); h0), Unit{})
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest} h0:
      +t12 = Cd.Ref.mode(x, at)
      +t9 = Te.shln.of2(rest)
      +t8 = Ma.Op.number(o)
      -t4 = De.Link.words(Cd.Modes.instr(t12, Te.mode.mode(y, at, x), t8, e, d, Nil{}), n, Nil{})
      +t3 = from_nat.of2(ks)
      +mx = t12
      +a2 = U32.add(at, Cd.Mode.size(mx))
      +my = Cd.Ref.mode(y, a2)
      +mw = Te2.words.words(mx, my)
      +at2 = Te2.sub.of2(a2, my)
      +ks2 = Te2.go.of2(mw, ks)
      +ins = Cd.Modes.instr(mx, my, t8, e, d, Nil{})
      +rw = Cd.Instrs.words(rest, at2, ks2)
      -t15 = De.Link.words(Te2.append.of4(ins, rw), n, Nil{})
      +t13 = De.Link.words(rw, n, Nil{})
      -t10 = List.append(&2, U32, De.Link.words(ins, n, Nil{}), t13)
      +h0a = {(%Equal.trans(List<&2, U32>, De.Link.words(Cd.Modes.instr(mx, my, t8, e, d, rw), n, Nil{}),
          t15,
          t10,
          Equal.cong(List<&2, Cd.Word32>, List<&2, U32>, zs => De.Link.words(zs, n, Nil{}),
            Cd.Modes.instr(mx, my, t8, e, d, rw), Te2.append.of4(ins, rw),
            {\{Cd.Mode: _ => _ => _ => _ => \{Cd.Mode: _ => _ => _ => _ => {==}; \{}}; \{}} : @mx2: Cd.Mode -> @my2: Cd.Mode -> {Cd.Modes.instr(mx2, my2, t8, e, d, rw) == List.append(&2, Cd.Word32, Cd.Modes.instr(mx2, my2, t8, e, d, Nil{}), rw) : List<&2, Cd.Word32>}}(mx, my)),
          (%Bl.link.words.app(ins, n, t13) : {t15 == _ : List<&2, U32>}; Bl.link.append(ins, rw, n, Nil{}))) :
        De.Code(_, m, pc); h0) : De.Code(t10, m, pc)}
      {\{Tuple: hins => hrest0 => (+mx3 = t12; +t5 = Cd.Mode.size(mx3); +a22 = U32.add(at, t5); +my3 = Cd.Ref.mode(y, a22); -t11 = U32.add(Bl.Mode.consts(mx3, my3), t3); +t7 = Cd.Mode.size(my3); -t2 = U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(my3, Nil{}))); +mw2 = Te2.words.words(mx3, my3); -t16 = Gr.U(Te.length.of4(mw2)); -t1 = U32.from_nat(Nat.add(Te.length.of4(mw2), Te.length.of4(ks))); +at22 = Te2.sub.of2(a22, my3); +ks22 = Te2.go.of2(mw2, ks); -t6 = from_nat.of2(ks22); +ins2 = Cd.Modes.instr(mx3, my3, t8, e, d, Nil{}); -t14 = List.length(&2, U32, De.Link.words(ins2, n, Nil{})); +rw2 = Cd.Instrs.words(rest, at22, ks22); +elen4 : {t14 == 4n : Nat} = Equal.trans(Nat, t14, Te.length.of4(ins2), 4n, link.len.nil(ins2, n), modes.instr.len(mx3, my3, t8, e, d)); +hrest = {(%elen4 : De.Code(De.Link.words(rw2, n, Nil{}), m, U32.add(pc, U32.from_nat(_))); hrest0) : De.Code(De.Link.words(rw2, n, Nil{}), m, U32.add(pc, 4))}; +emw : {from_nat.of2(mw2) == Bl.Mode.consts(mx3, my3) : U32} = Equal.trans(U32, from_nat.of2(mw2), U32.add(t5, t2), U32.add(t5, t7), mode.words.len(x, at, Cd.Mode.words(my3, Nil{})), Equal.cong(U32, U32, z => U32.add(t5, z), t2, t7, (%Zhalf.u32.add.zero(t7) : {t2 == _ : U32}; mode.words.len(y, a22, Nil{})))); +eks2 : {t6 == t11 : U32} = Equal.trans(U32, t6, t1, t11, (%K.rev.len(Cd.Word32, mw2, ks) : {t6 == U32.from_nat(_) : U32}; {==}), (%emw : {t1 == U32.add(_, t3) : U32}; (%Equal.sym(U32, from_nat.of2(mw2), t16, N.u32.from(Te.length.of4(mw2))) : {t1 == U32.add(_, t3) : U32}; %Equal.sym(U32, t3, Gr.U(Te.length.of4(ks)), N.u32.from(Te.length.of4(ks))) : {t1 == U32.add(t16, _) : U32}; %Equal.sym(U32, t1, Gr.U(Nat.add(Te.length.of4(mw2), Te.length.of4(ks))), N.u32.from(Nat.add(Te.length.of4(mw2), Te.length.of4(ks)))) : {_ == U32.add(t16, Gr.U(Te.length.of4(ks))) : U32}; Gr.nat(Te.length.of4(mw2), Te.length.of4(ks))))); +efour = four.succ(List.length(&2, Cd.Instr, rest)); +hat2 : {at22 == U32.add(t9, t6) : U32} = (%Equal.sym(U32, at, U32.add(shln.of2(rest), t3), hat) : {U32.sub(U32.add(U32.add(_, t5), t7), 4) == U32.add(t9, t6) : U32}; %Equal.sym(U32, shln.of2(rest), U32.add(4, t9), efour) : {U32.sub(U32.add(U32.add(U32.add(_, t3), t5), t7), 4) == U32.add(t9, t6) : U32}; %Equal.sym(U32, t6, t11, eks2) : {U32.sub(U32.add(U32.add(U32.add(U32.add(4, t9), t3), t5), t7), 4) == U32.add(t9, _) : U32}; Gr.eq([], [t9, t3, t5, t7], Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.k{4}, Gr.G.v{0n}}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.v{3n}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{Gr.G.v{2n}, Gr.G.v{3n}}, Gr.G.v{1n}}}, {==})); instrs.block.after(o, x, y, e, d, rest, at, ks, n, m, pc, hat, efour, hins, instrs.block.go(rest, at22, ks22, n, m, U32.add(pc, 4), hat2, hrest))); \{}} : @hsplit2: K.P2(De.Code(t4, m, pc), De.Code(De.Link.words(Cd.Instrs.words(rest, U32.sub(U32.add(U32.add(at, Cd.Mode.size(t12)), Cd.Mode.size(Te.mode.mode(y, at, x))), 4), List.reverse.go(&2, Cd.Word32, Cd.Mode.words(t12, Cd.Mode.words(Te.mode.mode(y, at, x), Nil{})), ks)), n, Nil{}), m, U32.add(pc, U32.from_nat(List.length(&2, U32, t4))))) -> K.P2(De.Code(words.of2(ks, n), m, U32.add(pc, shln.of2(rest))), Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, U32.add(pc, at)))}(Bl.code.split(De.Link.words(ins, n, Nil{}), t13, m, pc, h0a))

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
    Bl.Block(xs, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), Te.shln.of2(xs)))):
  match n hc:
    case Re.Nums{+ps, +ls} Tuple{ha, hrest}:
      +t1 = Te.shln.of2(xs)
      -t2 = Bl.Block(xs, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), t1))
      +hrest2 = {(%ecnt :
        De.Code(De.Link.words(Cd.Instrs.words(xs, U32.shln(_, 2n), Nil{}), n, Nil{}), m, U32.add(at_f, 1)); hrest) :
        De.Code(De.Link.words(Cd.Instrs.words(xs, t1, Nil{}), n, Nil{}), m, U32.add(at_f, 1))}
      (ha, (+hat = Equal.sym(U32, U32.add(t1, 0), t1, Zhalf.u32.add.zero(t1)); {\{Tuple: _ => b => b; \{}} : @r2: K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, Nil{}), n, Nil{}), m, U32.add(U32.add(at_f, 1), t1)), t2) -> t2}(instrs.block.go(xs, t1, Nil{}, n, m, U32.add(at_f, 1), hat, hrest2))))

# Bodies.link -> per-body De.Code at Places.of offsets
# ----------------------------------------------------

# every body's stored word count matches the length of its words
def BodiesLen(bs: List<&2, Cd.Body>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{_, _, len, ws}, rest}:
      K.P2({len == from_nat.of2(ws) : U32}, BodiesLen(rest))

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
      +t2 = Lk.Bodies.link(rest, ps, ls)
      +t1 = De.Link.words(ws, Re.Nums{ps, ls}, Nil{})
      -t3 = U32.from_nat(List.length(&2, U32, t1))
      +hca = {(%Bl.link.words.app(ws, Re.Nums{ps, ls}, t2) :
        De.Code(_, m, at); hc) : De.Code(List.append(&2, U32, t1, t2), m, at)}
      {\{Tuple: hws => hrest0 => (+ecnt : {t3 == len : U32} = Equal.trans(U32, t3, from_nat.of2(ws), len, (%link.len.nil(ws, Re.Nums{ps, ls}) : {t3 == U32.from_nat(_) : U32}; {==}), Equal.sym(U32, len, from_nat.of2(ws), elen)); +hrest = {(%ecnt : De.Code(t2, m, U32.add(at, _)); hrest0) : De.Code(t2, m, U32.add(at, len))}; (hws, bodies.link.at(rest, ps, ls, m, U32.add(at, len), hlen_r, hrest))); \{}} : @hsplit2: K.P2(De.Code(t1, m, at), De.Code(t2, m, U32.add(at, t3))) -> K.P2(De.Code(t1, m, at), BodiesCode(rest, Re.Nums{ps, ls}, m, U32.add(at, len)))}(Bl.code.split(t1, t2, m, at, hca))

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
