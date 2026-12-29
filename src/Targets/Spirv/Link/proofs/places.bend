import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Nmp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ./decode.bend as De
import ./block.bend as Bl

# Function places, Bodies.link, and Instrs.words -> Block
# =======================================================

# Instrs.words -> Bl.Block
# ------------------------

def rev.go.app(xs: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>) ->
  {List.reverse.go(&2, Cd.Word32, xs, ys) == List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, xs), ys) : List<&2, Cd.Word32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(List<&2, Cd.Word32>, List.reverse.go(&2, Cd.Word32, rest, Con{x, ys}),
        List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), Con{x, ys}),
        List.append(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, rest, [x]), ys),
        rev.go.app(rest, Con{x, ys}),
        Equal.trans(List<&2, Cd.Word32>, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), Con{x, ys}),
          List.append(&2, Cd.Word32, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x]), ys),
          List.append(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, rest, [x]), ys),
          Equal.sym(List<&2, Cd.Word32>, List.append(&2, Cd.Word32, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x]), ys),
            List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), Con{x, ys}),
            K.app.assoc(Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x], ys)),
          Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs => List.append(&2, Cd.Word32, zs, ys),
            List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x]), List.reverse.go(&2, Cd.Word32, rest, [x]),
            Equal.sym(List<&2, Cd.Word32>, List.reverse.go(&2, Cd.Word32, rest, [x]), List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x]), rev.go.app(rest, [x])))))

def rev.app(xs: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>) ->
  {List.reverse(&2, Cd.Word32, List.append(&2, Cd.Word32, xs, ys)) == List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ys), List.reverse(&2, Cd.Word32, xs)) : List<&2, Cd.Word32>}:
  match xs:
    case Nil{}:
      Equal.sym(List<&2, Cd.Word32>, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ys), Nil{}), List.reverse(&2, Cd.Word32, ys), K.app.nil(Cd.Word32, List.reverse(&2, Cd.Word32, ys)))
    case Con{+x, +rest}:
      Equal.trans(List<&2, Cd.Word32>, List.reverse.go(&2, Cd.Word32, List.append(&2, Cd.Word32, rest, ys), [x]),
        List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, List.append(&2, Cd.Word32, rest, ys)), [x]),
        List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ys), List.reverse.go(&2, Cd.Word32, rest, [x])),
        rev.go.app(List.append(&2, Cd.Word32, rest, ys), [x]),
        Equal.trans(List<&2, Cd.Word32>, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, List.append(&2, Cd.Word32, rest, ys)), [x]),
          List.append(&2, Cd.Word32, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ys), List.reverse(&2, Cd.Word32, rest)), [x]),
          List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ys), List.reverse.go(&2, Cd.Word32, rest, [x])),
          Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs => List.append(&2, Cd.Word32, zs, [x]),
            List.reverse(&2, Cd.Word32, List.append(&2, Cd.Word32, rest, ys)),
            List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ys), List.reverse(&2, Cd.Word32, rest)),
            rev.app(rest, ys)),
          Equal.trans(List<&2, Cd.Word32>, List.append(&2, Cd.Word32, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ys), List.reverse(&2, Cd.Word32, rest)), [x]),
            List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ys), List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x])),
            List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ys), List.reverse.go(&2, Cd.Word32, rest, [x])),
            K.app.assoc(Cd.Word32, List.reverse(&2, Cd.Word32, ys), List.reverse(&2, Cd.Word32, rest), [x]),
            Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs => List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ys), zs),
              List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x]), List.reverse.go(&2, Cd.Word32, rest, [x]),
              Equal.sym(List<&2, Cd.Word32>, List.reverse.go(&2, Cd.Word32, rest, [x]), List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x]), rev.go.app(rest, [x]))))))

def rev.rev(xs: List<&2, Cd.Word32>) -> {List.reverse(&2, Cd.Word32, List.reverse(&2, Cd.Word32, xs)) == xs : List<&2, Cd.Word32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(List<&2, Cd.Word32>, List.reverse(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, rest, [x])),
        List.reverse(&2, Cd.Word32, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x])),
        Con{x, rest},
        Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs => List.reverse(&2, Cd.Word32, zs),
          List.reverse.go(&2, Cd.Word32, rest, [x]), List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x]), rev.go.app(rest, [x])),
        Equal.trans(List<&2, Cd.Word32>, List.reverse(&2, Cd.Word32, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest), [x])),
          Con{x, List.reverse(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest))},
          Con{x, rest},
          rev.app(List.reverse(&2, Cd.Word32, rest), [x]),
          Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs => Con{x, zs},
            List.reverse(&2, Cd.Word32, List.reverse(&2, Cd.Word32, rest)), rest, rev.rev(rest))))

def rev.rev.go(+a: List<&2, Cd.Word32>, +b: List<&2, Cd.Word32>) ->
  {List.reverse(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, a, b)) == List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, b), a) : List<&2, Cd.Word32>}:
  Equal.trans(List<&2, Cd.Word32>, List.reverse(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, a, b)),
    List.reverse(&2, Cd.Word32, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, a), b)),
    List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, b), a),
    Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs => List.reverse(&2, Cd.Word32, zs),
      List.reverse.go(&2, Cd.Word32, a, b), List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, a), b), rev.go.app(a, b)),
    Equal.trans(List<&2, Cd.Word32>, List.reverse(&2, Cd.Word32, List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, a), b)),
      List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, b), List.reverse(&2, Cd.Word32, List.reverse(&2, Cd.Word32, a))),
      List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, b), a),
      rev.app(List.reverse(&2, Cd.Word32, a), b),
      Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs => List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, b), zs),
        List.reverse(&2, Cd.Word32, List.reverse(&2, Cd.Word32, a)), a, rev.rev(a))))

def len.rev.go(xs: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>) ->
  {List.length(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, xs, ys)) == Nat.add(List.length(&2, Cd.Word32, xs), List.length(&2, Cd.Word32, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      Equal.trans(Nat, List.length(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, rest, Con{x, ys})),
        Nat.add(List.length(&2, Cd.Word32, rest), 1n+List.length(&2, Cd.Word32, ys)),
        1n+Nat.add(List.length(&2, Cd.Word32, rest), List.length(&2, Cd.Word32, ys)),
        len.rev.go(rest, Con{x, ys}), K.add.succ(List.length(&2, Cd.Word32, rest), List.length(&2, Cd.Word32, ys)))

def len.rev(+xs: List<&2, Cd.Word32>) -> {List.length(&2, Cd.Word32, List.reverse(&2, Cd.Word32, xs)) == List.length(&2, Cd.Word32, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, xs, Nil{})),
    Nat.add(List.length(&2, Cd.Word32, xs), 0n), List.length(&2, Cd.Word32, xs),
    len.rev.go(xs, Nil{}), K.add.zero(List.length(&2, Cd.Word32, xs)))

def mode.words.len(r: Cd.Ref, +at: U32, +tl: List<&2, Cd.Word32>) ->
  {U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(r, at), tl))) == U32.add(Cd.Mode.size(Cd.Ref.mode(r, at)), U32.from_nat(List.length(&2, Cd.Word32, tl))) : U32}:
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

def link.len0(+ws: List<&2, Cd.Word32>, +n: Re.Nums) -> {List.length(&2, U32, De.Link.words(ws, n, Nil{})) == List.length(&2, Cd.Word32, ws) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, De.Link.words(ws, n, Nil{})), Nat.add(List.length(&2, Cd.Word32, ws), 0n), List.length(&2, Cd.Word32, ws),
    Bl.link.len(ws, n, Nil{}), K.add.zero(List.length(&2, Cd.Word32, ws)))

def modes.instr.len(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32) ->
  {List.length(&2, Cd.Word32, Cd.Modes.instr(mx, my, o, e, d, Nil{})) == 4n : Nat}:
  match mx my:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      {==}

def modes.instr.app(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>) ->
  {Cd.Modes.instr(mx, my, o, e, d, r) == List.append(&2, Cd.Word32, Cd.Modes.instr(mx, my, o, e, d, Nil{}), r) : List<&2, Cd.Word32>}:
  match mx my:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      {==}

def u32.shl.double(+k: Nat) -> {U32.shl(Gr.U(k)) == Gr.U(Nat.double(k)) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.shl(32n, N.from(32n, k)), N.from(32n, Nat.double(k)), Q.shl.one(32n, k))

def four.u32(+k: Nat) -> {U32.shln(U32.from_nat(k), 2n) == Gr.U(Q.times2(2n, k)) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.shl(U32.shl(_)) == Gr.U(Q.times2(2n, k)) : U32}
  %Equal.sym(U32, U32.shl(Gr.U(k)), Gr.U(Nat.double(k)), u32.shl.double(k)) : {U32.shl(_) == Gr.U(Q.times2(2n, k)) : U32}
  u32.shl.double(Nat.double(k))

def instrs.block.fin(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32},
  hins: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc),
  hsplit: K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))),
    De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), n, Nil{}), m,
      U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})))))),
  hbrest: Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, 4), U32.sub(U32.add(U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at))), Cd.Mode.size(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))))), 4)))) ->
  K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))),
    Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, U32.add(pc, at))):
  (hks, hmw0) = hsplit
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +mw = Cd.Mode.words(mx, Cd.Mode.words(my, Nil{}))
  +at2 = U32.sub(U32.add(a2, Cd.Mode.size(my)), 4)
  +elenk : {List.length(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})) == List.length(&2, Cd.Word32, ks) : Nat} =
    Equal.trans(Nat, List.length(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})),
      List.length(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks)), List.length(&2, Cd.Word32, ks),
      link.len0(List.reverse(&2, Cd.Word32, ks), n), len.rev(ks))
  +ekc : {U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})))) == U32.add(pc, at) : U32} =
    (%Equal.sym(Nat, List.length(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{})), List.length(&2, Cd.Word32, ks), elenk) :
      {U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(_)) == U32.add(pc, at) : U32};
     %Equal.sym(U32, at, U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))), hat) :
      {U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, Cd.Word32, ks))) == U32.add(pc, _) : U32};
     Gr.eq([], [pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))],
       Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}}, {==}))
  +esub : {U32.sub(U32.add(pc, at), pc) == at : U32} =
    Gr.eq([], [pc, at], Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{0n}}, Gr.G.v{1n}, {==})
  +ekc2 : {U32.add(U32.add(pc, 4), at2) == U32.add(U32.add(pc, at), Bl.Mode.consts(mx, my)) : U32} =
    Gr.eq([], [pc, at, Cd.Mode.size(mx), Cd.Mode.size(my)],
      Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}, Gr.G.v{3n}}, Gr.G.k{4}}},
      Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{2n}, Gr.G.v{3n}}}, {==})
  +hmw = {(%ekc : De.Code(De.Link.words(mw, n, Nil{}), m, _); hmw0) : De.Code(De.Link.words(mw, n, Nil{}), m, U32.add(pc, at))}
  +hb2 = {(%ekc2 : Bl.Block(rest, n, m, U32.add(pc, 4), _); hbrest) : Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, at), Bl.Mode.consts(mx, my)))}
  (hks,
   %Equal.sym(U32, U32.sub(U32.add(pc, at), pc), at, esub) : K.P2(De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, _), Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _)))), Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc),
     K.P2(De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, _), Cd.Mode.words(Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _)))), Nil{})), n, Nil{}), m, U32.add(pc, at)),
       Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, at), Bl.Mode.consts(Cd.Ref.mode(x, _), Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _)))))))));
   (hins, (hmw, hb2)))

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
  +hks2a = {(%epc4 :
    De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks2), n, Nil{}), m, _); hks2) :
    De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks2), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)))}
  +hks2b = {(%Equal.trans(List<&2, U32>, De.Link.words(List.reverse(&2, Cd.Word32, ks2), n, Nil{}),
      De.Link.words(List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks), mw), n, Nil{}),
      List.append(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), De.Link.words(mw, n, Nil{})),
      Equal.cong(List<&2, Cd.Word32>, List<&2, U32>, zs => De.Link.words(zs, n, Nil{}), List.reverse(&2, Cd.Word32, ks2), List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks), mw), rev.rev.go(mw, ks)),
      Equal.trans(List<&2, U32>, De.Link.words(List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks), mw), n, Nil{}),
        De.Link.words(List.reverse(&2, Cd.Word32, ks), n, De.Link.words(mw, n, Nil{})),
        List.append(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), De.Link.words(mw, n, Nil{})),
        Bl.link.append(List.reverse(&2, Cd.Word32, ks), mw, n, Nil{}),
        Bl.link.words.app(List.reverse(&2, Cd.Word32, ks), n, De.Link.words(mw, n, Nil{})))) :
    De.Code(_, m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))); hks2a) :
    De.Code(List.append(&2, U32, De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), De.Link.words(mw, n, Nil{})), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)))}
  instrs.block.fin(o, x, y, e, d, rest, at, ks, n, m, pc, hat, hins,
    Bl.code.split(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), De.Link.words(mw, n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), hks2b),
    hbrest)

def instrs.block.step(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32},
  hsplit: K.P2(De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc),
    De.Code(De.Link.words(Cd.Instrs.words(rest, U32.sub(U32.add(U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at))), Cd.Mode.size(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))))), 4),
      List.reverse.go(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), ks)), n, Nil{}), m,
      U32.add(pc, U32.from_nat(List.length(&2, U32, De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(o), e, d, Nil{}), n, Nil{})))))),
  go: @+at2: U32 -> @+ks2: List<&2, Cd.Word32> -> @+hat2: {at2 == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks2))) : U32} ->
    De.Code(De.Link.words(Cd.Instrs.words(rest, at2, ks2), n, Nil{}), m, U32.add(pc, 4)) ->
    K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks2), n, Nil{}), m, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n))),
      Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, 4), at2)))) ->
  K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))),
    Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, U32.add(pc, at))):
  (hins, hrest0) = hsplit
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +mw = Cd.Mode.words(mx, Cd.Mode.words(my, Nil{}))
  +at2 = U32.sub(U32.add(a2, Cd.Mode.size(my)), 4)
  +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
  +ins = Cd.Modes.instr(mx, my, Ma.Op.number(o), e, d, Nil{})
  +rw = Cd.Instrs.words(rest, at2, ks2)
  +hrest = {(%Equal.trans(Nat, List.length(&2, U32, De.Link.words(ins, n, Nil{})), List.length(&2, Cd.Word32, ins), 4n,
      link.len0(ins, n), modes.instr.len(mx, my, Ma.Op.number(o), e, d)) :
    De.Code(De.Link.words(rw, n, Nil{}), m, U32.add(pc, U32.from_nat(_))); hrest0) : De.Code(De.Link.words(rw, n, Nil{}), m, U32.add(pc, 4))}
  +emw : {U32.from_nat(List.length(&2, Cd.Word32, mw)) == Bl.Mode.consts(mx, my) : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Cd.Word32, mw)),
      U32.add(Cd.Mode.size(mx), U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(my, Nil{})))),
      U32.add(Cd.Mode.size(mx), Cd.Mode.size(my)),
      mode.words.len(x, at, Cd.Mode.words(my, Nil{})),
      Equal.cong(U32, U32, z => U32.add(Cd.Mode.size(mx), z), U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(my, Nil{}))), Cd.Mode.size(my),
        Equal.trans(U32, U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(my, Nil{}))), U32.add(Cd.Mode.size(my), 0), Cd.Mode.size(my),
          mode.words.len(y, a2, Nil{}), Bl.u32.add.zero(Cd.Mode.size(my)))))
  +eks2 : {U32.from_nat(List.length(&2, Cd.Word32, ks2)) == U32.add(Bl.Mode.consts(mx, my), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Cd.Word32, ks2)),
      U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks))),
      U32.add(Bl.Mode.consts(mx, my), U32.from_nat(List.length(&2, Cd.Word32, ks))),
      Equal.cong(Nat, U32, k => U32.from_nat(k), List.length(&2, Cd.Word32, ks2), Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks)), len.rev.go(mw, ks)),
      Equal.trans(U32, U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks))),
        U32.add(U32.from_nat(List.length(&2, Cd.Word32, mw)), U32.from_nat(List.length(&2, Cd.Word32, ks))),
        U32.add(Bl.Mode.consts(mx, my), U32.from_nat(List.length(&2, Cd.Word32, ks))),
        (%Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, mw)), Gr.U(List.length(&2, Cd.Word32, mw)), N.u32.from(List.length(&2, Cd.Word32, mw))) :
          {U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks))) == U32.add(_, U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32};
         %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, ks)), Gr.U(List.length(&2, Cd.Word32, ks)), N.u32.from(List.length(&2, Cd.Word32, ks))) :
          {U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks))) == U32.add(Gr.U(List.length(&2, Cd.Word32, mw)), _) : U32};
         %Equal.sym(U32, U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks))), Gr.U(Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks))), N.u32.from(Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks)))) :
          {_ == U32.add(Gr.U(List.length(&2, Cd.Word32, mw)), Gr.U(List.length(&2, Cd.Word32, ks))) : U32};
         Gr.nat(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks))),
        Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(List.length(&2, Cd.Word32, ks))), U32.from_nat(List.length(&2, Cd.Word32, mw)), Bl.Mode.consts(mx, my), emw)))
  +efour : {U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n) == U32.add(4, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)) : U32} =
    (%Equal.sym(U32, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), Gr.U(Q.times2(2n, 1n+List.length(&2, Cd.Instr, rest))), four.u32(1n+List.length(&2, Cd.Instr, rest))) :
      {_ == U32.add(4, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)) : U32};
     %Equal.sym(U32, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), Gr.U(Q.times2(2n, List.length(&2, Cd.Instr, rest))), four.u32(List.length(&2, Cd.Instr, rest))) :
      {Gr.U(Q.times2(2n, 1n+List.length(&2, Cd.Instr, rest))) == U32.add(4, _) : U32};
     %Q.times2.out(1n, 1n+List.length(&2, Cd.Instr, rest)) : {Gr.U(_) == U32.add(4, Gr.U(Q.times2(2n, List.length(&2, Cd.Instr, rest)))) : U32};
     %Q.times2.out(0n, 1n+List.length(&2, Cd.Instr, rest)) : {Gr.U(Nat.double(_)) == U32.add(4, Gr.U(Q.times2(2n, List.length(&2, Cd.Instr, rest)))) : U32};
     %Q.times2.out(1n, List.length(&2, Cd.Instr, rest)) : {Gr.U(Nat.double(Nat.double(1n+List.length(&2, Cd.Instr, rest)))) == U32.add(4, Gr.U(_)) : U32};
     %Q.times2.out(0n, List.length(&2, Cd.Instr, rest)) : {Gr.U(Nat.double(Nat.double(1n+List.length(&2, Cd.Instr, rest)))) == U32.add(4, Gr.U(Nat.double(_))) : U32};
     Gr.eq([Nat.double(Nat.double(List.length(&2, Cd.Instr, rest)))], [], Gr.G.n{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.k{4}, Gr.G.n{Li.E.v{0n}}}, {==}))
  +hat2 : {at2 == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks2))) : U32} =
    (%Equal.sym(U32, at, U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))), hat) :
      {U32.sub(U32.add(U32.add(_, Cd.Mode.size(mx)), Cd.Mode.size(my)), 4) == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks2))) : U32};
     %Equal.sym(U32, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.add(4, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)), efour) :
      {U32.sub(U32.add(U32.add(U32.add(_, U32.from_nat(List.length(&2, Cd.Word32, ks))), Cd.Mode.size(mx)), Cd.Mode.size(my)), 4) == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks2))) : U32};
     %Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Word32, ks2)), U32.add(Bl.Mode.consts(mx, my), U32.from_nat(List.length(&2, Cd.Word32, ks))), eks2) :
      {U32.sub(U32.add(U32.add(U32.add(U32.add(4, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, Cd.Word32, ks))), Cd.Mode.size(mx)), Cd.Mode.size(my)), 4) == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), _) : U32};
     Gr.eq([], [U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks)), Cd.Mode.size(mx), Cd.Mode.size(my)],
       Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.k{4}, Gr.G.v{0n}}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.v{3n}}, Gr.G.k{4}},
       Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{Gr.G.v{2n}, Gr.G.v{3n}}, Gr.G.v{1n}}}, {==}))
  instrs.block.after(o, x, y, e, d, rest, at, ks, n, m, pc, hat, efour, hins, go(at2)(ks2)(hat2)(hrest))

def instrs.block.go(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32},
  h: De.Code(De.Link.words(Cd.Instrs.words(xs, at, ks), n, Nil{}), m, pc)) ->
  K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))),
    Bl.Block(xs, n, m, pc, U32.add(pc, at))):
  match xs h:
    case Nil{} h0:
      ((%Equal.sym(U32, U32.add(pc, 0), pc, Bl.u32.add.zero(pc)) : De.Code(De.Link.words(List.reverse(&2, Cd.Word32, ks), n, Nil{}), m, _); h0), Unit{})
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
            modes.instr.app(mx, my, Ma.Op.number(o), e, d, rw)),
          Equal.trans(List<&2, U32>, De.Link.words(List.append(&2, Cd.Word32, ins, rw), n, Nil{}),
            De.Link.words(ins, n, De.Link.words(rw, n, Nil{})),
            List.append(&2, U32, De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{})),
            Bl.link.append(ins, rw, n, Nil{}),
            Bl.link.words.app(ins, n, De.Link.words(rw, n, Nil{})))) :
        De.Code(_, m, pc); h0) : De.Code(List.append(&2, U32, De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{})), m, pc)}
      instrs.block.step(o, x, y, e, d, rest, at, ks, n, m, pc, hat,
        Bl.code.split(De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{}), m, pc, h0a),
        +at3 => +ks3 => +hat3 => hr3 => instrs.block.go(rest, at3, ks3, n, m, U32.add(pc, 4), hat3, hr3))

def instrs.block.of(+xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  r: K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, Nil{}), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))),
    Bl.Block(xs, n, m, pc, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))))) ->
  Bl.Block(xs, n, m, pc, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))):
  (_, b) = r
  b

# LAW: Instrs.words in buffer 3 yields Bl.Block
def instrs.block(+xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  h: De.Code(De.Link.words(Cd.Instrs.words(xs, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), Nil{}), n, Nil{}), m, pc)) ->
  Bl.Block(xs, n, m, pc, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))):
  +hat = Equal.sym(U32, U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), 0), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n),
    Bl.u32.add.zero(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n)))
  instrs.block.of(xs, n, m, pc, instrs.block.go(xs, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), Nil{}, n, m, pc, hat, h))

# Function places and Bodies.link
# -------------------------------

# key k does not occur as any body's Fn.key in bs
def KeyAbsent(bs: List<&2, Cd.Body>, +k: List<&2, Word(8n)>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, _, _}, rest}:
      K.P2({Sd.Name.is_eq(k, Lk.Fn.key(f)) == False{} : Bool}, KeyAbsent(rest, k))

# all bodies in bs have distinct Fn.keys and accurate word counts
def BodiesOk(bs: List<&2, Cd.Body>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, n, ws}, rest}:
      K.P2({n == U32.from_nat(List.length(&2, Cd.Word32, ws)) : U32},
        K.P2(KeyAbsent(rest, Lk.Fn.key(f)), BodiesOk(rest)))

# Places.of preserves keys not present in bs
def places.absent(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +k: List<&2, Word(8n)>, ha: KeyAbsent(bs, k)) ->
  {Nm.Trie.get(U32, k, Lk.Places.of(bs, at, t)) == Nm.Trie.get(U32, k, t) : Maybe<&2, U32>}:
  match bs ha:
    case Nil{} _:
      {==}
    case Con{Cd.Body{+f, _, +n, _}, +rest} Tuple{+hne, hrest}:
      Equal.trans(Maybe<&2, U32>,
        Nm.Trie.get(U32, k, Lk.Places.of(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t))),
        Nm.Trie.get(U32, k, Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t)),
        Nm.Trie.get(U32, k, t),
        places.absent(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t), k, hrest),
        Nmp.get.other(U32, k, Lk.Fn.key(f), Some{at}, t, hne))

# Every body in bs has its Place.at AND its linked Code in buffer 3
def BodyIn(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +m: Mm.Buffers, b: Cd.Body) -> Data:
  match b:
    case Cd.Body{f, _, _, ws}:
      Sigma<&2, &2, U32, at => K.P2({Nm.Trie.get(U32, Lk.Fn.key(f), ps) == Some{at} : Maybe<&2, U32>},
        De.Code(De.Link.words(ws, Re.Nums{ps, ls}, Nil{}), m, at))>

def BodiesIn(bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +m: Mm.Buffers) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(BodyIn(ps, ls, m, b), BodiesIn(rest, ps, ls, m))

def bodies.in.step(+f: Nt.Fn, +top: Nat, +cnt: U32, +ws: List<&2, Cd.Word32>, +rest: List<&2, Cd.Body>,
  +at: U32, +t: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +m: Mm.Buffers,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Word32, ws)) : U32},
  +habs: KeyAbsent(rest, Lk.Fn.key(f)),
  hsplit: K.P2(De.Code(De.Link.words(ws, Re.Nums{Lk.Places.of(Con{Cd.Body{f, top, cnt, ws}, rest}, at, t), ls}, Nil{}), m, at),
    De.Code(Lk.Bodies.link(rest, Lk.Places.of(Con{Cd.Body{f, top, cnt, ws}, rest}, at, t), ls), m,
      U32.add(at, U32.from_nat(List.length(&2, U32, De.Link.words(ws, Re.Nums{Lk.Places.of(Con{Cd.Body{f, top, cnt, ws}, rest}, at, t), ls}, Nil{})))))),
  go: De.Code(Lk.Bodies.link(rest, Lk.Places.of(Con{Cd.Body{f, top, cnt, ws}, rest}, at, t), ls), m, U32.add(at, cnt)) ->
    BodiesIn(rest, Lk.Places.of(Con{Cd.Body{f, top, cnt, ws}, rest}, at, t), ls, m)) ->
  BodiesIn(Con{Cd.Body{f, top, cnt, ws}, rest}, Lk.Places.of(Con{Cd.Body{f, top, cnt, ws}, rest}, at, t), ls, m):
  (hws, hrest0) = hsplit
  +ps = Lk.Places.of(Con{Cd.Body{f, top, cnt, ws}, rest}, at, t)
  +ep : {Nm.Trie.get(U32, Lk.Fn.key(f), ps) == Some{at} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, Lk.Fn.key(f), ps),
      Nm.Trie.get(U32, Lk.Fn.key(f), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t)), Some{at},
      places.absent(rest, U32.add(at, cnt), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t), Lk.Fn.key(f), habs),
      Nmp.get.same(U32, Lk.Fn.key(f), Some{at}, t))
  +elen : {U32.from_nat(List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls}, Nil{}))) == cnt : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls}, Nil{}))),
      U32.from_nat(List.length(&2, Cd.Word32, ws)), cnt,
      Equal.cong(Nat, U32, k => U32.from_nat(k), List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls}, Nil{})), List.length(&2, Cd.Word32, ws), link.len0(ws, Re.Nums{ps, ls})),
      Equal.sym(U32, cnt, U32.from_nat(List.length(&2, Cd.Word32, ws)), ecnt))
  +hrest = {(%elen :
    De.Code(Lk.Bodies.link(rest, ps, ls), m, U32.add(at, _)); hrest0) : De.Code(Lk.Bodies.link(rest, ps, ls), m, U32.add(at, cnt))}
  ((at, (ep, hws)), go(hrest))

# LAW: Bodies.link in buffer 3 yields Place.at + De.Code for every body in bs
def bodies.in(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +m: Mm.Buffers,
  hok: BodiesOk(bs),
  hc: De.Code(Lk.Bodies.link(bs, Lk.Places.of(bs, at, t), ls), m, at)) ->
  BodiesIn(bs, Lk.Places.of(bs, at, t), ls, m):
  match bs hok:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{+f, +top, +cnt, +ws}, +rest} Tuple{+ecnt, Tuple{+habs, hok_r}}:
      +ps = Lk.Places.of(Con{Cd.Body{f, top, cnt, ws}, rest}, at, t)
      +hca = {(%Bl.link.words.app(ws, Re.Nums{ps, ls}, Lk.Bodies.link(rest, ps, ls)) :
        De.Code(_, m, at); hc) : De.Code(List.append(&2, U32, De.Link.words(ws, Re.Nums{ps, ls}, Nil{}), Lk.Bodies.link(rest, ps, ls)), m, at)}
      bodies.in.step(f, top, cnt, ws, rest, at, t, ls, m, ecnt, habs,
        Bl.code.split(De.Link.words(ws, Re.Nums{ps, ls}, Nil{}), Lk.Bodies.link(rest, ps, ls), m, at, hca),
        hr => bodies.in(rest, U32.add(at, cnt), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t), ls, m, hok_r, hr))
