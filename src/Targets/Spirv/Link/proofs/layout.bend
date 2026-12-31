import Base
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../impl.bend as Lk
import ./rel.bend as Re
import ../spec.bend as Ls
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Build/group.bend as Bg
import ./head.bend as Hd
import ./decode.bend as De
import ./block.bend as Bl
import ./nums.bend as Ln
import ../../Code/proofs/words_open.bend as Wop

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

def rev.rev.go(+a: List<&2, Cd.Word32>, +b: List<&2, Cd.Word32>) ->
  {List.reverse(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, a, b)) == List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, b), a) : List<&2, Cd.Word32>}:
  Equal.trans(List<&2, Cd.Word32>,
    List.reverse.go(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, a, b), Nil{}),
    List.reverse.go(&2, Cd.Word32, b, List.append(&2, Cd.Word32, a, Nil{})),
    List.append(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, b, Nil{}), a),
    K.rev.rev(Cd.Word32, a, b, Nil{}),
    Equal.trans(List<&2, Cd.Word32>,
      List.reverse.go(&2, Cd.Word32, b, List.append(&2, Cd.Word32, a, Nil{})),
      List.reverse.go(&2, Cd.Word32, b, a),
      List.append(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, b, Nil{}), a),
      Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs => List.reverse.go(&2, Cd.Word32, b, zs),
        List.append(&2, Cd.Word32, a, Nil{}), a, K.app.nil(Cd.Word32, a)),
      Equal.sym(List<&2, Cd.Word32>, List.append(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, b, Nil{}), a),
        List.reverse.go(&2, Cd.Word32, b, a), K.rev.app(Cd.Word32, b, Nil{}, a))))

def len.rev(+xs: List<&2, Cd.Word32>) -> {List.length(&2, Cd.Word32, List.reverse(&2, Cd.Word32, xs)) == List.length(&2, Cd.Word32, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, xs, Nil{})),
    Nat.add(List.length(&2, Cd.Word32, xs), 0n), List.length(&2, Cd.Word32, xs),
    K.rev.len(Cd.Word32, xs, Nil{}), K.add.zero(List.length(&2, Cd.Word32, xs)))

def modes.instr.app(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>) ->
  {Cd.Modes.instr(mx, my, o, e, d, r) == List.append(&2, Cd.Word32, Cd.Modes.instr(mx, my, o, e, d, Nil{}), r) : List<&2, Cd.Word32>}:
  match mx my:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      {==}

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
  Gr.eq([Nat.double(Nat.double(k))], [], Gr.G.n{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.k{4}, Gr.G.n{Li.E.v{0n}}}, {==})

# The words of a body, two by two
# -------------------------------

def Even(ws: List<&2, Cd.Word32>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{_, Nil{}}:
      False{}
    case Con{_, Con{_, rest}}:
      Even(rest)

def here.app(+a: List<&2, Cd.Word32>, +b: List<&2, Cd.Word32>, +n: Re.Nums, e: {Even(a) == True{} : Bool}) ->
  {Re.Words.here(n, List.append(&2, Cd.Word32, a, b)) == List.append(&2, Cd.Word32, Re.Words.here(n, a), Re.Words.here(n, b)) : List<&2, Cd.Word32>}:
  match a e:
    case Nil{} _:
      {==}
    case Con{_, Nil{}} e0:
      K.ff({Re.Words.here(n, List.append(&2, Cd.Word32, a, b)) == List.append(&2, Cd.Word32, Re.Words.here(n, a), Re.Words.here(n, b)) : List<&2, Cd.Word32>}, e0)
    case Con{+l, Con{+h, +rest}} e0:
      Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, v => Con{l, Con{Re.Hi.word(n, l, h), v}}, Re.Words.here(n, List.append(&2, Cd.Word32, rest, b)),
        List.append(&2, Cd.Word32, Re.Words.here(n, rest), Re.Words.here(n, b)), here.app(rest, b, n, e0))

def even.app(+a: List<&2, Cd.Word32>, +b: List<&2, Cd.Word32>, e: {Even(a) == True{} : Bool}, f: {Even(b) == True{} : Bool}) -> {Even(List.append(&2, Cd.Word32, a, b)) == True{} : Bool}:
  match a e:
    case Nil{} _:
      f
    case Con{_, Nil{}} e0:
      K.ff({Even(List.append(&2, Cd.Word32, a, b)) == True{} : Bool}, e0)
    case Con{_, Con{_, rest}} e0:
      even.app(rest, b, e0, f)

def here.len(ws: List<&2, Cd.Word32>, +n: Re.Nums) -> {List.length(&2, Cd.Word32, Re.Words.here(n, ws)) == List.length(&2, Cd.Word32, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, +rest}}:
      Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, Cd.Word32, Re.Words.here(n, rest)), List.length(&2, Cd.Word32, rest), here.len(rest, n))

def Modes(+x: Cd.Ref, +y: Cd.Ref, +a: U32, +b: U32) -> List<&2, Cd.Word32>:
  Cd.Mode.words(Cd.Ref.mode(x, a), Cd.Mode.words(Cd.Ref.mode(y, b), Nil{}))

def modes.here(+x: Cd.Ref, +y: Cd.Ref, +a: U32, +b: U32, +n: Re.Nums) -> {Re.Words.here(n, Modes(x, y, a, b)) == Re.Pool(n, x, Re.Pool(n, y, Nil{})) : List<&2, Cd.Word32>}:
  match x y:
    case Cd.Ref.const{_, _} Cd.Ref.const{_, _}: {==}
    case Cd.Ref.const{_, _} Cd.Ref.local{_}: {==}
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.const{_, _} Cd.Ref.reg{_}: {==}
    case Cd.Ref.const{_, _} Cd.Ref.any{}: {==}
    case Cd.Ref.local{_} Cd.Ref.const{_, _}: {==}
    case Cd.Ref.local{_} Cd.Ref.local{_}: {==}
    case Cd.Ref.local{_} Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.local{_} Cd.Ref.reg{_}: {==}
    case Cd.Ref.local{_} Cd.Ref.any{}: {==}
    case Cd.Ref.cell{_, _} Cd.Ref.const{_, _}: {==}
    case Cd.Ref.cell{_, _} Cd.Ref.local{_}: {==}
    case Cd.Ref.cell{_, _} Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.cell{_, _} Cd.Ref.reg{_}: {==}
    case Cd.Ref.cell{_, _} Cd.Ref.any{}: {==}
    case Cd.Ref.reg{_} Cd.Ref.const{_, _}: {==}
    case Cd.Ref.reg{_} Cd.Ref.local{_}: {==}
    case Cd.Ref.reg{_} Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.reg{_} Cd.Ref.reg{_}: {==}
    case Cd.Ref.reg{_} Cd.Ref.any{}: {==}
    case Cd.Ref.any{} Cd.Ref.const{_, _}: {==}
    case Cd.Ref.any{} Cd.Ref.local{_}: {==}
    case Cd.Ref.any{} Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.any{} Cd.Ref.reg{_}: {==}
    case Cd.Ref.any{} Cd.Ref.any{}: {==}

def modes.even(+x: Cd.Ref, +y: Cd.Ref, +a: U32, +b: U32) -> {Even(Modes(x, y, a, b)) == True{} : Bool}:
  match x y:
    case Cd.Ref.const{_, _} Cd.Ref.const{_, _}: {==}
    case Cd.Ref.const{_, _} Cd.Ref.local{_}: {==}
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.const{_, _} Cd.Ref.reg{_}: {==}
    case Cd.Ref.const{_, _} Cd.Ref.any{}: {==}
    case Cd.Ref.local{_} Cd.Ref.const{_, _}: {==}
    case Cd.Ref.local{_} Cd.Ref.local{_}: {==}
    case Cd.Ref.local{_} Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.local{_} Cd.Ref.reg{_}: {==}
    case Cd.Ref.local{_} Cd.Ref.any{}: {==}
    case Cd.Ref.cell{_, _} Cd.Ref.const{_, _}: {==}
    case Cd.Ref.cell{_, _} Cd.Ref.local{_}: {==}
    case Cd.Ref.cell{_, _} Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.cell{_, _} Cd.Ref.reg{_}: {==}
    case Cd.Ref.cell{_, _} Cd.Ref.any{}: {==}
    case Cd.Ref.reg{_} Cd.Ref.const{_, _}: {==}
    case Cd.Ref.reg{_} Cd.Ref.local{_}: {==}
    case Cd.Ref.reg{_} Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.reg{_} Cd.Ref.reg{_}: {==}
    case Cd.Ref.reg{_} Cd.Ref.any{}: {==}
    case Cd.Ref.any{} Cd.Ref.const{_, _}: {==}
    case Cd.Ref.any{} Cd.Ref.local{_}: {==}
    case Cd.Ref.any{} Cd.Ref.cell{_, _}: {==}
    case Cd.Ref.any{} Cd.Ref.reg{_}: {==}
    case Cd.Ref.any{} Cd.Ref.any{}: {==}

# Instrs.words -> Bl.Block
# ------------------------

def instrs.block.fin(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32},
  hins: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(Re.Op.here(n, o, d)), e, d, Nil{}), n, Nil{}), m, pc),
  hsplit: K.P2(De.Code(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))),
    De.Code(De.Link.words(Re.Pool(n, x, Re.Pool(n, y, Nil{})), n, Nil{}), m,
      U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, U32, De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{})))))),
  hbrest: Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, 4), U32.sub(U32.add(U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at))), Cd.Mode.size(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))))), 4)))) ->
  K.P2(De.Code(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))),
    Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, U32.add(pc, at))):
  (hks, hmw0) = hsplit
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +mw = Re.Pool(n, x, Re.Pool(n, y, Nil{}))
  +at2 = U32.sub(U32.add(a2, Cd.Mode.size(my)), 4)
  +elenk : {List.length(&2, U32, De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{})) == List.length(&2, Cd.Word32, ks) : Nat} =
    Equal.trans(Nat, List.length(&2, U32, De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{})),
      List.length(&2, Cd.Word32, Re.Words.here(n, List.reverse(&2, Cd.Word32, ks))), List.length(&2, Cd.Word32, ks),
      link.len.nil(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n), Equal.trans(Nat, List.length(&2, Cd.Word32, Re.Words.here(n, List.reverse(&2, Cd.Word32, ks))), List.length(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks)), List.length(&2, Cd.Word32, ks), here.len(List.reverse(&2, Cd.Word32, ks), n), len.rev(ks)))
  +ekc : {U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, U32, De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{})))) == U32.add(pc, at) : U32} =
    (%Equal.sym(Nat, List.length(&2, U32, De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{})), List.length(&2, Cd.Word32, ks), elenk) :
      {U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(_)) == U32.add(pc, at) : U32};
     %Equal.sym(U32, at, U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))), hat) :
      {U32.add(U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), U32.from_nat(List.length(&2, Cd.Word32, ks))) == U32.add(pc, _) : U32};
     Gr.eq([], [pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))],
       Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}}, {==}))
  +esub : {at == U32.sub(U32.add(pc, at), pc) : U32} =
    Gr.eq([], [pc, at], Gr.G.v{1n}, Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{0n}}, {==})
  +ekc2 : {U32.add(U32.add(pc, 4), at2) == U32.add(U32.add(pc, at), Bl.Mode.consts(mx, my)) : U32} =
    Gr.eq([], [pc, at, Cd.Mode.size(mx), Cd.Mode.size(my)],
      Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}, Gr.G.v{3n}}, Gr.G.k{4}}},
      Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{2n}, Gr.G.v{3n}}}, {==})
  +hmw = {(%ekc : De.Code(De.Link.words(mw, n, Nil{}), m, _); hmw0) : De.Code(De.Link.words(mw, n, Nil{}), m, U32.add(pc, at))}
  +hb2 = {(%ekc2 : Bl.Block(rest, n, m, U32.add(pc, 4), _); hbrest) : Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, at), Bl.Mode.consts(mx, my)))}
  (hks,
   %esub : K.P2(De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, _), Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _)))), Ma.Op.number(Re.Op.here(n, o, d)), e, d, Nil{}), n, Nil{}), m, pc),
     K.P2(De.Code(De.Link.words(Re.Pool(n, x, Re.Pool(n, y, Nil{})), n, Nil{}), m, U32.add(pc, at)),
       Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, at), Bl.Mode.consts(Cd.Ref.mode(x, _), Cd.Ref.mode(y, U32.add(_, Cd.Mode.size(Cd.Ref.mode(x, _)))))))));
   (hins, (hmw, hb2)))

def instrs.block.after(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32},
  +ev: {Even(List.reverse(&2, Cd.Word32, ks)) == True{} : Bool},
  +efour: {U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n) == U32.add(4, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)) : U32},
  hins: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(Re.Op.here(n, o, d)), e, d, Nil{}), n, Nil{}), m, pc),
  ih: K.P2(De.Code(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, List.reverse.go(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), ks))), n, Nil{}), m, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n))),
    Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, 4), U32.sub(U32.add(U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at))), Cd.Mode.size(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))))), 4))))) ->
  K.P2(De.Code(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))),
    Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, U32.add(pc, at))):
  (hks2, hbrest) = ih
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +mw = Cd.Mode.words(mx, Cd.Mode.words(my, Nil{}))
  +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
  +pw = Re.Pool(n, x, Re.Pool(n, y, Nil{}))
  +rk = List.reverse(&2, Cd.Word32, ks)
  +epool : {Re.Words.here(n, List.reverse(&2, Cd.Word32, ks2)) == List.append(&2, Cd.Word32, Re.Words.here(n, rk), pw) : List<&2, Cd.Word32>} =
    (%Equal.sym(List<&2, Cd.Word32>, List.reverse(&2, Cd.Word32, ks2), List.append(&2, Cd.Word32, rk, mw), rev.rev.go(mw, ks)) : {Re.Words.here(n, _) == List.append(&2, Cd.Word32, Re.Words.here(n, rk), pw) : List<&2, Cd.Word32>};
     %modes.here(x, y, at, a2, n) : {Re.Words.here(n, List.append(&2, Cd.Word32, rk, mw)) == List.append(&2, Cd.Word32, Re.Words.here(n, rk), _) : List<&2, Cd.Word32>};
     here.app(rk, mw, n, ev))
  +epc4 : {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)) == U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)) : U32} =
    (%Equal.sym(U32, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.add(4, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)), efour) :
      {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)) == U32.add(pc, _) : U32};
     Gr.eq([], [pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n)],
       Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, {==}))
  +hks2a = {(%epc4 : De.Code(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks2)), n, Nil{}), m, _); hks2) :
    De.Code(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks2)), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)))}
  +hks2b = {(%Equal.trans(List<&2, U32>, De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks2)), n, Nil{}),
      De.Link.words(List.append(&2, Cd.Word32, Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), pw), n, Nil{}),
      List.append(&2, U32, De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{}), De.Link.words(pw, n, Nil{})),
      Equal.cong(List<&2, Cd.Word32>, List<&2, U32>, zs => De.Link.words(zs, n, Nil{}), Re.Words.here(n, List.reverse(&2, Cd.Word32, ks2)), List.append(&2, Cd.Word32, Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), pw), epool),
      Equal.trans(List<&2, U32>, De.Link.words(List.append(&2, Cd.Word32, Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), pw), n, Nil{}),
        De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, De.Link.words(pw, n, Nil{})),
        List.append(&2, U32, De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{}), De.Link.words(pw, n, Nil{})),
        Bl.link.append(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), pw, n, Nil{}),
        Bl.link.words.app(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, De.Link.words(pw, n, Nil{})))) :
    De.Code(_, m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))); hks2a) :
    De.Code(List.append(&2, U32, De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{}), De.Link.words(pw, n, Nil{})), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)))}
  instrs.block.fin(o, x, y, e, d, rest, at, ks, n, m, pc, hat, hins,
    Bl.code.split(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{}), De.Link.words(pw, n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n)), hks2b),
    hbrest)

def instrs.block.step(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32},
  +ev: {Even(List.reverse(&2, Cd.Word32, ks)) == True{} : Bool},
  hsplit: K.P2(De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(Re.Op.here(n, o, d)), e, d, Nil{}), n, Nil{}), m, pc),
    De.Code(De.Link.words(Re.Words.here(n, Cd.Instrs.words(Re.Instrs.here(n, rest), U32.sub(U32.add(U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at))), Cd.Mode.size(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))))), 4),
      List.reverse.go(&2, Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), ks))), n, Nil{}), m,
      U32.add(pc, U32.from_nat(List.length(&2, U32, De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, at), Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Ma.Op.number(Re.Op.here(n, o, d)), e, d, Nil{}), n, Nil{})))))),
  go: @+at2: U32 -> @+ks2: List<&2, Cd.Word32> -> @+hat2: {at2 == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks2))) : U32} -> {Even(List.reverse(&2, Cd.Word32, ks2)) == True{} : Bool} ->
    De.Code(De.Link.words(Re.Words.here(n, Cd.Instrs.words(Re.Instrs.here(n, rest), at2, ks2)), n, Nil{}), m, U32.add(pc, 4)) ->
    K.P2(De.Code(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks2)), n, Nil{}), m, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, rest)), 2n))),
      Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(U32.add(pc, 4), at2)))) ->
  K.P2(De.Code(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(1n+List.length(&2, Cd.Instr, rest)), 2n))),
    Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, U32.add(pc, at))):
  (hins, hrest0) = hsplit
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +mw = Cd.Mode.words(mx, Cd.Mode.words(my, Nil{}))
  +at2 = U32.sub(U32.add(a2, Cd.Mode.size(my)), 4)
  +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
  +ins = Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e, d, Nil{})
  +rw = Re.Words.here(n, Cd.Instrs.words(Re.Instrs.here(n, rest), at2, ks2))
  +elen4 : {List.length(&2, U32, De.Link.words(ins, n, Nil{})) == 4n : Nat} =
    Equal.trans(Nat, List.length(&2, U32, De.Link.words(ins, n, Nil{})), List.length(&2, Cd.Word32, ins), 4n,
      link.len.nil(ins, n), modes.instr.len(mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e, d))
  +hrest = {(%elen4 : De.Code(De.Link.words(rw, n, Nil{}), m, U32.add(pc, U32.from_nat(_))); hrest0) : De.Code(De.Link.words(rw, n, Nil{}), m, U32.add(pc, 4))}
  +emw : {U32.from_nat(List.length(&2, Cd.Word32, mw)) == Bl.Mode.consts(mx, my) : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Cd.Word32, mw)),
      U32.add(Cd.Mode.size(mx), U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(my, Nil{})))),
      U32.add(Cd.Mode.size(mx), Cd.Mode.size(my)),
      mode.words.len(x, at, Cd.Mode.words(my, Nil{})),
      Equal.cong(U32, U32, z => U32.add(Cd.Mode.size(mx), z), U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(my, Nil{}))), Cd.Mode.size(my),
        Equal.trans(U32, U32.from_nat(List.length(&2, Cd.Word32, Cd.Mode.words(my, Nil{}))), U32.add(Cd.Mode.size(my), 0), Cd.Mode.size(my),
          mode.words.len(y, a2, Nil{}), H.u32.add.zero(Cd.Mode.size(my)))))
  +eks2 : {U32.from_nat(List.length(&2, Cd.Word32, ks2)) == U32.add(Bl.Mode.consts(mx, my), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, Cd.Word32, ks2)),
      U32.from_nat(Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks))),
      U32.add(Bl.Mode.consts(mx, my), U32.from_nat(List.length(&2, Cd.Word32, ks))),
      Equal.cong(Nat, U32, k => U32.from_nat(k), List.length(&2, Cd.Word32, ks2), Nat.add(List.length(&2, Cd.Word32, mw), List.length(&2, Cd.Word32, ks)), K.rev.len(Cd.Word32, mw, ks)),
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
  +efour = four.succ(List.length(&2, Cd.Instr, rest))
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
  +ev2 : {Even(List.reverse(&2, Cd.Word32, ks2)) == True{} : Bool} =
    (%Equal.sym(List<&2, Cd.Word32>, List.reverse(&2, Cd.Word32, ks2), List.append(&2, Cd.Word32, List.reverse(&2, Cd.Word32, ks), mw), rev.rev.go(mw, ks)) : {Even(_) == True{} : Bool};
     even.app(List.reverse(&2, Cd.Word32, ks), mw, ev, modes.even(x, y, at, a2)))
  instrs.block.after(o, x, y, e, d, rest, at, ks, n, m, pc, hat, ev, efour, hins, go(at2)(ks2)(hat2)(ev2)(hrest))

def instr.here(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>, +n: Re.Nums) ->
  {Re.Words.here(n, Cd.Modes.instr(mx, my, o, e, d, r)) == Cd.Modes.instr(mx, my, o, e, d, Re.Words.here(n, r)) : List<&2, Cd.Word32>}:
  match mx my:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      {==}

def instrs.block.go(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +hat: {at == U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), U32.from_nat(List.length(&2, Cd.Word32, ks))) : U32},
  +ev: {Even(List.reverse(&2, Cd.Word32, ks)) == True{} : Bool},
  h: De.Code(De.Link.words(Re.Words.here(n, Cd.Instrs.words(Re.Instrs.here(n, xs), at, ks)), n, Nil{}), m, pc)) ->
  K.P2(De.Code(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))),
    Bl.Block(xs, n, m, pc, U32.add(pc, at))):
  match xs h:
    case Nil{} h0:
      ((%Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc)) : De.Code(De.Link.words(Re.Words.here(n, List.reverse(&2, Cd.Word32, ks)), n, Nil{}), m, _); h0), Unit{})
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest} h0:
      +mx = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(mx))
      +my = Cd.Ref.mode(y, a2)
      +mw = Cd.Mode.words(mx, Cd.Mode.words(my, Nil{}))
      +at2 = U32.sub(U32.add(a2, Cd.Mode.size(my)), 4)
      +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
      +ins = Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e, d, Nil{})
      +rr = Cd.Instrs.words(Re.Instrs.here(n, rest), at2, ks2)
      +rw = Re.Words.here(n, rr)
      +h0a = {(%Equal.trans(List<&2, U32>, De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e, d, rw), n, Nil{}),
          De.Link.words(List.append(&2, Cd.Word32, ins, rw), n, Nil{}),
          List.append(&2, U32, De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{})),
          Equal.cong(List<&2, Cd.Word32>, List<&2, U32>, zs => De.Link.words(zs, n, Nil{}),
            Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e, d, rw), List.append(&2, Cd.Word32, ins, rw),
            modes.instr.app(mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e, d, rw)),
          Equal.trans(List<&2, U32>, De.Link.words(List.append(&2, Cd.Word32, ins, rw), n, Nil{}),
            De.Link.words(ins, n, De.Link.words(rw, n, Nil{})),
            List.append(&2, U32, De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{})),
            Bl.link.append(ins, rw, n, Nil{}),
            Bl.link.words.app(ins, n, De.Link.words(rw, n, Nil{})))) :
        De.Code(_, m, pc); (%instr.here(mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e, d, rr, n) : De.Code(De.Link.words(_, n, Nil{}), m, pc); (%Wop.words.open(Re.Op.here(n, o, d), x, y, e, d, Re.Instrs.here(n, rest), at, ks) : De.Code(De.Link.words(Re.Words.here(n, _), n, Nil{}), m, pc); h0))) : De.Code(List.append(&2, U32, De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{})), m, pc)}
      instrs.block.step(o, x, y, e, d, rest, at, ks, n, m, pc, hat, ev,
        Bl.code.split(De.Link.words(ins, n, Nil{}), De.Link.words(rw, n, Nil{}), m, pc, h0a),
        +at3 => +ks3 => +hat3 => +ev3 => hr3 => instrs.block.go(rest, at3, ks3, n, m, U32.add(pc, 4), hat3, ev3, hr3))

def instrs.block.of(+xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  r: K.P2(De.Code(De.Link.words(List.reverse(&2, Cd.Word32, Nil{}), n, Nil{}), m, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))),
    Bl.Block(xs, n, m, pc, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))))) ->
  Bl.Block(xs, n, m, pc, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))):
  (_, b) = r
  b

# LAW: Instrs.words in buffer 3 yields Bl.Block
def instrs.block(+xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  h: De.Code(De.Link.words(Re.Words.here(n, Cd.Instrs.words(Re.Instrs.here(n, xs), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), Nil{})), n, Nil{}), m, pc)) ->
  Bl.Block(xs, n, m, pc, U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))):
  +hat = Equal.sym(U32, U32.add(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), 0), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n),
    H.u32.add.zero(U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n)))
  instrs.block.of(xs, n, m, pc, instrs.block.go(xs, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n), Nil{}, n, m, pc, hat, {==}, h))

# Out.body -> arity word + Bl.Block
# ---------------------------------

def Body.ws(b: Cd.Body) -> List<&2, Cd.Word32>:
  match b:
    case Cd.Body{_, _, _, ws}:
      ws

def Block.end(+pc: U32, +xs: List<&2, Cd.Instr>) -> U32:
  U32.add(pc, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))

# the words behind the arity
def Out.rest(+n: Re.Nums, +cnt: U32, +xs: List<&2, Cd.Instr>) -> List<&2, U32>:
  De.Link.words(Re.Words.here(n, Cd.Instrs.words(Re.Instrs.here(n, xs), U32.shln(cnt, 2n), Nil{})), n, Nil{})

def out.rest.block(+cnt: U32, +xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, xs)) : U32}, h: De.Code(Out.rest(n, cnt, xs), m, pc)) -> Bl.Block(xs, n, m, pc, Block.end(pc, xs)):
  instrs.block(xs, n, m, pc, (%ecnt : De.Code(Out.rest(n, _, xs), m, pc); h))

# LAW: Out.body in buffer 3 at at_f yields F.At for the arity word and Bl.Block for xs at at_f + 1
def out.body.block(+cnt: U32, +top: Nat, +xs: List<&2, Cd.Instr>, +f: Nt.Fn, +arity: Nat,
  n: Re.Nums, +m: Mm.Buffers, +at_f: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, xs)) : U32},
  hc: De.Code(De.Link.words(Re.Body.here(n, Body.ws(Cd.Out.body(Re.Out.here(n, Cd.Out{cnt, top, xs}), f, arity))), n, Nil{}), m, at_f)) ->
  K.P2(F.At(m, 3, at_f, U32.from_nat(arity)),
    Bl.Block(xs, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n)))):
  match n hc:
    case Re.Nums{+ps, +ls, +ms} Tuple{ha, hrest}:
      (ha, out.rest.block(cnt, xs, Re.Nums{ps, ls, ms}, m, U32.add(at_f, 1), ecnt, hrest))

# A body that the machine may leave
# ---------------------------------
#
# ../../Build/group.bend, Words.left, puts one instruction and four words between the arity and the code. This machine only goes on behind them.

def Fn.is_def(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.def{_, _, _}:
      True{}
    case Nt.Fn.rt{_}:
      False{}

# the instruction, with the first one of the words behind it
def Front(+m: Mm.Buffers, +pc: U32) -> Data:
  Sigma<&2, &2, U32, x => K.P2(F.At(m, 3, pc, 189), K.P2(F.At(m, 3, U32.add(pc, 1), 3), K.P2(F.At(m, 3, U32.add(pc, 2), 0), K.P2(F.At(m, 3, U32.add(pc, 3), 8), F.At(m, 3, U32.add(pc, 4), x)))))>

# Bulk.words of the same file puts another instruction before the code of two functions of the collector: k says which one, and the code is d words on
def Skip(+k: Nat, +d: U32, +m: Mm.Buffers, +pc: U32) -> Data:
  K.P2(F.At(m, 3, pc, 189), K.P2(F.At(m, 3, U32.add(pc, 1), U32.from_nat(k)), K.P2(F.At(m, 3, U32.add(pc, 2), 0), F.At(m, 3, U32.add(pc, 3), d))))

def Fn.is_bulk(+f: Nt.Fn) -> Bool:
  Bool.not(U32.is_eq(Bg.Bulk.number(f), 0))

# the function f is at the place at, and its code comes one word after to
def Lead(+f: Nt.Fn, +m: Mm.Buffers, +at: U32, +to: U32) -> Data:
  Either<&2, &2, {to == at : U32}, Either<&2, &2, K.P2({Fn.is_def(f) == True{} : Bool}, K.P2(Front(m, U32.add(at, 1)), {to == U32.add(at, 8) : U32})),
    Sigma<&2, &2, Nat, k => K.P2(Li.Le(k, 3n), K.P2({Fn.is_bulk(f) == True{} : Bool}, K.P2(Skip(k, 4, m, U32.add(at, 1)), {to == U32.add(at, 4) : U32})))>>>

# the words ws of f are in buffer 3, as they are, with the front, or with the instruction for the collector
def Codes(+f: Nt.Fn, +n: Re.Nums, +m: Mm.Buffers, +at: U32, +ws: List<&2, Cd.Word32>) -> Data:
  Either<&2, &2, De.Code(De.Link.words(ws, n, Nil{}), m, at), Either<&2, &2, K.P2({Fn.is_def(f) == True{} : Bool}, De.Code(De.Link.words(Bg.Words.left(ws, f), n, Nil{}), m, at)),
    Sigma<&2, &2, Nat, k => K.P2(Li.Le(k, 3n), K.P2({Fn.is_bulk(f) == True{} : Bool}, De.Code(De.Link.words(Bg.Bulk.words(U32.from_nat(k), ws), n, Nil{}), m, at)))>>>

def add.four(+pc: U32) -> {U32.add(U32.add(U32.add(U32.add(pc, 1), 1), 1), 1) == U32.add(pc, 4) : U32}:
  Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, {==})

def add.five(+at: U32) -> {U32.add(U32.add(U32.add(U32.add(U32.add(at, 1), 1), 1), 1), 1) == U32.add(U32.add(at, 4), 1) : U32}:
  Gr.eq([], [at], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{1}}, {==})

def add.nine(+at: U32) -> {U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(at, 1), 1), 1), 1), 1), 1), 1), 1), 1) == U32.add(U32.add(at, 8), 1) : U32}:
  Gr.eq([], [at], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, Gr.G.k{1}}, {==})

def codes.plain(+f: Nt.Fn, +n: Re.Nums, +m: Mm.Buffers, +at: U32, +ws: List<&2, Cd.Word32>, +no: {Fn.is_def(f) == False{} : Bool}, +nb: {Fn.is_bulk(f) == False{} : Bool}, h: Codes(f, n, m, at, ws)) -> De.Code(De.Link.words(ws, n, Nil{}), m, at):
  match h:
    case Inl{c}: c
    case Inr{Inl{Tuple{+d, _}}}: K.ff(De.Code(De.Link.words(ws, n, Nil{}), m, at), Equal.trans(Bool, False{}, Fn.is_def(f), True{}, Equal.sym(Bool, Fn.is_def(f), False{}, no), d))
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{+d, _}}}}}: K.ff(De.Code(De.Link.words(ws, n, Nil{}), m, at), Equal.trans(Bool, False{}, Fn.is_bulk(f), True{}, Equal.sym(Bool, Fn.is_bulk(f), False{}, nb), d))

def codes.same3(+f: Nt.Fn, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +at: U32, +ws: List<&2, Cd.Word32>, +s3: Bl.Same3(m, m2), h: Codes(f, n, m, at, ws)) -> Codes(f, n, m2, at, ws):
  match h:
    case Inl{c}: Inl{Bl.code.same3(De.Link.words(ws, n, Nil{}), m, m2, at, s3, c)}
    case Inr{Inl{Tuple{d, c}}}: Inr{Inl{(d, Bl.code.same3(De.Link.words(Bg.Words.left(ws, f), n, Nil{}), m, m2, at, s3, c))}}
    case Inr{Inr{Tuple{+k, Tuple{l, Tuple{d, c}}}}}: Inr{Inr{(k, (l, (d, Bl.code.same3(De.Link.words(Bg.Bulk.words(U32.from_nat(k), ws), n, Nil{}), m, m2, at, s3, c))))}}

# LEMMA: the first word is at the place, and the other ones are where the lead goes
def codes.lead(+f: Nt.Fn, n: Re.Nums, +m: Mm.Buffers, +at: U32, +w: Cd.Word32, +ws: List<&2, Cd.Word32>, h: Codes(f, n, m, at, Con{w, ws})) ->
  K.P2(F.At(m, 3, at, Re.Number(n, w)), Sigma<&2, &2, U32, to => K.P2(Lead(f, m, at, to), De.Code(De.Link.words(ws, n, Nil{}), m, U32.add(to, 1)))>):
  match n h:
    case Re.Nums{_, _, _} Inl{Tuple{h0, hr}}:
      (h0, (at, (Inl{{==}}, hr)))
    case Re.Nums{+ps, +ls, +ms} Inr{Inl{Tuple{d, Tuple{h0, Tuple{i0, Tuple{i1, Tuple{i2, Tuple{i3, Tuple{i4, Tuple{_, Tuple{_, Tuple{_, hr}}}}}}}}}}}}:
      +pc = U32.add(at, 1)
      (h0, (U32.add(at, 8), (Inr{Inl{(d, ((Lk.Word32.number(Cd.Word32.fn{Bg.Fn.early(f)}, ps, ls),
          (i0, (i1, ((%De.add.two(pc) : F.At(m, 3, _, 0); i2), ((%De.add.three(pc) : F.At(m, 3, _, 8); i3), (%add.four(pc) : F.At(m, 3, _, Lk.Word32.number(Cd.Word32.fn{Bg.Fn.early(f)}, ps, ls)); i4)))))), {==}))}},
        (%add.nine(at) : De.Code(De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{}), m, _); hr))))
    case Re.Nums{+ps, +ls, +ms} Inr{Inr{Tuple{+k, Tuple{l, Tuple{d, Tuple{h0, Tuple{i0, Tuple{i1, Tuple{i2, Tuple{i3, hr}}}}}}}}}}:
      +pc = U32.add(at, 1)
      (h0, (U32.add(at, 4), (Inr{Inr{(k, (l, (d, ((i0, (i1, ((%De.add.two(pc) : F.At(m, 3, _, 0); i2), (%De.add.three(pc) : F.At(m, 3, _, 4); i3)))), {==}))))}},
        (%add.five(at) : De.Code(De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{}), m, _); hr))))

def out.body.codes.of(+cnt: U32, +xs: List<&2, Cd.Instr>, +f: Nt.Fn, +arity: Nat, n: Re.Nums, +m: Mm.Buffers, +at_f: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, xs)) : U32},
  h: K.P2(F.At(m, 3, at_f, Re.Number(n, Cd.Word32.k{U32.from_nat(arity)})), Sigma<&2, &2, U32, to => K.P2(Lead(f, m, at_f, to), De.Code(Out.rest(n, cnt, xs), m, U32.add(to, 1)))>)) ->
  K.P2(F.At(m, 3, at_f, U32.from_nat(arity)), Sigma<&2, &2, U32, to => K.P2(Lead(f, m, at_f, to), Bl.Block(xs, n, m, U32.add(to, 1), Block.end(U32.add(to, 1), xs)))>):
  match n h:
    case Re.Nums{+ps, +ls, +ms} Tuple{ha, Tuple{+to, Tuple{hl, hr}}}:
      (ha, (to, (hl, out.rest.block(cnt, xs, Re.Nums{ps, ls, ms}, m, U32.add(to, 1), ecnt, hr))))

# LAW: the body of a function, with or without the front
def out.body.codes(+cnt: U32, +top: Nat, +xs: List<&2, Cd.Instr>, +f: Nt.Fn, +arity: Nat, +n: Re.Nums, +m: Mm.Buffers, +at_f: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, xs)) : U32},
  hc: Codes(f, n, m, at_f, Re.Body.here(n, Body.ws(Cd.Out.body(Re.Out.here(n, Cd.Out{cnt, top, xs}), f, arity))))) ->
  K.P2(F.At(m, 3, at_f, U32.from_nat(arity)), Sigma<&2, &2, U32, to => K.P2(Lead(f, m, at_f, to), Bl.Block(xs, n, m, U32.add(to, 1), Block.end(U32.add(to, 1), xs)))>):
  out.body.codes.of(cnt, xs, f, arity, n, m, at_f, ecnt,
    codes.lead(f, n, m, at_f, Cd.Word32.k{U32.from_nat(arity)}, Re.Words.here(n, Cd.Instrs.words(Re.Instrs.here(n, xs), U32.shln(cnt, 2n), Nil{})), hc))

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

def bodies.link.step(+len: U32, +ws: List<&2, Cd.Word32>, +rest: List<&2, Cd.Body>,
  +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32,
  +elen: {len == U32.from_nat(List.length(&2, Cd.Word32, ws)) : U32},
  hsplit: K.P2(De.Code(De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{}), m, at),
    De.Code(Lk.Bodies.link(rest, ps, ls), m, U32.add(at, U32.from_nat(List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{})))))),
  go: De.Code(Lk.Bodies.link(rest, ps, ls), m, U32.add(at, len)) -> BodiesCode(rest, Re.Nums{ps, ls, ms}, m, U32.add(at, len))) ->
  K.P2(De.Code(De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{}), m, at), BodiesCode(rest, Re.Nums{ps, ls, ms}, m, U32.add(at, len))):
  (hws, hrest0) = hsplit
  +ecnt : {U32.from_nat(List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{}))) == len : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{}))),
      U32.from_nat(List.length(&2, Cd.Word32, ws)), len,
      Equal.cong(Nat, U32, k => U32.from_nat(k), List.length(&2, U32, De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{})),
        List.length(&2, Cd.Word32, ws), link.len.nil(ws, Re.Nums{ps, ls, ms})),
      Equal.sym(U32, len, U32.from_nat(List.length(&2, Cd.Word32, ws)), elen))
  +hrest = {(%ecnt : De.Code(Lk.Bodies.link(rest, ps, ls), m, U32.add(at, _)); hrest0) : De.Code(Lk.Bodies.link(rest, ps, ls), m, U32.add(at, len))}
  (hws, go(hrest))

# LAW: Bodies.link in buffer 3 yields De.Code for every body in bs at its running offset
def bodies.link.at(bs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32,
  hlen: BodiesLen(bs), hc: De.Code(Lk.Bodies.link(bs, ps, ls), m, at)) ->
  BodiesCode(bs, Re.Nums{ps, ls, ms}, m, at):
  match bs hlen:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{_, _, +len, +ws}, +rest} Tuple{+elen, hlen_r}:
      +hca = {(%Bl.link.words.app(ws, Re.Nums{ps, ls, ms}, Lk.Bodies.link(rest, ps, ls)) :
        De.Code(_, m, at); hc) : De.Code(List.append(&2, U32, De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{}), Lk.Bodies.link(rest, ps, ls)), m, at)}
      bodies.link.step(len, ws, rest, ps, ls, ms, m, at, elen,
        Bl.code.split(De.Link.words(ws, Re.Nums{ps, ls, ms}, Nil{}), Lk.Bodies.link(rest, ps, ls), m, at, hca),
        hr => bodies.link.at(rest, ps, ls, ms, m, U32.add(at, len), hlen_r, hr))

# The bodies as each has its own headers
# --------------------------------------

def Body.at(+n: Re.Nums, b: Cd.Body) -> Cd.Body:
  match b:
    case Cd.Body{+f, top, len, ws}:
      Cd.Body{f, top, len, Re.Body.here(Re.Nums.at(n, f), ws)}

def Bodies.at(+n: Re.Nums, bs: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{Body.at(n, b), Bodies.at(n, rest)}

def body.here.len(ws: List<&2, Cd.Word32>, +n: Re.Nums) -> {List.length(&2, Cd.Word32, Re.Body.here(n, ws)) == List.length(&2, Cd.Word32, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Cd.Word32, Re.Words.here(n, rest)), List.length(&2, Cd.Word32, rest), here.len(rest, n))

# the bodies of a program with marks on its jumps
def Fun.here(+n: Re.Nums, f: Nt.Fun) -> Cd.Body:
  match f:
    case Nt.Fun{+g, +k, c}:
      Cd.Out.body(Re.Out.here(Re.Nums.at(n, g), Cd.Ins.code(c, k, Cd.Out{0, k, Nil{}})), g, k)

def Funs.here(+n: Re.Nums, fs: List<&2, Nt.Fun>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match fs:
    case Nil{}:
      r
    case Con{f, rest}:
      Con{Fun.here(n, f), Funs.here(n, rest, r)}

def Parts.here(+n: Re.Nums, ps: List<&2, Nt.Part>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match ps:
    case Nil{}:
      r
    case Con{Nt.Part{_, fs}, rest}:
      Funs.here(n, fs, Parts.here(n, rest, r))

def Source.here(+n: Re.Nums, c: Rp.Source) -> List<&2, Cd.Body>:
  match c:
    case Rp.Source{rs, ss, ps}:
      Parts.here(n, ps, Funs.here(n, rs, Funs.here(n, ss, Nil{})))

# without marks they are those of the source
def to.plain(d: Cd.Word32, o: Ma.Op) -> {Bg.Op.to(o, d, False{}) == o : Ma.Op}:
  match d o:
    case Cd.Word32.k{_} _: {==}
    case Cd.Word32.label{_} _: {==}
    case Cd.Word32.high{_, _} _: {==}
    case Cd.Word32.fn{Nt.Fn.rt{_}} _: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.flo{_}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.eq{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.lt{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.kind{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.high{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.low{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.near{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.no{_}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.move{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.add{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.sub{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.mul{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.div{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.mod{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.and{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.or{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.xor{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.shl{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.shr{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.ones{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.zeros{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.log{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.nat_add{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.nat_mul{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.nat_sub{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.tag{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.half{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.with_low{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.slot{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.plus{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.minus{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.span{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.at{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.words{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.keep{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.own{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.cons{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.snoc{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.bool{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.label{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.build{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.odd{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.size{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.load{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.byte{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.flat_get{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.left{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.right{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.from{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.count{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.arr{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.new{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.move_two{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.arg{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.arg_two{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.call_arg{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.call_arg_two{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.store{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.put{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.flat_set{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.set{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.cell{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.cell_two{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.go{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.jump{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.jump_one{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.jump_two{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.goto{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.goto_one{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.call{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.call_one{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.return{}: {==}
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}} Ma.Op.host{}: {==}

def instrs.plain(xs: List<&2, Cd.Instr>, +ps: Pl.Places, +ls: Lb.Labels) -> {Re.Instrs.here(Re.Nums{ps, ls, Nil{}}, xs) == xs : List<&2, Cd.Instr>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      %Equal.sym(Ma.Op, Bg.Op.to(o, d, False{}), o, to.plain(d, o)) : {Con{Cd.Instr{_, x, y, e, d}, Re.Instrs.here(Re.Nums{ps, ls, Nil{}}, rest)} == Con{Cd.Instr{o, x, y, e, d}, rest} : List<&2, Cd.Instr>}
      Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, v => Con{Cd.Instr{o, x, y, e, d}, v}, Re.Instrs.here(Re.Nums{ps, ls, Nil{}}, rest), rest, instrs.plain(rest, ps, ls))

def out.plain(o: Cd.Out, +ps: Pl.Places, +ls: Lb.Labels) -> {Re.Out.here(Re.Nums{ps, ls, Nil{}}, o) == o : Cd.Out}:
  match o:
    case Cd.Out{+c, +top, +xs}:
      Equal.cong(List<&2, Cd.Instr>, Cd.Out, v => Cd.Out{c, top, v}, Re.Instrs.here(Re.Nums{ps, ls, Nil{}}, xs), xs, instrs.plain(xs, ps, ls))

def fun.plain(f: Nt.Fun, +ps: Pl.Places, +ls: Lb.Labels) -> {Fun.here(Re.Nums{ps, ls, Nil{}}, f) == Cd.Fun.body(f) : Cd.Body}:
  match f:
    case Nt.Fun{+g, +k, +c}:
      +o = Cd.Ins.code(c, k, Cd.Out{0, k, Nil{}})
      Equal.cong(Cd.Out, Cd.Body, v => Cd.Out.body(v, g, k), Re.Out.here(Re.Nums{ps, ls, Nil{}}, o), o, out.plain(o, ps, ls))

def funs.plain(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels) -> {Funs.here(Re.Nums{ps, ls, Nil{}}, fs, r) == Ls.Funs.bodies(fs, r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %Equal.sym(Cd.Body, Fun.here(Re.Nums{ps, ls, Nil{}}, f), Cd.Fun.body(f), fun.plain(f, ps, ls)) : {Con{_, Funs.here(Re.Nums{ps, ls, Nil{}}, rest, r)} == Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, r)} : List<&2, Cd.Body>}
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, v => Con{Cd.Fun.body(f), v}, Funs.here(Re.Nums{ps, ls, Nil{}}, rest, r), Ls.Funs.bodies(rest, r), funs.plain(rest, r, ps, ls))

def parts.plain(qs: List<&2, Nt.Part>, +r: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels) -> {Parts.here(Re.Nums{ps, ls, Nil{}}, qs, r) == Ls.Parts.bodies(qs, r) : List<&2, Cd.Body>}:
  match qs:
    case Nil{}:
      {==}
    case Con{Nt.Part{_, +fs}, +rest}:
      %parts.plain(rest, r, ps, ls) : {Funs.here(Re.Nums{ps, ls, Nil{}}, fs, Parts.here(Re.Nums{ps, ls, Nil{}}, rest, r)) == Ls.Funs.bodies(fs, _) : List<&2, Cd.Body>}
      funs.plain(fs, Parts.here(Re.Nums{ps, ls, Nil{}}, rest, r), ps, ls)

def source.plain(c: Rp.Source, +ps: Pl.Places, +ls: Lb.Labels) -> {Source.here(Re.Nums{ps, ls, Nil{}}, c) == Ls.Source.bodies(c) : List<&2, Cd.Body>}:
  match c:
    case Rp.Source{+rs, +ss, +qs}:
      +n : Re.Nums = Re.Nums{ps, ls, Nil{}}
      %funs.plain(ss, Nil{}, ps, ls) : {Parts.here(n, qs, Funs.here(n, rs, Funs.here(n, ss, Nil{}))) == Ls.Parts.bodies(qs, Ls.Funs.bodies(rs, _)) : List<&2, Cd.Body>}
      %funs.plain(rs, Funs.here(n, ss, Nil{}), ps, ls) : {Parts.here(n, qs, Funs.here(n, rs, Funs.here(n, ss, Nil{}))) == Ls.Parts.bodies(qs, _) : List<&2, Cd.Body>}
      parts.plain(qs, Funs.here(n, rs, Funs.here(n, ss, Nil{})), ps, ls)

def bodies.at.len(bs: List<&2, Cd.Body>, +n: Re.Nums, h: BodiesLen(bs)) -> BodiesLen(Bodies.at(n, bs)):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{+f, _, +len, +ws}, +rest} Tuple{e, hr}:
      ((%Equal.sym(Nat, List.length(&2, Cd.Word32, Re.Body.here(Re.Nums.at(n, f), ws)), List.length(&2, Cd.Word32, ws), body.here.len(ws, Re.Nums.at(n, f))) : {len == U32.from_nat(_) : U32}; e), bodies.at.len(rest, n, hr))

# without marks they are the bodies
def bodies.at.plain(bs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels) -> {Bodies.at(Re.Nums{ps, ls, Nil{}}, bs) == bs : List<&2, Cd.Body>}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, +top, +len, +ws}, +rest}:
      %Equal.sym(List<&2, Cd.Word32>, Re.Body.here(Re.Nums{ps, ls, Nil{}}, ws), ws, Hd.body.plain(ws, ps, ls)) :
        {Con{Cd.Body{f, top, len, _}, Bodies.at(Re.Nums{ps, ls, Nil{}}, rest)} == Con{Cd.Body{f, top, len, ws}, rest} : List<&2, Cd.Body>}
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, v => Con{Cd.Body{f, top, len, ws}, v}, Bodies.at(Re.Nums{ps, ls, Nil{}}, rest), rest, bodies.at.plain(rest, ps, ls))

# the body b is in buffer 3 at its place, with its own headers, and maybe with the front
def BodyIn(+n: Re.Nums, +m: Mm.Buffers, b: Cd.Body) -> Data:
  match b:
    case Cd.Body{+f, _, _, ws}:
      Sigma<&2, &2, U32, at_f => K.P2(Re.Place.at(n, f, at_f), Codes(f, Re.Nums.at(n, f), m, at_f, Re.Body.here(Re.Nums.at(n, f), ws)))>

def BodiesIn(bs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(BodyIn(n, m, b), BodiesIn(rest, n, m))

def bodies.places.code(bs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32,
  hp: Ln.PlacesAt(bs, at, Re.Nums{ps, ls, ms}), hc: BodiesCode(Bodies.at(Re.Nums{ps, ls, ms}, bs), Re.Nums{ps, ls, ms}, m, at)) -> BodiesIn(bs, Re.Nums{ps, ls, ms}, m):
  match bs hp hc:
    case Nil{} _ _:
      Unit{}
    case Con{Cd.Body{_, _, +len, _}, +rest} Tuple{hp0, hpr} Tuple{hc0, hcr}:
      ((at, (hp0, Inl{hc0})), bodies.places.code(rest, ps, ls, ms, m, U32.add(at, len), hpr, hcr))

# The bodies with something in front
# ----------------------------------
#
# The compiler for many lanes puts the front on some bodies of each home, and the instruction for the collector on two bodies of the runtime. So a list
# of bodies is related to the linked one body by body.

def Body.fn(b: Cd.Body) -> Nt.Fn:
  match b:
    case Cd.Body{f, _, _, _}:
      f

# c is b as the linker gets it: that of a def as it is or with Words.left, that of the runtime as Bulk.of gives it
def Fronted(+b: Cd.Body, +c: Cd.Body) -> Data:
  Either<&2, &2, K.P2({Fn.is_def(Body.fn(b)) == True{} : Bool}, Sigma<&2, &2, Bool, q => {c == Bg.Body.left(q, b) : Cd.Body}>), K.P2({Fn.is_def(Body.fn(b)) == False{} : Bool}, {c == Bg.Bulk.of(b) : Cd.Body})>

def Fronts(bs: List<&2, Cd.Body>, cs: List<&2, Cd.Body>) -> Data:
  match bs cs:
    case Nil{} Nil{}:
      Unit
    case Con{+b, bs1} Con{+c, cs1}:
      K.P2(Fronted(b, c), Fronts(bs1, cs1))
    case _ _:
      Empty

# what the linker gives for the bodies cs from the place at on
def There(+cs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +at: U32) -> Data:
  K.P2(Ln.PlacesAt(cs, at, n), BodiesCode(cs, n, m, at))

# the body b is there, and the bodies cs behind it from some place on
def First(+b: Cd.Body, +cs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers) -> Data:
  K.P2(BodyIn(n, m, b), Sigma<&2, &2, U32, to => There(cs, n, m, to)>)

def first.plain(+f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +cs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32,
  h: There(Con{Body.at(Re.Nums{ps, ls, ms}, Cd.Body{f, top, len, ws}), cs}, Re.Nums{ps, ls, ms}, m, at)) -> First(Cd.Body{f, top, len, ws}, cs, Re.Nums{ps, ls, ms}, m):
  match h:
    case Tuple{Tuple{p, pr}, Tuple{c, cr}}:
      ((at, (p, Inl{c})), (U32.add(at, len), (pr, cr)))

def first.left(q: Bool, +f: Nt.Fn, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +cs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32, +d: {Fn.is_def(f) == True{} : Bool},
  h: There(Con{Bg.Body.left(q, Body.at(Re.Nums{ps, ls, ms}, Cd.Body{f, top, len, ws})), cs}, Re.Nums{ps, ls, ms}, m, at)) -> First(Cd.Body{f, top, len, ws}, cs, Re.Nums{ps, ls, ms}, m):
  match q h:
    case False{} h0:
      first.plain(f, top, len, ws, cs, ps, ls, ms, m, at, h0)
    case True{} Tuple{Tuple{p, pr}, Tuple{c, cr}}:
      ((at, (p, Inr{Inl{(d, c)}})), (U32.add(at, Cd.Words.count(Bg.Words.left(Re.Body.here(Re.Nums.at(Re.Nums{ps, ls, ms}, f), ws), f))), (pr, cr)))

# which instruction Bulk.of puts before the code of f, if any
def Which(+f: Nt.Fn) -> Data:
  Either<&2, &2, {Bg.Bulk.number(f) == 0 : U32}, Sigma<&2, &2, Nat, k => K.P2(Li.Le(k, 3n), K.P2({Fn.is_bulk(f) == True{} : Bool}, K.P2({Bg.Bulk.number(f) == U32.from_nat(k) : U32}, {U32.is_eq(U32.from_nat(k), 0) == False{} : Bool})))>>

def which(f: Nt.Fn) -> Which(f):
  match f:
    case Nt.Fn.def{_, _, _}: Inl{{==}}
    case Nt.Fn.rt{0n}: Inl{{==}}
    case Nt.Fn.rt{1n}: Inl{{==}}
    case Nt.Fn.rt{2n}: Inl{{==}}
    case Nt.Fn.rt{3n}: Inl{{==}}
    case Nt.Fn.rt{4n}: Inl{{==}}
    case Nt.Fn.rt{5n}: Inl{{==}}
    case Nt.Fn.rt{6n}: Inl{{==}}
    case Nt.Fn.rt{7n}: Inl{{==}}
    case Nt.Fn.rt{8n}: Inl{{==}}
    case Nt.Fn.rt{9n}: Inl{{==}}
    case Nt.Fn.rt{10n}: Inl{{==}}
    case Nt.Fn.rt{11n}: Inr{(2n, ({==}, ({==}, ({==}, {==}))))}
    case Nt.Fn.rt{12n}: Inr{(1n, ({==}, ({==}, ({==}, {==}))))}
    case Nt.Fn.rt{13n+_}: Inl{{==}}

def first.skip(+f: Nt.Fn, +k: Nat, +l: Li.Le(k, 3n), +b: {Fn.is_bulk(f) == True{} : Bool}, +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +cs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32,
  h: There(Con{Bg.Bulk.body(U32.from_nat(k), Body.at(Re.Nums{ps, ls, ms}, Cd.Body{f, top, len, ws})), cs}, Re.Nums{ps, ls, ms}, m, at)) -> First(Cd.Body{f, top, len, ws}, cs, Re.Nums{ps, ls, ms}, m):
  match h:
    case Tuple{Tuple{p, pr}, Tuple{c, cr}}:
      ((at, (p, Inr{Inr{(k, (l, (b, c)))}})), (U32.add(at, U32.add(len, 4)), (pr, cr)))

def first.bulk(+f: Nt.Fn, w: Which(f), +top: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +cs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32,
  h: There(Con{Bg.Bulk.if(Bg.Bulk.number(f), Body.at(Re.Nums{ps, ls, ms}, Cd.Body{f, top, len, ws})), cs}, Re.Nums{ps, ls, ms}, m, at)) -> First(Cd.Body{f, top, len, ws}, cs, Re.Nums{ps, ls, ms}, m):
  match w:
    case Inl{+e}:
      +n = {Re.Nums{ps, ls, ms} : Re.Nums}
      first.plain(f, top, len, ws, cs, ps, ls, ms, m, at, (%e : There(Con{Bg.Bulk.if(_, Body.at(n, Cd.Body{f, top, len, ws})), cs}, n, m, at); h))
    case Inr{Tuple{+k, Tuple{+l, Tuple{+b, Tuple{+e, +z}}}}}:
      +n = {Re.Nums{ps, ls, ms} : Re.Nums}
      first.skip(f, k, l, b, top, len, ws, cs, ps, ls, ms, m, at,
        (%z : There(Con{Bool.pick(Cd.Body, _, Body.at(n, Cd.Body{f, top, len, ws}), Bg.Bulk.body(U32.from_nat(k), Body.at(n, Cd.Body{f, top, len, ws}))), cs}, n, m, at);
          %e : There(Con{Bg.Bulk.if(_, Body.at(n, Cd.Body{f, top, len, ws})), cs}, n, m, at); h))

def first.of(+b: Cd.Body, +c: Cd.Body, +cs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32, r: Fronted(Body.at(Re.Nums{ps, ls, ms}, b), c), h: There(Con{c, cs}, Re.Nums{ps, ls, ms}, m, at)) -> First(b, cs, Re.Nums{ps, ls, ms}, m):
  match b r:
    case Cd.Body{+f, +top, +len, +ws} Inl{Tuple{d, Tuple{+q, e}}}:
      first.left(q, f, top, len, ws, cs, ps, ls, ms, m, at, d, (%e : There(Con{_, cs}, Re.Nums{ps, ls, ms}, m, at); h))
    case Cd.Body{+f, +top, +len, +ws} Inr{Tuple{_, e}}:
      first.bulk(f, which(f), top, len, ws, cs, ps, ls, ms, m, at, (%e : There(Con{_, cs}, Re.Nums{ps, ls, ms}, m, at); h))

def first.then(+b: Cd.Body, +bs: List<&2, Cd.Body>, +cs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, h: First(b, cs, n, m), go: @+to: U32 -> There(cs, n, m, to) -> BodiesIn(bs, n, m)) -> BodiesIn(Con{b, bs}, n, m):
  (y, z) = h
  (+to, t) = z
  (y, go(to)(t))

# LAW: the bodies bs are there when the linked ones are bs with these fronts
def fronts.code(bs: List<&2, Cd.Body>, cs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, +at: U32, r: Fronts(Bodies.at(Re.Nums{ps, ls, ms}, bs), cs), h: There(cs, Re.Nums{ps, ls, ms}, m, at)) -> BodiesIn(bs, Re.Nums{ps, ls, ms}, m):
  match bs cs r h:
    case Nil{} Nil{} _ _:
      Unit{}
    case Nil{} Con{_, _} r0 _:
      Empty.absurd(Unit, r0)
    case Con{+b, +bs1} Nil{} r0 _:
      Empty.absurd(BodiesIn(Con{b, bs1}, Re.Nums{ps, ls, ms}, m), r0)
    case Con{+b, +bs1} Con{+c, +cs1} Tuple{x, +rr} h0:
      first.then(b, bs1, cs1, Re.Nums{ps, ls, ms}, m, first.of(b, c, cs1, ps, ls, ms, m, at, x, h0), +to => t => fronts.code(bs1, cs1, ps, ls, ms, m, to, rr, t))

# LAW: Bodies.link with Bodies.places yields Place.at and De.Code at the same offset for every body
def bodies.link.marked(+bs: List<&2, Cd.Body>, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers,
  hlen: BodiesLen(bs), hdist: Ln.DistinctKeys(bs),
  hc: De.Code(Lk.Bodies.link(Bodies.at(Re.Nums{Lk.Bodies.places(bs), ls, ms}, bs), Lk.Bodies.places(bs), ls), m, 5)) ->
  BodiesIn(bs, Re.Nums{Lk.Bodies.places(bs), ls, ms}, m):
  +ps = Lk.Bodies.places(bs)
  bodies.places.code(bs, ps, ls, ms, m, 5,
    Ln.places.of(bs, ls, ms, hdist),
    bodies.link.at(Bodies.at(Re.Nums{ps, ls, ms}, bs), ps, ls, ms, m, 5, bodies.at.len(bs, Re.Nums{ps, ls, ms}, hlen), hc))

def bodies.link.places(+bs: List<&2, Cd.Body>, +ls: Lb.Labels, +m: Mm.Buffers,
  hlen: BodiesLen(bs), hdist: Ln.DistinctKeys(bs),
  hc: De.Code(Lk.Bodies.link(bs, Lk.Bodies.places(bs), ls), m, 5)) ->
  BodiesIn(bs, Re.Nums{Lk.Bodies.places(bs), ls, Nil{}}, m):
  +ps = Lk.Bodies.places(bs)
  bodies.link.marked(bs, ls, Nil{}, m, hlen, hdist, (%Equal.sym(List<&2, Cd.Body>, Bodies.at(Re.Nums{ps, ls, Nil{}}, bs), bs, bodies.at.plain(bs, ps, ls)) : De.Code(Lk.Bodies.link(_, ps, ls), m, 5); hc))
