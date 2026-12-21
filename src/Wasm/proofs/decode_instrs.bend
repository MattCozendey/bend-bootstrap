import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/decode.bend as Dc
import ../i32/impl.bend as Old
import ./down.bend as Down
import ./facts.bend as F
import ./leb.bend as L
import ./decode_shrink.bend as S
import ./decode_parts.bend as P

# Decoding: instructions
# ======================
#
# What the old decoder (Wasm/i32/impl.bend) reads of an instruction, a token at a
# time (Old.Wasm.decode.token), the decoder (decode.bend) reads too, as what
# tok.down turns into the old token; so are the instructions up to the end
# of a body (instrs.go), with the decoder's fuel of at least the old one's.

# Tokens
# ------

# the old token of a token: of an instruction of the old subset, the start
# of a block or a loop, or an end
def tok.down(t: Dc.Wasm.Token) -> Maybe<&2, Old.Wasm.Token>:
  match t:
    case Dc.Wasm.Token.instr{x}:
      Maybe.map(&2, Old.Wasm.Instr, Old.Wasm.Token, i => Old.Wasm.Token.instr{i}, Down.instr(x))
    case Dc.Wasm.Token.start{Dc.Wasm.Head.block{bt}}:
      Maybe.map(&2, Old.Wasm.Blocktype, Old.Wasm.Token, b => Old.Wasm.Token.start{False{}, b}, Down.blocktype(bt))
    case Dc.Wasm.Token.start{Dc.Wasm.Head.loop{bt}}:
      Maybe.map(&2, Old.Wasm.Blocktype, Old.Wasm.Token, b => Old.Wasm.Token.start{True{}, b}, Down.blocktype(bt))
    case Dc.Wasm.Token.end{}:
      Some{Old.Wasm.Token.end{}}
    case _:
      None{}

def GotK(m: Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>, t: Old.Wasm.Token, r: List<&2, Word(8n)>) -> Type:
  F.Got(Dc.Wasm.Token, Old.Wasm.Token, tok.down, m, t, r)

def GotB(m: Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Blocktype>>, bt: Old.Wasm.Blocktype, r: List<&2, Word(8n)>) -> Type:
  F.Got(Sx.Wasm.Blocktype, Old.Wasm.Blocktype, Down.blocktype, m, bt, r)

# Block types
# -----------

def bt.same(+tn: Sx.Wasm.Blocktype, +to: Old.Wasm.Blocktype, +rest: List<&2, Word(8n)>, +bt: Old.Wasm.Blocktype, +r: List<&2, Word(8n)>,
  hd: {Down.blocktype(tn) == Some{to} : Maybe<&2, Old.Wasm.Blocktype>},
  +h: {Some{Old.Wasm.Decoded{to, rest}} == Some{Old.Wasm.Decoded{bt, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Blocktype>>}
) -> GotB(Some{Dc.Wasm.Decoded{tn, rest}}, bt, r):
  F.od.inj(Old.Wasm.Blocktype, GotB(Some{Dc.Wasm.Decoded{tn, rest}}, bt, r), to, rest, bt, r, h, +et => +er =>
    (tn, (Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Blocktype>>, l => Some{Dc.Wasm.Decoded{tn, l}}, rest, r, er),
      Equal.trans(Maybe<&2, Old.Wasm.Blocktype>, Down.blocktype(tn), Some{to}, Some{bt}, hd,
        Equal.cong(Old.Wasm.Blocktype, Maybe<&2, Old.Wasm.Blocktype>, x => Some{x}, to, bt, et)))))

# a type index (spec 5.4.2), an s33 at least 0
def bt.index(+bs: List<&2, Word(8n)>, +bt: Old.Wasm.Blocktype, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.bind(U32, Old.Wasm.Blocktype, Old.Wasm.decode.s33(bs), x => r => Some{Old.Wasm.Decoded{Old.Wasm.Blocktype.index{x}, r}}) ==
    Some{Old.Wasm.Decoded{bt, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Blocktype>>}
) -> GotB(Dc.Wasm.decode.map(U32, Sx.Wasm.Blocktype, x => Sx.Wasm.Blocktype.index{x}, Dc.Wasm.decode.s33(bs)), bt, r):
  F.obind.inv(U32, Old.Wasm.Blocktype, GotB(Dc.Wasm.decode.map(U32, Sx.Wasm.Blocktype, x => Sx.Wasm.Blocktype.index{x}, Dc.Wasm.decode.s33(bs)), bt, r),
    Old.Wasm.decode.s33(bs), x => r => Some{Old.Wasm.Decoded{Old.Wasm.Blocktype.index{x}, r}}, Old.Wasm.Decoded{bt, r}, h, +x => +r1 => +e1 => +e2 =>
      %L.s33(bs) : GotB(Dc.Wasm.decode.map(U32, Sx.Wasm.Blocktype, x => Sx.Wasm.Blocktype.index{x}, _), bt, r)
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.s33(bs), Some{Old.Wasm.Decoded{x, r1}}, e1) :
        GotB(Dc.Wasm.decode.map(U32, Sx.Wasm.Blocktype, x => Sx.Wasm.Blocktype.index{x}, F.conv(U32, _)), bt, r)
      bt.same(Sx.Wasm.Blocktype.index{x}, Old.Wasm.Blocktype.index{x}, r1, bt, r, {==}, e2))

def blocktype.byte(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, b6: Bool, b7: Bool, +rest: List<&2, Word(8n)>, +bt: Old.Wasm.Blocktype, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.blocktype(Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}) == Some{Old.Wasm.Decoded{bt, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Blocktype>>}
) -> GotB(Dc.Wasm.decode.blocktype(Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, rest}), bt, r):
  match b0 b1 b2 b3 b4 b5 b6 b7:
    case True{} True{} True{} True{} True{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} True{} True{} True{} False{}:
      bt.same(Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}, Old.Wasm.Blocktype.i32{}, rest, bt, r, {==}, h)
    case True{} True{} True{} True{} True{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} True{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} True{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} True{} True{} True{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} True{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} False{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} True{} True{} False{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} False{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} False{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} True{} True{} False{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} True{} False{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} True{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} True{} False{} True{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} True{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} True{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} True{} False{} True{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} True{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} False{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} True{} False{} False{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} False{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} False{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} True{} False{} False{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} True{} False{} False{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} True{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} False{} True{} True{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} True{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} True{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} False{} True{} True{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} True{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} False{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} False{} True{} False{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} False{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} False{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} False{} True{} False{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} True{} False{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} True{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} False{} False{} True{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} True{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} True{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} False{} False{} True{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} True{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} False{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} False{} False{} False{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} False{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} False{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} True{} False{} False{} False{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} True{} False{} False{} False{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} True{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} True{} True{} True{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} True{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} True{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} True{} True{} True{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} True{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} False{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} True{} True{} False{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} False{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} False{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} True{} True{} False{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} True{} False{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} True{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} True{} False{} True{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} True{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} True{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} True{} False{} True{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} True{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} False{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} True{} False{} False{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} False{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} False{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} True{} False{} False{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} True{} False{} False{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} True{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} False{} True{} True{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} True{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} True{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} False{} True{} True{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} True{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} False{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} False{} True{} False{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} False{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} False{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} False{} True{} False{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} True{} False{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} True{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} False{} False{} True{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} True{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} True{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} False{} False{} True{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} True{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} False{} True{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} False{} False{} False{} True{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} False{} True{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} False{} False{} True{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case True{} False{} False{} False{} False{} False{} False{} True{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case True{} False{} False{} False{} False{} False{} False{} False{}:
      bt.index(Con{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} True{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} True{} True{} True{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} True{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} True{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} True{} True{} True{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} True{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} False{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} True{} True{} False{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} False{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} False{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} True{} True{} False{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} True{} False{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} True{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} True{} False{} True{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} True{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} True{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} True{} False{} True{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} True{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} False{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} True{} False{} False{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} False{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} False{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} True{} False{} False{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} True{} False{} False{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} True{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} False{} True{} True{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} True{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} True{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} False{} True{} True{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} True{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} False{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} False{} True{} False{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} False{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} False{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} False{} True{} False{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} True{} False{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} True{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} False{} False{} True{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} True{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} True{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} False{} False{} True{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} True{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} False{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} False{} False{} False{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} False{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} False{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} True{} False{} False{} False{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} True{} False{} False{} False{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} True{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} True{} True{} True{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} True{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} True{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} True{} True{} True{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} True{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} False{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} True{} True{} False{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} False{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} False{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} True{} True{} False{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} True{} False{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} True{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} True{} False{} True{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} True{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} True{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} True{} False{} True{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} True{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} False{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} True{} False{} False{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} False{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} False{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} True{} False{} False{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} True{} False{} False{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} True{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} False{} True{} True{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} True{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} True{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} False{} True{} True{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} True{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} False{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} False{} True{} False{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} False{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} False{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} False{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} False{} True{} False{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} True{} False{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} True{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} True{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} False{} False{} True{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} True{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} True{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} True{} False{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} False{} False{} True{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} True{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} False{} True{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} False{} True{} True{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(Dc.Wasm.decode.blocktype(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, rest}), bt, r), Old.Wasm.Decoded{bt, r}, h)
    case False{} False{} False{} False{} False{} True{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} False{} True{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} False{} False{} True{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} False{} False{} True{} False{}:
      bt.same(Sx.Wasm.Blocktype.empty{}, Old.Wasm.Blocktype.empty{}, rest, bt, r, {==}, h)
    case False{} False{} False{} False{} False{} False{} False{} True{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, rest}, bt, r, h)
    case False{} False{} False{} False{} False{} False{} False{} False{}:
      bt.index(Con{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}, bt, r, h)

# a block type (spec 5.4.2)
def blocktype(bs: List<&2, Word(8n)>, +bt: Old.Wasm.Blocktype, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.blocktype(bs) == Some{Old.Wasm.Decoded{bt, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Blocktype>>}
) -> GotB(Dc.Wasm.decode.blocktype(bs), bt, r):
  match bs:
    case Nil{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Blocktype>, GotB(None{}, bt, r), Old.Wasm.Decoded{bt, r}, h)
    case Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, +rest}:
      blocktype.byte(b0, b1, b2, b3, b4, b5, b6, b7, rest, bt, r, h)


# Tokens of instructions
# ----------------------

def MK() -> Type:
  Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Token>>

# a token that both decoders read at once
def as.tok(+tn: Dc.Wasm.Token, +to: Old.Wasm.Token, +rest: List<&2, Word(8n)>, +t: Old.Wasm.Token, +r: List<&2, Word(8n)>,
  hd: {tok.down(tn) == Some{to} : Maybe<&2, Old.Wasm.Token>},
  +h: {Some{Old.Wasm.Decoded{to, rest}} == Some{Old.Wasm.Decoded{t, r}} : MK()}
) -> GotK(Some{Dc.Wasm.Decoded{tn, rest}}, t, r):
  F.od.inj(Old.Wasm.Token, GotK(Some{Dc.Wasm.Decoded{tn, rest}}, t, r), to, rest, t, r, h, +et => +er =>
    (tn, (Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>, l => Some{Dc.Wasm.Decoded{tn, l}}, rest, r, er),
      Equal.trans(Maybe<&2, Old.Wasm.Token>, tok.down(tn), Some{to}, Some{t}, hd,
        Equal.cong(Old.Wasm.Token, Maybe<&2, Old.Wasm.Token>, x => Some{x}, to, t, et)))))

def tok.instr(-x: Sx.Wasm.Instr, -o: Old.Wasm.Instr, h: {Down.instr(x) == Some{o} : Maybe<&2, Old.Wasm.Instr>}) ->
  {tok.down(Dc.Wasm.Token.instr{x}) == Some{Old.Wasm.Token.instr{o}} : Maybe<&2, Old.Wasm.Token>}:
  %Equal.sym(Maybe<&2, Old.Wasm.Instr>, Down.instr(x), Some{o}, h) :
    {Maybe.map(&2, Old.Wasm.Instr, Old.Wasm.Token, i => Old.Wasm.Token.instr{i}, _) == Some{Old.Wasm.Token.instr{o}} : Maybe<&2, Old.Wasm.Token>}
  {==}

# an instruction with a u32 immediate
def tok.index(~ko: U32 -> Old.Wasm.Instr, ~kn: U32 -> Sx.Wasm.Instr, ~hk: @i:U32 -> {Down.instr(kn(i)) == Some{ko(i)} : Maybe<&2, Old.Wasm.Instr>},
  +bs: List<&2, Word(8n)>, +t: Old.Wasm.Token, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.index(ko, bs) == Some{Old.Wasm.Decoded{t, r}} : MK()}
) -> GotK(Dc.Wasm.decode.index(kn, bs), t, r):
  F.obind.inv(U32, Old.Wasm.Token, GotK(Dc.Wasm.decode.index(kn, bs), t, r), Old.Wasm.decode.u32(bs), i => r => Old.Wasm.decode.as(ko(i), r),
    Old.Wasm.Decoded{t, r}, h, +i => +r1 => +e1 => +e2 =>
      %L.u32(bs) : GotK(Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, i => r => Dc.Wasm.decode.as(kn(i), r)), t, r)
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.u32(bs), Some{Old.Wasm.Decoded{i, r1}}, e1) :
        GotK(Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, F.conv(U32, _), i => r => Dc.Wasm.decode.as(kn(i), r)), t, r)
      as.tok(Dc.Wasm.Token.instr{kn(i)}, Old.Wasm.Token.instr{ko(i)}, r1, t, r, tok.instr(kn(i), ko(i), hk(i)), e2))

# the start of a block or a loop
def tok.block(+loop: Bool, kh: Sx.Wasm.Blocktype -> Dc.Wasm.Head,
  hk: @bt:Sx.Wasm.Blocktype -> @b:Old.Wasm.Blocktype -> {Down.blocktype(bt) == Some{b} : Maybe<&2, Old.Wasm.Blocktype>} ->
    {tok.down(Dc.Wasm.Token.start{kh(bt)}) == Some{Old.Wasm.Token.start{loop, b}} : Maybe<&2, Old.Wasm.Token>},
  +bs: List<&2, Word(8n)>, +t: Old.Wasm.Token, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.block(loop, bs) == Some{Old.Wasm.Decoded{t, r}} : MK()}
) -> GotK(Dc.Wasm.decode.block(kh, bs), t, r):
  F.obind.inv(Old.Wasm.Blocktype, Old.Wasm.Token, GotK(Dc.Wasm.decode.block(kh, bs), t, r), Old.Wasm.decode.blocktype(bs),
    bt => r => Some{Old.Wasm.Decoded{Old.Wasm.Token.start{loop, bt}, r}}, Old.Wasm.Decoded{t, r}, h, +b => +r1 => +e1 => +e2 =>
      F.got.use(Sx.Wasm.Blocktype, Old.Wasm.Blocktype, GotK(Dc.Wasm.decode.block(kh, bs), t, r), Down.blocktype, Dc.Wasm.decode.blocktype(bs), b, r1,
        blocktype(bs, b, r1, e1), +bt => +g1 => +g2 =>
          %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Blocktype>>, Dc.Wasm.decode.blocktype(bs), Some{Dc.Wasm.Decoded{bt, r1}}, g1) :
            GotK(Dc.Wasm.decode.map(Sx.Wasm.Blocktype, Dc.Wasm.Token, bt => Dc.Wasm.Token.start{kh(bt)}, _), t, r)
          as.tok(Dc.Wasm.Token.start{kh(bt)}, Old.Wasm.Token.start{loop, b}, r1, t, r, hk(bt, b, g2), e2)))

def tok.start(loop: Bool, -bt: Sx.Wasm.Blocktype, -b: Old.Wasm.Blocktype, g: {Down.blocktype(bt) == Some{b} : Maybe<&2, Old.Wasm.Blocktype>}) ->
  {Maybe.map(&2, Old.Wasm.Blocktype, Old.Wasm.Token, b => Old.Wasm.Token.start{loop, b}, Down.blocktype(bt)) == Some{Old.Wasm.Token.start{loop, b}} : Maybe<&2, Old.Wasm.Token>}:
  %Equal.sym(Maybe<&2, Old.Wasm.Blocktype>, Down.blocktype(bt), Some{b}, g) :
    {Maybe.map(&2, Old.Wasm.Blocktype, Old.Wasm.Token, b => Old.Wasm.Token.start{loop, b}, _) == Some{Old.Wasm.Token.start{loop, b}} : Maybe<&2, Old.Wasm.Token>}
  {==}

# memarg
# ------

def off.eq(u: Maybe<&2, Word(32n)>, -o: U32, g: {Maybe.map(&2, Word(32n), U32, v => U32{v}, u) == Some{o} : Maybe<&2, U32>}) ->
  {Down.offset(True{}, u) == Some{o} : Maybe<&2, U32>}:
  match u:
    case None{}:
      F.none.some(U32, {Down.offset(True{}, None{}) == Some{o} : Maybe<&2, U32>}, o, g)
    case Some{v}:
      g

def mem.eq(~max: U32, +x: U32, +al: U32, +w: Word(64n), -o: U32,
  ezx: {U32.is_zero(x) == True{} : Bool}, ez: {U32.is_le(al, max) == True{} : Bool}, g: {L.g64(w) == Some{o} : Maybe<&2, U32>}
) -> {Down.memarg(Sx.Wasm.Memarg{x, al, w}, max) == Some{o} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_zero(x), True{}, ezx) : {Down.offset(Bool.and(_, U32.is_le(al, max)), Dc.Wasm.word.fit(32n, 64n, w)) == Some{o} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_le(al, max), True{}, ez) : {Down.offset(Bool.and(True{}, _), Dc.Wasm.word.fit(32n, 64n, w)) == Some{o} : Maybe<&2, U32>}
  off.eq(Dc.Wasm.word.fit(32n, 64n, w), o, g)

def mem.instr(~ko: U32 -> Old.Wasm.Instr, ~kn: Sx.Wasm.Memarg -> Sx.Wasm.Instr, ~max: U32,
  ~hk: @ma:Sx.Wasm.Memarg -> {Down.instr(kn(ma)) == Maybe.map(&2, U32, Old.Wasm.Instr, o => ko(o), Down.memarg(ma, max)) : Maybe<&2, Old.Wasm.Instr>},
  +ma: Sx.Wasm.Memarg, +o: U32, e: {Down.memarg(ma, max) == Some{o} : Maybe<&2, U32>}
) -> {Down.instr(kn(ma)) == Some{ko(o)} : Maybe<&2, Old.Wasm.Instr>}:
  %e :
    {Down.instr(kn(ma)) == Maybe.map(&2, U32, Old.Wasm.Instr, o => ko(o), _) : Maybe<&2, Old.Wasm.Instr>}
  hk(ma)

def tok.mem.ok(~ko: U32 -> Old.Wasm.Instr, ~kn: Sx.Wasm.Memarg -> Sx.Wasm.Instr, ~max: U32,
  ~hk: @ma:Sx.Wasm.Memarg -> {Down.instr(kn(ma)) == Maybe.map(&2, U32, Old.Wasm.Instr, o => ko(o), Down.memarg(ma, max)) : Maybe<&2, Old.Wasm.Instr>},
  z: Bool, +x: U32, +al: U32, +r1: List<&2, Word(8n)>, +t: Old.Wasm.Token, +r: List<&2, Word(8n)>,
  +ezx: {U32.is_zero(x) == True{} : Bool}, +ez: {U32.is_le(al, max) == z : Bool},
  h: {Old.Wasm.decode.memarg.if(z, ko, r1) == Some{Old.Wasm.Decoded{t, r}} : MK()}
) -> GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{x, al, o}, Dc.Wasm.decode.u64(r1)),
    ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r):
  match z:
    case False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{x, al, o}, Dc.Wasm.decode.u64(r1)),
        ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r), Old.Wasm.Decoded{t, r}, h)
    case True{}:
      F.obind.inv(U32, Old.Wasm.Token, GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{x, al, o}, Dc.Wasm.decode.u64(r1)),
        ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r), Old.Wasm.decode.u32(r1), o => r => Old.Wasm.decode.as(ko(o), r), Old.Wasm.Decoded{t, r}, h,
        +o => +r2 => +e3 => +e4 =>
          F.got.use(Word(64n), U32, GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{x, al, o}, Dc.Wasm.decode.u64(r1)),
            ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r), L.g64, Dc.Wasm.decode.u64(r1), o, r2, L.u64(r1, o, r2, e3), +w => +g1 => +g2 =>
              %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>, Dc.Wasm.decode.u64(r1), Some{Dc.Wasm.Decoded{w, r2}}, g1) :
                GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{x, al, o}, _),
                  ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r)
              as.tok(Dc.Wasm.Token.instr{kn(Sx.Wasm.Memarg{x, al, w})}, Old.Wasm.Token.instr{ko(o)}, r2, t, r,
                tok.instr(kn(Sx.Wasm.Memarg{x, al, w}), ko(o), mem.instr(~ko, ~kn, ~max, ~hk, Sx.Wasm.Memarg{x, al, w}, o, mem.eq(~max, x, al, w, o, ezx, ez, g2))), e4)))

def tok.mem.of(~ko: U32 -> Old.Wasm.Instr, ~kn: Sx.Wasm.Memarg -> Sx.Wasm.Instr, ~max: U32,
  ~hk: @ma:Sx.Wasm.Memarg -> {Down.instr(kn(ma)) == Maybe.map(&2, U32, Old.Wasm.Instr, o => ko(o), Down.memarg(ma, max)) : Maybe<&2, Old.Wasm.Instr>},
  low: Bool, flagged: Bool, +n: U32, +r1: List<&2, Word(8n)>, +t: Old.Wasm.Token, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.bind(U32, Old.Wasm.Token, Old.Wasm.decode.align(low, flagged, n, r1), a => r2 => Old.Wasm.decode.memarg.if(U32.is_le(a, max), ko, r2)) == Some{Old.Wasm.Decoded{t, r}} : MK()}
) -> GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.memarg.of(low, flagged, n, r1), ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r):
  match low flagged:
    case True{} _:
      tok.mem.ok(~ko, ~kn, ~max, ~hk, U32.is_le(n, max), 0, n, r1, t, r, {==}, {==}, h)
    case False{} True{}:
      F.obind.inv(U32, Old.Wasm.Token, GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.memarg.of(False{}, True{}, n, r1), ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r),
        Old.Wasm.decode.bind(U32, U32, Old.Wasm.decode.memidx(r1), x => r => Some{Old.Wasm.Decoded{U32.sub(n, 64), r}}),
        a => r2 => Old.Wasm.decode.memarg.if(U32.is_le(a, max), ko, r2), Old.Wasm.Decoded{t, r}, h, +a => +r3 => +e1 => +e2 =>
          F.obind.inv(U32, U32, GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.memarg.of(False{}, True{}, n, r1), ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r),
            Old.Wasm.decode.memidx(r1), x => r => Some{Old.Wasm.Decoded{U32.sub(n, 64), r}}, Old.Wasm.Decoded{a, r3}, e1, +x => +r4 => +e3 => +e4 =>
              F.obind.inv(U32, U32, GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.memarg.of(False{}, True{}, n, r1), ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r),
                Old.Wasm.decode.u32(r1), +x => r => Old.Wasm.decode.keep(U32, U32.is_zero(x), x, r), Old.Wasm.Decoded{x, r4}, e3, +y => +r5 => +e5 => +e6 =>
                  F.okeep.inv(U32, GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.memarg.of(False{}, True{}, n, r1), ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r),
                    U32.is_zero(y), y, r5, x, r4, e6, +ez => +ey => +er5 =>
                      F.od.inj(U32, GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.memarg.of(False{}, True{}, n, r1), ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r),
                        U32.sub(n, 64), r4, a, r3, e4, +ea => +er4 =>
                          %L.u32(r1) : GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.bind(U32, Sx.Wasm.Memarg, _, x => r =>
                            Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{x, U32.sub(n, 64), o}, Dc.Wasm.decode.u64(r))), ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r)
                          %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.u32(r1), Some{Old.Wasm.Decoded{y, r5}}, e5) :
                            GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.bind(U32, Sx.Wasm.Memarg, F.conv(U32, _), x => r =>
                              Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{x, U32.sub(n, 64), o}, Dc.Wasm.decode.u64(r))), ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r)
                          %Equal.sym(List<&2, Word(8n)>, r5, r4, er5) : GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{y, U32.sub(n, 64), o}, Dc.Wasm.decode.u64(_)),
                            ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r)
                          %Equal.sym(List<&2, Word(8n)>, r4, r3, er4) : GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.map(Word(64n), Sx.Wasm.Memarg, o => Sx.Wasm.Memarg{y, U32.sub(n, 64), o}, Dc.Wasm.decode.u64(_)),
                            ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r)
                          tok.mem.ok(~ko, ~kn, ~max, ~hk, U32.is_le(a, max), y, U32.sub(n, 64), r3, t, r, ez,
                            Equal.cong(U32, Bool, v => U32.is_le(v, max), U32.sub(n, 64), a, ea), e2))))))
    case False{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(None{}, t, r), Old.Wasm.Decoded{t, r}, h)

# a load or a store (spec 5.4.5): the alignment that its memarg gives is at
# most max, its memory is 0, its offset below 2^32
def tok.mem(~ko: U32 -> Old.Wasm.Instr, ~kn: Sx.Wasm.Memarg -> Sx.Wasm.Instr, ~max: U32,
  ~hk: @ma:Sx.Wasm.Memarg -> {Down.instr(kn(ma)) == Maybe.map(&2, U32, Old.Wasm.Instr, o => ko(o), Down.memarg(ma, max)) : Maybe<&2, Old.Wasm.Instr>},
  +bs: List<&2, Word(8n)>, +t: Old.Wasm.Token, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.memarg(max, ko, bs) == Some{Old.Wasm.Decoded{t, r}} : MK()}
) -> GotK(Dc.Wasm.decode.mem(kn, bs), t, r):
  F.obind.inv(U32, Old.Wasm.Token, GotK(Dc.Wasm.decode.mem(kn, bs), t, r), Old.Wasm.decode.u32(bs),
    +n => r => Old.Wasm.decode.bind(U32, Old.Wasm.Token, Old.Wasm.decode.align(U32.is_lt(n, 64), U32.is_lt(n, 128), n, r), a => r2 =>
      Old.Wasm.decode.memarg.if(U32.is_le(a, max), ko, r2)), Old.Wasm.Decoded{t, r}, h, +n => +r1 => +e1 => +e2 =>
      %L.u32(bs) : GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.bind(U32, Sx.Wasm.Memarg, _, +n => r =>
        Dc.Wasm.decode.memarg.of(U32.is_lt(n, 64), U32.is_lt(n, 128), n, r)), ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r)
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.u32(bs), Some{Old.Wasm.Decoded{n, r1}}, e1) :
        GotK(Dc.Wasm.decode.bind(Sx.Wasm.Memarg, Dc.Wasm.Token, Dc.Wasm.decode.bind(U32, Sx.Wasm.Memarg, F.conv(U32, _), +n => r =>
          Dc.Wasm.decode.memarg.of(U32.is_lt(n, 64), U32.is_lt(n, 128), n, r)), ma => r => Dc.Wasm.decode.as(kn(ma), r)), t, r)
      tok.mem.of(~ko, ~kn, ~max, ~hk, U32.is_lt(n, 64), U32.is_lt(n, 128), n, r1, t, r, e2))

# Other immediates
# ----------------

def u32s.k(+p: Nat, +x: U32, +r: List<&2, Word(8n)>,
  ih: {F.conv(List<&2, U32>, Old.Wasm.decode.items(~U32, ~Old.Wasm.decode.u32, p, r)) == Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, p, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
) -> {F.conv(List<&2, U32>, Old.Wasm.decode.cons(U32, x, Old.Wasm.decode.items(~U32, ~Old.Wasm.decode.u32, p, r))) ==
    Dc.Wasm.decode.cons(U32, x, Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, p, r)) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}:
  %ih : {F.conv(List<&2, U32>, Old.Wasm.decode.cons(U32, x, Old.Wasm.decode.items(~U32, ~Old.Wasm.decode.u32, p, r))) == Dc.Wasm.decode.cons(U32, x, _) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
  F.cons.conv(U32, x, Old.Wasm.decode.items(~U32, ~Old.Wasm.decode.u32, p, r))

def u32s.items(n: Nat, +bs: List<&2, Word(8n)>) ->
  {F.conv(List<&2, U32>, Old.Wasm.decode.items(~U32, ~Old.Wasm.decode.u32, n, bs)) == Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, n, bs) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %L.u32(bs) : {F.conv(List<&2, U32>, Old.Wasm.decode.items(~U32, ~Old.Wasm.decode.u32, 1n+p, bs)) ==
        Dc.Wasm.decode.bind(U32, List<&2, U32>, _, x => r => Dc.Wasm.decode.cons(U32, x, Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, p, r))) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      F.bind.conv(U32, List<&2, U32>, Old.Wasm.decode.u32(bs), x => r => Old.Wasm.decode.cons(U32, x, Old.Wasm.decode.items(~U32, ~Old.Wasm.decode.u32, p, r)),
        x => r => Dc.Wasm.decode.cons(U32, x, Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, p, r)), +x => +r => u32s.k(p, x, r, u32s.items(p, r)))

# a list of u32: the label indices of br_table
def u32s(+bs: List<&2, Word(8n)>) ->
  {F.conv(List<&2, U32>, Old.Wasm.decode.vec(~U32, ~Old.Wasm.decode.u32, bs)) == Dc.Wasm.decode.u32s(bs) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}:
  %P.count(bs) : {F.conv(List<&2, U32>, Old.Wasm.decode.vec(~U32, ~Old.Wasm.decode.u32, bs)) ==
    Dc.Wasm.decode.bind(Nat, List<&2, U32>, _, n => r => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, n, r)) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
  F.bind.conv(Nat, List<&2, U32>, Old.Wasm.decode.count(bs), n => r => Old.Wasm.decode.items(~U32, ~Old.Wasm.decode.u32, n, r),
    n => r => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, n, r), +n => +r => u32s.items(n, r))

# br_table (spec 5.4.2)
def tok.br_table(+bs: List<&2, Word(8n)>, +t: Old.Wasm.Token, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.br_table(bs) == Some{Old.Wasm.Decoded{t, r}} : MK()}
) -> GotK(Dc.Wasm.decode.br_table(bs), t, r):
  F.obind.inv(List<&2, U32>, Old.Wasm.Token, GotK(Dc.Wasm.decode.br_table(bs), t, r), Old.Wasm.decode.vec(~U32, ~Old.Wasm.decode.u32, bs),
    ls => r => Old.Wasm.decode.bind(U32, Old.Wasm.Token, Old.Wasm.decode.u32(r), d => r2 => Old.Wasm.decode.as(Old.Wasm.Instr.br_table{ls, d}, r2)),
    Old.Wasm.Decoded{t, r}, h, +ls => +r1 => +e1 => +e2 =>
      %u32s(bs) : GotK(Dc.Wasm.decode.bind(List<&2, U32>, Dc.Wasm.Token, _, ls => r => Dc.Wasm.decode.index(d => Sx.Wasm.Instr.br_table{ls, d}, r)), t, r)
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<List<&2, U32>>>, Old.Wasm.decode.vec(~U32, ~Old.Wasm.decode.u32, bs), Some{Old.Wasm.Decoded{ls, r1}}, e1) :
        GotK(Dc.Wasm.decode.bind(List<&2, U32>, Dc.Wasm.Token, F.conv(List<&2, U32>, _), ls => r => Dc.Wasm.decode.index(d => Sx.Wasm.Instr.br_table{ls, d}, r)), t, r)
      F.obind.inv(U32, Old.Wasm.Token, GotK(Dc.Wasm.decode.index(d => Sx.Wasm.Instr.br_table{ls, d}, r1), t, r), Old.Wasm.decode.u32(r1),
        d => r2 => Old.Wasm.decode.as(Old.Wasm.Instr.br_table{ls, d}, r2), Old.Wasm.Decoded{t, r}, e2, +d => +r2 => +e3 => +e4 =>
          %L.u32(r1) : GotK(Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, i => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.br_table{ls, i}, r)), t, r)
          %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.u32(r1), Some{Old.Wasm.Decoded{d, r2}}, e3) :
            GotK(Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, F.conv(U32, _), i => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.br_table{ls, i}, r)), t, r)
          as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.br_table{ls, d}}, Old.Wasm.Token.instr{Old.Wasm.Instr.br_table{ls, d}}, r2, t, r, {==}, e4)))

def sv.inv(-G: Type, m: Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>, +n: U32, +r: List<&2, Word(8n)>,
  h: {L.sv(32n, m) == Some{Old.Wasm.Decoded{n, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>},
  k: @w:Word(32n) -> {m == Some{Dc.Wasm.Decoded{w, r}} : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>} -> {U32{w} == n : U32} -> G
) -> G:
  match m:
    case None{}:
      F.none.some(Old.Wasm.Decoded<U32>, G, Old.Wasm.Decoded{n, r}, h)
    case Some{Dc.Wasm.Decoded{+w, +r2}}:
      F.od.inj(U32, G, U32{L.sx(32n, L.top(32n, w), 32n, w)}, r2, n, r, h, +en => +er =>
        k(w, Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>, l => Some{Dc.Wasm.Decoded{w, l}}, r2, r, er),
          Equal.trans(U32, U32{w}, U32{L.sx(32n, L.top(32n, w), 32n, w)}, n,
            Equal.cong(Word(32n), U32, v => U32{v}, w, L.sx(32n, L.top(32n, w), 32n, w), Equal.sym(Word(32n), L.sx(32n, L.top(32n, w), 32n, w), w, L.sx.same(32n, L.top(32n, w), w))),
            en)))

# i32.const (spec 5.4.8)
def tok.const(+bs: List<&2, Word(8n)>, +t: Old.Wasm.Token, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.const(bs) == Some{Old.Wasm.Decoded{t, r}} : MK()}
) -> GotK(Dc.Wasm.decode.i32(bs), t, r):
  F.obind.inv(U32, Old.Wasm.Token, GotK(Dc.Wasm.decode.i32(bs), t, r), Old.Wasm.decode.sleb(32n, bs), n => r => Old.Wasm.decode.as(Old.Wasm.Instr.const{n}, r),
    Old.Wasm.Decoded{t, r}, h, +n => +r1 => +e1 => +e2 =>
      sv.inv(GotK(Dc.Wasm.decode.i32(bs), t, r), Dc.Wasm.decode.sleb(32n, bs), n, r1,
        Equal.trans(Maybe<&2, Old.Wasm.Decoded<U32>>, L.sv(32n, Dc.Wasm.decode.sleb(32n, bs)), Old.Wasm.decode.sleb(32n, bs), Some{Old.Wasm.Decoded{n, r1}},
          Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.sleb(32n, bs), L.sv(32n, Dc.Wasm.decode.sleb(32n, bs)), L.sleb.go(4n, bs)), e1),
        +w => +g1 => +g2 =>
          %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>, Dc.Wasm.decode.sleb(32n, bs), Some{Dc.Wasm.Decoded{w, r1}}, g1) :
            GotK(Dc.Wasm.decode.bind(Word(32n), Dc.Wasm.Token, _, w => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}, r)), t, r)
          as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.const{n}}, r1, t, r,
            Equal.cong(U32, Maybe<&2, Old.Wasm.Token>, v => Some{Old.Wasm.Token.instr{Old.Wasm.Instr.const{v}}}, U32{w}, n, g2), e2)))

# memory.size and memory.grow (spec 5.4.5), of the memory 0
def tok.memory(~xo: Old.Wasm.Instr, ~kn: U32 -> Sx.Wasm.Instr,
  hk: @y:U32 -> {U32.is_zero(y) == True{} : Bool} -> {Down.instr(kn(y)) == Some{xo} : Maybe<&2, Old.Wasm.Instr>},
  +bs: List<&2, Word(8n)>, +t: Old.Wasm.Token, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.memory(xo, bs) == Some{Old.Wasm.Decoded{t, r}} : MK()}
) -> GotK(Dc.Wasm.decode.index(kn, bs), t, r):
  F.obind.inv(U32, Old.Wasm.Token, GotK(Dc.Wasm.decode.index(kn, bs), t, r), Old.Wasm.decode.memidx(bs), z => r => Old.Wasm.decode.as(xo, r),
    Old.Wasm.Decoded{t, r}, h, +z => +r1 => +e1 => +e2 =>
      F.obind.inv(U32, U32, GotK(Dc.Wasm.decode.index(kn, bs), t, r), Old.Wasm.decode.u32(bs), +x => r => Old.Wasm.decode.keep(U32, U32.is_zero(x), x, r),
        Old.Wasm.Decoded{z, r1}, e1, +y => +r2 => +e3 => +e4 =>
          F.okeep.inv(U32, GotK(Dc.Wasm.decode.index(kn, bs), t, r), U32.is_zero(y), y, r2, z, r1, e4, +ez => +ey => +er =>
            %L.u32(bs) : GotK(Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, i => r => Dc.Wasm.decode.as(kn(i), r)), t, r)
            %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.u32(bs), Some{Old.Wasm.Decoded{y, r2}}, e3) :
              GotK(Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, F.conv(U32, _), i => r => Dc.Wasm.decode.as(kn(i), r)), t, r)
            %Equal.sym(List<&2, Word(8n)>, r2, r1, er) : GotK(Dc.Wasm.decode.as(kn(y), _), t, r)
            as.tok(Dc.Wasm.Token.instr{kn(y)}, Old.Wasm.Token.instr{xo}, r1, t, r, tok.instr(kn(y), xo, hk(y, ez)), e2))))

def size.eq(+y: U32, ez: {U32.is_zero(y) == True{} : Bool}, -xo: Old.Wasm.Instr, e: {Down.keep(Old.Wasm.Instr, True{}, xo) == Some{xo} : Maybe<&2, Old.Wasm.Instr>}) ->
  {Down.keep(Old.Wasm.Instr, U32.is_zero(y), xo) == Some{xo} : Maybe<&2, Old.Wasm.Instr>}:
  %Equal.sym(Bool, U32.is_zero(y), True{}, ez) : {Down.keep(Old.Wasm.Instr, _, xo) == Some{xo} : Maybe<&2, Old.Wasm.Instr>}
  e

# the token of the opcode op (spec 5.4), of the old subset
def token(op: Nat, +bs: List<&2, Word(8n)>, +t: Old.Wasm.Token, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.token(op, bs) == Some{Old.Wasm.Decoded{t, r}} : MK()}
) -> GotK(Dc.Wasm.decode.token(op, bs), t, r):
  match op:
    case 0n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(0n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 1n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(1n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 2n:
      tok.block(False{}, bt => Dc.Wasm.Head.block{bt}, bt => b => g => tok.start(False{}, bt, b, g), bs, t, r, h)
    case 3n:
      tok.block(True{}, bt => Dc.Wasm.Head.loop{bt}, bt => b => g => tok.start(True{}, bt, b, g), bs, t, r, h)
    case 4n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(4n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 5n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(5n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 6n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(6n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 7n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(7n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 8n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(8n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 9n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(9n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 10n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(10n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 11n:
      as.tok(Dc.Wasm.Token.end{}, Old.Wasm.Token.end{}, bs, t, r, {==}, h)
    case 12n:
      tok.index(~(i => Old.Wasm.Instr.br{i}), ~(i => Sx.Wasm.Instr.br{i}), ~(i => {==}), bs, t, r, h)
    case 13n:
      tok.index(~(i => Old.Wasm.Instr.br_if{i}), ~(i => Sx.Wasm.Instr.br_if{i}), ~(i => {==}), bs, t, r, h)
    case 14n:
      tok.br_table(bs, t, r, h)
    case 15n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(15n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 16n:
      tok.index(~(i => Old.Wasm.Instr.call{i}), ~(i => Sx.Wasm.Instr.call{i}), ~(i => {==}), bs, t, r, h)
    case 17n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(17n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 18n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(18n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 19n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(19n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 20n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(20n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 21n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(21n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 22n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(22n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 23n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(23n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 24n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(24n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 25n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(25n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 26n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(26n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 27n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(27n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 28n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(28n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 29n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(29n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 30n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(30n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 31n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(31n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 32n:
      tok.index(~(i => Old.Wasm.Instr.local_get{i}), ~(i => Sx.Wasm.Instr.local_get{i}), ~(i => {==}), bs, t, r, h)
    case 33n:
      tok.index(~(i => Old.Wasm.Instr.local_set{i}), ~(i => Sx.Wasm.Instr.local_set{i}), ~(i => {==}), bs, t, r, h)
    case 34n:
      tok.index(~(i => Old.Wasm.Instr.local_tee{i}), ~(i => Sx.Wasm.Instr.local_tee{i}), ~(i => {==}), bs, t, r, h)
    case 35n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(35n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 36n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(36n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 37n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(37n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 38n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(38n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 39n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(39n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 40n:
      tok.mem(~(o => Old.Wasm.Instr.load{o}), ~(ma => Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, None{}, ma}), ~2, ~(ma => {==}), bs, t, r, h)
    case 41n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(41n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 42n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(42n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 43n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(43n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 44n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(44n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 45n:
      tok.mem(~(o => Old.Wasm.Instr.load8_u{o}), ~(ma => Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, False{}}}, ma}), ~0, ~(ma => {==}), bs, t, r, h)
    case 46n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(46n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 47n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(47n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 48n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(48n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 49n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(49n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 50n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(50n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 51n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(51n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 52n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(52n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 53n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(53n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 54n:
      tok.mem(~(o => Old.Wasm.Instr.store{o}), ~(ma => Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, None{}, ma}), ~2, ~(ma => {==}), bs, t, r, h)
    case 55n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(55n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 56n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(56n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 57n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(57n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 58n:
      tok.mem(~(o => Old.Wasm.Instr.store8{o}), ~(ma => Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{8n}, ma}), ~0, ~(ma => {==}), bs, t, r, h)
    case 59n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(59n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 60n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(60n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 61n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(61n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 62n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(62n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 63n:
      tok.memory(~Old.Wasm.Instr.memory_size{}, ~(x => Sx.Wasm.Instr.memory_size{x}), y => ez => size.eq(y, ez, Old.Wasm.Instr.memory_size{}, {==}), bs, t, r, h)
    case 64n:
      tok.memory(~Old.Wasm.Instr.memory_grow{}, ~(x => Sx.Wasm.Instr.memory_grow{x}), y => ez => size.eq(y, ez, Old.Wasm.Instr.memory_grow{}, {==}), bs, t, r, h)
    case 65n:
      tok.const(bs, t, r, h)
    case 66n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(66n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 67n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(67n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 68n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(68n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 69n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.eqz{}}, bs, t, r, {==}, h)
    case 70n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.eq{}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.eq{}}}, bs, t, r, {==}, h)
    case 71n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ne{}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.ne{}}}, bs, t, r, {==}, h)
    case 72n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(72n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 73n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.lt{False{}}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.lt_u{}}}, bs, t, r, {==}, h)
    case 74n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(74n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 75n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.gt{False{}}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.gt_u{}}}, bs, t, r, {==}, h)
    case 76n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(76n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 77n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.le{False{}}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.le_u{}}}, bs, t, r, {==}, h)
    case 78n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(78n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 79n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ge{False{}}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.ge_u{}}}, bs, t, r, {==}, h)
    case 80n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(80n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 81n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(81n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 82n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(82n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 83n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(83n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 84n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(84n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 85n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(85n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 86n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(86n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 87n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(87n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 88n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(88n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 89n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(89n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 90n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(90n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 91n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(91n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 92n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(92n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 93n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(93n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 94n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(94n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 95n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(95n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 96n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(96n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 97n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(97n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 98n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(98n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 99n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(99n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 100n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(100n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 101n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(101n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 102n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(102n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 103n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(103n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 104n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(104n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 105n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(105n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 106n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.add{}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.add{}}}, bs, t, r, {==}, h)
    case 107n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.sub{}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.sub{}}}, bs, t, r, {==}, h)
    case 108n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(108n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 109n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(109n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 110n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(110n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 111n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(111n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 112n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(112n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 113n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.and{}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.and{}}}, bs, t, r, {==}, h)
    case 114n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.or{}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.or{}}}, bs, t, r, {==}, h)
    case 115n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(115n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 116n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shl{}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.shl{}}}, bs, t, r, {==}, h)
    case 117n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(117n, bs), t, r), Old.Wasm.Decoded{t, r}, h)
    case 118n:
      as.tok(Dc.Wasm.Token.instr{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{False{}}}}, Old.Wasm.Token.instr{Old.Wasm.Instr.op{Old.Wasm.Op.shr_u{}}}, bs, t, r, {==}, h)
    case 119n+q:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Token>, GotK(Dc.Wasm.decode.token(119n+q, bs), t, r), Old.Wasm.Decoded{t, r}, h)

# Instruction lists
# -----------------

def dcons.inv(-A: Data, -G: Type, x: Maybe<&2, A>, xs: Maybe<&2, List<&2, A>>, +l: List<&2, A>,
  h: {Down.cons(A, x, xs) == Some{l} : Maybe<&2, List<&2, A>>},
  k: @a:A -> @as:List<&2, A> -> {x == Some{a} : Maybe<&2, A>} -> {xs == Some{as} : Maybe<&2, List<&2, A>>} -> {Con{a, as} == l : List<&2, A>} -> G
) -> G:
  match x xs:
    case Some{+a} Some{+as}:
      k(a, as, {==}, {==}, Equal.cong(Maybe<&2, List<&2, A>>, List<&2, A>, z => Maybe.default(&2, List<&2, A>, z, Con{a, as}), Some{Con{a, as}}, Some{l}, h))
    case Some{a} None{}:
      F.none.some(List<&2, A>, G, l, h)
    case None{} Some{as}:
      F.none.some(List<&2, A>, G, l, h)
    case None{} None{}:
      F.none.some(List<&2, A>, G, l, h)

# the old instruction of the head of a list (Down.instrs)
def hd1(x: Sx.Wasm.Instr) -> Maybe<&2, Old.Wasm.Instr>:
  match x:
    case Sx.Wasm.Instr.block{bt, body}:
      Down.block(False{}, Down.blocktype(bt), Down.instrs(body))
    case Sx.Wasm.Instr.loop{bt, body}:
      Down.block(True{}, Down.blocktype(bt), Down.instrs(body))
    case _:
      Down.instr(x)

def instrs.hd(x: Sx.Wasm.Instr, +l: List<&2, Sx.Wasm.Instr>) ->
  {Down.instrs(Con{x, l}) == Down.cons(Old.Wasm.Instr, hd1(x), Down.instrs(l)) : Maybe<&2, List<&2, Old.Wasm.Instr>>}:
  match x:
    case Sx.Wasm.Instr.const{v}:
      {==}
    case Sx.Wasm.Instr.unop{t, op}:
      {==}
    case Sx.Wasm.Instr.binop{t, op}:
      {==}
    case Sx.Wasm.Instr.eqz{t}:
      {==}
    case Sx.Wasm.Instr.relop{t, op}:
      {==}
    case Sx.Wasm.Instr.cvtop{to, op, from}:
      {==}
    case Sx.Wasm.Instr.vec{op}:
      {==}
    case Sx.Wasm.Instr.ref_null{ht}:
      {==}
    case Sx.Wasm.Instr.ref_is_null{}:
      {==}
    case Sx.Wasm.Instr.ref_as_non_null{}:
      {==}
    case Sx.Wasm.Instr.ref_func{x}:
      {==}
    case Sx.Wasm.Instr.nop{}:
      {==}
    case Sx.Wasm.Instr.unreachable{}:
      {==}
    case Sx.Wasm.Instr.drop{}:
      {==}
    case Sx.Wasm.Instr.select{t}:
      {==}
    case Sx.Wasm.Instr.local_get{i}:
      {==}
    case Sx.Wasm.Instr.local_set{i}:
      {==}
    case Sx.Wasm.Instr.local_tee{i}:
      {==}
    case Sx.Wasm.Instr.global_get{i}:
      {==}
    case Sx.Wasm.Instr.global_set{i}:
      {==}
    case Sx.Wasm.Instr.table_get{x}:
      {==}
    case Sx.Wasm.Instr.table_set{x}:
      {==}
    case Sx.Wasm.Instr.table_size{x}:
      {==}
    case Sx.Wasm.Instr.table_grow{x}:
      {==}
    case Sx.Wasm.Instr.table_fill{x}:
      {==}
    case Sx.Wasm.Instr.table_copy{x, y}:
      {==}
    case Sx.Wasm.Instr.table_init{x, e}:
      {==}
    case Sx.Wasm.Instr.elem_drop{e}:
      {==}
    case Sx.Wasm.Instr.load{t, pack, ma}:
      {==}
    case Sx.Wasm.Instr.store{t, bits, ma}:
      {==}
    case Sx.Wasm.Instr.vload{how, ma}:
      {==}
    case Sx.Wasm.Instr.vload_lane{bits, ma, lane}:
      {==}
    case Sx.Wasm.Instr.vstore{ma}:
      {==}
    case Sx.Wasm.Instr.vstore_lane{bits, ma, lane}:
      {==}
    case Sx.Wasm.Instr.memory_size{x}:
      {==}
    case Sx.Wasm.Instr.memory_grow{x}:
      {==}
    case Sx.Wasm.Instr.memory_fill{x}:
      {==}
    case Sx.Wasm.Instr.memory_copy{x, y}:
      {==}
    case Sx.Wasm.Instr.memory_init{x, d}:
      {==}
    case Sx.Wasm.Instr.data_drop{d}:
      {==}
    case Sx.Wasm.Instr.block{bt, body}:
      {==}
    case Sx.Wasm.Instr.loop{bt, body}:
      {==}
    case Sx.Wasm.Instr.if{bt, then, else}:
      {==}
    case Sx.Wasm.Instr.try_table{bt, catches, body}:
      {==}
    case Sx.Wasm.Instr.br{l}:
      {==}
    case Sx.Wasm.Instr.br_if{l}:
      {==}
    case Sx.Wasm.Instr.br_table{ls, d}:
      {==}
    case Sx.Wasm.Instr.br_on_null{l}:
      {==}
    case Sx.Wasm.Instr.br_on_non_null{l}:
      {==}
    case Sx.Wasm.Instr.return{}:
      {==}
    case Sx.Wasm.Instr.call{x}:
      {==}
    case Sx.Wasm.Instr.call_ref{x}:
      {==}
    case Sx.Wasm.Instr.call_indirect{table, x}:
      {==}
    case Sx.Wasm.Instr.return_call{x}:
      {==}
    case Sx.Wasm.Instr.return_call_ref{x}:
      {==}
    case Sx.Wasm.Instr.return_call_indirect{table, x}:
      {==}
    case Sx.Wasm.Instr.throw{tag}:
      {==}
    case Sx.Wasm.Instr.throw_ref{}:
      {==}

def hd1.instr(x: Sx.Wasm.Instr, -o: Old.Wasm.Instr, h: {Down.instr(x) == Some{o} : Maybe<&2, Old.Wasm.Instr>}) -> {hd1(x) == Some{o} : Maybe<&2, Old.Wasm.Instr>}:
  match x:
    case Sx.Wasm.Instr.const{v}:
      h
    case Sx.Wasm.Instr.unop{t, op}:
      h
    case Sx.Wasm.Instr.binop{t, op}:
      h
    case Sx.Wasm.Instr.eqz{t}:
      h
    case Sx.Wasm.Instr.relop{t, op}:
      h
    case Sx.Wasm.Instr.cvtop{to, op, from}:
      h
    case Sx.Wasm.Instr.vec{op}:
      h
    case Sx.Wasm.Instr.ref_null{ht}:
      h
    case Sx.Wasm.Instr.ref_is_null{}:
      h
    case Sx.Wasm.Instr.ref_as_non_null{}:
      h
    case Sx.Wasm.Instr.ref_func{x}:
      h
    case Sx.Wasm.Instr.nop{}:
      h
    case Sx.Wasm.Instr.unreachable{}:
      h
    case Sx.Wasm.Instr.drop{}:
      h
    case Sx.Wasm.Instr.select{t}:
      h
    case Sx.Wasm.Instr.local_get{i}:
      h
    case Sx.Wasm.Instr.local_set{i}:
      h
    case Sx.Wasm.Instr.local_tee{i}:
      h
    case Sx.Wasm.Instr.global_get{i}:
      h
    case Sx.Wasm.Instr.global_set{i}:
      h
    case Sx.Wasm.Instr.table_get{x}:
      h
    case Sx.Wasm.Instr.table_set{x}:
      h
    case Sx.Wasm.Instr.table_size{x}:
      h
    case Sx.Wasm.Instr.table_grow{x}:
      h
    case Sx.Wasm.Instr.table_fill{x}:
      h
    case Sx.Wasm.Instr.table_copy{x, y}:
      h
    case Sx.Wasm.Instr.table_init{x, e}:
      h
    case Sx.Wasm.Instr.elem_drop{e}:
      h
    case Sx.Wasm.Instr.load{t, pack, ma}:
      h
    case Sx.Wasm.Instr.store{t, bits, ma}:
      h
    case Sx.Wasm.Instr.vload{how, ma}:
      h
    case Sx.Wasm.Instr.vload_lane{bits, ma, lane}:
      h
    case Sx.Wasm.Instr.vstore{ma}:
      h
    case Sx.Wasm.Instr.vstore_lane{bits, ma, lane}:
      h
    case Sx.Wasm.Instr.memory_size{x}:
      h
    case Sx.Wasm.Instr.memory_grow{x}:
      h
    case Sx.Wasm.Instr.memory_fill{x}:
      h
    case Sx.Wasm.Instr.memory_copy{x, y}:
      h
    case Sx.Wasm.Instr.memory_init{x, d}:
      h
    case Sx.Wasm.Instr.data_drop{d}:
      h
    case Sx.Wasm.Instr.block{bt, body}:
      F.none.some(Old.Wasm.Instr, {hd1(Sx.Wasm.Instr.block{bt, body}) == Some{o} : Maybe<&2, Old.Wasm.Instr>}, o, h)
    case Sx.Wasm.Instr.loop{bt, body}:
      F.none.some(Old.Wasm.Instr, {hd1(Sx.Wasm.Instr.loop{bt, body}) == Some{o} : Maybe<&2, Old.Wasm.Instr>}, o, h)
    case Sx.Wasm.Instr.if{bt, then, else}:
      h
    case Sx.Wasm.Instr.try_table{bt, catches, body}:
      h
    case Sx.Wasm.Instr.br{l}:
      h
    case Sx.Wasm.Instr.br_if{l}:
      h
    case Sx.Wasm.Instr.br_table{ls, d}:
      h
    case Sx.Wasm.Instr.br_on_null{l}:
      h
    case Sx.Wasm.Instr.br_on_non_null{l}:
      h
    case Sx.Wasm.Instr.return{}:
      h
    case Sx.Wasm.Instr.call{x}:
      h
    case Sx.Wasm.Instr.call_ref{x}:
      h
    case Sx.Wasm.Instr.call_indirect{table, x}:
      h
    case Sx.Wasm.Instr.return_call{x}:
      h
    case Sx.Wasm.Instr.return_call_ref{x}:
      h
    case Sx.Wasm.Instr.return_call_indirect{table, x}:
      h
    case Sx.Wasm.Instr.throw{tag}:
      h
    case Sx.Wasm.Instr.throw_ref{}:
      h

def dcons.eq(-A: Data, -x: Maybe<&2, A>, -xs: Maybe<&2, List<&2, A>>, -a: A, -as: List<&2, A>,
  e1: {x == Some{a} : Maybe<&2, A>}, e2: {xs == Some{as} : Maybe<&2, List<&2, A>>}
) -> {Down.cons(A, x, xs) == Some{Con{a, as}} : Maybe<&2, List<&2, A>>}:
  %Equal.sym(Maybe<&2, A>, x, Some{a}, e1) : {Down.cons(A, _, xs) == Some{Con{a, as}} : Maybe<&2, List<&2, A>>}
  %Equal.sym(Maybe<&2, List<&2, A>>, xs, Some{as}, e2) : {Down.cons(A, Some{a}, _) == Some{Con{a, as}} : Maybe<&2, List<&2, A>>}
  {==}

# the old instructions of a list with an instruction more
def instrs.cons(+x: Sx.Wasm.Instr, +l: List<&2, Sx.Wasm.Instr>, -o: Old.Wasm.Instr, -os: List<&2, Old.Wasm.Instr>,
  h1: {hd1(x) == Some{o} : Maybe<&2, Old.Wasm.Instr>}, h2: {Down.instrs(l) == Some{os} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
) -> {Down.instrs(Con{x, l}) == Some{Con{o, os}} : Maybe<&2, List<&2, Old.Wasm.Instr>>}:
  %Equal.sym(Maybe<&2, List<&2, Old.Wasm.Instr>>, Down.instrs(Con{x, l}), Down.cons(Old.Wasm.Instr, hd1(x), Down.instrs(l)), instrs.hd(x, l)) : {_ == Some{Con{o, os}} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
  dcons.eq(Old.Wasm.Instr, hd1(x), Down.instrs(l), o, os, h1, h2)

# the old instructions of a list reversed onto another are reversed
def instrs.rev(xs: List<&2, Sx.Wasm.Instr>, +acc: List<&2, Sx.Wasm.Instr>, +a: List<&2, Old.Wasm.Instr>, +b: List<&2, Old.Wasm.Instr>,
  h1: {Down.instrs(xs) == Some{a} : Maybe<&2, List<&2, Old.Wasm.Instr>>}, +h2: {Down.instrs(acc) == Some{b} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
) -> {Down.instrs(List.reverse.go(&2, Sx.Wasm.Instr, xs, acc)) == Some{List.reverse.go(&2, Old.Wasm.Instr, a, b)} : Maybe<&2, List<&2, Old.Wasm.Instr>>}:
  match xs:
    case Nil{}:
      %F.od.inj.list(Old.Wasm.Instr, a, h1) : {Down.instrs(acc) == Some{List.reverse.go(&2, Old.Wasm.Instr, _, b)} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
      h2
    case Con{+x, +t}:
      dcons.inv(Old.Wasm.Instr, {Down.instrs(List.reverse.go(&2, Sx.Wasm.Instr, t, Con{x, acc})) == Some{List.reverse.go(&2, Old.Wasm.Instr, a, b)} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
        hd1(x), Down.instrs(t), a, Equal.trans(Maybe<&2, List<&2, Old.Wasm.Instr>>, Down.cons(Old.Wasm.Instr, hd1(x), Down.instrs(t)), Down.instrs(Con{x, t}), Some{a},
          Equal.sym(Maybe<&2, List<&2, Old.Wasm.Instr>>, Down.instrs(Con{x, t}), Down.cons(Old.Wasm.Instr, hd1(x), Down.instrs(t)), instrs.hd(x, t)), h1),
        +a1 => +a2 => +e1 => +e2 => +ea =>
          %ea : {Down.instrs(List.reverse.go(&2, Sx.Wasm.Instr, t, Con{x, acc})) == Some{List.reverse.go(&2, Old.Wasm.Instr, _, b)} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
          instrs.rev(t, Con{x, acc}, a2, Con{a1, b}, e2, instrs.cons(x, acc, a1, b, e1, h2)))

# Open blocks
# -----------

def open.of(loop: Bool, bt: Maybe<&2, Old.Wasm.Blocktype>, b: Maybe<&2, List<&2, Old.Wasm.Instr>>) -> Maybe<&2, Old.Wasm.Open>:
  match bt b:
    case Some{t} Some{xs}:
      Some{Old.Wasm.Open{loop, t, xs}}
    case _ _:
      None{}

# the old open block of an open block: of a block or a loop
def open.down(o: Dc.Wasm.Open) -> Maybe<&2, Old.Wasm.Open>:
  match o:
    case Dc.Wasm.Open{Dc.Wasm.Head.block{bt}, before}:
      open.of(False{}, Down.blocktype(bt), Down.instrs(before))
    case Dc.Wasm.Open{Dc.Wasm.Head.loop{bt}, before}:
      open.of(True{}, Down.blocktype(bt), Down.instrs(before))
    case _:
      None{}

def opens(st: List<&2, Dc.Wasm.Open>) -> Maybe<&2, List<&2, Old.Wasm.Open>>:
  Down.each(~Dc.Wasm.Open, ~Old.Wasm.Open, ~open.down, st)

def MI() -> Type:
  Maybe<&2, Old.Wasm.Decoded<List<&2, Old.Wasm.Instr>>>

def GotI(m: Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, y: List<&2, Old.Wasm.Instr>, r: List<&2, Word(8n)>) -> Type:
  F.Got(List<&2, Sx.Wasm.Instr>, List<&2, Old.Wasm.Instr>, Down.instrs, m, y, r)

def open.eq(loop: Bool, -bt: Sx.Wasm.Blocktype, -xs: List<&2, Sx.Wasm.Instr>, -b: Old.Wasm.Blocktype, -os: List<&2, Old.Wasm.Instr>,
  g: {Down.blocktype(bt) == Some{b} : Maybe<&2, Old.Wasm.Blocktype>}, h: {Down.instrs(xs) == Some{os} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
) -> {open.of(loop, Down.blocktype(bt), Down.instrs(xs)) == Some{Old.Wasm.Open{loop, b, os}} : Maybe<&2, Old.Wasm.Open>}:
  %Equal.sym(Maybe<&2, Old.Wasm.Blocktype>, Down.blocktype(bt), Some{b}, g) : {open.of(loop, _, Down.instrs(xs)) == Some{Old.Wasm.Open{loop, b, os}} : Maybe<&2, Old.Wasm.Open>}
  %Equal.sym(Maybe<&2, List<&2, Old.Wasm.Instr>>, Down.instrs(xs), Some{os}, h) : {open.of(loop, Some{b}, _) == Some{Old.Wasm.Open{loop, b, os}} : Maybe<&2, Old.Wasm.Open>}
  {==}

def blk.eq(loop: Bool, -bt: Sx.Wasm.Blocktype, -xs: List<&2, Sx.Wasm.Instr>, -b: Old.Wasm.Blocktype, -os: List<&2, Old.Wasm.Instr>,
  g: {Down.blocktype(bt) == Some{b} : Maybe<&2, Old.Wasm.Blocktype>}, h: {Down.instrs(xs) == Some{os} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
) -> {Down.block(loop, Down.blocktype(bt), Down.instrs(xs)) == Some{Old.Wasm.decode.closed(loop, b, os)} : Maybe<&2, Old.Wasm.Instr>}:
  %Equal.sym(Maybe<&2, Old.Wasm.Blocktype>, Down.blocktype(bt), Some{b}, g) : {Down.block(loop, _, Down.instrs(xs)) == Some{Old.Wasm.decode.closed(loop, b, os)} : Maybe<&2, Old.Wasm.Instr>}
  %Equal.sym(Maybe<&2, List<&2, Old.Wasm.Instr>>, Down.instrs(xs), Some{os}, h) : {Down.block(loop, Some{b}, _) == Some{Old.Wasm.decode.closed(loop, b, os)} : Maybe<&2, Old.Wasm.Instr>}
  {==}

def oof.inv(-G: Type, loop: Bool, mb: Maybe<&2, Old.Wasm.Blocktype>, mbb: Maybe<&2, List<&2, Old.Wasm.Instr>>, +o: Old.Wasm.Open,
  h: {open.of(loop, mb, mbb) == Some{o} : Maybe<&2, Old.Wasm.Open>},
  k: @b:Old.Wasm.Blocktype -> @bb:List<&2, Old.Wasm.Instr> -> {mb == Some{b} : Maybe<&2, Old.Wasm.Blocktype>} ->
    {mbb == Some{bb} : Maybe<&2, List<&2, Old.Wasm.Instr>>} -> {Old.Wasm.Open{loop, b, bb} == o : Old.Wasm.Open} -> G
) -> G:
  match mb mbb:
    case Some{+b} Some{+bb}:
      k(b, bb, {==}, {==}, Equal.cong(Maybe<&2, Old.Wasm.Open>, Old.Wasm.Open, z => Maybe.default(&2, Old.Wasm.Open, z, Old.Wasm.Open{loop, b, bb}),
        Some{Old.Wasm.Open{loop, b, bb}}, Some{o}, h))
    case Some{b} None{}:
      F.none.some(Old.Wasm.Open, G, o, h)
    case None{} Some{bb}:
      F.none.some(Old.Wasm.Open, G, o, h)
    case None{} None{}:
      F.none.some(Old.Wasm.Open, G, o, h)

def othen.inv(-G: Type, m: Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Token>>, +xs: List<&2, Old.Wasm.Instr>, +st: List<&2, Old.Wasm.Open>,
  -more: List<&2, Word(8n)> -> List<&2, Old.Wasm.Instr> -> List<&2, Old.Wasm.Open> -> MI(), +y: List<&2, Old.Wasm.Instr>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.instrs.then(m, xs, st, more) == Some{Old.Wasm.Decoded{y, r}} : MI()},
  k: @t:Old.Wasm.Token -> @r1:List<&2, Word(8n)> -> {m == Some{Old.Wasm.Decoded{t, r1}} : MK()} ->
    {Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{t, r1}}, xs, st, more) == Some{Old.Wasm.Decoded{y, r}} : MI()} -> G
) -> G:
  match m:
    case None{}:
      F.none.some(Old.Wasm.Decoded<List<&2, Old.Wasm.Instr>>, G, Old.Wasm.Decoded{y, r}, h)
    case Some{Old.Wasm.Decoded{t, r1}}:
      k(t, r1, {==}, h)

# Bodies
# ------

def IH(q: Nat, k: Nat) -> Type:
  @r1:List<&2, Word(8n)> -> @xso:List<&2, Old.Wasm.Instr> -> @sto:List<&2, Old.Wasm.Open> -> @xsn:List<&2, Sx.Wasm.Instr> -> @stn:List<&2, Dc.Wasm.Open> ->
    @y:List<&2, Old.Wasm.Instr> -> @r:List<&2, Word(8n)> ->
    {Down.instrs(xsn) == Some{xso} : Maybe<&2, List<&2, Old.Wasm.Instr>>} -> {opens(stn) == Some{sto} : Maybe<&2, List<&2, Old.Wasm.Open>>} ->
    {Old.Wasm.decode.instrs.go(q, r1, xso, sto) == Some{Old.Wasm.Decoded{y, r}} : MI()} ->
    GotI(Dc.Wasm.decode.instrs.go(Nat.add(q, k), r1, xsn, stn), y, r)

# the head of a block, or of a loop
def headof(loop: Bool, bt: Sx.Wasm.Blocktype) -> Dc.Wasm.Head:
  match loop:
    case True{}:
      Dc.Wasm.Head.loop{bt}
    case False{}:
      Dc.Wasm.Head.block{bt}

def hd1.closed(loop: Bool, -bt: Sx.Wasm.Blocktype, -xs: List<&2, Sx.Wasm.Instr>, -b: Old.Wasm.Blocktype, -os: List<&2, Old.Wasm.Instr>,
  g: {Down.blocktype(bt) == Some{b} : Maybe<&2, Old.Wasm.Blocktype>}, h: {Down.instrs(xs) == Some{os} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
) -> {hd1(Dc.Wasm.decode.closed(headof(loop, bt), xs)) == Some{Old.Wasm.decode.closed(loop, b, os)} : Maybe<&2, Old.Wasm.Instr>}:
  match loop:
    case True{}:
      blk.eq(True{}, bt, xs, b, os, g, h)
    case False{}:
      blk.eq(False{}, bt, xs, b, os, g, h)

# the end of a block or a loop, of the open block o
def go.end.blk(+loop: Bool, +q: Nat, +k: Nat, +xso: List<&2, Old.Wasm.Instr>, +outer: List<&2, Old.Wasm.Open>, +xsn: List<&2, Sx.Wasm.Instr>,
  +bt: Sx.Wasm.Blocktype, +before: List<&2, Sx.Wasm.Instr>, +outer2: List<&2, Dc.Wasm.Open>, +o: Old.Wasm.Open,
  +r1: List<&2, Word(8n)>, +y: List<&2, Old.Wasm.Instr>, +r: List<&2, Word(8n)>,
  +hx: {Down.instrs(xsn) == Some{xso} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  eo: {open.of(loop, Down.blocktype(bt), Down.instrs(before)) == Some{o} : Maybe<&2, Old.Wasm.Open>},
  eouter: {opens(outer2) == Some{outer} : Maybe<&2, List<&2, Old.Wasm.Open>>},
  h: {Old.Wasm.decode.instrs.end(Con{o, outer}, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)) == Some{Old.Wasm.Decoded{y, r}} : MI()},
  ih: IH(q, k)
) -> GotI(Dc.Wasm.decode.instrs.go(Nat.add(q, k), r1, Con{Dc.Wasm.decode.closed(headof(loop, bt), List.reverse(&2, Sx.Wasm.Instr, xsn)), before}, outer2), y, r):
  oof.inv(GotI(Dc.Wasm.decode.instrs.go(Nat.add(q, k), r1, Con{Dc.Wasm.decode.closed(headof(loop, bt), List.reverse(&2, Sx.Wasm.Instr, xsn)), before}, outer2), y, r),
    loop, Down.blocktype(bt), Down.instrs(before), o, eo, +b => +bb => +gb => +gbb => +eob =>
      ih(r1, Con{Old.Wasm.decode.closed(loop, b, List.reverse(&2, Old.Wasm.Instr, xso)), bb}, outer,
        Con{Dc.Wasm.decode.closed(headof(loop, bt), List.reverse(&2, Sx.Wasm.Instr, xsn)), before}, outer2, y, r,
        instrs.cons(Dc.Wasm.decode.closed(headof(loop, bt), List.reverse(&2, Sx.Wasm.Instr, xsn)), before,
          Old.Wasm.decode.closed(loop, b, List.reverse(&2, Old.Wasm.Instr, xso)), bb,
          hd1.closed(loop, bt, List.reverse(&2, Sx.Wasm.Instr, xsn), b, List.reverse(&2, Old.Wasm.Instr, xso), gb, instrs.rev(xsn, Nil{}, xso, Nil{}, hx, {==})), gbb),
        eouter,
        Equal.trans(MI(), Old.Wasm.decode.instrs.end(Con{Old.Wasm.Open{loop, b, bb}, outer}, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)),
          Old.Wasm.decode.instrs.end(Con{o, outer}, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)), Some{Old.Wasm.Decoded{y, r}},
          Equal.cong(Old.Wasm.Open, MI(), z => Old.Wasm.decode.instrs.end(Con{z, outer}, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)), Old.Wasm.Open{loop, b, bb}, o, eob), h)))

# the end of a block, inside the block o
def go.end.open(+q: Nat, +k: Nat, +xso: List<&2, Old.Wasm.Instr>, +outer: List<&2, Old.Wasm.Open>, +xsn: List<&2, Sx.Wasm.Instr>,
  hd: Dc.Wasm.Head, +before: List<&2, Sx.Wasm.Instr>, +outer2: List<&2, Dc.Wasm.Open>, +o: Old.Wasm.Open,
  +r1: List<&2, Word(8n)>, +y: List<&2, Old.Wasm.Instr>, +r: List<&2, Word(8n)>,
  +hx: {Down.instrs(xsn) == Some{xso} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  eo: {open.down(Dc.Wasm.Open{hd, before}) == Some{o} : Maybe<&2, Old.Wasm.Open>},
  eouter: {opens(outer2) == Some{outer} : Maybe<&2, List<&2, Old.Wasm.Open>>},
  h: {Old.Wasm.decode.instrs.end(Con{o, outer}, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)) == Some{Old.Wasm.Decoded{y, r}} : MI()},
  ih: IH(q, k)
) -> GotI(Dc.Wasm.decode.instrs.end(Con{Dc.Wasm.Open{hd, before}, outer2}, xsn, r1, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r):
  match hd:
    case Dc.Wasm.Head.block{+bt}:
      go.end.blk(False{}, q, k, xso, outer, xsn, bt, before, outer2, o, r1, y, r, hx, eo, eouter, h, ih)
    case Dc.Wasm.Head.loop{+bt}:
      go.end.blk(True{}, q, k, xso, outer, xsn, bt, before, outer2, o, r1, y, r, hx, eo, eouter, h, ih)
    case Dc.Wasm.Head.if{bt}:
      F.none.some(Old.Wasm.Open, GotI(Dc.Wasm.decode.instrs.end(Con{Dc.Wasm.Open{Dc.Wasm.Head.if{bt}, before}, outer2}, xsn, r1, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r), o, eo)
    case Dc.Wasm.Head.else{bt, th}:
      F.none.some(Old.Wasm.Open, GotI(Dc.Wasm.decode.instrs.end(Con{Dc.Wasm.Open{Dc.Wasm.Head.else{bt, th}, before}, outer2}, xsn, r1, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r), o, eo)
    case Dc.Wasm.Head.try_table{bt, cs}:
      F.none.some(Old.Wasm.Open, GotI(Dc.Wasm.decode.instrs.end(Con{Dc.Wasm.Open{Dc.Wasm.Head.try_table{bt, cs}, before}, outer2}, xsn, r1, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r), o, eo)

# the end of a block, or of the body
def go.end(+q: Nat, +k: Nat, +xso: List<&2, Old.Wasm.Instr>, +sto: List<&2, Old.Wasm.Open>, +xsn: List<&2, Sx.Wasm.Instr>, stn: List<&2, Dc.Wasm.Open>,
  +r1: List<&2, Word(8n)>, +y: List<&2, Old.Wasm.Instr>, +r: List<&2, Word(8n)>,
  +hx: {Down.instrs(xsn) == Some{xso} : Maybe<&2, List<&2, Old.Wasm.Instr>>}, hs: {opens(stn) == Some{sto} : Maybe<&2, List<&2, Old.Wasm.Open>>},
  h: {Old.Wasm.decode.instrs.end(sto, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)) == Some{Old.Wasm.Decoded{y, r}} : MI()},
  ih: IH(q, k)
) -> GotI(Dc.Wasm.decode.instrs.end(stn, xsn, r1, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r):
  match stn:
    case Nil{}:
      +es = F.od.inj.list(Old.Wasm.Open, sto, hs)
      +h2 = Equal.trans(MI(), Some{Old.Wasm.Decoded{List.reverse(&2, Old.Wasm.Instr, xso), r1}},
        Old.Wasm.decode.instrs.end(sto, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)), Some{Old.Wasm.Decoded{y, r}},
        Equal.cong(List<&2, Old.Wasm.Open>, MI(), z => Old.Wasm.decode.instrs.end(z, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)), Nil{}, sto, es), h)
      F.od.inj(List<&2, Old.Wasm.Instr>, GotI(Some{Dc.Wasm.Decoded{List.reverse(&2, Sx.Wasm.Instr, xsn), r1}}, y, r), List.reverse(&2, Old.Wasm.Instr, xso), r1, y, r, h2,
        +ey => +er =>
          (List.reverse(&2, Sx.Wasm.Instr, xsn), (Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, l => Some{Dc.Wasm.Decoded{List.reverse(&2, Sx.Wasm.Instr, xsn), l}}, r1, r, er),
            Equal.trans(Maybe<&2, List<&2, Old.Wasm.Instr>>, Down.instrs(List.reverse(&2, Sx.Wasm.Instr, xsn)), Some{List.reverse(&2, Old.Wasm.Instr, xso)}, Some{y},
              instrs.rev(xsn, Nil{}, xso, Nil{}, hx, {==}), Equal.cong(List<&2, Old.Wasm.Instr>, Maybe<&2, List<&2, Old.Wasm.Instr>>, l => Some{l}, List.reverse(&2, Old.Wasm.Instr, xso), y, ey)))))
    case Con{Dc.Wasm.Open{+hd, +before}, +outer2}:
      dcons.inv(Old.Wasm.Open, GotI(Dc.Wasm.decode.instrs.end(Con{Dc.Wasm.Open{hd, before}, outer2}, xsn, r1, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r),
        open.down(Dc.Wasm.Open{hd, before}), opens(outer2), sto, hs, +o => +outer => +eo => +eouter => +esto =>
          go.end.open(q, k, xso, outer, xsn, hd, before, outer2, o, r1, y, r, hx, eo, eouter,
            Equal.trans(MI(), Old.Wasm.decode.instrs.end(Con{o, outer}, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)),
              Old.Wasm.decode.instrs.end(sto, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)), Some{Old.Wasm.Decoded{y, r}},
              Equal.cong(List<&2, Old.Wasm.Open>, MI(), z => Old.Wasm.decode.instrs.end(z, xso, r1, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)), Con{o, outer}, sto, esto), h),
            ih))

def open.head(loop: Bool, -bt: Sx.Wasm.Blocktype, -xs: List<&2, Sx.Wasm.Instr>, -b: Old.Wasm.Blocktype, -os: List<&2, Old.Wasm.Instr>,
  g: {Down.blocktype(bt) == Some{b} : Maybe<&2, Old.Wasm.Blocktype>}, h: {Down.instrs(xs) == Some{os} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
) -> {open.down(Dc.Wasm.Open{headof(loop, bt), xs}) == Some{Old.Wasm.Open{loop, b, os}} : Maybe<&2, Old.Wasm.Open>}:
  match loop:
    case True{}:
      open.eq(True{}, bt, xs, b, os, g, h)
    case False{}:
      open.eq(False{}, bt, xs, b, os, g, h)

# a block or a loop starts
def go.start(+loop: Bool, +q: Nat, +k: Nat, +bt: Sx.Wasm.Blocktype, +t: Old.Wasm.Token, +r1: List<&2, Word(8n)>, +xso: List<&2, Old.Wasm.Instr>, +sto: List<&2, Old.Wasm.Open>,
  +xsn: List<&2, Sx.Wasm.Instr>, +stn: List<&2, Dc.Wasm.Open>, +y: List<&2, Old.Wasm.Instr>, +r: List<&2, Word(8n)>,
  g2: {Maybe.map(&2, Old.Wasm.Blocktype, Old.Wasm.Token, b => Old.Wasm.Token.start{loop, b}, Down.blocktype(bt)) == Some{t} : Maybe<&2, Old.Wasm.Token>},
  e2: {Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{t, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)) == Some{Old.Wasm.Decoded{y, r}} : MI()},
  +hx: {Down.instrs(xsn) == Some{xso} : Maybe<&2, List<&2, Old.Wasm.Instr>>}, +hs: {opens(stn) == Some{sto} : Maybe<&2, List<&2, Old.Wasm.Open>>},
  ih: IH(q, k)
) -> GotI(Dc.Wasm.decode.instrs.go(Nat.add(q, k), r1, Nil{}, Con{Dc.Wasm.Open{headof(loop, bt), xsn}, stn}), y, r):
  F.mmap.inv(Old.Wasm.Blocktype, Old.Wasm.Token, GotI(Dc.Wasm.decode.instrs.go(Nat.add(q, k), r1, Nil{}, Con{Dc.Wasm.Open{headof(loop, bt), xsn}, stn}), y, r),
    Down.blocktype(bt), b => Old.Wasm.Token.start{loop, b}, t, g2, +b => +gb => +et =>
      ih(r1, Nil{}, Con{Old.Wasm.Open{loop, b, xso}, sto}, Nil{}, Con{Dc.Wasm.Open{headof(loop, bt), xsn}, stn}, y, r, {==},
        dcons.eq(Old.Wasm.Open, open.down(Dc.Wasm.Open{headof(loop, bt), xsn}), opens(stn), Old.Wasm.Open{loop, b, xso}, sto, open.head(loop, bt, xsn, b, xso, gb, hx), hs),
        Equal.trans(MI(), Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{Old.Wasm.Token.start{loop, b}, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)),
          Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{t, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)), Some{Old.Wasm.Decoded{y, r}},
          Equal.cong(Old.Wasm.Token, MI(), z => Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{z, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)),
            Old.Wasm.Token.start{loop, b}, t, et), e2)))

# one token of a body
def go.step(+q: Nat, +k: Nat, tn: Dc.Wasm.Token, +t: Old.Wasm.Token, +r1: List<&2, Word(8n)>, +xso: List<&2, Old.Wasm.Instr>, +sto: List<&2, Old.Wasm.Open>,
  +xsn: List<&2, Sx.Wasm.Instr>, +stn: List<&2, Dc.Wasm.Open>, +y: List<&2, Old.Wasm.Instr>, +r: List<&2, Word(8n)>,
  g2: {tok.down(tn) == Some{t} : Maybe<&2, Old.Wasm.Token>},
  e2: {Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{t, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)) == Some{Old.Wasm.Decoded{y, r}} : MI()},
  +hx: {Down.instrs(xsn) == Some{xso} : Maybe<&2, List<&2, Old.Wasm.Instr>>}, +hs: {opens(stn) == Some{sto} : Maybe<&2, List<&2, Old.Wasm.Open>>},
  ih: IH(q, k)
) -> GotI(Dc.Wasm.decode.instrs.then(Some{Dc.Wasm.Decoded{tn, r1}}, xsn, stn, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r):
  match tn:
    case Dc.Wasm.Token.instr{+x2}:
      F.mmap.inv(Old.Wasm.Instr, Old.Wasm.Token, GotI(Dc.Wasm.decode.instrs.go(Nat.add(q, k), r1, Con{x2, xsn}, stn), y, r),
        Down.instr(x2), i => Old.Wasm.Token.instr{i}, t, g2, +x => +gx => +et =>
          ih(r1, Con{x, xso}, sto, Con{x2, xsn}, stn, y, r, instrs.cons(x2, xsn, x, xso, hd1.instr(x2, x, gx), hx), hs,
            Equal.trans(MI(), Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{Old.Wasm.Token.instr{x}, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)),
              Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{t, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)), Some{Old.Wasm.Decoded{y, r}},
              Equal.cong(Old.Wasm.Token, MI(), z => Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{z, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)),
                Old.Wasm.Token.instr{x}, t, et), e2)))
    case Dc.Wasm.Token.start{Dc.Wasm.Head.block{+bt}}:
      go.start(False{}, q, k, bt, t, r1, xso, sto, xsn, stn, y, r, g2, e2, hx, hs, ih)
    case Dc.Wasm.Token.start{Dc.Wasm.Head.loop{+bt}}:
      go.start(True{}, q, k, bt, t, r1, xso, sto, xsn, stn, y, r, g2, e2, hx, hs, ih)
    case Dc.Wasm.Token.start{Dc.Wasm.Head.if{bt}}:
      F.none.some(Old.Wasm.Token, GotI(Dc.Wasm.decode.instrs.then(Some{Dc.Wasm.Decoded{Dc.Wasm.Token.start{Dc.Wasm.Head.if{bt}}, r1}}, xsn, stn, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r), t, g2)
    case Dc.Wasm.Token.start{Dc.Wasm.Head.else{bt, th}}:
      F.none.some(Old.Wasm.Token, GotI(Dc.Wasm.decode.instrs.then(Some{Dc.Wasm.Decoded{Dc.Wasm.Token.start{Dc.Wasm.Head.else{bt, th}}, r1}}, xsn, stn, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r), t, g2)
    case Dc.Wasm.Token.start{Dc.Wasm.Head.try_table{bt, cs}}:
      F.none.some(Old.Wasm.Token, GotI(Dc.Wasm.decode.instrs.then(Some{Dc.Wasm.Decoded{Dc.Wasm.Token.start{Dc.Wasm.Head.try_table{bt, cs}}, r1}}, xsn, stn, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r), t, g2)
    case Dc.Wasm.Token.else{}:
      F.none.some(Old.Wasm.Token, GotI(Dc.Wasm.decode.instrs.then(Some{Dc.Wasm.Decoded{Dc.Wasm.Token.else{}, r1}}, xsn, stn, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r), t, g2)
    case Dc.Wasm.Token.end{}:
      go.end(q, k, xso, sto, xsn, stn, r1, y, r, hx, hs,
        Equal.trans(MI(), Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{Old.Wasm.Token.end{}, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)),
          Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{t, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)), Some{Old.Wasm.Decoded{y, r}},
          Equal.cong(Old.Wasm.Token, MI(), z => Old.Wasm.decode.instrs.then(Some{Old.Wasm.Decoded{z, r1}}, xso, sto, r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2)),
            Old.Wasm.Token.end{}, t, Equal.cong(Maybe<&2, Old.Wasm.Token>, Old.Wasm.Token, z => Maybe.default(&2, Old.Wasm.Token, z, Old.Wasm.Token.end{}), Some{Old.Wasm.Token.end{}}, Some{t}, g2)), e2),
        ih)

# the instructions up to the end of a body: the decoder's, with k more fuel,
# are what Down turns into the old decoder's
def go(p: Nat, +k: Nat, bs: List<&2, Word(8n)>, +xso: List<&2, Old.Wasm.Instr>, +sto: List<&2, Old.Wasm.Open>,
  +xsn: List<&2, Sx.Wasm.Instr>, +stn: List<&2, Dc.Wasm.Open>, +y: List<&2, Old.Wasm.Instr>, +r: List<&2, Word(8n)>,
  +hx: {Down.instrs(xsn) == Some{xso} : Maybe<&2, List<&2, Old.Wasm.Instr>>}, +hs: {opens(stn) == Some{sto} : Maybe<&2, List<&2, Old.Wasm.Open>>},
  h: {Old.Wasm.decode.instrs.go(p, bs, xso, sto) == Some{Old.Wasm.Decoded{y, r}} : MI()}
) -> GotI(Dc.Wasm.decode.instrs.go(Nat.add(p, k), bs, xsn, stn), y, r):
  match p:
    case 0n:
      F.none.some(Old.Wasm.Decoded<List<&2, Old.Wasm.Instr>>, GotI(Dc.Wasm.decode.instrs.go(k, bs, xsn, stn), y, r), Old.Wasm.Decoded{y, r}, h)
    case 1n+(+q):
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<List<&2, Old.Wasm.Instr>>, GotI(None{}, y, r), Old.Wasm.Decoded{y, r}, h)
        case Con{+op, +rest}:
          othen.inv(GotI(Dc.Wasm.decode.instrs.go(Nat.add(1n+q, k), Con{op, rest}, xsn, stn), y, r), Old.Wasm.decode.token(Word.to_nat(8n, op), rest), xso, sto,
            r => ys => st2 => Old.Wasm.decode.instrs.go(q, r, ys, st2), y, r, h, +t => +r1 => +e1 => +e2 =>
              F.got.use(Dc.Wasm.Token, Old.Wasm.Token, GotI(Dc.Wasm.decode.instrs.go(Nat.add(1n+q, k), Con{op, rest}, xsn, stn), y, r), tok.down,
                Dc.Wasm.decode.token(Word.to_nat(8n, op), rest), t, r1, token(Word.to_nat(8n, op), rest, t, r1, e1), +tn => +g1 => +g2 =>
                  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>, Dc.Wasm.decode.token(Word.to_nat(8n, op), rest), Some{Dc.Wasm.Decoded{tn, r1}}, g1) :
                    GotI(Dc.Wasm.decode.instrs.then(_, xsn, stn, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(q, k), r, ys, st2)), y, r)
                  go.step(q, k, tn, t, r1, xso, sto, xsn, stn, y, r, g2, e2, hx, hs,
                    +a1 => +a2 => +a3 => +a4 => +a5 => +a6 => +a7 => +a8 => +a9 => a10 => go(q, k, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10))))
