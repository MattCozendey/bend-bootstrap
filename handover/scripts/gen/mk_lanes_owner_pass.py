# writes Build/proofs/lanes_owner_pass.bend; from the repo root
import re
P='src/Targets/Spirv/Build/proofs/lanes_owner_pass.bend'
AR="Ln.Areas(Ln.Halves(two))"
rs=[f"{a}{i}" for i in range(8) for a in("r","p")]; vv=[f"v{i}" for i in range(8)]
nums=["fc","rd","lt"]+rs+vv+["en"]
hs="+b: Bool, "+", ".join(f"+{x}: U32" for x in nums)+", +f: U32"
ha="b, "+", ".join(nums)+", f"
told=", ".join(f"+t{i}: D.Told(bs, b, fc, {i}n, r{i}, p{i}, v{i})" for i in range(8))
SEEN="["+", ".join(f"D.Seen{{r{i}, p{i}, v{i}}}" for i in range(8))+"]"
RV=f"D.Readies(8n, 0n, {SEEN}, fc, rd)"
MET=f"De.Met(vs, en, f, {RV})"
SETS=f"[L.Known{{G.Ready(), {RV}}}, L.Known{{G.Aged(), en}}, L.Known{{G.Allowed(), f}}, L.Known{{G.Stage(), 0}}]"
HV=f"V.Un(Con{{V.Fact{{G.Ent(), Ar.Num{{en}}}}, Con{{V.Fact{{G.Me(), Ar.Num{{0}}}}, Con{{V.Fact{{G.Piece(), Ar.Num{{Pt.Piece.of(cl)}}}}, D.Facts(0, b, fc, rd, lt)}}}}}}, D.Areas(Ln.Halves(two)))"
WO="D.Words("+", ".join(rs)+")"
fp="+t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32"; fa="t2, u0, fl, fh, w"
src=open('src/Targets/Spirv/Build/proofs/lanes_owner_start.bend').read()
imps=[l for l in src.split('\n') if l.startswith('import')]
imps=[l for l in imps if re.search(r' as (Gc|Hp|K|Mm|Me|Sh|Ma|G|Sw|W|L|Ar|V|R|T|Nr|Pt|S|Ln|N|Mn)$',l) or l=='import Base']
out="\n".join(imps)+f'''
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/decides.bend as Dp
import ./lanes_owner_start.bend as Lo

# The pass in which the first lane decides, at its place: up to the end of Owner.start
# ====================================================================================
#
# Pa.Pass in the stage 9 is Group.decide of ../../Machine/group.bend. First the lane sees which of its offers have a result (Machine/proofs/decides_text.bend), then ./lanes_owner_start.bend says what the host and the
# others said. What is left is De.Rest: Work.start, and what the last entry is.

# what is known at the start: bs has the entries, and vs what Group.start and the boards gave
def Premises(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, {fp}, {hs}) -> Data:
  Gc.And(Gc.And(Bt.Vars.has(vs, G.Stage(), 9), Gc.And(L.Has.all({HV}, vs), Gc.And({{Me.Read(bs, 0, De.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{{f}} : Maybe<&2, U32>}}, V.All({WO}, D.Areas(Ln.Halves(two)), 0, bs)))),
    Gc.And({"".join(f"Gc.And(D.Told(bs, b, fc, {i}n, r{i}, p{i}, v{i}), " for i in range(7))}D.Told(bs, b, fc, 7n, r7, p7, v7){")"*7},
      Lo.Premises(n, vs, two, bs, v, m, cl, {fa})))

# STATEMENT. The variables after it are those of Lo.End.sets over those that the first part gives (De.Met)
def Goal(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +m: U32, {fp}, {hs}) -> Data:
  Hp.Ex(Lo.End, e => Hp.Ex(Nat, k => Hp.Ex(Mm.Buffers, cs => Gc.And({{Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == T.Code(De.Rest(), n, L.Puts(V.Un(Lo.End.sets(e), {AR}), {MET}), cs) : Maybe<&2, Me.St>}},
    Gc.And(Gc.And({{T.Code(G.Owner.start(), n, {MET}, bs) == Some{{Me.St{{L.Puts(V.Un(Lo.End.sets(e), {AR}), {MET}), cs}}}} : Maybe<&2, Me.St>}}, Nr.Near(k, {AR}, 0, Lo.End.words(e), bs, cs)), Gc.And(Lo.Common(two, bs, cs, Lo.End.mode(e, m)), Lo.End.says(e, n, {MET}, two, bs, cs, m, t2, u0, fl, fh)))))))

def Law() -> Type:
  @+n: U32 -> @+vs: List<&2, U32> -> @+two: Nat -> @+bs: Mm.Buffers -> @+v: Mm.Buffers -> @+m: U32 -> @+cl: U32 -> @+t2: U32 -> @+u0: U32 -> @+fl: U32 -> @+fh: U32 -> @+w: U32 -> @{hs.replace(", "," -> @").replace("b: Bool","b: Bool")} -> Premises(n, vs, two, bs, v, m, cl, {fa}, {ha}) -> Goal(n, vs, two, bs, m, {fa}, {ha})

# Proof
# -----

# a question on one variable whose value is known
def choose(+x: U32, +t: Sh.Exp, +a: Sh.Code, +c: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +q: Bool, +e: {{V.Num(t, n, vs, bs) == Some{{x}} : Maybe<&2, U32>}}, +h: {{U32.is_ne(x, 0) == q : Bool}}) -> {{T.Code(Sh.Code.if{{t, a, c, Ma.End()}}, n, vs, bs) == T.Code(Bool.pick(Sh.Code, q, a, c), n, vs, bs) : Maybe<&2, Me.St>}}:
  %Equal.sym(Maybe<&2, U32>, V.Num(t, n, vs, bs), Some{{x}}, e) : {{Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), T.Code(a, n, vs, bs), T.Code(c, n, vs, bs)), ws => cs => Some{{Me.St{{ws, cs}}}})) == T.Code(Bool.pick(Sh.Code, q, a, c), n, vs, bs) : Maybe<&2, Me.St>}}
  %Equal.sym(Bool, U32.is_ne(x, 0), q, h) : {{Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, T.Code(a, n, vs, bs), T.Code(c, n, vs, bs)), ws => cs => Some{{Me.St{{ws, cs}}}}) == T.Code(Bool.pick(Sh.Code, q, a, c), n, vs, bs) : Maybe<&2, Me.St>}}
  Equal.trans(Maybe<&2, Me.St>, Me.St.then(Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(c, n, vs, bs)), ws => cs => Some{{Me.St{{ws, cs}}}}), Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(c, n, vs, bs)), T.Code(Bool.pick(Sh.Code, q, a, c), n, vs, bs), T.whole(Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(c, n, vs, bs))), T.either(q, a, c, n, vs, bs))

def Learns() -> Sh.Code:
  Sh.Code.if{{Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), Ma.End()}}

def Decides() -> Sh.Code:
  Sh.Code.if{{Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Learns(), Ma.End()}}

def Stages() -> Sh.Code:
  Sh.Code.if{{Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Decides(), Ma.End()}}

def at(+vs: List<&2, U32>, +n: U32, +bs: Mm.Buffers, +o: Sh.Bin, +k: U32, +x: U32, +h: Bt.Vars.has(vs, G.Stage(), 9), +e: {{Me.Bin.eval(o, 9, k) == Some{{x}} : Maybe<&2, U32>}}) -> {{V.Num(Sh.Exp.op{{o, G.V(G.Stage()), G.K(k)}}, n, vs, bs) == Some{{x}} : Maybe<&2, U32>}}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{{9}}, h) : {{Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(o, y, k)) == Some{{x}} : Maybe<&2, U32>}}
  e

# THE PASS IN THE STAGE 9
def pass(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +h: Bt.Vars.has(vs, G.Stage(), 9)) -> {{Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == T.Code(G.Group.decide(), n, vs, bs) : Maybe<&2, Me.St>}}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.pass(), n, vs, bs), T.Code(Stages(), n, vs, bs), T.Code(G.Group.decide(), n, vs, bs), choose(9, G.V(G.Stage()), Stages(), G.Group.turn(), n, vs, bs, True{{}}, h, {{==}}),
    Equal.trans(Maybe<&2, Me.St>, T.Code(Stages(), n, vs, bs), T.Code(Decides(), n, vs, bs), T.Code(G.Group.decide(), n, vs, bs), choose(0, Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Decides(), n, vs, bs, False{{}}, at(vs, n, bs, Sh.Bin.lt{{}}, 9, 0, h, {{==}}), {{==}}),
      choose(1, Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Learns(), n, vs, bs, True{{}}, at(vs, n, bs, Sh.Bin.eq{{}}, 9, 1, h, {{==}}), {{==}})))

# the first part changes no variable that Owner.start reads
def still(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, {fp}, +en: U32, +f: U32, +rv: U32, h: Lo.Premises(n, vs, two, bs, v, m, cl, {fa})) -> Lo.Premises(n, De.Met(vs, en, f, rv), two, bs, v, m, cl, {fa}):
  match h:
    case (sm, (+r, (ha, rest))):
      +us = {{[L.Known{{G.Ready(), rv}}, L.Known{{G.Aged(), en}}, L.Known{{G.Allowed(), f}}, L.Known{{G.Stage(), 0}}] : L.Sets()}}
      (sm, (L.room.puts(us, vs, r), (L.keep(V.Un(Lo.Facts(m, cl, {fa}), {AR}), us, [G.Ready(), G.Aged(), G.Allowed(), G.Stage()], vs, r, {{==}}, {{==}}, ha, KEEPS), rest)))

def ends(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +m: U32, {fp}, {hs}, +e1: {{Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == T.Goes(T.Code(G.Owner.start(), n, {MET}, bs), De.Rest(), n) : Maybe<&2, Me.St>}}, h: Lo.Goal(n, {MET}, two, bs, m, t2, u0, fl, fh)) -> Goal(n, vs, two, bs, m, {fa}, {ha}):
  match h:
    case (+e, (+k, (+cs, (+run, (near, rest))))):
      +ws = {{L.Puts(V.Un(Lo.End.sets(e), {AR}), {MET}) : List<&2, U32>}}
      (e, (k, (cs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), T.Goes(T.Code(G.Owner.start(), n, {MET}, bs), De.Rest(), n), T.Code(De.Rest(), n, ws, cs), e1,
        Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, q => T.Goes(q, De.Rest(), n), T.Code(G.Owner.start(), n, {MET}, bs), Some{{Me.St{{ws, cs}}}}, run)), ((run, near), rest)))))

def by(+sm: Sw.Small(two), h: Unit) -> Unit:
  h
'''
i=out.index("def by(+sm"); out=out[:i]
out+=f'''def room(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, {fp}, h: Lo.Premises(n, vs, two, bs, v, m, cl, {fa})) -> K.P2(Sw.Small(two), L.Room(vs)):
  match h:
    case (a, (b, _)):
      (a, b)

def decides() -> Law():
  +n => +vs => +two => +bs => +v => +m => +cl => +t2 => +u0 => +fl => +fh => +w => +b => {" => ".join("+"+x for x in nums)} => +f => +h => decides.of(n, vs, two, bs, v, m, cl, {fa}, {ha}, h)
'''
i=out.index("def decides() -> Law()")
of=f'''def decides.of(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, {fp}, {hs}, h: Premises(n, vs, two, bs, v, m, cl, {fa}, {ha})) -> Goal(n, vs, two, bs, m, {fa}, {ha}):
  match h:
    case ((+st, (+hv, (+hf, +al))), ({"".join(f"(+q{i}, " for i in range(7))}+q7{")"*7}, +lo)):
      +sr = {{room(n, vs, two, bs, v, m, cl, {fa}, lo) : K.P2(Sw.Small(two), L.Room(vs))}}
      ends(n, vs, two, bs, m, {fa}, {ha}, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), T.Code(G.Group.decide(), n, vs, bs), T.Goes(T.Code(G.Owner.start(), n, {MET}, bs), De.Rest(), n), pass(n, vs, bs, st),
          Dp.owner()(vs)(bs)(Ln.Halves(two))(0)(n)(b)(fc)(rd)(lt){"".join(f"({x})" for x in rs+vv)}(en)(0)(Pt.Piece.of(cl))(f)({{==}}){"".join(f"(q{i})" for i in range(8))}(hf)(Ln.fine(two, K.p2.fst(Sw.Small(two), L.Room(vs), sr)))(K.p2.snd(Sw.Small(two), L.Room(vs), sr))(hv)(al)),
        Lo.by(U32.is_eq(m, G.Mode.asked()), U32.is_eq(m, G.Mode.many()), n, {MET}, two, bs, v, m, cl, {fa}, {{==}}, {{==}}, still(n, vs, two, bs, v, m, cl, {fa}, en, f, {RV}, lo)))

'''
out=out[:i]+of+out[i:]
out=out.replace("KEEPS","({==}, "*10+"Unit{}"+")"*10)
open(P,'w').write(out)
