# flat: the bytes of each instruction that Select writes for a plain block
# =======================================================================
#
# One lemma for each instruction: at most how many bytes Emit writes for it, from those of its
# words and of the code after it. r: the most bytes of the index of a local; o: of an offset.

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/leb.bend as Lb
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/sums.bend as U
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../Select/impl.bend as Sl
import ../../Naive/proofs/lin.bend as Li
import ../../Build/proofs/status_code.bend as Sc
import ../../Build/proofs/status_most.bend as Sm
import ./bytes.bend as By
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi

def Z(xs: Pi.Is()) -> Nat:
  Sc.Code.size(xs)

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Where a code is
# ---------------

# what holds there: late: there may be new cells; t: the local for a word that is used twice; w:
# the register hp; p: the bytes of the new cells
def Ctx(+r: Nat, +o: Nat, late: Bool, t: U32, w: Pi.Reg, +p: Nat) -> Data:
  K.P2({Nat.is_le(Lk.Uleb.room(t), r) == True{} : Bool}, K.P2(Pi.Reg.ok(w, r), K.P2(Pi.Some(late, p), Pi.Pend(o, p))))

def tmp(-r: Nat, -o: Nat, -late: Bool, -t: U32, -w: Pi.Reg, -p: Nat, cx: Ctx(r, o, late, t, w, p)) -> {Nat.is_le(Lk.Uleb.room(t), r) == True{} : Bool}:
  (ht, _) = cx
  ht

def hp(-r: Nat, -o: Nat, -late: Bool, -t: U32, -h: U32, -p: Nat, cx: Ctx(r, o, late, t, Pi.Reg.local{h}, p)) -> {Nat.is_le(Lk.Uleb.room(h), r) == True{} : Bool}:
  (_, r1) = cx
  (reg, _) = r1
  reg

def left(-r: Nat, -o: Nat, -late: Bool, -t: U32, -w: Pi.Reg, -p: Nat, cx: Ctx(r, o, late, t, w, p)) -> Pi.Pend(o, p):
  (_, r1) = cx
  (_, r2) = r1
  (_, pend) = r2
  pend

# the offsets of the words of a new cell
def two(-o: Nat, -p: Nat, h: Pi.Pend(o, p)) -> {Nat.is_le(2n, o) == True{} : Bool}:
  (a, _) = h
  a

def off(-o: Nat, -p: Nat, h: Pi.Pend(o, p)) -> {Nat.is_le(Lk.Uleb.room(U32.from_nat(p)), o) == True{} : Bool}:
  (_, h1) = h
  (_, h2) = h1
  (a, _) = h2
  a

def near(-o: Nat, -p: Nat, h: Pi.Pend(o, p)) -> {Nat.is_le(Lk.Uleb.room(U32.add(U32.from_nat(p), 8)), o) == True{} : Bool}:
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (a, _) = h3
  a

def far(-o: Nat, -p: Nat, h: Pi.Pend(o, p)) -> {Nat.is_le(Lk.Uleb.room(U32.add(U32.add(U32.from_nat(p), 8), 8)), o) == True{} : Bool}:
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (_, a) = h3
  a

# the bytes of the index of the local l
def Dx(l: Nat) -> Nat:
  Lk.Uleb.room(U32.from_nat(l))

# the pieces ps cost no more than e
def node(+ps: List<&2, Pi.Pc>, +r: Nat, +o: Nat, +late: Bool, +t: U32, +w: Pi.Reg, +p: Nat, +vs: List<&2, Nat>, cx: Ctx(r, o, late, t, w, p), +e: Li.Ex, ok: Pi.All.ok(ps, r, o, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}),
  c: {Li.ok(Nil{}, Pi.Cost.all(ps), e) == True{} : Bool}) -> {Nat.is_le(Z(Pi.Put.all(ps, t, w, p, Nil{})), Li.ev(e, Con{By.Late(late, r, o), Con{r, Con{o, vs}}})) == True{} : Bool}:
  (_, r1) = cx
  (reg, r2) = r1
  (some, pend) = r2
  +env = {Con{By.Late(late, r, o), Con{r, Con{o, vs}}} : List<&2, Nat>}
  +x = Li.ev(Pi.Cost.all(ps), env)
  K.le.trans(Z(Pi.Put.all(ps, t, w, p, Nil{})), x, Li.ev(e, env),
    (%K.add.zero(x) : {Nat.is_le(Z(Pi.Put.all(ps, t, w, p, Nil{})), _) == True{} : Bool}; Pi.all(ps, r, o, late, t, w, p, vs, reg, some, pend, Nil{}, ok) : {Nat.is_le(Z(Pi.Put.all(ps, t, w, p, Nil{})), x) == True{} : Bool}),
    Li.lin(env, Nil{}, Pi.Cost.all(ps), e, c, {==}))

# node for the code xs and the bound y, as they are written elsewhere: Bend compares two codes
# by their instructions here, and would compute the bytes of each constant to compare two sizes
def nodes(-xs: Pi.Is(), -y: Nat, +ps: List<&2, Pi.Pc>, +r: Nat, +o: Nat, +late: Bool, +t: U32, +w: Pi.Reg, +p: Nat, +vs: List<&2, Nat>, cx: Ctx(r, o, late, t, w, p), +e: Li.Ex, ok: Pi.All.ok(ps, r, o, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}),
  c: {Li.ok(Nil{}, Pi.Cost.all(ps), e) == True{} : Bool},
  ex: {Pi.Put.all(ps, t, w, p, Nil{}) == xs : List<&2, Em.Instr>}, ey: {Li.ev(e, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}) == y : Nat}) -> {Nat.is_le(Z(xs), y) == True{} : Bool}:
  %ex : {Nat.is_le(Z(_), y) == True{} : Bool}
  %ey : {Nat.is_le(Z(Pi.Put.all(ps, t, w, p, Nil{})), _) == True{} : Bool}
  node(ps, r, o, late, t, w, p, vs, cx, e, ok, c)

# after a call the register hp is whole; after a new cell, its bytes are left to add
def whole(+c: Nt.Ins, +n: U32, +t: U32, w: Pi.Reg, -p: Nat) -> {Nat.is_le(Z(Em.Ins.put(c, n, Em.At.whole(Pi.Here(t, w, p)))), Z(Em.Ins.put(c, n, Pi.Here(t, w, 0n)))) == True{} : Bool}:
  match w:
    case Pi.Reg.global{}:
      K.le.refl(Z(Em.Ins.put(c, n, Pi.Here(t, Pi.Reg.global{}, 0n))))
    case Pi.Reg.local{+h}:
      K.le.refl(Z(Em.Ins.put(c, n, Pi.Here(t, Pi.Reg.local{h}, 0n))))

def past2(+c: Nt.Ins, +n: U32, +t: U32, w: Pi.Reg, +p: Nat) -> {Nat.is_le(Z(Em.Ins.put(c, n, Em.At.past(Pi.Here(t, w, p), 2n))), Z(Em.Ins.put(c, n, Pi.Here(t, w, Nat.add(p, 16n))))) == True{} : Bool}:
  match w:
    case Pi.Reg.global{}:
      K.le.refl(Z(Em.Ins.put(c, n, Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n)))))
    case Pi.Reg.local{+h}:
      %U.add(p, 16n) : {Nat.is_le(Z(Em.Ins.put(c, n, Em.At{t, Em.Hp.local{h, U32.add(U32.from_nat(p), 16)}})), Z(Em.Ins.put(c, n, Em.At{t, Em.Hp.local{h, _}}))) == True{} : Bool}
      K.le.refl(Z(Em.Ins.put(c, n, Em.At{t, Em.Hp.local{h, U32.add(U32.from_nat(p), 16)}})))

def past3(+c: Nt.Ins, +n: U32, +t: U32, w: Pi.Reg, +p: Nat) -> {Nat.is_le(Z(Em.Ins.put(c, n, Em.At.past(Pi.Here(t, w, p), 3n))), Z(Em.Ins.put(c, n, Pi.Here(t, w, Nat.add(p, 24n))))) == True{} : Bool}:
  match w:
    case Pi.Reg.global{}:
      K.le.refl(Z(Em.Ins.put(c, n, Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 24n)))))
    case Pi.Reg.local{+h}:
      %U.add(p, 24n) : {Nat.is_le(Z(Em.Ins.put(c, n, Em.At{t, Em.Hp.local{h, U32.add(U32.from_nat(p), 24)}})), Z(Em.Ins.put(c, n, Em.At{t, Em.Hp.local{h, _}}))) == True{} : Bool}
      K.le.refl(Z(Em.Ins.put(c, n, Em.At{t, Em.Hp.local{h, U32.add(U32.from_nat(p), 24)}})))

def any(+x: U32) -> {Nat.is_le(Lk.Uleb.room(x), 5n) == True{} : Bool}:
  Sm.room.le(5n, x)

# the first word of a cell of 2 or 3 words
# Le of bytes_num.bend is Le of bytes_piece.bend, and Le of this file. The numbers are variables
# here, so that nothing evaluates them
def le.piece(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  h

def le.here(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  h

def plain(+a: Nat, +n: Nat, h: {Nat.is_le(a, n) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, 0n), n) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : {Nat.is_le(_, n) == True{} : Bool}
  h

# the same, once the high half is 2 or 3
def top2(x: U32) -> {Nat.is_le(Sc.Sleb.room(7n, 0, Lb.Leb.next(2, x)), 4n) == True{} : Bool}:
  match x:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +y = {Lb.Leb.next(2, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}) : U32}
      Nu.sleb.step(6n, y, 3n, Nu.sleb.step(5n, Lb.Leb.next(0, y), 2n, Nu.sleb.step(4n, Lb.Leb.next(0, Lb.Leb.next(0, y)), 1n, {==})))

def top3(x: U32) -> {Nat.is_le(Sc.Sleb.room(7n, 0, Lb.Leb.next(3, x)), 4n) == True{} : Bool}:
  match x:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +y = {Lb.Leb.next(3, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}) : U32}
      Nu.sleb.step(6n, y, 3n, Nu.sleb.step(5n, Lb.Leb.next(0, y), 2n, Nu.sleb.step(4n, Lb.Leb.next(0, Lb.Leb.next(0, y)), 1n, {==})))

def hdr2(f: Nt.Fn) -> {Nat.is_le(Z(Em.Wd.put(Nt.Wd.hdr{2n, f}, Nil{})), 8n) == True{} : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      +x = Lb.Leb.next(271, Lb.Leb.next(34688, U32.from_nat(u)))
      plain(Sc.Sleb.room(7n, 0, Lb.Leb.next(2, x)), 4n, le.here(Sc.Sleb.room(7n, 0, Lb.Leb.next(2, x)), 4n, top2(x)))

def hdr3(f: Nt.Fn) -> {Nat.is_le(Z(Em.Wd.put(Nt.Wd.hdr{3n, f}, Nil{})), 8n) == True{} : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      +x = Lb.Leb.next(399, Lb.Leb.next(51072, U32.from_nat(u)))
      plain(Sc.Sleb.room(7n, 0, Lb.Leb.next(3, x)), 4n, le.here(Sc.Sleb.room(7n, 0, Lb.Leb.next(3, x)), 4n, top3(x)))

# The end of a code
# -----------------

# no result
def stuck(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +c0: Unit, +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Ins.put(Sl.Ins.stuck(), U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(2n, By.Late(late, r, o))) == True{} : Bool}:
  node([Pi.Pc.save{}, Pi.Pc.i64{0, 2}], r, o, late, t, w, p, [], cx, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Unit{}, {==})

# the word e for the frame k
def give(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +e: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +cx: Ctx(r, o, late, t, w, p), +he: Pi.Cheap(e, a), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Sl.Ins.give(e, k), U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(8n, Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, b), a)))) == True{} : Bool}:
  node([Pi.Pc.save{}, Pi.Pc.exp{e, 3n}, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{k, 4n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(2n)}], r, o, late, t, w, p, [a, b], cx, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{3n}}}}, (he, (hk, (hk, ({==}, Unit{})))), {==})

# run the unevaluated word e
def eval(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +e: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +cx: Ctx(r, o, late, t, w, p), +he: Pi.Cheap(e, a), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Sl.Ins.eval(e, k), U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(50n, Nat.add(Nat.mul(3n, By.Late(late, r, o)), Nat.add(Nat.mul(4n, b), Nat.mul(8n, a))))) == True{} : Bool}:
  node([Pi.Pc.exp{e, 3n}, Pi.Pc.i64{0, 36}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.save{}, Pi.Pc.exp{e, 3n}, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{k, 4n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(2n)}], [Pi.Pc.exp{e, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 11}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.save{}, Pi.Pc.exp{e, 3n}, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{e, 3n}, Pi.Pc.i64{0, 37}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.exp{e, 3n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}], [Pi.Pc.exp{e, 3n}]}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(2n)}], [Pi.Pc.save{}, Pi.Pc.exp{e, 3n}, Pi.Pc.exp{k, 4n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.eval()}, 1n}]}]}], r, o, late, t, w, p, [a, b], cx, Li.Ex.add{Li.Ex.k{50n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.mul{8n, Li.Ex.v{3n}}}}}, (he, ((he, (hk, (hk, ({==}, Unit{})))), ((he, ((he, (hk, (he, ((he, ({==}, Unit{})), ((he, Unit{}), Unit{}))))), ((he, (hk, ({==}, Unit{}))), Unit{}))), Unit{}))), {==})

# call the function f, whose argument is live
def app.live(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(f, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(False{}, f, x, k)}, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(31n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c))))) == True{} : Bool}:
  node([Pi.Pc.exp{f, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 10}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.save{}, Pi.Pc.exp{f, 3n}, Pi.Pc.exp{x, 5n}, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{f, 3n}, Pi.Pc.i64{0, 37}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.exp{f, 3n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}], [Pi.Pc.exp{f, 3n}]}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(3n)}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], r, o, late, t, w, p, [a, b, c], cx, Li.Ex.add{Li.Ex.k{31n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{5n}}}}}, (hf, ((hf, (hx, (hk, (hf, ((hf, ({==}, Unit{})), ((hf, Unit{}), Unit{})))))), (Unit{}, Unit{}))), {==})

# call the function f, whose argument is dead
def app.dead(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(f, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(True{}, f, x, k)}, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(38n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c))))) == True{} : Bool}:
  nodes(Em.Ins.put(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(True{}, f, x, k)}, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p)), Nat.add(38n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))), [Pi.Pc.exp{f, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 10}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.save{}, Pi.Pc.exp{f, 3n}, Pi.Pc.exp{x, 5n}, Pi.Pc.exp{k, 4n}, Pi.Pc.word{Nt.Wd.nil{}, 8n}, Pi.Pc.exp{f, 3n}, Pi.Pc.i64{0, 37}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.exp{f, 3n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}], [Pi.Pc.exp{f, 3n}]}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(4n)}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], r, o, late, t, w, p, [a, b, c], cx, Li.Ex.add{Li.Ex.k{38n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{5n}}}}}, (hf, ((hf, (hx, (hk, (Pi.wd.nil(), (hf, ((hf, ({==}, Unit{})), ((hf, Unit{}), Unit{}))))))), (Unit{}, Unit{}))), {==}, {==}, {==})

# the same for a function that is known
def fun.live(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +g: Nt.Fn, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(Nt.Exp.imm{Nt.Wd.fun{g}}, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g}}, Sl.Call.words(False{}, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k)}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(31n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c))))) == True{} : Bool}:
  node([Pi.Pc.save{}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.fun{g}}, 3n}, Pi.Pc.exp{x, 5n}, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.fun{g}}, 3n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(3n)}], r, o, late, t, w, p, [a, b, c], cx, Li.Ex.add{Li.Ex.k{31n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{5n}}}}}, (hf, (hx, (hk, (hf, Unit{})))), {==})

# the same for a function that is known
def fun.dead(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +g: Nt.Fn, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(Nt.Exp.imm{Nt.Wd.fun{g}}, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g}}, Sl.Call.words(True{}, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k)}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(38n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c))))) == True{} : Bool}:
  nodes(Em.Ins.put(Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g}}, Sl.Call.words(True{}, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k)}, U32.from_nat(l), Pi.Here(t, w, p)), Nat.add(38n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))), [Pi.Pc.save{}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.fun{g}}, 3n}, Pi.Pc.exp{x, 5n}, Pi.Pc.exp{k, 4n}, Pi.Pc.word{Nt.Wd.nil{}, 8n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.fun{g}}, 3n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(4n)}], r, o, late, t, w, p, [a, b, c], cx, Li.Ex.add{Li.Ex.k{38n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.v{5n}}}}}, (hf, (hx, (hk, (Pi.wd.nil(), (hf, Unit{}))))), {==}, {==}, {==})

def apply.size(q: Bool) -> {Nat.is_le(Sc.Fn.size(Nt.Fn.rt{Sl.Rt.apply(q)}), 1n) == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

# call f with a list of arguments
def apply(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +q: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(f, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [f, x, k]}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(2n, Nat.add(By.Late(late, r, o), Nat.add(b, Nat.add(a, c))))) == True{} : Bool}:
  node([Pi.Pc.save{}, Pi.Pc.exp{f, 3n}, Pi.Pc.exp{x, 5n}, Pi.Pc.exp{k, 4n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, 1n}], r, o, late, t, w, p, [a, b, c], cx, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}}}, (hf, (hx, (hk, (apply.size(q), Unit{})))), {==})

# go on with a function of a def that has no arguments, or one
def jump0(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nt.Side, +j: List<&2, Word(8n)>, +u: Nat, +k: Nt.Exp, +b: Nat, +cx: Ctx(r, o, late, t, w, p), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.jump{Nt.Fn.def{s, j, u}, [k]}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(5n, Nat.add(By.Late(late, r, o), b))) == True{} : Bool}:
  node([Pi.Pc.save{}, Pi.Pc.exp{k, 3n}, Pi.Pc.jump{Nt.Fn.def{s, j, u}, 4n}], r, o, late, t, w, p, [b], cx, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, (hk, ({==}, Unit{})), {==})

def jump1(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nt.Side, +j: List<&2, Word(8n)>, +u: Nat, +e: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +cx: Ctx(r, o, late, t, w, p), +he: Pi.Cheap(e, a), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.jump{Nt.Fn.def{s, j, u}, [e, k]}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(5n, Nat.add(By.Late(late, r, o), Nat.add(a, b)))) == True{} : Bool}:
  node([Pi.Pc.save{}, Pi.Pc.exp{e, 3n}, Pi.Pc.exp{k, 4n}, Pi.Pc.jump{Nt.Fn.def{s, j, u}, 4n}], r, o, late, t, w, p, [a, b], cx, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, (he, (hk, ({==}, Unit{}))), {==})

# Codes that go on
# ----------------

# a new list
def cons(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Ins, +na: Nat, +nb: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na), +hb: Pi.Cheap(b, nb)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.call{71n, [a, b], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(6n, r), Nat.add(By.Late(late, r, o), Nat.add(na, Nat.add(nb, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n))))))))) == True{} : Bool}:
  node([Pi.Pc.save{}, Pi.Pc.exp{a, 3n}, Pi.Pc.exp{b, 4n}, Pi.Pc.call{U32.from_nat(71n)}, Pi.Pc.back{}, Pi.Pc.bind{l, 5n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, p))), 6n}], r, o, late, t, w, p, [na, nb, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}}, (ha, (hb, ({==}, whole(c, U32.from_nat(1n+l), t, w, p)))), {==})

# the label that two labels meet at
def least(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Ins, +na: Nat, +nb: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na), +hb: Pi.Cheap(b, nb)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.call{3n, [a, b], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(6n, r), Nat.add(By.Late(late, r, o), Nat.add(na, Nat.add(nb, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n))))))))) == True{} : Bool}:
  node([Pi.Pc.save{}, Pi.Pc.exp{a, 3n}, Pi.Pc.exp{b, 4n}, Pi.Pc.call{U32.from_nat(3n)}, Pi.Pc.back{}, Pi.Pc.bind{l, 5n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, p))), 6n}], r, o, late, t, w, p, [na, nb, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}}, (ha, (hb, ({==}, whole(c, U32.from_nat(1n+l), t, w, p)))), {==})

# the head of a list
def head(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.call{69n, [a], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(6n, r), Nat.add(By.Late(late, r, o), Nat.add(na, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))))))) == True{} : Bool}:
  node([Pi.Pc.save{}, Pi.Pc.exp{a, 3n}, Pi.Pc.call{U32.from_nat(69n)}, Pi.Pc.back{}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, p))), 5n}], r, o, late, t, w, p, [na, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, (ha, ({==}, whole(c, U32.from_nat(1n+l), t, w, p))), {==})

# its tail
def rest(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.call{70n, [a], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(6n, r), Nat.add(By.Late(late, r, o), Nat.add(na, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))))))) == True{} : Bool}:
  node([Pi.Pc.save{}, Pi.Pc.exp{a, 3n}, Pi.Pc.call{U32.from_nat(70n)}, Pi.Pc.back{}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, p))), 5n}], r, o, late, t, w, p, [na, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, (ha, ({==}, whole(c, U32.from_nat(1n+l), t, w, p))), {==})

# the pair that a is, where there are no new cells
def pair.of(+r: Nat, +o: Nat, +l: Nat, +t: U32, +w: Pi.Reg, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, False{}, t, w, 0n), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Sl.Ins.pair(a, c), U32.from_nat(l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(30n, Nat.mul(3n, r)), Nat.add(By.Late(False{}, r, o), Nat.add(Nat.mul(3n, na), Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))))))) == True{} : Bool}:
  +ht = tmp(r, o, False{}, t, w, 0n, cx)
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 6}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.i64{0, 3}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{a, 3n}, Pi.Pc.fill{}], [Pi.Pc.save{}, Pi.Pc.exp{a, 3n}, Pi.Pc.call{U32.from_nat(2n)}, Pi.Pc.back{}, Pi.Pc.tee{t}, Pi.Pc.mask{Em.Mask.none{}}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.when{[Pi.Pc.i64{0, 2}, Pi.Pc.op{Em.Opcode.return{}}]}, Pi.Pc.get{t}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, 0n))), 5n}], r, o, False{}, t, w, 0n, [na, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{3n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, (ha, ((ha, Unit{}), ((ha, (ht, (Unit{}, (ht, Unit{})))), ({==}, whole(c, U32.from_nat(1n+l), t, w, 0n))))), {==})

# the constructor that a is, where there are no new cells
def ctor.of(+r: Nat, +o: Nat, +l: Nat, +t: U32, +w: Pi.Reg, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, False{}, t, w, 0n), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Sl.Ins.norm(a, c), U32.from_nat(l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(30n, Nat.mul(3n, r)), Nat.add(By.Late(False{}, r, o), Nat.add(Nat.mul(3n, na), Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))))))) == True{} : Bool}:
  +ht = tmp(r, o, False{}, t, w, 0n, cx)
  nodes(Em.Ins.put(Sl.Ins.norm(a, c), U32.from_nat(l), Pi.Here(t, w, 0n)), Nat.add(Nat.add(30n, Nat.mul(3n, r)), Nat.add(By.Late(False{}, r, o), Nat.add(Nat.mul(3n, na), Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n))))))), [Pi.Pc.exp{a, 3n}, Pi.Pc.num{Em.Hi(Em.Kind.nat(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.ge{}}, Pi.Pc.if{[Pi.Pc.exp{a, 3n}, Pi.Pc.fill{}], [Pi.Pc.save{}, Pi.Pc.exp{a, 3n}, Pi.Pc.call{U32.from_nat(1n)}, Pi.Pc.back{}, Pi.Pc.tee{t}, Pi.Pc.mask{Em.Mask.none{}}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.when{[Pi.Pc.i64{0, 2}, Pi.Pc.op{Em.Opcode.return{}}]}, Pi.Pc.get{t}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, 0n))), 5n}], r, o, False{}, t, w, 0n, [na, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{3n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, (ha, (Pi.big.nat(), ((ha, Unit{}), ((ha, (ht, (Unit{}, (ht, Unit{})))), ({==}, whole(c, U32.from_nat(1n+l), t, w, 0n)))))), {==}, {==}, {==})

# a word in a local
def let.of(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.let{a, c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(1n, Nat.add(na, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p))))))) == True{} : Bool}:
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)), 5n}], r, o, late, t, w, p, [na, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))], cx, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, (ha, ({==}, K.le.refl(Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))))), {==})

# half of an array in the local j: a part of its flat array, or of its cell
def half.first(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +j: Nat, +c: Nt.Ins, +cx: Ctx(r, o, late, t, w, p), +hj: {Nat.is_le(Dx(j), r) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.let{Sl.Exp.half(j, True{}), c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(60n, Nat.mul(8n, r)), Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  node([Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.i64{0, 63}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.tee{t}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.i64{0, 38}, Pi.Pc.op{Em.Opcode.shl{}}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.mask{Em.Mask.no_u{}}, Pi.Pc.op{Em.Opcode.and{}}], [Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)), 5n}], r, o, late, t, w, p, [0n, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, (hj, ((hj, (ht, (ht, (ht, (ht, Unit{}))))), ((hj, ({==}, Unit{})), ({==}, K.le.refl(Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))))))), {==})

def half.second(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +j: Nat, +c: Nt.Ins, +cx: Ctx(r, o, late, t, w, p), +hj: {Nat.is_le(Dx(j), r) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.let{Sl.Exp.half(j, False{}), c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(60n, Nat.mul(8n, r)), Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  node([Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.i64{0, 63}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.tee{t}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.i64{0, 38}, Pi.Pc.op{Em.Opcode.shl{}}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.mask{Em.Mask.no_u{}}, Pi.Pc.op{Em.Opcode.and{}}], [Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(1n), 1n}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)), 5n}], r, o, late, t, w, p, [0n, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, (hj, ((hj, (ht, (ht, (ht, (ht, Unit{}))))), ((hj, ({==}, Unit{})), ({==}, K.le.refl(Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))))))), {==})

# the value of an array of one element in the local j, where there are no new cells
def leaf.of(+r: Nat, +o: Nat, +l: Nat, +t: U32, +w: Pi.Reg, +j: Nat, +c: Nt.Ins, +cx: Ctx(r, o, False{}, t, w, 0n), +hj: {Nat.is_le(Dx(j), r) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{j}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{j}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{j}], c}, U32.from_nat(l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(60n, Nat.mul(8n, r)), Nat.add(By.Late(False{}, r, o), Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n))))))) == True{} : Bool}:
  +ht = tmp(r, o, False{}, t, w, 0n, cx)
  node([Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.i64{0, 37}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}, Pi.Pc.fill{}], [Pi.Pc.save{}, Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.call{U32.from_nat(Sl.Rt.leaf())}, Pi.Pc.back{}, Pi.Pc.tee{t}, Pi.Pc.mask{Em.Mask.none{}}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.when{[Pi.Pc.i64{0, 2}, Pi.Pc.op{Em.Opcode.return{}}]}, Pi.Pc.get{t}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, 0n))), 5n}], r, o, False{}, t, w, 0n, [0n, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, (hj, ((hj, ({==}, Unit{})), ((hj, (ht, (Unit{}, (ht, Unit{})))), ({==}, whole(c, U32.from_nat(1n+l), t, w, 0n))))), {==})

# the label of the quantity of the pair a
def flag(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.let{Sl.Exp.flag(a), c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(25n, Nat.add(na, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p))))))) == True{} : Bool}:
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 6}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.word{Nt.Wd.lab{Cd.Name.quan(True{})}, 8n}], [Pi.Pc.word{Nt.Wd.lab{Cd.Name.quan(False{})}, 8n}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)), 5n}], r, o, late, t, w, p, [na, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))], cx, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, (ha, (({==}, Unit{}), (({==}, Unit{}), ({==}, K.le.refl(Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))))))), {==})

# c, when a passes a test
def data(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.data{}, a, Sl.Exp.any(), c, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(13n, Nat.add(By.Late(late, r, o), Nat.add(na, Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p))))))) == True{} : Bool}:
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.i64{0, 36}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)), 4n}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], r, o, late, t, w, p, [na, Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)))], cx, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, (ha, (K.le.refl(Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)))), (Unit{}, Unit{}))), {==})

def refl(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.rfl{}, a, Sl.Exp.any(), c, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(14n, Nat.add(By.Late(late, r, o), Nat.add(na, Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p))))))) == True{} : Bool}:
  nodes(Em.Ins.put(Nt.Ins.if{Nt.Test.rfl{}, a, Sl.Exp.any(), c, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p)), Nat.add(14n, Nat.add(By.Late(late, r, o), Nat.add(na, Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)))))), [Pi.Pc.exp{a, 3n}, Pi.Pc.word{Nt.Wd.rfl{}, 7n}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)), 4n}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], r, o, late, t, w, p, [na, Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)))], cx, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, (ha, (Pi.wd.rfl(), (K.le.refl(Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)))), (Unit{}, Unit{})))), {==}, {==}, {==})

def first.dead(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Sl.Test.first(True{}), a, Sl.Exp.any(), c, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(12n, Nat.add(By.Late(late, r, o), Nat.add(na, Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p))))))) == True{} : Bool}:
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 6}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)), 4n}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], r, o, late, t, w, p, [na, Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)))], cx, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, (ha, (K.le.refl(Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)))), (Unit{}, Unit{}))), {==})

def first.live(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Sl.Test.first(False{}), a, Sl.Exp.any(), c, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(15n, Nat.add(By.Late(late, r, o), Nat.add(na, Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p))))))) == True{} : Bool}:
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 7}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.i64{0, 2}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)), 4n}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], r, o, late, t, w, p, [na, Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)))], cx, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, (ha, (K.le.refl(Z(Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)))), (Unit{}, Unit{}))), {==})

# the word e for the frame k, unless e is none
def found(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +e: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +cx: Ctx(r, o, late, t, w, p), +he: Pi.Cheap(e, a), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.none{}, e, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(e, k)}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(17n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(Nat.mul(2n, a), Nat.mul(2n, b))))) == True{} : Bool}:
  node([Pi.Pc.exp{e, 3n}, Pi.Pc.mask{Em.Mask.none{}}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.save{}, Pi.Pc.i64{0, 2}], [Pi.Pc.save{}, Pi.Pc.exp{e, 3n}, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{k, 4n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(2n)}]}], r, o, late, t, w, p, [a, b], cx, Li.Ex.add{Li.Ex.k{17n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.mul{2n, Li.Ex.v{4n}}}}}, (he, (Unit{}, ((he, (hk, (hk, ({==}, Unit{})))), Unit{}))), {==})

# h when the list a has a value, else m
def more(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.nil{}, a, Sl.Exp.any(), m, h}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(12n, Nat.add(na, Nat.add(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))))))) == True{} : Bool}:
  nodes(Em.Ins.put(Nt.Ins.if{Nt.Test.nil{}, a, Sl.Exp.any(), m, h}, U32.from_nat(l), Pi.Here(t, w, p)), Nat.add(12n, Nat.add(na, Nat.add(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p)))))), [Pi.Pc.exp{a, 3n}, Pi.Pc.word{Nt.Wd.nil{}, 8n}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.code{Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p)), 5n}], [Pi.Pc.code{Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p)), 4n}]}], r, o, late, t, w, p, [na, Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p)))], cx, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, (ha, (Pi.wd.nil(), (K.le.refl(Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p)))), (K.le.refl(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p)))), Unit{})))), {==}, {==}, {==})

# h when a is the label j, m when it is another one
def label(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +j: List<&2, Word(8n)>, +a: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.lab{j}, a, Sl.Exp.any(), h, Nt.Ins.if{Nt.Test.is_lab{}, a, Sl.Exp.any(), m, Sl.Ins.stuck()}}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(24n, Nat.add(By.Late(late, r, o), Nat.add(Nat.mul(2n, na), Nat.add(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p)))))))) == True{} : Bool}:
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.word{Nt.Wd.lab{j}, 8n}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.code{Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p)), 4n}], [Pi.Pc.exp{a, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 5}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.code{Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p)), 5n}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}]}], r, o, late, t, w, p, [na, Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p)))], cx, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, (ha, ({==}, (K.le.refl(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p)))), ((ha, (K.le.refl(Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p)))), (Unit{}, Unit{}))), Unit{})))), {==})

# New cells
# ---------

# the flag that the word e gives, as the word at the offset i of the new cell
def flag.add(+r: Nat, +o: Nat, +a: Nat, +b: Nat, +z: Nat, h: {Nat.is_le(a, r) == True{} : Bool}, g: {Nat.is_le(b, o) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a, 3n+Nat.add(b, 1n+z)), Nat.add(Nat.add(5n, Nat.add(r, o)), z)) == True{} : Bool}:
  Li.lin([r, o, a, b, z], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}}, {==}, (h, (g, {==})))

def flag.loc(+r: Nat, +o: Nat, +a: Nat, +z: Nat, h: {Nat.is_le(a, 5n) == True{} : Bool}, g: {Nat.is_le(2n, o) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a, 1n+z), Nat.add(Nat.add(5n, Nat.add(r, o)), z)) == True{} : Bool}:
  Li.lin([r, o, a, z], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{5n}}, Li.Hy{1n, Li.Ex.k{2n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, {==}, (h, (g, {==})))

def flag.put(e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Nat, +o: Nat, +h: U32, +i: U32, +x: Pi.Is(), hh: {Nat.is_le(Lk.Uleb.room(h), r) == True{} : Bool}, g: {Nat.is_le(2n, o) == True{} : Bool}, hi: {Nat.is_le(Lk.Uleb.room(i), o) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Flags.put(Con{e, es}, h, i, x)), Nat.add(Nat.add(5n, Nat.add(r, o)), Z(Em.Flags.put(es, h, U32.add(i, 8), x)))) == True{} : Bool}:
  match e:
    case Nt.Exp.loc{+j}:
      flag.loc(r, o, Dx(j), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), any(U32.from_nat(j)), g)
    case Nt.Exp.imm{_}:
      Pi.over(Nat.add(5n, Nat.add(r, o)), Z(Em.Flags.put(es, h, U32.add(i, 8), x)))
    case Nt.Exp.reg{_}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)
    case Nt.Exp.load{_, _}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)
    case Nt.Exp.field{_, _, _}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)
    case Nt.Exp.byte{_, _}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)
    case Nt.Exp.op{_, _, _}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)
    case Nt.Exp.if{_, _, _, _, _}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)

# two such words, or one
def flags.two(+r: Nat, +o: Nat, +u: Nat, +v: Nat, +z: Nat, h: {Nat.is_le(u, Nat.add(Nat.add(5n, Nat.add(r, o)), v)) == True{} : Bool}, g: {Nat.is_le(v, Nat.add(Nat.add(5n, Nat.add(r, o)), z)) == True{} : Bool}) -> {Nat.is_le(u, Nat.add(Nat.add(10n, Nat.add(Nat.mul(2n, r), Nat.mul(2n, o))), z)) == True{} : Bool}:
  Li.lin([r, o, u, v, z], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}}}], Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{4n}}, {==}, (h, (g, {==})))

def flags.one(+r: Nat, +o: Nat, +u: Nat, +z: Nat, h: {Nat.is_le(u, Nat.add(Nat.add(5n, Nat.add(r, o)), z)) == True{} : Bool}) -> {Nat.is_le(u, Nat.add(Nat.add(10n, Nat.add(Nat.mul(2n, r), Nat.mul(2n, o))), z)) == True{} : Bool}:
  Li.lin([r, o, u, z], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}}}], Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{3n}}, {==}, (h, {==}))

def flags.pair(q: Bk.Quan, +a: Nt.Exp, +b: Nt.Exp, +r: Nat, +o: Nat, +h: U32, +p: Nat, +x: Pi.Is(), +hh: {Nat.is_le(Lk.Uleb.room(h), r) == True{} : Bool}, +pend: Pi.Pend(o, p)) ->
  {Nat.is_le(Z(Em.Flags.of(Nt.Cell.pair{q}, [a, b], h, U32.from_nat(p), x)), Nat.add(Nat.add(10n, Nat.add(Nat.mul(2n, r), Nat.mul(2n, o))), Z(x))) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      flags.one(r, o, Z(Em.Flags.put([b], h, U32.add(U32.from_nat(p), 8), x)), Z(x), flag.put(b, Nil{}, r, o, h, U32.add(U32.from_nat(p), 8), x, hh, two(o, p, pend), near(o, p, pend)))
    case Bk.Quan.Q1{}:
      flags.two(r, o, Z(Em.Flags.put([a, b], h, U32.from_nat(p), x)), Z(Em.Flags.put([b], h, U32.add(U32.from_nat(p), 8), x)), Z(x), flag.put(a, [b], r, o, h, U32.from_nat(p), x, hh, two(o, p, pend), off(o, p, pend)), flag.put(b, Nil{}, r, o, h, U32.add(U32.from_nat(p), 8), x, hh, two(o, p, pend), near(o, p, pend)))
    case Bk.Quan.Q2{}:
      flags.two(r, o, Z(Em.Flags.put([a, b], h, U32.from_nat(p), x)), Z(Em.Flags.put([b], h, U32.add(U32.from_nat(p), 8), x)), Z(x), flag.put(a, [b], r, o, h, U32.from_nat(p), x, hh, two(o, p, pend), off(o, p, pend)), flag.put(b, Nil{}, r, o, h, U32.add(U32.from_nat(p), 8), x, hh, two(o, p, pend), near(o, p, pend)))

# Nu.high, in the words of bytes_piece.bend and of this file
def piece.high(+h: U32, +x: U32, e1: {U32.is_zero(h) == False{} : Bool}, e2: {U32.is_zero(U32.shrn(h, 7n)) == False{} : Bool}, e3: {U32.shrn(U32.shrn(h, 7n), 7n) == 0 : U32}) -> {Nat.is_le(Sc.Sleb.room(10n, h, x), 7n) == True{} : Bool}:
  le.piece(Sc.Sleb.room(10n, h, x), 7n, Nu.high(h, x, e1, e2, e3))

def ins.high(+h: U32, +x: U32, e1: {U32.is_zero(h) == False{} : Bool}, e2: {U32.is_zero(U32.shrn(h, 7n)) == False{} : Bool}, e3: {U32.shrn(U32.shrn(h, 7n), 7n) == 0 : U32}) -> {Nat.is_le(Sc.Sleb.room(10n, h, x), 7n) == True{} : Bool}:
  le.here(Sc.Sleb.room(10n, h, x), 7n, Nu.high(h, x, e1, e2, e3))

# a frame that captures nothing, and one with a value
def frame0.l(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +h: U32, +p: Nat, +f: Nt.Fn, +k: Nt.Exp, +c: Nt.Ins, +b: Nat, +cx: Ctx(r, o, late, t, Pi.Reg.local{h}, p), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.frame{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, k], c}, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(b, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n)))))))) == True{} : Bool}:
  +hh = hp(r, o, late, t, h, p, cx)
  node([Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.word{Nt.Wd.hdr{2n, f}, 8n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{k, 3n}, Pi.Pc.store{U32.add(U32.from_nat(p), 8)}, Pi.Pc.store{U32.from_nat(p)}, Pi.Pc.get{h}, Pi.Pc.num{Em.Hi(Em.Kind.frame(), U32.or(64, Em.Wd.ptr.flags(False{}, 0n))), U32.from_nat(p), 7n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.local{h}, p), 2n)), 5n}], r, o, late, t, Pi.Reg.local{h}, p, [b, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n))))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, (hh, (hdr2(f), (hh, (hk, (near(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), (off(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), (hh, (piece.high(Em.Hi(Em.Kind.frame(), U32.or(64, Em.Wd.ptr.flags(False{}, 0n))), U32.from_nat(p), {==}, {==}, {==}), ({==}, past2(c, U32.from_nat(1n+l), t, Pi.Reg.local{h}, p)))))))))), {==})

def frame0.g(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +k: Nt.Exp, +c: Nt.Ins, +b: Nat, +cx: Ctx(r, o, late, t, Pi.Reg.global{}, p), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.frame{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, k], c}, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(b, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n)))))))) == True{} : Bool}:
  node([Pi.Pc.op{Em.Opcode.unreachable{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 2n)), 5n}], r, o, late, t, Pi.Reg.global{}, p, [b, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n))))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, ({==}, past2(c, U32.from_nat(1n+l), t, Pi.Reg.global{}, p)), {==})

def frame0(w: Pi.Reg, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +k: Nt.Exp, +c: Nt.Ins, +b: Nat, cx: Ctx(r, o, late, t, w, p), +hk: Pi.Cheap(k, b)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.frame{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, k], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(b, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 16n)))))))) == True{} : Bool}:
  match w:
    case Pi.Reg.global{}:
      frame0.g(r, o, late, l, t, p, f, k, c, b, cx, hk)
    case Pi.Reg.local{+h}:
      frame0.l(r, o, late, l, t, h, p, f, k, c, b, cx, hk)

def frame1.l(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +h: U32, +p: Nat, +f: Nt.Fn, +k: Nt.Exp, +e: Nt.Exp, +c: Nt.Ins, +b: Nat, +a: Nat, +cx: Ctx(r, o, late, t, Pi.Reg.local{h}, p), +hk: Pi.Cheap(k, b), +he: Pi.Cheap(e, a)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.frame{}, [Nt.Exp.imm{Nt.Wd.hdr{3n, f}}, k, e], c}, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, p))), Nat.add(Nat.add(31n, Nat.add(Nat.mul(4n, r), Nat.mul(3n, o))), Nat.add(b, Nat.add(a, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 24n))))))))) == True{} : Bool}:
  +hh = hp(r, o, late, t, h, p, cx)
  node([Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.word{Nt.Wd.hdr{3n, f}, 8n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{k, 3n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{e, 4n}, Pi.Pc.store{U32.add(U32.add(U32.from_nat(p), 8), 8)}, Pi.Pc.store{U32.add(U32.from_nat(p), 8)}, Pi.Pc.store{U32.from_nat(p)}, Pi.Pc.get{h}, Pi.Pc.num{Em.Hi(Em.Kind.frame(), U32.or(64, Em.Wd.ptr.flags(False{}, 0n))), U32.from_nat(p), 7n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.bind{l, 5n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.local{h}, p), 3n)), 6n}], r, o, late, t, Pi.Reg.local{h}, p, [b, a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 24n))))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.mul{3n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}, (hh, (hdr3(f), (hh, (hk, (hh, (he, (far(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), (near(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), (off(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), (hh, (piece.high(Em.Hi(Em.Kind.frame(), U32.or(64, Em.Wd.ptr.flags(False{}, 0n))), U32.from_nat(p), {==}, {==}, {==}), ({==}, past3(c, U32.from_nat(1n+l), t, Pi.Reg.local{h}, p))))))))))))), {==})

def frame1.g(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +k: Nt.Exp, +e: Nt.Exp, +c: Nt.Ins, +b: Nat, +a: Nat, +cx: Ctx(r, o, late, t, Pi.Reg.global{}, p), +hk: Pi.Cheap(k, b), +he: Pi.Cheap(e, a)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.frame{}, [Nt.Exp.imm{Nt.Wd.hdr{3n, f}}, k, e], c}, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, p))), Nat.add(Nat.add(31n, Nat.add(Nat.mul(4n, r), Nat.mul(3n, o))), Nat.add(b, Nat.add(a, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 24n))))))))) == True{} : Bool}:
  node([Pi.Pc.op{Em.Opcode.unreachable{}}, Pi.Pc.bind{l, 5n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 3n)), 6n}], r, o, late, t, Pi.Reg.global{}, p, [b, a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 24n))))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{31n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.mul{3n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}, ({==}, past3(c, U32.from_nat(1n+l), t, Pi.Reg.global{}, p)), {==})

def frame1(w: Pi.Reg, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +k: Nt.Exp, +e: Nt.Exp, +c: Nt.Ins, +b: Nat, +a: Nat, cx: Ctx(r, o, late, t, w, p), +hk: Pi.Cheap(k, b), +he: Pi.Cheap(e, a)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.frame{}, [Nt.Exp.imm{Nt.Wd.hdr{3n, f}}, k, e], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(31n, Nat.add(Nat.mul(4n, r), Nat.mul(3n, o))), Nat.add(b, Nat.add(a, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 24n))))))))) == True{} : Bool}:
  match w:
    case Pi.Reg.global{}:
      frame1.g(r, o, late, l, t, p, f, k, e, c, b, a, cx, hk, he)
    case Pi.Reg.local{+h}:
      frame1.l(r, o, late, l, t, h, p, f, k, e, c, b, a, cx, hk, he)

# a function with a value
def fn.l(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +h: U32, +p: Nat, +f: Nt.Fn, +e: Nt.Exp, +c: Nt.Ins, +a: Nat, +cx: Ctx(r, o, late, t, Pi.Reg.local{h}, p), +he: Pi.Cheap(e, a)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.fun{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, e], c}, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(a, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n)))))))) == True{} : Bool}:
  +hh = hp(r, o, late, t, h, p, cx)
  node([Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.word{Nt.Wd.hdr{2n, f}, 8n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{e, 3n}, Pi.Pc.store{U32.add(U32.from_nat(p), 8)}, Pi.Pc.store{U32.from_nat(p)}, Pi.Pc.get{h}, Pi.Pc.num{Em.Hi(Em.Kind.fun(), U32.or(64, Em.Wd.ptr.flags(False{}, 0n))), U32.from_nat(p), 7n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.local{h}, p), 2n)), 5n}], r, o, late, t, Pi.Reg.local{h}, p, [a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n))))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, (hh, (hdr2(f), (hh, (he, (near(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), (off(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), (hh, (piece.high(Em.Hi(Em.Kind.fun(), U32.or(64, Em.Wd.ptr.flags(False{}, 0n))), U32.from_nat(p), {==}, {==}, {==}), ({==}, past2(c, U32.from_nat(1n+l), t, Pi.Reg.local{h}, p)))))))))), {==})

def fn.g(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +e: Nt.Exp, +c: Nt.Ins, +a: Nat, +cx: Ctx(r, o, late, t, Pi.Reg.global{}, p), +he: Pi.Cheap(e, a)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.fun{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, e], c}, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(a, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n)))))))) == True{} : Bool}:
  node([Pi.Pc.op{Em.Opcode.unreachable{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 2n)), 5n}], r, o, late, t, Pi.Reg.global{}, p, [a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n))))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, ({==}, past2(c, U32.from_nat(1n+l), t, Pi.Reg.global{}, p)), {==})

def fn(w: Pi.Reg, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +e: Nt.Exp, +c: Nt.Ins, +a: Nat, cx: Ctx(r, o, late, t, w, p), +he: Pi.Cheap(e, a)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.fun{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, e], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(a, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 16n)))))))) == True{} : Bool}:
  match w:
    case Pi.Reg.global{}:
      fn.g(r, o, late, l, t, p, f, e, c, a, cx, he)
    case Pi.Reg.local{+h}:
      fn.l(r, o, late, l, t, h, p, f, e, c, a, cx, he)

# a thunk with a value
def thunk.l(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +h: U32, +p: Nat, +f: Nt.Fn, +e: Nt.Exp, +c: Nt.Ins, +a: Nat, +cx: Ctx(r, o, late, t, Pi.Reg.local{h}, p), +he: Pi.Cheap(e, a)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.exp{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, e], c}, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(a, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n)))))))) == True{} : Bool}:
  +hh = hp(r, o, late, t, h, p, cx)
  node([Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.word{Nt.Wd.hdr{2n, f}, 8n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{e, 3n}, Pi.Pc.store{U32.add(U32.from_nat(p), 8)}, Pi.Pc.store{U32.from_nat(p)}, Pi.Pc.get{h}, Pi.Pc.num{Em.Hi(Em.Kind.exp(), U32.or(64, Em.Wd.ptr.flags(False{}, 0n))), U32.from_nat(p), 7n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.local{h}, p), 2n)), 5n}], r, o, late, t, Pi.Reg.local{h}, p, [a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n))))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, (hh, (hdr2(f), (hh, (he, (near(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), (off(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), (hh, (piece.high(Em.Hi(Em.Kind.exp(), U32.or(64, Em.Wd.ptr.flags(False{}, 0n))), U32.from_nat(p), {==}, {==}, {==}), ({==}, past2(c, U32.from_nat(1n+l), t, Pi.Reg.local{h}, p)))))))))), {==})

def thunk.g(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +e: Nt.Exp, +c: Nt.Ins, +a: Nat, +cx: Ctx(r, o, late, t, Pi.Reg.global{}, p), +he: Pi.Cheap(e, a)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.exp{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, e], c}, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(a, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n)))))))) == True{} : Bool}:
  node([Pi.Pc.op{Em.Opcode.unreachable{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 2n)), 5n}], r, o, late, t, Pi.Reg.global{}, p, [a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n))))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, ({==}, past2(c, U32.from_nat(1n+l), t, Pi.Reg.global{}, p)), {==})

def thunk(w: Pi.Reg, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +e: Nt.Exp, +c: Nt.Ins, +a: Nat, cx: Ctx(r, o, late, t, w, p), +he: Pi.Cheap(e, a)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.exp{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, e], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(a, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 16n)))))))) == True{} : Bool}:
  match w:
    case Pi.Reg.global{}:
      thunk.g(r, o, late, l, t, p, f, e, c, a, cx, he)
    case Pi.Reg.local{+h}:
      thunk.l(r, o, late, l, t, h, p, f, e, c, a, cx, he)

# the pointer to the new cell of a pair: its flag is known, or it takes the flags of the words
def ptr.known(+r: Nat, +o: Nat, +a: Nat, +s: Nat, +z: Nat, h: {Nat.is_le(a, r) == True{} : Bool}, g: {Nat.is_le(s, 7n) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a, 1n+Nat.add(s, 1n+z)), Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), z)) == True{} : Bool}:
  Li.lin([r, o, a, s, z], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{4n}}, {==}, (h, (g, {==})))

def ptr.part(+r: Nat, +o: Nat, +a: Nat, +s: Nat, +f: Nat, +z: Nat, h: {Nat.is_le(a, r) == True{} : Bool}, g: {Nat.is_le(s, 7n) == True{} : Bool}, k: {Nat.is_le(f, Nat.add(Nat.add(10n, Nat.add(Nat.mul(2n, r), Nat.mul(2n, o))), 1n+z)) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a, 1n+Nat.add(s, 8n+f)), Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), z)) == True{} : Bool}:
  Li.lin([r, o, a, s, f, z], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{7n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{4n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.v{5n}}, {==}, (h, (g, (k, {==}))))

# its high half is known, so 7 bytes are enough
def ptr.size(q: Bk.Quan, d: Bool, +p: Nat) -> {Nat.is_le(Sc.Sleb.room(10n, Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(d, 2n))), U32.from_nat(p)), 7n) == True{} : Bool}:
  match q d:
    case Bk.Quan.Q0{} False{}:
      ins.high(Em.Hi(Em.Kind.pair(Bk.Quan.Q0{}), U32.or(64, Em.Wd.ptr.flags(False{}, 2n))), U32.from_nat(p), {==}, {==}, {==})
    case Bk.Quan.Q0{} True{}:
      ins.high(Em.Hi(Em.Kind.pair(Bk.Quan.Q0{}), U32.or(64, Em.Wd.ptr.flags(True{}, 2n))), U32.from_nat(p), {==}, {==}, {==})
    case Bk.Quan.Q1{} False{}:
      ins.high(Em.Hi(Em.Kind.pair(Bk.Quan.Q1{}), U32.or(64, Em.Wd.ptr.flags(False{}, 2n))), U32.from_nat(p), {==}, {==}, {==})
    case Bk.Quan.Q1{} True{}:
      ins.high(Em.Hi(Em.Kind.pair(Bk.Quan.Q1{}), U32.or(64, Em.Wd.ptr.flags(True{}, 2n))), U32.from_nat(p), {==}, {==}, {==})
    case Bk.Quan.Q2{} False{}:
      ins.high(Em.Hi(Em.Kind.pair(Bk.Quan.Q2{}), U32.or(64, Em.Wd.ptr.flags(False{}, 2n))), U32.from_nat(p), {==}, {==}, {==})
    case Bk.Quan.Q2{} True{}:
      ins.high(Em.Hi(Em.Kind.pair(Bk.Quan.Q2{}), U32.or(64, Em.Wd.ptr.flags(True{}, 2n))), U32.from_nat(p), {==}, {==}, {==})

def new.pair(k: Em.Known, +q: Bk.Quan, +a: Nt.Exp, +b: Nt.Exp, +r: Nat, +o: Nat, +h: U32, +p: Nat, +x: Pi.Is(), +hh: {Nat.is_le(Lk.Uleb.room(h), r) == True{} : Bool}, +pend: Pi.Pend(o, p)) ->
  {Nat.is_le(Z(Em.New.put(k, Nt.Cell.pair{q}, [a, b], h, U32.from_nat(p), x)), Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Z(x))) == True{} : Bool}:
  match k:
    case Em.Known.no{}:
      ptr.known(r, o, Lk.Uleb.room(h), Sc.Sleb.room(10n, Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(False{}, 2n))), U32.from_nat(p)), Z(x), hh, ptr.size(q, False{}, p))
    case Em.Known.yes{}:
      ptr.known(r, o, Lk.Uleb.room(h), Sc.Sleb.room(10n, Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(True{}, 2n))), U32.from_nat(p)), Z(x), hh, ptr.size(q, True{}, p))
    case Em.Known.part{}:
      ptr.part(r, o, Lk.Uleb.room(h), Sc.Sleb.room(10n, Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(False{}, 2n))), U32.from_nat(p)), Z(Em.Flags.of(Nt.Cell.pair{q}, [a, b], h, U32.from_nat(p), Em.Put.or(x))), Z(x), hh, ptr.size(q, False{}, p), flags.pair(q, a, b, r, o, h, p, Em.Put.or(x), hh, pend))

# the same, and the code after the cell
def new.rest(+q: Bk.Quan, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Ins, +r: Nat, +o: Nat, +l: Nat, +t: U32, +h: U32, +p: Nat, +hh: {Nat.is_le(Lk.Uleb.room(h), r) == True{} : Bool}, +pend: Pi.Pend(o, p)) ->
  {Nat.is_le(Z(Em.New.put(Em.Cell.seen(Nt.Cell.pair{q}, [a, b]), Nt.Cell.pair{q}, [a, b], h, U32.from_nat(p), Em.Put.set(U32.from_nat(l), Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.local{h}, p), 2n))))), Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), 1n+Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n))))))) == True{} : Bool}:
  +x = {Em.Put.set(U32.from_nat(l), Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.local{h}, p), 2n))) : Pi.Is()}
  +z = Z(Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.local{h}, p), 2n)))
  +y = Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n))))
  K.le.trans(Z(Em.New.put(Em.Cell.seen(Nt.Cell.pair{q}, [a, b]), Nt.Cell.pair{q}, [a, b], h, U32.from_nat(p), x)), Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Z(x)), Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), 1n+Nat.add(Dx(l), y)),
    new.pair(Em.Cell.seen(Nt.Cell.pair{q}, [a, b]), q, a, b, r, o, h, p, x, hh, pend), K.le.mono(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), 1n+Nat.add(Dx(l), z), 1n+Nat.add(Dx(l), y), K.le.mono(Dx(l), z, y, past2(c, U32.from_nat(1n+l), t, Pi.Reg.local{h}, p))))

# a pair
def tup.l(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +h: U32, +p: Nat, +q: Bk.Quan, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Ins, +na: Nat, +nb: Nat, +cx: Ctx(r, o, late, t, Pi.Reg.local{h}, p), +ha: Pi.Cheap(a, na), +hb: Pi.Cheap(b, nb)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.pair{q}, [a, b], c}, U32.from_nat(l), Pi.Here(t, Pi.Reg.local{h}, p))), Nat.add(Nat.add(8n, Nat.add(Nat.mul(2n, r), Nat.mul(2n, o))), Nat.add(na, Nat.add(nb, Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), 1n+Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n)))))))))) == True{} : Bool}:
  +hh = hp(r, o, late, t, h, p, cx)
  node([Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{a, 3n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{b, 4n}, Pi.Pc.store{U32.add(U32.from_nat(p), 8)}, Pi.Pc.store{U32.from_nat(p)}, Pi.Pc.code{Em.New.put(Em.Cell.seen(Nt.Cell.pair{q}, [a, b]), Nt.Cell.pair{q}, [a, b], h, U32.from_nat(p), Em.Put.set(U32.from_nat(l), Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.local{h}, p), 2n)))), 5n}], r, o, late, t, Pi.Reg.local{h}, p, [na, nb, Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), 1n+Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n))))))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, (hh, (ha, (hh, (hb, (near(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), (off(o, p, left(r, o, late, t, Pi.Reg.local{h}, p, cx)), new.rest(q, a, b, c, r, o, l, t, h, p, hh, left(r, o, late, t, Pi.Reg.local{h}, p, cx)))))))), {==})

# more than the bytes that are there
def pad(+a: Nat, +x: Nat, +y: Nat, h: {Nat.is_le(x, y) == True{} : Bool}) -> {Nat.is_le(x, Nat.add(a, y)) == True{} : Bool}:
  Li.lin([a, x, y], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, {==}, (h, {==}))

def tup.g(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +q: Bk.Quan, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Ins, +na: Nat, +nb: Nat, +cx: Ctx(r, o, late, t, Pi.Reg.global{}, p), +ha: Pi.Cheap(a, na), +hb: Pi.Cheap(b, nb)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.pair{q}, [a, b], c}, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, p))), Nat.add(Nat.add(8n, Nat.add(Nat.mul(2n, r), Nat.mul(2n, o))), Nat.add(na, Nat.add(nb, Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), 1n+Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n)))))))))) == True{} : Bool}:
  node([Pi.Pc.op{Em.Opcode.unreachable{}}, Pi.Pc.code{Em.Put.set(U32.from_nat(l), Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 2n))), 5n}], r, o, late, t, Pi.Reg.global{}, p, [na, nb, Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), 1n+Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n))))))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, pad(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Z(Em.Put.set(U32.from_nat(l), Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 2n)))), 1n+Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n))))), K.le.mono(1n+Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 2n))), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n)))), past2(c, U32.from_nat(1n+l), t, Pi.Reg.global{}, p))), {==})

def tup(w: Pi.Reg, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +q: Bk.Quan, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Ins, +na: Nat, +nb: Nat, cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na), +hb: Pi.Cheap(b, nb)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.pair{q}, [a, b], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(8n, Nat.add(Nat.mul(2n, r), Nat.mul(2n, o))), Nat.add(na, Nat.add(nb, Nat.add(Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), 1n+Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 16n)))))))))) == True{} : Bool}:
  match w:
    case Pi.Reg.global{}:
      tup.g(r, o, late, l, t, p, q, a, b, c, na, nb, cx, ha, hb)
    case Pi.Reg.local{+h}:
      tup.l(r, o, late, l, t, h, p, q, a, b, c, na, nb, cx, ha, hb)

# Constructors
# ------------

# whether the word on the stack is the constructor k
def is.zero(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Is.ctor(Nt.Special.zero{}, k, t, x)), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  nodes(Em.Is.ctor(Nt.Special.zero{}, k, t, x), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.word{Nt.Wd.nat{0n}, 8n}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.op{Em.Opcode.or32{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.wd.zero(), (ht, K.le.refl(Z(x))))), {==}, {==}, {==})

def is.succ(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Is.ctor(Nt.Special.succ{}, k, t, x)), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  nodes(Em.Is.ctor(Nt.Special.succ{}, k, t, x), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.num{Em.Hi(Em.Kind.nat(), Em.Flag.data()), 1, 7n}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.num{0, 4294967295, 5n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.op{Em.Opcode.or32{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.big.nat.data(), (Pi.big.low(), (ht, K.le.refl(Z(x)))))), {==}, {==}, {==})

def is.wnil(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Is.ctor(Nt.Special.wnil{}, k, t, x)), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  nodes(Em.Is.ctor(Nt.Special.wnil{}, k, t, x), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.word{Nt.Wd.word{0n, WNil{}}, 8n}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.op{Em.Opcode.or32{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.wd.wnil(), (ht, K.le.refl(Z(x))))), {==}, {==}, {==})

def is.wcon(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Is.ctor(Nt.Special.wcon{}, k, t, x)), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  node([Pi.Pc.tee{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, Em.Kind.word(1n)}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.i64{0, 32}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.op{Em.Opcode.or32{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (ht, K.le.refl(Z(x)))), {==})

def is.u32(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Is.ctor(Nt.Special.u32{}, k, t, x)), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  node([Pi.Pc.tee{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, Em.Kind.u32()}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.op{Em.Opcode.or32{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (ht, K.le.refl(Z(x)))), {==})

def is.none(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Is.ctor(Nt.Special.none{}, k, t, x)), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  node([Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, K.le.refl(Z(x)), {==})

# whether the word on the stack is the constructor k
def is.ctor(s: Nt.Special, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Is.ctor(s, k, t, x)), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  match s:
    case Nt.Special.zero{}:
      is.zero(r, o, late, l, t, w, p, k, x, cx)
    case Nt.Special.succ{}:
      is.succ(r, o, late, l, t, w, p, k, x, cx)
    case Nt.Special.wnil{}:
      is.wnil(r, o, late, l, t, w, p, k, x, cx)
    case Nt.Special.wcon{}:
      is.wcon(r, o, late, l, t, w, p, k, x, cx)
    case Nt.Special.u32{}:
      is.u32(r, o, late, l, t, w, p, k, x, cx)
    case Nt.Special.none{}:
      is.none(r, o, late, l, t, w, p, k, x, cx)

# the flags of a cell of n fields
def flags.few(n: Nat, few: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {Nat.is_le(Sc.Sleb.room(10n, 0, U32.or(Em.Flag.ptr(), U32.from_nat(n))), 1n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n++j:
      Pi.no.less({Nat.is_le(Sc.Sleb.room(10n, 0, U32.or(Em.Flag.ptr(), U32.from_nat(16n+j))), 1n) == True{} : Bool}, j, few)

def count.none(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Is.count(0n, x)), Nat.add(9n, Z(x))) == True{} : Bool}:
  node([Pi.Pc.i64{0, 32}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 63}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.i64{0, Em.Flag.data()}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.v{3n}}, K.le.refl(Z(x)), {==})

def count.some(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Is.count.if(True{}, n, x)), Nat.add(9n, Z(x))) == True{} : Bool}:
  node([Pi.Pc.i64{0, 32}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 47}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.num{0, U32.or(Em.Flag.ptr(), U32.from_nat(n)), 1n}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.v{3n}}, (flags.few(n, few), K.le.refl(Z(x))), {==})

def few.is(n: Nat, few: {Nat.is_lt(1n+n, 16n) == True{} : Bool}) -> {Nat.is_lt(n, 15n) == True{} : Bool}:
  few

# whether it has n fields
def count(n: Nat, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Is.count(n, x)), Nat.add(9n, Z(x))) == True{} : Bool}:
  match n:
    case 0n:
      count.none(r, o, late, l, t, w, p, x, cx)
    case 1n+(+m):
      %Equal.sym(Bool, Nat.is_lt(m, 15n), True{}, few.is(m, few)) : {Nat.is_le(Z(Em.Is.count.if(_, 1n+m, x)), Nat.add(9n, Z(x))) == True{} : Bool}
      count.some(r, o, late, l, t, w, p, 1n+m, x, cx, few)

def cell.none(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Is.cell(0n, k, x)), Nat.add(20n, Z(x))) == True{} : Bool}:
  node([Pi.Pc.ctor{k, Em.Flag.data(), 0}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.v{3n}}, K.le.refl(Z(x)), {==})

def cell.some(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  {Nat.is_le(Z(Em.Is.cell.if(True{}, n, k, x)), Nat.add(20n, Z(x))) == True{} : Bool}:
  node([Pi.Pc.mask{Em.Mask.no_data{}}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.ctor{k, U32.or(Em.Flag.ptr(), U32.from_nat(n)), 0}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.k{20n}, Li.Ex.v{3n}}, K.le.refl(Z(x)), {==})

# whether it is the constructor k with a cell of n fields
def cell(n: Nat, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Is.cell(n, k, x)), Nat.add(20n, Z(x))) == True{} : Bool}:
  match n:
    case 0n:
      cell.none(r, o, late, l, t, w, p, k, x, cx)
    case 1n+(+m):
      %Equal.sym(Bool, Nat.is_lt(m, 15n), True{}, few.is(m, few)) : {Nat.is_le(Z(Em.Is.cell.if(_, 1n+m, k, x)), Nat.add(20n, Z(x))) == True{} : Bool}
      cell.some(r, o, late, l, t, w, p, k, 1n+m, x, cx)

def fields.same(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Is.fields.if(True{}, n, t, x)), Nat.add(Nat.add(22n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  K.le.trans(Z(Em.Is.fields.if(True{}, n, t, x)), Nat.add(Nat.add(12n, Nat.mul(2n, r)), Nat.add(10n, Z(x))), Nat.add(Nat.add(22n, Nat.mul(2n, r)), Z(x)), nodes(Em.Is.fields.if(True{}, n, t, x), Nat.add(Nat.add(12n, Nat.mul(2n, r)), Nat.add(10n, Z(x))), [Pi.Pc.tee{t}, Pi.Pc.num{Em.Hi(Em.Kind.label(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.get{t}, Pi.Pc.code{Em.Is.count(n, Em.Put.either(x)), 3n}], r, o, late, t, w, p, [Nat.add(10n, Z(x))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.big.label(), (ht, count(n, r, o, late, l, t, w, p, Em.Put.either(x), cx, few)))), {==}, {==}, {==}), Li.lin([r, o, Z(x)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{22n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{2n}}, {==}, {==}))

def fields.other(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Is.fields.if(False{}, n, t, x)), Nat.add(Nat.add(22n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  K.le.trans(Z(Em.Is.fields.if(False{}, n, t, x)), Nat.add(Nat.add(12n, Nat.mul(2n, r)), Nat.add(10n, Z(x))), Nat.add(Nat.add(22n, Nat.mul(2n, r)), Z(x)), nodes(Em.Is.fields.if(False{}, n, t, x), Nat.add(Nat.add(12n, Nat.mul(2n, r)), Nat.add(10n, Z(x))), [Pi.Pc.tee{t}, Pi.Pc.num{Em.Hi(Em.Kind.label(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.op{Em.Opcode.eqz32{}}, Pi.Pc.get{t}, Pi.Pc.code{Em.Is.count(n, Em.Put.both(x)), 3n}], r, o, late, t, w, p, [Nat.add(10n, Z(x))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.big.label(), (ht, count(n, r, o, late, l, t, w, p, Em.Put.both(x), cx, few)))), {==}, {==}, {==}), Li.lin([r, o, Z(x)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{22n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{2n}}, {==}, {==}))

def fields.any(same: Bool, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Is.fields.if(same, n, t, x)), Nat.add(Nat.add(22n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  match same:
    case True{}:
      fields.same(r, o, late, l, t, w, p, n, x, cx, few)
    case False{}:
      fields.other(r, o, late, l, t, w, p, n, x, cx, few)

# more room than is needed
def room(+z: Nat, +x: Nat, +a: Nat, +b: Nat, h: {Nat.is_le(z, Nat.add(a, x)) == True{} : Bool}, g: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(z, Nat.add(b, x)) == True{} : Bool}:
  Li.lin([z, x, a, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, {==}, (h, (g, {==})))

# whether the constructor on the stack, of the label s, has n fields
def is.fields(s: Nt.Special, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Is.fields(s, n, t, x)), Nat.add(Nat.add(22n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  match s:
    case Nt.Special.zero{}:
      fields.any(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), r, o, late, l, t, w, p, n, x, cx, few)
    case Nt.Special.succ{}:
      fields.any(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), r, o, late, l, t, w, p, n, x, cx, few)
    case Nt.Special.wnil{}:
      fields.any(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), r, o, late, l, t, w, p, n, x, cx, few)
    case Nt.Special.wcon{}:
      fields.any(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), r, o, late, l, t, w, p, n, x, cx, few)
    case Nt.Special.u32{}:
      fields.any(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), r, o, late, l, t, w, p, n, x, cx, few)
    case Nt.Special.none{}:
      room(Z(Em.Is.count(n, x)), Z(x), 9n, Nat.add(22n, Nat.mul(2n, r)), count(n, r, o, late, l, t, w, p, x, cx, few), {==})

def exact.end(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(x))))))), Nat.add(Nat.add(33n, Nat.mul(2n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  K.le.trans(Z(Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(x))))))), Nat.add(Nat.add(11n, Nat.mul(2n, r)), Nat.add(22n, Z(x))), Nat.add(Nat.add(33n, Nat.mul(2n, r)), Z(x)), nodes(Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(x)))))), Nat.add(Nat.add(11n, Nat.mul(2n, r)), Nat.add(22n, Z(x))), [Pi.Pc.get{t}, Pi.Pc.num{Em.Hi(Em.Kind.label(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.get{t}, Pi.Pc.code{Em.Is.cell(n, k, Em.Put.either(Em.Put.both(x))), 3n}], r, o, late, t, w, p, [Nat.add(22n, Z(x))], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{11n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.big.label(), (ht, cell(n, r, o, late, l, t, w, p, k, Em.Put.either(Em.Put.both(x)), cx, few)))), {==}, {==}, {==}), Li.lin([r, o, Z(x)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{11n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{22n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{33n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{2n}}, {==}, {==}))

def exact.any(same: Bool, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nt.Special, +k: List<&2, Word(8n)>, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Is.exact.if(same, s, k, n, t, x)), Nat.add(Nat.add(61n, Nat.mul(4n, r)), Z(x))) == True{} : Bool}:
  match same:
    case True{}:
      Li.lin([r, Z(Em.Is.ctor(s, k, t, Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(x)))))))), Z(Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(x))))))), Z(x)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{33n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.v{3n}}}], Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{61n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.v{3n}}, {==},
        (is.ctor(s, r, o, late, l, t, w, p, k, Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(x)))))), cx), (exact.end(r, o, late, l, t, w, p, k, n, x, cx, few), {==})))
    case False{}:
      room(Z(Em.Is.cell(n, k, x)), Z(x), 20n, Nat.add(61n, Nat.mul(4n, r)), cell(n, r, o, late, l, t, w, p, k, x, cx, few), {==})

# whether it is the constructor k, of the label s, with n fields
def is.exact(s: Nt.Special, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Is.exact(s, k, n, t, x)), Nat.add(Nat.add(61n, Nat.mul(4n, r)), Z(x))) == True{} : Bool}:
  match s:
    case Nt.Special.zero{}:
      exact.any(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), r, o, late, l, t, w, p, Nt.Special.zero{}, k, n, x, cx, few)
    case Nt.Special.succ{}:
      exact.any(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), r, o, late, l, t, w, p, Nt.Special.succ{}, k, n, x, cx, few)
    case Nt.Special.wnil{}:
      exact.any(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), r, o, late, l, t, w, p, Nt.Special.wnil{}, k, n, x, cx, few)
    case Nt.Special.wcon{}:
      exact.any(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), r, o, late, l, t, w, p, Nt.Special.wcon{}, k, n, x, cx, few)
    case Nt.Special.u32{}:
      exact.any(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), r, o, late, l, t, w, p, Nt.Special.u32{}, k, n, x, cx, few)
    case Nt.Special.none{}:
      room(Z(Em.Is.cell(n, k, x)), Z(x), 20n, Nat.add(61n, Nat.mul(4n, r)), cell(n, r, o, late, l, t, w, p, k, x, cx, few), {==})

def field.none(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +i: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Field.put(Nt.Special.none{}, i, t, x)), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x))) == True{} : Bool}:
  node([Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(i), 1n}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{47n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (Pi.near(i, hi), K.le.refl(Z(x))), {==})

def field.succ(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +i: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Field.put(Nt.Special.succ{}, i, t, x)), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  nodes(Em.Field.put(Nt.Special.succ{}, i, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.num{Em.Hi(Em.Kind.label(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.get{t}, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.sub{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(i), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{47n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.big.label(), ((ht, Unit{}), ((ht, (Pi.near(i, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})

def field.zero(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +i: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Field.put(Nt.Special.zero{}, i, t, x)), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  nodes(Em.Field.put(Nt.Special.zero{}, i, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.num{Em.Hi(Em.Kind.label(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.get{t}, Pi.Pc.num{Em.Hi(33, 0), 0, 7n}, Pi.Pc.op{Em.Opcode.add{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(i), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{47n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.big.label(), ((ht, (Pi.big.bool(), Unit{})), ((ht, (Pi.near(i, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})

def field.wnil(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +i: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Field.put(Nt.Special.wnil{}, i, t, x)), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  nodes(Em.Field.put(Nt.Special.wnil{}, i, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.num{Em.Hi(Em.Kind.label(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.get{t}, Pi.Pc.num{Em.Hi(33, 0), 0, 7n}, Pi.Pc.op{Em.Opcode.add{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(i), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{47n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.big.label(), ((ht, (Pi.big.bool(), Unit{})), ((ht, (Pi.near(i, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})

def field.u32(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +i: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Field.put(Nt.Special.u32{}, i, t, x)), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  nodes(Em.Field.put(Nt.Special.u32{}, i, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.num{Em.Hi(Em.Kind.label(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.get{t}, Pi.Pc.num{Em.Hi(33, 0), 0, 7n}, Pi.Pc.op{Em.Opcode.add{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(i), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{47n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.big.label(), ((ht, (Pi.big.bool(), Unit{})), ((ht, (Pi.near(i, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})

def field.wcon0(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +hi: {Nat.is_lt(0n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Field.put(Nt.Special.wcon{}, 0n, t, x)), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  nodes(Em.Field.put(Nt.Special.wcon{}, 0n, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.num{Em.Hi(Em.Kind.label(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.word{Nt.Wd.ctor{Nt.Name.bool(True{})}, 11n}, Pi.Pc.word{Nt.Wd.ctor{Nt.Name.bool(False{})}, 11n}, Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.op{Em.Opcode.select{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{47n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.big.label(), (({==}, ({==}, (ht, Unit{}))), ((ht, (Pi.near(0n, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})

def field.wcon1(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +i: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +hi: {Nat.is_lt(1n+i, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Field.put(Nt.Special.wcon{}, 1n+i, t, x)), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x))) == True{} : Bool}:
  +ht = tmp(r, o, late, t, w, p, cx)
  nodes(Em.Field.put(Nt.Special.wcon{}, 1n+i, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.num{Em.Hi(Em.Kind.label(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.get{t}, Pi.Pc.mask{Em.Mask.high{}}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.num{Em.Hi(1, 0), 0, 6n}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.get{t}, Pi.Pc.num{0, 4294967295, 5n}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.or{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(1n+i), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, Li.Ex.add{Li.Ex.add{Li.Ex.k{47n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, (ht, (Pi.big.label(), ((ht, (Pi.big.one(), (ht, (Pi.big.low(), Unit{})))), ((ht, (Pi.near(1n+i, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})

# the field i of a constructor of the label s
def field(s: Nt.Special, i: Nat, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Field.put(s, i, t, x)), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x))) == True{} : Bool}:
  match s i:
    case Nt.Special.none{} +j:
      field.none(r, o, late, l, t, w, p, j, x, cx, hi)
    case Nt.Special.succ{} +j:
      field.succ(r, o, late, l, t, w, p, j, x, cx, hi)
    case Nt.Special.zero{} +j:
      field.zero(r, o, late, l, t, w, p, j, x, cx, hi)
    case Nt.Special.wnil{} +j:
      field.wnil(r, o, late, l, t, w, p, j, x, cx, hi)
    case Nt.Special.u32{} +j:
      field.u32(r, o, late, l, t, w, p, j, x, cx, hi)
    case Nt.Special.wcon{} 0n:
      field.wcon0(r, o, late, l, t, w, p, x, cx, hi)
    case Nt.Special.wcon{} 1n+(+j):
      field.wcon1(r, o, late, l, t, w, p, j, x, cx, hi)

# a field in a local
def let.field(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +a: Nt.Exp, +i: Nat, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na), +hi: {Nat.is_lt(i, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.let{Nt.Exp.field{k, a, i}, c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(na, Nat.add(Nat.add(47n, Nat.mul(4n, r)), 1n+Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p))))))) == True{} : Bool}:
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.code{Em.Field.put(Nt.Special.of(k), i, t, Em.Put.set(U32.from_nat(l), Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))), 4n}], r, o, late, t, w, p, [na, Nat.add(Nat.add(47n, Nat.mul(4n, r)), 1n+Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))))], cx, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, (ha, field(Nt.Special.of(k), i, r, o, late, l, t, w, p, Em.Put.set(U32.from_nat(l), Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p))), cx, hi)), {==})

# h when a is the constructor k with n fields, else m
def arm.only(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +n: Nat, +a: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.exact{k, n}, a, Sl.Exp.any(), h, m}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(na, Nat.add(Nat.add(61n, Nat.mul(4n, r)), 2n+Nat.add(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), 1n+Nat.add(Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))), 1n))))) == True{} : Bool}:
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.code{Em.Is.exact(Nt.Special.of(k), k, n, t, [Em.Instr.if{Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p)), Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))}]), 4n}], r, o, late, t, w, p, [na, Nat.add(Nat.add(61n, Nat.mul(4n, r)), 2n+Nat.add(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), 1n+Nat.add(Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))), 1n)))], cx, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, (ha, is.exact(Nt.Special.of(k), r, o, late, l, t, w, p, k, n, [Em.Instr.if{Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p)), Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))}], cx, few)), {==})

# h when a constructor k has n fields
def arm.count(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +n: Nat, +a: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na), +few: {Nat.is_lt(n, 16n) == True{} : Bool}) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.count{k, n}, a, Sl.Exp.any(), h, m}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(na, Nat.add(Nat.add(22n, Nat.mul(2n, r)), 2n+Nat.add(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), 1n+Nat.add(Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))), 1n))))) == True{} : Bool}:
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.code{Em.Is.fields(Nt.Special.of(k), n, t, [Em.Instr.if{Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p)), Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))}]), 4n}], r, o, late, t, w, p, [na, Nat.add(Nat.add(22n, Nat.mul(2n, r)), 2n+Nat.add(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), 1n+Nat.add(Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))), 1n)))], cx, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, (ha, is.fields(Nt.Special.of(k), r, o, late, l, t, w, p, n, [Em.Instr.if{Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p)), Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))}], cx, few)), {==})

# h when a is the constructor k
def arm.ctor(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +a: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  {Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.ctor{k}, a, Sl.Exp.any(), h, m}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(na, Nat.add(Nat.add(28n, Nat.mul(2n, r)), 2n+Nat.add(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), 1n+Nat.add(Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))), 1n))))) == True{} : Bool}:
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.code{Em.Is.ctor(Nt.Special.of(k), k, t, [Em.Instr.if{Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p)), Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))}]), 4n}], r, o, late, t, w, p, [na, Nat.add(Nat.add(28n, Nat.mul(2n, r)), 2n+Nat.add(Z(Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p))), 1n+Nat.add(Z(Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))), 1n)))], cx, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, (ha, is.ctor(Nt.Special.of(k), r, o, late, l, t, w, p, k, [Em.Instr.if{Em.Ins.put(h, U32.from_nat(l), Pi.Here(t, w, p)), Em.Ins.put(m, U32.from_nat(l), Pi.Here(t, w, p))}], cx)), {==})
