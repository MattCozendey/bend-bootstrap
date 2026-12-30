# SPIR-V Build: the program that ends at once with a status
# ==========================================================
#
# Proves that Status.source(none) compiles and links to Status.bytes(Status.word(none)),
# abstracting Rt.Layout.main() as a variable so no checker evaluates large runtime addresses.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/nat.bend as Ta
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flat/proofs/asks.bend as As
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Select/proofs/source.bend as Se
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/label_laws.bend as Ll
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../Link/proofs/place_tree.bend as Pt
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/prog_ok.bend as Po
import ../impl.bend as Sb
import ../program.bend as Spb
import ./rt_labs.bend as Rl
import ./rt_len.bend as Rln
import ./rt_top_ok.bend as Rto

# Length of linked code
# ---------------------

def Bodies.len(bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}: 0n
    case Con{Cd.Body{_, _, _, ws}, rest}: Nat.add(List.length(&2, Cd.Word32, ws), Bodies.len(rest))

def words.link.len(ws: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, U32>) ->
  {List.length(&2, U32, Lk.Words.link(ws, ps, ls, r)) == Nat.add(List.length(&2, Cd.Word32, ws), List.length(&2, U32, r)) : Nat}:
  match ws:
    case Nil{}: {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, U32, Lk.Words.link(rest, ps, ls, r)),
        Nat.add(List.length(&2, Cd.Word32, rest), List.length(&2, U32, r)),
        words.link.len(rest, ps, ls, r))

def bodies.link.len(bs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels) ->
  {List.length(&2, U32, Lk.Bodies.link(bs, ps, ls)) == Bodies.len(bs) : Nat}:
  match bs:
    case Nil{}: {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      %bodies.link.len(rest, ps, ls) :
        {List.length(&2, U32, Lk.Words.link(ws, ps, ls, Lk.Bodies.link(rest, ps, ls))) == Nat.add(List.length(&2, Cd.Word32, ws), _) : Nat}
      words.link.len(ws, ps, ls, Lk.Bodies.link(rest, ps, ls))

# General Program.code success lemma (never evaluates Boot.out or Code.limit)
# ---------------------------------------------------------------------------

def nat.le.u32(+k: Nat, +lim: U32, hfits: {N.fits(32n, k) == True{} : Bool}, hle: {U32.is_le(U32.from_nat(k), lim) == True{} : Bool}) ->
  {Nat.is_le(k, U32.to_nat(lim)) == True{} : Bool}:
  +e : {U32.to_nat(U32.from_nat(k)) == k : Nat} =
    (%Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)) : {U32.to_nat(_) == k : Nat}; N.fits.eq(32n, k, hfits))
  %e : {Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}
  Q.le.nat(U32.from_nat(k), lim, hle)

def All(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}

def program.code.go.true(ok: Bool, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +n: U32, +lim: U32, h: {ok == True{} : Bool}) ->
  {Lk.Program.code.go(ok, regs, bs, n, lim) == Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(n)), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, n), w => Lk.Code.fit.in(w, lim)) : Maybe<&2, List<&2, U32>>}:
  match ok h:
    case True{} _: {==}
    case False{} e: K.ff({None{} == Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(n)), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, n), w => Lk.Code.fit.in(w, lim)) : Maybe<&2, List<&2, U32>>}, e)

def program.code.gen(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32,
  htop: {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))) == True{} : Bool},
  hlack: {Lk.Bodies.lack(All(regs, bs), Lk.Bodies.places(All(regs, bs))) == False{} : Bool},
  hlab: {Lk.Labels.fit(Lk.Labels.of(All(regs, bs), Lb.Labels.none())) == True{} : Bool},
  hdis: {Lk.Places.distinct(All(regs, bs), Nm.Trie.empty{}) == True{} : Bool},
  hlen: {Nat.is_le(Nat.add(Bodies.len(All(regs, bs)), 5n), U32.to_nat(lim)) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(regs, bs, most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +as = All(regs, bs)
  +n = U32.from_nat(Lk.Bodies.top(bs, 8n))
  +ps = Lk.Bodies.places(as)
  +ls = Lk.Labels.of(as, Lb.Labels.none())
  +ws : List<&2, U32> = Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(as, ps, ls)}}}}}
  +hok : {Ct.And.then(Bool.not(Lk.Bodies.lack(as, ps)), u => Ct.And.then(Lk.Labels.fit(ls), v => Lk.Places.distinct(as, Nm.Trie.empty{}))) == True{} : Bool} =
    (%Equal.sym(Bool, Lk.Bodies.lack(as, ps), False{}, hlack) :
       {Ct.And.then(Bool.not(_), u => Ct.And.then(Lk.Labels.fit(ls), v => Lk.Places.distinct(as, Nm.Trie.empty{}))) == True{} : Bool};
     %Equal.sym(Bool, Lk.Labels.fit(ls), True{}, hlab) :
       {Ct.And.then(_, v => Lk.Places.distinct(as, Nm.Trie.empty{})) == True{} : Bool};
     hdis)
  +hbc : {Lk.Bodies.code(as, n) == Some{ws} : Maybe<&2, List<&2, U32>>} =
    (%Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Bodies.code(as, n),
       Lk.Bodies.code.if(Ct.And.then(Bool.not(Lk.Bodies.lack(as, ps)), u => Ct.And.then(Lk.Labels.fit(ls), v => Lk.Places.distinct(as, Nm.Trie.empty{}))), as, ps, ls, n),
       Po.bodies.code.eq(as, n)) : {_ == Some{ws} : Maybe<&2, List<&2, U32>>};
     %Equal.sym(Bool, Ct.And.then(Bool.not(Lk.Bodies.lack(as, ps)), u => Ct.And.then(Lk.Labels.fit(ls), v => Lk.Places.distinct(as, Nm.Trie.empty{}))), True{}, hok) :
       {Lk.Bodies.code.if(_, as, ps, ls, n) == Some{ws} : Maybe<&2, List<&2, U32>>};
     {==})
  +elen : {List.length(&2, U32, ws) == Nat.add(Bodies.len(as), 5n) : Nat} =
    Equal.trans(Nat, 5n+List.length(&2, U32, Lk.Bodies.link(as, ps, ls)), 5n+Bodies.len(as), Nat.add(Bodies.len(as), 5n),
      Equal.cong(Nat, Nat, k => 5n+k, List.length(&2, U32, Lk.Bodies.link(as, ps, ls)), Bodies.len(as), bodies.link.len(as, ps, ls)),
      K.add.comm(5n, Bodies.len(as)))
  +hfit : {Lk.Code.fit.in(ws, lim) == Some{ws} : Maybe<&2, List<&2, U32>>} =
    Boo.pick.t(Maybe<&2, List<&2, U32>>, Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)), Some{ws}, None{},
      (%Equal.sym(Nat, List.length(&2, U32, ws), Nat.add(Bodies.len(as), 5n), elen) : {Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}; hlen))
  +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
  (ws,
    (%Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Program.code.with(regs, bs, most, lim),
       Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code(as, n), w => Lk.Code.fit.in(w, lim)),
       program.code.go.true(Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(cap)), regs, bs, n, lim, htop)) : {_ == Some{ws} : Maybe<&2, List<&2, U32>>};
     %Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Bodies.code(as, n), Some{ws}, hbc) :
       {Maybe.bind(&2, List<&2, U32>, List<&2, U32>, _, w => Lk.Code.fit.in(w, lim)) == Some{ws} : Maybe<&2, List<&2, U32>>};
     hfit))

# Status bodies and Ls/Sb agreement
# ---------------------------------

def Regs8(r0: Nat, r1: Nat, r2: Nat, r3: Nat, r4: Nat, r5: Nat, r6: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{r0}, Nt.Wd.adr{r1}, Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}]

def funs.bodies.same(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) -> {Ls.Funs.bodies(fs, r) == Sb.Funs.bodies(fs, r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}: {==}
    case Con{+f, +rest}: Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, xs => Con{Cd.Fun.body(f), xs}, Ls.Funs.bodies(rest, r), Sb.Funs.bodies(rest, r), funs.bodies.same(rest, r))

def u32.bytes.same(x: U32, +r: List<&2, Word(8n)>) -> {Ls.U32.bytes(x, r) == Sb.U32.bytes(x, r) : List<&2, Word(8n)>}:
  match x:
    case U32{_}: {==}

def words.bytes.same(ws: List<&2, U32>, +r: List<&2, Word(8n)>) -> {Ls.Words.bytes(ws, r) == Sb.Words.bytes(ws, r) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}: {==}
    case Con{U32{+w}, +rest}:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.U32.bytes(U32{w}, t),
        Ls.Words.bytes(rest, r), Sb.Words.bytes(rest, r), words.bytes.same(rest, r))

def code.bytes.hdr(+ms: List<&2, U32>, +lt: List<&2, Word(8n)>, +st: List<&2, Word(8n)>, et: {lt == st : List<&2, Word(8n)>}) ->
  {Ls.U32.bytes(1, Ls.U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Ls.Words.bytes(ms, lt))) ==
   Sb.U32.bytes(1, Sb.U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Sb.Words.bytes(ms, st))) : List<&2, Word(8n)>}:
  +n = U32.from_nat(List.length(&2, U32, ms))
  %Equal.sym(List<&2, Word(8n)>, lt, st, et) : {Ls.U32.bytes(1, Ls.U32.bytes(n, Ls.Words.bytes(ms, _))) == Sb.U32.bytes(1, Sb.U32.bytes(n, Sb.Words.bytes(ms, st))) : List<&2, Word(8n)>}
  %Equal.sym(List<&2, Word(8n)>, Ls.Words.bytes(ms, st), Sb.Words.bytes(ms, st), words.bytes.same(ms, st)) : {Ls.U32.bytes(1, Ls.U32.bytes(n, _)) == Sb.U32.bytes(1, Sb.U32.bytes(n, Sb.Words.bytes(ms, st))) : List<&2, Word(8n)>}
  Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.U32.bytes(1, t),
    Ls.U32.bytes(n, Sb.Words.bytes(ms, st)), Sb.U32.bytes(n, Sb.Words.bytes(ms, st)), u32.bytes.same(n, Sb.Words.bytes(ms, st)))

def code.bytes.box.same(+b: Lk.Box, ws: List<&2, U32>) -> {Ls.Code.bytes.box(b, ws) == Sb.Code.bytes.box(b, ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}: code.bytes.hdr(Lk.Box.words(b), Nil{}, Nil{}, {==})
    case Con{+x, +rest}:
      code.bytes.hdr(Lk.Box.words(b), Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{})), Sb.U32.bytes(x, Sb.Words.bytes(rest, Nil{})),
        (%Equal.sym(List<&2, Word(8n)>, Ls.Words.bytes(rest, Nil{}), Sb.Words.bytes(rest, Nil{}), words.bytes.same(rest, Nil{})) : {Ls.U32.bytes(x, _) == Sb.U32.bytes(x, Sb.Words.bytes(rest, Nil{})) : List<&2, Word(8n)>};
         u32.bytes.same(x, Sb.Words.bytes(rest, Nil{}))))

def Wd.is_adr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.adr{_}: True{}
    case _: False{}

def Wd.is_nil(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.nil{}: True{}
    case _: False{}

def wd.adr.of(w: Nt.Wd, h: {Wd.is_adr(w) == True{} : Bool}) -> Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>:
  Nv.wd.at(15n, w, Wd.is_adr, u => Sigma<&2, &2, Nat, r => {u == Nt.Wd.adr{r} : Nt.Wd}>, h, {==}, +a => _ => (a, {==}))

def wd.nil.of(w: Nt.Wd, h: {Wd.is_nil(w) == True{} : Bool}) -> {w == Nt.Wd.nil{} : Nt.Wd}:
  Nv.wd.at(6n, w, Wd.is_nil, u => {u == Nt.Wd.nil{} : Nt.Wd}, h, {==}, _ => {==})

def Regs.ok(xs: List<&2, Nt.Wd>) -> Bool:
  match xs:
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Nil{}}}}}}}}}:
      Bool.and(Wd.is_adr(w0), Bool.and(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2),
        Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5),
          Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))))))
    case _: False{}

def con.eq(-A: Data, +x1: A, +x2: A, +t1: List<&2, A>, +t2: List<&2, A>,
  ex: {x1 == x2 : A}, et: {t1 == t2 : List<&2, A>}) -> {Con{x1, t1} == Con{x2, t2} : List<&2, A>}:
  %Equal.sym(A, x1, x2, ex) : {Con{_, t1} == Con{x2, t2} : List<&2, A>}
  Equal.cong(List<&2, A>, List<&2, A>, t => Con{x2, t}, t1, t2, et)

# Linear bounds for Status.bodies.of
# ----------------------------------

def Body.fn(b: Cd.Body) -> Nt.Fn:
  match b:
    case Cd.Body{f, _, _, _}: f

def Body.ws(b: Cd.Body) -> List<&2, Cd.Word32>:
  match b:
    case Cd.Body{_, _, _, ws}: ws

def Fun.fn(f: Nt.Fun) -> Nt.Fn:
  match f:
    case Nt.Fun{g, _, _}: g

def out.body.fn(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Body.fn(Cd.Out.body(o, f, k)) == f : Nt.Fn}:
  match o:
    case Cd.Out{_, _, _}: {==}

def fun.body.fn(f: Nt.Fun) -> {Body.fn(Cd.Fun.body(f)) == Fun.fn(f) : Nt.Fn}:
  match f:
    case Nt.Fun{+g, +n, +c}: out.body.fn(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n)

def funs.bodies.app(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) ->
  {Ls.Funs.bodies(fs, r) == List.append(&2, Cd.Body, Ls.Funs.bodies(fs, Nil{}), r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}: {==}
    case Con{+f, +rest}: Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, xs => Con{Cd.Fun.body(f), xs}, Ls.Funs.bodies(rest, r), List.append(&2, Cd.Body, Ls.Funs.bodies(rest, Nil{}), r), funs.bodies.app(rest, r))

def Status.start(none: Bool) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}

# 1. Local-frame top bound (<= 328 <= 65536)

def bodies.top.mono(bs: List<&2, Cd.Body>, +m1: Nat, +m2: Nat, hm: {Nat.is_le(m1, m2) == True{} : Bool}) ->
  {Nat.is_le(Lk.Bodies.top(bs, m1), Lk.Bodies.top(bs, m2)) == True{} : Bool}:
  match bs:
    case Nil{}: hm
    case Con{Cd.Body{_, +t, _, _}, +rest}: bodies.top.mono(rest, Nat.max(t, m1), Nat.max(t, m2), As.max.two(t, m1, t, m2, K.le.refl(t), hm))

def bodies.top.bound(bs: List<&2, Cd.Body>, +m: Nat, +k: Nat,
  +hb: {Nat.is_le(Lk.Bodies.top(bs, 0n), k) == True{} : Bool},
  +hm: {Nat.is_le(m, k) == True{} : Bool}) ->
  {Nat.is_le(Lk.Bodies.top(bs, m), k) == True{} : Bool}:
  match bs hb:
    case Nil{} _: hm
    case Con{Cd.Body{_, +t, _, _}, +rest} +hb0:
      +ht = K.le.trans(t, Nat.max(t, 0n), k, As.max.l(t, 0n),
        K.le.trans(Nat.max(t, 0n), Lk.Bodies.top(rest, Nat.max(t, 0n)), k, Po.bodies.top.ge(rest, Nat.max(t, 0n)), hb0))
      +hr = K.le.trans(Lk.Bodies.top(rest, 0n), Lk.Bodies.top(rest, Nat.max(t, 0n)), k,
        bodies.top.mono(rest, 0n, Nat.max(t, 0n), K.le.of_zero(Nat.max(t, 0n))), hb0)
      bodies.top.bound(rest, Nat.max(t, m), k, hr, As.max.le(t, m, k, ht, hm))

def bodies.top.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +m: Nat) ->
  {Lk.Bodies.top(List.append(&2, Cd.Body, xs, ys), m) == Lk.Bodies.top(ys, Lk.Bodies.top(xs, m)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{Cd.Body{_, +t, _, _}, +rest}: bodies.top.app(rest, ys, Nat.max(t, m))

def start.top.le(none: Bool) -> {Nat.is_le(Lk.Bodies.top([Cd.Fun.body(Status.start(none))], 0n), 328n) == True{} : Bool}:
  match none:
    case True{}: {==}
    case False{}: {==}

def status.top.le(+rs: List<&2, Nt.Fun>, +none: Bool,
  hr_top: {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n) == True{} : Bool}) ->
  {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]), 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(Sb.Locals.few(), 16777216), Sb.Locals.few(), 16777215))) == True{} : Bool}:
  +bs_rt = Ls.Funs.bodies(rs, Nil{})
  +bs_st : List<&2, Cd.Body> = [Cd.Fun.body(Status.start(none))]
  +hle328 : {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, bs_st), 8n), 328n) == True{} : Bool} =
    (%Equal.sym(List<&2, Cd.Body>, Ls.Funs.bodies(rs, bs_st), List.append(&2, Cd.Body, bs_rt, bs_st), funs.bodies.app(rs, bs_st)) : {Nat.is_le(Lk.Bodies.top(_, 8n), 328n) == True{} : Bool};
     %Equal.sym(Nat, Lk.Bodies.top(List.append(&2, Cd.Body, bs_rt, bs_st), 8n), Lk.Bodies.top(bs_st, Lk.Bodies.top(bs_rt, 8n)), bodies.top.app(bs_rt, bs_st, 8n)) : {Nat.is_le(_, 328n) == True{} : Bool};
     bodies.top.bound(bs_st, Lk.Bodies.top(bs_rt, 8n), 328n, start.top.le(none), bodies.top.bound(bs_rt, 8n, 328n, hr_top, {==})))
  K.le.trans(Lk.Bodies.top(Ls.Funs.bodies(rs, bs_st), 8n), 328n, U32.to_nat(Sb.Locals.few()),
    hle328, nat.le.u32(328n, Sb.Locals.few(), {==}, {==}))

# 2. Code-length bound (<= 51025 <= 65536 <= Code.limit)

def bodies.len.rln(bs: List<&2, Cd.Body>) -> {Bodies.len(bs) == Rln.Bodies.len(bs) : Nat}:
  match bs:
    case Nil{}: {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}: Equal.cong(Nat, Nat, n => Nat.add(List.length(&2, Cd.Word32, ws), n), Bodies.len(rest), Rln.Bodies.len(rest), bodies.len.rln(rest))

def bodies.len.con(b: Cd.Body, +rest: List<&2, Cd.Body>) -> {Bodies.len(Con{b, rest}) == Nat.add(Rln.Body.len(b), Bodies.len(rest)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}: {==}

def bodies.len.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>) ->
  {Bodies.len(List.append(&2, Cd.Body, xs, ys)) == Nat.add(Bodies.len(xs), Bodies.len(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      %Equal.sym(Nat, Bodies.len(List.append(&2, Cd.Body, rest, ys)), Nat.add(Bodies.len(rest), Bodies.len(ys)), bodies.len.app(rest, ys)) :
        {Nat.add(List.length(&2, Cd.Word32, ws), _) == Nat.add(Nat.add(List.length(&2, Cd.Word32, ws), Bodies.len(rest)), Bodies.len(ys)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(List.length(&2, Cd.Word32, ws), Bodies.len(rest)), Bodies.len(ys)),
        Nat.add(List.length(&2, Cd.Word32, ws), Nat.add(Bodies.len(rest), Bodies.len(ys))),
        K.add.assoc(List.length(&2, Cd.Word32, ws), Bodies.len(rest), Bodies.len(ys)))

def Boot.rest(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat) -> Cd.Out:
  Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
    Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
      Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
        Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))

def boot.len.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +m: U32, +n: U32) ->
  {Nat.is_le(Rln.Body.len(Cd.Out.body(Bool.pick(Cd.Out, b, Lk.Pages.ask(0, m, n, Boot.rest(r0, r1, r2, r3, r4, r5, r6)), Boot.rest(r0, r1, r2, r3, r4, r5, r6)), Lk.Fn.boot(), 0n)), 500n) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nat, Rln.Body.len(Cd.Out.body(Lk.Pages.ask(0, m, n, Boot.rest(r0, r1, r2, r3, r4, r5, r6)), Lk.Fn.boot(), 0n)),
        1n+Rln.Out.w(Lk.Pages.ask(0, m, n, Boot.rest(r0, r1, r2, r3, r4, r5, r6))),
        Rln.out.body.len(Lk.Pages.ask(0, m, n, Boot.rest(r0, r1, r2, r3, r4, r5, r6)), Lk.Fn.boot(), 0n)) : {Nat.is_le(_, 500n) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Nat, Rln.Body.len(Cd.Out.body(Boot.rest(r0, r1, r2, r3, r4, r5, r6), Lk.Fn.boot(), 0n)),
        1n+Rln.Out.w(Boot.rest(r0, r1, r2, r3, r4, r5, r6)),
        Rln.out.body.len(Boot.rest(r0, r1, r2, r3, r4, r5, r6), Lk.Fn.boot(), 0n)) : {Nat.is_le(_, 500n) == True{} : Bool}
      {==}

def turn.len.le() -> {Nat.is_le(Rln.Body.len(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)), 500n) == True{} : Bool}:
  %Equal.sym(Nat, Rln.Body.len(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)), 1n+Rln.Out.w(Lk.Turn.out()),
    Rln.out.body.len(Lk.Turn.out(), Lk.Fn.turn(), 0n)) : {Nat.is_le(_, 500n) == True{} : Bool}
  {==}

def start.len.le(none: Bool) -> {Nat.is_le(Bodies.len([Cd.Fun.body(Status.start(none))]), 20n) == True{} : Bool}:
  match none:
    case True{}: {==}
    case False{}: {==}

def status.len.le(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +none: Bool,
  hboot: {Nat.is_le(Rln.Body.len(b_boot), 500n) == True{} : Bool},
  hturn: {Nat.is_le(Rln.Body.len(b_turn), 500n) == True{} : Bool},
  hr_len: {Nat.is_le(Rln.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Bodies.len(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))])}}), 5n), U32.to_nat(Lk.Code.limit())) == True{} : Bool}:
  +bs_rt = Ls.Funs.bodies(rs, Nil{})
  +bs_st : List<&2, Cd.Body> = [Cd.Fun.body(Status.start(none))]
  +bs = Ls.Funs.bodies(rs, bs_st)
  +hrt : {Nat.is_le(Bodies.len(bs_rt), 50000n) == True{} : Bool} =
    (%Equal.sym(Nat, Bodies.len(bs_rt), Rln.Bodies.len(bs_rt), bodies.len.rln(bs_rt)) : {Nat.is_le(_, 50000n) == True{} : Bool}; hr_len)
  +hcap : {Nat.is_le(51025n, U32.to_nat(Lk.Code.limit())) == True{} : Bool} =
    K.le.trans(51025n, U32.to_nat(65536), U32.to_nat(Lk.Code.limit()),
      (%Equal.sym(Nat, U32.to_nat(65536), 65536n, K.most.number()) : {Nat.is_le(51025n, _) == True{} : Bool}; {==}),
      Q.le.nat(65536, Lk.Code.limit(), {==}))
  %Equal.sym(Nat, Bodies.len(Con{b_boot, Con{b_turn, bs}}), Nat.add(Rln.Body.len(b_boot), Bodies.len(Con{b_turn, bs})), bodies.len.con(b_boot, Con{b_turn, bs})) :
    {Nat.is_le(Nat.add(_, 5n), U32.to_nat(Lk.Code.limit())) == True{} : Bool}
  %Equal.sym(Nat, Bodies.len(Con{b_turn, bs}), Nat.add(Rln.Body.len(b_turn), Bodies.len(bs)), bodies.len.con(b_turn, bs)) :
    {Nat.is_le(Nat.add(Nat.add(Rln.Body.len(b_boot), _), 5n), U32.to_nat(Lk.Code.limit())) == True{} : Bool}
  %Equal.sym(List<&2, Cd.Body>, bs, List.append(&2, Cd.Body, bs_rt, bs_st), funs.bodies.app(rs, bs_st)) :
    {Nat.is_le(Nat.add(Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), Bodies.len(_))), 5n), U32.to_nat(Lk.Code.limit())) == True{} : Bool}
  %Equal.sym(Nat, Bodies.len(List.append(&2, Cd.Body, bs_rt, bs_st)), Nat.add(Bodies.len(bs_rt), Bodies.len(bs_st)), bodies.len.app(bs_rt, bs_st)) :
    {Nat.is_le(Nat.add(Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), _)), 5n), U32.to_nat(Lk.Code.limit())) == True{} : Bool}
  K.le.trans(Nat.add(Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), Nat.add(Bodies.len(bs_rt), Bodies.len(bs_st)))), 5n), 51025n, U32.to_nat(Lk.Code.limit()),
    As.le.sum(Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), Nat.add(Bodies.len(bs_rt), Bodies.len(bs_st)))), 51020n, 5n, 5n,
      As.le.sum(Rln.Body.len(b_boot), 500n, Nat.add(Rln.Body.len(b_turn), Nat.add(Bodies.len(bs_rt), Bodies.len(bs_st))), 50520n, hboot,
        As.le.sum(Rln.Body.len(b_turn), 500n, Nat.add(Bodies.len(bs_rt), Bodies.len(bs_st)), 50020n, hturn,
          As.le.sum(Bodies.len(bs_rt), 50000n, Bodies.len(bs_st), 20n, hrt, start.len.le(none)))), {==}), hcap)

# 3. Label-count bound (<= 2000 < 2^23)

def Ops.names(os: Lc.Ops()) -> Lc.Names():
  match os:
    case Nil{}: Nil{}
    case Con{Lc.Op.more{k}, rest}: Con{k, Ops.names(rest)}
    case Con{Lc.Op.less{_}, rest}: Ops.names(rest)

def ops.in.more(os: Lc.Ops(), +x: List<&2, Word(8n)>, +xs: Lc.Names(), h: Nu.Ops.in(os, xs)) -> Nu.Ops.in(os, Con{x, xs}):
  match os h:
    case Nil{} _: Unit{}
    case Con{Lc.Op.more{+k}, +rest} Tuple{hk, hr}: (Boo.or.r(Sd.Name.is_eq(x, k), Nu.Name.has(xs, k), hk), ops.in.more(rest, x, xs, hr))
    case Con{Lc.Op.less{_}, +rest} hr: ops.in.more(rest, x, xs, hr)

def ops.in.self(os: Lc.Ops()) -> Nu.Ops.in(os, Ops.names(os)):
  match os:
    case Nil{}: Unit{}
    case Con{Lc.Op.more{+k}, +rest}:
      ((%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.or(_, Nu.Name.has(Ops.names(rest), k)) == True{} : Bool}; {==}),
       ops.in.more(rest, k, Ops.names(rest), ops.in.self(rest)))
    case Con{Lc.Op.less{_}, +rest}: ops.in.self(rest)

def words.ops.len(ws: List<&2, Cd.Word32>, +r: Lc.Ops()) ->
  {Ll.Len(Ops.names(Nu.Words.ops(ws, r))) == Nat.add(Rl.Ws.labs(ws), Ll.Len(Ops.names(r))) : Nat}:
  match ws:
    case Nil{}: {==}
    case Con{Cd.Word32.label{+k}, +rest}:
      Equal.trans(Nat, Ll.Len(Ops.names(Nu.Words.ops(rest, Con{Lc.Op.more{k}, r}))), Nat.add(Rl.Ws.labs(rest), 1n+Ll.Len(Ops.names(r))), 1n+Nat.add(Rl.Ws.labs(rest), Ll.Len(Ops.names(r))),
        words.ops.len(rest, Con{Lc.Op.more{k}, r}), K.add.succ(Rl.Ws.labs(rest), Ll.Len(Ops.names(r))))
    case Con{Cd.Word32.high{+k, _}, +rest}:
      Equal.trans(Nat, Ll.Len(Ops.names(Nu.Words.ops(rest, Con{Lc.Op.more{k}, r}))), Nat.add(Rl.Ws.labs(rest), 1n+Ll.Len(Ops.names(r))), 1n+Nat.add(Rl.Ws.labs(rest), Ll.Len(Ops.names(r))),
        words.ops.len(rest, Con{Lc.Op.more{k}, r}), K.add.succ(Rl.Ws.labs(rest), Ll.Len(Ops.names(r))))
    case Con{Cd.Word32.k{_}, +rest}: words.ops.len(rest, r)
    case Con{Cd.Word32.fn{_}, +rest}: words.ops.len(rest, r)

def bodies.ops.len(bs: List<&2, Cd.Body>, +r: Lc.Ops()) ->
  {Ll.Len(Ops.names(Nu.Bodies.ops(bs, r))) == Nat.add(Rl.Bodies.labs(bs), Ll.Len(Ops.names(r))) : Nat}:
  match bs:
    case Nil{}: {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      %Equal.sym(Nat, Ll.Len(Ops.names(Nu.Bodies.ops(rest, Nu.Words.ops(ws, r)))), Nat.add(Rl.Bodies.labs(rest), Ll.Len(Ops.names(Nu.Words.ops(ws, r)))), bodies.ops.len(rest, Nu.Words.ops(ws, r))) :
        {_ == Nat.add(Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest)), Ll.Len(Ops.names(r))) : Nat}
      %Equal.sym(Nat, Ll.Len(Ops.names(Nu.Words.ops(ws, r))), Nat.add(Rl.Ws.labs(ws), Ll.Len(Ops.names(r))), words.ops.len(ws, r)) :
        {Nat.add(Rl.Bodies.labs(rest), _) == Nat.add(Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest)), Ll.Len(Ops.names(r))) : Nat}
      Li.lineq([Rl.Bodies.labs(rest), Rl.Ws.labs(ws), Ll.Len(Ops.names(r))],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
        Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}, {==})

def bodies.others.le(+bs: List<&2, Cd.Body>) ->
  {Nat.is_le(Ll.Len(Lb.Labels.others(Lk.Labels.of(bs, Lb.Labels.none()))), Rl.Bodies.labs(bs)) == True{} : Bool}:
  +os = Nu.Bodies.ops(bs, Nil{})
  +elen = Equal.trans(Nat, Ll.Len(Ops.names(os)), Nat.add(Rl.Bodies.labs(bs), 0n), Rl.Bodies.labs(bs), bodies.ops.len(bs, Nil{}), K.add.zero(Rl.Bodies.labs(bs)))
  %Equal.sym(Lb.Labels, Lk.Labels.of(bs, Lb.Labels.none()), Lc.Run(os), Nu.labels.of.run(bs, Nil{})) : {Nat.is_le(Ll.Len(Lb.Labels.others(_)), Rl.Bodies.labs(bs)) == True{} : Bool}
  %elen : {Nat.is_le(Ll.Len(Lb.Labels.others(Lc.Run(os))), _) == True{} : Bool}
  Nu.others.le.names(os, Ops.names(os), ops.in.self(os))

def bodies.labs.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>) ->
  {Rl.Bodies.labs(List.append(&2, Cd.Body, xs, ys)) == Nat.add(Rl.Bodies.labs(xs), Rl.Bodies.labs(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      %Equal.sym(Nat, Rl.Bodies.labs(List.append(&2, Cd.Body, rest, ys)), Nat.add(Rl.Bodies.labs(rest), Rl.Bodies.labs(ys)), bodies.labs.app(rest, ys)) :
        {Nat.add(Rl.Ws.labs(ws), _) == Nat.add(Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest)), Rl.Bodies.labs(ys)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest)), Rl.Bodies.labs(ys)),
        Nat.add(Rl.Ws.labs(ws), Nat.add(Rl.Bodies.labs(rest), Rl.Bodies.labs(ys))),
        K.add.assoc(Rl.Ws.labs(ws), Rl.Bodies.labs(rest), Rl.Bodies.labs(ys)))

def boot.labs.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +m: U32, +n: U32) ->
  {Rl.Body.labs(Cd.Out.body(Bool.pick(Cd.Out, b, Lk.Pages.ask(0, m, n, Boot.rest(r0, r1, r2, r3, r4, r5, r6)), Boot.rest(r0, r1, r2, r3, r4, r5, r6)), Lk.Fn.boot(), 0n)) == 0n : Nat}:
  match b:
    case True{}: Rl.out.body.labs(Lk.Pages.ask(0, m, n, Boot.rest(r0, r1, r2, r3, r4, r5, r6)), Lk.Fn.boot(), 0n)
    case False{}: Rl.out.body.labs(Boot.rest(r0, r1, r2, r3, r4, r5, r6), Lk.Fn.boot(), 0n)

def boot.labs.eq(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +n: U32) ->
  {Rl.Body.labs(Cd.Out.body(Lk.Boot.out.of(Regs8(r0, r1, r2, r3, r4, r5, r6), n), Lk.Fn.boot(), 0n)) == 0n : Nat}:
  boot.labs.if(U32.is_lt(1, n), r0, r1, r2, r3, r4, r5, r6, U32.sub(n, 1), n)

def turn.labs.eq() -> {Rl.Body.labs(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)) == 0n : Nat}:
  Rl.out.body.labs(Lk.Turn.out(), Lk.Fn.turn(), 0n)

def start.labs.eq(none: Bool) -> {Rl.Bodies.labs([Cd.Fun.body(Status.start(none))]) == 0n : Nat}:
  match none:
    case True{}: {==}
    case False{}: {==}

def status.lab.go(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +none: Bool,
  hboot: {Rl.Body.labs(b_boot) == 0n : Nat},
  hturn: {Rl.Body.labs(b_turn) == 0n : Nat},
  hr_lab: {Nat.is_le(Rl.Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool}) ->
  {Lk.Labels.fit(Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))])}}, Lb.Labels.none())) == True{} : Bool}:
  +bs_rt = Ls.Funs.bodies(rs, Nil{})
  +bs_st : List<&2, Cd.Body> = [Cd.Fun.body(Status.start(none))]
  +bs = Ls.Funs.bodies(rs, bs_st)
  +all : List<&2, Cd.Body> = Con{b_boot, Con{b_turn, bs}}
  +eall : {Rl.Bodies.labs(all) == Rl.Bodies.labs(bs_rt) : Nat} =
    (%Equal.sym(Nat, Rl.Bodies.labs(all), Nat.add(Rl.Body.labs(b_boot), Rl.Bodies.labs(Con{b_turn, bs})), Rl.bodies.labs.con(b_boot, Con{b_turn, bs})) : {_ == Rl.Bodies.labs(bs_rt) : Nat};
     %Equal.sym(Nat, Rl.Body.labs(b_boot), 0n, hboot) : {Nat.add(_, Rl.Bodies.labs(Con{b_turn, bs})) == Rl.Bodies.labs(bs_rt) : Nat};
     %Equal.sym(Nat, Rl.Bodies.labs(Con{b_turn, bs}), Nat.add(Rl.Body.labs(b_turn), Rl.Bodies.labs(bs)), Rl.bodies.labs.con(b_turn, bs)) : {_ == Rl.Bodies.labs(bs_rt) : Nat};
     %Equal.sym(Nat, Rl.Body.labs(b_turn), 0n, hturn) : {Nat.add(_, Rl.Bodies.labs(bs)) == Rl.Bodies.labs(bs_rt) : Nat};
     %Equal.sym(List<&2, Cd.Body>, bs, List.append(&2, Cd.Body, bs_rt, bs_st), funs.bodies.app(rs, bs_st)) : {Rl.Bodies.labs(_) == Rl.Bodies.labs(bs_rt) : Nat};
     %Equal.sym(Nat, Rl.Bodies.labs(List.append(&2, Cd.Body, bs_rt, bs_st)), Nat.add(Rl.Bodies.labs(bs_rt), Rl.Bodies.labs(bs_st)), bodies.labs.app(bs_rt, bs_st)) : {_ == Rl.Bodies.labs(bs_rt) : Nat};
     %Equal.sym(Nat, Rl.Bodies.labs(bs_st), 0n, start.labs.eq(none)) : {Nat.add(Rl.Bodies.labs(bs_rt), _) == Rl.Bodies.labs(bs_rt) : Nat};
     K.add.zero(Rl.Bodies.labs(bs_rt)))
  +hle = K.le.trans(Ll.Len(Lb.Labels.others(Lk.Labels.of(all, Lb.Labels.none()))), Rl.Bodies.labs(all), 2000n,
    bodies.others.le(all), (%Equal.sym(Nat, Rl.Bodies.labs(all), Rl.Bodies.labs(bs_rt), eall) : {Nat.is_le(_, 2000n) == True{} : Bool}; hr_lab))
  Nu.labels.fit.of(Lk.Labels.of(all, Lb.Labels.none()),
    N.fits.le(23n, Ll.Len(Lb.Labels.others(Lk.Labels.of(all, Lb.Labels.none()))), U32.to_nat(2000), hle, Nu.lt23.fits(2000, {==})))

# 4. Distinct function keys (boot=4000, turn=4001, rt=0..126, start=127)

def fn.rt.num(f: Nt.Fn) -> Nat:
  match f:
    case Nt.Fn.rt{u}: u
    case _: 0n

def lt.absurd(+a: Nat, +b: Nat, hlt: {Nat.is_lt(a, b) == True{} : Bool}, e: {a == b : Nat}) -> Empty:
  +hle : {Nat.is_le(1n+b, b) == True{} : Bool} = (%e : {Nat.is_le(1n+_, b) == True{} : Bool}; K.lt.le(a, b, hlt))
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_le(1n+b, b), False{}, Equal.sym(Bool, Nat.is_le(1n+b, b), True{}, hle), Ta.succ.not(b)))

def rt.key.ne(+u1: Nat, +u2: Nat, +h1: {N.fits(24n, u1) == True{} : Bool}, +h2: {N.fits(24n, u2) == True{} : Bool},
  hne: {u1 == u2 : Nat} -> Empty) ->
  {Sd.Name.is_eq(Lk.Fn.key(Nt.Fn.rt{u1}), Lk.Fn.key(Nt.Fn.rt{u2})) == False{} : Bool}:
  Nu.fn.key.ne(Nt.Fn.rt{u1}, Nt.Fn.rt{u2}, h1, h2, e => hne(Equal.cong(Nt.Fn, Nat, fn.rt.num, Nt.Fn.rt{u1}, Nt.Fn.rt{u2}, e)))

def fun.rt.head(f: Nt.Fun, +rest: List<&2, Nt.Fun>, +u: Nat,
  h: {Nt.Fun.are_of(Con{f, rest}, Nt.Home.rt{}, u) == True{} : Bool}, -G: Type,
  k: @+ef: {Fun.fn(f) == Nt.Fn.rt{u} : Nt.Fn} -> @+hr: {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u) == True{} : Bool} -> G) -> G:
  match f h:
    case Nt.Fun{Nt.Fn.def{_, _, _}, _, _} +h0:
      K.ff(G, K.and.l(False{}, Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u), h0))
    case Nt.Fun{Nt.Fn.rt{+i}, _, _} +h0:
      k(Equal.cong(Nat, Nt.Fn, v => Nt.Fn.rt{v}, i, u, K.eq.nat(i, u, K.and.l(Nat.is_eq(i, u), Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u), h0))),
        K.and.r(Nat.is_eq(i, u), Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u), h0))

def body.key_absent.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +k: List<&2, Word(8n)>, +f0: Nt.Fn,
  ef: {Body.fn(b) == f0 : Nt.Fn}, hne: {Sd.Name.is_eq(k, Lk.Fn.key(f0)) == False{} : Bool}, hrest: Nu.KeyAbsent(rest, k)) -> Nu.KeyAbsent(Con{b, rest}, k):
  match b ef:
    case Cd.Body{+f, _, _, _} ef0: ((%Equal.sym(Nt.Fn, f, f0, ef0) : {Sd.Name.is_eq(k, Lk.Fn.key(_)) == False{} : Bool}; hne), hrest)

def body.distinct.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +f0: Nt.Fn,
  ef: {Body.fn(b) == f0 : Nt.Fn}, habs: Nu.KeyAbsent(rest, Lk.Fn.key(f0)), hrest: Nu.DistinctKeys(rest)) -> Nu.DistinctKeys(Con{b, rest}):
  match b ef:
    case Cd.Body{+f, _, _, _} ef0: ((%Equal.sym(Nt.Fn, f, f0, ef0) : Nu.KeyAbsent(rest, Lk.Fn.key(_)); habs), hrest)

def body.distinct.one(b: Cd.Body) -> Nu.DistinctKeys([b]):
  match b:
    case Cd.Body{_, _, _, _}: (Unit{}, Unit{})

def side.ne(+u: Nat, +u0: Nat, +v: Nat, s: Either<&2, &2, {Nat.is_lt(u, u0) == True{} : Bool}, {Nat.is_lt(127n, u) == True{} : Bool}>,
  +hlo: {Nat.is_le(u0, v) == True{} : Bool}, +hhi: {Nat.is_le(v, 127n) == True{} : Bool}, e: {u == v : Nat}) -> Empty:
  match s:
    case Inl{hlt}: lt.absurd(u, v, K.le.lt(u, v, K.le.trans(1n+u, u0, v, K.lt.le(u, u0, hlt), hlo)), e)
    case Inr{hgt}: lt.absurd(v, u, K.le.lt(v, u, K.le.trans(1n+v, 128n, u, hhi, K.lt.le(127n, u, hgt))), Equal.sym(Nat, u, v, e))

def side.step(+u: Nat, +u0: Nat, s: Either<&2, &2, {Nat.is_lt(u, u0) == True{} : Bool}, {Nat.is_lt(127n, u) == True{} : Bool}>) ->
  Either<&2, &2, {Nat.is_lt(u, 1n+u0) == True{} : Bool}, {Nat.is_lt(127n, u) == True{} : Bool}>:
  match s:
    case Inl{hlt}: Inl{K.le.lt(u, 1n+u0, K.le.succ(1n+u, u0, K.lt.le(u, u0, hlt)))}
    case Inr{hgt}: Inr{hgt}

def funs.absent(fs: List<&2, Nt.Fun>, +u0: Nat, +u: Nat, +b_st: Cd.Body,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.rt{}, u0) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), 127n) == True{} : Bool},
  +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn},
  +hfit_u: {N.fits(24n, u) == True{} : Bool},
  +hside: Either<&2, &2, {Nat.is_lt(u, u0) == True{} : Bool}, {Nat.is_lt(127n, u) == True{} : Bool}>) ->
  Nu.KeyAbsent(Ls.Funs.bodies(fs, [b_st]), Lk.Fn.key(Nt.Fn.rt{u})):
  match fs hof hle:
    case Nil{} _ hl0:
      +hu0_le : {Nat.is_le(u0, 127n) == True{} : Bool} = (%K.add.zero(u0) : {Nat.is_le(_, 127n) == True{} : Bool}; hl0)
      body.key_absent.con(b_st, Nil{}, Lk.Fn.key(Nt.Fn.rt{u}), Nt.Fn.rt{127n}, est, rt.key.ne(u, 127n, hfit_u, {==}, e => side.ne(u, u0, 127n, hside, hu0_le, {==}, e)), Unit{})
    case Con{+f, +rest} +h0 +hl0:
      fun.rt.head(f, rest, u0, h0, Nu.KeyAbsent(Ls.Funs.bodies(Con{f, rest}, [b_st]), Lk.Fn.key(Nt.Fn.rt{u})), +ef => +hr =>
        +hle1 : {Nat.is_le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n) == True{} : Bool} = (%K.add.succ(u0, List.length(&2, Nt.Fun, rest)) : {Nat.is_le(_, 127n) == True{} : Bool}; hl0)
        +hu0_le = K.le.trans(u0, Nat.add(u0, 1n+List.length(&2, Nt.Fun, rest)), 127n, K.le.add(u0, 1n+List.length(&2, Nt.Fun, rest)), hl0)
        body.key_absent.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, [b_st]), Lk.Fn.key(Nt.Fn.rt{u}), Nt.Fn.rt{u0},
          Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), ef),
          rt.key.ne(u, u0, hfit_u, N.fits.le(24n, u0, 127n, hu0_le, {==}), e => side.ne(u, u0, u0, hside, K.le.refl(u0), hu0_le, e)),
          funs.absent(rest, 1n+u0, u, b_st, hr, hle1, est, hfit_u, side.step(u, u0, hside))))

def funs.distinct.go(fs: List<&2, Nt.Fun>, +u0: Nat, +b_st: Cd.Body,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.rt{}, u0) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), 127n) == True{} : Bool},
  +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn}) ->
  Nu.DistinctKeys(Ls.Funs.bodies(fs, [b_st])):
  match fs hof hle:
    case Nil{} _ _: body.distinct.one(b_st)
    case Con{+f, +rest} +h0 +hl0:
      fun.rt.head(f, rest, u0, h0, Nu.DistinctKeys(Ls.Funs.bodies(Con{f, rest}, [b_st])), +ef => +hr =>
        +hle1 : {Nat.is_le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n) == True{} : Bool} = (%K.add.succ(u0, List.length(&2, Nt.Fun, rest)) : {Nat.is_le(_, 127n) == True{} : Bool}; hl0)
        +hu0_le = K.le.trans(u0, Nat.add(u0, 1n+List.length(&2, Nt.Fun, rest)), 127n, K.le.add(u0, 1n+List.length(&2, Nt.Fun, rest)), hl0)
        body.distinct.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, [b_st]), Nt.Fn.rt{u0},
          Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), ef),
          funs.absent(rest, 1n+u0, u0, b_st, hr, hle1, est, N.fits.le(24n, u0, 127n, hu0_le, {==}), Inl{K.le.lt(u0, 1n+u0, K.le.refl(1n+u0))}),
          funs.distinct.go(rest, 1n+u0, b_st, hr, hle1, est)))

def status.distinct.go(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body,
  eb: {Body.fn(b_boot) == Lk.Fn.boot() : Nt.Fn}, +et: {Body.fn(b_turn) == Lk.Fn.turn() : Nt.Fn}, +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool}, +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat}) ->
  {Lk.Places.distinct(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [b_st])}}, Nm.Trie.empty{}) == True{} : Bool}:
  +bs = Ls.Funs.bodies(rs, [b_st])
  +hle : {Nat.is_le(Nat.add(0n, List.length(&2, Nt.Fun, rs)), 127n) == True{} : Bool} = (%Equal.sym(Nat, List.length(&2, Nt.Fun, rs), 127n, hr_cnt) : {Nat.is_le(_, 127n) == True{} : Bool}; {==})
  +hab_turn = funs.absent(rs, 0n, 4001n, b_st, hr_of, hle, est, {==}, Inr{{==}})
  +hab_boot = funs.absent(rs, 0n, 4000n, b_st, hr_of, hle, est, {==}, Inr{{==}})
  Po.keys.to.places.distinct(Con{b_boot, Con{b_turn, bs}},
    body.distinct.con(b_boot, Con{b_turn, bs}, Lk.Fn.boot(), eb,
      body.key_absent.con(b_turn, bs, Lk.Fn.key(Lk.Fn.boot()), Lk.Fn.turn(), et, {==}, hab_boot),
      body.distinct.con(b_turn, bs, Lk.Fn.turn(), et, hab_turn, funs.distinct.go(rs, 0n, b_st, hr_of, hle, est))))

# 5. No missing function references (Bodies.lack == False)

def FnIn(+f: Nt.Fn, +pt: Nm.Trie<U32>) -> Data:
  {Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f), pt)) == False{} : Bool}

def places.set.keep(eq: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +v: U32, +t: Nm.Trie<U32>,
  heq: {Sd.Name.is_eq(k, j) == eq : Bool}, h: {Maybe.is_none(&2, U32, Nm.Trie.get(U32, k, t)) == False{} : Bool}) ->
  {Maybe.is_none(&2, U32, Nm.Trie.get(U32, k, Nm.Trie.set(U32, j, Some{v}, t))) == False{} : Bool}:
  match eq heq:
    case True{} e:
      %Np.name.eq(k, j, e) : {Maybe.is_none(&2, U32, Nm.Trie.get(U32, k, Nm.Trie.set(U32, _, Some{v}, t))) == False{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, Nm.Trie.set(U32, k, Some{v}, t)), Some{v}, Np.get.same(U32, k, Some{v}, t)) : {Maybe.is_none(&2, U32, _) == False{} : Bool}
      {==}
    case False{} e:
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, Nm.Trie.set(U32, j, Some{v}, t)), Nm.Trie.get(U32, k, t), Np.get.other(U32, k, j, Some{v}, t, e)) : {Maybe.is_none(&2, U32, _) == False{} : Bool}
      h

def places.mono(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +f: Nt.Fn, h: FnIn(f, t)) -> FnIn(f, Pt.Places.of(bs, at, t)):
  match bs:
    case Nil{}: h
    case Con{Cd.Body{+g, _, +n, _}, +rest}:
      places.mono(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(g), Some{at}, t), f,
        places.set.keep(Sd.Name.is_eq(Lk.Fn.key(f), Lk.Fn.key(g)), Lk.Fn.key(f), Lk.Fn.key(g), at, t, {==}, h))

def places.here(b: Cd.Body, +rest: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +f0: Nt.Fn, ef: {Body.fn(b) == f0 : Nt.Fn}) -> FnIn(f0, Pt.Places.of(Con{b, rest}, at, t)):
  match b ef:
    case Cd.Body{+g, _, +n, _} ef0:
      places.mono(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(g), Some{at}, t), f0,
        (%Equal.sym(Nt.Fn, g, f0, ef0) : {Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f0), Nm.Trie.set(U32, Lk.Fn.key(_), Some{at}, t))) == False{} : Bool};
         %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Lk.Fn.key(f0), Nm.Trie.set(U32, Lk.Fn.key(f0), Some{at}, t)), Some{at}, Np.get.same(U32, Lk.Fn.key(f0), Some{at}, t)) : {Maybe.is_none(&2, U32, _) == False{} : Bool}; {==}))

def places.body.lift(b: Cd.Body, +rest: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +f: Nt.Fn,
  h: @+a: U32 -> @+t0: Nm.Trie<U32> -> FnIn(f, Pt.Places.of(rest, a, t0))) -> FnIn(f, Pt.Places.of(Con{b, rest}, at, t)):
  match b:
    case Cd.Body{+g, _, +n, _}: h(U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(g), Some{at}, t))

def places.funs.lift(fs: List<&2, Nt.Fun>, +rest: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +f: Nt.Fn,
  h: @+a: U32 -> @+t0: Nm.Trie<U32> -> FnIn(f, Pt.Places.of(rest, a, t0))) -> FnIn(f, Pt.Places.of(Ls.Funs.bodies(fs, rest), at, t)):
  match fs:
    case Nil{}: h(at, t)
    case Con{+g, +gs}: places.body.lift(Cd.Fun.body(g), Ls.Funs.bodies(gs, rest), at, t, f, +a => +t0 => places.funs.lift(gs, rest, a, t0, f, h))

def le.ne.succ(a: Nat, b: Nat, hle: {Nat.is_le(a, b) == True{} : Bool}, hne: {Nat.is_eq(b, a) == False{} : Bool}) -> {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b hle hne:
    case 0n 0n _ e: K.ft({Nat.is_le(1n, 0n) == True{} : Bool}, e)
    case 0n 1n+(+q) _ _: K.le.of_zero(q)
    case 1n++p 0n e _: K.ff({Nat.is_le(2n+p, 0n) == True{} : Bool}, e)
    case 1n+p 1n+q h0 e0: le.ne.succ(p, q, h0, e0)

def funs.are_of.in.if(eq: Bool, +f: Nt.Fun, +rest: List<&2, Nt.Fun>, +u0: Nat, +u: Nat, +r: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>,
  heq: {Nat.is_eq(u, u0) == eq : Bool}, +heq_fn: {Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, +hge: {Nat.is_le(u0, u) == True{} : Bool},
  ih: @+a: U32 -> @+t0: Nm.Trie<U32> -> {Nat.is_le(1n+u0, u) == True{} : Bool} -> FnIn(Nt.Fn.rt{u}, Pt.Places.of(Ls.Funs.bodies(rest, r), a, t0))) ->
  FnIn(Nt.Fn.rt{u}, Pt.Places.of(Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, r)}, at, t)):
  match eq heq:
    case True{} e:
      %Equal.sym(Nat, u, u0, K.eq.nat(u, u0, e)) : FnIn(Nt.Fn.rt{_}, Pt.Places.of(Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, r)}, at, t))
      places.here(Cd.Fun.body(f), Ls.Funs.bodies(rest, r), at, t, Nt.Fn.rt{u0}, Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), heq_fn))
    case False{} e:
      +hge1 = le.ne.succ(u0, u, hge, e)
      places.body.lift(Cd.Fun.body(f), Ls.Funs.bodies(rest, r), at, t, Nt.Fn.rt{u}, +a => +t0 => ih(a, t0, hge1))

def funs.are_of.in(fs: List<&2, Nt.Fun>, +u0: Nat, +u: Nat, +r: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.rt{}, u0) == True{} : Bool}, +hge: {Nat.is_le(u0, u) == True{} : Bool},
  +hlt: {Nat.is_lt(u, Nat.add(u0, List.length(&2, Nt.Fun, fs))) == True{} : Bool}) ->
  FnIn(Nt.Fn.rt{u}, Pt.Places.of(Ls.Funs.bodies(fs, r), at, t)):
  match fs hof hlt:
    case Nil{} _ hl0:
      +hl1 : {Nat.is_lt(u, u0) == True{} : Bool} = (%K.add.zero(u0) : {Nat.is_lt(u, _) == True{} : Bool}; hl0)
      K.ft(FnIn(Nt.Fn.rt{u}, Pt.Places.of(r, at, t)),
        Equal.trans(Bool, True{}, Nat.is_le(1n+u0, u0), False{},
          Equal.sym(Bool, Nat.is_le(1n+u0, u0), True{}, K.le.trans(1n+u0, 1n+u, u0, hge, K.lt.le(u, u0, hl1))), Ta.succ.not(u0)))
    case Con{+f, +rest} +h0 hl0:
      fun.rt.head(f, rest, u0, h0, FnIn(Nt.Fn.rt{u}, Pt.Places.of(Ls.Funs.bodies(Con{f, rest}, r), at, t)), +heq_fn => +hr =>
        +hlt1 : {Nat.is_lt(u, Nat.add(1n+u0, List.length(&2, Nt.Fun, rest))) == True{} : Bool} = (%K.add.succ(u0, List.length(&2, Nt.Fun, rest)) : {Nat.is_lt(u, _) == True{} : Bool}; hl0)
        funs.are_of.in.if(Nat.is_eq(u, u0), f, rest, u0, u, r, at, t, {==}, heq_fn, hge,
          +a => +t0 => hge1 => funs.are_of.in(rest, 1n+u0, u, r, a, t0, hr, hge1, hlt1)))

def rt.in.status.if(lt127: Bool, +u: Nat, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body, +at: U32, +t: Nm.Trie<U32>,
  +elt: {Nat.is_lt(u, 127n) == lt127 : Bool}, +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool}, +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hlt128: {Nat.is_lt(u, 128n) == True{} : Bool}) ->
  FnIn(Nt.Fn.rt{u}, Pt.Places.of(Ls.Funs.bodies(rs, [b_st]), at, t)):
  match lt127 elt:
    case True{} elt0:
      funs.are_of.in(rs, 0n, u, [b_st], at, t, hr_of, K.le.of_zero(u), (%Equal.sym(Nat, List.length(&2, Nt.Fun, rs), 127n, hr_cnt) : {Nat.is_lt(u, _) == True{} : Bool}; elt0))
    case False{} elt0:
      %Equal.sym(Nat, u, 127n, Li.le.eq(u, 127n, K.lt.le(u, 128n, hlt128), Po.nat.not.lt.le(u, 127n, elt0))) : FnIn(Nt.Fn.rt{_}, Pt.Places.of(Ls.Funs.bodies(rs, [b_st]), at, t))
      places.funs.lift(rs, [b_st], at, t, Nt.Fn.rt{127n}, +a => +t0 => places.here(b_st, Nil{}, a, t0, Nt.Fn.rt{127n}, est))

def bodies.lack.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +pt: Nm.Trie<U32>,
  hb: {Pt.Words.lack(Body.ws(b), pt) == False{} : Bool}, hrest: {Pt.Bodies.lack(rest, pt) == False{} : Bool}) ->
  {Pt.Bodies.lack(Con{b, rest}, pt) == False{} : Bool}:
  match b hb:
    case Cd.Body{_, _, _, +ws} hb0: Boo.or.f.i(Pt.Words.lack(ws, pt), Pt.Bodies.lack(rest, pt), hb0, hrest)

def StatusPt(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body) -> Nm.Trie<U32>:
  Pt.Places.of(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [b_st])}}, 5, Nm.Trie.empty{})

def StatusPtOk(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body) -> Data:
  K.P2({Body.fn(b_boot) == Lk.Fn.boot() : Nt.Fn}, K.P2({Body.fn(b_turn) == Lk.Fn.turn() : Nt.Fn},
    K.P2({Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn}, K.P2({Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool}, {List.length(&2, Nt.Fun, rs) == 127n : Nat}))))

def rt.fn.in(f: Nt.Fn, +b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body,
  sp: StatusPtOk(b_boot, b_turn, rs, b_st), hrf: {Rto.RtFnAt(128n, f) == True{} : Bool}) -> FnIn(f, StatusPt(b_boot, b_turn, rs, b_st)):
  match f sp hrf:
    case Nt.Fn.def{_, _, _} _ hf: K.ff(FnIn(f, StatusPt(b_boot, b_turn, rs, b_st)), hf)
    case Nt.Fn.rt{+u} Tuple{eb, Tuple{et, Tuple{est, Tuple{hr_of, hr_cnt}}}} h0:
      +bs = Ls.Funs.bodies(rs, [b_st])
      Boo.or.case(Nat.is_lt(u, 128n), Bool.or(Nat.is_eq(u, 4000n), Nat.is_eq(u, 4001n)), FnIn(Nt.Fn.rt{u}, StatusPt(b_boot, b_turn, rs, b_st)), h0,
        hl => places.body.lift(b_boot, Con{b_turn, bs}, 5, Nm.Trie.empty{}, Nt.Fn.rt{u},
          +a1 => +t1 => places.body.lift(b_turn, bs, a1, t1, Nt.Fn.rt{u},
            +a2 => +t2 => rt.in.status.if(Nat.is_lt(u, 127n), u, rs, b_st, a2, t2, {==}, est, hr_of, hr_cnt, hl))),
        he => Boo.or.case(Nat.is_eq(u, 4000n), Nat.is_eq(u, 4001n), FnIn(Nt.Fn.rt{u}, StatusPt(b_boot, b_turn, rs, b_st)), he,
          e1 => (%Equal.sym(Nat, u, 4000n, K.eq.nat(u, 4000n, e1)) : FnIn(Nt.Fn.rt{_}, StatusPt(b_boot, b_turn, rs, b_st));
                 places.here(b_boot, Con{b_turn, bs}, 5, Nm.Trie.empty{}, Lk.Fn.boot(), eb)),
          e2 => (%Equal.sym(Nat, u, 4001n, K.eq.nat(u, 4001n, e2)) : FnIn(Nt.Fn.rt{_}, StatusPt(b_boot, b_turn, rs, b_st));
                 places.body.lift(b_boot, Con{b_turn, bs}, 5, Nm.Trie.empty{}, Lk.Fn.turn(), +a => +t0 => places.here(b_turn, bs, a, t0, Lk.Fn.turn(), et)))))

def ws.rt_ok.lack(ws: List<&2, Cd.Word32>, +b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body,
  hok: {Rto.WsRtOkAt(128n, ws) == True{} : Bool}, +sp: StatusPtOk(b_boot, b_turn, rs, b_st)) ->
  {Pt.Words.lack(ws, StatusPt(b_boot, b_turn, rs, b_st)) == False{} : Bool}:
  match ws hok:
    case Nil{} _: {==}
    case Con{Cd.Word32.fn{+f}, +rest} +h0:
      Boo.or.f.i(Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f), StatusPt(b_boot, b_turn, rs, b_st))),
        Pt.Words.lack(rest, StatusPt(b_boot, b_turn, rs, b_st)),
        rt.fn.in(f, b_boot, b_turn, rs, b_st, sp, K.and.l(Rto.RtFnAt(128n, f), Rto.WsRtOkAt(128n, rest), h0)),
        ws.rt_ok.lack(rest, b_boot, b_turn, rs, b_st, K.and.r(Rto.RtFnAt(128n, f), Rto.WsRtOkAt(128n, rest), h0), sp))
    case Con{Cd.Word32.k{_}, +rest} h0: ws.rt_ok.lack(rest, b_boot, b_turn, rs, b_st, h0, sp)
    case Con{Cd.Word32.label{_}, +rest} h0: ws.rt_ok.lack(rest, b_boot, b_turn, rs, b_st, h0, sp)
    case Con{Cd.Word32.high{_, _}, +rest} h0: ws.rt_ok.lack(rest, b_boot, b_turn, rs, b_st, h0, sp)

def body.rt_ok.lack(b: Cd.Body, +b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body,
  hok: {Rto.BodyRtOkAt(128n, b) == True{} : Bool}, +sp: StatusPtOk(b_boot, b_turn, rs, b_st)) ->
  {Pt.Words.lack(Body.ws(b), StatusPt(b_boot, b_turn, rs, b_st)) == False{} : Bool}:
  match b hok:
    case Cd.Body{_, _, _, +ws} h0: ws.rt_ok.lack(ws, b_boot, b_turn, rs, b_st, h0, sp)

def funs.rt_ok.lack(fs: List<&2, Nt.Fun>, +rest: List<&2, Cd.Body>, +b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body,
  hok: {Rto.FunsRtOkAt(128n, fs) == True{} : Bool}, hrest: {Pt.Bodies.lack(rest, StatusPt(b_boot, b_turn, rs, b_st)) == False{} : Bool},
  +sp: StatusPtOk(b_boot, b_turn, rs, b_st)) ->
  {Pt.Bodies.lack(Ls.Funs.bodies(fs, rest), StatusPt(b_boot, b_turn, rs, b_st)) == False{} : Bool}:
  match fs hok:
    case Nil{} _: hrest
    case Con{+f, +gs} +h0:
      bodies.lack.con(Cd.Fun.body(f), Ls.Funs.bodies(gs, rest), StatusPt(b_boot, b_turn, rs, b_st),
        body.rt_ok.lack(Cd.Fun.body(f), b_boot, b_turn, rs, b_st, K.and.l(Rto.BodyRtOkAt(128n, Cd.Fun.body(f)), Rto.FunsRtOkAt(128n, gs), h0), sp),
        funs.rt_ok.lack(gs, rest, b_boot, b_turn, rs, b_st, K.and.r(Rto.BodyRtOkAt(128n, Cd.Fun.body(f)), Rto.FunsRtOkAt(128n, gs), h0), hrest, sp))

def boot.rt_ok.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +nm1: U32, +n: U32) ->
  {Rto.BodyRtOkAt(128n, Cd.Out.body(Bool.pick(Cd.Out, b, Lk.Pages.ask(0, nm1, n, Boot.rest(r0, r1, r2, r3, r4, r5, r6)), Boot.rest(r0, r1, r2, r3, r4, r5, r6)), Lk.Fn.boot(), 0n)) == True{} : Bool}:
  match b:
    case True{}: Rto.out.body.rt_ok(128n, Lk.Pages.ask(0, nm1, n, Boot.rest(r0, r1, r2, r3, r4, r5, r6)), Lk.Fn.boot(), 0n, {==})
    case False{}: Rto.out.body.rt_ok(128n, Boot.rest(r0, r1, r2, r3, r4, r5, r6), Lk.Fn.boot(), 0n, {==})

def turn.rt_ok() -> {Rto.BodyRtOkAt(128n, Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)) == True{} : Bool}:
  Rto.out.body.rt_ok(128n, Lk.Turn.out(), Lk.Fn.turn(), 0n, {==})

def start.rt_ok(none: Bool) -> {Rto.BodyRtOkAt(128n, Cd.Fun.body(Status.start(none))) == True{} : Bool}:
  match none:
    case True{}: {==}
    case False{}: {==}

def status.lack.go(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +none: Bool,
  eb: {Body.fn(b_boot) == Lk.Fn.boot() : Nt.Fn}, et: {Body.fn(b_turn) == Lk.Fn.turn() : Nt.Fn},
  hboot_ok: {Rto.BodyRtOkAt(128n, b_boot) == True{} : Bool}, hturn_ok: {Rto.BodyRtOkAt(128n, b_turn) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool}, +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  hr_ok: {Rto.FunsRtOkAt(128n, rs) == True{} : Bool}) ->
  {Lk.Bodies.lack(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))])}},
    Lk.Bodies.places(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))])}})) == False{} : Bool}:
  +b_st = Cd.Fun.body(Status.start(none))
  +bs = Ls.Funs.bodies(rs, [b_st])
  +all : List<&2, Cd.Body> = Con{b_boot, Con{b_turn, bs}}
  +pt = StatusPt(b_boot, b_turn, rs, b_st)
  +sp : StatusPtOk(b_boot, b_turn, rs, b_st) = (eb, (et, (fun.body.fn(Status.start(none)), (hr_of, hr_cnt))))
  +hst = bodies.lack.con(b_st, Nil{}, pt, body.rt_ok.lack(b_st, b_boot, b_turn, rs, b_st, start.rt_ok(none), sp), {==})
  %Equal.sym(Bool, Lk.Bodies.lack(all, Lk.Bodies.places(all)), Pt.Bodies.lack(all, pt), Pt.bodies.lack.eq(all, all)) : {_ == False{} : Bool}
  bodies.lack.con(b_boot, Con{b_turn, bs}, pt, body.rt_ok.lack(b_boot, b_boot, b_turn, rs, b_st, hboot_ok, sp),
    bodies.lack.con(b_turn, bs, pt, body.rt_ok.lack(b_turn, b_boot, b_turn, rs, b_st, hturn_ok, sp),
      funs.rt_ok.lack(rs, [b_st], b_boot, b_turn, rs, b_st, hr_ok, hst, sp)))

# Assembly
# --------

def with.adr.go(+w: Nt.Wd, s: Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, -P: Type, k: @r: Nat -> {w == Nt.Wd.adr{r} : Nt.Wd} -> P) -> P:
  (r, e) = s
  k(r, e)

def with.adr(+w: Nt.Wd, h: {Wd.is_adr(w) == True{} : Bool}, -P: Type, k: @r: Nat -> {w == Nt.Wd.adr{r} : Nt.Wd} -> P) -> P:
  with.adr.go(w, wd.adr.of(w, h), P, k)

def box.regs.ok(b: Lk.Box) -> {Regs.ok(Lk.Box.regs(b)) == True{} : Bool}:
  match b:
    case Lk.Box{}: {==}

def box.lim.eq(b: Lk.Box) -> {Lk.Box.limit(b) == Lk.Code.limit() : U32}:
  match b:
    case Lk.Box{}: {==}

def program.code.in.eq(b: Lk.Box, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32) ->
  {Lk.Program.code.in(b, regs, bs, most, lim) == Lk.Program.code.with(regs, bs, most, lim) : Maybe<&2, List<&2, U32>>}:
  match b:
    case Lk.Box{}: {==}

def program.code.box.def(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32) ->
  {Lk.Program.code.box(b, bs, most) == Lk.Program.code.with(Lk.Box.regs(b), bs, most, Lk.Box.limit(b)) : Maybe<&2, List<&2, U32>>}:
  program.code.in.eq(b, Lk.Box.regs(b), bs, most, Lk.Box.limit(b))

def status.code.with_pages(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32,
  htop: {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))) == True{} : Bool},
  hlack: @+p: U32 -> {Lk.Bodies.lack(Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}},
    Lk.Bodies.places(Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}})) == False{} : Bool},
  hlab: @+p: U32 -> {Lk.Labels.fit(Lk.Labels.of(Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, Lb.Labels.none())) == True{} : Bool},
  hdis: @+p: U32 -> {Lk.Places.distinct(Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, Nm.Trie.empty{}) == True{} : Bool},
  hlen: @+p: U32 -> {Nat.is_le(Nat.add(Bodies.len(Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}), 5n), U32.to_nat(lim)) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(regs, bs, most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +p = Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))
  program.code.gen(regs, bs, most, lim, htop, hlack(p), hlab(p), hdis(p), hlen(p))

def status.code.go(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +rs: List<&2, Nt.Fun>, +none: Bool,
  hr_top: {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n) == True{} : Bool},
  +hr_len: {Nat.is_le(Rln.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n) == True{} : Bool},
  +hr_lab: {Nat.is_le(Rl.Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hr_ok: {Rto.FunsRtOkAt(128n, rs) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Regs8(r0, r1, r2, r3, r4, r5, r6), Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]), Sb.Locals.few(), Lk.Code.limit()) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +regs = Regs8(r0, r1, r2, r3, r4, r5, r6)
  +b_st = Cd.Fun.body(Status.start(none))
  +bs = Ls.Funs.bodies(rs, [b_st])
  status.code.with_pages(regs, bs, Sb.Locals.few(), Lk.Code.limit(),
    status.top.le(rs, none, hr_top),
    +p => status.lack.go(Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), rs, none,
      out.body.fn(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), out.body.fn(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      boot.rt_ok.if(U32.is_lt(1, p), r0, r1, r2, r3, r4, r5, r6, U32.sub(p, 1), p), turn.rt_ok(), hr_of, hr_cnt, hr_ok),
    +p => status.lab.go(Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), rs, none,
      boot.labs.eq(r0, r1, r2, r3, r4, r5, r6, p), turn.labs.eq(), hr_lab),
    +p => status.distinct.go(Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), rs, b_st,
      out.body.fn(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), out.body.fn(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      fun.body.fn(Status.start(none)), hr_of, hr_cnt),
    +p => status.len.le(Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), rs, none,
      boot.len.if(U32.is_lt(1, p), r0, r1, r2, r3, r4, r5, r6, U32.sub(p, 1), p), turn.len.le(), hr_len))

def regs.ok.shape(xs: List<&2, Nt.Wd>, +h: {Regs.ok(xs) == True{} : Bool}, -G: List<&2, Nt.Wd> -> Type,
  k: @+r0: Nat -> @+r1: Nat -> @+r2: Nat -> @+r3: Nat -> @+r4: Nat -> @+r5: Nat -> @+r6: Nat -> G(Regs8(r0, r1, r2, r3, r4, r5, r6))) -> G(xs):
  match xs h:
    case Nil{} e: K.ff(G(Nil{}), e)
    case Con{w0, Nil{}} e: K.ff(G([w0]), e)
    case Con{w0, Con{w1, Nil{}}} e: K.ff(G([w0, w1]), e)
    case Con{w0, Con{w1, Con{w2, Nil{}}}} e: K.ff(G([w0, w1, w2]), e)
    case Con{w0, Con{w1, Con{w2, Con{w3, Nil{}}}}} e: K.ff(G([w0, w1, w2, w3]), e)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Nil{}}}}}} e: K.ff(G([w0, w1, w2, w3, w4]), e)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Nil{}}}}}}} e: K.ff(G([w0, w1, w2, w3, w4, w5]), e)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Nil{}}}}}}}} e: K.ff(G([w0, w1, w2, w3, w4, w5, w6]), e)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Con{w8, rest}}}}}}}}} e: K.ff(G(Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Con{w8, rest}}}}}}}}}), e)
    case Con{+w0, Con{+w1, Con{+w2, Con{+w3, Con{+w4, Con{+w5, Con{+w6, Con{+w7, Nil{}}}}}}}}} +h0:
      +p1 = K.and.r(Wd.is_adr(w0), Bool.and(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))))), h0)
      +p2 = K.and.r(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))))), p1)
      +p3 = K.and.r(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))), p2)
      +p4 = K.and.r(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))), p3)
      +p5 = K.and.r(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))), p4)
      +p6 = K.and.r(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)), p5)
      with.adr(w0, K.and.l(Wd.is_adr(w0), Bool.and(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))))), h0), G([w0, w1, w2, w3, w4, w5, w6, w7]), +r0 => e0 =>
      with.adr(w1, K.and.l(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))))), p1), G([w0, w1, w2, w3, w4, w5, w6, w7]), +r1 => e1 =>
      with.adr(w2, K.and.l(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))), p2), G([w0, w1, w2, w3, w4, w5, w6, w7]), +r2 => e2 =>
      with.adr(w3, K.and.l(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))), p3), G([w0, w1, w2, w3, w4, w5, w6, w7]), +r3 => e3 =>
      with.adr(w4, K.and.l(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))), p4), G([w0, w1, w2, w3, w4, w5, w6, w7]), +r4 => e4 =>
      with.adr(w5, K.and.l(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)), p5), G([w0, w1, w2, w3, w4, w5, w6, w7]), +r5 => e5 =>
      with.adr(w6, K.and.l(Wd.is_adr(w6), Wd.is_nil(w7), p6), G([w0, w1, w2, w3, w4, w5, w6, w7]), +r6 => e6 =>
        (%Equal.sym(List<&2, Nt.Wd>, [w0, w1, w2, w3, w4, w5, w6, w7], Regs8(r0, r1, r2, r3, r4, r5, r6),
          con.eq(Nt.Wd, w0, Nt.Wd.adr{r0}, [w1, w2, w3, w4, w5, w6, w7], [Nt.Wd.adr{r1}, Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e0,
          con.eq(Nt.Wd, w1, Nt.Wd.adr{r1}, [w2, w3, w4, w5, w6, w7], [Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e1,
          con.eq(Nt.Wd, w2, Nt.Wd.adr{r2}, [w3, w4, w5, w6, w7], [Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e2,
          con.eq(Nt.Wd, w3, Nt.Wd.adr{r3}, [w4, w5, w6, w7], [Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e3,
          con.eq(Nt.Wd, w4, Nt.Wd.adr{r4}, [w5, w6, w7], [Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e4,
          con.eq(Nt.Wd, w5, Nt.Wd.adr{r5}, [w6, w7], [Nt.Wd.adr{r6}, Nt.Wd.nil{}], e5,
          con.eq(Nt.Wd, w6, Nt.Wd.adr{r6}, [w7], [Nt.Wd.nil{}], e6,
          con.eq(Nt.Wd, w7, Nt.Wd.nil{}, Nil{}, Nil{}, wd.nil.of(w7, K.and.r(Wd.is_adr(w6), Wd.is_nil(w7), p6)), {==}))))))))) : G(_);
         k(r0, r1, r2, r3, r4, r5, r6)))))))))

def status.bytes.done(+b: Lk.Box, +rs: List<&2, Nt.Fun>, +none: Bool,
  h: Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.box(b, Sb.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]), Sb.Locals.few()) == Some{ws} : Maybe<&2, List<&2, U32>>}>) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{rs, [Status.start(none)], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  (+ws, e) = h
  +bs = Sb.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))])
  %Equal.sym(List<&2, Cd.Body>, Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]), bs, funs.bodies.same(rs, [Cd.Fun.body(Status.start(none))])) :
    {Ls.Bodies.bytes.of(b, _, Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Program.code.box(b, bs, Sb.Locals.few()), Some{ws}, e) :
    {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, u => Ls.Code.bytes.box(b, u), _) == Some{Maybe.default(&2, List<&2, Word(8n)>, Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, u => Sb.Code.bytes.box(b, u), _), Nil{})} : Maybe<&2, List<&2, Word(8n)>>}
  Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, t => Some{t}, Ls.Code.bytes.box(b, ws), Sb.Code.bytes.box(b, ws), code.bytes.box.same(b, ws))

def status.bytes.for(+b: Lk.Box, +rs: List<&2, Nt.Fun>, +none: Bool,
  hr_top: {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n) == True{} : Bool},
  +hr_len: {Nat.is_le(Rln.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n) == True{} : Bool},
  +hr_lab: {Nat.is_le(Rl.Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hr_ok: {Rto.FunsRtOkAt(128n, rs) == True{} : Bool}) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{rs, [Status.start(none)], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  +bs = Sb.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))])
  status.bytes.done(b, rs, none,
    (%Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Program.code.box(b, bs, Sb.Locals.few()), Lk.Program.code.with(Lk.Box.regs(b), bs, Sb.Locals.few(), Lk.Box.limit(b)), program.code.box.def(b, bs, Sb.Locals.few())) :
      Sigma<&2, &2, List<&2, U32>, ws => {_ == Some{ws} : Maybe<&2, List<&2, U32>>}>;
     %Equal.sym(U32, Lk.Box.limit(b), Lk.Code.limit(), box.lim.eq(b)) :
      Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Lk.Box.regs(b), bs, Sb.Locals.few(), _) == Some{ws} : Maybe<&2, List<&2, U32>>}>;
     %funs.bodies.same(rs, [Cd.Fun.body(Status.start(none))]) : Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Lk.Box.regs(b), _, Sb.Locals.few(), Lk.Code.limit()) == Some{ws} : Maybe<&2, List<&2, U32>>}>;
     regs.ok.shape(Lk.Box.regs(b), box.regs.ok(b), xs => Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(xs, Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]), Sb.Locals.few(), Lk.Code.limit()) == Some{ws} : Maybe<&2, List<&2, U32>>}>,
       +r0 => +r1 => +r2 => +r3 => +r4 => +r5 => +r6 => status.code.go(r0, r1, r2, r3, r4, r5, r6, rs, none, hr_top, hr_len, hr_lab, hr_of, hr_cnt, hr_ok))))

def status.bytes.at(+b: Lk.Box, +y: Rt.Layout, +none: Bool) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), [Status.start(none)], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, Rt.Runtime.funs.of(y), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  status.bytes.for(b, Rt.Runtime.funs.of(y), none, Rto.rt.top.le(y), Rln.rt.len.le(y), Rl.rt.labs.le(y), {==}, {==}, Rto.rt.ok.status(y))

def status.bytes.subst(+b: Lk.Box, +rs1: List<&2, Nt.Fun>, +rs2: List<&2, Nt.Fun>, +none: Bool,
  e: {rs1 == rs2 : List<&2, Nt.Fun>},
  h: {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{rs2, [Status.start(none)], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs2, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{rs1, [Status.start(none)], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs1, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(List<&2, Nt.Fun>, rs1, rs2, e) :
    {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{_, [Status.start(none)], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, _, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
  h

def status.bytes.eq(+none: Bool) ->
  {Ls.Source.bytes(Ss.Status.source(none), Sb.Locals.few()) == Some{Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  %Se.source.same(Rp.Source{Rt.Runtime.funs(), [Status.start(none)], Nil{}}, Ss.Status.source(none), ({==}, ({==}, {==}))) :
    {Ls.Source.bytes(_, Sb.Locals.few()) == Some{Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>,
    Ls.Source.bytes(Rp.Source{Rt.Runtime.funs(), [Status.start(none)], Nil{}}, Sb.Locals.few()),
    Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(Rp.Source{Rt.Runtime.funs(), [Status.start(none)], Nil{}}), Sb.Locals.few()),
    Po.source.bytes.def(Rp.Source{Rt.Runtime.funs(), [Status.start(none)], Nil{}}, Sb.Locals.few())) :
    {_ == Some{Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
  status.bytes.subst(Lk.Box{}, Rt.Runtime.funs(), Rt.Runtime.funs.of(Rt.Layout.main()), none, Se.runtime.eq(), status.bytes.at(Lk.Box{}, Rt.Layout.main(), none))

def Spb.program.status(none):
  status.bytes.eq(none)
