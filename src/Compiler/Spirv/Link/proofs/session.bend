import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Nmp
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/program.bend as Rp
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/law.bend as Lw
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./layout.bend as Ly
import ./nums.bend as Ln
import ./prog_ok.bend as Pk
import ./decode_prog.bend as Dp
import ./host_step.bend as Hs
import ./cells.bend as Ce
import ./grow.bend as Gr
import ./boot.bend as Bt
import ./turn.bend as Tu

# End-to-end session simulation bridging decode_prog + boot + turn to all 4 Link/spec.bend laws
# =============================================================================================
#
# Parameterized over one abstract `ExecFn` contract (to be instantiated by `ins.bend`):
#   1. `run.ends_only_as_program`   -> `Ls.a_run_ends_only_as_its_program_does`
#   2. `run.ends_when_program_does` -> `Ls.a_run_ends_when_its_program_does`
#   3. `run.ends_with_enough_memory`-> `Ls.a_run_ends_with_enough_memory`
#   4. `run.in_subset`              -> `Ls.a_run_is_in_the_subset`

# Section 1: Pure arithmetic, Md.Steps absorption/prefix, and Lw.Bound monotonicity
# ---------------------------------------------------------------------------------

def Program.funs(c: Rp.Source) -> List<&2, Nt.Fun>:
  match c:
    case Rp.Source{rs, ss, ps}:
      List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps))

def le.add(a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: L.Le(a, b), h2: L.Le(c, d)) -> L.Le(Nat.add(a, c), Nat.add(b, d)):
  match a b h1:
    case 0n +b0 _:
      K.le.trans(c, d, Nat.add(b0, d), h2, (%K.add.comm(d, b0) : L.Le(d, _); K.le.add(d, b0)))
    case 1n+p 0n h0:
      K.ff(L.Le(1n+Nat.add(p, c), d), h0)
    case 1n+p 1n+q h0:
      le.add(p, q, c, d, h0, h2)

def le.add.r(+a: Nat, +b: Nat, +c: Nat, h: L.Le(a, b)) -> L.Le(a, Nat.add(b, c)):
  K.le.trans(a, b, Nat.add(b, c), h, K.le.add(b, c))

def le.add.l(+a: Nat, +b: Nat, +c: Nat, h: L.Le(a, c)) -> L.Le(a, Nat.add(b, c)):
  K.le.trans(a, c, Nat.add(b, c), h, (%K.add.comm(c, b) : L.Le(c, _); K.le.add(c, b)))

def lw.bound.mono(+k1: Nat, +k2: Nat, +groups: U32, hle: L.Le(k1, k2)) ->
  L.Le(Lw.Bound(k1, groups), Lw.Bound(k2, groups)):
  Fr.mul.le.l(k1, k2, 1n+Nat.add(Lw.Single(), Nat.mul(U32.to_nat(groups), 71n)), hle)

def steps.end(k: Nat, +o: Sv.Spirv.Outcome, +most: U32) ->
  {Md.Steps(k, Md.Cfg.end{o}, most) == Md.Cfg.end{o} : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      steps.end(p, o, most)

def steps.bad(k: Nat, +most: U32) ->
  {Md.Steps(k, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      steps.bad(p, most)

def cfg.is_on(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.on{_, _, _, _}:
      True{}
    case _:
      False{}

def steps.prefix.on.go(c1: Md.Cfg, +d: Nat, +most: U32, +vs: List<&2, U32>, +mb: Mm.Buffers, +b: Nat, +r: Md.Rest,
  h: {Md.Steps(d, c1, most) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}) ->
  Sigma<&2, &2, List<&2, U32>, vs2 => Sigma<&2, &2, Mm.Buffers, mb2 => Sigma<&2, &2, Nat, b2 => Sigma<&2, &2, Md.Rest, r2 =>
    {c1 == Md.Cfg.on{vs2, mb2, b2, r2} : Md.Cfg}>>>>:
  match c1 h:
    case Md.Cfg.on{+vs2, +mb2, +b2, +r2} _:
      (vs2, (mb2, (b2, (r2, {==}))))
    case Md.Cfg.end{+o} h0:
      +ebad : {Md.Cfg.end{o} == Md.Cfg.on{vs, mb, b, r} : Md.Cfg} =
        Equal.trans(Md.Cfg, Md.Cfg.end{o}, Md.Steps(d, Md.Cfg.end{o}, most), Md.Cfg.on{vs, mb, b, r},
          Equal.sym(Md.Cfg, Md.Steps(d, Md.Cfg.end{o}, most), Md.Cfg.end{o}, steps.end(d, o, most)), h0)
      +ef : {False{} == True{} : Bool} = Equal.cong(Md.Cfg, Bool, x => cfg.is_on(x), Md.Cfg.end{o}, Md.Cfg.on{vs, mb, b, r}, ebad)
      K.ff(Sigma<&2, &2, List<&2, U32>, vs2 => Sigma<&2, &2, Mm.Buffers, mb2 => Sigma<&2, &2, Nat, b2 => Sigma<&2, &2, Md.Rest, r2 =>
        {Md.Cfg.end{o} == Md.Cfg.on{vs2, mb2, b2, r2} : Md.Cfg}>>>>, ef)
    case Md.Cfg.bad{} h0:
      +ebad : {Md.Cfg.bad{} == Md.Cfg.on{vs, mb, b, r} : Md.Cfg} =
        Equal.trans(Md.Cfg, Md.Cfg.bad{}, Md.Steps(d, Md.Cfg.bad{}, most), Md.Cfg.on{vs, mb, b, r},
          Equal.sym(Md.Cfg, Md.Steps(d, Md.Cfg.bad{}, most), Md.Cfg.bad{}, steps.bad(d, most)), h0)
      +ef : {False{} == True{} : Bool} = Equal.cong(Md.Cfg, Bool, x => cfg.is_on(x), Md.Cfg.bad{}, Md.Cfg.on{vs, mb, b, r}, ebad)
      K.ff(Sigma<&2, &2, List<&2, U32>, vs2 => Sigma<&2, &2, Mm.Buffers, mb2 => Sigma<&2, &2, Nat, b2 => Sigma<&2, &2, Md.Rest, r2 =>
        {Md.Cfg.bad{} == Md.Cfg.on{vs2, mb2, b2, r2} : Md.Cfg}>>>>, ef)

# LAW: if Md.Steps(k, c, most) is still running (Md.Cfg.on) and j <= k, then Md.Steps(j, c, most) is also running
def steps.prefix.on(+j: Nat, +k: Nat, +c: Md.Cfg, +most: U32,
  +vs: List<&2, U32>, +mb: Mm.Buffers, +b: Nat, +r: Md.Rest,
  hle: L.Le(j, k),
  hon: {Md.Steps(k, c, most) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}) ->
  Sigma<&2, &2, List<&2, U32>, vs2 => Sigma<&2, &2, Mm.Buffers, mb2 => Sigma<&2, &2, Nat, b2 => Sigma<&2, &2, Md.Rest, r2 =>
    {Md.Steps(j, c, most) == Md.Cfg.on{vs2, mb2, b2, r2} : Md.Cfg}>>>>:
  +esum : {Nat.add(j, Nat.sub(k, j)) == k : Nat} = K.le.sub(j, k, hle)
  +h1 : {Md.Steps(Nat.sub(k, j), Md.Steps(j, c, most), most) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(Nat.sub(k, j), Md.Steps(j, c, most), most), Md.Steps(Nat.add(j, Nat.sub(k, j)), c, most), Md.Cfg.on{vs, mb, b, r},
      Equal.sym(Md.Cfg, Md.Steps(Nat.add(j, Nat.sub(k, j)), c, most), Md.Steps(Nat.sub(k, j), Md.Steps(j, c, most), most), Hs.steps.add(j, Nat.sub(k, j), c, most)),
      (%Equal.sym(Nat, Nat.add(j, Nat.sub(k, j)), k, esum) : {Md.Steps(_, c, most) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}; hon))
  steps.prefix.on.go(Md.Steps(j, c, most), Nat.sub(k, j), most, vs, mb, b, r, h1)

# Section 2: AllTrue(oks) equivalence for Native programs (used by open-driver law)
# ---------------------------------------------------------------------------------

def AllTrue(bs: List<&2, Bool>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2({b == True{} : Bool}, AllTrue(rest))

def all_true.app(xs: List<&2, Bool>, +ys: List<&2, Bool>, hx: AllTrue(xs), hy: AllTrue(ys)) ->
  AllTrue(List.append(&2, Bool, xs, ys)):
  match xs hx:
    case Nil{} _:
      hy
    case Con{_, rest} Tuple{eb, hr}:
      (eb, all_true.app(rest, ys, hr, hy))

def OpenAllTrue(+gs: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>) -> Data:
  Bool.pick(Data, Sv.Spirv.grants(gs), AllTrue(oks), Unit)

def open_all_true.get(+gs: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>,
  ho: OpenAllTrue(gs, oks), +hgr: {Sv.Spirv.grants(gs) == True{} : Bool}) -> AllTrue(oks):
  %hgr : Bool.pick(Data, _, AllTrue(oks), Unit)
  ho

def open_all_true.nil.if(b: Bool) -> Bool.pick(Data, b, AllTrue(Nil{}), Unit):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def open_all_true.nil(+gs: List<&2, Maybe<&2, Nat>>) -> OpenAllTrue(gs, Nil{}):
  open_all_true.nil.if(Sv.Spirv.grants(gs))

def open_all_true.app.if(b: Bool, +gs1: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>,
  +oks1: List<&2, Bool>, +oks2: List<&2, Bool>,
  eb: {Sv.Spirv.grants(gs1) == b : Bool},
  hk: Gr.GrantsKept(gs1, gs2),
  h1: OpenAllTrue(gs1, oks1),
  h2: OpenAllTrue(gs2, oks2)) ->
  Bool.pick(Data, b, AllTrue(List.append(&2, Bool, oks1, oks2)), Unit):
  match b eb:
    case True{} +e1:
      all_true.app(oks1, oks2, open_all_true.get(gs1, oks1, h1, e1), open_all_true.get(gs2, oks2, h2, Gr.grants.kept(gs1, gs2, hk, e1)))
    case False{} _:
      Unit{}

def open_all_true.app(+gs1: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>,
  +oks1: List<&2, Bool>, +oks2: List<&2, Bool>,
  hk: Gr.GrantsKept(gs1, gs2), h1: OpenAllTrue(gs1, oks1), h2: OpenAllTrue(gs2, oks2)) ->
  OpenAllTrue(gs1, List.append(&2, Bool, oks1, oks2)):
  open_all_true.app.if(Sv.Spirv.grants(gs1), gs1, gs2, oks1, oks2, {==}, hk, h1, h2)

def grants.kept.trans.if(b: Bool, +gs1: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>, +gs3: List<&2, Maybe<&2, Nat>>,
  eb: {Sv.Spirv.grants(gs1) == b : Bool}, h12: Gr.GrantsKept(gs1, gs2), h23: Gr.GrantsKept(gs2, gs3)) ->
  Bool.pick(Data, b, {Sv.Spirv.grants(gs3) == True{} : Bool}, Unit):
  match b eb:
    case True{} +e1:
      Gr.grants.kept(gs2, gs3, h23, Gr.grants.kept(gs1, gs2, h12, e1))
    case False{} _:
      Unit{}

def grants.kept.trans(+gs1: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>, +gs3: List<&2, Maybe<&2, Nat>>,
  h12: Gr.GrantsKept(gs1, gs2), h23: Gr.GrantsKept(gs2, gs3)) -> Gr.GrantsKept(gs1, gs3):
  grants.kept.trans.if(Sv.Spirv.grants(gs1), gs1, gs2, gs3, {==}, h12, h23)

# Relation between Native results under AllTrue(oks) vs Nil{}
def ResRel(r1: Nt.Res, r2: Nt.Res) -> Data:
  match r1 r2:
    case Nt.Res.ret{w1, Nt.State{m1, g1, p1, x1, o1}} Nt.Res.ret{w2, Nt.State{m2, g2, p2, x2, o2}}:
      K.P2({w1 == w2 : Nt.Wd},
        K.P2({m1 == m2 : List<&2, Nt.Wd>},
          K.P2({g1 == g2 : List<&2, Nt.Wd>},
            K.P2({p1 == p2 : Nat},
              K.P2({x1 == x2 : Nat},
                K.P2(AllTrue(o1), {o2 == Nil{} : List<&2, Bool>}))))))
    case Nt.Res.trap{} Nt.Res.trap{}:
      Unit
    case Nt.Res.wrong{} Nt.Res.wrong{}:
      Unit
    case Nt.Res.more{} Nt.Res.more{}:
      Unit
    case _ _:
      Empty

def res.word.rel(w: Maybe<&2, Nt.Wd>, -f1: Nt.Wd -> Nt.Res, -f2: Nt.Wd -> Nt.Res,
  go: @+x: Nt.Wd -> ResRel(f1(x), f2(x))) -> ResRel(Nt.Res.word(w, f1), Nt.Res.word(w, f2)):
  match w:
    case None{}:
      Unit{}
    case Some{+x}:
      go(x)

def res.words.rel(ws: Maybe<&2, List<&2, Nt.Wd>>, -f1: List<&2, Nt.Wd> -> Nt.Res, -f2: List<&2, Nt.Wd> -> Nt.Res,
  go: @+xs: List<&2, Nt.Wd> -> ResRel(f1(xs), f2(xs))) -> ResRel(Nt.Res.words(ws, f1), Nt.Res.words(ws, f2)):
  match ws:
    case None{}:
      Unit{}
    case Some{+xs}:
      go(xs)

def res.if.rel(b: Maybe<&2, Bool>, -t1: Unit -> Nt.Res, -t2: Unit -> Nt.Res, -e1: Unit -> Nt.Res, -e2: Unit -> Nt.Res,
  ht: ResRel(t1(Unit{}), t2(Unit{})), he: ResRel(e1(Unit{}), e2(Unit{}))) ->
  ResRel(Nt.Res.if(b, t1, e1), Nt.Res.if(b, t2, e2)):
  match b:
    case Some{True{}}:
      ht
    case Some{False{}}:
      he
    case None{}:
      Unit{}

def res.code.rel(c: Maybe<&2, Nt.Ins>, -f1: Nt.Ins -> Nt.Res, -f2: Nt.Ins -> Nt.Res,
  go: @+x: Nt.Ins -> ResRel(f1(x), f2(x))) -> ResRel(Nt.Res.code(c, f1), Nt.Res.code(c, f2)):
  match c:
    case None{}:
      Unit{}
    case Some{+x}:
      go(x)

def res.goto.if.rel(ok: Bool, +c: Nt.Ins, -f1: Nt.Ins -> Nt.Res, -f2: Nt.Ins -> Nt.Res,
  go: ResRel(f1(c), f2(c))) -> ResRel(Nt.Res.goto.if(ok, c, f1), Nt.Res.goto.if(ok, c, f2)):
  match ok:
    case True{}:
      go
    case False{}:
      Unit{}

def res.goto.rel(d: Maybe<&2, Nt.Fun>, +n: Nat, -f1: Nt.Ins -> Nt.Res, -f2: Nt.Ins -> Nt.Res,
  go: @+c: Nt.Ins -> ResRel(f1(c), f2(c))) -> ResRel(Nt.Res.goto(d, n, f1), Nt.Res.goto(d, n, f2)):
  match d:
    case None{}:
      Unit{}
    case Some{Nt.Fun{_, m, +c}}:
      res.goto.if.rel(Nat.is_eq(m, n), c, f1, f2, go(c))

def res.byte.rel.wd(w: Nt.Wd, -f1: Word(8n) -> Nt.Res, -f2: Word(8n) -> Nt.Res,
  go: @+b: Word(8n) -> ResRel(f1(b), f2(b))) -> ResRel(Nt.Res.byte(Some{w}, f1), Nt.Res.byte(Some{w}, f2)):
  match w:
    case Nt.Wd.word{0n, _}:
      Unit{}
    case Nt.Wd.word{1n, _}:
      Unit{}
    case Nt.Wd.word{2n, _}:
      Unit{}
    case Nt.Wd.word{3n, _}:
      Unit{}
    case Nt.Wd.word{4n, _}:
      Unit{}
    case Nt.Wd.word{5n, _}:
      Unit{}
    case Nt.Wd.word{6n, _}:
      Unit{}
    case Nt.Wd.word{7n, _}:
      Unit{}
    case Nt.Wd.word{8n, +b}:
      go(b)
    case Nt.Wd.word{9n+_, _}:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def res.byte.rel(w: Maybe<&2, Nt.Wd>, -f1: Word(8n) -> Nt.Res, -f2: Word(8n) -> Nt.Res,
  go: @+b: Word(8n) -> ResRel(f1(b), f2(b))) -> ResRel(Nt.Res.byte(w, f1), Nt.Res.byte(w, f2)):
  match w:
    case None{}:
      Unit{}
    case Some{w0}:
      res.byte.rel.wd(w0, f1, f2, go)

def res.place.rel(p: Maybe<&2, Nt.Place>, -f1: Nt.Place -> Nt.Res, -f2: Nt.Place -> Nt.Res,
  go: @+x: Nt.Place -> ResRel(f1(x), f2(x))) -> ResRel(Nt.Res.place(p, f1), Nt.Res.place(p, f2)):
  match p:
    case None{}:
      Unit{}
    case Some{+x}:
      go(x)

def res.num.rel.wd(w: Nt.Wd, -f1: Nat -> Nt.Res, -f2: Nat -> Nt.Res,
  go: @+k: Nat -> ResRel(f1(k), f2(k))) -> ResRel(Nt.Res.num(Some{w}, f1), Nt.Res.num(Some{w}, f2)):
  match w:
    case Nt.Wd.num{+k}:
      go(k)
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def res.num.rel(w: Maybe<&2, Nt.Wd>, -f1: Nat -> Nt.Res, -f2: Nat -> Nt.Res,
  go: @+k: Nat -> ResRel(f1(k), f2(k))) -> ResRel(Nt.Res.num(w, f1), Nt.Res.num(w, f2)):
  match w:
    case None{}:
      Unit{}
    case Some{w0}:
      res.num.rel.wd(w0, f1, f2, go)

def res.adr.rel(a: Maybe<&2, Nat>, -f1: Nat -> Nt.Res, -f2: Nat -> Nt.Res,
  go: @+x: Nat -> ResRel(f1(x), f2(x))) -> ResRel(Nt.Res.adr(a, f1), Nt.Res.adr(a, f2)):
  match a:
    case None{}:
      Unit{}
    case Some{+x}:
      go(x)

def res.fix.rel(b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f1: Nt.Wd -> Nt.Res, -f2: Nt.Wd -> Nt.Res,
  -g1: Unit -> Nt.Res, -g2: Unit -> Nt.Res,
  hf: @+x: Nt.Wd -> ResRel(f1(x), f2(x)), hg: ResRel(g1(Unit{}), g2(Unit{}))) ->
  ResRel(Nt.Res.fix(b, w, f1, g1), Nt.Res.fix(b, w, f2, g2)):
  match b:
    case Some{True{}}:
      res.word.rel(w, f1, f2, hf)
    case Some{False{}}:
      hg
    case None{}:
      Unit{}

def res.then.ret(+w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +g1: List<&2, Nt.Wd>, +p1: Nat, +x1: Nat, +o1: List<&2, Bool>,
  +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +g2: List<&2, Nt.Wd>, +p2: Nat, +x2: Nat, +o2: List<&2, Bool>,
  -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  hr: ResRel(Nt.Res.ret{w1, Nt.State{m1, g1, p1, x1, o1}}, Nt.Res.ret{w2, Nt.State{m2, g2, p2, x2, o2}}),
  go: @+w: Nt.Wd -> @+ws: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+oks: List<&2, Bool> ->
    AllTrue(oks) -> ResRel(f1(w)(Nt.State{ws, gs, pg, max, oks}), f2(w)(Nt.State{ws, gs, pg, max, Nil{}}))) ->
  ResRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w2)(Nt.State{m2, g2, p2, x2, o2})):
  (+ew, (+em, (+eg, (+ep, (+ex, (+ho1, eo2)))))) = hr
  %ew : ResRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(_)(Nt.State{m2, g2, p2, x2, o2}))
  %em : ResRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w1)(Nt.State{_, g2, p2, x2, o2}))
  %eg : ResRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w1)(Nt.State{m1, _, p2, x2, o2}))
  %ep : ResRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w1)(Nt.State{m1, g1, _, x2, o2}))
  %ex : ResRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w1)(Nt.State{m1, g1, p1, _, o2}))
  %Equal.sym(List<&2, Bool>, o2, Nil{}, eo2) : ResRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w1)(Nt.State{m1, g1, p1, x1, _}))
  go(w1)(m1)(g1)(p1)(x1)(o1)(ho1)

def res.then.rel(r1: Nt.Res, r2: Nt.Res, -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  hr: ResRel(r1, r2),
  go: @+w: Nt.Wd -> @+ws: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+oks: List<&2, Bool> ->
    AllTrue(oks) -> ResRel(f1(w)(Nt.State{ws, gs, pg, max, oks}), f2(w)(Nt.State{ws, gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)):
  match r1 r2 hr:
    case Nt.Res.ret{+w1, Nt.State{+m1, +g1, +p1, +x1, +o1}} Nt.Res.ret{+w2, Nt.State{+m2, +g2, +p2, +x2, +o2}} h0:
      res.then.ret(w1, m1, g1, p1, x1, o1, w2, m2, g2, p2, x2, o2, f1, f2, h0, go)
    case Nt.Res.trap{} Nt.Res.trap{} _:
      Unit{}
    case Nt.Res.wrong{} Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} Nt.Res.more{} _:
      Unit{}
    case Nt.Res.ret{_, _} Nt.Res.trap{} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.ret{_, _} Nt.Res.wrong{} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.ret{_, _} Nt.Res.more{} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.trap{} Nt.Res.ret{_, _} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.trap{} Nt.Res.wrong{} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.trap{} Nt.Res.more{} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.wrong{} Nt.Res.ret{_, _} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.wrong{} Nt.Res.trap{} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.wrong{} Nt.Res.more{} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.more{} Nt.Res.ret{_, _} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.more{} Nt.Res.trap{} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)
    case Nt.Res.more{} Nt.Res.wrong{} e:
      Empty.absurd(ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)), e)

def res.need.if.rel(none: Maybe<&2, Bool>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +g: List<&2, Nt.Wd>, +p: Nat, +x: Nat, +o: List<&2, Bool>,
  ho: AllTrue(o), -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  go: ResRel(f1(w)(Nt.State{m, g, p, x, o}), f2(w)(Nt.State{m, g, p, x, Nil{}}))) ->
  ResRel(Nt.Res.need.if(none, w, Nt.State{m, g, p, x, o}, f1), Nt.Res.need.if(none, w, Nt.State{m, g, p, x, Nil{}}, f2)):
  match none:
    case Some{True{}}:
      ({==}, ({==}, ({==}, ({==}, ({==}, (ho, {==}))))))
    case Some{False{}}:
      go
    case None{}:
      Unit{}

def res.need.ret(+w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +g1: List<&2, Nt.Wd>, +p1: Nat, +x1: Nat, +o1: List<&2, Bool>,
  +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +g2: List<&2, Nt.Wd>, +p2: Nat, +x2: Nat, +o2: List<&2, Bool>,
  -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  hr: ResRel(Nt.Res.ret{w1, Nt.State{m1, g1, p1, x1, o1}}, Nt.Res.ret{w2, Nt.State{m2, g2, p2, x2, o2}}),
  go: @+w: Nt.Wd -> @+ws: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+oks: List<&2, Bool> ->
    AllTrue(oks) -> ResRel(f1(w)(Nt.State{ws, gs, pg, max, oks}), f2(w)(Nt.State{ws, gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, g1, p1, x1, o1}, f1),
         Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w2, w2), w2, Nt.State{m2, g2, p2, x2, o2}, f2)):
  (+ew, (+em, (+eg, (+ep, (+ex, (+ho1, eo2)))))) = hr
  %ew : ResRel(Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, g1, p1, x1, o1}, f1),
               Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, _, _), _, Nt.State{m2, g2, p2, x2, o2}, f2))
  %em : ResRel(Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, g1, p1, x1, o1}, f1),
               Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{_, g2, p2, x2, o2}, f2))
  %eg : ResRel(Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, g1, p1, x1, o1}, f1),
               Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, _, p2, x2, o2}, f2))
  %ep : ResRel(Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, g1, p1, x1, o1}, f1),
               Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, g1, _, x2, o2}, f2))
  %ex : ResRel(Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, g1, p1, x1, o1}, f1),
               Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, g1, p1, _, o2}, f2))
  %Equal.sym(List<&2, Bool>, o2, Nil{}, eo2) : ResRel(Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, g1, p1, x1, o1}, f1),
               Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, Nt.State{m1, g1, p1, x1, _}, f2))
  res.need.if.rel(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, m1, g1, p1, x1, o1, ho1, f1, f2, go(w1)(m1)(g1)(p1)(x1)(o1)(ho1))

def res.need.rel(r1: Nt.Res, r2: Nt.Res, -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  hr: ResRel(r1, r2),
  go: @+w: Nt.Wd -> @+ws: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+oks: List<&2, Bool> ->
    AllTrue(oks) -> ResRel(f1(w)(Nt.State{ws, gs, pg, max, oks}), f2(w)(Nt.State{ws, gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)):
  match r1 r2 hr:
    case Nt.Res.ret{+w1, Nt.State{+m1, +g1, +p1, +x1, +o1}} Nt.Res.ret{+w2, Nt.State{+m2, +g2, +p2, +x2, +o2}} h0:
      res.need.ret(w1, m1, g1, p1, x1, o1, w2, m2, g2, p2, x2, o2, f1, f2, h0, go)
    case Nt.Res.trap{} Nt.Res.trap{} _:
      Unit{}
    case Nt.Res.wrong{} Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} Nt.Res.more{} _:
      Unit{}
    case Nt.Res.ret{_, _} Nt.Res.trap{} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.ret{_, _} Nt.Res.wrong{} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.ret{_, _} Nt.Res.more{} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.trap{} Nt.Res.ret{_, _} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.trap{} Nt.Res.wrong{} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.trap{} Nt.Res.more{} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.wrong{} Nt.Res.ret{_, _} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.wrong{} Nt.Res.trap{} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.wrong{} Nt.Res.more{} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.more{} Nt.Res.ret{_, _} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.more{} Nt.Res.trap{} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)
    case Nt.Res.more{} Nt.Res.wrong{} e:
      Empty.absurd(ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)), e)

def state.cell.if.rel(ok: Bool, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  go: ResRel(f1(Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), h, True{}})(Nt.State{Nt.Mem.put(ws, m, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, ws), h)}, gs}, pg, max, oks}),
             f2(Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), h, True{}})(Nt.State{Nt.Mem.put(ws, m, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, ws), h)}, gs}, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.made(Nt.State.cell.if(ok, t, ws, h, m, gs, pg, max, oks), f1),
         Nt.Res.made(Nt.State.cell.if(ok, t, ws, h, m, gs, pg, max, Nil{}), f2)):
  match ok:
    case True{}:
      go
    case False{}:
      Unit{}

def state.cell.rel.wd(w0: Nt.Wd, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +rest: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  go: @+w: Nt.Wd -> @+m2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> ->
    ResRel(f1(w)(Nt.State{m2, gs2, pg, max, oks}), f2(w)(Nt.State{m2, gs2, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.made(Nt.State.cell(Nt.State{m, Con{w0, rest}, pg, max, oks}, t, ws), f1),
         Nt.Res.made(Nt.State.cell(Nt.State{m, Con{w0, rest}, pg, max, Nil{}}, t, ws), f2)):
  match w0:
    case Nt.Wd.adr{+h}:
      +n = List.length(&2, Nt.Wd, ws)
      state.cell.if.rel(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(t, n, ws),
        t, ws, h, m, rest, pg, max, oks, f1, f2,
        go(Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), h, True{}})(Nt.Mem.put(ws, m, h))(Con{Nt.Wd.adr{Nat.add(n, h)}, rest}))
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def state.cell.rel(+t: Nt.Cell, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  go: @+w: Nt.Wd -> @+m2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> ->
    ResRel(f1(w)(Nt.State{m2, gs2, pg, max, oks}), f2(w)(Nt.State{m2, gs2, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pg, max, oks}, t, ws), f1),
         Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pg, max, Nil{}}, t, ws), f2)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{w0, +rest}:
      state.cell.rel.wd(w0, t, ws, m, rest, pg, max, oks, f1, f2, go)

def state.store.if.rel(ok: Bool, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  -f1: Nt.State -> Nt.Res, -f2: Nt.State -> Nt.Res,
  go: ResRel(f1(Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, oks}), f2(Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.state(Nt.State.store.if(ok, a, w, m, gs, pg, max, oks), f1),
         Nt.Res.state(Nt.State.store.if(ok, a, w, m, gs, pg, max, Nil{}), f2)):
  match ok:
    case True{}:
      go
    case False{}:
      Unit{}

def state.put.of.rel(rw: Maybe<&2, Nt.Wd>, +a: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  -f1: Nt.State -> Nt.Res, -f2: Nt.State -> Nt.Res,
  go: @+w: Nt.Wd -> ResRel(f1(Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, oks}), f2(Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.state(Nt.State.put.of(rw, Nt.State{m, gs, pg, max, oks}, a), f1),
         Nt.Res.state(Nt.State.put.of(rw, Nt.State{m, gs, pg, max, Nil{}}, a), f2)):
  match rw:
    case None{}:
      Unit{}
    case Some{+w}:
      state.store.if.rel(Nt.Mem.has(a, pg) && Bool.not(Nat.is_eq(a, Nt.Flat.at())), a, w, m, gs, pg, max, oks, f1, f2, go(w))

def state.put.rel(p: Nt.Place, +b: Word(8n), +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  -f1: Nt.State -> Nt.Res, -f2: Nt.State -> Nt.Res,
  go: @+a: Nat -> @+w: Nt.Wd -> ResRel(f1(Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, oks}), f2(Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.state(Nt.State.put(Nt.State{m, gs, pg, max, oks}, p, b), f1),
         Nt.Res.state(Nt.State.put(Nt.State{m, gs, pg, max, Nil{}}, p, b), f2)):
  match p:
    case Nt.Place{+a, +i}:
      state.put.of.rel(Nt.Raw.put(i, Nt.Mem.get(m, a), b), a, m, gs, pg, max, oks, f1, f2, +w => go(a)(w))

def state.flat.of.rel(w: Maybe<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  -f1: Nt.State -> Nt.Res, -f2: Nt.State -> Nt.Res,
  go: @+x: Nt.Wd -> ResRel(f1(Nt.State{Nt.Wds.set(m, Nt.Flat.at(), x), gs, pg, max, oks}), f2(Nt.State{Nt.Wds.set(m, Nt.Flat.at(), x), gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.state(Nt.State.flat.of(w, Nt.State{m, gs, pg, max, oks}), f1),
         Nt.Res.state(Nt.State.flat.of(w, Nt.State{m, gs, pg, max, Nil{}}), f2)):
  match w:
    case None{}:
      Unit{}
    case Some{+x}:
      go(x)

def state.grow.if.rel(in: Bool, +k: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, oks: List<&2, Bool>,
  ht: AllTrue(oks), -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  go: @+w: Nt.Wd -> @+pg2: Nat -> @+oks2: List<&2, Bool> -> AllTrue(oks2) ->
    ResRel(f1(w)(Nt.State{m, gs, pg2, max, oks2}), f2(w)(Nt.State{m, gs, pg2, max, Nil{}}))) ->
  ResRel(Nt.Res.made(Nt.State.grow.if(in, k, m, gs, pg, max, oks), f1),
         Nt.Res.made(Nt.State.grow.if(in, k, m, gs, pg, max, Nil{}), f2)):
  match in oks ht:
    case False{} +oks0 ht0:
      go(Nt.Wd.none{})(pg)(oks0)(ht0)
    case True{} Nil{} _:
      go(Nt.Wd.num{pg})(Nat.add(k, pg))(Nil{})(Unit{})
    case True{} Con{+ok, +rest} Tuple{+eok, hrest}:
      %Equal.sym(Bool, ok, True{}, eok) : ResRel(Nt.Res.made(Nt.State.grow.ok(_, k, m, gs, pg, max, rest), f1),
        f2(Nt.Wd.num{pg})(Nt.State{m, gs, Nat.add(k, pg), max, Nil{}}))
      go(Nt.Wd.num{pg})(Nat.add(k, pg))(rest)(hrest)

def state.flat.grow.if.rel(in: Bool, +k: Nat, +f: Nt.Wd, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, oks: List<&2, Bool>,
  ht: AllTrue(oks), -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  go: @+w: Nt.Wd -> @+m2: List<&2, Nt.Wd> -> @+oks2: List<&2, Bool> -> AllTrue(oks2) ->
    ResRel(f1(w)(Nt.State{m2, gs, pg, max, oks2}), f2(w)(Nt.State{m2, gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.made(Nt.State.flat.grow.if(in, k, f, m, gs, pg, max, oks), f1),
         Nt.Res.made(Nt.State.flat.grow.if(in, k, f, m, gs, pg, max, Nil{}), f2)):
  match in oks ht:
    case False{} +oks0 ht0:
      go(Nt.Wd.none{})(m)(oks0)(ht0)
    case True{} Nil{} _:
      go(Nt.Wd.num{Nt.Flat.pages(f)})(Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(k, Nt.Flat.pages(f))}))(Nil{})(Unit{})
    case True{} Con{+ok, +rest} Tuple{+eok, hrest}:
      %Equal.sym(Bool, ok, True{}, eok) : ResRel(Nt.Res.made(Nt.State.flat.grow.ok(_, k, f, m, gs, pg, max, rest), f1),
        f2(Nt.Wd.num{Nt.Flat.pages(f)})(Nt.State{Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(k, Nt.Flat.pages(f))}), gs, pg, max, Nil{}}))
      go(Nt.Wd.num{Nt.Flat.pages(f)})(Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(k, Nt.Flat.pages(f))}))(rest)(hrest)

# LAW: Nt.Ins.run under AllTrue(oks) matches Nt.Ins.run under Nil{}
def ins.run.all_true(n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>,
  +ht: AllTrue(oks)) ->
  ResRel(Nt.Ins.run(n, c, ls, Nt.State{m, gs, pg, max, oks}, fs), Nt.Ins.run(n, c, ls, Nt.State{m, gs, pg, max, Nil{}}, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      res.word.rel(Nt.Exp.run(e, ls, m, gs, pg),
        w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, oks}, fs),
        w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, Nil{}}, fs),
        +w => ins.run.all_true(n0, d, Nt.Wds.snoc(ls, w), m, gs, pg, max, oks, fs, ht))
    case +n0 Nt.Ins.if{+o, +x, +y, +h, +e}:
      res.if.rel(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)),
        u => Nt.Ins.run(n0, h, ls, Nt.State{m, gs, pg, max, oks}, fs),
        u => Nt.Ins.run(n0, h, ls, Nt.State{m, gs, pg, max, Nil{}}, fs),
        u => Nt.Ins.run(n0, e, ls, Nt.State{m, gs, pg, max, oks}, fs),
        u => Nt.Ins.run(n0, e, ls, Nt.State{m, gs, pg, max, Nil{}}, fs),
        ins.run.all_true(n0, h, ls, m, gs, pg, max, oks, fs, ht),
        ins.run.all_true(n0, e, ls, m, gs, pg, max, oks, fs, ht))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      res.words.rel(Nt.Exp.runs(es, ls, m, gs, pg),
        ws => Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pg, max, oks}, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)),
        ws => Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pg, max, Nil{}}, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)),
        +ws => state.cell.rel(t, ws, m, gs, pg, max, oks,
          w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs),
          w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs),
          +w => +m2 => +gs2 => ins.run.all_true(n0, d, Nt.Wds.snoc(ls, w), m2, gs2, pg, max, oks, fs, ht)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      res.adr.rel(Nt.Wd.plus(Nt.Exp.run(a, ls, m, gs, pg), i),
        b => Nt.Res.word(Nt.Exp.run(e, ls, m, gs, pg), w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pg, max, oks}, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))),
        b => Nt.Res.word(Nt.Exp.run(e, ls, m, gs, pg), w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pg, max, Nil{}}, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))),
        +b => res.word.rel(Nt.Exp.run(e, ls, m, gs, pg),
          w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pg, max, oks}, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)),
          w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pg, max, Nil{}}, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)),
          +w => state.store.if.rel(Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, Nt.Flat.at())), b, w, m, gs, pg, max, oks,
            s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs),
            ins.run.all_true(n0, d, ls, Nt.Wds.set(m, b, w), gs, pg, max, oks, fs, ht))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      res.word.rel(Nt.Exp.run(e, ls, m, gs, pg),
        w => Nt.Ins.run(n0, d, ls, Nt.State{m, Nt.Wds.set(gs, i, w), pg, max, oks}, fs),
        w => Nt.Ins.run(n0, d, ls, Nt.State{m, Nt.Wds.set(gs, i, w), pg, max, Nil{}}, fs),
        +w => ins.run.all_true(n0, d, ls, m, Nt.Wds.set(gs, i, w), pg, max, oks, fs, ht))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      res.place.rel(Nt.Wd.place(Nt.Exp.run(a, ls, m, gs, pg), Nt.Exp.run(x, ls, m, gs, pg)),
        p => Nt.Res.byte(Nt.Exp.run(e, ls, m, gs, pg), b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pg, max, oks}, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))),
        p => Nt.Res.byte(Nt.Exp.run(e, ls, m, gs, pg), b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pg, max, Nil{}}, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))),
        +p => res.byte.rel(Nt.Exp.run(e, ls, m, gs, pg),
          b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pg, max, oks}, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)),
          b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pg, max, Nil{}}, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)),
          +b => state.put.rel(p, b, m, gs, pg, max, oks, s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs),
            +aa => +ww => ins.run.all_true(n0, d, ls, Nt.Wds.set(m, aa, ww), gs, pg, max, oks, fs, ht))))
    case +n0 Nt.Ins.grow{+e, +d}:
      res.num.rel(Nt.Exp.run(e, ls, m, gs, pg),
        k => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pg, max, oks}, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)),
        k => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pg, max, Nil{}}, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)),
        +k => state.grow.if.rel(Nat.is_le(Nat.add(k, pg), max), k, m, gs, pg, max, oks, ht,
          w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs),
          w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs),
          +w => +pg2 => +oks2 => ht2 => ins.run.all_true(n0, d, Nt.Wds.snoc(ls, w), m, gs, pg2, max, oks2, fs, ht2)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      res.word.rel(Nt.Flat.get(Nt.Mem.get(m, Nt.Flat.at()), Nt.Exp.run(e, ls, m, gs, pg)),
        w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, oks}, fs),
        w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, Nil{}}, fs),
        +w => ins.run.all_true(n0, d, Nt.Wds.snoc(ls, w), m, gs, pg, max, oks, fs, ht))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      res.word.rel(Nt.Exp.run(e, ls, m, gs, pg),
        w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(m, Nt.Flat.at()), Nt.Exp.run(a, ls, m, gs, pg), w), Nt.State{m, gs, pg, max, oks}), s2 => Nt.Ins.run(n0, d, ls, s2, fs)),
        w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(m, Nt.Flat.at()), Nt.Exp.run(a, ls, m, gs, pg), w), Nt.State{m, gs, pg, max, Nil{}}), s2 => Nt.Ins.run(n0, d, ls, s2, fs)),
        +w => state.flat.of.rel(Nt.Flat.set(Nt.Mem.get(m, Nt.Flat.at()), Nt.Exp.run(a, ls, m, gs, pg), w), m, gs, pg, max, oks,
          s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs),
          +x => ins.run.all_true(n0, d, ls, Nt.Wds.set(m, Nt.Flat.at(), x), gs, pg, max, oks, fs, ht)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      +fl = Nt.Mem.get(m, Nt.Flat.at())
      res.num.rel(Nt.Exp.run(e, ls, m, gs, pg),
        k => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pg, max, oks}, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)),
        k => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pg, max, Nil{}}, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)),
        +k => state.flat.grow.if.rel(Nat.is_le(Nat.add(k, Nt.Flat.pages(fl)), max), k, fl, m, gs, pg, max, oks, ht,
          w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs),
          w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs),
          +w => +m2 => +oks2 => ht2 => ins.run.all_true(n0, d, Nt.Wds.snoc(ls, w), m2, gs, pg, max, oks2, fs, ht2)))
    case 0n Nt.Ins.call{_, _, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      res.words.rel(Nt.Exp.runs(es, ls, m, gs, pg),
        +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)),
          b => Nt.Res.then(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
        +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)),
          b => Nt.Res.then(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
        +ws => res.code.rel(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)),
          b => Nt.Res.then(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
          b => Nt.Res.then(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
          +b => res.then.rel(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs), Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs),
            w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs),
            w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs),
            ins.run.all_true(p, b, ws, m, gs, pg, max, oks, fs, ht),
            +w => +m2 => +gs2 => +pg2 => +max2 => +oks2 => ht2 => ins.run.all_true(1n+p, d, Nt.Wds.snoc(ls, w), m2, gs2, pg2, max2, oks2, fs, ht2))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      res.fix.rel(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)), Nt.Exp.run(a, ls, m, gs, pg),
        w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, oks}, fs),
        w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, Nil{}}, fs),
        u => Nt.Res.more{}, u => Nt.Res.more{},
        +w => ins.run.all_true(0n, d, Nt.Wds.snoc(ls, w), m, gs, pg, max, oks, fs, ht), Unit{})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      res.fix.rel(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)), Nt.Exp.run(a, ls, m, gs, pg),
        w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, oks}, fs),
        w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, Nil{}}, fs),
        u => Nt.Res.words(Nt.Exp.runs(es, ls, m, gs, pg), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)),
          b => Nt.Res.need(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))),
        u => Nt.Res.words(Nt.Exp.runs(es, ls, m, gs, pg), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)),
          b => Nt.Res.need(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))),
        +w => ins.run.all_true(1n+p, d, Nt.Wds.snoc(ls, w), m, gs, pg, max, oks, fs, ht),
        res.words.rel(Nt.Exp.runs(es, ls, m, gs, pg),
          +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)),
            b => Nt.Res.need(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
          +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)),
            b => Nt.Res.need(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
          +ws => res.code.rel(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)),
            b => Nt.Res.need(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
            b => Nt.Res.need(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
            +b => res.need.rel(Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs), Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs),
              w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs),
              w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs),
              ins.run.all_true(p, b, ws, m, gs, pg, max, oks, fs, ht),
              +w => +m2 => +gs2 => +pg2 => +max2 => +oks2 => ht2 => ins.run.all_true(1n+p, d, Nt.Wds.snoc(ls, w), m2, gs2, pg2, max2, oks2, fs, ht2)))))
    case 0n Nt.Ins.jump{_, _}:
      Unit{}
    case 1n+p Nt.Ins.jump{+f, +es}:
      res.words.rel(Nt.Exp.runs(es, ls, m, gs, pg),
        +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs)),
        +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs)),
        +ws => res.code.rel(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)),
          b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs),
          b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs),
          +b => ins.run.all_true(p, b, ws, m, gs, pg, max, oks, fs, ht)))
    case 0n Nt.Ins.goto{_, _}:
      Unit{}
    case 1n+p Nt.Ins.goto{+i, +es}:
      res.words.rel(Nt.Exp.runs(es, ls, m, gs, pg),
        +ws => Nt.Res.word(Nt.Exp.run(i, ls, m, gs, pg), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs))),
        +ws => Nt.Res.word(Nt.Exp.run(i, ls, m, gs, pg), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs))),
        +ws => res.word.rel(Nt.Exp.run(i, ls, m, gs, pg),
          x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs)),
          x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs)),
          +x => res.goto.rel(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws),
            b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, oks}, fs),
            b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs),
            +b => ins.run.all_true(p, b, ws, m, gs, pg, max, oks, fs, ht))))
    case _ Nt.Ins.ret{+e}:
      res.word.rel(Nt.Exp.run(e, ls, m, gs, pg),
        w => Nt.Res.ret{w, Nt.State{m, gs, pg, max, oks}},
        w => Nt.Res.ret{w, Nt.State{m, gs, pg, max, Nil{}}},
        +w => ({==}, ({==}, ({==}, ({==}, ({==}, (ht, {==})))))))
    case _ Nt.Ins.trap{}:
      Unit{}

def TurnRel(t1: Nt.Turn, t2: Nt.Turn) -> Data:
  match t1 t2:
    case Nt.Turn.halt{o1} Nt.Turn.halt{o2}:
      {o1 == o2 : Re.Bs()}
    case Nt.Turn.ask{q1, Nt.State{m1, g1, p1, x1, o1}} Nt.Turn.ask{q2, Nt.State{m2, g2, p2, x2, o2}}:
      K.P2({q1 == q2 : Re.Bs()},
        K.P2({m1 == m2 : List<&2, Nt.Wd>},
          K.P2({g1 == g2 : List<&2, Nt.Wd>},
            K.P2({p1 == p2 : Nat},
              K.P2({x1 == x2 : Nat},
                K.P2(AllTrue(o1), {o2 == Nil{} : List<&2, Bool>}))))))
    case Nt.Turn.memory{} Nt.Turn.memory{}:
      Unit
    case Nt.Turn.none{} Nt.Turn.none{}:
      Unit
    case Nt.Turn.trap{} Nt.Turn.trap{}:
      Unit
    case Nt.Turn.wrong{} Nt.Turn.wrong{}:
      Unit
    case Nt.Turn.more{} Nt.Turn.more{}:
      Unit
    case _ _:
      Empty

def turn.then.ret(+w1: Nt.Wd, +m1: List<&2, Nt.Wd>, +g1: List<&2, Nt.Wd>, +p1: Nat, +x1: Nat, +o1: List<&2, Bool>,
  +w2: Nt.Wd, +m2: List<&2, Nt.Wd>, +g2: List<&2, Nt.Wd>, +p2: Nat, +x2: Nat, +o2: List<&2, Bool>,
  -f1: Nt.Wd -> Nt.State -> Nt.Turn, -f2: Nt.Wd -> Nt.State -> Nt.Turn,
  hr: ResRel(Nt.Res.ret{w1, Nt.State{m1, g1, p1, x1, o1}}, Nt.Res.ret{w2, Nt.State{m2, g2, p2, x2, o2}}),
  go: @+w: Nt.Wd -> @+ws: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+oks: List<&2, Bool> ->
    AllTrue(oks) -> TurnRel(f1(w)(Nt.State{ws, gs, pg, max, oks}), f2(w)(Nt.State{ws, gs, pg, max, Nil{}}))) ->
  TurnRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w2)(Nt.State{m2, g2, p2, x2, o2})):
  (+ew, (+em, (+eg, (+ep, (+ex, (+ho1, eo2)))))) = hr
  %ew : TurnRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(_)(Nt.State{m2, g2, p2, x2, o2}))
  %em : TurnRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w1)(Nt.State{_, g2, p2, x2, o2}))
  %eg : TurnRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w1)(Nt.State{m1, _, p2, x2, o2}))
  %ep : TurnRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w1)(Nt.State{m1, g1, _, x2, o2}))
  %ex : TurnRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w1)(Nt.State{m1, g1, p1, _, o2}))
  %Equal.sym(List<&2, Bool>, o2, Nil{}, eo2) : TurnRel(f1(w1)(Nt.State{m1, g1, p1, x1, o1}), f2(w1)(Nt.State{m1, g1, p1, x1, _}))
  go(w1)(m1)(g1)(p1)(x1)(o1)(ho1)

def turn.then.rel(r1: Nt.Res, r2: Nt.Res, -f1: Nt.Wd -> Nt.State -> Nt.Turn, -f2: Nt.Wd -> Nt.State -> Nt.Turn,
  hr: ResRel(r1, r2),
  go: @+w: Nt.Wd -> @+ws: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+oks: List<&2, Bool> ->
    AllTrue(oks) -> TurnRel(f1(w)(Nt.State{ws, gs, pg, max, oks}), f2(w)(Nt.State{ws, gs, pg, max, Nil{}}))) ->
  TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)):
  match r1 r2 hr:
    case Nt.Res.ret{+w1, Nt.State{+m1, +g1, +p1, +x1, +o1}} Nt.Res.ret{+w2, Nt.State{+m2, +g2, +p2, +x2, +o2}} h0:
      turn.then.ret(w1, m1, g1, p1, x1, o1, w2, m2, g2, p2, x2, o2, f1, f2, h0, go)
    case Nt.Res.trap{} Nt.Res.trap{} _:
      Unit{}
    case Nt.Res.wrong{} Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} Nt.Res.more{} _:
      Unit{}
    case Nt.Res.ret{_, _} Nt.Res.trap{} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.ret{_, _} Nt.Res.wrong{} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.ret{_, _} Nt.Res.more{} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.trap{} Nt.Res.ret{_, _} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.trap{} Nt.Res.wrong{} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.trap{} Nt.Res.more{} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.wrong{} Nt.Res.ret{_, _} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.wrong{} Nt.Res.trap{} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.wrong{} Nt.Res.more{} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.more{} Nt.Res.ret{_, _} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.more{} Nt.Res.trap{} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)
    case Nt.Res.more{} Nt.Res.wrong{} e:
      Empty.absurd(TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)), e)

def turn.read.rel(bs: Maybe<&2, Re.Bs()>, -f1: Re.Bs() -> Nt.Turn, -f2: Re.Bs() -> Nt.Turn,
  go: @+x: Re.Bs() -> TurnRel(f1(x), f2(x))) -> TurnRel(Nt.Turn.read(bs, f1), Nt.Turn.read(bs, f2)):
  match bs:
    case None{}:
      Unit{}
    case Some{+x}:
      go(x)

def turn.status.rel(w: Nt.Wd, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  ht: AllTrue(oks)) ->
  TurnRel(Nt.Turn.status(w, Nt.State{m, gs, pg, max, oks}), Nt.Turn.status(w, Nt.State{m, gs, pg, max, Nil{}})):
  match w:
    case Nt.Wd.num{0n}:
      turn.read.rel(Nt.Mem.read(m, pg, Nt.Mem.get(m, 0n)), bs => Nt.Turn.halt{bs}, bs => Nt.Turn.halt{bs}, +bs => {==})
    case Nt.Wd.num{1n}:
      Unit{}
    case Nt.Wd.num{2n}:
      Unit{}
    case Nt.Wd.num{3n}:
      turn.read.rel(Nt.Mem.read(m, pg, Nt.Mem.get(m, 0n)),
        bs => Nt.Turn.ask{bs, Nt.State{m, gs, pg, max, oks}},
        bs => Nt.Turn.ask{bs, Nt.State{m, gs, pg, max, Nil{}}},
        +bs => ({==}, ({==}, ({==}, ({==}, ({==}, (ht, {==})))))))
    case Nt.Wd.num{4n+_}:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def turn.alloced.rel(w: Nt.Wd, -f1: Nat -> Nt.Turn, -f2: Nat -> Nt.Turn,
  go: @+a: Nat -> TurnRel(f1(a), f2(a))) -> TurnRel(Nt.Turn.alloced(w, f1), Nt.Turn.alloced(w, f2)):
  match w:
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.adr{+a}:
      go(a)
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def turn.write.if.rel(ok: Bool, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  -f1: Nt.State -> Nt.Turn, -f2: Nt.State -> Nt.Turn,
  go: TurnRel(f1(Nt.State{m, gs, pg, max, oks}), f2(Nt.State{m, gs, pg, max, Nil{}}))) ->
  TurnRel(Nt.Turn.state(Nt.State.write.if(ok, Nt.State{m, gs, pg, max, oks}), f1),
          Nt.Turn.state(Nt.State.write.if(ok, Nt.State{m, gs, pg, max, Nil{}}), f2)):
  match ok:
    case True{}:
      go
    case False{}:
      Unit{}

def turn.sized.rel(ok: Bool, -f1: Unit -> Nt.Turn, -f2: Unit -> Nt.Turn,
  go: TurnRel(f1(Unit{}), f2(Unit{}))) -> TurnRel(Nt.Turn.sized(ok, f1), Nt.Turn.sized(ok, f2)):
  match ok:
    case True{}:
      go
    case False{}:
      Unit{}

def turn.call.rel(+n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>,
  ht: AllTrue(oks), -f1: Nt.Wd -> Nt.State -> Nt.Turn, -f2: Nt.Wd -> Nt.State -> Nt.Turn,
  go: @+w: Nt.Wd -> @+m2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat -> @+max2: Nat -> @+oks2: List<&2, Bool> ->
    AllTrue(oks2) -> TurnRel(f1(w)(Nt.State{m2, gs2, pg2, max2, oks2}), f2(w)(Nt.State{m2, gs2, pg2, max2, Nil{}}))) ->
  TurnRel(Nt.Turn.call(n, u, ws, Nt.State{m, gs, pg, max, oks}, fs, f1),
          Nt.Turn.call(n, u, ws, Nt.State{m, gs, pg, max, Nil{}}, fs, f2)):
  turn.then.rel(
    Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(n, c, ws, Nt.State{m, gs, pg, max, oks}, fs)),
    Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(n, c, ws, Nt.State{m, gs, pg, max, Nil{}}, fs)),
    f1, f2,
    res.code.rel(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)),
      c => Nt.Ins.run(n, c, ws, Nt.State{m, gs, pg, max, oks}, fs),
      c => Nt.Ins.run(n, c, ws, Nt.State{m, gs, pg, max, Nil{}}, fs),
      +c => ins.run.all_true(n, c, ws, m, gs, pg, max, oks, fs, ht)),
    go)

def program.turn.all_true(+n: Nat, p: Nt.Program, +i: Re.Bs(), +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  ht: AllTrue(oks)) ->
  TurnRel(Nt.Program.turn(n, p, i, Nt.State{m, gs, pg, max, oks}), Nt.Program.turn(n, p, i, Nt.State{m, gs, pg, max, Nil{}})):
  match p:
    case Nt.Program{+ps, +alloc, +run, _, _}:
      +fs = Nt.Parts.funs(ps)
      +k = List.length(&2, Word(8n), i)
      turn.sized.rel(Nt.Nat.fits(k),
        u => Nt.Turn.call(n, alloc, [Nt.Wd.num{k}], Nt.State{m, gs, pg, max, oks}, fs, w => t => Nt.Turn.alloced(w, +a =>
          Nt.Turn.state(Nt.State.write(t, a, i), t2 => Nt.Turn.call(n, run, [Nt.Wd.adr{a}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
        u => Nt.Turn.call(n, alloc, [Nt.Wd.num{k}], Nt.State{m, gs, pg, max, Nil{}}, fs, w => t => Nt.Turn.alloced(w, +a =>
          Nt.Turn.state(Nt.State.write(t, a, i), t2 => Nt.Turn.call(n, run, [Nt.Wd.adr{a}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
        turn.call.rel(n, alloc, [Nt.Wd.num{k}], m, gs, pg, max, oks, fs, ht,
          w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), t2 => Nt.Turn.call(n, run, [Nt.Wd.adr{a}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))),
          w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), t2 => Nt.Turn.call(n, run, [Nt.Wd.adr{a}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))),
          +w => +m1 => +gs1 => +pg1 => +max1 => +oks1 => ht1 =>
            turn.alloced.rel(w,
              +a => Nt.Turn.state(Nt.State.write(Nt.State{m1, gs1, pg1, max1, oks1}, a, i), t2 => Nt.Turn.call(n, run, [Nt.Wd.adr{a}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3))),
              +a => Nt.Turn.state(Nt.State.write(Nt.State{m1, gs1, pg1, max1, Nil{}}, a, i), t2 => Nt.Turn.call(n, run, [Nt.Wd.adr{a}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3))),
              +a => turn.write.if.rel(Nat.is_lt(Nt.Flat.at(), a) && Nt.Mem.has_bytes(a, k, pg1), Nt.Mem.put(Nt.Bytes.words(i), m1, a), gs1, pg1, max1, oks1,
                t2 => Nt.Turn.call(n, run, [Nt.Wd.adr{a}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3)),
                t2 => Nt.Turn.call(n, run, [Nt.Wd.adr{a}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3)),
                turn.call.rel(n, run, [Nt.Wd.adr{a}, Nt.Wd.num{k}], Nt.Mem.put(Nt.Bytes.words(i), m1, a), gs1, pg1, max1, oks1, fs, ht1,
                  st => t3 => Nt.Turn.status(st, t3), st => t3 => Nt.Turn.status(st, t3),
                  +st => +m2 => +gs2 => +pg2 => +max2 => +oks2 => ht2 => turn.status.rel(st, m2, gs2, pg2, max2, oks2, ht2))))))

def program.turns.ask(rs: Md.Bytes(),
  +q1: Re.Bs(), +m1: List<&2, Nt.Wd>, +g1: List<&2, Nt.Wd>, +p1: Nat, +x1: Nat, +o1: List<&2, Bool>,
  +q2: Re.Bs(), +m2: List<&2, Nt.Wd>, +g2: List<&2, Nt.Wd>, +p2: Nat, +x2: Nat, +o2: List<&2, Bool>,
  +n: Nat, +p: Nt.Program,
  hr: TurnRel(Nt.Turn.ask{q1, Nt.State{m1, g1, p1, x1, o1}}, Nt.Turn.ask{q2, Nt.State{m2, g2, p2, x2, o2}}),
  rec: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+ta: Nt.Turn -> @+tb: Nt.Turn ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} -> TurnRel(ta, tb) ->
    {Nt.Program.turns(rest, ta, n, p) == Nt.Program.turns(rest, tb, n, p) : Nt.End}) ->
  {Nt.Program.turns(rs, Nt.Turn.ask{q1, Nt.State{m1, g1, p1, x1, o1}}, n, p) ==
   Nt.Program.turns(rs, Nt.Turn.ask{q2, Nt.State{m2, g2, p2, x2, o2}}, n, p) : Nt.End}:
  match rs rec:
    case Nil{} _:
      (+eq, _) = hr
      Equal.cong(Re.Bs(), Nt.End, q => Nt.End.yield{[q]}, q1, q2, eq)
    case Con{+r, +rest} rec0:
      (+eq, (+em, (+eg, (+ep, (+ex, (ho1, eo2)))))) = hr
      %eq : {Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, o1}), n, p)) ==
             Nt.End.after(_, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m2, g2, p2, x2, o2}), n, p)) : Nt.End}
      %em : {Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, o1}), n, p)) ==
             Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{_, g2, p2, x2, o2}), n, p)) : Nt.End}
      %eg : {Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, o1}), n, p)) ==
             Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, _, p2, x2, o2}), n, p)) : Nt.End}
      %ep : {Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, o1}), n, p)) ==
             Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, _, x2, o2}), n, p)) : Nt.End}
      %ex : {Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, o1}), n, p)) ==
             Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, _, o2}), n, p)) : Nt.End}
      %Equal.sym(List<&2, Bool>, o2, Nil{}, eo2) : {Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, o1}), n, p)) ==
             Nt.End.after(q1, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, _}), n, p)) : Nt.End}
      Equal.cong(Nt.End, Nt.End, e => Nt.End.after(q1, e),
        Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, o1}), n, p),
        Nt.Program.turns(rest, Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, Nil{}}), n, p),
        rec0(r)(rest)(Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, o1}))(Nt.Program.turn(n, p, r, Nt.State{m1, g1, p1, x1, Nil{}}))({==})(
          program.turn.all_true(n, p, r, m1, g1, p1, x1, o1, ho1)))

def turns.halt.eq(rs: Md.Bytes(), +o: Re.Bs(), +nf: Nat, +prog: Nt.Program) ->
  {Nt.Program.turns(rs, Nt.Turn.halt{o}, nf, prog) == Nt.End.halt{Nil{}, o} : Nt.End}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def program.turns.go(+rs: Md.Bytes(), t1: Nt.Turn, t2: Nt.Turn, +n: Nat, +p: Nt.Program, hr: TurnRel(t1, t2),
  rec: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+ta: Nt.Turn -> @+tb: Nt.Turn ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} -> TurnRel(ta, tb) ->
    {Nt.Program.turns(rest, ta, n, p) == Nt.Program.turns(rest, tb, n, p) : Nt.End}) ->
  {Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}:
  match t1 t2 hr:
    case Nt.Turn.halt{+o1} Nt.Turn.halt{+o2} eo:
      Equal.trans(Nt.End, Nt.Program.turns(rs, Nt.Turn.halt{o1}, n, p), Nt.End.halt{Nil{}, o1}, Nt.Program.turns(rs, Nt.Turn.halt{o2}, n, p),
        turns.halt.eq(rs, o1, n, p),
        Equal.trans(Nt.End, Nt.End.halt{Nil{}, o1}, Nt.End.halt{Nil{}, o2}, Nt.Program.turns(rs, Nt.Turn.halt{o2}, n, p),
          Equal.cong(Re.Bs(), Nt.End, o => Nt.End.halt{Nil{}, o}, o1, o2, eo),
          Equal.sym(Nt.End, Nt.Program.turns(rs, Nt.Turn.halt{o2}, n, p), Nt.End.halt{Nil{}, o2}, turns.halt.eq(rs, o2, n, p))))
    case Nt.Turn.halt{_} Nt.Turn.ask{_, _} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.halt{_} Nt.Turn.memory{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.halt{_} Nt.Turn.none{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.halt{_} Nt.Turn.trap{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.halt{_} Nt.Turn.wrong{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.halt{_} Nt.Turn.more{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.ask{+q1, Nt.State{+m1, +g1, +p1, +x1, +o1}} Nt.Turn.ask{+q2, Nt.State{+m2, +g2, +p2, +x2, +o2}} h0:
      program.turns.ask(rs, q1, m1, g1, p1, x1, o1, q2, m2, g2, p2, x2, o2, n, p, h0, rec)
    case Nt.Turn.ask{_, _} Nt.Turn.halt{_} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.ask{_, _} Nt.Turn.memory{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.ask{_, _} Nt.Turn.none{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.ask{_, _} Nt.Turn.trap{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.ask{_, _} Nt.Turn.wrong{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.ask{_, _} Nt.Turn.more{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.memory{} Nt.Turn.memory{} _:
      {==}
    case Nt.Turn.memory{} Nt.Turn.halt{_} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.memory{} Nt.Turn.ask{_, _} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.memory{} Nt.Turn.none{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.memory{} Nt.Turn.trap{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.memory{} Nt.Turn.wrong{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.memory{} Nt.Turn.more{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.none{} Nt.Turn.none{} _:
      {==}
    case Nt.Turn.none{} Nt.Turn.halt{_} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.none{} Nt.Turn.ask{_, _} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.none{} Nt.Turn.memory{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.none{} Nt.Turn.trap{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.none{} Nt.Turn.wrong{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.none{} Nt.Turn.more{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.trap{} Nt.Turn.trap{} _:
      {==}
    case Nt.Turn.trap{} Nt.Turn.halt{_} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.trap{} Nt.Turn.ask{_, _} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.trap{} Nt.Turn.memory{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.trap{} Nt.Turn.none{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.trap{} Nt.Turn.wrong{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.trap{} Nt.Turn.more{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.wrong{} Nt.Turn.wrong{} _:
      {==}
    case Nt.Turn.wrong{} Nt.Turn.halt{_} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.wrong{} Nt.Turn.ask{_, _} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.wrong{} Nt.Turn.memory{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.wrong{} Nt.Turn.none{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.wrong{} Nt.Turn.trap{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.wrong{} Nt.Turn.more{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.more{} Nt.Turn.more{} _:
      {==}
    case Nt.Turn.more{} Nt.Turn.halt{_} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.more{} Nt.Turn.ask{_, _} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.more{} Nt.Turn.memory{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.more{} Nt.Turn.none{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.more{} Nt.Turn.trap{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)
    case Nt.Turn.more{} Nt.Turn.wrong{} e:
      Empty.absurd({Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}, e)

def bs.is_nil(zs: Md.Bytes()) -> Bool:
  match zs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def bs.tail(zs: Md.Bytes()) -> Md.Bytes():
  match zs:
    case Nil{}:
      Nil{}
    case Con{_, ts}:
      ts

def bs.nil.con(A: Type, +x: Re.Bs(), +xs: Md.Bytes(), h: {Nil{} == Con{x, xs} : Md.Bytes()}) -> A:
  K.ft(A, Equal.cong(Md.Bytes(), Bool, zs => bs.is_nil(zs), Nil{}, Con{x, xs}, h))

def bs.con.tail(+x1: Re.Bs(), +t1: Md.Bytes(), +x2: Re.Bs(), +t2: Md.Bytes(),
  h: {Con{x1, t1} == Con{x2, t2} : Md.Bytes()}) -> {t1 == t2 : Md.Bytes()}:
  Equal.cong(Md.Bytes(), Md.Bytes(), zs => bs.tail(zs), Con{x1, t1}, Con{x2, t2}, h)

def program.turns.all_true(rs: Md.Bytes(), +t1: Nt.Turn, +t2: Nt.Turn, +n: Nat, +p: Nt.Program, hr: TurnRel(t1, t2)) ->
  {Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}:
  match rs:
    case Nil{}:
      program.turns.go(Nil{}, t1, t2, n, p, hr,
        +r => +rest => +ta => +tb => ebad => _ =>
          bs.nil.con({Nt.Program.turns(rest, ta, n, p) == Nt.Program.turns(rest, tb, n, p) : Nt.End}, r, rest, ebad))
    case Con{+r0, +rest0}:
      program.turns.go(Con{r0, rest0}, t1, t2, n, p, hr,
        +r => +rest => +ta => +tb => ers => hra =>
          %bs.con.tail(r0, rest0, r, rest, ers) : {Nt.Program.turns(_, ta, n, p) == Nt.Program.turns(_, tb, n, p) : Nt.End}
          program.turns.all_true(rest0, ta, tb, n, p, hra))

def program.run.if.eq(ok: Bool, -f1: Unit -> Nt.End, -f2: Unit -> Nt.End, h: {f1(Unit{}) == f2(Unit{}) : Nt.End}) ->
  {Nt.Program.run.if(ok, f1) == Nt.Program.run.if(ok, f2) : Nt.End}:
  match ok:
    case True{}:
      h
    case False{}:
      {==}

# LAW: When AllTrue(oks), Nt.Program.run gives the exact same result as with oks = Nil{}
def program.run.all_true(+n: Nat, p: Nt.Program, +i: Re.Bs(), +rs: Md.Bytes(), +max: Nat, +oks: List<&2, Bool>,
  ht: AllTrue(oks)) ->
  {Nt.Program.run(n, p, i, rs, max, oks) == Nt.Program.run(n, p, i, rs, max, Nil{}) : Nt.End}:
  match p:
    case Nt.Program{+ps, +alloc, +run, +gs, +pages}:
      +pr : Nt.Program = Nt.Program{ps, alloc, run, gs, pages}
      program.run.if.eq(Nat.is_le(pages, max),
        u => Nt.Program.turns(rs, Nt.Program.turn(n, pr, i, Nt.State{Nil{}, gs, pages, max, oks}), n, pr),
        u => Nt.Program.turns(rs, Nt.Program.turn(n, pr, i, Nt.State{Nil{}, gs, pages, max, Nil{}}), n, pr),
        program.turns.all_true(rs, Nt.Program.turn(n, pr, i, Nt.State{Nil{}, gs, pages, max, oks}), Nt.Program.turn(n, pr, i, Nt.State{Nil{}, gs, pages, max, Nil{}}), n, pr,
          program.turn.all_true(n, pr, i, Nil{}, gs, pages, max, oks, ht)))

# Section 3: ExecFn contract and ProgEnv / StateInv definitions
# -------------------------------------------------------------

# Program-level certificate (constant across the whole session, preserved by Bl.Same3)
def ProgEnv(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers) -> Data:
  +bs = Ls.Source.bodies(c)
  +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
  K.P2({Nt.Program.is_valid(Rp.Source.program(c), ds) == True{} : Bool},
    K.P2(Li.Le(8n, top),
      K.P2({N.fits(24n, top) == True{} : Bool},
        K.P2(Pk.BodiesLocalsLe(bs, top),
          K.P2(Ln.BodiesPlaces(bs, n),
            K.P2(Ln.LabelsOk(Lk.Labels.trie(ls), Ln.Labels.n(ls)),
              K.P2(Ln.BodiesLabels(bs, n),
                K.P2(Ln.DistinctKeys(bs),
                  Ly.BodiesIn(bs, n, m)))))))))

# Per-state machine invariant (bundles Sp.Inv, word 5 == 0, FlatZero, SizeBound 1 & 2, pg >= 1, len(gs) <= 8)
def StateInv(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +most: U32) -> Data:
  K.P2(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs, cs, bank, m),
    K.P2(Ov.Reads(m, 0, 5, 0),
      K.P2(Ce.FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
        K.P2(Gr.SizeBound(m, 1, most),
          K.P2(Gr.SizeBound(m, 2, most),
            K.P2(Li.Le(1n, pg), Li.Le(List.length(&2, Nt.Wd, gs_r), 8n)))))))

def CallWrong(+nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +fs: List<&2, Nt.Fun>, +gs: List<&2, Maybe<&2, Nat>>, +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(OpenAllTrue(gs, oks),
    {Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) == Nt.Res.wrong{} : Nt.Res})

def CallMore(+nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +fs: List<&2, Nt.Fun>, -c: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(OpenAllTrue(gs, oks),
    K.P2({Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) == Nt.Res.more{} : Nt.Res},
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, U32>, vs_on => Sigma<&2, &2, Mm.Buffers, mb_on =>
        Sigma<&2, &2, Nat, b_on => Sigma<&2, &2, Md.Rest, r_on =>
          K.P2(L.Le(nf, k), {Md.Steps(k, c, most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg})>>>>>))

def CallTrap(+bound: Nat, +nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +fs: List<&2, Nt.Fun>, -c: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(OpenAllTrue(gs, oks),
    K.P2({Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) == Nt.Res.trap{} : Nt.Res},
      Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), {Md.Steps(k, c, most) == Md.Cfg.end{Sv.Spirv.Outcome.no_result{}} : Md.Cfg})>))

def CallRet(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  -c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32, +oks: List<&2, Bool>) -> Type:
  Sigma<&2, &1, Nt.Wd, w_out => Sigma<&2, &1, List<&2, Nt.Wd>, ws2 => Sigma<&2, &1, List<&2, Nt.Wd>, gs_r2 => Sigma<&2, &1, Nat, pg2 =>
    Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m2 => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 =>
      Ce.P2T(
        K.P2(L.Le(k, bound),
          K.P2(Gr.GrantsKept(gs, gs2),
            K.P2(OpenAllTrue(gs, oks),
              K.P2(Bl.Same3(m, m2),
                K.P2(StateInv(n, top, two, ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs_caller, w_out), Nil{}, bank, m2, most),
                  Aw.At(Md.Steps(k, c, most), m2, U32.add(pc_call, 4),
                    U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs2, xs, qs)))))),
        @+tail: List<&2, Bool> ->
          {Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks, tail)}, fs) ==
           Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}} : Nt.Res})>>>>>>>

def CallOut(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  -c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks =>
    Either<&2, &1, CallWrong(nf, body, vs_args, ws, gs_r, pg, fs, gs, most, oks),
      Either<&2, &1, CallMore(nf, body, vs_args, ws, gs_r, pg, fs, c, gs, most, oks),
        Either<&2, &1, CallTrap(bound, nf, body, vs_args, ws, gs_r, pg, fs, c, gs, most, oks),
          CallRet(bound, nf, n, top, two, bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, fs, c, m, gs, xs, qs, most, oks)>>>>

# Abstract function-execution contract to be instantiated by `ins.bend`
def ExecFn(+c_src: Rp.Source, +nf: Nat, +fb: Nat) -> Type:
  @+ds: List<&2, Nat> -> @+top: Nat -> @+ps: Nm.Trie<U32> -> @+ls: Lk.Labels ->
  @+u: Nat -> @+at_f: U32 -> @+body: Nt.Ins ->
  @+vs_args: List<&2, Nt.Wd> -> @+vs_caller: List<&2, Nt.Wd> -> @+bank: Bool -> @+pc_call: U32 ->
  @+ws: List<&2, Nt.Wd> -> @+gs_r: List<&2, Nt.Wd> -> @+pg: Nat ->
  @+cfg: Md.Cfg -> @+m: Mm.Buffers -> @+gs: List<&2, Maybe<&2, Nat>> -> @+xs: Md.Bytes() -> @+qs: Md.Bytes() -> @+most: U32 ->
  {U32.is_lt(most, 65536) == True{} : Bool} ->
  ProgEnv(c_src, ds, top, ps, ls, m) ->
  Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{u}, at_f) ->
  {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, List.length(&2, Nt.Wd, vs_args), body}} : Maybe<&2, Nt.Fun>} ->
  F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
  Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top) ->
  StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most),
    vs_args, [Fr.Saved{pc_call, bank, vs_caller}], False{}, m, most) ->
  Aw.At(cfg, m, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})),
    1, U32.mul(2, U32.from_nat(top)), 4294967295, gs, xs, qs) ->
  CallOut(fb, nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)),
    bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, Program.funs(c_src), cfg, m, gs, xs, qs, most)

# Affine-safe pool of 2*(1+len(rs)) ExecFn handles (one pair per turn)
def ExecPair(+c_src: Rp.Source, +nf: Nat, +fb: Nat) -> Type:
  Sigma<&1, &1, ExecFn(c_src, nf, fb), _ => ExecFn(c_src, nf, fb)>

def ExecPool(rs: Md.Bytes(), +c_src: Rp.Source, +nf: Nat, +fb: Nat) -> Type:
  match rs:
    case Nil{}:
      ExecPair(c_src, nf, fb)
    case Con{_, rest}:
      Sigma<&1, &1, ExecPair(c_src, nf, fb), _ => ExecPool(rest, c_src, nf, fb)>

# Section 4: Unpacking Source.bytes + Program.is_valid -> ProgEnv, boot, and turn setup
# -------------------------------------------------------------------------------------

def bodies.len.out(o: Cd.Out, +f: Nt.Fn, +k: Nat, +rest: List<&2, Cd.Body>, hr: Ly.BodiesLen(rest)) ->
  Ly.BodiesLen(Con{Cd.Out.body(o, f, k), rest}):
  match o:
    case Cd.Out{_, _, _}:
      ({==}, hr)

def bodies.len.fun(f: Nt.Fun, +rest: List<&2, Cd.Body>, hr: Ly.BodiesLen(rest)) ->
  Ly.BodiesLen(Con{Cd.Fun.body(f), rest}):
  match f:
    case Nt.Fun{+g, +n, +c}:
      bodies.len.out(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n, rest, hr)

def bodies.len.funs(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, hr: Ly.BodiesLen(r)) ->
  Ly.BodiesLen(Ls.Funs.bodies(fs, r)):
  match fs:
    case Nil{}:
      hr
    case Con{+f, +rest}:
      bodies.len.fun(f, Ls.Funs.bodies(rest, r), bodies.len.funs(rest, r, hr))

def bodies.len.parts(ps: List<&2, Nt.Part>, +r: List<&2, Cd.Body>, hr: Ly.BodiesLen(r)) ->
  Ly.BodiesLen(Ls.Parts.bodies(ps, r)):
  match ps:
    case Nil{}:
      hr
    case Con{Nt.Part{_, +fs}, +rest}:
      bodies.len.funs(fs, Ls.Parts.bodies(rest, r), bodies.len.parts(rest, r, hr))

def bodies.len.source(c: Rp.Source) -> Ly.BodiesLen(Ls.Source.bodies(c)):
  match c:
    case Rp.Source{+rs, +ss, +ps}:
      bodies.len.parts(ps, Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{})),
        bodies.len.funs(rs, Ls.Funs.bodies(ss, Nil{}), bodies.len.funs(ss, Nil{}, Unit{})))

def bodies.len.all(+regs: List<&2, Nt.Wd>, +c: Rp.Source) ->
  Ly.BodiesLen(Pk.AllBodies(regs, Ls.Source.bodies(c))):
  +bs = Ls.Source.bodies(c)
  +top = Lk.Bodies.top(bs, 8n)
  bodies.len.out(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n,
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs},
    bodies.len.out(Lk.Turn.out(), Lk.Fn.turn(), 0n, bs, bodies.len.source(c)))

def body.in.same3(b: Cd.Body, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +s3: Bl.Same3(m, m2), h: Ly.BodyIn(n, m, b)) ->
  Ly.BodyIn(n, m2, b):
  match b h:
    case Cd.Body{_, _, _, +ws} Tuple{+at, Tuple{hpl, hcd}}:
      (at, (hpl, Bl.code.same3(De.Link.words(ws, n, Nil{}), m, m2, at, s3, hcd)))

def bodies.in.same3(bs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +s3: Bl.Same3(m, m2), h: Ly.BodiesIn(bs, n, m)) ->
  Ly.BodiesIn(bs, n, m2):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} Tuple{h0, hr}:
      (body.in.same3(b, n, m, m2, s3, h0), bodies.in.same3(rest, n, m, m2, s3, hr))

def prog_env.same3(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +m: Mm.Buffers, +m2: Mm.Buffers, +s3: Bl.Same3(m, m2), henv: ProgEnv(c, ds, top, ps, ls, m)) ->
  ProgEnv(c, ds, top, ps, ls, m2):
  (hv, (ht8, (ht24, (hloc, (hbp, (hlok, (hbl, (hdist, hin)))))))) = henv
  (hv, (ht8, (ht24, (hloc, (hbp, (hlok, (hbl, (hdist, bodies.in.same3(Ls.Source.bodies(c), Re.Nums{ps, Lk.Labels.trie(ls)}, m, m2, s3, hin)))))))))

def bodies.link.len(bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>) ->
  {List.length(&2, U32, Lk.Bodies.link(bs, ps, ls)) == Ln.Bodies.words_len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.trans(Nat,
        List.length(&2, U32, Lk.Words.link(ws, ps, ls, Lk.Bodies.link(rest, ps, ls))),
        Nat.add(List.length(&2, Cd.Word32, ws), List.length(&2, U32, Lk.Bodies.link(rest, ps, ls))),
        Nat.add(List.length(&2, Cd.Word32, ws), Ln.Bodies.words_len(rest)),
        Bl.link.len(ws, Re.Nums{ps, ls}, Lk.Bodies.link(rest, ps, ls)),
        Equal.cong(Nat, Nat, k => Nat.add(List.length(&2, Cd.Word32, ws), k),
          List.length(&2, U32, Lk.Bodies.link(rest, ps, ls)), Ln.Bodies.words_len(rest),
          bodies.link.len(rest, ps, ls)))

def inc.by(k: Nat, a: U32) -> U32:
  match k:
    case 0n:
      a
    case 1n+p:
      inc.by(p, U32.inc(a))

def inc.by.lt(k: Nat, +a: U32, +b: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      U32.is_lt(a, b) && inc.by.lt(p, U32.inc(a), b)

def inc.by.to_nat(k: Nat, +a: U32, +b: U32, +h: {inc.by.lt(k, a, b) == True{} : Bool}) ->
  {U32.to_nat(inc.by(k, a)) == Nat.add(k, U32.to_nat(a)) : Nat}:
  match k h:
    case 0n _:
      {==}
    case 1n++p +h0:
      +hlt = K.and.l(U32.is_lt(a, b), inc.by.lt(p, U32.inc(a), b), h0)
      +hr = K.and.r(U32.is_lt(a, b), inc.by.lt(p, U32.inc(a), b), h0)
      Equal.trans(Nat, U32.to_nat(inc.by(p, U32.inc(a))), Nat.add(p, U32.to_nat(U32.inc(a))), 1n+Nat.add(p, U32.to_nat(a)),
        inc.by.to_nat(p, U32.inc(a), b, hr),
        (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), Na.inc.to(a, b, hlt)) : {Nat.add(p, _) == 1n+Nat.add(p, U32.to_nat(a)) : Nat};
         K.add.succ(p, U32.to_nat(a))))

def fits.add61(+lim: U32, elim: {lim == 1073725440 : U32}) ->
  {N.fits(32n, Nat.add(61n, U32.to_nat(lim))) == True{} : Bool}:
  +hlt : {inc.by.lt(61n, lim, 4294967295) == True{} : Bool} =
    (%Equal.sym(U32, lim, 1073725440, elim) : {inc.by.lt(61n, _, 4294967295) == True{} : Bool}; {==})
  %inc.by.to_nat(61n, lim, 4294967295, hlt) : {N.fits(32n, _) == True{} : Bool}
  Na.to.fits(inc.by(61n, lim))

def words_len.fits66(+all_bs: List<&2, Cd.Body>, +two: U32, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  hlim: Dp.CodeFits(Bt.EntryCode(two, Lk.Bodies.link(all_bs, ps, Lk.Labels.trie(ls))))) ->
  {N.fits(32n, Nat.add(66n, Ln.Bodies.words_len(all_bs))) == True{} : Bool}:
  (+lim, (elim, hle0)) = hlim
  +elen = bodies.link.len(all_bs, ps, Lk.Labels.trie(ls))
  +hle5 : Li.Le(5n+Ln.Bodies.words_len(all_bs), U32.to_nat(lim)) =
    (%elen : Li.Le(5n+_, U32.to_nat(lim)); hle0)
  +hle66 : Li.Le(Nat.add(66n, Ln.Bodies.words_len(all_bs)), Nat.add(61n, U32.to_nat(lim))) =
    le.add(61n, 61n, 5n+Ln.Bodies.words_len(all_bs), U32.to_nat(lim), {==}, hle5)
  N.fits.le(32n, Nat.add(66n, Ln.Bodies.words_len(all_bs)), Nat.add(61n, U32.to_nat(lim)), hle66, fits.add61(lim, elim))

# Finding a function's Place.at from Fun.find + Ly.BodiesIn(Source.bodies(c), n, m)
def side.is_eq.true(s1: Nt.Side, s2: Nt.Side, +k: List<&2, Word(8n)>, +i: Nat, +h1: List<&2, Word(8n)>, +j: Nat,
  +h: {Nt.Fn.is_eq(Nt.Fn.def{s1, k, i}, Nt.Fn.def{s2, h1, j}) == True{} : Bool}) ->
  {Nt.Fn.def{s1, k, i} == Nt.Fn.def{s2, h1, j} : Nt.Fn}:
  match s1 s2 h:
    case Nt.Side.call{} Nt.Side.call{} +h0:
      +ek = Nmp.name.eq(k, h1, K.and.l(Sd.Name.is_eq(k, h1), Nat.is_eq(i, j), h0))
      +ei = K.eq.nat(i, j, K.and.r(Sd.Name.is_eq(k, h1), Nat.is_eq(i, j), h0))
      %ek : {Nt.Fn.def{Nt.Side.call{}, k, i} == Nt.Fn.def{Nt.Side.call{}, _, j} : Nt.Fn}
      %ei : {Nt.Fn.def{Nt.Side.call{}, k, i} == Nt.Fn.def{Nt.Side.call{}, k, _} : Nt.Fn}
      {==}
    case Nt.Side.value{} Nt.Side.value{} +h0:
      +ek = Nmp.name.eq(k, h1, K.and.l(Sd.Name.is_eq(k, h1), Nat.is_eq(i, j), h0))
      +ei = K.eq.nat(i, j, K.and.r(Sd.Name.is_eq(k, h1), Nat.is_eq(i, j), h0))
      %ek : {Nt.Fn.def{Nt.Side.value{}, k, i} == Nt.Fn.def{Nt.Side.value{}, _, j} : Nt.Fn}
      %ei : {Nt.Fn.def{Nt.Side.value{}, k, i} == Nt.Fn.def{Nt.Side.value{}, k, _} : Nt.Fn}
      {==}
    case Nt.Side.tree{} Nt.Side.tree{} +h0:
      +ek = Nmp.name.eq(k, h1, K.and.l(Sd.Name.is_eq(k, h1), Nat.is_eq(i, j), h0))
      +ei = K.eq.nat(i, j, K.and.r(Sd.Name.is_eq(k, h1), Nat.is_eq(i, j), h0))
      %ek : {Nt.Fn.def{Nt.Side.tree{}, k, i} == Nt.Fn.def{Nt.Side.tree{}, _, j} : Nt.Fn}
      %ei : {Nt.Fn.def{Nt.Side.tree{}, k, i} == Nt.Fn.def{Nt.Side.tree{}, k, _} : Nt.Fn}
      {==}
    case Nt.Side.call{} Nt.Side.value{} hf:
      K.ff({Nt.Fn.def{Nt.Side.call{}, k, i} == Nt.Fn.def{Nt.Side.value{}, h1, j} : Nt.Fn}, hf)
    case Nt.Side.call{} Nt.Side.tree{} hf:
      K.ff({Nt.Fn.def{Nt.Side.call{}, k, i} == Nt.Fn.def{Nt.Side.tree{}, h1, j} : Nt.Fn}, hf)
    case Nt.Side.value{} Nt.Side.call{} hf:
      K.ff({Nt.Fn.def{Nt.Side.value{}, k, i} == Nt.Fn.def{Nt.Side.call{}, h1, j} : Nt.Fn}, hf)
    case Nt.Side.value{} Nt.Side.tree{} hf:
      K.ff({Nt.Fn.def{Nt.Side.value{}, k, i} == Nt.Fn.def{Nt.Side.tree{}, h1, j} : Nt.Fn}, hf)
    case Nt.Side.tree{} Nt.Side.call{} hf:
      K.ff({Nt.Fn.def{Nt.Side.tree{}, k, i} == Nt.Fn.def{Nt.Side.call{}, h1, j} : Nt.Fn}, hf)
    case Nt.Side.tree{} Nt.Side.value{} hf:
      K.ff({Nt.Fn.def{Nt.Side.tree{}, k, i} == Nt.Fn.def{Nt.Side.value{}, h1, j} : Nt.Fn}, hf)

def fn.is_eq.true(f: Nt.Fn, g: Nt.Fn, +h: {Nt.Fn.is_eq(f, g) == True{} : Bool}) -> {f == g : Nt.Fn}:
  match f g h:
    case Nt.Fn.def{+s1, +k, +i} Nt.Fn.def{+s2, +h1, +j} +h0:
      side.is_eq.true(s1, s2, k, i, h1, j, h0)
    case Nt.Fn.rt{+i} Nt.Fn.rt{+j} h0:
      Equal.cong(Nat, Nt.Fn, x => Nt.Fn.rt{x}, i, j, K.eq.nat(i, j, h0))
    case Nt.Fn.def{+s1, +k, +i} Nt.Fn.rt{+j} hf:
      K.ff({Nt.Fn.def{s1, k, i} == Nt.Fn.rt{j} : Nt.Fn}, hf)
    case Nt.Fn.rt{+i} Nt.Fn.def{+s2, +h1, +j} hf:
      K.ff({Nt.Fn.rt{i} == Nt.Fn.def{s2, h1, j} : Nt.Fn}, hf)

def fun.is_at.fn(d: Nt.Fun, +f: Nt.Fn, h: {Nt.Fun.is_at(d, f) == True{} : Bool}) ->
  Sigma<&2, &2, Nat, ar => Sigma<&2, &2, Nt.Ins, bd => {d == Nt.Fun{f, ar, bd} : Nt.Fun}>>:
  match d h:
    case Nt.Fun{+g, +ar, +bd} h0:
      (ar, (bd, Equal.cong(Nt.Fn, Nt.Fun, fn => Nt.Fun{fn, ar, bd}, g, f, fn.is_eq.true(g, f, h0))))

def fun.find.if.some(hit: Bool, +d: Nt.Fun, +f: Nt.Fn, -rest: Unit -> Maybe<&2, Nt.Fun>, +x: Nt.Fun,
  ehit: {Nt.Fun.is_at(d, f) == hit : Bool},
  h: {Nt.Fun.find.if(hit, d, rest) == Some{x} : Maybe<&2, Nt.Fun>}) ->
  Either<&2, &2, K.P2({d == x : Nt.Fun}, {Nt.Fun.is_at(d, f) == True{} : Bool}), {rest(Unit{}) == Some{x} : Maybe<&2, Nt.Fun>}>:
  match hit ehit h:
    case True{} et h0:
      Inl{(K.some.inj(Nt.Fun, d, x, h0), et)}
    case False{} _ h0:
      Inr{h0}

def FunMem(x: Nt.Fun, fs: List<&2, Nt.Fun>) -> Data:
  match fs:
    case Nil{}:
      Empty
    case Con{d, rest}:
      Either<&2, &2, {d == x : Nt.Fun}, FunMem(x, rest)>

def fun.find.mem.step(+d: Nt.Fun, +rest: List<&2, Nt.Fun>, +f: Nt.Fn, +x: Nt.Fun,
  hrec: {Nt.Fun.find(rest, f) == Some{x} : Maybe<&2, Nt.Fun>} -> K.P2(FunMem(x, rest), {Nt.Fun.is_at(x, f) == True{} : Bool}),
  sp: Either<&2, &2, K.P2({d == x : Nt.Fun}, {Nt.Fun.is_at(d, f) == True{} : Bool}), {Nt.Fun.find(rest, f) == Some{x} : Maybe<&2, Nt.Fun>}>) ->
  K.P2(FunMem(x, Con{d, rest}), {Nt.Fun.is_at(x, f) == True{} : Bool}):
  match sp:
    case Inl{Tuple{+edx, hat}}:
      (Inl{edx}, (%edx : {Nt.Fun.is_at(_, f) == True{} : Bool}; hat))
    case Inr{hr}:
      +p = hrec(hr)
      (Inr{K.p2.fst(FunMem(x, rest), {Nt.Fun.is_at(x, f) == True{} : Bool}, p)},
       K.p2.snd(FunMem(x, rest), {Nt.Fun.is_at(x, f) == True{} : Bool}, p))

def fun.find.mem(fs: List<&2, Nt.Fun>, +f: Nt.Fn, +x: Nt.Fun,
  h: {Nt.Fun.find(fs, f) == Some{x} : Maybe<&2, Nt.Fun>}) ->
  K.P2(FunMem(x, fs), {Nt.Fun.is_at(x, f) == True{} : Bool}):
  match fs h:
    case Nil{} hf:
      K.none.some(Nt.Fun, K.P2(Empty, {Nt.Fun.is_at(x, f) == True{} : Bool}), x, hf)
    case Con{+d, +rest} h0:
      fun.find.mem.step(d, rest, f, x, hr => fun.find.mem(rest, f, x, hr),
        fun.find.if.some(Nt.Fun.is_at(d, f), d, f, u => Nt.Fun.find(rest, f), x, {==}, h0))

def fun.mem.app.step(+d: Nt.Fun, +rest: List<&2, Nt.Fun>, +ys: List<&2, Nt.Fun>, +x: Nt.Fun,
  sp: Either<&2, &2, FunMem(x, rest), FunMem(x, ys)>) ->
  Either<&2, &2, FunMem(x, Con{d, rest}), FunMem(x, ys)>:
  match sp:
    case Inl{hx}:
      Inl{Inr{hx}}
    case Inr{hy}:
      Inr{hy}

def fun.mem.app.split(xs: List<&2, Nt.Fun>, +ys: List<&2, Nt.Fun>, +x: Nt.Fun, hm: FunMem(x, List.append(&2, Nt.Fun, xs, ys))) ->
  Either<&2, &2, FunMem(x, xs), FunMem(x, ys)>:
  match xs hm:
    case Nil{} hy:
      Inr{hy}
    case Con{_, _} Inl{eq}:
      Inl{Inl{eq}}
    case Con{+d, +rest} Inr{hr}:
      fun.mem.app.step(d, rest, ys, x, fun.mem.app.split(rest, ys, x, hr))

def body.in.of.funs(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +x: Nt.Fun,
  hm: FunMem(x, fs), hin: Ly.BodiesIn(Ls.Funs.bodies(fs, r), n, m)) -> Ly.BodyIn(n, m, Cd.Fun.body(x)):
  match fs hm hin:
    case Nil{} e _:
      Empty.absurd(Ly.BodyIn(n, m, Cd.Fun.body(x)), e)
    case Con{_, _} Inl{eq} Tuple{hb, _}:
      %eq : Ly.BodyIn(n, m, Cd.Fun.body(_))
      hb
    case Con{_, +rest} Inr{hr} Tuple{_, hin_r}:
      body.in.of.funs(rest, r, n, m, x, hr, hin_r)

def bodies.in.drop.funs(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  hin: Ly.BodiesIn(Ls.Funs.bodies(fs, r), n, m)) -> Ly.BodiesIn(r, n, m):
  match fs hin:
    case Nil{} hr:
      hr
    case Con{_, +rest} Tuple{_, hr}:
      bodies.in.drop.funs(rest, r, n, m, hr)

def body.in.of.parts.step(+fs: List<&2, Nt.Fun>, +rest: List<&2, Nt.Part>, +r: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +x: Nt.Fun,
  hin0: Ly.BodiesIn(Ls.Funs.bodies(fs, Ls.Parts.bodies(rest, r)), n, m),
  hrec: FunMem(x, Nt.Parts.funs(rest)) -> Ly.BodiesIn(Ls.Parts.bodies(rest, r), n, m) -> Ly.BodyIn(n, m, Cd.Fun.body(x)),
  sp: Either<&2, &2, FunMem(x, fs), FunMem(x, Nt.Parts.funs(rest))>) -> Ly.BodyIn(n, m, Cd.Fun.body(x)):
  match sp:
    case Inl{hfs}:
      body.in.of.funs(fs, Ls.Parts.bodies(rest, r), n, m, x, hfs, hin0)
    case Inr{hrest}:
      hrec(hrest)(bodies.in.drop.funs(fs, Ls.Parts.bodies(rest, r), n, m, hin0))

def body.in.of.parts(ps: List<&2, Nt.Part>, +r: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +x: Nt.Fun,
  hm: FunMem(x, Nt.Parts.funs(ps)), hin: Ly.BodiesIn(Ls.Parts.bodies(ps, r), n, m)) -> Ly.BodyIn(n, m, Cd.Fun.body(x)):
  match ps hm hin:
    case Nil{} e _:
      Empty.absurd(Ly.BodyIn(n, m, Cd.Fun.body(x)), e)
    case Con{Nt.Part{_, +fs}, +rest} hm0 hin0:
      body.in.of.parts.step(fs, rest, r, n, m, x, hin0, hr => hi => body.in.of.parts(rest, r, n, m, x, hr, hi),
        fun.mem.app.split(fs, Nt.Parts.funs(rest), x, hm0))

def bodies.in.drop.parts(ps: List<&2, Nt.Part>, +r: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  hin: Ly.BodiesIn(Ls.Parts.bodies(ps, r), n, m)) -> Ly.BodiesIn(r, n, m):
  match ps hin:
    case Nil{} hr:
      hr
    case Con{Nt.Part{_, +fs}, +rest} hin0:
      bodies.in.drop.parts(rest, r, n, m, bodies.in.drop.funs(fs, Ls.Parts.bodies(rest, r), n, m, hin0))

def body.in.of.rs_ss(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +n: Re.Nums, +m: Mm.Buffers, +x: Nt.Fun,
  hin_rs: Ly.BodiesIn(Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{})), n, m),
  sp: Either<&2, &2, FunMem(x, rs), FunMem(x, ss)>) -> Ly.BodyIn(n, m, Cd.Fun.body(x)):
  match sp:
    case Inl{hrs}:
      body.in.of.funs(rs, Ls.Funs.bodies(ss, Nil{}), n, m, x, hrs, hin_rs)
    case Inr{hss}:
      body.in.of.funs(ss, Nil{}, n, m, x, hss, bodies.in.drop.funs(rs, Ls.Funs.bodies(ss, Nil{}), n, m, hin_rs))

def body.in.of.source.step(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>, +n: Re.Nums, +m: Mm.Buffers, +x: Nt.Fun,
  hin0: Ly.BodiesIn(Ls.Parts.bodies(ps, Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{}))), n, m),
  sp: Either<&2, &2, FunMem(x, List.append(&2, Nt.Fun, rs, ss)), FunMem(x, Nt.Parts.funs(ps))>) -> Ly.BodyIn(n, m, Cd.Fun.body(x)):
  match sp:
    case Inl{hrss}:
      body.in.of.rs_ss(rs, ss, n, m, x, bodies.in.drop.parts(ps, Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{})), n, m, hin0),
        fun.mem.app.split(rs, ss, x, hrss))
    case Inr{hps}:
      body.in.of.parts(ps, Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{})), n, m, x, hps, hin0)

def body.in.of.source(c: Rp.Source, +n: Re.Nums, +m: Mm.Buffers, +x: Nt.Fun,
  hm: FunMem(x, Program.funs(c)), hin: Ly.BodiesIn(Ls.Source.bodies(c), n, m)) -> Ly.BodyIn(n, m, Cd.Fun.body(x)):
  match c hm hin:
    case Rp.Source{+rs, +ss, +ps} hm0 hin0:
      body.in.of.source.step(rs, ss, ps, n, m, x, hin0,
        fun.mem.app.split(List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps), x, hm0))

def body.in.place.out(o: Cd.Out, +f: Nt.Fn, +ar: Nat, +n: Re.Nums, +m: Mm.Buffers,
  hb: Ly.BodyIn(n, m, Cd.Out.body(o, f, ar))) -> Sigma<&2, &2, U32, at => Re.Place.at(n, f, at)>:
  match o hb:
    case Cd.Out{_, _, _} Tuple{+at, Tuple{hpl, _}}:
      (at, hpl)

def body.in.place(+f: Nt.Fn, +ar: Nat, +bd: Nt.Ins, +n: Re.Nums, +m: Mm.Buffers,
  hb: Ly.BodyIn(n, m, Cd.Fun.body(Nt.Fun{f, ar, bd}))) -> Sigma<&2, &2, U32, at => Re.Place.at(n, f, at)>:
  body.in.place.out(Cd.Ins.code(bd, ar, Cd.Out{0, ar, Nil{}}), f, ar, n, m, hb)

# Extract Fun.find == Some{Fun{f, ar, body}} from Fun.is_in == True
def fun.is_in.find.if(ok: Bool, +c: Nt.Ins, +m_ar: Nat, +ar: Nat, eok: {Nat.is_eq(m_ar, ar) == ok : Bool},
  h: {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(ok, c)) == True{} : Bool}) -> {m_ar == ar : Nat}:
  match ok eok h:
    case True{} et _:
      K.eq.nat(m_ar, ar, et)
    case False{} _ hf:
      K.ff({m_ar == ar : Nat}, hf)

def fun.is_in.find.some(+fs: List<&2, Nt.Fun>, +f: Nt.Fn, +ar: Nat, +fun: Nt.Fun,
  +ed0: {Nt.Fun.find(fs, f) == Some{fun} : Maybe<&2, Nt.Fun>},
  h0: {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{fun}, ar)) == True{} : Bool},
  hat: Sigma<&2, &2, Nat, ar0 => Sigma<&2, &2, Nt.Ins, bd0 => {fun == Nt.Fun{f, ar0, bd0} : Nt.Fun}>>) ->
  Sigma<&2, &2, Nt.Ins, bd => {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, ar, bd}} : Maybe<&2, Nt.Fun>}>:
  (+ar0, (+bd0, +efun)) = hat
  +h1 : {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(Nat.is_eq(ar0, ar), bd0)) == True{} : Bool} =
    (%efun : {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{_}, ar)) == True{} : Bool}; h0)
  +ear = fun.is_in.find.if(Nat.is_eq(ar0, ar), bd0, ar0, ar, {==}, h1)
  (bd0, Equal.trans(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{fun}, Some{Nt.Fun{f, ar, bd0}}, ed0,
    Equal.cong(Nt.Fun, Maybe<&2, Nt.Fun>, z => Some{z}, fun, Nt.Fun{f, ar, bd0},
      (%ear : {fun == Nt.Fun{f, _, bd0} : Nt.Fun}; efun))))

def fun.is_in.find.go(d: Maybe<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +ar: Nat,
  ed: {Nt.Fun.find(fs, f) == d : Maybe<&2, Nt.Fun>},
  h: {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(d, ar)) == True{} : Bool}) ->
  Sigma<&2, &2, Nt.Ins, bd => {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, ar, bd}} : Maybe<&2, Nt.Fun>}>:
  match d ed h:
    case None{} _ hf:
      K.ff(Sigma<&2, &2, Nt.Ins, bd => {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, ar, bd}} : Maybe<&2, Nt.Fun>}>, hf)
    case Some{+fun} +ed0 h0:
      +hmem = fun.find.mem(fs, f, fun, ed0)
      fun.is_in.find.some(fs, f, ar, fun, ed0, h0,
        fun.is_at.fn(fun, f, K.p2.snd(FunMem(fun, fs), {Nt.Fun.is_at(fun, f) == True{} : Bool}, hmem)))

def valid.funs(c: Rp.Source, +ds: List<&2, Nat>, hv: {Nt.Program.is_valid(Rp.Source.program(c), ds) == True{} : Bool}) ->
  K.P2(Sigma<&2, &2, Nt.Ins, ba => {Nt.Fun.find(Program.funs(c), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>}>,
       Sigma<&2, &2, Nt.Ins, br => {Nt.Fun.find(Program.funs(c), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, br}} : Maybe<&2, Nt.Fun>}>):
  match c hv:
    case Rp.Source{+rs, +ss, +ps} hv0:
      +fs = Program.funs(Rp.Source{rs, ss, ps})
      +b1 = Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})
      +b2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
      +b3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
      +b4 = Nt.Fun.all_valid(fs, fs, ds)
      +h123 = K.and.l(b1 && b2 && b3, b4, hv0)
      +h12 = K.and.l(b1 && b2, b3, h123)
      +ha = K.and.r(b1, b2, h12)
      +hr = K.and.r(b1 && b2, b3, h123)
      (fun.is_in.find.go(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}), fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, {==}, ha),
       fun.is_in.find.go(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.run()}), fs, Nt.Fn.rt{Rt.Rt.run()}, 2n, {==}, hr))

# StateInv preservation helpers
def size_most.to.bound(+m: Mm.Buffers, +b: U32, +most: U32,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  hsm: Bt.SizeMost(m, b, most)) -> Gr.SizeBound(m, b, most):
  (+qu, (+hsz, +hle_u)) = hsm
  +q = U32.to_nat(qu)
  +hsz_n : {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} =
    (%Equal.sym(U32, U32.from_nat(q), qu, Na.from.to(qu)) : {W.Size(m, b) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; hsz)
  +hle_n : Li.Le(q, U32.to_nat(most)) = (%Na.le.to(qu, most) : {_ == True{} : Bool}; hle_u)
  +hmost_n : {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool} = (%Na.lt.to(most, 65536) : {_ == True{} : Bool}; hmost_lt)
  +hq_lt : {Nat.is_lt(q, 65536n) == True{} : Bool} = K.le.lt(q, 65536n, K.le.trans(1n+q, 1n+U32.to_nat(most), 65536n, hle_n, K.lt.le(U32.to_nat(most), 65536n, hmost_n)))
  (q, (hsz_n, (hq_lt, hle_n)))

def flat_zero.of.none(+m: Mm.Buffers, mb: Maybe<&2, Mm.Buffer>, +eb: {Mm.Buffers.at(m, 2) == mb : Maybe<&2, Mm.Buffer>},
  e2: {Bt.BufWords(m, 2) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>}) -> Ce.FlatZero(m, 0n):
  match mb eb e2:
    case None{} eb0 e20:
      +ebad : {None{} == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>} =
        (%eb0 : {Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Bt.Buf.words(buf), _) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>}; e20)
      K.none.some(Tr.Tree<Word(32n)>, Ce.FlatZero(m, 0n), Tr.Tree.none{}, ebad)
    case Some{Mm.Buffer{+sz, +ws, +cs}} +eb0 e20:
      +ews : {ws == Tr.Tree.none{} : Tr.Tree<Word(32n)>} =
        K.some.inj(Tr.Tree<Word(32n)>, ws, Tr.Tree.none{},
          (%eb0 : {Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Bt.Buf.words(buf), _) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>}; e20))
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 2), Some{Mm.Buffer{sz, ws, cs}}, eb0) : Ce.BufTreeZero(_, 0n)
      %Equal.sym(Tr.Tree<Word(32n)>, ws, Tr.Tree.none{}, ews) : Ce.TreeZero(_, 32n, 0n, 1n, 0n)
      Unit{}

def state_inv.same_mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, +most: U32,
  +sm: Tu.SameMem(m, m2),
  +fz: Ce.FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  +sb1: Gr.SizeBound(m, 1, most), +sb2: Gr.SizeBound(m, 2, most),
  +hpg1: Li.Le(1n, pg), +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hinv2: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs, cs, bank, m2),
  +r5_2: Ov.Reads(m2, 0, 5, 0)) ->
  StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m2, most):
  (+e2, +es1) = sm
  +es2 : {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>} =
    Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, b => Mm.Buffer.size(b), mb), Mm.Buffers.at(m2, 2), Mm.Buffers.at(m, 2), e2)
  (hinv2, (r5_2, (Ce.flat.zero.move(m, m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))), e2, fz),
    (Gr.size.bound.same(m, m2, 1, most, es1, sb1), (Gr.size.bound.same(m, m2, 2, most, es2, sb2), (hpg1, hgs))))))

def state_inv.put_bytes(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat,
  +a0: Nat, +x: Re.Bs(), +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, +most: U32,
  +sm: Tu.SameMem(m, m2),
  +fz: Ce.FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  +sb1: Gr.SizeBound(m, 1, most), +sb2: Gr.SizeBound(m, 2, most),
  +hpg1: Li.Le(1n, pg), +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hinv2: Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a0), gs_r, pg, max, Nil{}}, vs, cs, bank, m2),
  +r5_2: Ov.Reads(m2, 0, 5, 0)) ->
  StateInv(n, top, two, Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a0), gs_r, pg, max, vs, cs, bank, m2, most):
  (+e2, +es1) = sm
  +es2 : {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>} =
    Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, b => Mm.Buffer.size(b), mb), Mm.Buffers.at(m2, 2), Mm.Buffers.at(m, 2), e2)
  +efl = Tu.mem.get.put.gt1(Nt.Bytes.words(x), ws, a0)
  +fz2 : Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a0), Nt.Flat.at())))) =
    (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a0), Nt.Flat.at()), Nt.Mem.get(ws, Nt.Flat.at()), efl) :
      Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(_)));
     Ce.flat.zero.move(m, m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))), e2, fz))
  (hinv2, (r5_2, (fz2, (Gr.size.bound.same(m, m2, 1, most, es1, sb1), (Gr.size.bound.same(m, m2, 2, most, es2, sb2), (hpg1, hgs))))))

def state_inv.inv(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs, cs, bank, m):
  (hi, _) = h
  hi

def state_inv.r5(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Ov.Reads(m, 0, 5, 0):
  (_, (r5, _)) = h
  r5

def state_inv.fz(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  Ce.FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))):
  (_, (_, (fz, _))) = h
  fz

def state_inv.sb1(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Gr.SizeBound(m, 1, most):
  (_, (_, (_, (sb1, _)))) = h
  sb1

def state_inv.sb2(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Gr.SizeBound(m, 2, most):
  (_, (_, (_, (_, (sb2, _))))) = h
  sb2

def state_inv.pg1(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Li.Le(1n, pg):
  (_, (_, (_, (_, (_, (hpg1, _)))))) = h
  hpg1

def state_inv.gs(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Li.Le(List.length(&2, Nt.Wd, gs_r), 8n):
  (_, (_, (_, (_, (_, (_, hgs)))))) = h
  hgs

def boot.pages.le(+regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +max: Nat, +m: Mm.Buffers, +most: U32,
  hinv: Sp.Inv(n, top, two, Bt.Boot.state.of(regs, max, Nil{}), Nil{}, Nil{}, True{}, m),
  sb1: Gr.SizeBound(m, 1, most)) -> Li.Le(Rt.Start.pages(), U32.to_nat(most)):
  (_, (_, ((_, (_, ((+q, (hle, (hlt, (hsz, _)))), _))), _))) = hinv
  K.le.trans(Rt.Start.pages(), q, U32.to_nat(most), hle, Gr.size.bound.at(m, 1, most, q, sb1, hsz, hlt))

# Section 5: Turn-loop simulation (`run.turns`)
# ---------------------------------------------

def list.is_nil(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def list.nil.con(-A: Data, -G: Type, +x: A, +xs: List<&2, A>, h: {Nil{} == Con{x, xs} : List<&2, A>}) -> G:
  K.ft(G, Equal.cong(List<&2, A>, Bool, l => list.is_nil(A, l), Nil{}, Con{x, xs}, h))

def list.head(-A: Data, xs: List<&2, A>, d: A) -> A:
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

def list.tail(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def list.con.head(-A: Data, +x: A, +xs: List<&2, A>, +y: A, +ys: List<&2, A>, h: {Con{x, xs} == Con{y, ys} : List<&2, A>}) -> {x == y : A}:
  Equal.cong(List<&2, A>, A, l => list.head(A, l, x), Con{x, xs}, Con{y, ys}, h)

def list.con.tail(-A: Data, +x: A, +xs: List<&2, A>, +y: A, +ys: List<&2, A>, h: {Con{x, xs} == Con{y, ys} : List<&2, A>}) -> {xs == ys : List<&2, A>}:
  Equal.cong(List<&2, A>, List<&2, A>, l => list.tail(A, l), Con{x, xs}, Con{y, ys}, h)

def TurnStepBound(+fb: Nat) -> Nat:
  Nat.add(35n, Nat.add(fb, fb))

def TurnsBound(rs: Md.Bytes(), +fb: Nat) -> Nat:
  match rs:
    case Nil{}:
      Nat.add(TurnStepBound(fb), 3n)
    case Con{_, rest}:
      Nat.add(TurnStepBound(fb), TurnsBound(rest, fb))

def tb.le.turns(rs: Md.Bytes(), +fb: Nat) -> L.Le(TurnStepBound(fb), TurnsBound(rs, fb)):
  match rs:
    case Nil{}:
      le.add.r(TurnStepBound(fb), TurnStepBound(fb), 3n, K.le.refl(TurnStepBound(fb)))
    case Con{_, rest}:
      le.add.r(TurnStepBound(fb), TurnStepBound(fb), TurnsBound(rest, fb), K.le.refl(TurnStepBound(fb)))

# CPS unpackers for Turn/Session/Boot results (avoids destructuring computed expressions)
def with.halt(-R: Type, +b: Nat, -c: Md.Cfg, -qs: Md.Bytes(), -out: Re.Bs(), -most: U32,
  h: Tu.TurnHalt.at(b, c, qs, out, most),
  go: @+k: Nat -> L.Le(k, b) -> {Md.Steps(k, c, most) == Md.Cfg.end{Sv.Spirv.Outcome.halt{List.reverse(&2, Re.Bs(), qs), out}} : Md.Cfg} -> R) -> R:
  (+k, (hk, eh)) = h
  go(k)(hk)(eh)

def with.oom(-R: Type, +b: Nat, -c: Md.Cfg, -most: U32,
  h: Tu.TurnOom.at(b, c, most),
  go: @+k: Nat -> L.Le(k, b) -> {Md.Steps(k, c, most) == Md.Cfg.end{Sv.Spirv.Outcome.out_of_memory{}} : Md.Cfg} -> R) -> R:
  (+k, (hk, eo)) = h
  go(k)(hk)(eo)

def with.trap(-R: Type, +b: Nat, -c: Md.Cfg, -most: U32,
  h: Tu.TurnTrap.at(b, c, most),
  go: @+k: Nat -> L.Le(k, b) -> {Md.Steps(k, c, most) == Md.Cfg.end{Sv.Spirv.Outcome.no_result{}} : Md.Cfg} -> R) -> R:
  (+k, (hk, en)) = h
  go(k)(hk)(en)

def with.yield(-R: Type, +b: Nat, -c: Md.Cfg, -qs: Md.Bytes(), -most: U32,
  h: Tu.TurnYield.at(b, c, qs, most),
  go: @+k: Nat -> L.Le(k, b) -> {Md.Steps(k, c, most) == Md.Cfg.end{Sv.Spirv.Outcome.yield{List.reverse(&2, Re.Bs(), qs)}} : Md.Cfg} -> R) -> R:
  (+k, (hk, ey)) = h
  go(k)(hk)(ey)

def with.ask(-R: Type, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +bank: Bool, +s_out: Nt.State, +q: Re.Bs(),
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32,
  h: Tu.TurnAsk.at(b, n, top, two, at_turn, bank, s_out, q, c, m, acc, gs, xs, qs, most),
  go: @+k: Nat -> @+m2: Mm.Buffers -> L.Le(k, b) -> @+s3: Bl.Same3(m, m2) -> @+sm: Tu.SameMem(m, m2) ->
    @+r5: Ov.Reads(m2, 0, 5, 0) -> @+hinv: Sp.Inv(n, top, two, s_out, Nil{}, Nil{}, Bool.not(bank), m2) ->
    Aw.At(Md.Steps(k, c, most), m2, U32.add(at_turn, 1),
      U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, two, acc, gs, xs, Con{q, qs}) -> R) -> R:
  (+k, (+m2, (hk, (+s3, (+sm, (+r5, (+hinv, hat))))))) = h
  go(k)(m2)(hk)(s3)(sm)(r5)(hinv)(hat)

def with.gt1(-R: Type, +a: Nat, h: Sigma<&2, &2, Nat, a0 => {a == 2n+a0 : Nat}>,
  go: @+a0: Nat -> @+ea: {a == 2n+a0 : Nat} -> R) -> R:
  (+a0, +ea) = h
  go(a0)(ea)

def End.prepend(qs: Md.Bytes(), e: Nt.End) -> Nt.End:
  match e:
    case Nt.End.halt{reqs, out}:
      Nt.End.halt{List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), reqs), out}
    case Nt.End.yield{reqs}:
      Nt.End.yield{List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), reqs)}
    case e0:
      e0

def end.prepend.nil(e: Nt.End) -> {End.prepend(Nil{}, e) == e : Nt.End}:
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      {==}

def rev.con.app(+q: Re.Bs(), +qs: Md.Bytes(), +reqs: Md.Bytes()) ->
  {List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Con{q, reqs}) ==
   List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), Con{q, qs}), reqs) : Md.Bytes()}:
  +e1 : {List.reverse.go(&2, Re.Bs(), qs, [q]) == List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q]) : Md.Bytes()} =
    Equal.sym(Md.Bytes(), List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q]), List.reverse.go(&2, Re.Bs(), qs, [q]),
      K.rev.app(Re.Bs(), qs, Nil{}, [q]))
  Equal.trans(Md.Bytes(),
    List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Con{q, reqs}),
    List.append(&2, Re.Bs(), List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q]), reqs),
    List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), Con{q, qs}), reqs),
    Equal.sym(Md.Bytes(), List.append(&2, Re.Bs(), List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q]), reqs),
      List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Con{q, reqs}),
      K.app.assoc(Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q], reqs)),
    Equal.cong(Md.Bytes(), Md.Bytes(), z => List.append(&2, Re.Bs(), z, reqs),
      List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q]), List.reverse(&2, Re.Bs(), Con{q, qs}),
      Equal.sym(Md.Bytes(), List.reverse.go(&2, Re.Bs(), qs, [q]), List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q]), e1)))

def end.prepend.after(+q: Re.Bs(), +qs: Md.Bytes(), e: Nt.End) ->
  {End.prepend(qs, Nt.End.after(q, e)) == End.prepend(Con{q, qs}, e) : Nt.End}:
  match e:
    case Nt.End.halt{+reqs, +out}:
      Equal.cong(Md.Bytes(), Nt.End, z => Nt.End.halt{z, out},
        List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Con{q, reqs}),
        List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), Con{q, qs}), reqs),
        rev.con.app(q, qs, reqs))
    case Nt.End.yield{+reqs}:
      Equal.cong(Md.Bytes(), Nt.End, z => Nt.End.yield{z},
        List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Con{q, reqs}),
        List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), Con{q, qs}), reqs),
        rev.con.app(q, qs, reqs))
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      {==}

def SessionOut(+bound: Nat, +nf: Nat, +prog: Nt.Program, +x: Re.Bs(), +rs: Md.Bytes(),
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, -cfg: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, List<&2, Bool>, oks =>
    K.P2(OpenAllTrue(gs, oks),
      Either<&2, &2,
        {Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), nf, prog) == Nt.End.wrong{} : Nt.End},
        Either<&2, &2,
          K.P2({Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), nf, prog) == Nt.End.more{} : Nt.End},
            Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, U32>, vs_on => Sigma<&2, &2, Mm.Buffers, mb_on =>
              Sigma<&2, &2, Nat, b_on => Sigma<&2, &2, Md.Rest, r_on =>
                K.P2(L.Le(nf, k), {Md.Steps(k, cfg, most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg})>>>>>),
          Sigma<&2, &2, Nat, k =>
            K.P2(L.Le(k, bound),
              {Md.Steps(k, cfg, most) == Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), nf, prog)))} : Md.Cfg})>>>)>

def with.session(-R: Type, +bound: Nat, +nf: Nat, +prog: Nt.Program, +x: Re.Bs(), +rs: Md.Bytes(),
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, -cfg: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  h: SessionOut(bound, nf, prog, x, rs, ws, gs_r, pg, cfg, gs, qs, most),
  on_wrong: @+oks: List<&2, Bool> -> OpenAllTrue(gs, oks) ->
    {Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), nf, prog) == Nt.End.wrong{} : Nt.End} -> R,
  on_more: @+oks: List<&2, Bool> -> OpenAllTrue(gs, oks) ->
    {Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), nf, prog) == Nt.End.more{} : Nt.End} ->
    @+k: Nat -> @+vs_on: List<&2, U32> -> @+mb_on: Mm.Buffers -> @+b_on: Nat -> @+r_on: Md.Rest ->
    L.Le(nf, k) -> {Md.Steps(k, cfg, most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg} -> R,
  on_done: @+oks: List<&2, Bool> -> OpenAllTrue(gs, oks) -> @+k: Nat ->
    L.Le(k, bound) ->
    {Md.Steps(k, cfg, most) == Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), nf, prog)))} : Md.Cfg} -> R) -> R:
  match h:
    case Tuple{+oks, Tuple{hoat, Inl{ew}}}:
      on_wrong(oks)(hoat)(ew)
    case Tuple{+oks, Tuple{hoat, Inr{Inl{Tuple{em, Tuple{+k, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{hge, eon}}}}}}}}}}}:
      on_more(oks)(hoat)(em)(k)(vs_on)(mb_on)(b_on)(r_on)(hge)(eon)
    case Tuple{+oks, Tuple{hoat, Inr{Inr{Tuple{+k, Tuple{hk, edone}}}}}}:
      on_done(oks)(hoat)(k)(hk)(edone)

# Helpers to reduce Program.turn for Rp.Source.program(c_src)
def prog.turn.eq(c_src: Rp.Source, +nf: Nat, +x: Re.Bs(), +s: Nt.State) ->
  {Nt.Program.turn(nf, Rp.Source.program(c_src), x, s) ==
   Nt.Turn.sized(Nt.Nat.fits(List.length(&2, Word(8n), x)), u =>
     Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], s, Program.funs(c_src), w => t =>
       Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 =>
         Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3)))))) : Nt.Turn}:
  match c_src:
    case Rp.Source{_, _, _}:
      {==}

def turn.call.step(+nf: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +body: Nt.Ins,
  -f: Nt.Wd -> Nt.State -> Nt.Turn,
  +hfind: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, List.length(&2, Nt.Wd, ws), body}} : Maybe<&2, Nt.Fun>}) ->
  {Nt.Turn.call(nf, u, ws, s, fs, f) == Nt.Turn.then(Nt.Ins.run(nf, body, ws, s, fs), f) : Nt.Turn}:
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{Nt.Fn.rt{u}, List.length(&2, Nt.Wd, ws), body}}, hfind) :
    {Nt.Turn.then(Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(nf, c, ws, s, fs)), f) == Nt.Turn.then(Nt.Ins.run(nf, body, ws, s, fs), f) : Nt.Turn}
  %Equal.sym(Bool, Nat.is_eq(List.length(&2, Nt.Wd, ws), List.length(&2, Nt.Wd, ws)), True{}, K.eq.refl(List.length(&2, Nt.Wd, ws))) :
    {Nt.Turn.then(Nt.Res.code(Nt.Fun.code.if(_, body), c => Nt.Ins.run(nf, c, ws, s, fs)), f) == Nt.Turn.then(Nt.Ins.run(nf, body, ws, s, fs), f) : Nt.Turn}
  {==}

def turns.of.turn(+rs: Md.Bytes(), +t1: Nt.Turn, +t2: Nt.Turn, +nf: Nat, +prog: Nt.Program, e: {t1 == t2 : Nt.Turn}) ->
  {Nt.Program.turns(rs, t1, nf, prog) == Nt.Program.turns(rs, t2, nf, prog) : Nt.End}:
  Equal.cong(Nt.Turn, Nt.End, t => Nt.Program.turns(rs, t, nf, prog), t1, t2, e)

def turns.wrong(rs: Md.Bytes(), +nf: Nat, +prog: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog) == Nt.End.wrong{} : Nt.End}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def turns.more(rs: Md.Bytes(), +nf: Nat, +prog: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.more{}, nf, prog) == Nt.End.more{} : Nt.End}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def turns.trap(rs: Md.Bytes(), +nf: Nat, +prog: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.trap{}, nf, prog) == Nt.End.trap{} : Nt.End}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def turns.memory(rs: Md.Bytes(), +nf: Nat, +prog: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.memory{}, nf, prog) == Nt.End.memory{} : Nt.End}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def turns.none(rs: Md.Bytes(), +nf: Nat, +prog: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.none{}, nf, prog) == Nt.End.none{} : Nt.End}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def turns.halt(rs: Md.Bytes(), +out: Re.Bs(), +nf: Nat, +prog: Nt.Program) ->
  {Nt.Program.turns(rs, Nt.Turn.halt{out}, nf, prog) == Nt.End.halt{Nil{}, out} : Nt.End}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

# Helper: status == Wd.num{2n} satisfies the 3 != premises of turn.after.run.none
def num2.ne(+n: Re.Nums, +c: U32, +hne: {U32.is_eq(2, c) == False{} : Bool},
  +xl: U32, +xh: U32, +hrw: Re.Is(n, Nt.Wd.num{2n}, xl, xh)) ->
  {U32.is_eq(xl, c) && U32.is_eq(xh, 0) == False{} : Bool}:
  +exl = Tu.num.re.lo(n, 2n, xl, xh, hrw)
  +exh = Tu.num.re.hi(n, 2n, xl, xh, hrw)
  %Equal.sym(U32, xl, 2, exl) : {U32.is_eq(_, c) && U32.is_eq(xh, 0) == False{} : Bool}
  %Equal.sym(U32, xh, 0, exh) : {U32.is_eq(2, c) && U32.is_eq(_, 0) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(2, c), False{}, hne) : {_ && True{} == False{} : Bool}
  {==}

def dup.block.pair(-A: Data, -B: Data, -C: Data, +a: A, +b: B, p: K.P2(C, C)) -> K.P2(K.P2(A, K.P2(B, C)), K.P2(A, K.P2(B, C))):
  (t1, t2) = p
  ((a, (b, t1)), (a, (b, t2)))

def dup.block(xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(xs, n, m, pc, kc)) -> K.P2(Bl.Block(xs, n, m, pc, kc), Bl.Block(xs, n, m, pc, kc)):
  match xs hb:
    case Nil{} Unit{}:
      (Unit{}, Unit{})
    case Con{Cd.Instr{o, x, y, e, d}, rest} Tuple{+c1, Tuple{+c2, tail}}:
      +at = U32.sub(kc, pc)
      +mx = Cd.Ref.mode(x, at)
      +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
      dup.block.pair(
        De.Code(De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc),
        De.Code(De.Link.words(Cd.Mode.words(mx, Cd.Mode.words(my, Nil{})), n, Nil{}), m, kc),
        Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(kc, Bl.Mode.consts(mx, my))),
        c1, c2, dup.block(rest, n, m, U32.add(pc, 4), U32.add(kc, Bl.Mode.consts(mx, my)), tail))

def with.dup.block(-R: Type, +xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  p: K.P2(Bl.Block(xs, n, m, pc, kc), Bl.Block(xs, n, m, pc, kc)),
  k: Bl.Block(xs, n, m, pc, kc) -> Bl.Block(xs, n, m, pc, kc) -> R) -> R:
  (b1, b2) = p
  k(b1, b2)

def block.cast(+xs: List<&2, Cd.Instr>, +n1: Re.Nums, +n2: Re.Nums, +m1: Mm.Buffers, +m2: Mm.Buffers,
  +pc1: U32, +pc2: U32, +kc1: U32, +kc2: U32,
  en: {n1 == n2 : Re.Nums}, em: {m1 == m2 : Mm.Buffers}, epc: {pc1 == pc2 : U32}, ekc: {kc1 == kc2 : U32},
  h: Bl.Block(xs, n1, m1, pc1, kc1)) -> Bl.Block(xs, n2, m2, pc2, kc2):
  %en : Bl.Block(xs, _, m2, pc2, kc2)
  %em : Bl.Block(xs, n1, _, pc2, kc2)
  %epc : Bl.Block(xs, n1, m1, _, kc2)
  %ekc : Bl.Block(xs, n1, m1, pc1, _)
  h

# Dispatch on status word w_st returned by Rt.run
def turn.after.run.read0(rd: Maybe<&2, Re.Bs()>, +bound: Nat, +nf: Nat, +c_src: Rp.Source,
  +n: Re.Nums, +top: Nat, +two: U32, +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg2: Md.Cfg, +m2: Mm.Buffers, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top), +hgs2: Li.Le(List.length(&2, Nt.Wd, gs2), 8n), +hpg2: Li.Le(1n, pg2),
  +hk_pre: L.Le(k_pre, b_pre), +hb_le: L.Le(Nat.add(b_pre, 9n), bound),
  +ecfg: {Md.Steps(k_pre, cfg0, most) == cfg2 : Md.Cfg},
  +hoat: OpenAllTrue(gs_0, oks_pre),
  +eturn: {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}) == Nt.Turn.read(rd, bs => Nt.Turn.halt{bs}) : Nt.Turn},
  erd: {Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)) == rd : Maybe<&2, Re.Bs()>},
  r5_2: Ov.Reads(m2, 0, 5, 0),
  +hinv2: Sp.Inv(n, top, two, Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}, [w_len, w_adr, Nt.Wd.num{0n}], Nil{}, bank, m2),
  hbl9: Bl.Block(Tu.Turn.tail(), n, m2, pc9, kc9),
  hat2: Aw.At(cfg2, m2, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_2, rs, qs)) ->
  SessionOut(bound, nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match rd erd eturn:
    case None{} _ et0:
      +prog = Rp.Source.program(c_src)
      (oks_pre, (hoat, Inl{Equal.trans(Nt.End,
        Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog),
        Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
        turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), Nt.Turn.wrong{}, nf, prog, et0),
        turns.wrong(rs, nf, prog))}))
    case Some{+out} erd0 et0:
      +prog = Rp.Source.program(c_src)
      with.halt(SessionOut(bound, nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most), 9n, cfg2, qs, out, most,
        Tu.turn.after.run.halt(n, top, two, ws2, gs2, pg2, U32.to_nat(most), Nil{}, w_len, w_adr, bank, out,
          cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, hpg2, erd0, r5_2, hinv2, hbl9, hat2),
        +k_h => hk_h => eh =>
          +e_end : {Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog) == Nt.End.halt{Nil{}, out} : Nt.End} =
            Equal.trans(Nt.End,
              Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog),
              Nt.Program.turns(rs, Nt.Turn.halt{out}, nf, prog), Nt.End.halt{Nil{}, out},
              turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), Nt.Turn.halt{out}, nf, prog, et0),
              turns.halt(rs, out, nf, prog))
          +e_pre : {End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)) == Nt.End.halt{List.reverse(&2, Re.Bs(), qs), out} : Nt.End} =
            Equal.trans(Nt.End,
              End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)),
              Nt.End.halt{List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Nil{}), out},
              Nt.End.halt{List.reverse(&2, Re.Bs(), qs), out},
              Equal.cong(Nt.End, Nt.End, e => End.prepend(qs, e),
                Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog),
                Nt.End.halt{Nil{}, out}, e_end),
              Equal.cong(Md.Bytes(), Nt.End, z => Nt.End.halt{z, out}, List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Nil{}), List.reverse(&2, Re.Bs(), qs),
                K.app.nil(Re.Bs(), List.reverse(&2, Re.Bs(), qs))))
          (oks_pre, (hoat, Inr{Inr{(Nat.add(k_pre, k_h),
            (K.le.trans(Nat.add(k_pre, k_h), Nat.add(b_pre, 9n), bound, le.add(k_pre, b_pre, k_h, 9n, hk_pre, hk_h), hb_le),
             Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_h), cfg0, most), Md.Steps(k_h, cfg2, most),
               Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)))},
               Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_h), cfg0, most), Md.Steps(k_h, Md.Steps(k_pre, cfg0, most), most), Md.Steps(k_h, cfg2, most),
                 Hs.steps.add(k_pre, k_h, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_h, c, most), Md.Steps(k_pre, cfg0, most), cfg2, ecfg)),
               Equal.trans(Md.Cfg, Md.Steps(k_h, cfg2, most), Md.Cfg.end{Sv.Spirv.Outcome.halt{List.reverse(&2, Re.Bs(), qs), out}},
                 Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)))},
                 eh,
                 Equal.cong(Nt.End, Md.Cfg, e => Md.Cfg.end{Ls.End.outcome(e)},
                   Nt.End.halt{List.reverse(&2, Re.Bs(), qs), out},
                   End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)),
                   Equal.sym(Nt.End,
                     End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)),
                     Nt.End.halt{List.reverse(&2, Re.Bs(), qs), out}, e_pre))))))}})))

def turn.after.run.read3.merge(+fb: Nat, +nf: Nat, +c_src: Rp.Source,
  +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +x: Re.Bs(), +r: Re.Bs(), +rest: Md.Bytes(), +q_out: Re.Bs(),
  +cfg0: Md.Cfg, +cfg3: Md.Cfg,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k03: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +hk03: L.Le(k03, TurnStepBound(fb)),
  +ec03: {Md.Steps(k03, cfg0, most) == cfg3 : Md.Cfg},
  +hgk02: Gr.GrantsKept(gs_0, gs_2), +hoat: OpenAllTrue(gs_0, oks_pre),
  et0: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_pre, tail)}) ==
     Nt.Turn.ask{q_out, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}} : Nt.Turn},
  res: SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(Con{r, rest}, fb), nf, Rp.Source.program(c_src), x, Con{r, rest}, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match res:
    case Tuple{+oks_r, Tuple{hoat_r, Inl{ew}}}:
      +prog = Rp.Source.program(c_src)
      +oks_all = List.append(&2, Bool, oks_pre, oks_r)
      +hoat_all = open_all_true.app(gs_0, gs_2, oks_pre, oks_r, hgk02, hoat, hoat_r)
      +et_step : {Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog) ==
                  Nt.End.after(q_out, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)) : Nt.End} =
        turns.of.turn(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}),
          Nt.Turn.ask{q_out, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}}, nf, prog, et0(oks_r))
      (oks_all, (hoat_all, Inl{Equal.trans(Nt.End,
        Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog),
        Nt.End.after(q_out, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)),
        Nt.End.wrong{}, et_step,
        Equal.cong(Nt.End, Nt.End, e => Nt.End.after(q_out, e),
          Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog), Nt.End.wrong{}, ew))}))
    case Tuple{+oks_r, Tuple{hoat_r, Inr{Inl{Tuple{em, Tuple{+k_r, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{hge_r, eon}}}}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +oks_all = List.append(&2, Bool, oks_pre, oks_r)
      +hoat_all = open_all_true.app(gs_0, gs_2, oks_pre, oks_r, hgk02, hoat, hoat_r)
      +et_step : {Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog) ==
                  Nt.End.after(q_out, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)) : Nt.End} =
        turns.of.turn(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}),
          Nt.Turn.ask{q_out, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}}, nf, prog, et0(oks_r))
      (oks_all, (hoat_all, Inr{Inl{(
        Equal.trans(Nt.End,
          Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog),
          Nt.End.after(q_out, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)),
          Nt.End.more{}, et_step,
          Equal.cong(Nt.End, Nt.End, e => Nt.End.after(q_out, e),
            Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog), Nt.End.more{}, em)),
        (Nat.add(k03, k_r), (vs_on, (mb_on, (b_on, (r_on, (le.add.l(nf, k03, k_r, hge_r),
          Equal.trans(Md.Cfg, Md.Steps(Nat.add(k03, k_r), cfg0, most), Md.Steps(k_r, cfg3, most), Md.Cfg.on{vs_on, mb_on, b_on, r_on},
            Equal.trans(Md.Cfg, Md.Steps(Nat.add(k03, k_r), cfg0, most), Md.Steps(k_r, Md.Steps(k03, cfg0, most), most), Md.Steps(k_r, cfg3, most),
              Hs.steps.add(k03, k_r, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_r, c, most), Md.Steps(k03, cfg0, most), cfg3, ec03)),
            eon))))))))}}))
    case Tuple{+oks_r, Tuple{hoat_r, Inr{Inr{Tuple{+k_r, Tuple{hk_r, edone}}}}}}:
      +prog = Rp.Source.program(c_src)
      +tb = TurnStepBound(fb)
      +oks_all = List.append(&2, Bool, oks_pre, oks_r)
      +hoat_all = open_all_true.app(gs_0, gs_2, oks_pre, oks_r, hgk02, hoat, hoat_r)
      +et_step : {Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog) ==
                  Nt.End.after(q_out, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)) : Nt.End} =
        turns.of.turn(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}),
          Nt.Turn.ask{q_out, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}}, nf, prog, et0(oks_r))
      +e_pre : {End.prepend(qs, Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog)) ==
                End.prepend(Con{q_out, qs}, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)) : Nt.End} =
        Equal.trans(Nt.End,
          End.prepend(qs, Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog)),
          End.prepend(qs, Nt.End.after(q_out, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog))),
          End.prepend(Con{q_out, qs}, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)),
          Equal.cong(Nt.End, Nt.End, e => End.prepend(qs, e),
            Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog),
            Nt.End.after(q_out, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)), et_step),
          end.prepend.after(q_out, qs, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)))
      (oks_all, (hoat_all, Inr{Inr{(Nat.add(k03, k_r),
        (le.add(k03, tb, k_r, TurnsBound(rest, fb), hk03, hk_r),
         Equal.trans(Md.Cfg, Md.Steps(Nat.add(k03, k_r), cfg0, most), Md.Steps(k_r, cfg3, most),
           Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog)))},
           Equal.trans(Md.Cfg, Md.Steps(Nat.add(k03, k_r), cfg0, most), Md.Steps(k_r, Md.Steps(k03, cfg0, most), most), Md.Steps(k_r, cfg3, most),
             Hs.steps.add(k03, k_r, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_r, c, most), Md.Steps(k03, cfg0, most), cfg3, ec03)),
           Equal.trans(Md.Cfg, Md.Steps(k_r, cfg3, most),
             Md.Cfg.end{Ls.End.outcome(End.prepend(Con{q_out, qs}, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)))},
             Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog)))},
             edone,
             Equal.cong(Nt.End, Md.Cfg, e => Md.Cfg.end{Ls.End.outcome(e)},
               End.prepend(Con{q_out, qs}, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)),
               End.prepend(qs, Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog)),
               Equal.sym(Nt.End,
                 End.prepend(qs, Nt.Program.turns(Con{r, rest}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_all}), nf, prog)),
                 End.prepend(Con{q_out, qs}, Nt.Program.turns(rest, Nt.Program.turn(nf, prog, r, Nt.State{ws2, gs2, pg2, U32.to_nat(most), oks_r}), nf, prog)), e_pre))))))}}))

def turn.after.run.read3.cont(rs: Md.Bytes(), +fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +at_turn: U32,
  +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +bank: Bool, +x: Re.Bs(), +q_out: Re.Bs(),
  +cfg0: Md.Cfg, +cfg3: Md.Cfg, +m3: Mm.Buffers,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k03: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +hk03: L.Le(k03, TurnStepBound(fb)),
  +ec03: {Md.Steps(k03, cfg0, most) == cfg3 : Md.Cfg},
  +hgk02: Gr.GrantsKept(gs_0, gs_2), +hoat: OpenAllTrue(gs_0, oks_pre),
  +henv3: ProgEnv(c_src, ds, top, ps, ls, m3),
  hbl_turn3: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  +hsi3: StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most),
  r5_3: Ov.Reads(m3, 0, 5, 0),
  +hinv3: Sp.Inv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}, Nil{}, Nil{}, Bool.not(bank), m3),
  et0: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_pre, tail)}) ==
     Nt.Turn.ask{q_out, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}} : Nt.Turn},
  hat3: Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, rs, Con{q_out, qs}),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out2: Re.Bs() -> @+m_n: Mm.Buffers -> @+cfg_n: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m_n) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m_n, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) ->
    StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m_n, most) ->
    Aw.At(cfg_n, m_n, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out2, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg_n, gs_2, Con{q_out2, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match rs et0 hat3 next_turn:
    case Nil{} et0_0 hat3_0 _:
      +prog = Rp.Source.program(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      with.yield(SessionOut(TurnsBound(Nil{}, fb), nf, prog, x, Nil{}, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most),
        3n, cfg3, Con{q_out, qs}, most,
        Tu.turn.yield(Re.Nums{ps, Lk.Labels.trie(ls)}, top, two, Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}, Bool.not(bank),
          cfg3, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), 4294967295, gs_2, Con{q_out, qs}, most, r5_3, hinv3, hbl_turn3, hat3_0),
        +k_y => hk_y => ey =>
          +et_nil : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}) == Nt.Turn.ask{q_out, Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}} : Nt.Turn} =
            (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.ask{q_out, Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}} : Nt.Turn}; et0_0(Nil{}))
          +e_end : {Nt.Program.turns(Nil{}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog) == Nt.End.yield{[q_out]} : Nt.End} =
            turns.of.turn(Nil{}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), Nt.Turn.ask{q_out, Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}}, nf, prog, et_nil)
          +e_pre : {End.prepend(qs, Nt.Program.turns(Nil{}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)) == Nt.End.yield{List.reverse(&2, Re.Bs(), Con{q_out, qs})} : Nt.End} =
            Equal.trans(Nt.End,
              End.prepend(qs, Nt.Program.turns(Nil{}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)),
              Nt.End.yield{List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q_out])},
              Nt.End.yield{List.reverse(&2, Re.Bs(), Con{q_out, qs})},
              Equal.cong(Nt.End, Nt.End, e => End.prepend(qs, e),
                Nt.Program.turns(Nil{}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog),
                Nt.End.yield{[q_out]}, e_end),
              Equal.cong(Md.Bytes(), Nt.End, z => Nt.End.yield{z},
                List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q_out]),
                List.reverse(&2, Re.Bs(), Con{q_out, qs}),
                Equal.trans(Md.Bytes(), List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q_out]),
                  List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), Con{q_out, qs}), Nil{}),
                  List.reverse(&2, Re.Bs(), Con{q_out, qs}),
                  rev.con.app(q_out, qs, Nil{}), K.app.nil(Re.Bs(), List.reverse(&2, Re.Bs(), Con{q_out, qs})))))
          (oks_pre, (hoat, Inr{Inr{(Nat.add(k03, k_y),
            (le.add(k03, tb, k_y, 3n, hk03, hk_y),
             Equal.trans(Md.Cfg, Md.Steps(Nat.add(k03, k_y), cfg0, most), Md.Steps(k_y, cfg3, most),
               Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(Nil{}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)))},
               Equal.trans(Md.Cfg, Md.Steps(Nat.add(k03, k_y), cfg0, most), Md.Steps(k_y, Md.Steps(k03, cfg0, most), most), Md.Steps(k_y, cfg3, most),
                 Hs.steps.add(k03, k_y, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_y, c, most), Md.Steps(k03, cfg0, most), cfg3, ec03)),
               Equal.trans(Md.Cfg, Md.Steps(k_y, cfg3, most), Md.Cfg.end{Sv.Spirv.Outcome.yield{List.reverse(&2, Re.Bs(), Con{q_out, qs})}},
                 Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(Nil{}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)))},
                 ey,
                 Equal.cong(Nt.End, Md.Cfg, e => Md.Cfg.end{Ls.End.outcome(e)},
                   Nt.End.yield{List.reverse(&2, Re.Bs(), Con{q_out, qs})},
                   End.prepend(qs, Nt.Program.turns(Nil{}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)),
                   Equal.sym(Nt.End,
                     End.prepend(qs, Nt.Program.turns(Nil{}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)),
                     Nt.End.yield{List.reverse(&2, Re.Bs(), Con{q_out, qs})}, e_pre))))))}})))
    case Con{+r, +rest} et0_1 hat3_1 nt1:
      turn.after.run.read3.merge(fb, nf, c_src, ws2, gs2, pg2, x, r, rest, q_out, cfg0, cfg3,
        gs_0, gs_2, qs, most, k03, oks_pre, ws_0, gs_0_r, pg_0, hk03, ec03, hgk02, hoat, et0_1,
        nt1(r)(rest)(q_out)(m3)(cfg3)({==})(henv3)(hbl_turn3)(hsi3)(hat3_1))

def turn.after.run.read3(rd: Maybe<&2, Re.Bs()>, +fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +at_turn: U32,
  +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg2: Md.Cfg, +m2: Mm.Buffers, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top), +hgs2: Li.Le(List.length(&2, Nt.Wd, gs2), 8n), +hpg2: Li.Le(1n, pg2),
  +hpl_turn: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
  hbl_turn: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m2, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, 15n), TurnStepBound(fb)),
  +ecfg: {Md.Steps(k_pre, cfg0, most) == cfg2 : Md.Cfg},
  +hgk02: Gr.GrantsKept(gs_0, gs_2), +hoat: OpenAllTrue(gs_0, oks_pre),
  +fz2: Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at())))),
  +sb1_2: Gr.SizeBound(m2, 1, most), +sb2_2: Gr.SizeBound(m2, 2, most),
  +henv2: ProgEnv(c_src, ds, top, ps, ls, m2),
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_pre, tail)}) ==
     Nt.Turn.read(rd, bs => Nt.Turn.ask{bs, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}}) : Nt.Turn},
  erd: {Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)) == rd : Maybe<&2, Re.Bs()>},
  r5_2: Ov.Reads(m2, 0, 5, 0),
  +hinv2: Sp.Inv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}, [w_len, w_adr, Nt.Wd.num{3n}], Nil{}, bank, m2),
  hbl9: Bl.Block(Tu.Turn.tail(), Re.Nums{ps, Lk.Labels.trie(ls)}, m2, pc9, kc9),
  hat2: Aw.At(cfg2, m2, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, rs, qs),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+m3: Mm.Buffers -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) ->
    StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match rd erd eturn:
    case None{} _ et0:
      +prog = Rp.Source.program(c_src)
      +et_nil : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}) == Nt.Turn.wrong{} : Nt.Turn} =
        (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.wrong{} : Nt.Turn}; et0(Nil{}))
      (oks_pre, (hoat, Inl{Equal.trans(Nt.End,
        Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog),
        Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
        turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), Nt.Turn.wrong{}, nf, prog, et_nil),
        turns.wrong(rs, nf, prog))}))
    case Some{+q_out} erd0 et0:
      +prog = Rp.Source.program(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      with.ask(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most),
        15n, n, top, two, at_turn, bank, Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}, q_out, cfg2, m2, 4294967295, gs_2, rs, qs, most,
        Tu.turn.after.run.ask(Re.Nums{ps, Lk.Labels.trie(ls)}, top, two, at_turn, ws2, gs2, pg2, U32.to_nat(most), Nil{}, w_len, w_adr, bank, q_out,
          cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, hpg2, hpl_turn, erd0, r5_2, hinv2, hbl9, hat2),
        +k_a => +m3 => hk_a => +s3_a => +sm_a => +r5_3 => +hinv3 => hat3 =>
          +k03 = Nat.add(k_pre, k_a)
          +hk03 : L.Le(k03, tb) = K.le.trans(k03, Nat.add(b_pre, 15n), tb, le.add(k_pre, b_pre, k_a, 15n, hk_pre, hk_a), hbp_le)
          +ec03 : {Md.Steps(k03, cfg0, most) == Md.Steps(k_a, cfg2, most) : Md.Cfg} =
            Equal.trans(Md.Cfg, Md.Steps(k03, cfg0, most), Md.Steps(k_a, Md.Steps(k_pre, cfg0, most), most), Md.Steps(k_a, cfg2, most),
              Hs.steps.add(k_pre, k_a, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_a, c, most), Md.Steps(k_pre, cfg0, most), cfg2, ecfg))
          hbl_turn3 = Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m2, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_a, hbl_turn)
          +hsi3 = state_inv.same_mem(n, top, two, ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m2, m3, most, sm_a, fz2, sb1_2, sb2_2, hpg2, hgs2, hinv3, r5_3)
          turn.after.run.read3.cont(rs, fb, nf, c_src, ds, top, ps, ls, at_turn, ws2, gs2, pg2, bank, x, q_out,
            cfg0, Md.Steps(k_a, cfg2, most), m3, gs_0, gs_2, qs, most, k03, oks_pre, ws_0, gs_0_r, pg_0,
            hk03, ec03, hgk02, hoat, prog_env.same3(c_src, ds, top, ps, ls, m2, m3, s3_a, henv2), hbl_turn3, hsi3, r5_3, hinv3, et0, hat3, next_turn))

def turn.after.run.wrong(+fb: Nat, +nf: Nat, +c_src: Rp.Source, +x: Re.Bs(), +rs: Md.Bytes(),
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +cfg0: Md.Cfg, +gs_0: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +oks_pre: List<&2, Bool>, +hoat: OpenAllTrue(gs_0, oks_pre),
  et0: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_pre, tail)}) == Nt.Turn.wrong{} : Nt.Turn}) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  +prog = Rp.Source.program(c_src)
  +et_nil : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}) == Nt.Turn.wrong{} : Nt.Turn} =
    (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.wrong{} : Nt.Turn}; et0(Nil{}))
  (oks_pre, (hoat, Inl{Equal.trans(Nt.End,
    Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog),
    Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
    turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), Nt.Turn.wrong{}, nf, prog, et_nil),
    turns.wrong(rs, nf, prog))}))

def turn.after.run.dispatch(w_st: Nt.Wd, +fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +at_turn: U32,
  +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg2: Md.Cfg, +m2: Mm.Buffers, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top), +hgs2: Li.Le(List.length(&2, Nt.Wd, gs2), 8n), +hpg2: Li.Le(1n, pg2),
  +hpl_turn: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
  hbl_turn: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m2, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, 15n), TurnStepBound(fb)),
  +ecfg: {Md.Steps(k_pre, cfg0, most) == cfg2 : Md.Cfg},
  +hgk02: Gr.GrantsKept(gs_0, gs_2), +hoat: OpenAllTrue(gs_0, oks_pre),
  +fz2: Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at())))),
  +sb1_2: Gr.SizeBound(m2, 1, most), +sb2_2: Gr.SizeBound(m2, 2, most),
  +henv2: ProgEnv(c_src, ds, top, ps, ls, m2),
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_pre, tail)}) ==
     Nt.Turn.status(w_st, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}) : Nt.Turn},
  r5_2: Ov.Reads(m2, 0, 5, 0),
  hinv2: Sp.Inv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}, [w_len, w_adr, w_st], Nil{}, bank, m2),
  hbl9: Bl.Block(Tu.Turn.tail(), Re.Nums{ps, Lk.Labels.trie(ls)}, m2, pc9, kc9),
  hat2: Aw.At(cfg2, m2, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, rs, qs),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+m3: Mm.Buffers -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) ->
    StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match w_st eturn hinv2:
    case Nt.Wd.num{0n} et0 hi0:
      +prog = Rp.Source.program(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      +et_nil : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}) == Nt.Turn.read(Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)), bs => Nt.Turn.halt{bs}) : Nt.Turn} =
        (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.read(Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)), bs => Nt.Turn.halt{bs}) : Nt.Turn}; et0(Nil{}))
      +hb9 : L.Le(Nat.add(b_pre, 9n), TurnsBound(rs, fb)) =
        K.le.trans(Nat.add(b_pre, 9n), tb, TurnsBound(rs, fb),
          K.le.trans(Nat.add(b_pre, 9n), Nat.add(b_pre, 15n), tb, le.add(b_pre, b_pre, 9n, 15n, K.le.refl(b_pre), {==}), hbp_le), htb_le)
      turn.after.run.read0(Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)), TurnsBound(rs, fb), nf, c_src,
        Re.Nums{ps, Lk.Labels.trie(ls)}, top, two, ws2, gs2, pg2, w_len, w_adr, bank, x, rs, cfg0, cfg2, m2, pc9, kc9, gs_0, gs_2, qs, most,
        k_pre, b_pre, oks_pre, ws_0, gs_0_r, pg_0, htop5, hgs2, hpg2, hk_pre, hb9, ecfg, hoat, et_nil, {==}, r5_2, hi0, hbl9, hat2)
    case Nt.Wd.num{1n} et0 hi0:
      +prog = Rp.Source.program(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      with.oom(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most),
        11n, cfg2, most,
        Tu.turn.after.run.oom(Re.Nums{ps, Lk.Labels.trie(ls)}, top, two, ws2, gs2, pg2, U32.to_nat(most), Nil{}, w_len, w_adr, bank,
          cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, hpg2, r5_2, hi0, hbl9, hat2),
        +k_o => hk_o => eo =>
          +et_nil : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}) == Nt.Turn.memory{} : Nt.Turn} =
            (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.memory{} : Nt.Turn}; et0(Nil{}))
          +e_end = Equal.trans(Nt.End,
            Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog),
            Nt.Program.turns(rs, Nt.Turn.memory{}, nf, prog), Nt.End.memory{},
            turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), Nt.Turn.memory{}, nf, prog, et_nil),
            turns.memory(rs, nf, prog))
          +hb11 : L.Le(Nat.add(b_pre, 11n), TurnsBound(rs, fb)) =
            K.le.trans(Nat.add(b_pre, 11n), tb, TurnsBound(rs, fb),
              K.le.trans(Nat.add(b_pre, 11n), Nat.add(b_pre, 15n), tb, le.add(b_pre, b_pre, 11n, 15n, K.le.refl(b_pre), {==}), hbp_le), htb_le)
          (oks_pre, (hoat, Inr{Inr{(Nat.add(k_pre, k_o),
            (K.le.trans(Nat.add(k_pre, k_o), Nat.add(b_pre, 11n), TurnsBound(rs, fb), le.add(k_pre, b_pre, k_o, 11n, hk_pre, hk_o), hb11),
             Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_o), cfg0, most), Md.Steps(k_o, cfg2, most),
               Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)))},
               Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_o), cfg0, most), Md.Steps(k_o, Md.Steps(k_pre, cfg0, most), most), Md.Steps(k_o, cfg2, most),
                 Hs.steps.add(k_pre, k_o, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_o, c, most), Md.Steps(k_pre, cfg0, most), cfg2, ecfg)),
               Equal.trans(Md.Cfg, Md.Steps(k_o, cfg2, most), Md.Cfg.end{Sv.Spirv.Outcome.out_of_memory{}},
                 Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)))},
                 eo,
                 Equal.cong(Nt.End, Md.Cfg, e => Md.Cfg.end{Ls.End.outcome(End.prepend(qs, e))}, Nt.End.memory{},
                   Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog),
                   Equal.sym(Nt.End, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog), Nt.End.memory{}, e_end))))))}})))
    case Nt.Wd.num{2n} et0 hi0:
      +prog = Rp.Source.program(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      with.trap(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most),
        13n, cfg2, most,
        Tu.turn.after.run.none(Re.Nums{ps, Lk.Labels.trie(ls)}, top, two, ws2, gs2, pg2, U32.to_nat(most), Nil{}, w_len, w_adr, Nt.Wd.num{2n}, bank,
          cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, hpg2,
          +xl => +xh => +hrw => num2.ne(Re.Nums{ps, Lk.Labels.trie(ls)}, 0, {==}, xl, xh, hrw),
          +xl => +xh => +hrw => num2.ne(Re.Nums{ps, Lk.Labels.trie(ls)}, 1, {==}, xl, xh, hrw),
          +xl => +xh => +hrw => num2.ne(Re.Nums{ps, Lk.Labels.trie(ls)}, 3, {==}, xl, xh, hrw),
          r5_2, hi0, hbl9, hat2),
        +k_n => hk_n => en =>
          +et_nil : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}) == Nt.Turn.none{} : Nt.Turn} =
            (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.none{} : Nt.Turn}; et0(Nil{}))
          +e_end = Equal.trans(Nt.End,
            Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog),
            Nt.Program.turns(rs, Nt.Turn.none{}, nf, prog), Nt.End.none{},
            turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), Nt.Turn.none{}, nf, prog, et_nil),
            turns.none(rs, nf, prog))
          +hb13 : L.Le(Nat.add(b_pre, 13n), TurnsBound(rs, fb)) =
            K.le.trans(Nat.add(b_pre, 13n), tb, TurnsBound(rs, fb),
              K.le.trans(Nat.add(b_pre, 13n), Nat.add(b_pre, 15n), tb, le.add(b_pre, b_pre, 13n, 15n, K.le.refl(b_pre), {==}), hbp_le), htb_le)
          (oks_pre, (hoat, Inr{Inr{(Nat.add(k_pre, k_n),
            (K.le.trans(Nat.add(k_pre, k_n), Nat.add(b_pre, 13n), TurnsBound(rs, fb), le.add(k_pre, b_pre, k_n, 13n, hk_pre, hk_n), hb13),
             Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_n), cfg0, most), Md.Steps(k_n, cfg2, most),
               Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)))},
               Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_n), cfg0, most), Md.Steps(k_n, Md.Steps(k_pre, cfg0, most), most), Md.Steps(k_n, cfg2, most),
                 Hs.steps.add(k_pre, k_n, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_n, c, most), Md.Steps(k_pre, cfg0, most), cfg2, ecfg)),
               Equal.trans(Md.Cfg, Md.Steps(k_n, cfg2, most), Md.Cfg.end{Sv.Spirv.Outcome.no_result{}},
                 Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog)))},
                 en,
                 Equal.cong(Nt.End, Md.Cfg, e => Md.Cfg.end{Ls.End.outcome(End.prepend(qs, e))}, Nt.End.none{},
                   Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog),
                   Equal.sym(Nt.End, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), nf, prog), Nt.End.none{}, e_end))))))}})))
    case Nt.Wd.num{3n} et0 hi0:
      turn.after.run.read3(Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)), fb, nf, c_src, ds, top, ps, ls, at_turn,
        ws2, gs2, pg2, w_len, w_adr, bank, x, rs, cfg0, cfg2, m2, pc9, kc9, gs_0, gs_2, qs, most,
        k_pre, b_pre, oks_pre, ws_0, gs_0_r, pg_0, htop5, hgs2, hpg2, hpl_turn, hbl_turn, hk_pre, hbp_le, ecfg,
        hgk02, hoat, fz2, sb1_2, sb2_2, henv2, et0, {==}, r5_2, hi0, hbl9, hat2, next_turn)
    case Nt.Wd.num{4n+_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.ptr{_, _, _, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.ctor{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.odd{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.lab{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.rfl{} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.opq{} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.nil{} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.nat{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.word{_, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.u32{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.fun{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.exp{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.none{} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.hdr{_, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.fwd{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.adr{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.arr{_, _, _, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.flat{_, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.slot{_, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.raw{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)

# Handling Rt.run's CallOut
def turn.after.run.call(+fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +at_turn: U32,
  +body_run: Nt.Ins, +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat,
  +a0: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg_r: Md.Cfg, +m_r: Mm.Buffers, +pc8: U32, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_1: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_1: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top),
  +hpl_turn: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
  hbl_turn_r: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m_r, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  hbl9_r: Bl.Block(Tu.Turn.tail(), Re.Nums{ps, Lk.Labels.trie(ls)}, m_r, pc9, kc9),
  +epc9: {U32.add(pc8, 4) == pc9 : U32},
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(Nat.add(b_pre, fb), 15n), TurnStepBound(fb)),
  +ecfg: {Md.Steps(k_pre, cfg0, most) == cfg_r : Md.Cfg},
  +hgk01: Gr.GrantsKept(gs_0, gs_1), +hoat1: OpenAllTrue(gs_0, oks_1),
  +henv_r: ProgEnv(c_src, ds, top, ps, ls, m_r),
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}) ==
     Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
       Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), tail}, Program.funs(c_src)), st => t3 => Nt.Turn.status(st, t3)) : Nt.Turn},
  hcall: CallOut(fb, nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)),
    bank, pc8, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}], [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}],
    Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, Program.funs(c_src), cfg_r, m_r, gs_1, rs, qs, most),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+ws2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+m3: Mm.Buffers -> @+gs_2: List<&2, Maybe<&2, Nat>> -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) ->
    StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match hcall:
    case Tuple{+oks_2, Inl{Tuple{hoat2, ew}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +et_w : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.wrong{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}),
          Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), st => t3 => Nt.Turn.status(st, t3)),
          Nt.Turn.wrong{}, eturn(oks_2),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)),
            Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), Nt.Res.wrong{}, ew))
      (oks_12, (open_all_true.app(gs_0, gs_1, oks_1, oks_2, hgk01, hoat1, hoat2),
        Inl{Equal.trans(Nt.End,
          Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog),
          Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
          turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), Nt.Turn.wrong{}, nf, prog, et_w),
          turns.wrong(rs, nf, prog))}))
    case Tuple{+oks_2, Inr{Inl{Tuple{hoat2, Tuple{em, Tuple{+k_m, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{hge_m, eon}}}}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +et_m : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.more{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}),
          Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), st => t3 => Nt.Turn.status(st, t3)),
          Nt.Turn.more{}, eturn(oks_2),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)),
            Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), Nt.Res.more{}, em))
      (oks_12, (open_all_true.app(gs_0, gs_1, oks_1, oks_2, hgk01, hoat1, hoat2),
        Inr{Inl{(
          Equal.trans(Nt.End,
            Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog),
            Nt.Program.turns(rs, Nt.Turn.more{}, nf, prog), Nt.End.more{},
            turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), Nt.Turn.more{}, nf, prog, et_m),
            turns.more(rs, nf, prog)),
          (Nat.add(k_pre, k_m), (vs_on, (mb_on, (b_on, (r_on, (le.add.l(nf, k_pre, k_m, hge_m),
            Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_m), cfg0, most), Md.Steps(k_m, cfg_r, most), Md.Cfg.on{vs_on, mb_on, b_on, r_on},
              Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_m), cfg0, most), Md.Steps(k_m, Md.Steps(k_pre, cfg0, most), most), Md.Steps(k_m, cfg_r, most),
                Hs.steps.add(k_pre, k_m, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_m, c, most), Md.Steps(k_pre, cfg0, most), cfg_r, ecfg)),
              eon))))))))}}))
    case Tuple{+oks_2, Inr{Inr{Inl{Tuple{hoat2, Tuple{etrap, Tuple{+k_t, Tuple{hk_t, et_cfg}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +et_tr : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.trap{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}),
          Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), st => t3 => Nt.Turn.status(st, t3)),
          Nt.Turn.trap{}, eturn(oks_2),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)),
            Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), Nt.Res.trap{}, etrap))
      +e_end = Equal.trans(Nt.End,
        Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog),
        Nt.Program.turns(rs, Nt.Turn.trap{}, nf, prog), Nt.End.trap{},
        turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), Nt.Turn.trap{}, nf, prog, et_tr),
        turns.trap(rs, nf, prog))
      +hb_tr : L.Le(Nat.add(b_pre, fb), TurnsBound(rs, fb)) =
        K.le.trans(Nat.add(b_pre, fb), tb, TurnsBound(rs, fb),
          K.le.trans(Nat.add(b_pre, fb), Nat.add(Nat.add(b_pre, fb), 15n), tb,
            le.add.r(Nat.add(b_pre, fb), Nat.add(b_pre, fb), 15n, K.le.refl(Nat.add(b_pre, fb))), hbp_le), htb_le)
      (oks_12, (open_all_true.app(gs_0, gs_1, oks_1, oks_2, hgk01, hoat1, hoat2),
        Inr{Inr{(Nat.add(k_pre, k_t),
          (K.le.trans(Nat.add(k_pre, k_t), Nat.add(b_pre, fb), TurnsBound(rs, fb),
             le.add(k_pre, b_pre, k_t, fb, hk_pre, hk_t), hb_tr),
           Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_t), cfg0, most), Md.Steps(k_t, cfg_r, most),
             Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog)))},
             Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_t), cfg0, most), Md.Steps(k_t, Md.Steps(k_pre, cfg0, most), most), Md.Steps(k_t, cfg_r, most),
               Hs.steps.add(k_pre, k_t, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_t, c, most), Md.Steps(k_pre, cfg0, most), cfg_r, ecfg)),
             Equal.trans(Md.Cfg, Md.Steps(k_t, cfg_r, most), Md.Cfg.end{Sv.Spirv.Outcome.no_result{}},
               Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog)))},
               et_cfg,
               Equal.cong(Nt.End, Md.Cfg, e => Md.Cfg.end{Ls.End.outcome(End.prepend(qs, e))}, Nt.End.trap{},
                 Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog),
                 Equal.sym(Nt.End, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog), Nt.End.trap{}, e_end))))))}}))
    case Tuple{+oks_2, Inr{Inr{Inr{Tuple{+w_st, Tuple{+ws2, Tuple{+gs2, Tuple{+pg2, Tuple{+k_r, Tuple{+m2, Tuple{+gs_2,
      Tuple{Tuple{hk_r, Tuple{hgk12, Tuple{hoat2, Tuple{+s3_r, Tuple{+hsi2, hat2_0}}}}}, f_run_eq}}}}}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +vs2 = Nt.Wds.snoc([Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], w_st)
      +hinv2 = state_inv.inv(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +r5_2 = state_inv.r5(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +fz2 = state_inv.fz(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +sb1_2 = state_inv.sb1(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +sb2_2 = state_inv.sb2(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +hpg2 = state_inv.pg1(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +hgs2 = state_inv.gs(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +k_all = Nat.add(k_pre, k_r)
      +b_all = Nat.add(b_pre, fb)
      +ec_all : {Md.Steps(k_all, cfg0, most) == Md.Steps(k_r, cfg_r, most) : Md.Cfg} =
        Equal.trans(Md.Cfg, Md.Steps(k_all, cfg0, most), Md.Steps(k_r, Md.Steps(k_pre, cfg0, most), most), Md.Steps(k_r, cfg_r, most),
          Hs.steps.add(k_pre, k_r, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_r, c, most), Md.Steps(k_pre, cfg0, most), cfg_r, ecfg))
      +hat2 : Aw.At(Md.Steps(k_r, cfg_r, most), m2, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_2, rs, qs) =
        (%epc9 : Aw.At(Md.Steps(k_r, cfg_r, most), m2, _, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_2, rs, qs); hat2_0)
      turn.after.run.dispatch(w_st, fb, nf, c_src, ds, top, ps, ls, at_turn, ws2, gs2, pg2,
        Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}, bank, x, rs,
        cfg0, Md.Steps(k_r, cfg_r, most), m2, pc9, kc9, gs_0, gs_2, qs, most,
        k_all, b_all, oks_12, ws_0, gs_0_r, pg_0, htop5, hgs2, hpg2, hpl_turn,
        Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m_r, m2, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_r, hbl_turn_r),
        le.add(k_pre, b_pre, k_r, fb, hk_pre, hk_r), hbp_le, ec_all,
        grants.kept.trans(gs_0, gs_1, gs_2, hgk01, hgk12), open_all_true.app(gs_0, gs_1, oks_1, oks_2, hgk01, hoat1, hoat2),
        fz2, sb1_2, sb2_2, prog_env.same3(c_src, ds, top, ps, ls, m_r, m2, s3_r, henv_r),
        +tail => Equal.trans(Nt.Turn,
          Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_12, tail)}),
          Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, List.append(&2, Bool, oks_2, tail))}),
          Nt.Turn.status(w_st, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}),
          Equal.cong(List<&2, Bool>, Nt.Turn, o => Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), o}),
            List.append(&2, Bool, oks_12, tail), List.append(&2, Bool, oks_1, List.append(&2, Bool, oks_2, tail)), K.app.assoc(Bool, oks_1, oks_2, tail)),
          Equal.trans(Nt.Turn,
            Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, List.append(&2, Bool, oks_2, tail))}),
            Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), List.append(&2, Bool, oks_2, tail)}, fs), st => t3 => Nt.Turn.status(st, t3)),
            Nt.Turn.status(w_st, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}),
            eturn(List.append(&2, Bool, oks_2, tail)),
            Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)),
              Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), List.append(&2, Bool, oks_2, tail)}, fs),
              Nt.Res.ret{w_st, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}}, f_run_eq(tail)))),
        r5_2, hinv2, Bl.block.same3(Tu.Turn.tail(), Re.Nums{ps, Lk.Labels.trie(ls)}, m_r, m2, pc9, kc9, s3_r, hbl9_r), hat2,
        +r => +rest => +q_out => +m3 => +cfg3 => +ers => he3 => hb3 => hs3 => ha3 =>
          next_turn(r)(rest)(q_out)(ws2)(gs2)(pg2)(m3)(gs_2)(cfg3)(ers)(he3)(hb3)(hs3)(ha3))

# Helper: splitting `Nat.is_lt(1n, a) && Mem.has_bytes(a, len, pg1)` after Rt.alloc returns Wd.adr{a}
def gt1.split(a: Nat, h: {Nat.is_lt(1n, a) == True{} : Bool}) -> Sigma<&2, &2, Nat, a0 => {a == 2n+a0 : Nat}>:
  match a h:
    case 0n hf:
      K.ff(Sigma<&2, &2, Nat, a0 => {0n == 2n+a0 : Nat}>, hf)
    case 1n hf:
      K.ff(Sigma<&2, &2, Nat, a0 => {1n == 2n+a0 : Nat}>, hf)
    case 2n+(+a0) _:
      (a0, {==})

def turn.after.alloc.write(ok: Bool, +fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_run: ExecFn(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +at_turn: U32, +at_run: U32, +body_run: Nt.Ins,
  +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat, +a: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg1: Md.Cfg, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_1: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_1: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_turn: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
  +hpl_run: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_run: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  hbl_turn1: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  hbl3_1: Bl.Block(Tu.Turn.xs3(), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, pc3, kc3),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), TurnStepBound(fb)),
  +ecfg: {Md.Steps(k_pre, cfg0, most) == cfg1 : Md.Cfg},
  +hgk01: Gr.GrantsKept(gs_0, gs_1), +hoat1: OpenAllTrue(gs_0, oks_1),
  +henv1: ProgEnv(c_src, ds, top, ps, ls, m1),
  eok: {Nat.is_lt(1n, a) && Nt.Mem.has_bytes(a, List.length(&2, Word(8n), x), pg1) == ok : Bool},
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}) ==
     Nt.Turn.state(Nt.State.write.if(ok, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, a), gs1, pg1, U32.to_nat(most), tail}),
       t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3))) : Nt.Turn},
  +hsi1: StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws1, gs1, pg1, U32.to_nat(most), [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{a}], Nil{}, bank, m1, most),
  hat1: Aw.At(cfg1, m1, pc3, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_1,
    Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+ws2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+m3: Mm.Buffers -> @+gs_2: List<&2, Maybe<&2, Nat>> -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) ->
    StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match ok eok eturn:
    case False{} _ et0:
      +prog = Rp.Source.program(c_src)
      +et_nil : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}) == Nt.Turn.wrong{} : Nt.Turn} =
        (%K.app.nil(Bool, oks_1) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.wrong{} : Nt.Turn}; et0(Nil{}))
      (oks_1, (hoat1, Inl{Equal.trans(Nt.End,
        Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog),
        Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
        turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), Nt.Turn.wrong{}, nf, prog, et_nil),
        turns.wrong(rs, nf, prog))}))
    case True{} +eok_t et0:
      (+hinv1_0, (r5_1, (+fz1, (+sb1_1, (+sb2_1, (+hpg1, _)))))) = hsi1
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +hgs1 = state_inv.gs(n, top, two, ws1, gs1, pg1, U32.to_nat(most), [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{a}], Nil{}, bank, m1, most, hsi1)
      +hgt1 = K.and.l(Nat.is_lt(1n, a), Nt.Mem.has_bytes(a, List.length(&2, Word(8n), x), pg1), eok_t)
      +hhb0 = K.and.r(Nat.is_lt(1n, a), Nt.Mem.has_bytes(a, List.length(&2, Word(8n), x), pg1), eok_t)
      with.gt1(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most),
        a, gt1.split(a, hgt1),
        +a0 => +ea =>
          +hhb : {Nt.Mem.has_bytes(2n+a0, List.length(&2, Word(8n), x), pg1) == True{} : Bool} = (%ea : {Nt.Mem.has_bytes(_, List.length(&2, Word(8n), x), pg1) == True{} : Bool}; hhb0)
          +hinv1 : Sp.Inv(n, top, two, Nt.State{ws1, gs1, pg1, U32.to_nat(most), Nil{}}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m1) =
            (%ea : Sp.Inv(n, top, two, Nt.State{ws1, gs1, pg1, U32.to_nat(most), Nil{}}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{_}], Nil{}, bank, m1); hinv1_0)
          +pc8 = U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4)
          +kc8 = U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0)
          +pc9 = U32.add(pc8, 4)
          +kc9 = U32.add(kc8, 2)
          hbl3_1n = block.cast(Tu.Turn.xs3(), Re.Nums{ps, Lk.Labels.trie(ls)}, n, m1, m1, pc3, pc3, kc3, kc3, {==}, {==}, {==}, {==}, hbl3_1)
          with.dup.block(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most),
            Tu.Turn.xs3(), n, m1, pc3, kc3, dup.block(Tu.Turn.xs3(), n, m1, pc3, kc3, hbl3_1n),
            hbl3_a1 => hbl3_bc =>
              with.dup.block(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most),
                Tu.Turn.xs3(), n, m1, pc3, kc3, dup.block(Tu.Turn.xs3(), n, m1, pc3, kc3, hbl3_bc),
                hbl3_b1 => hbl3_c1 =>
                  hbl8_1 = block.cast(Tu.Turn.xs8(), n, n, m1, m1,
                    U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4), pc8,
                    U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0), kc8,
                    {==}, {==}, {==}, {==}, Tu.turn.bl.s3to8(n, m1, pc3, kc3, hbl3_a1))
                  hbl9_1 = block.cast(Tu.Turn.tail(), n, Re.Nums{ps, Lk.Labels.trie(ls)}, m1, m1,
                    U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4), 4), pc9,
                    U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0), 2), kc9,
                    {==}, {==}, {==}, {==}, Tu.turn.bl.s3to9(n, m1, pc3, kc3, hbl3_b1))
                  +hvc_run = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (htop5, Unit{}), {==})
                  Tu.turn.to.run.cps(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most),
                    n, top, ws1, gs1, pg1, U32.to_nat(most), Nil{}, a0, bank, x, rs, at_run, cfg1, m1, pc3, kc3, 4294967295, gs_1, qs, most,
                    htop24, htop5, hgs1, hhb, hlen_fit, hpl_run, r5_1, hinv1, hbl3_c1, hat1,
                    +k_tr => +m_r => hk_tr => +s3_tr => +sm_tr => r5_r => +hinv_r => hat_r =>
                      +henv_r = prog_env.same3(c_src, ds, top, ps, ls, m1, m_r, s3_tr, henv1)
                      +hd2_run = Tu.turn.run.d(n, m_r, pc8, kc8, Bl.block.same3(Tu.Turn.xs8(), n, m1, m_r, pc8, kc8, s3_tr, hbl8_1))
                      +hsi_r = state_inv.put_bytes(n, top, two, ws1, gs1, pg1, U32.to_nat(most), a0, x,
                        [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                        [Fr.Saved{pc8, bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}]}],
                        False{}, m1, m_r, most, sm_tr, fz1, sb1_1, sb2_1, hpg1, hgs1, hinv_r, r5_r)
                      hcall_run = (exec_run(ds)(top)(ps)(ls)(Rt.Rt.run())(at_run)(body_run)([Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}])([Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}])(bank)(pc8)(Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0))(gs1)(pg1)(Md.Steps(k_tr, cfg1, most))(m_r)(gs_1)(rs)(qs)(most)(hmost_lt)(henv_r)(hpl_run)(hfind_run)(hd2_run)(hvc_run)(hsi_r)(hat_r))
                      +ec_tr : {Md.Steps(Nat.add(k_pre, k_tr), cfg0, most) == Md.Steps(k_tr, cfg1, most) : Md.Cfg} =
                        Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_tr), cfg0, most), Md.Steps(k_tr, Md.Steps(k_pre, cfg0, most), most), Md.Steps(k_tr, cfg1, most),
                          Hs.steps.add(k_pre, k_tr, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_tr, c, most), Md.Steps(k_pre, cfg0, most), cfg1, ecfg))
                      +hbp_next : L.Le(Nat.add(Nat.add(Nat.add(b_pre, 13n), fb), 15n), TurnStepBound(fb)) =
                        Li.le([b_pre, fb], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{13n}, Li.E.a{Li.E.v{1n}, Li.E.k{15n}}}}, Li.E.a{Li.E.k{35n}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}}}],
                          Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{13n}}, Li.E.v{1n}}, Li.E.k{15n}},
                          Li.E.a{Li.E.k{35n}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}}, (hbp_le, Unit{}), {==})
                      turn.after.run.call(fb, nf, c_src, ds, top, ps, ls, at_turn, body_run, ws1, gs1, pg1, a0, bank, x, rs,
                        cfg0, Md.Steps(k_tr, cfg1, most), m_r, pc8, pc9, kc9, gs_0, gs_1, qs, most,
                        Nat.add(k_pre, k_tr), Nat.add(b_pre, 13n), oks_1, ws_0, gs_0_r, pg_0, htop5, hpl_turn,
                        Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, m_r, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_tr, hbl_turn1),
                        Bl.block.same3(Tu.Turn.tail(), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, m_r, pc9, kc9, s3_tr, hbl9_1),
                        {==}, le.add(k_pre, b_pre, k_tr, 13n, hk_pre, hk_tr), hbp_next, ec_tr, hgk01, hoat1, henv_r,
                        +tail => Equal.trans(Nt.Turn,
                          Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}),
                          Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), tail}, fs, st => t3 => Nt.Turn.status(st, t3)),
                          Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), tail}, fs), st => t3 => Nt.Turn.status(st, t3)),
                          (%ea : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}) ==
                            Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{_}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, _), gs1, pg1, U32.to_nat(most), tail}, fs, st => t3 => Nt.Turn.status(st, t3)) : Nt.Turn}; et0(tail)),
                          turn.call.step(nf, Rt.Rt.run(), [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), tail}, fs, body_run, st => t3 => Nt.Turn.status(st, t3), hfind_run)),
                        hcall_run, next_turn)))))

def turn.after.alloc.wd(w_al: Nt.Wd, +fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_run: ExecFn(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +at_turn: U32, +at_run: U32, +body_run: Nt.Ins,
  +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg1: Md.Cfg, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_1: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_1: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_turn: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
  +hpl_run: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_run: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  hbl_turn1: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  hbl3_1: Bl.Block(Tu.Turn.xs3(), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, pc3, kc3),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), TurnStepBound(fb)),
  +ecfg: {Md.Steps(k_pre, cfg0, most) == cfg1 : Md.Cfg},
  +hgk01: Gr.GrantsKept(gs_0, gs_1), +hoat1: OpenAllTrue(gs_0, oks_1),
  +henv1: ProgEnv(c_src, ds, top, ps, ls, m1),
  hsi1: StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws1, gs1, pg1, U32.to_nat(most), [Nt.Wd.num{List.length(&2, Word(8n), x)}, w_al], Nil{}, bank, m1, most),
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}) ==
     Nt.Turn.alloced(w_al, +a => Nt.Turn.state(Nt.State.write(Nt.State{ws1, gs1, pg1, U32.to_nat(most), tail}, a, x),
       t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3)))) : Nt.Turn},
  hat1: Aw.At(cfg1, m1, pc3, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_1,
    Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+ws2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+m3: Mm.Buffers -> @+gs_2: List<&2, Maybe<&2, Nat>> -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) ->
    StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match w_al hsi1 eturn:
    case Nt.Wd.none{} +hsi1_0 et0:
      +prog = Rp.Source.program(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +vs1 : List<&2, Nt.Wd> = [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.none{}]
      +hinv1 = state_inv.inv(n, top, two, ws1, gs1, pg1, U32.to_nat(most), vs1, Nil{}, bank, m1, most, hsi1_0)
      +r5_1 = state_inv.r5(n, top, two, ws1, gs1, pg1, U32.to_nat(most), vs1, Nil{}, bank, m1, most, hsi1_0)
      +hgs1 = state_inv.gs(n, top, two, ws1, gs1, pg1, U32.to_nat(most), vs1, Nil{}, bank, m1, most, hsi1_0)
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      with.oom(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most),
        5n, cfg1, most,
        Tu.turn.after.alloc.oom(Re.Nums{ps, Lk.Labels.trie(ls)}, top, two, Nt.State{ws1, gs1, pg1, U32.to_nat(most), Nil{}}, List.length(&2, Word(8n), x), bank,
          cfg1, m1, pc3, kc3, 4294967295, gs_1, Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs, most,
          htop5, hgs1, r5_1, hinv1, hbl3_1, hat1),
        +k_o => hk_o => eo =>
          +et_nil : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}) == Nt.Turn.memory{} : Nt.Turn} =
            (%K.app.nil(Bool, oks_1) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.memory{} : Nt.Turn}; et0(Nil{}))
          +e_end = Equal.trans(Nt.End,
            Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog),
            Nt.Program.turns(rs, Nt.Turn.memory{}, nf, prog), Nt.End.memory{},
            turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), Nt.Turn.memory{}, nf, prog, et_nil),
            turns.memory(rs, nf, prog))
          +hb5 : L.Le(Nat.add(b_pre, 5n), TurnsBound(rs, fb)) =
            K.le.trans(Nat.add(b_pre, 5n), tb, TurnsBound(rs, fb),
              K.le.trans(Nat.add(b_pre, 5n), Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), tb,
                le.add(b_pre, b_pre, 5n, Nat.add(13n, Nat.add(fb, 15n)), K.le.refl(b_pre),
                  le.add.r(5n, 13n, Nat.add(fb, 15n), {==})), hbp_le), htb_le)
          (oks_1, (hoat1, Inr{Inr{(Nat.add(k_pre, k_o),
            (K.le.trans(Nat.add(k_pre, k_o), Nat.add(b_pre, 5n), TurnsBound(rs, fb), le.add(k_pre, b_pre, k_o, 5n, hk_pre, hk_o), hb5),
             Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_o), cfg0, most), Md.Steps(k_o, cfg1, most),
               Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog)))},
               Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_pre, k_o), cfg0, most), Md.Steps(k_o, Md.Steps(k_pre, cfg0, most), most), Md.Steps(k_o, cfg1, most),
                 Hs.steps.add(k_pre, k_o, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_o, c, most), Md.Steps(k_pre, cfg0, most), cfg1, ecfg)),
               Equal.trans(Md.Cfg, Md.Steps(k_o, cfg1, most), Md.Cfg.end{Sv.Spirv.Outcome.out_of_memory{}},
                 Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog)))},
                 eo,
                 Equal.cong(Nt.End, Md.Cfg, e => Md.Cfg.end{Ls.End.outcome(End.prepend(qs, e))}, Nt.End.memory{},
                   Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog),
                   Equal.sym(Nt.End, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog), Nt.End.memory{}, e_end))))))}})))
    case Nt.Wd.adr{+a} +hsi1_a et0:
      turn.after.alloc.write(Nat.is_lt(1n, a) && Nt.Mem.has_bytes(a, List.length(&2, Word(8n), x), pg1),
        fb, nf, c_src, exec_run, ds, top, ps, ls, at_turn, at_run, body_run, ws1, gs1, pg1, a, bank, x, rs,
        cfg0, cfg1, m1, pc3, kc3, gs_0, gs_1, qs, most, k_pre, b_pre, oks_1, ws_0, gs_0_r, pg_0,
        hmost_lt, htop24, htop5, hlen_fit, hpl_turn, hpl_run, hfind_run, hbl_turn1, hbl3_1, hk_pre, hbp_le, ecfg,
        hgk01, hoat1, henv1, {==}, et0, hsi1_a, hat1, next_turn)
    case Nt.Wd.ptr{_, _, _, _} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.ctor{_} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.odd{_} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.lab{_} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.rfl{} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.opq{} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.nil{} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.nat{_} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.word{_, _} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.u32{_} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.fun{_} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.exp{_} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.hdr{_, _} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.fwd{_} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.num{_} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.arr{_, _, _, _} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.flat{_, _} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.slot{_, _} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)
    case Nt.Wd.raw{_} _ et0:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0)

# Handling Rt.alloc's CallOut
def turn.after.alloc.call(+fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_run: ExecFn(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +at_turn: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg_a: Md.Cfg, +m_a: Mm.Buffers, +pc2: U32, +pc3: U32, +kc3: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_ta: Nat,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_turn: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
  +hpl_run: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_run: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  hbl_turn_a: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m_a, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  hbl3_a: Bl.Block(Tu.Turn.xs3(), Re.Nums{ps, Lk.Labels.trie(ls)}, m_a, pc3, kc3),
  +epc3: {U32.add(pc2, 4) == pc3 : U32},
  +hk_ta: L.Le(k_ta, 7n),
  +ecfg: {Md.Steps(k_ta, cfg0, most) == cfg_a : Md.Cfg},
  +henv_a: ProgEnv(c_src, ds, top, ps, ls, m_a),
  eturn: @+oks: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks}) ==
     Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}],
       Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks}, Program.funs(c_src)), w => t =>
         Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 =>
           Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3))))) : Nt.Turn},
  hcall: CallOut(fb, nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)),
    bank, pc2, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], [Nt.Wd.num{List.length(&2, Word(8n), x)}],
    ws_0, gs_0_r, pg_0, Program.funs(c_src), cfg_a, m_a, gs_0,
    Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs, most),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+ws2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+m3: Mm.Buffers -> @+gs_2: List<&2, Maybe<&2, Nat>> -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) ->
    StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match hcall:
    case Tuple{+oks_1, Inl{Tuple{hoat1, ew}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +et_w : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}) == Nt.Turn.wrong{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}),
          Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs),
            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
          Nt.Turn.wrong{}, eturn(oks_1),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
            Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs), Nt.Res.wrong{}, ew))
      (oks_1, (hoat1, Inl{Equal.trans(Nt.End,
        Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog),
        Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
        turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), Nt.Turn.wrong{}, nf, prog, et_w),
        turns.wrong(rs, nf, prog))}))
    case Tuple{+oks_1, Inr{Inl{Tuple{hoat1, Tuple{em, Tuple{+k_m, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{hge_m, eon}}}}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +et_m : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}) == Nt.Turn.more{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}),
          Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs),
            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
          Nt.Turn.more{}, eturn(oks_1),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
            Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs), Nt.Res.more{}, em))
      (oks_1, (hoat1, Inr{Inl{(
        Equal.trans(Nt.End,
          Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog),
          Nt.Program.turns(rs, Nt.Turn.more{}, nf, prog), Nt.End.more{},
          turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), Nt.Turn.more{}, nf, prog, et_m),
          turns.more(rs, nf, prog)),
        (Nat.add(k_ta, k_m), (vs_on, (mb_on, (b_on, (r_on, (le.add.l(nf, k_ta, k_m, hge_m),
          Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_ta, k_m), cfg0, most), Md.Steps(k_m, cfg_a, most), Md.Cfg.on{vs_on, mb_on, b_on, r_on},
            Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_ta, k_m), cfg0, most), Md.Steps(k_m, Md.Steps(k_ta, cfg0, most), most), Md.Steps(k_m, cfg_a, most),
              Hs.steps.add(k_ta, k_m, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_m, c, most), Md.Steps(k_ta, cfg0, most), cfg_a, ecfg)),
            eon))))))))}}))
    case Tuple{+oks_1, Inr{Inr{Inl{Tuple{hoat1, Tuple{etrap, Tuple{+k_t, Tuple{hk_t, et_cfg}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      +et_tr : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}) == Nt.Turn.trap{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}),
          Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs),
            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
          Nt.Turn.trap{}, eturn(oks_1),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
            Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs), Nt.Res.trap{}, etrap))
      +e_end = Equal.trans(Nt.End,
        Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog),
        Nt.Program.turns(rs, Nt.Turn.trap{}, nf, prog), Nt.End.trap{},
        turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), Nt.Turn.trap{}, nf, prog, et_tr),
        turns.trap(rs, nf, prog))
      +hb_tr : L.Le(Nat.add(7n, fb), TurnsBound(rs, fb)) =
        K.le.trans(Nat.add(7n, fb), tb, TurnsBound(rs, fb),
          le.add(7n, 35n, fb, Nat.add(fb, fb), {==},
            le.add.r(fb, fb, fb, K.le.refl(fb))), htb_le)
      (oks_1, (hoat1, Inr{Inr{(Nat.add(k_ta, k_t),
        (K.le.trans(Nat.add(k_ta, k_t), Nat.add(7n, fb), TurnsBound(rs, fb),
           le.add(k_ta, 7n, k_t, fb, hk_ta, hk_t), hb_tr),
         Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_ta, k_t), cfg0, most), Md.Steps(k_t, cfg_a, most),
           Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog)))},
           Equal.trans(Md.Cfg, Md.Steps(Nat.add(k_ta, k_t), cfg0, most), Md.Steps(k_t, Md.Steps(k_ta, cfg0, most), most), Md.Steps(k_t, cfg_a, most),
             Hs.steps.add(k_ta, k_t, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_t, c, most), Md.Steps(k_ta, cfg0, most), cfg_a, ecfg)),
           Equal.trans(Md.Cfg, Md.Steps(k_t, cfg_a, most), Md.Cfg.end{Sv.Spirv.Outcome.no_result{}},
             Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog)))},
             et_cfg,
             Equal.cong(Nt.End, Md.Cfg, e => Md.Cfg.end{Ls.End.outcome(End.prepend(qs, e))}, Nt.End.trap{},
               Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog),
               Equal.sym(Nt.End, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), nf, prog), Nt.End.trap{}, e_end))))))}}))
    case Tuple{+oks_1, Inr{Inr{Inr{Tuple{+w_al, Tuple{+ws1, Tuple{+gs1, Tuple{+pg1, Tuple{+k_al, Tuple{+m1, Tuple{+gs_1,
      Tuple{Tuple{hk_al, Tuple{hgk01, Tuple{hoat1, Tuple{+s3_al, Tuple{hsi1, hat1_0}}}}}, f_al_eq}}}}}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      +k_pre = Nat.add(k_ta, k_al)
      +b_pre = Nat.add(7n, fb)
      +ec_pre : {Md.Steps(k_pre, cfg0, most) == Md.Steps(k_al, cfg_a, most) : Md.Cfg} =
        Equal.trans(Md.Cfg, Md.Steps(k_pre, cfg0, most), Md.Steps(k_al, Md.Steps(k_ta, cfg0, most), most), Md.Steps(k_al, cfg_a, most),
          Hs.steps.add(k_ta, k_al, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Md.Steps(k_al, c, most), Md.Steps(k_ta, cfg0, most), cfg_a, ecfg))
      +hat1 : Aw.At(Md.Steps(k_al, cfg_a, most), m1, pc3, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_1,
        Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs) =
        (%epc3 : Aw.At(Md.Steps(k_al, cfg_a, most), m1, _, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_1,
          Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs); hat1_0)
      +hbp_le : L.Le(Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), tb) =
        Li.le([fb], [],
          Li.E.a{Li.E.a{Li.E.k{7n}, Li.E.v{0n}}, Li.E.a{Li.E.k{13n}, Li.E.a{Li.E.v{0n}, Li.E.k{15n}}}},
          Li.E.a{Li.E.k{35n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Unit{}, {==})
      turn.after.alloc.wd(w_al, fb, nf, c_src, exec_run, ds, top, ps, ls, at_turn, at_run, body_run, ws1, gs1, pg1, bank, x, rs,
        cfg0, Md.Steps(k_al, cfg_a, most), m1, pc3, kc3, gs_0, gs_1, qs, most,
        k_pre, b_pre, oks_1, ws_0, gs_0_r, pg_0, hmost_lt, htop24, htop5, hlen_fit, hpl_turn, hpl_run, hfind_run,
        Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m_a, m1, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_al, hbl_turn_a),
        Bl.block.same3(Tu.Turn.xs3(), Re.Nums{ps, Lk.Labels.trie(ls)}, m_a, m1, pc3, kc3, s3_al, hbl3_a),
        le.add(k_ta, 7n, k_al, fb, hk_ta, hk_al), hbp_le, ec_pre, hgk01, hoat1,
        prog_env.same3(c_src, ds, top, ps, ls, m_a, m1, s3_al, henv_a), hsi1,
        +tail => Equal.trans(Nt.Turn,
          Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}),
          Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}],
            Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}, fs),
            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
          Nt.Turn.alloced(w_al, +a => Nt.Turn.state(Nt.State.write(Nt.State{ws1, gs1, pg1, U32.to_nat(most), tail}, a, x),
            t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))),
          eturn(List.append(&2, Bool, oks_1, tail)),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
            Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}, fs),
            Nt.Res.ret{w_al, Nt.State{ws1, gs1, pg1, U32.to_nat(most), tail}}, f_al_eq(tail))),
        hat1, next_turn)

# Unpack ExecPair for the fitting-input branch of run.turn.sized
def run.turn.alloc(+fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_pair: ExecPair(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +at_turn: U32, +at_alloc: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hpl_turn: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
  +hpl_alloc: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  +hpl_run: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_alloc: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>},
  +hfind_run: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  +henv: ProgEnv(c_src, ds, top, ps, ls, m),
  hbl_turn: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  +hsi: StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most),
  +hyes: {Nt.Nat.fits(List.length(&2, Word(8n), x)) == True{} : Bool},
  hat: Aw.At(cfg, m, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs, Con{x, rs}, qs),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+ws2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+m3: Mm.Buffers -> @+gs_2: List<&2, Maybe<&2, Nat>> -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) ->
    StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws, gs_r, pg, cfg, gs, qs, most):
  match exec_pair:
    case Tuple{exec_alloc, exec_run}:
      (+hinv, (r5, (+fz, (+sb1, (+sb2, (+hpg1, _)))))) = hsi
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +hgs = state_inv.gs(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most, hsi)
      +pc = U32.add(at_turn, 1)
      +kc = U32.add(pc, 76)
      +hlen_fit : {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool} =
        Equal.trans(Bool, N.fits(32n, List.length(&2, Word(8n), x)), Nt.Nat.fits(List.length(&2, Word(8n), x)), True{},
          Equal.sym(Bool, Nt.Nat.fits(List.length(&2, Word(8n), x)), N.fits(32n, List.length(&2, Word(8n), x)), Rf.fits.u32.nat(List.length(&2, Word(8n), x))), hyes)
      +pc2 = U32.add(U32.add(pc, 4), 4)
      +kc2 = U32.add(U32.add(kc, 4), 0)
      +pc3 = U32.add(pc2, 4)
      +kc3 = U32.add(kc2, 2)
      hbl_turn_n = block.cast(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, n, m, m, U32.add(at_turn, 1), pc, U32.add(U32.add(at_turn, 1), 76), kc, {==}, {==}, {==}, {==}, hbl_turn)
      with.dup.block(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws, gs_r, pg, cfg, gs, qs, most),
        Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, dup.block(Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, hbl_turn_n),
        hbl_t1 => hbl_t234 =>
          with.dup.block(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws, gs_r, pg, cfg, gs, qs, most),
            Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, dup.block(Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, hbl_t234),
            hbl_t2 => hbl_t34 =>
              with.dup.block(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws, gs_r, pg, cfg, gs, qs, most),
                Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, dup.block(Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, hbl_t34),
                hbl_t3 => hbl_t4 =>
                  hbl2 = block.cast(Tu.Turn.xs2(), n, n, m, m, U32.add(U32.add(pc, 4), 4), pc2, U32.add(U32.add(kc, 4), 0), kc2, {==}, {==}, {==}, {==}, Tu.turn.bl.s0to2(n, m, pc, kc, hbl_t1))
                  hbl3 = block.cast(Tu.Turn.xs3(), n, Re.Nums{ps, Lk.Labels.trie(ls)}, m, m, U32.add(U32.add(U32.add(pc, 4), 4), 4), pc3, U32.add(U32.add(U32.add(kc, 4), 0), 2), kc3, {==}, {==}, {==}, {==}, Tu.turn.bl.s0to3(n, m, pc, kc, hbl_t2))
                  +hvc_alloc = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.v{0n}, (htop5, Unit{}), {==})
                  Tu.turn.to.alloc.cps(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws, gs_r, pg, cfg, gs, qs, most),
                    n, top, ws, gs_r, pg, U32.to_nat(most), Nil{}, bank, x, rs, at_alloc, cfg, m, pc, kc, 4294967295, gs, qs, most,
                    htop24, htop5, hgs, hlen_fit, hpl_alloc, r5, hinv, hbl_t3, hat,
                    +k_ta => +m_a => hk_ta => +s3_ta => +sm_ta => r5_a => +hinv_a => hat_a =>
                      +henv_a = prog_env.same3(c_src, ds, top, ps, ls, m, m_a, s3_ta, henv)
                      +hd2_alloc = Tu.turn.alloc.d(n, m_a, pc2, kc2, Bl.block.same3(Tu.Turn.xs2(), n, m, m_a, pc2, kc2, s3_ta, hbl2))
                      +hsi_a = state_inv.same_mem(n, top, two, ws, gs_r, pg, U32.to_nat(most),
                        [Nt.Wd.num{List.length(&2, Word(8n), x)}], [Fr.Saved{pc2, bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}]}],
                        False{}, m, m_a, most, sm_ta, fz, sb1, sb2, hpg1, hgs, hinv_a, r5_a)
                      hcall_alloc = (exec_alloc(ds)(top)(ps)(ls)(Rt.Rt.alloc())(at_alloc)(body_alloc)([Nt.Wd.num{List.length(&2, Word(8n), x)}])([Nt.Wd.num{List.length(&2, Word(8n), x)}])(bank)(pc2)(ws)(gs_r)(pg)(Md.Steps(k_ta, cfg, most))(m_a)(gs)(Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}))(qs)(most)(hmost_lt)(henv_a)(hpl_alloc)(hfind_alloc)(hd2_alloc)(hvc_alloc)(hsi_a)(hat_a))
                      turn.after.alloc.call(fb, nf, c_src, exec_run, ds, top, ps, ls, at_turn, at_run, body_alloc, body_run,
                        ws, gs_r, pg, bank, x, rs, cfg, Md.Steps(k_ta, cfg, most), m_a, pc2, pc3, kc3, gs, qs, most,
                        k_ta, hmost_lt, htop24, htop5, hlen_fit, hpl_turn, hpl_run, hfind_run,
                        block.cast(Tu.Out.xs(Lk.Turn.out()), n, Re.Nums{ps, Lk.Labels.trie(ls)}, m_a, m_a, pc, U32.add(at_turn, 1), kc, U32.add(U32.add(at_turn, 1), 76), {==}, {==}, {==}, {==},
                          Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), n, m, m_a, pc, kc, s3_ta, hbl_t4)),
                        Bl.block.same3(Tu.Turn.xs3(), Re.Nums{ps, Lk.Labels.trie(ls)}, m, m_a, pc3, kc3, s3_ta, hbl3),
                        {==}, hk_ta, {==}, henv_a,
                        +oks => Equal.trans(Nt.Turn,
                          Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}),
                          Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs,
                            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
                          Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
                            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
                          Equal.trans(Nt.Turn,
                            Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}),
                            Nt.Turn.sized(Nt.Nat.fits(List.length(&2, Word(8n), x)), u =>
                              Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs,
                                w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))))),
                            Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs,
                              w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
                            prog.turn.eq(c_src, nf, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}),
                            (%Equal.sym(Bool, Nt.Nat.fits(List.length(&2, Word(8n), x)), True{}, hyes) :
                              {Nt.Turn.sized(_, u => Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs,
                                w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))))) ==
                               Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs,
                                w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))) : Nt.Turn}; {==})),
                          turn.call.step(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs, body_alloc,
                            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))), hfind_alloc)),
                        hcall_alloc, next_turn)))))

# Single-turn entry: checks Nat.fits(len(x)) -> either turn.input.oom or turn.to.alloc.cps -> ExecFn(alloc) -> ...
def run.turn.sized(fits: Bool, +fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_pair: ExecPair(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +at_turn: U32, +at_alloc: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hpl_turn: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
  +hpl_alloc: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  +hpl_run: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_alloc: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>},
  +hfind_run: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  +henv: ProgEnv(c_src, ds, top, ps, ls, m),
  hbl_turn: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  efits: {Nt.Nat.fits(List.length(&2, Word(8n), x)) == fits : Bool},
  +hsi: StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most),
  hat: Aw.At(cfg, m, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs, Con{x, rs}, qs),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+ws2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+m3: Mm.Buffers -> @+gs_2: List<&2, Maybe<&2, Nat>> -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) ->
    StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws, gs_r, pg, cfg, gs, qs, most):
  match fits efits:
    case False{} +hno:
      (+hinv, (r5, _)) = hsi
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +pc = U32.add(at_turn, 1)
      +kc = U32.add(pc, 76)
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      with.oom(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws, gs_r, pg, cfg, gs, qs, most),
        3n, cfg, most,
        Tu.turn.input.oom(Re.Nums{ps, Lk.Labels.trie(ls)}, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, bank, x, rs,
          cfg, m, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), 4294967295, gs, qs, most, hno, r5, hinv, hbl_turn, hat),
        +k_o => hk_o => eo =>
          +et_m : {Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}) == Nt.Turn.memory{} : Nt.Turn} =
            Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}),
              Nt.Turn.sized(Nt.Nat.fits(List.length(&2, Word(8n), x)), u =>
                Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs, w => t =>
                  Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 =>
                    Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))))),
              Nt.Turn.memory{},
              prog.turn.eq(c_src, nf, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}),
              (%Equal.sym(Bool, Nt.Nat.fits(List.length(&2, Word(8n), x)), False{}, hno) :
                {Nt.Turn.sized(_, u => Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs, w => t =>
                  Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 =>
                    Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))))) == Nt.Turn.memory{} : Nt.Turn}; {==}))
          +e_end = Equal.trans(Nt.End,
            Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), nf, prog),
            Nt.Program.turns(rs, Nt.Turn.memory{}, nf, prog), Nt.End.memory{},
            turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), Nt.Turn.memory{}, nf, prog, et_m),
            turns.memory(rs, nf, prog))
          +hb3 : L.Le(3n, TurnsBound(rs, fb)) =
            K.le.trans(3n, tb, TurnsBound(rs, fb), le.add.r(3n, 35n, Nat.add(fb, fb), {==}), htb_le)
          (Nil{}, (open_all_true.nil(gs), Inr{Inr{(k_o, (K.le.trans(k_o, 3n, TurnsBound(rs, fb), hk_o, hb3),
            Equal.trans(Md.Cfg, Md.Steps(k_o, cfg, most), Md.Cfg.end{Sv.Spirv.Outcome.out_of_memory{}},
              Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), nf, prog)))},
              eo,
              Equal.cong(Nt.End, Md.Cfg, e => Md.Cfg.end{Ls.End.outcome(End.prepend(qs, e))}, Nt.End.memory{},
                Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), nf, prog),
                Equal.sym(Nt.End, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), nf, prog), Nt.End.memory{}, e_end)))))}})))
    case True{} +hyes:
      run.turn.alloc(fb, nf, c_src, exec_pair, ds, top, ps, ls, at_turn, at_alloc, at_run, body_alloc, body_run,
        ws, gs_r, pg, bank, x, rs, cfg, m, gs, qs, most, hmost_lt, htop24, htop5,
        hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, henv, hbl_turn, hsi, hyes, hat, next_turn)

# LAW: Full recursive turn-loop simulation over response list rs
def run.turns(rs: Md.Bytes(), +fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +at_turn: U32, +at_alloc: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +bank: Bool, +x: Re.Bs(),
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hpl_turn: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
  +hpl_alloc: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  +hpl_run: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_alloc: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>},
  +hfind_run: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  +henv: ProgEnv(c_src, ds, top, ps, ls, m),
  hbl_turn: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  +hsi: StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most),
  hat: Aw.At(cfg, m, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs, Con{x, rs}, qs),
  pool: ExecPool(rs, c_src, nf, fb)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws, gs_r, pg, cfg, gs, qs, most):
  match rs hat pool:
    case Nil{} hat0 pair0:
      run.turn.sized(Nt.Nat.fits(List.length(&2, Word(8n), x)), fb, nf, c_src, pair0, ds, top, ps, ls,
        at_turn, at_alloc, at_run, body_alloc, body_run, ws, gs_r, pg, bank, x, Nil{}, cfg, m, gs, qs, most,
        hmost_lt, htop24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, henv, hbl_turn, {==}, hsi, hat0,
        +r => +rest => +q_out => +ws2 => +gs2 => +pg2 => +m3 => +gs_2 => +cfg3 => +ebad => _ => _ => _ => _ =>
          list.nil.con(Re.Bs(), SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most), r, rest, ebad))
    case Con{+r0, +rest0} hat1 Tuple{pair0, pool_rest}:
      run.turn.sized(Nt.Nat.fits(List.length(&2, Word(8n), x)), fb, nf, c_src, pair0, ds, top, ps, ls,
        at_turn, at_alloc, at_run, body_alloc, body_run, ws, gs_r, pg, bank, x, Con{r0, rest0}, cfg, m, gs, qs, most,
        hmost_lt, htop24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, henv, hbl_turn, {==}, hsi, hat1,
        +r => +rest => +q_out => +ws2 => +gs2 => +pg2 => +m3 => +gs_2 => +cfg3 => +ers => he3 => hb3 => hs3 => ha3 =>
          +er : {r0 == r : Re.Bs()} = list.con.head(Re.Bs(), r0, rest0, r, rest, ers)
          +erest : {rest0 == rest : Md.Bytes()} = list.con.tail(Re.Bs(), r0, rest0, r, rest, ers)
          %er : SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), _, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)
          %erest : SessionOut(TurnsBound(_, fb), nf, Rp.Source.program(c_src), r0, _, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)
          run.turns(rest0, fb, nf, c_src, ds, top, ps, ls, at_turn, at_alloc, at_run, body_alloc, body_run,
            ws2, gs2, pg2, Bool.not(bank), r0, cfg3, m3, gs_2, Con{q_out, qs}, most,
            hmost_lt, htop24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, he3, hb3, hs3,
            (%Equal.sym(Re.Bs(), r0, r, er) : Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{_, rest0}, Con{q_out, qs});
             %Equal.sym(Md.Bytes(), rest0, rest, erest) : Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, _}, Con{q_out, qs}); ha3),
            pool_rest))

# Section 6: Boot + Source.bytes unpacking -> All 4 Link/spec.bend laws
# ---------------------------------------------------------------------

def with.eq.dup(-T: Data, -A: Type, +x: T, +y: T, h: {x == y : T}, k: @+h1: {x == y : T} -> A) -> A:
  f : (@+h1: {x == y : T} -> A) -> A = (%h : (@+h1: {x == _ : T} -> A) -> A; k0 => k0({==}))
  f(k)

def bodies.len.at(+regs: List<&2, Nt.Wd>, +top: Nat, +c: Rp.Source) ->
  Ly.BodiesLen(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n),
                   Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c)}}):
  bodies.len.out(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n,
    Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c)},
    bodies.len.out(Lk.Turn.out(), Lk.Fn.turn(), 0n, Ls.Source.bodies(c), bodies.len.source(c)))

def CompiledProgOf(+c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +regs: List<&2, Nt.Wd>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +linked: List<&2, U32>) -> Data:
  Sigma<&2, &2, U32, at_turn => Sigma<&2, &2, U32, at_alloc => Sigma<&2, &2, U32, at_run =>
    Sigma<&2, &2, Nt.Ins, body_alloc => Sigma<&2, &2, Nt.Ins, body_run =>
      K.P2({w == Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)) : List<&2, Word(8n)>},
        K.P2(Dp.CodeFits(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
          K.P2(Li.Le(8n, top),
            K.P2({N.fits(24n, top) == True{} : Bool},
              K.P2(Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
                K.P2(Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
                  K.P2(Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
                    K.P2({Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>},
                      K.P2({Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
                        K.P2(ProgEnv(c_src, ds, top, ps, ls, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked))),
                          Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76))))))))))))>>>>>

def CompiledProg(+c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Wd>, regs =>
    Sigma<&2, &2, Nat, top =>
      Sigma<&2, &2, Nm.Trie<U32>, ps =>
        Sigma<&2, &2, Lk.Labels, ls =>
          Sigma<&2, &2, List<&2, U32>, linked =>
            K.P2({regs == Rp.Start.regs() : List<&2, Nt.Wd>},
              K.P2({top == Lk.Bodies.top(Ls.Source.bodies(c_src), 8n) : Nat},
                K.P2({linked == Lk.Bodies.link(
                  Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n),
                      Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c_src)}},
                  ps, Lk.Labels.trie(ls)) : List<&2, U32>},
                  CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked))))>>>>>

def with.compiled.of(A: Type, +c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +regs: List<&2, Nt.Wd>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +linked: List<&2, U32>,
  h: CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked),
  k: @+at_turn: U32 -> @+at_alloc: U32 -> @+at_run: U32 -> @+body_alloc: Nt.Ins -> @+body_run: Nt.Ins ->
    {w == Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)) : List<&2, Word(8n)>} ->
    Dp.CodeFits(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)) ->
    Li.Le(8n, top) ->
    {N.fits(24n, top) == True{} : Bool} ->
    Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn) ->
    Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc) ->
    Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()}, at_run) ->
    {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>} ->
    {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>} ->
    ProgEnv(c_src, ds, top, ps, ls, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked))) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) -> A) -> A:
  (+at_turn, (+at_alloc, (+at_run, (+body_alloc, (+body_run,
    (ew, (hlim, (ht8, (ht24, (hpl_turn, (hpl_alloc, (hpl_run, (hfind_alloc, (hfind_run, (henv0, hbl_turn0))))))))))))))) = h
  k(at_turn)(at_alloc)(at_run)(body_alloc)(body_run)(ew)(hlim)(ht8)(ht24)(hpl_turn)(hpl_alloc)(hpl_run)(hfind_alloc)(hfind_run)(henv0)(hbl_turn0)

def with.compiled(A: Type, +c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  h: CompiledProg(c_src, ds, w),
  k: @+regs: List<&2, Nt.Wd> -> @+top: Nat -> @+ps: Nm.Trie<U32> -> @+ls: Lk.Labels -> @+linked: List<&2, U32> ->
    {regs == Rp.Start.regs() : List<&2, Nt.Wd>} ->
    {top == Lk.Bodies.top(Ls.Source.bodies(c_src), 8n) : Nat} ->
    {linked == Lk.Bodies.link(
      Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n),
          Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c_src)}},
      ps, Lk.Labels.trie(ls)) : List<&2, U32>} ->
    @+at_turn: U32 -> @+at_alloc: U32 -> @+at_run: U32 -> @+body_alloc: Nt.Ins -> @+body_run: Nt.Ins ->
    {w == Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)) : List<&2, Word(8n)>} ->
    Dp.CodeFits(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)) ->
    Li.Le(8n, top) ->
    {N.fits(24n, top) == True{} : Bool} ->
    Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn) ->
    Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc) ->
    Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()}, at_run) ->
    {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>} ->
    {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>} ->
    ProgEnv(c_src, ds, top, ps, ls, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked))) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) -> A) -> A:
  (+regs, (+top, (+ps, (+ls, (+linked, (eregs, (etop, (elinked, hof)))))))) = h
  with.compiled.of(A, c_src, ds, w, regs, top, ps, ls, linked, hof, k(regs)(top)(ps)(ls)(linked)(eregs)(etop)(elinked))

def with.code.fits(A: Type, +code: List<&2, U32>, h: Dp.CodeFits(code),
  k: @+lim: U32 -> {lim == 1073725440 : U32} -> {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool} -> A) -> A:
  (+lim, (elim, hlen)) = h
  k(lim)(elim)(hlen)

def with.source.bytes(A: Type, +c_src: Rp.Source, +most_c: U32, +w: List<&2, Word(8n)>,
  h: Sigma<&2, &2, List<&2, U32>, code =>
    K.P2({Lk.Program.code(Ls.Source.bodies(c_src), most_c) == Some{code} : Maybe<&2, List<&2, U32>>},
      K.P2({w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>},
        Dp.CodeFits(code)))>,
  k: @+code: List<&2, U32> -> {Lk.Program.code(Ls.Source.bodies(c_src), most_c) == Some{code} : Maybe<&2, List<&2, U32>>} ->
    {w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>} -> Dp.CodeFits(code) -> A) -> A:
  (+code, (hc, (ew0, hlim0))) = h
  k(code)(hc)(ew0)(hlim0)

def with.prog.ok.of(A: Type, +bs: List<&2, Cd.Body>, +all_bs: List<&2, Cd.Body>, +most_c: U32, +lim: U32, +code: List<&2, U32>,
  hpok: Pk.ProgOkOf(bs, all_bs, most_c, lim, code),
  k: Li.Le(8n, Lk.Bodies.top(bs, 8n)) ->
    Pk.BodiesLocalsLe(bs, Lk.Bodies.top(bs, 8n)) ->
    {N.fits(24n, Lk.Bodies.top(bs, 8n)) == True{} : Bool} ->
    {Lk.Bodies.lack(all_bs, Lk.Places.of(all_bs, 5, Nm.Trie.empty{})) == False{} : Bool} ->
    {Lk.Labels.fit(Lk.Labels.of(all_bs, Lk.Labels.new())) == True{} : Bool} ->
    Ln.DistinctKeys(all_bs) ->
    {code == Bt.EntryCode(U32.mul(2, U32.from_nat(Lk.Bodies.top(bs, 8n))),
      Lk.Bodies.link(all_bs,
        Lk.Places.of(all_bs, 5, Nm.Trie.empty{}),
        Lk.Labels.trie(Lk.Labels.of(all_bs, Lk.Labels.new())))) : List<&2, U32>} -> A) -> A:
  (ht8, (hlocs, (ht24, (_, (hlack, (hlfit, (hdist, (ecode, _)))))))) = hpok
  k(ht8)(hlocs)(ht24)(hlack)(hlfit)(hdist)(ecode)

def with.prog.ok.closed(A: Type, +bs: List<&2, Cd.Body>, +most_c: U32, +code: List<&2, U32>,
  h: Pk.ProgOkClosed(bs, most_c, code),
  k: @+regs: List<&2, Nt.Wd> -> @+lim: U32 -> {regs == Rp.Start.regs() : List<&2, Nt.Wd>} ->
    Pk.ProgOk(regs, bs, most_c, lim, code) -> A) -> A:
  (+regs, (+lim, (eregs, (_, hpok0)))) = h
  k(regs)(lim)(eregs)(hpok0)

def with.valid.funs.go(A: Type, +c_src: Rp.Source,
  p1: Sigma<&2, &2, Nt.Ins, ba => {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>}>,
  p2: Sigma<&2, &2, Nt.Ins, br => {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, br}} : Maybe<&2, Nt.Fun>}>,
  k: @+ba: Nt.Ins -> {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>} ->
     @+br: Nt.Ins -> {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, br}} : Maybe<&2, Nt.Fun>} -> A) -> A:
  (+ba, hfa) = p1
  (+br, hfr) = p2
  k(ba)(hfa)(br)(hfr)

def with.valid.funs(A: Type, +c_src: Rp.Source,
  h: K.P2(Sigma<&2, &2, Nt.Ins, ba => {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>}>,
          Sigma<&2, &2, Nt.Ins, br => {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, br}} : Maybe<&2, Nt.Fun>}>),
  k: @+ba: Nt.Ins -> {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>} ->
     @+br: Nt.Ins -> {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, br}} : Maybe<&2, Nt.Fun>} -> A) -> A:
  (p1, p2) = h
  with.valid.funs.go(A, c_src, p1, p2, k)

def with.place(A: Type, +n: Re.Nums, +fn: Nt.Fn,
  h: Sigma<&2, &2, U32, at => Re.Place.at(n, fn, at)>,
  k: @+at: U32 -> Re.Place.at(n, fn, at) -> A) -> A:
  (+at, hpl) = h
  k(at)(hpl)

def with.bodies.lack(A: Type, b1: Cd.Body, b2: Cd.Body, +bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>, +lt: Nm.Trie<U32>,
  h: Ln.BodiesPlaces(Con{b1, Con{b2, bs}}, Re.Nums{ps, lt}),
  k: Ln.BodiesPlaces(bs, Re.Nums{ps, lt}) -> A) -> A:
  match b1 b2 h:
    case Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Tuple{_, Tuple{_, hbs}}:
      k(hbs)

def with.labels.prog(A: Type, b1: Cd.Body, b2: Cd.Body, +bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>,
  h: K.P2(Ln.LabelsOk(Lk.Labels.trie(Lk.Labels.of(Con{b1, Con{b2, bs}}, Lk.Labels.new())), Ln.Labels.n(Lk.Labels.of(Con{b1, Con{b2, bs}}, Lk.Labels.new()))),
          Ln.BodiesLabels(Con{b1, Con{b2, bs}}, Re.Nums{ps, Lk.Labels.trie(Lk.Labels.of(Con{b1, Con{b2, bs}}, Lk.Labels.new()))})),
  k: Ln.LabelsOk(Lk.Labels.trie(Lk.Labels.of(Con{b1, Con{b2, bs}}, Lk.Labels.new())), Ln.Labels.n(Lk.Labels.of(Con{b1, Con{b2, bs}}, Lk.Labels.new()))) ->
     Ln.BodiesLabels(bs, Re.Nums{ps, Lk.Labels.trie(Lk.Labels.of(Con{b1, Con{b2, bs}}, Lk.Labels.new()))}) -> A) -> A:
  match b1 b2 h k:
    case Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Tuple{hlok, Tuple{_, Tuple{_, hbl_bs}}} k0:
      k0(hlok)(hbl_bs)

def code.drop5(+two: U32, +linked: List<&2, U32>, +m: Mm.Buffers,
  h: De.Code(Bt.EntryCode(two, linked), m, 0)) -> De.Code(linked, m, 5):
  (_, (_, (_, (_, (_, hlink))))) = h
  hlink

def with.bodies.in.all(A: Type, +b1: Cd.Body, b2: Cd.Body, +bs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  h: Ly.BodiesIn(Con{b1, Con{b2, bs}}, n, m),
  k: Ly.BodyIn(n, m, b2) -> Ly.BodiesIn(bs, n, m) -> A) -> A:
  (_, (hb2, hbs)) = h
  k(hb2)(hbs)

def with.body.in(A: Type, +f: Nt.Fn, +ar: Nat, +len: U32, +ws: List<&2, Cd.Word32>, +n: Re.Nums, +m: Mm.Buffers,
  h: Ly.BodyIn(n, m, Cd.Body{f, ar, len, ws}),
  k: @+at_f: U32 -> Re.Place.at(n, f, at_f) -> De.Code(De.Link.words(ws, n, Nil{}), m, at_f) -> A) -> A:
  (+at_f, (hpl, hcd)) = h
  k(at_f)(hpl)(hcd)

def with.out.body.in(A: Type, o: Cd.Out, +f: Nt.Fn, +ar: Nat, +n: Re.Nums, +m: Mm.Buffers,
  h: Ly.BodyIn(n, m, Cd.Out.body(o, f, ar)),
  k: @+at_f: U32 -> Re.Place.at(n, f, at_f) -> De.Code(De.Link.words(Ly.Body.ws(Cd.Out.body(o, f, ar)), n, Nil{}), m, at_f) -> A) -> A:
  match o h k:
    case Cd.Out{_, _, _} h0 k0:
      (+at_f, (hpl, hcd)) = h0
      k0(at_f)(hpl)(hcd)

def code.fst(b1: Cd.Body, +rest: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  h: Ly.BodiesCode(Con{b1, rest}, n, m, pc)) ->
  De.Code(De.Link.words(Ly.Body.ws(b1), n, Nil{}), m, pc):
  match b1 h:
    case Cd.Body{_, _, _, _} h0:
      (hw, _) = h0
      hw

def with.boot.run(A: Type, +regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +turns: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  h: Bt.BootEither.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, gs, ins),
    Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ins, Nil{}, most),
  on_oom: @+kb: Nat -> L.Le(kb, 48n) ->
    {Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, gs, ins), most) == Md.Cfg.end{Sv.Spirv.Outcome.out_of_memory{}} : Md.Cfg} -> A,
  on_ok: @+gs_b: List<&2, Maybe<&2, Nat>> -> @+kb: Nat -> @+mb: Mm.Buffers -> L.Le(kb, 48n) ->
    Bl.Same3(Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb) ->
    Bt.SameBuf2(Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb) ->
    Bt.SizeMost(mb, 1, most) -> Bt.SizeMost(mb, 2, most) -> Ov.Reads(mb, 0, 5, 0) ->
    Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Bt.Boot.state.of(regs, max, oks), Nil{}, Nil{}, True{}, mb) ->
    Aw.At(Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, gs, ins), most), mb,
      U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})),
      0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_b, ins, Nil{}) -> A) -> A:
  match h:
    case Inl{Tuple{+kb, Tuple{hkb, eoom}}}:
      on_oom(kb)(hkb)(eoom)
    case Inr{Tuple{+gs_b, Tuple{+kb, Tuple{+mb, Tuple{hkb, Tuple{s3_b, Tuple{s2_b, Tuple{sm1_b, Tuple{sm2_b, Tuple{r5_b, Tuple{hinv_b, hat_b}}}}}}}}}}}:
      on_ok(gs_b)(kb)(mb)(hkb)(s3_b)(s2_b)(sm1_b)(sm2_b)(r5_b)(hinv_b)(hat_b)

def with.boot.ok(A: Type, +regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +turns: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  h: Bt.BootGranted.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, gs, ins),
    Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ins, Nil{}, most),
  k: @+gs_b: List<&2, Maybe<&2, Nat>> -> {Sv.Spirv.grants(gs_b) == True{} : Bool} -> @+kb: Nat -> @+mb: Mm.Buffers -> L.Le(kb, 48n) ->
    Bl.Same3(Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb) ->
    Bt.SameBuf2(Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb) ->
    Bt.SizeMost(mb, 1, most) -> Bt.SizeMost(mb, 2, most) -> Ov.Reads(mb, 0, 5, 0) ->
    Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Bt.Boot.state.of(regs, max, oks), Nil{}, Nil{}, True{}, mb) ->
    Aw.At(Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, gs, ins), most), mb,
      U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})),
      0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_b, ins, Nil{}) -> A) -> A:
  (+gs_b, (hgr_b, (+kb, (+mb, (hkb, (s3_b, (s2_b, (sm1_b, (sm2_b, (r5_b, (hinv_b, hat_b))))))))))) = h
  k(gs_b)(hgr_b)(kb)(mb)(hkb)(s3_b)(s2_b)(sm1_b)(sm2_b)(r5_b)(hinv_b)(hat_b)

def with.early(A: Type, +f: Nat, +code: List<&2, U32>, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>,
  +o: Sv.Spirv.Outcome,
  h: {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == o : Sv.Spirv.Outcome} |
     {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome},
  on_done: {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == o : Sv.Spirv.Outcome} -> A,
  on_nd: {Sv.Spirv.run(f, Ls.Code.bytes(Ma.Machine.words(), code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome} -> A) -> A:
  match h:
    case Inl{eo}:
      on_done(eo)
    case Inr{end0}:
      on_nd(end0)

def with.prefix.on(A: Type, +n: Nat, +cfg: Md.Cfg, +most: U32,
  h: Sigma<&2, &2, List<&2, U32>, vs2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    Sigma<&2, &2, Nat, b2 => Sigma<&2, &2, Md.Rest, r2 =>
      {Md.Steps(n, cfg, most) == Md.Cfg.on{vs2, m2, b2, r2} : Md.Cfg}>>>>,
  k: @+vs2: List<&2, U32> -> @+m2: Mm.Buffers -> @+b2: Nat -> @+r2: Md.Rest ->
    {Md.Steps(n, cfg, most) == Md.Cfg.on{vs2, m2, b2, r2} : Md.Cfg} -> A) -> A:
  (+vs2, (+m2, (+b2, (+r2, eon)))) = h
  k(vs2)(m2)(b2)(r2)(eon)

def distinct.drop2(b1: Cd.Body, b2: Cd.Body, +bs: List<&2, Cd.Body>, h: Ln.DistinctKeys(Con{b1, Con{b2, bs}})) -> Ln.DistinctKeys(bs):
  match b1 b2 h:
    case Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Tuple{_, Tuple{_, hbs}}:
      hbs

def link.places.free(+all_bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>, +lt: Nm.Trie<U32>, +linked: List<&2, U32>, +m: Mm.Buffers,
  +eps: {ps == Lk.Places.of(all_bs, 5, Nm.Trie.empty{}) : Nm.Trie<U32>},
  elinked: {linked == Lk.Bodies.link(all_bs, ps, lt) : List<&2, U32>},
  hlen: Ly.BodiesLen(all_bs),
  hdist: Ln.DistinctKeys(all_bs),
  hc: De.Code(linked, m, 5)) ->
  Ly.BodiesIn(all_bs, Re.Nums{ps, lt}, m):
  %Equal.sym(Nm.Trie<U32>, ps, Lk.Places.of(all_bs, 5, Nm.Trie.empty{}), eps) : Ly.BodiesIn(all_bs, Re.Nums{_, lt}, m)
  Ly.bodies.link.places(all_bs, 5, Nm.Trie.empty{}, lt, m, hlen, hdist,
    (%eps : De.Code(Lk.Bodies.link(all_bs, _, lt), m, 5); (%elinked : De.Code(_, m, 5); hc)))

def labels.prog.free(A: Type, +b1: Cd.Body, +b2: Cd.Body, +bs: List<&2, Cd.Body>,
  +two: U32, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +linked: List<&2, U32>,
  +els: {ls == Lk.Labels.of(Con{b1, Con{b2, bs}}, Lk.Labels.new()) : Lk.Labels},
  elinked: {linked == Lk.Bodies.link(Con{b1, Con{b2, bs}}, ps, Lk.Labels.trie(ls)) : List<&2, U32>},
  hlim: Dp.CodeFits(Bt.EntryCode(two, linked)),
  hlfit: {Lk.Labels.fit(ls) == True{} : Bool},
  k: Ln.LabelsOk(Lk.Labels.trie(ls), Ln.Labels.n(ls)) ->
     Ln.BodiesLabels(bs, Re.Nums{ps, Lk.Labels.trie(ls)}) -> A) -> A:
  with.labels.prog(A, b1, b2, bs, ps,
    Ln.labels.program(Con{b1, Con{b2, bs}}, ps,
      words_len.fits66(Con{b1, Con{b2, bs}}, two, ps, ls, (%elinked : Dp.CodeFits(Bt.EntryCode(two, _)); hlim)),
      (%els : {Lk.Labels.fit(_) == True{} : Bool}; hlfit)),
    hlok => hbl_bs =>
      k((%Equal.sym(Lk.Labels, ls, Lk.Labels.of(Con{b1, Con{b2, bs}}, Lk.Labels.new()), els) :
          Ln.LabelsOk(Lk.Labels.trie(_), Ln.Labels.n(_)); hlok),
        (%Equal.sym(Lk.Labels, ls, Lk.Labels.of(Con{b1, Con{b2, bs}}, Lk.Labels.new()), els) :
          Ln.BodiesLabels(bs, Re.Nums{ps, Lk.Labels.trie(_)}); hbl_bs)))

def compiled.prog.inner(+c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +regs: List<&2, Nt.Wd>, +top: Nat, +b_boot: Cd.Body, +b_turn: Cd.Body,
  +ps: Nm.Trie<U32>, +ls: Lk.Labels, +linked: List<&2, U32>,
  +valid: {Nt.Program.is_valid(Rp.Source.program(c_src), ds) == True{} : Bool},
  eb_turn: {b_turn == Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n) : Cd.Body},
  +eps: {ps == Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}) : Nm.Trie<U32>},
  +els: {ls == Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new()) : Lk.Labels},
  +elinked: {linked == Lk.Bodies.link(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls)) : List<&2, U32>},
  hlen_all: Ly.BodiesLen(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}),
  ew: {w == Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)) : List<&2, Word(8n)>},
  +hlim: Dp.CodeFits(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
  +ht8: Li.Le(8n, top),
  hlocs: Pk.BodiesLocalsLe(Ls.Source.bodies(c_src), top),
  +ht24: {N.fits(24n, top) == True{} : Bool},
  hlack: {Lk.Bodies.lack(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps) == False{} : Bool},
  hlfit: {Lk.Labels.fit(ls) == True{} : Bool},
  +hdist: Ln.DistinctKeys(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}})) ->
  CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked):
  with.bodies.in.all(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), b_boot, b_turn, Ls.Source.bodies(c_src),
    Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
    link.places.free(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls), linked,
      Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), eps, elinked, hlen_all, hdist,
      code.drop5(U32.mul(2, U32.from_nat(top)), linked, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
        Dp.first.code(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), hlim))),
    hb_turn => +hbin_bs =>
      with.out.body.in(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), Lk.Turn.out(), Lk.Fn.turn(), 0n,
        Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
        (%eb_turn : Ly.BodyIn(Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), _); hb_turn),
        +at_turn => hpl_turn => hcd_turn =>
          with.valid.funs(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), c_src, valid.funs(c_src, ds, valid),
            +body_alloc => +hfind_alloc => +body_run => +hfind_run =>
              with.place(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.alloc()},
                body.in.place(Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc, Re.Nums{ps, Lk.Labels.trie(ls)},
                  Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
                  body.in.of.source(c_src, Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
                    Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc},
                    K.p2.fst(FunMem(Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}, Program.funs(c_src)),
                      {Nt.Fun.is_at(Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}, Nt.Fn.rt{Rt.Rt.alloc()}) == True{} : Bool},
                      fun.find.mem(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}, Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}, hfind_alloc)),
                    hbin_bs)),
                +at_alloc => hpl_alloc =>
                  with.place(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()},
                    body.in.place(Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run, Re.Nums{ps, Lk.Labels.trie(ls)},
                      Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
                      body.in.of.source(c_src, Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)),
                        Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run},
                        K.p2.fst(FunMem(Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}, Program.funs(c_src)),
                          {Nt.Fun.is_at(Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}, Nt.Fn.rt{Rt.Rt.run()}) == True{} : Bool},
                          fun.find.mem(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}, Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}, hfind_run)),
                        hbin_bs)),
                    +at_run => hpl_run =>
                      with.bodies.lack(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), b_boot, b_turn, Ls.Source.bodies(c_src), ps, Lk.Labels.trie(ls),
                        Ln.bodies.lack(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls), hlack),
                        hbp_bs =>
                          labels.prog.free(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), b_boot, b_turn, Ls.Source.bodies(c_src),
                            U32.mul(2, U32.from_nat(top)), ps, ls, linked, els, elinked, hlim, hlfit,
                            hlok => hbl_bs =>
                              (at_turn, (at_alloc, (at_run, (body_alloc, (body_run,
                                (ew, (hlim, (ht8, (ht24, (hpl_turn, (hpl_alloc, (hpl_run, (hfind_alloc, (hfind_run,
                                  ((valid, (ht8, (ht24, (hlocs, (hbp_bs, (hlok, (hbl_bs, (distinct.drop2(b_boot, b_turn, Ls.Source.bodies(c_src), hdist), hbin_bs)))))))),
                                   Tu.turn.out.block(Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), at_turn, hcd_turn)))))))))))))))))))))))

def compiled.prog.mk(+c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +regs: List<&2, Nt.Wd>, +top: Nat, +b_boot: Cd.Body, +b_turn: Cd.Body,
  +ps: Nm.Trie<U32>, +ls: Lk.Labels, +linked: List<&2, U32>, +code: List<&2, U32>,
  +valid: {Nt.Program.is_valid(Rp.Source.program(c_src), ds) == True{} : Bool},
  eregs: {regs == Rp.Start.regs() : List<&2, Nt.Wd>},
  etop: {top == Lk.Bodies.top(Ls.Source.bodies(c_src), 8n) : Nat},
  +eb_boot: {b_boot == Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n) : Cd.Body},
  +eb_turn: {b_turn == Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n) : Cd.Body},
  +eps: {ps == Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}) : Nm.Trie<U32>},
  +els: {ls == Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new()) : Lk.Labels},
  +elinked: {linked == Lk.Bodies.link(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls)) : List<&2, U32>},
  ew0: {w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>},
  hlim0: Dp.CodeFits(code),
  +ecode: {code == Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked) : List<&2, U32>},
  +ht8: Li.Le(8n, top),
  hlocs: Pk.BodiesLocalsLe(Ls.Source.bodies(c_src), top),
  +ht24: {N.fits(24n, top) == True{} : Bool},
  hlack: {Lk.Bodies.lack(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps) == False{} : Bool},
  hlfit: {Lk.Labels.fit(ls) == True{} : Bool},
  +hdist: Ln.DistinctKeys(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}})) ->
  CompiledProg(c_src, ds, w):
  (regs, (top, (ps, (ls, (linked, (eregs, (etop,
    ((%eb_boot : {linked == Lk.Bodies.link(Con{_, Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls)) : List<&2, U32>};
      %eb_turn : {linked == Lk.Bodies.link(Con{b_boot, Con{_, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls)) : List<&2, U32>};
      elinked),
     compiled.prog.inner(c_src, ds, w, regs, top, b_boot, b_turn, ps, ls, linked, valid, eb_turn, eps, els, elinked,
       (%Equal.sym(Cd.Body, b_boot, Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n), eb_boot) :
          Ly.BodiesLen(Con{_, Con{b_turn, Ls.Source.bodies(c_src)}});
        %Equal.sym(Cd.Body, b_turn, Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), eb_turn) :
          Ly.BodiesLen(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n), Con{_, Ls.Source.bodies(c_src)}});
        bodies.len.at(regs, top, c_src)),
       (%ecode : {w == Ls.Code.bytes(Ma.Machine.words(), _) : List<&2, Word(8n)>}; ew0),
       (%ecode : Dp.CodeFits(_); hlim0),
       ht8, hlocs, ht24, hlack, hlfit, hdist)))))))))

def compiled.prog.nums(+c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +regs: List<&2, Nt.Wd>, +top: Nat, +b_boot: Cd.Body, +b_turn: Cd.Body,
  +ps: Nm.Trie<U32>, +ls: Lk.Labels, +code: List<&2, U32>,
  +valid: {Nt.Program.is_valid(Rp.Source.program(c_src), ds) == True{} : Bool},
  eregs: {regs == Rp.Start.regs() : List<&2, Nt.Wd>},
  etop: {top == Lk.Bodies.top(Ls.Source.bodies(c_src), 8n) : Nat},
  +eb_boot: {b_boot == Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n) : Cd.Body},
  +eb_turn: {b_turn == Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n) : Cd.Body},
  +eps: {ps == Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}) : Nm.Trie<U32>},
  +els: {ls == Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new()) : Lk.Labels},
  ew0: {w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>},
  hlim0: Dp.CodeFits(code),
  +ecode0: {code == Bt.EntryCode(U32.mul(2, U32.from_nat(top)),
    Lk.Bodies.link(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}},
      Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}),
      Lk.Labels.trie(Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new())))) : List<&2, U32>},
  +ht8: Li.Le(8n, top),
  hlocs: Pk.BodiesLocalsLe(Ls.Source.bodies(c_src), top),
  +ht24: {N.fits(24n, top) == True{} : Bool},
  hlack0: {Lk.Bodies.lack(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{})) == False{} : Bool},
  hlfit0: {Lk.Labels.fit(Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new())) == True{} : Bool},
  +hdist: Ln.DistinctKeys(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}})) ->
  CompiledProg(c_src, ds, w):
  compiled.prog.mk(c_src, ds, w, regs, top, b_boot, b_turn, ps, ls,
    Lk.Bodies.link(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls)), code,
    valid, eregs, etop, eb_boot, eb_turn, eps, els, {==}, ew0, hlim0,
    (%Equal.sym(Nm.Trie<U32>, ps, Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}), eps) :
       {code == Bt.EntryCode(U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, _, Lk.Labels.trie(ls))) : List<&2, U32>};
     %Equal.sym(Lk.Labels, ls, Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new()), els) :
       {code == Bt.EntryCode(U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}},
         Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}), Lk.Labels.trie(_))) : List<&2, U32>};
     ecode0),
    ht8, hlocs, ht24,
    (%Equal.sym(Nm.Trie<U32>, ps, Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}), eps) :
       {Lk.Bodies.lack(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, _) == False{} : Bool}; hlack0),
    (%Equal.sym(Lk.Labels, ls, Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new()), els) :
       {Lk.Labels.fit(_) == True{} : Bool}; hlfit0),
    hdist)

def compiled.prog.bodies(+c_src: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  +regs: List<&2, Nt.Wd>, +lim: U32, +code: List<&2, U32>, +top: Nat, +b_boot: Cd.Body, +b_turn: Cd.Body,
  +valid: {Nt.Program.is_valid(Rp.Source.program(c_src), ds) == True{} : Bool},
  eregs: {regs == Rp.Start.regs() : List<&2, Nt.Wd>},
  +etop: {top == Lk.Bodies.top(Ls.Source.bodies(c_src), 8n) : Nat},
  +eb_boot: {b_boot == Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n) : Cd.Body},
  +eb_turn: {b_turn == Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n) : Cd.Body},
  ew0: {w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>},
  hlim0: Dp.CodeFits(code),
  hpok: Pk.ProgOkOf(Ls.Source.bodies(c_src), Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, most_c, lim, code)) ->
  CompiledProg(c_src, ds, w):
  with.prog.ok.of(CompiledProg(c_src, ds, w), Ls.Source.bodies(c_src), Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, most_c, lim, code, hpok,
    ht8 => hlocs => ht24 => hlack0 => hlfit0 => hdist => ecode0 =>
      compiled.prog.nums(c_src, ds, w, regs, top, b_boot, b_turn,
        Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}),
        Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new()),
        code, valid, eregs, etop, eb_boot, eb_turn, {==}, {==}, ew0, hlim0,
        (%Equal.sym(Nat, top, Lk.Bodies.top(Ls.Source.bodies(c_src), 8n), etop) :
           {code == Bt.EntryCode(U32.mul(2, U32.from_nat(_)),
             Lk.Bodies.link(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}},
               Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}),
               Lk.Labels.trie(Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new())))) : List<&2, U32>}; ecode0),
        (%Equal.sym(Nat, top, Lk.Bodies.top(Ls.Source.bodies(c_src), 8n), etop) : Li.Le(8n, _); ht8),
        (%Equal.sym(Nat, top, Lk.Bodies.top(Ls.Source.bodies(c_src), 8n), etop) : Pk.BodiesLocalsLe(Ls.Source.bodies(c_src), _); hlocs),
        (%Equal.sym(Nat, top, Lk.Bodies.top(Ls.Source.bodies(c_src), 8n), etop) : {N.fits(24n, _) == True{} : Bool}; ht24),
        hlack0, hlfit0, hdist))

def compiled.prog.top(+c_src: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  +regs: List<&2, Nt.Wd>, +lim: U32, +code: List<&2, U32>, +top: Nat,
  +valid: {Nt.Program.is_valid(Rp.Source.program(c_src), ds) == True{} : Bool},
  eregs: {regs == Rp.Start.regs() : List<&2, Nt.Wd>},
  +etop: {top == Lk.Bodies.top(Ls.Source.bodies(c_src), 8n) : Nat},
  ew0: {w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>},
  hlim0: Dp.CodeFits(code),
  hpok: Pk.ProgOk(regs, Ls.Source.bodies(c_src), most_c, lim, code)) ->
  CompiledProg(c_src, ds, w):
  compiled.prog.bodies(c_src, ds, most_c, w, regs, lim, code, top,
    Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n),
    Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n),
    valid, eregs, etop, {==}, {==}, ew0, hlim0,
    (%Equal.sym(Nat, top, Lk.Bodies.top(Ls.Source.bodies(c_src), 8n), etop) :
       Pk.ProgOkOf(Ls.Source.bodies(c_src),
         Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(_))), Lk.Fn.boot(), 0n),
             Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c_src)}},
         most_c, lim, code); hpok))

def compiled.prog.of(+c_src: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  valid: {Nt.Program.is_valid(Rp.Source.program(c_src), ds) == True{} : Bool},
  made: {Ls.Source.bytes(c_src, most_c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  CompiledProg(c_src, ds, w):
  with.eq.dup(Bool, CompiledProg(c_src, ds, w), Nt.Program.is_valid(Rp.Source.program(c_src), ds), True{}, valid,
    +valid0 =>
      with.source.bytes(CompiledProg(c_src, ds, w), c_src, most_c, w, Dp.source.bytes.of(c_src, most_c, w, made),
        +code => hc => ew0 => hlim0 =>
          with.prog.ok.closed(CompiledProg(c_src, ds, w), Ls.Source.bodies(c_src), most_c, code,
            Pk.program.code.ok(Ls.Source.bodies(c_src), most_c, code, hc),
            +regs => +lim => eregs => hpok =>
              compiled.prog.top(c_src, ds, most_c, w, regs, lim, code, Lk.Bodies.top(Ls.Source.bodies(c_src), 8n),
                valid0, eregs, {==}, ew0, hlim0, hpok))))

def boot.code.extract.go(+b_boot: Cd.Body, +b_turn: Cd.Body, +bs: List<&2, Cd.Body>,
  +ps: Nm.Trie<U32>, +lt: Nm.Trie<U32>, +linked: List<&2, U32>, +m: Mm.Buffers,
  elinked: {linked == Lk.Bodies.link(Con{b_boot, Con{b_turn, bs}}, ps, lt) : List<&2, U32>},
  hlen: Ly.BodiesLen(Con{b_boot, Con{b_turn, bs}}),
  hc: De.Code(linked, m, 5)) ->
  De.Code(De.Link.words(Ly.Body.ws(b_boot), Re.Nums{ps, lt}, Nil{}), m, 5):
  code.fst(b_boot, Con{b_turn, bs}, Re.Nums{ps, lt}, m, 5,
    Ly.bodies.link.at(Con{b_boot, Con{b_turn, bs}}, ps, lt, m, 5, hlen,
      (%elinked : De.Code(_, m, 5); hc)))

def prog.run.if.true(+nf: Nat, +ps: List<&2, Nt.Part>, +alloc: Nat, +run: Nat, +gs: List<&2, Nt.Wd>, +pages: Nat,
  +i: Re.Bs(), +rs: Md.Bytes(), +max: Nat, +oks: List<&2, Bool>,
  +hle: Li.Le(pages, max)) ->
  {Nt.Program.run(nf, Nt.Program{ps, alloc, run, gs, pages}, i, rs, max, oks) ==
   Nt.Program.turns(rs, Nt.Program.turn(nf, Nt.Program{ps, alloc, run, gs, pages}, i, Nt.State{Nil{}, gs, pages, max, oks}), nf, Nt.Program{ps, alloc, run, gs, pages}) : Nt.End}:
  +pr : Nt.Program = Nt.Program{ps, alloc, run, gs, pages}
  %Equal.sym(Bool, Nat.is_le(pages, max), True{}, hle) :
    {Nt.Program.run.if(_, u => Nt.Program.turns(rs, Nt.Program.turn(nf, pr, i, Nt.State{Nil{}, gs, pages, max, oks}), nf, pr)) ==
     Nt.Program.turns(rs, Nt.Program.turn(nf, pr, i, Nt.State{Nil{}, gs, pages, max, oks}), nf, pr) : Nt.End}
  {==}

def prog.run.if.false(+nf: Nat, +ps: List<&2, Nt.Part>, +alloc: Nat, +run: Nat, +gs: List<&2, Nt.Wd>, +pages: Nat,
  +i: Re.Bs(), +rs: Md.Bytes(), +max: Nat, +oks: List<&2, Bool>,
  +hno: {Nat.is_le(pages, max) == False{} : Bool}) ->
  {Nt.Program.run(nf, Nt.Program{ps, alloc, run, gs, pages}, i, rs, max, oks) == Nt.End.memory{} : Nt.End}:
  +pr : Nt.Program = Nt.Program{ps, alloc, run, gs, pages}
  %Equal.sym(Bool, Nat.is_le(pages, max), False{}, hno) :
    {Nt.Program.run.if(_, u => Nt.Program.turns(rs, Nt.Program.turn(nf, pr, i, Nt.State{Nil{}, gs, pages, max, oks}), nf, pr)) == Nt.End.memory{} : Nt.End}
  {==}

def source.parts(c_src: Rp.Source) -> List<&2, Nt.Part>:
  match c_src:
    case Rp.Source{rs_f, ss_f, ps_f}:
      Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs_f, ss_f)}, ps_f}

def source.program.eq(c_src: Rp.Source) ->
  {Rp.Source.program(c_src) == Nt.Program{source.parts(c_src), Rt.Rt.alloc(), Rt.Rt.run(), Rp.Start.regs(), Rt.Start.pages()} : Nt.Program}:
  match c_src:
    case Rp.Source{_, _, _}:
      {==}

def prog.run.eq.true(+p: Nt.Program, +nf: Nat, +ps: List<&2, Nt.Part>, +alloc: Nat, +run: Nat, +gs: List<&2, Nt.Wd>, +pages: Nat,
  +i: Re.Bs(), +rs: Md.Bytes(), +max: Nat, +oks: List<&2, Bool>,
  ep: {p == Nt.Program{ps, alloc, run, gs, pages} : Nt.Program},
  +hle: Li.Le(pages, max)) ->
  {Nt.Program.run(nf, p, i, rs, max, oks) ==
   Nt.Program.turns(rs, Nt.Program.turn(nf, p, i, Nt.State{Nil{}, gs, pages, max, oks}), nf, p) : Nt.End}:
  %Equal.sym(Nt.Program, p, Nt.Program{ps, alloc, run, gs, pages}, ep) :
    {Nt.Program.run(nf, _, i, rs, max, oks) ==
     Nt.Program.turns(rs, Nt.Program.turn(nf, _, i, Nt.State{Nil{}, gs, pages, max, oks}), nf, _) : Nt.End}
  prog.run.if.true(nf, ps, alloc, run, gs, pages, i, rs, max, oks, hle)

def prog.run.eq.false(+p: Nt.Program, +nf: Nat, +ps: List<&2, Nt.Part>, +alloc: Nat, +run: Nat, +gs: List<&2, Nt.Wd>, +pages: Nat,
  +i: Re.Bs(), +rs: Md.Bytes(), +max: Nat, +oks: List<&2, Bool>,
  ep: {p == Nt.Program{ps, alloc, run, gs, pages} : Nt.Program},
  +hno: {Nat.is_le(pages, max) == False{} : Bool}) ->
  {Nt.Program.run(nf, p, i, rs, max, oks) == Nt.End.memory{} : Nt.End}:
  %Equal.sym(Nt.Program, p, Nt.Program{ps, alloc, run, gs, pages}, ep) :
    {Nt.Program.run(nf, _, i, rs, max, oks) == Nt.End.memory{} : Nt.End}
  prog.run.if.false(nf, ps, alloc, run, gs, pages, i, rs, max, oks, hno)

def prog.run.of.turns.base(+c_src: Rp.Source, +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +max: Nat, +oks: List<&2, Bool>,
  +hle: Li.Le(Rt.Start.pages(), max)) ->
  {Nt.Program.run(nf, Rp.Source.program(c_src), i, rs, max, oks) ==
   Nt.Program.turns(rs, Nt.Program.turn(nf, Rp.Source.program(c_src), i, Nt.State{Nil{}, Rp.Start.regs(), Rt.Start.pages(), max, oks}), nf, Rp.Source.program(c_src)) : Nt.End}:
  prog.run.eq.true(Rp.Source.program(c_src), nf, source.parts(c_src), Rt.Rt.alloc(), Rt.Rt.run(), Rp.Start.regs(), Rt.Start.pages(), i, rs, max, oks, source.program.eq(c_src), hle)

def prog.run.of.turns(+c_src: Rp.Source, +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +max: Nat, +oks: List<&2, Bool>,
  +regs: List<&2, Nt.Wd>, +eregs: {regs == Rp.Start.regs() : List<&2, Nt.Wd>},
  +hle: Li.Le(Rt.Start.pages(), max)) ->
  {Nt.Program.run(nf, Rp.Source.program(c_src), i, rs, max, oks) ==
   Nt.Program.turns(rs, Nt.Program.turn(nf, Rp.Source.program(c_src), i, Nt.State{Nil{}, regs, Rt.Start.pages(), max, oks}), nf, Rp.Source.program(c_src)) : Nt.End}:
  %Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) :
    {Nt.Program.run(nf, Rp.Source.program(c_src), i, rs, max, oks) ==
     Nt.Program.turns(rs, Nt.Program.turn(nf, Rp.Source.program(c_src), i, Nt.State{Nil{}, _, Rt.Start.pages(), max, oks}), nf, Rp.Source.program(c_src)) : Nt.End}
  prog.run.of.turns.base(c_src, nf, i, rs, max, oks, hle)

def prog.run.short(+c_src: Rp.Source, +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +max: Nat, +oks: List<&2, Bool>,
  +hno: {Nat.is_le(Rt.Start.pages(), max) == False{} : Bool}) ->
  {Nt.Program.run(nf, Rp.Source.program(c_src), i, rs, max, oks) == Nt.End.memory{} : Nt.End}:
  prog.run.eq.false(Rp.Source.program(c_src), nf, source.parts(c_src), Rt.Rt.alloc(), Rt.Rt.run(), Rp.Start.regs(), Rt.Start.pages(), i, rs, max, oks, source.program.eq(c_src), hno)

# LAW 1: a_run_ends_only_as_its_program_does (parameterized by ExecPool)
def EndsOnlyGoal(+c: Rp.Source, +w: List<&2, Word(8n)>, +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +ok: Bool, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>) -> Type:
  Sigma<&2, &1, Nat, f0 => Sigma<&2, &1, List<&2, Bool>, oks =>
    {Nt.Program.run(f0, Rp.Source.program(c), i, rs, Ls.Pages(m), oks) == Nt.End.wrong{} : Nt.End} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) == Ls.End.outcome(Nt.Program.run(f0, Rp.Source.program(c), i, rs, Ls.Pages(m), oks)) : Sv.Spirv.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}>>

def run.ends_only.ok(ok: Bool, +fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>,
  +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>,
  hcomp: CompiledProg(c, ds, w),
  pool: ExecPool(rs, c, Lw.Long(f, turns), fb)) ->
  EndsOnlyGoal(c, w, f, i, rs, m, grows, ok, turns, k, order):
  match ok:
    case False{}:
      with.compiled(EndsOnlyGoal(c, w, f, i, rs, m, grows, False{}, turns, k, order), c, ds, w, hcomp,
        +regs => +top => +ps => +ls => +linked => _ => _ => _ => _ => _ => _ => _ => _ => ew => hlim => _ => _ => _ => _ => _ => _ => _ => _ => _ =>
          (0n, (Nil{}, Inr{Inr{Inr{Inr{
            %Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ew) :
              {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, False{}, turns, k, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}
            Dp.run.refused(f, Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), i, rs, m, grows, turns, k, order, hlim)}}}})))
    case True{}:
      with.compiled(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order), c, ds, w, hcomp,
        +regs => +top => +ps => +ls => +linked => +eregs => _ => elinked => +at_turn => +at_alloc => +at_run => +body_alloc => +body_run => +ew => +hlim => ht8 => +ht24 => +hpl_turn => hpl_alloc => hpl_run => hfind_alloc => hfind_run => henv0 => hbl_turn0 =>
          +prog = Rp.Source.program(c)
          +most = Sv.Spirv.most(m)
          +hmost_lt = Dp.most.lt65536(m)
          +emost = Dp.most.to_nat(m)
          +elen_regs : {List.length(&2, Nt.Wd, regs) == 8n : Nat} =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : {List.length(&2, Nt.Wd, _) == 8n : Nat}; {==})
          +hgs_regs : Li.Le(List.length(&2, Nt.Wd, regs), 8n) =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Li.Le(List.length(&2, Nt.Wd, _), 8n); {==})
          +hrok : Bt.AllOk(regs, Re.Nums{ps, Lk.Labels.trie(ls)}) =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Bt.AllOk(_, Re.Nums{ps, Lk.Labels.trie(ls)}); Bt.start.regs.ok(Re.Nums{ps, Lk.Labels.trie(ls)}))
          with.code.fits(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), hlim,
            +lim => elim => hlen0 =>
              with.boot.run(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order),
                regs, top, Re.Nums{ps, Lk.Labels.trie(ls)}, at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most,
                Bt.start.boot.run(regs, top, Re.Nums{ps, Lk.Labels.trie(ls)}, at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most,
                  hpl_turn, elen_regs, hrok, ht24, hmost_lt, lim, (%Equal.sym(U32, lim, 1073725440, elim) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlen0,
                  +mb => hcd => boot.code.extract.go(
                    Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n),
                    Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c), ps, Lk.Labels.trie(ls), linked, mb, elinked, bodies.len.at(regs, top, c), hcd)),
                +kb => _ => eoom =>
                  with.early(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order),
                    f, Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), i, rs, m, grows, turns, k, order, Sv.Spirv.Outcome.out_of_memory{},
                    Dp.run.early(f, kb, Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), i, rs, m, grows, turns, k, order, Sv.Spirv.Outcome.out_of_memory{}, hlim, eoom),
                    eo =>
                      (0n, (Nil{}, Inr{Inr{Inr{Inl{
                        %Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ew) :
                          {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome}; eo}}}})),
                    end0 =>
                      (0n, (Nil{}, Inr{Inr{Inl{
                        %Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ew) :
                          {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}; end0}}}))),
                +gs_b => +kb => +mb => _ => +s3_b => s2_b => sm1_b => sm2_b => r5_b => +hinv_b => hat_b =>
                  +sb1_b = size_most.to.bound(mb, 1, most, hmost_lt, sm1_b)
                  +hpg_le = boot.pages.le(regs, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), U32.to_nat(most), mb, most, hinv_b, sb1_b)
                  +htop5 = Li.le([top], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{5n}, Li.E.v{0n}, (ht8, Unit{}), {==})
                  +f0 = Lw.Long(f, turns)
                  with.session(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order),
                    TurnsBound(rs, fb), f0, prog, i, rs, Nil{}, regs, Rt.Start.pages(),
                    Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), gs_b, Nil{}, most,
                    run.turns(rs, fb, f0, c, ds, top, ps, ls, at_turn, at_alloc, at_run, body_alloc, body_run,
                      Nil{}, regs, Rt.Start.pages(), True{}, i,
                      Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), mb, gs_b, Nil{}, most,
                      hmost_lt, ht24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run,
                      prog_env.same3(c, ds, top, ps, ls, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb, s3_b, henv0),
                      Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)},
                        Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb,
                        U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_b, hbl_turn0),
                      (hinv_b, (r5_b, (flat_zero.of.none(mb, Mm.Buffers.at(mb, 2), {==}, s2_b),
                        (sb1_b, (size_most.to.bound(mb, 2, most, hmost_lt, sm2_b), ({==}, hgs_regs)))))),
                      hat_b, pool),
                    +oks => _ => ewr =>
                      +erun_eq : {Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks) ==
                                  Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog) : Nt.End} =
                        (%emost : {Nt.Program.run(f0, prog, i, rs, _, oks) == Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog) : Nt.End};
                         prog.run.of.turns(c, f0, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le))
                      (f0, (oks, Inl{Equal.trans(Nt.End, Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks),
                        Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog),
                        Nt.End.wrong{}, erun_eq, ewr)})),
                    +oks => _ => _ => +kt => +vs_on => +mb_on => +b_on => +r_on => hge_t => eon =>
                      +eon_all : {Md.Steps(Nat.add(kb, kt), Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg} =
                        Equal.trans(Md.Cfg, Md.Steps(Nat.add(kb, kt), Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most),
                          Md.Steps(kt, Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), most),
                          Md.Cfg.on{vs_on, mb_on, b_on, r_on}, Hs.steps.add(kb, kt, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), eon)
                      with.prefix.on(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order),
                        f0, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most,
                        steps.prefix.on(f0, Nat.add(kb, kt), Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most,
                          vs_on, mb_on, b_on, r_on, le.add.l(f0, kb, kt, hge_t), eon_all),
                        +vs2 => +mb2 => +b2 => +r2 => eon_f0 =>
                          +ego = Dp.run.goes_on(f, Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), i, rs, m, grows, turns, k, order, vs2, mb2, b2, r2, hlim, eon_f0)
                          (f0, (oks, Inr{Inr{Inl{
                            %Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ew) :
                              {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}; ego}}}))),
                    +oks => _ => +kt => _ => edone =>
                      +erun_eq : {Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks) ==
                                  Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog) : Nt.End} =
                        (%emost : {Nt.Program.run(f0, prog, i, rs, _, oks) == Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog) : Nt.End};
                         prog.run.of.turns(c, f0, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le))
                      +eout : {Ls.End.outcome(End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog))) ==
                               Ls.End.outcome(Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks)) : Sv.Spirv.Outcome} =
                        Equal.cong(Nt.End, Sv.Spirv.Outcome, e => Ls.End.outcome(e),
                          End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog)),
                          Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks),
                          Equal.trans(Nt.End,
                            End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog)),
                            Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog),
                            Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks),
                            end.prepend.nil(Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog)),
                            Equal.sym(Nt.End, Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks),
                              Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog), erun_eq)))
                      +ed_all : {Md.Steps(Nat.add(kb, kt), Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most) == Md.Cfg.end{Ls.End.outcome(Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks))} : Md.Cfg} =
                        Equal.trans(Md.Cfg, Md.Steps(Nat.add(kb, kt), Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most),
                          Md.Steps(kt, Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), most),
                          Md.Cfg.end{Ls.End.outcome(Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks))},
                          Hs.steps.add(kb, kt, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most),
                          Equal.trans(Md.Cfg, Md.Steps(kt, Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), most),
                            Md.Cfg.end{Ls.End.outcome(End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog)))},
                            Md.Cfg.end{Ls.End.outcome(Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks))},
                            edone, Equal.cong(Sv.Spirv.Outcome, Md.Cfg, o => Md.Cfg.end{o},
                              Ls.End.outcome(End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog))),
                              Ls.End.outcome(Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks)), eout)))
                      with.early(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order),
                        f, Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), i, rs, m, grows, turns, k, order, Ls.End.outcome(Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks)),
                        Dp.run.early(f, Nat.add(kb, kt), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), i, rs, m, grows, turns, k, order, Ls.End.outcome(Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks)), hlim, ed_all),
                        eo =>
                          (f0, (oks, Inr{Inl{
                            %Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ew) :
                              {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks)) : Sv.Spirv.Outcome}; eo}})),
                        end0 =>
                          (f0, (oks, Inr{Inr{Inl{
                            %Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ew) :
                              {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}; end0}}})))))))

def run.ends_only_as_program(+fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  valid: {Nt.Program.is_valid(Rp.Source.program(c), ds) == True{} : Bool},
  made: {Ls.Source.bytes(c, most_c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>,
  ok: Bool, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>,
  pool: ExecPool(rs, c, Lw.Long(f, turns), fb)) ->
  EndsOnlyGoal(c, w, f, i, rs, m, grows, ok, turns, k, order):
  run.ends_only.ok(ok, fb, c, ds, w, f, i, rs, m, grows, turns, k, order, compiled.prog.of(c, ds, most_c, w, valid, made), pool)

# LAW 2: a_run_ends_when_its_program_does (parameterized by ExecPool)
def EndsWhenInner(+f: Nat, +nf: Nat, +c: Rp.Source, +w: List<&2, Word(8n)>, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +ok: Bool, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks =>
    @known: {Ls.End.is_known(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), oks)) == True{} : Bool} ->
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), oks)) : Sv.Spirv.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}>

def run.ends_when.ok(ok: Bool, +fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +k: Word(16n),
  +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +order: List<&2, Nat>,
  hcomp: CompiledProg(c, ds, w),
  pool: ExecPool(rs, c, nf, fb)) ->
  EndsWhenInner(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})),
    nf, c, w, i, rs, m, grows, ok, turns, k, order):
  match ok:
    case False{}:
      with.compiled(EndsWhenInner(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})),
          nf, c, w, i, rs, m, grows, False{}, turns, k, order), c, ds, w, hcomp,
        +regs => +top => +ps => +ls => +linked => _ => _ => _ => _ => _ => _ => _ => _ => ew => hlim => _ => _ => _ => _ => _ => _ => _ => _ => _ =>
          +f = Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)}))
          (Nil{}, known => Inr{Inr{
            %Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ew) :
              {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, False{}, turns, k, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome};
            Dp.run.refused(f, Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), i, rs, m, grows, turns, k, order, hlim)}}))
    case True{}:
      with.compiled(EndsWhenInner(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})),
          nf, c, w, i, rs, m, grows, True{}, turns, k, order), c, ds, w, hcomp,
        +regs => +top => +ps => +ls => +linked => +eregs => _ => elinked => +at_turn => +at_alloc => +at_run => +body_alloc => +body_run => +ew => +hlim => ht8 => +ht24 => +hpl_turn => hpl_alloc => hpl_run => hfind_alloc => hfind_run => henv0 => hbl_turn0 =>
          +prog = Rp.Source.program(c)
          +most = Sv.Spirv.most(m)
          +hmost_lt = Dp.most.lt65536(m)
          +emost = Dp.most.to_nat(m)
          +groups = U32.inc(U32{Sd.Word.pad(16n, 16n, k)})
          +k_max = Nat.add(48n, TurnsBound(rs, fb))
          +f = Lw.Bound(k_max, groups)
          +elen_regs : {List.length(&2, Nt.Wd, regs) == 8n : Nat} =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : {List.length(&2, Nt.Wd, _) == 8n : Nat}; {==})
          +hgs_regs : Li.Le(List.length(&2, Nt.Wd, regs), 8n) =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Li.Le(List.length(&2, Nt.Wd, _), 8n); {==})
          +hrok : Bt.AllOk(regs, Re.Nums{ps, Lk.Labels.trie(ls)}) =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Bt.AllOk(_, Re.Nums{ps, Lk.Labels.trie(ls)}); Bt.start.regs.ok(Re.Nums{ps, Lk.Labels.trie(ls)}))
          with.code.fits(EndsWhenInner(f, nf, c, w, i, rs, m, grows, True{}, turns, k, order), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), hlim,
            +lim => elim => hlen0 =>
              with.boot.run(EndsWhenInner(f, nf, c, w, i, rs, m, grows, True{}, turns, k, order),
                regs, top, Re.Nums{ps, Lk.Labels.trie(ls)}, at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most,
                Bt.start.boot.run(regs, top, Re.Nums{ps, Lk.Labels.trie(ls)}, at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most,
                  hpl_turn, elen_regs, hrok, ht24, hmost_lt, lim, (%Equal.sym(U32, lim, 1073725440, elim) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlen0,
                  +mb => hcd => boot.code.extract.go(
                    Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n),
                    Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c), ps, Lk.Labels.trie(ls), linked, mb, elinked, bodies.len.at(regs, top, c), hcd)),
                +kb => hkb => eoom =>
                  (Nil{}, known => Inr{Inl{
                    %Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ew) :
                      {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome};
                    Dp.run.ends(f, kb, Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), i, rs, m, grows, turns, k, order, Sv.Spirv.Outcome.out_of_memory{}, hlim, eoom,
                      lw.bound.mono(kb, k_max, groups, le.add.r(kb, 48n, TurnsBound(rs, fb), hkb)))}}),
                +gs_b => +kb => +mb => hkb => +s3_b => s2_b => sm1_b => sm2_b => r5_b => +hinv_b => hat_b =>
                  +sb1_b = size_most.to.bound(mb, 1, most, hmost_lt, sm1_b)
                  +hpg_le = boot.pages.le(regs, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), U32.to_nat(most), mb, most, hinv_b, sb1_b)
                  +htop5 = Li.le([top], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{5n}, Li.E.v{0n}, (ht8, Unit{}), {==})
                  with.session(EndsWhenInner(f, nf, c, w, i, rs, m, grows, True{}, turns, k, order),
                    TurnsBound(rs, fb), nf, prog, i, rs, Nil{}, regs, Rt.Start.pages(),
                    Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), gs_b, Nil{}, most,
                    run.turns(rs, fb, nf, c, ds, top, ps, ls, at_turn, at_alloc, at_run, body_alloc, body_run,
                      Nil{}, regs, Rt.Start.pages(), True{}, i,
                      Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), mb, gs_b, Nil{}, most,
                      hmost_lt, ht24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run,
                      prog_env.same3(c, ds, top, ps, ls, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb, s3_b, henv0),
                      Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)},
                        Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb,
                        U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_b, hbl_turn0),
                      (hinv_b, (r5_b, (flat_zero.of.none(mb, Mm.Buffers.at(mb, 2), {==}, s2_b),
                        (sb1_b, (size_most.to.bound(mb, 2, most, hmost_lt, sm2_b), ({==}, hgs_regs)))))),
                      hat_b, pool),
                    +oks => _ => ewr =>
                      +erun_eq : {Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks) ==
                                  Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End} =
                        (%emost : {Nt.Program.run(nf, prog, i, rs, _, oks) == Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End};
                         prog.run.of.turns(c, nf, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le))
                      (oks, known =>
                        +ef : {False{} == True{} : Bool} =
                          Equal.trans(Bool, False{}, Ls.End.is_known(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks)), True{},
                            Equal.cong(Nt.End, Bool, e => Ls.End.is_known(e), Nt.End.wrong{}, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks),
                              Equal.sym(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks), Nt.End.wrong{},
                                Equal.trans(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks),
                                  Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog),
                                  Nt.End.wrong{}, erun_eq, ewr))), known)
                        K.ff({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks)) : Sv.Spirv.Outcome} |
                          {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome} |
                          {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}, ef)),
                    +oks => _ => emo => _ => _ => _ => _ => _ => _ => _ =>
                      +erun_eq : {Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks) ==
                                  Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End} =
                        (%emost : {Nt.Program.run(nf, prog, i, rs, _, oks) == Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End};
                         prog.run.of.turns(c, nf, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le))
                      (oks, known =>
                        +ef : {False{} == True{} : Bool} =
                          Equal.trans(Bool, False{}, Ls.End.is_known(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks)), True{},
                            Equal.cong(Nt.End, Bool, e => Ls.End.is_known(e), Nt.End.more{}, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks),
                              Equal.sym(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks), Nt.End.more{},
                                Equal.trans(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks),
                                  Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog),
                                  Nt.End.more{}, erun_eq, emo))), known)
                        K.ff({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks)) : Sv.Spirv.Outcome} |
                          {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome} |
                          {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}, ef)),
                    +oks => _ => +kt => hkt => edone =>
                      +erun_eq : {Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks) ==
                                  Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End} =
                        (%emost : {Nt.Program.run(nf, prog, i, rs, _, oks) == Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End};
                         prog.run.of.turns(c, nf, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le))
                      +eout : {Ls.End.outcome(End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog))) ==
                               Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks)) : Sv.Spirv.Outcome} =
                        Equal.cong(Nt.End, Sv.Spirv.Outcome, e => Ls.End.outcome(e),
                          End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog)),
                          Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks),
                          Equal.trans(Nt.End,
                            End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog)),
                            Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog),
                            Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks),
                            end.prepend.nil(Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog)),
                            Equal.sym(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks),
                              Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog), erun_eq)))
                      +ed_all : {Md.Steps(Nat.add(kb, kt), Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most) == Md.Cfg.end{Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks))} : Md.Cfg} =
                        Equal.trans(Md.Cfg, Md.Steps(Nat.add(kb, kt), Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most),
                          Md.Steps(kt, Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), most),
                          Md.Cfg.end{Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks))},
                          Hs.steps.add(kb, kt, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most),
                          Equal.trans(Md.Cfg, Md.Steps(kt, Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), most),
                            Md.Cfg.end{Ls.End.outcome(End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog)))},
                            Md.Cfg.end{Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks))},
                            edone, Equal.cong(Sv.Spirv.Outcome, Md.Cfg, o => Md.Cfg.end{o},
                              Ls.End.outcome(End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog))),
                              Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks)), eout)))
                      (oks, known => Inl{%Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ew) :
                        {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks)) : Sv.Spirv.Outcome};
                        Dp.run.ends(f, Nat.add(kb, kt), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), i, rs, m, grows, turns, k, order, Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks)), hlim, ed_all,
                          lw.bound.mono(Nat.add(kb, kt), k_max, groups, le.add(kb, 48n, kt, TurnsBound(rs, fb), hkb, hkt)))})))))

def run.ends_when_program_does(+fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  valid: {Nt.Program.is_valid(Rp.Source.program(c), ds) == True{} : Bool},
  made: {Ls.Source.bytes(c, most_c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +k: Word(16n),
  pool: ExecPool(rs, c, nf, fb)) ->
  Sigma<&2, &1, Nat, f =>
    @+grows: List<&2, Maybe<&2, Nat>> -> @+ok: Bool -> @+turns: List<&2, Nat> -> @+order: List<&2, Nat> ->
    EndsWhenInner(f, nf, c, w, i, rs, m, grows, ok, turns, k, order)>:
  +f = Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)}))
  (f, +grows => +ok => +turns => +order =>
    run.ends_when.ok(ok, fb, c, ds, w, nf, i, rs, m, k, grows, turns, order, compiled.prog.of(c, ds, most_c, w, valid, made), pool))

# LAW 3: a_run_ends_with_enough_memory (parameterized by ExecPool)
def run.enough.finish(+fb: Nat, +nf: Nat, +c: Rp.Source, +w: List<&2, Word(8n)>, +code: List<&2, U32>,
  +regs: List<&2, Nt.Wd>, +eregs: {regs == Rp.Start.regs() : List<&2, Nt.Wd>},
  +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +k: Word(16n),
  +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +order: List<&2, Nat>,
  +gs_b: List<&2, Maybe<&2, Nat>>, +kb: Nat,
  +ew: {w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>},
  +hlim: Dp.CodeFits(code),
  +emost: {U32.to_nat(Sv.Spirv.most(m)) == Ls.Pages(m) : Nat},
  +h33_most: Li.Le(Rt.Start.pages(), U32.to_nat(Sv.Spirv.most(m))),
  +hgr_b: {Sv.Spirv.grants(gs_b) == True{} : Bool},
  +hkb: L.Le(kb, 48n),
  known: {Ls.End.is_known(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) == True{} : Bool},
  res: SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c), i, rs, Nil{}, regs, Rt.Start.pages(),
    Md.Steps(kb, Md.Start(code, turns, grows, Con{i, rs}), Sv.Spirv.most(m)), gs_b, Nil{}, Sv.Spirv.most(m))) ->
  {Sv.Spirv.run(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})),
    w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) ==
   Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome}:
  match res:
    case Tuple{+oks, Tuple{hoat, Inl{ewr}}}:
      +most = Sv.Spirv.most(m)
      +prog = Rp.Source.program(c)
      +groups = U32.inc(U32{Sd.Word.pad(16n, 16n, k)})
      +k_max = Nat.add(48n, TurnsBound(rs, fb))
      +f = Lw.Bound(k_max, groups)
      +hall_t = open_all_true.get(gs_b, oks, hoat, hgr_b)
      +e_oks_nil : {Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks) == Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}) : Nt.End} =
        program.run.all_true(nf, prog, i, rs, Ls.Pages(m), oks, hall_t)
      +erun_eq : {Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}) ==
                  Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End} =
        Equal.trans(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}), Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks),
          Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog),
          Equal.sym(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks), Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}), e_oks_nil),
          (%emost : {Nt.Program.run(nf, prog, i, rs, _, oks) == Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End};
           prog.run.of.turns(c, nf, i, rs, U32.to_nat(most), oks, regs, eregs, h33_most)))
      +ef : {False{} == True{} : Bool} =
        Equal.trans(Bool, False{}, Ls.End.is_known(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})), True{},
          Equal.cong(Nt.End, Bool, e => Ls.End.is_known(e), Nt.End.wrong{}, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}),
            Equal.sym(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}), Nt.End.wrong{},
              Equal.trans(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}),
                Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog),
                Nt.End.wrong{}, erun_eq, ewr))), known)
      K.ff({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome}, ef)
    case Tuple{+oks, Tuple{hoat, Inr{Inl{Tuple{emo, _}}}}}:
      +most = Sv.Spirv.most(m)
      +prog = Rp.Source.program(c)
      +groups = U32.inc(U32{Sd.Word.pad(16n, 16n, k)})
      +k_max = Nat.add(48n, TurnsBound(rs, fb))
      +f = Lw.Bound(k_max, groups)
      +hall_t = open_all_true.get(gs_b, oks, hoat, hgr_b)
      +e_oks_nil : {Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks) == Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}) : Nt.End} =
        program.run.all_true(nf, prog, i, rs, Ls.Pages(m), oks, hall_t)
      +erun_eq : {Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}) ==
                  Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End} =
        Equal.trans(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}), Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks),
          Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog),
          Equal.sym(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks), Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}), e_oks_nil),
          (%emost : {Nt.Program.run(nf, prog, i, rs, _, oks) == Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End};
           prog.run.of.turns(c, nf, i, rs, U32.to_nat(most), oks, regs, eregs, h33_most)))
      +ef : {False{} == True{} : Bool} =
        Equal.trans(Bool, False{}, Ls.End.is_known(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})), True{},
          Equal.cong(Nt.End, Bool, e => Ls.End.is_known(e), Nt.End.more{}, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}),
            Equal.sym(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}), Nt.End.more{},
              Equal.trans(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}),
                Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog),
                Nt.End.more{}, erun_eq, emo))), known)
      K.ff({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome}, ef)
    case Tuple{+oks, Tuple{hoat, Inr{Inr{Tuple{+kt, Tuple{hkt, edone}}}}}}:
      +most = Sv.Spirv.most(m)
      +prog = Rp.Source.program(c)
      +groups = U32.inc(U32{Sd.Word.pad(16n, 16n, k)})
      +k_max = Nat.add(48n, TurnsBound(rs, fb))
      +f = Lw.Bound(k_max, groups)
      +hall_t = open_all_true.get(gs_b, oks, hoat, hgr_b)
      +e_oks_nil : {Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks) == Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}) : Nt.End} =
        program.run.all_true(nf, prog, i, rs, Ls.Pages(m), oks, hall_t)
      +erun_eq : {Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}) ==
                  Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End} =
        Equal.trans(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}), Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks),
          Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog),
          Equal.sym(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), oks), Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}), e_oks_nil),
          (%emost : {Nt.Program.run(nf, prog, i, rs, _, oks) == Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog) : Nt.End};
           prog.run.of.turns(c, nf, i, rs, U32.to_nat(most), oks, regs, eregs, h33_most)))
      +eout : {Ls.End.outcome(End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog))) ==
               Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome} =
        Equal.cong(Nt.End, Sv.Spirv.Outcome, e => Ls.End.outcome(e),
          End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog)),
          Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}),
          Equal.trans(Nt.End,
            End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog)),
            Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog),
            Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}),
            end.prepend.nil(Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog)),
            Equal.sym(Nt.End, Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}),
              Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog), erun_eq)))
      +ed_all : {Md.Steps(Nat.add(kb, kt), Md.Start(code, turns, grows, Con{i, rs}), most) == Md.Cfg.end{Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}))} : Md.Cfg} =
        Equal.trans(Md.Cfg, Md.Steps(Nat.add(kb, kt), Md.Start(code, turns, grows, Con{i, rs}), most),
          Md.Steps(kt, Md.Steps(kb, Md.Start(code, turns, grows, Con{i, rs}), most), most),
          Md.Cfg.end{Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}))},
          Hs.steps.add(kb, kt, Md.Start(code, turns, grows, Con{i, rs}), most),
          Equal.trans(Md.Cfg, Md.Steps(kt, Md.Steps(kb, Md.Start(code, turns, grows, Con{i, rs}), most), most),
            Md.Cfg.end{Ls.End.outcome(End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog)))},
            Md.Cfg.end{Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}))},
            edone, Equal.cong(Sv.Spirv.Outcome, Md.Cfg, o => Md.Cfg.end{o},
              Ls.End.outcome(End.prepend(Nil{}, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), nf, prog))),
              Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})), eout)))
      %Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), code), ew) :
        {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome}
      Dp.run.ends(f, Nat.add(kb, kt), code, i, rs, m, grows, turns, k, order, Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})), hlim, ed_all,
        lw.bound.mono(Nat.add(kb, kt), k_max, groups, le.add(kb, 48n, kt, TurnsBound(rs, fb), hkb, hkt)))

def run.enough.branch(has33: Bool, +fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +k: Word(16n),
  +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +order: List<&2, Nat>,
  hcomp: CompiledProg(c, ds, w),
  frames_fit: {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)))), Ls.Pages(m)) == True{} : Bool},
  known: {Ls.End.is_known(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) == True{} : Bool},
  grants: {Sv.Spirv.grants(grows) == True{} : Bool},
  ehas: {Nat.is_le(Rt.Start.pages(), Ls.Pages(m)) == has33 : Bool},
  pool: ExecPool(rs, c, nf, fb)) ->
  {Sv.Spirv.run(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})),
    w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) ==
   Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome}:
  match has33 ehas:
    case False{} +hno:
      with.compiled(
        {Sv.Spirv.run(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})),
          w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) ==
         Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome},
        c, ds, w, hcomp,
        +regs => +top => +ps => +ls => +linked => +eregs => _ => elinked => +at_turn => _ => _ => _ => _ => ew => +hlim => _ => ht24 => hpl_turn => _ => _ => _ => _ => _ => _ =>
          +prog = Rp.Source.program(c)
          +most = Sv.Spirv.most(m)
          +hmost_lt = Dp.most.lt65536(m)
          +emost = Dp.most.to_nat(m)
          +groups = U32.inc(U32{Sd.Word.pad(16n, 16n, k)})
          +k_max = Nat.add(48n, TurnsBound(rs, fb))
          +f = Lw.Bound(k_max, groups)
          +elen_regs : {List.length(&2, Nt.Wd, regs) == 8n : Nat} =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : {List.length(&2, Nt.Wd, _) == 8n : Nat}; {==})
          +hrok : Bt.AllOk(regs, Re.Nums{ps, Lk.Labels.trie(ls)}) =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Bt.AllOk(_, Re.Nums{ps, Lk.Labels.trie(ls)}); Bt.start.regs.ok(Re.Nums{ps, Lk.Labels.trie(ls)}))
          +eshort : {Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}) == Nt.End.memory{} : Nt.End} =
            prog.run.short(c, nf, i, rs, Ls.Pages(m), Nil{}, hno)
          +eout_m : {Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})) == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome} =
            Equal.cong(Nt.End, Sv.Spirv.Outcome, e => Ls.End.outcome(e), Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{}), Nt.End.memory{}, eshort)
          with.code.fits({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome},
            Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), hlim,
            +lim => elim => hlen0 =>
              with.boot.run({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome},
                regs, top, Re.Nums{ps, Lk.Labels.trie(ls)}, at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most,
                Bt.start.boot.run(regs, top, Re.Nums{ps, Lk.Labels.trie(ls)}, at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most,
                  hpl_turn, elen_regs, hrok, ht24, hmost_lt, lim, (%Equal.sym(U32, lim, 1073725440, elim) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlen0,
                  +mb => hcd => boot.code.extract.go(
                    Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n),
                    Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c), ps, Lk.Labels.trie(ls), linked, mb, elinked, bodies.len.at(regs, top, c), hcd)),
                +kb => hkb => eoom =>
                  %Equal.sym(Sv.Spirv.Outcome, Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})), Sv.Spirv.Outcome.out_of_memory{}, eout_m) :
                    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == _ : Sv.Spirv.Outcome}
                  %Equal.sym(List<&2, Word(8n)>, w, Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ew) :
                    {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome}
                  Dp.run.ends(f, kb, Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), i, rs, m, grows, turns, k, order, Sv.Spirv.Outcome.out_of_memory{}, hlim, eoom,
                    lw.bound.mono(kb, k_max, groups, le.add.r(kb, 48n, TurnsBound(rs, fb), hkb))),
                _ => _ => +mb => _ => _ => _ => sm1_b => _ => _ => hinv_b => _ =>
                  +hpg_le = boot.pages.le(regs, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), U32.to_nat(most), mb, most, hinv_b, size_most.to.bound(mb, 1, most, hmost_lt, sm1_b))
                  +ef : {True{} == False{} : Bool} =
                    Equal.trans(Bool, True{}, Nat.is_le(Rt.Start.pages(), Ls.Pages(m)), False{},
                      Equal.sym(Bool, Nat.is_le(Rt.Start.pages(), Ls.Pages(m)), True{},
                        (%emost : {Nat.is_le(Rt.Start.pages(), _) == True{} : Bool}; hpg_le)), hno)
                  K.ft({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome}, ef))))
    case True{} +h33_pg:
      with.compiled(
        {Sv.Spirv.run(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})),
          w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) ==
         Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome},
        c, ds, w, hcomp,
        +regs => +top => +ps => +ls => +linked => +eregs => etop => elinked => +at_turn => +at_alloc => +at_run => +body_alloc => +body_run => ew => +hlim => ht8 => +ht24 => +hpl_turn => hpl_alloc => hpl_run => hfind_alloc => hfind_run => henv0 => hbl_turn0 =>
          +prog = Rp.Source.program(c)
          +most = Sv.Spirv.most(m)
          +hmost_lt = Dp.most.lt65536(m)
          +emost = Dp.most.to_nat(m)
          +groups = U32.inc(U32{Sd.Word.pad(16n, 16n, k)})
          +k_max = Nat.add(48n, TurnsBound(rs, fb))
          +f = Lw.Bound(k_max, groups)
          +elen_regs : {List.length(&2, Nt.Wd, regs) == 8n : Nat} =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : {List.length(&2, Nt.Wd, _) == 8n : Nat}; {==})
          +hgs_regs : Li.Le(List.length(&2, Nt.Wd, regs), 8n) =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Li.Le(List.length(&2, Nt.Wd, _), 8n); {==})
          +hrok : Bt.AllOk(regs, Re.Nums{ps, Lk.Labels.trie(ls)}) =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Bt.AllOk(_, Re.Nums{ps, Lk.Labels.trie(ls)}); Bt.start.regs.ok(Re.Nums{ps, Lk.Labels.trie(ls)}))
          +h33_most : Li.Le(Rt.Start.pages(), U32.to_nat(most)) = (%Equal.sym(Nat, U32.to_nat(most), Ls.Pages(m), emost) : Li.Le(Rt.Start.pages(), _); h33_pg)
          +hfp_most : Li.Le(U32.to_nat(Lk.Frames.pages(U32.from_nat(top))), U32.to_nat(most)) =
            (%Equal.sym(Nat, U32.to_nat(most), Ls.Pages(m), emost) : Li.Le(U32.to_nat(Lk.Frames.pages(U32.from_nat(top))), _);
             %Equal.sym(Nat, top, Lk.Bodies.top(Ls.Source.bodies(c), 8n), etop) : Li.Le(U32.to_nat(Lk.Frames.pages(U32.from_nat(_))), Ls.Pages(m));
             frames_fit)
          +hmost_fp : {U32.is_le(Lk.Frames.pages(U32.from_nat(top)), most) == True{} : Bool} = Bt.u32.le.of.nat(Lk.Frames.pages(U32.from_nat(top)), most, hfp_most)
          +hmost_33 : {U32.is_le(U32.from_nat(Rt.Start.pages()), most) == True{} : Bool} = Bt.u32.le.of.nat(U32.from_nat(Rt.Start.pages()), most, h33_most)
          +hmost_1 : {U32.is_le(1, most) == True{} : Bool} = Bt.u32.le.of.nat(1, most, K.le.trans(1n, Rt.Start.pages(), U32.to_nat(most), {==}, h33_most))
          with.code.fits({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome},
            Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), hlim,
            +lim => elim => hlen0 =>
              with.boot.ok({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome},
                regs, top, Re.Nums{ps, Lk.Labels.trie(ls)}, at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most,
                Bt.start.boot.ok(regs, top, Re.Nums{ps, Lk.Labels.trie(ls)}, at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most,
                  hpl_turn, elen_regs, hrok, ht24, grants, hmost_fp, hmost_33, hmost_1, hmost_lt, lim, (%Equal.sym(U32, lim, 1073725440, elim) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlen0,
                  +mb => hcd => boot.code.extract.go(
                    Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n),
                    Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c), ps, Lk.Labels.trie(ls), linked, mb, elinked, bodies.len.at(regs, top, c), hcd)),
                +gs_b => hgr_b => +kb => +mb => hkb => +s3_b => s2_b => sm1_b => sm2_b => r5_b => hinv_b => hat_b =>
                  +htop5 = Li.le([top], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{5n}, Li.E.v{0n}, (ht8, Unit{}), {==})
                  run.enough.finish(fb, nf, c, w, Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), regs, eregs, i, rs, m, k, grows, turns, order, gs_b, kb, ew, hlim, emost, h33_most, hgr_b, hkb, known,
                    run.turns(rs, fb, nf, c, ds, top, ps, ls, at_turn, at_alloc, at_run, body_alloc, body_run,
                      Nil{}, regs, Rt.Start.pages(), True{}, i,
                      Md.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), turns, grows, Con{i, rs}), most), mb, gs_b, Nil{}, most,
                      hmost_lt, ht24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run,
                      prog_env.same3(c, ds, top, ps, ls, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb, s3_b, henv0),
                      Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)},
                        Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb,
                        U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_b, hbl_turn0),
                      (hinv_b, (r5_b, (flat_zero.of.none(mb, Mm.Buffers.at(mb, 2), {==}, s2_b),
                        (size_most.to.bound(mb, 1, most, hmost_lt, sm1_b), (size_most.to.bound(mb, 2, most, hmost_lt, sm2_b), ({==}, hgs_regs)))))),
                      hat_b, pool)))))

def run.ends_with_enough_memory(+fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  valid: {Nt.Program.is_valid(Rp.Source.program(c), ds) == True{} : Bool},
  made: {Ls.Source.bytes(c, most_c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +k: Word(16n),
  frames_fit: {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)))), Ls.Pages(m)) == True{} : Bool},
  known: {Ls.End.is_known(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) == True{} : Bool},
  pool: ExecPool(rs, c, nf, fb)) ->
  Sigma<&2, &1, Nat, f =>
    @+grows: List<&2, Maybe<&2, Nat>> -> @+turns: List<&2, Nat> -> @+order: List<&2, Nat> ->
    @grants: {Sv.Spirv.grants(grows) == True{} : Bool} ->
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome}>:
  +f = Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)}))
  (f, +grows => +turns => +order => grants =>
    run.enough.branch(Nat.is_le(Rt.Start.pages(), Ls.Pages(m)), fb, c, ds, w, nf, i, rs, m, k, grows, turns, order,
      compiled.prog.of(c, ds, most_c, w, valid, made), frames_fit, known, grants, {==}, pool))

# LAW 4: a_run_is_in_the_subset (corollary of Law 1 + safe)
def outcome.is_unsupported(o: Sv.Spirv.Outcome) -> Bool:
  match o:
    case Sv.Spirv.Outcome.unsupported{}:
      True{}
    case _:
      False{}

def end.outcome.ne.unsupported(e: Nt.End, h: {Ls.End.outcome(e) == Sv.Spirv.Outcome.unsupported{} : Sv.Spirv.Outcome}) -> Empty:
  match e h:
    case Nt.End.halt{+reqs, +out} h0:
      K.ff(Empty, Equal.cong(Sv.Spirv.Outcome, Bool, o => outcome.is_unsupported(o), Sv.Spirv.Outcome.halt{reqs, out}, Sv.Spirv.Outcome.unsupported{}, h0))
    case Nt.End.yield{+reqs} h0:
      K.ff(Empty, Equal.cong(Sv.Spirv.Outcome, Bool, o => outcome.is_unsupported(o), Sv.Spirv.Outcome.yield{reqs}, Sv.Spirv.Outcome.unsupported{}, h0))
    case Nt.End.memory{} h0:
      K.ff(Empty, Equal.cong(Sv.Spirv.Outcome, Bool, o => outcome.is_unsupported(o), Sv.Spirv.Outcome.out_of_memory{}, Sv.Spirv.Outcome.unsupported{}, h0))
    case Nt.End.none{} h0:
      K.ff(Empty, Equal.cong(Sv.Spirv.Outcome, Bool, o => outcome.is_unsupported(o), Sv.Spirv.Outcome.no_result{}, Sv.Spirv.Outcome.unsupported{}, h0))
    case Nt.End.trap{} h0:
      K.ff(Empty, Equal.cong(Sv.Spirv.Outcome, Bool, o => outcome.is_unsupported(o), Sv.Spirv.Outcome.no_result{}, Sv.Spirv.Outcome.unsupported{}, h0))
    case Nt.End.wrong{} h0:
      K.ff(Empty, Equal.cong(Sv.Spirv.Outcome, Bool, o => outcome.is_unsupported(o), Sv.Spirv.Outcome.not_done{}, Sv.Spirv.Outcome.unsupported{}, h0))
    case Nt.End.more{} h0:
      K.ff(Empty, Equal.cong(Sv.Spirv.Outcome, Bool, o => outcome.is_unsupported(o), Sv.Spirv.Outcome.not_done{}, Sv.Spirv.Outcome.unsupported{}, h0))

def run.in_subset.of(+c: Rp.Source, +w: List<&2, Word(8n)>, +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +ok: Bool, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>,
  safe0: @+f0: Nat -> @+oks: List<&2, Bool> -> {Nt.Program.run(f0, Rp.Source.program(c), i, rs, Ls.Pages(m), oks) != Nt.End.wrong{} : Nt.End},
  h: EndsOnlyGoal(c, w, f, i, rs, m, grows, ok, turns, k, order)) ->
  {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) != Sv.Spirv.Outcome.unsupported{} : Sv.Spirv.Outcome}:
  match h:
    case Tuple{+f0, Tuple{+oks, Inl{ewr}}}:
      eu => safe0(f0)(oks)(ewr)
    case Tuple{+f0, Tuple{+oks, Inr{Inl{eout}}}}:
      eu => end.outcome.ne.unsupported(Nt.Program.run(f0, Rp.Source.program(c), i, rs, Ls.Pages(m), oks),
        Equal.trans(Sv.Spirv.Outcome, Ls.End.outcome(Nt.Program.run(f0, Rp.Source.program(c), i, rs, Ls.Pages(m), oks)),
          Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}), Sv.Spirv.Outcome.unsupported{},
          Equal.sym(Sv.Spirv.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}),
            Ls.End.outcome(Nt.Program.run(f0, Rp.Source.program(c), i, rs, Ls.Pages(m), oks)), eout), eu))
    case Tuple{_, Tuple{_, Inr{Inr{Inl{end0}}}}}:
      eu => K.ff(Empty, Equal.cong(Sv.Spirv.Outcome, Bool, o => outcome.is_unsupported(o), Sv.Spirv.Outcome.not_done{}, Sv.Spirv.Outcome.unsupported{},
        Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.Outcome.not_done{}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}), Sv.Spirv.Outcome.unsupported{},
          Equal.sym(Sv.Spirv.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}), Sv.Spirv.Outcome.not_done{}, end0), eu)))
    case Tuple{_, Tuple{_, Inr{Inr{Inr{Inl{eoom}}}}}}:
      eu => K.ff(Empty, Equal.cong(Sv.Spirv.Outcome, Bool, o => outcome.is_unsupported(o), Sv.Spirv.Outcome.out_of_memory{}, Sv.Spirv.Outcome.unsupported{},
        Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.Outcome.out_of_memory{}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}), Sv.Spirv.Outcome.unsupported{},
          Equal.sym(Sv.Spirv.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}), Sv.Spirv.Outcome.out_of_memory{}, eoom), eu)))
    case Tuple{_, Tuple{_, Inr{Inr{Inr{Inr{eref}}}}}}:
      eu => K.ff(Empty, Equal.cong(Sv.Spirv.Outcome, Bool, o => outcome.is_unsupported(o), Sv.Spirv.Outcome.refused{}, Sv.Spirv.Outcome.unsupported{},
        Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.Outcome.refused{}, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}), Sv.Spirv.Outcome.unsupported{},
          Equal.sym(Sv.Spirv.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}), Sv.Spirv.Outcome.refused{}, eref), eu)))

def driver.turns(d: Sv.Spirv.Driver) -> List<&2, Nat>:
  match d:
    case Sv.Spirv.Driver{_, _, _, turns, _, _}:
      turns

def run.in_subset(+fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  valid: {Nt.Program.is_valid(Rp.Source.program(c), ds) == True{} : Bool},
  made: {Ls.Source.bytes(c, most_c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(), d: Sv.Spirv.Driver,
  safe: @+f0: Nat -> @+oks: List<&2, Bool> ->
    {Nt.Program.run(f0, Rp.Source.program(c), i, rs, Ls.Pages(Sv.Spirv.Driver.pages(d)), oks) != Nt.End.wrong{} : Nt.End},
  pool: ExecPool(rs, c, Lw.Long(f, driver.turns(d)), fb)) ->
  {Sv.Spirv.run(f, w, i, rs, d) != Sv.Spirv.Outcome.unsupported{} : Sv.Spirv.Outcome}:
  match d safe pool:
    case Sv.Spirv.Driver{+m, +grows, +ok, +turns, +k, +order} safe0 pool0:
      run.in_subset.of(c, w, f, i, rs, m, grows, ok, turns, k, order, safe0,
        run.ends_only_as_program(fb, c, ds, most_c, w, valid, made, f, i, rs, m, grows, ok, turns, k, order, pool0))
