HEAD='''# From a call of a lane to the next function
# ==========================================
#
# As ./ins.bend, for the function that a lane runs. What is below it is any list of callers, so it does not return. The run of Native is that of ../../../../Compiler/Native/proofs/hop.bend: it ends where the function goes on with another one,
# or with its last word. Then the machine is before the first instruction of the other function (Comes), or before the return with this word (Before). A call inside comes back, and ./ins.bend says all of it.
# FACT exec.ins. The text of the instructions is that of ./ins.bend.

'''
AT=lambda bank,pc,gs='gs',c='c',m='m':f'''Aw.At({c}, {m}, {pc}, U32.from_nat(Fr.Fp(1n+Cal.sp(cl), Env.top(ev), {bank})), U32.from_nat(Fr.Alt(1n+Cal.sp(cl), Env.top(ev), {bank})), U32.from_nat(1n+Cal.sp(cl)), Env.two(ev), 4294967295, {gs}, Env.xs(ev), Env.qs(ev))'''
H['Cal']='''# what is below the function: its caller x, and the callers below. Nothing is known of the caller of a lane (Low)
type Cal is Data:
  Cal{x: Fr.Saved, cs: List<&2, Fr.Saved>}

def Low() -> Cal:
  Cal{Fr.Floor{}, Nil{}}

def Cal.x(c: Cal) -> Fr.Saved:
  match c:
    case Cal{x, _}: x
'''
H['Cal.cs']='''def Cal.cs(c: Cal) -> List<&2, Fr.Saved>:
  match c:
    case Cal{_, cs}: cs
'''
H['Cal.saved']='''def Cal.saved(+c: Cal) -> List<&2, Fr.Saved>:
  Con{Cal.x(c), Cal.cs(c)}
'''
H['Cal.sp']='''def Cal.sp(+c: Cal) -> Nat:
  List.length(&2, Fr.Saved, Cal.cs(c))
'''
H['Cal.push']=qual('''def Cal.push(+c: Cal, +pc: U32, +bank: Bool, +vs: List<&2, Nt.Wd>) -> I.Cal:
  I.Cal{bank, pc, vs, Cal.saved(c)}

def HopRun(+nf: Nat, +c: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +ev: Env, +oks: List<&2, Bool>) -> Nt.Res:
  Ho.run(nf, c, vs, St.nt(st, ev, oks), Env.fs(ev))
''')
for n in ('Cal.bank','Cal.pc','Cal.vs'): H[n]=''
H['EnvOk']=qual('''def EnvOk(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat) -> Data:
  K.P2({Md.Has.host(Env.most(ev)) == Re.Nums.has_host(Env.n(ev)) : Bool},
    K.P2(Env.pe(ev, m), Li.Le(Nat.add(d, 1n+Cal.sp(cl)), 15n)))

# the machine is before the return of the word w
def Before(+w: Nt.Wd, +ev: Env, +cl: Cal, +st: St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Bool, bank => Sigma<&2, &2, List<&2, Nt.Wd>, vs => Sigma<&2, &2, U32, pc => Sigma<&2, &2, U32, kc => Sigma<&2, &2, Cd.Ref, re => Sigma<&2, &2, List<&2, Cd.Instr>, xs =>
    K.P2(SI(ev, cl, bank, vs, st, m), K.P2(Bl.Block(Con{Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}, xs}, Env.n(ev), m, pc, kc),
      K.P2(Ct.RefHolds(re, Env.n(ev), w, m, Fr.Fp(1n+Cal.sp(cl), Env.top(ev), bank)), '''+AT('bank','pc')+''')))>>>>>>

# the machine is before the first instruction of the function f, with the words us
def Comes(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: Env, +cl: Cal, +st: St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Bool, bank => Sigma<&2, &2, U32, at_f => K.P2(Re.Place.at(Env.n(ev), f, at_f), K.P2(SI(ev, cl, bank, us, st, m), '''+AT('bank','U32.add(at_f, 1)')+'''))>>

# where the machine is at the end w of a run of hop.bend
def There.word(ws: List<&2, Nt.Wd>, +ev: Env, +cl: Cal, +st: St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  match ws:
    case Con{+w, _}:
      Before(w, ev, cl, st, m, gs, c)
    case Nil{}:
      Empty

def There.fun(ws: List<&2, Nt.Wd>, +ev: Env, +cl: Cal, +st: St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  match ws:
    case Con{Nt.Wd.fun{+f}, +us}:
      Comes(f, us, ev, cl, st, m, gs, c)
    case _:
      Empty

def There.at(n: Nat, +ws: List<&2, Nt.Wd>, +ev: Env, +cl: Cal, +st: St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  match n:
    case 0n:
      There.word(ws, ev, cl, st, m, gs, c)
    case 1n+_:
      There.fun(ws, ev, cl, st, m, gs, c)

# a function that comes has one step less, and it took a step of the machine
def Spent.at(n: Nat, +nf: Nat, +k: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      K.P2({nf == 1n+p : Nat}, L.Le(nf, Nat.add(k, p)))

def Spent(w: Nt.Wd, +nf: Nat, +k: Nat) -> Data:
  match w:
    case Nt.Wd.flat{_, +n}:
      Spent.at(n, nf, k)
    case _:
      Unit

def spent.add.at(n: Nat, +nf: Nat, +nf2: Nat, +k1: Nat, +k2: Nat, +hmore: L.Le(nf, Nat.add(k1, nf2)), +enf: {nf == nf2 : Nat}, h: Spent.at(n, nf2, k2)) -> Spent.at(n, nf, Nat.add(k1, k2)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (e, h2) = h
      (Equal.trans(Nat, nf, nf2, 1n+p, enf, e), Li.le([nf, k1, nf2, k2, p], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}], Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, Li.E.v{4n}}, (hmore, (h2, Unit{})), {==}))

def spent.add(w: Nt.Wd, +nf: Nat, +nf2: Nat, +k1: Nat, +k2: Nat, +hmore: L.Le(nf, Nat.add(k1, nf2)), +enf: {nf == nf2 : Nat}, h: Spent(w, nf2, k2)) -> Spent(w, nf, Nat.add(k1, k2)):
  match w:
    case Nt.Wd.flat{_, +n}:
      spent.add.at(n, nf, nf2, k1, k2, hmore, enf, h)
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
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def There(w: Nt.Wd, +ev: Env, +cl: Cal, +st: St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      There.at(n, ws, ev, cl, st, m, gs, c)
    case _:
      Empty
''')
def eo(name,ret,pat,res): H['env_ok.'+name]=qual(f'''def env_ok.{name}(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(ev, cl, m, d)) -> {ret}:
  {pat} = eo
  {res}
''')
eo('most','{Md.Has.host(Env.most(ev)) == Re.Nums.has_host(Env.n(ev)) : Bool}','(hm, _)','hm')
eo('pe','Env.pe(ev, m)','(_, (hpe, _))','hpe')
eo('hd_sp','Li.Le(Nat.add(d, 1n+Cal.sp(cl)), 15n)','(_, (_, hd))','hd')
H['env_ok.same3']=qual('''def env_ok.same3(+ev: Env, +cl: Cal, +m: Mm.Buffers, +m1: Mm.Buffers, +d: Nat,
  +s3: Bl.Same3(m, m1), eo: EnvOk(ev, cl, m, d)) -> EnvOk(ev, cl, m1, d):
  (hm, (hpe, hd)) = eo
  (hm, (Ss.prog_env.same3(Env.c(ev), Env.ds(ev), Env.top(ev), Env.ps(ev), Env.ls(ev), Env.ms(ev), m, m1, s3, hpe), hd))
''')
NST='Nt.State{ws2, gs_r2, pg2, Md.Max(Env.most(ev)), tail}'
H['ExecOut']=qual('''def HopEnd(+bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +oks: List<&2, Bool>) -> Type:
  Sigma<&2, &1, Nt.Wd, w_out => Sigma<&2, &1, List<&2, Nt.Wd>, ws2 => Sigma<&2, &1, List<&2, Nt.Wd>, gs_r2 => Sigma<&2, &1, Nat, pg2 =>
    Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m2 => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 =>
      Ce.P2T(
        K.P2(L.Le(k, bound),
          K.P2(Gw.GrantsKept(Mch.gs(mc), gs2),
            K.P2(Ic.OpenAllTrue(Md.Has.host(Env.most(ev)), Mch.gs(mc), oks),
              K.P2(Bl.Same3(Mch.m(mc), m2), K.P2(Spent(w_out, nf, k), There(w_out, ev, cl, St{ws2, gs_r2, pg2}, m2, gs2, Sure.Steps(k, Mch.cfg(mc), Env.most(ev)))))))),
        @+tail: List<&2, Bool> ->
          {HopRun(nf, body, vs, st, ev, List.append(&2, Bool, oks, tail)) ==
           Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, Md.Max(Env.most(ev)), tail}} : Nt.Res})>>>>>>>

def HopWrong(+nf: Nat, +ev: Env, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +oks: List<&2, Bool>) -> Data:
  K.P2(Ic.OpenAllTrue(Md.Has.host(Env.most(ev)), Mch.gs(mc), oks), {HopRun(nf, body, vs, st, ev, oks) == Nt.Res.wrong{} : Nt.Res})

def HopMore(+nf: Nat, +ev: Env, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +oks: List<&2, Bool>) -> Data:
  K.P2(Ic.OpenAllTrue(Md.Has.host(Env.most(ev)), Mch.gs(mc), oks), K.P2({HopRun(nf, body, vs, st, ev, oks) == Nt.Res.more{} : Nt.Res},
    Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, U32>, vs_on => Sigma<&2, &2, Mm.Buffers, mb_on => Sigma<&2, &2, Nat, b_on => Sigma<&2, &2, Md.Rest, r_on =>
      K.P2(L.Le(nf, k), K.P2({Md.Rest.reqs(r_on) == Env.qs(ev) : Md.Bytes()}, {Sure.Steps(k, Mch.cfg(mc), Env.most(ev)) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg}))>>>>>))

def HopTrap(+bound: Nat, +nf: Nat, +ev: Env, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +oks: List<&2, Bool>) -> Data:
  K.P2(Ic.OpenAllTrue(Md.Has.host(Env.most(ev)), Mch.gs(mc), oks), K.P2({HopRun(nf, body, vs, st, ev, oks) == Nt.Res.trap{} : Nt.Res},
    Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), Hs.Stop(Mch.cfg(mc), k, Oc.Outcome.no_result{}, Env.qs(ev), Env.most(ev)))>))

def ExecOut(+bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks =>
    Either<&2, &1, HopWrong(nf, ev, body, vs, st, mc, oks),
      Either<&2, &1, HopMore(nf, ev, body, vs, st, mc, oks),
        Either<&2, &1, HopTrap(bound, nf, ev, body, vs, st, mc, oks), HopEnd(bound, nf, ev, cl, body, vs, st, mc, oks)>>>>
''')
SIA=lambda vs,m:f'Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), {vs}, Cal.saved(cl), bank, {m}, Env.most(ev)'
STR='Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}'
H['out.ret']=qual('''def out.end(+b1: Nat, +bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +w_out: Nt.Wd, +k: Nat, +m2: Mm.Buffers,
  +hle: L.Le(b1, bound), +hk: L.Le(k, b1), s3: Bl.Same3(Mch.m(mc), m2),
  er: @+tail: List<&2, Bool> -> {HopRun(nf, body, vs, st, ev, tail) == Nt.Res.ret{w_out, St.nt(st, ev, tail)} : Nt.Res},
  sp: Spent(w_out, nf, k), th: There(w_out, ev, cl, St{St.ws(st), St.gs_r(st), St.pg(st)}, m2, Mch.gs(mc), Sure.Steps(k, Mch.cfg(mc), Env.most(ev)))) ->
  ExecOut(bound, nf, ev, cl, body, vs, st, mc):
  (Nil{}, Inr{Inr{Inr{(w_out, (St.ws(st), (St.gs_r(st), (St.pg(st), (k, (m2, (Mch.gs(mc),
    ((K.le.trans(k, b1, bound, hk, hle), (Gw.grants.kept.same(Mch.gs(mc)), (Is.open_all_true.nil(Env.most(ev), Mch.gs(mc)), (s3, (sp, th))))),
     er))))))))}}})

# before the return of w, after b steps at most
def Arrives(+b: Nat, +w: Nt.Wd, +ev: Env, +cl: Cal, +st: St, +mc: Mch) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m1 => K.P2(L.Le(k, b), K.P2(Bl.Same3(Mch.m(mc), m1), Before(w, ev, cl, St{St.ws(st), St.gs_r(st), St.pg(st)}, m1, Mch.gs(mc), Sure.Steps(k, Mch.cfg(mc), Env.most(ev)))))>>

def ret.before(+ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +e: Nt.Exp, +we: Nt.Wd, +t: Nat, +r: Cd.Out,
  +hsp: Li.Le(2n+Cal.sp(cl), Nu.n16()), +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hn: Ex.NeedRes(e, True{}, t, Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r), Env.n(ev), Env.top(ev), Env.two(ev), St.nt(st, ev, Nil{}), vs, Cal.saved(cl), bank, we, Ex.Exp.budget(e),
    Mch.cfg(mc), Mch.m(mc), pc, 4294967295, '''+STR+''', Env.most(ev))) -> Arrives(Ex.Exp.budget(e), we, ev, cl, st, mc):
  (+k1, (+m1, (+kc1, (+el, (+eh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwe, (rme, (rbe, (nae, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +re = Cd.Exp.ref(e, True{}, t)
  +r1 = Cd.Put(Ma.Op.return{}, re, Cd.Ref.any{}, 0n, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, True{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, Env.n(ev), m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, Env.n(ev), m1, pc1, kc1); hb1)
  +hsi1 = Is.state_inv.of_exp(Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), vs, vs, Cal.saved(cl), bank, Mch.m(mc), m1, Env.most(ev), sm1, hi1, hsi)
  +he1 = Is.ref_holds.of_match(re, Env.n(ev), Env.top(ev), 1n+Cal.sp(cl), bank, we, el, eh, m1, Sp.inv.room(Env.n(ev), Env.top(ev), Env.two(ev), St.nt(st, ev, Nil{}), vs, Cal.saved(cl), bank, m1, hi1), hsp,
    Is.ref_bound.mono(re, Cd.Exp.next(e, True{}, t), Env.top(ev), hut, rbe), rwe, rme, nae)
  (k1, (m1, (hk1, (s3_1, (bank, (vs, (pc1, (kc1, (re, (Ex.Out.xs(r), (hsi1, (hb1a, (he1, at1)))))))))))))

def NoneRes(b: Bool, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +st: St, +q0: Cd.Out, +mc: Mch) -> Data:
  match b:
    case True{}:
      Arrives(4n, Nt.Status.none(), ev, cl, st, mc)
    case False{}:
      Step5R(2n, ev, cl, bank, Nt.Wds.snoc(vs, w), st, q0, mc)

def none.true(+ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +st: St, +mc: Mch, +q0: Cd.Out, +pc1: U32, +k1: Nat, +m1: Mm.Buffers, +hk1: L.Le(k1, 2n), +s3_1: Bl.Same3(Mch.m(mc), m1), +hsi1: SI(ev, cl, bank, Nt.Wds.snoc(vs, w), st, m1),
  at1: AtF(ev, cl, bank, Mch.step0(mc, ev, k1, m1), pc1), peel: Sigma<&2, &2, U32, kc1 => Blk(ev, FixP1(q0), m1, pc1, kc1)>) -> Arrives(4n, Nt.Status.none(), ev, cl, st, mc):
  (+kc1, hbp1) = peel
  +n = Env.n(ev)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{0}}
  +hbp1a : Bl.Block(Con{ins0, Ex.Out.xs(q0)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(q0, ins0) : Bl.Block(_, n, m1, pc1, kc1); hbp1)
  +rnone : Re.Is(n, Nt.Status.none(), 2, 0) = (({==}, Unit{}), (Equal.sym(U32, Re.Number(n, Cd.Word32.k{2}), 2, Ex.number.k(n, 2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0))))
  +he_none : Ct.RefHolds(Cd.Wd.ref(Nt.Status.none()), n, Nt.Status.none(), m1, Fr.Fp(1n+Cal.sp(cl), Env.top(ev), bank)) =
    (2, (0, (rnone, (Equal.sym(U32, Re.Number(n, Cd.Word32.k{2}), 2, Ex.number.k(n, 2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0))))))
  (k1, (m1, (K.le.trans(k1, 2n, 4n, hk1, {==}), (s3_1, (bank, (Nt.Wds.snoc(vs, w), (pc1, (kc1, (Cd.Wd.ref(Nt.Status.none()), (Ex.Out.xs(q0), (hsi1, (hbp1a, (he_none, at1)))))))))))))

def none.false(+ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +q0: Cd.Out, +pc1: U32, +k1: Nat, +m1: Mm.Buffers, +hk1: L.Le(k1, 2n), +s3_1: Bl.Same3(Mch.m(mc), m1), +hsi1: SI(ev, cl, bank, vs, st, m1),
  at1: AtF(ev, cl, bank, Mch.step0(mc, ev, k1, m1), pc1), peel: Sigma<&2, &2, U32, kc1 => Blk(ev, q0, m1, pc1, kc1)>) -> Step5R(2n, ev, cl, bank, vs, st, q0, mc):
  (+kc1, hbq1) = peel
  (k1, (m1, (pc1, (kc1, (hk1, (s3_1, (hbq1, (hsi1, at1))))))))

def none.split(b: Bool, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +st: St, +q0: Cd.Out, +mc: Mch, +pc: U32, +kc: U32,
  +hsi: SI(ev, cl, bank, Nt.Wds.snoc(vs, w), st, Mch.m(mc)), +hb: Blk(ev, FixTr(Nv.Wds.length(vs), q0), Mch.m(mc), pc, kc),
  jr: Ex.JumpRes(Env.n(ev), Env.top(ev), Env.two(ev), St.nt(st, ev, Nil{}), Nt.Wds.snoc(vs, w), Cal.saved(cl), bank,
    Ex.JumpTarget(pc, Cd.Out.count(FixTr(Nv.Wds.length(vs), q0)), Bool.pick(U32, b, Cd.Out.count(FixP1(q0)), Cd.Out.count(q0))),
    2n, Mch.cfg(mc), Mch.m(mc), 4294967295, '''+STR+''', Env.most(ev))) -> NoneRes(b, ev, cl, bank, vs, w, st, q0, mc):
  match b jr:
    case True{} Tuple{+k1, Tuple{+m1, Tuple{+hk1, Tuple{+s3_1, Tuple{sm1, Tuple{_, Tuple{_, Tuple{hi1, at1}}}}}}}}:
      +t = Nv.Wds.length(vs)
      +tr = FixTr(t, q0)
      none.true(ev, cl, bank, vs, w, st, mc, q0, Ex.JumpTarget(pc, Cd.Out.count(tr), Cd.Out.count(FixP1(q0))), k1, m1, hk1, s3_1,
        Is.state_inv.of_exp(Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), Nt.Wds.snoc(vs, w), Nt.Wds.snoc(vs, w), Cal.saved(cl), bank, Mch.m(mc), m1, Env.most(ev), sm1, hi1, hsi), at1,
        Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), FixP1(q0))(Env.n(ev))(m1)(pc)(kc)(Bl.block.same3(Ex.Out.xs(tr), Env.n(ev), Mch.m(mc), m1, pc, kc, s3_1, hb)))
    case False{} Tuple{+k1, Tuple{+m1, Tuple{+hk1, Tuple{+s3_1, Tuple{sm1, Tuple{_, Tuple{_, Tuple{hi1, at1}}}}}}}}:
      +t = Nv.Wds.length(vs)
      +tr = FixTr(t, q0)
      none.false(ev, cl, bank, Nt.Wds.snoc(vs, w), st, mc, q0, Ex.JumpTarget(pc, Cd.Out.count(tr), Cd.Out.count(q0)), k1, m1, hk1, s3_1,
        Is.state_inv.of_exp(Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), Nt.Wds.snoc(vs, w), Nt.Wds.snoc(vs, w), Cal.saved(cl), bank, Mch.m(mc), m1, Env.most(ev), sm1, hi1, hsi), at1,
        Ex.peel.trans(tr, FixP1(q0), q0, Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), FixP1(q0)), Ex.peel.put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))(Env.n(ev))(m1)(pc)(kc)(
          Bl.block.same3(Ex.Out.xs(tr), Env.n(ev), Mch.m(mc), m1, pc, kc, s3_1, hb)))

def none.check(+b: Bool, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +st: St, +q0: Cd.Out, +mc: Mch, +pc: U32, +kc: U32,
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), Env.top(ev)), +hsp: Li.Le(2n+Cal.sp(cl), Nu.n16()), +hbool: Ln.Bools(Ex.Nums.ls(Env.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(Env.n(ev))),
  +hev: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{b} : Maybe<&2, Bool>},
  +hsi: SI(ev, cl, bank, Nt.Wds.snoc(vs, w), st, Mch.m(mc)), +hb: Blk(ev, FixTr(Nv.Wds.length(vs), q0), Mch.m(mc), pc, kc), at: AtF(ev, cl, bank, mc, pc)) -> NoneRes(b, ev, cl, bank, vs, w, st, q0, mc):
  ((_, (_, (_, (hvs_w, _)))), _) = hsi
  +n = Env.n(ev)
  +top = Env.top(ev)
  +t = Nv.Wds.length(vs)
  +fp = Fr.Fp(1n+Cal.sp(cl), top, bank)
  +p1 = FixP1(q0)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs_top, Unit{}), {==})
  +hvs1 : Li.Le(Nv.Wds.length(Nt.Wds.snoc(vs, w)), top) =
    (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : Li.Le(_, top); hvs_top)
  Is.with.has5(n, w, Mch.m(mc), 0, Nat.add(t, fp), NoneRes(b, ev, cl, bank, vs, w, st, q0, mc),
    Is.words.snoc.last(vs, n, Mch.m(mc), 0, fp, w, hvs_w),
    +wl => +wh => +rw => +hh =>
      +hse = Ew.test.val1(Nt.Test.none{}, n, Ew.labels.inj(n, hu), {==})(Cd.Ref.local{t})(Cd.Ref.local{t})(w)(w)(b)(wl)(wh)(wl)(wh)(Mch.m(mc))(fp)(top)(hbool)(Unit{})(Unit{})(Unit{})(Unit{})(hvs_top)(hvs_top)(hh)(hh)(rw)(rw)(hev)
      none.split(b, ev, cl, bank, vs, w, st, q0, mc, pc, kc, hsi, hb,
        Ex.steps.put(Cd.Test.steps(Nt.Test.none{}, Cd.Ref.local{t}, Cd.Ref.local{t}), Cd.Out.count(p1), Cd.Out.count(q0), p1, b,
          n, top, Env.two(ev), St.nt(st, ev, Nil{}), Nt.Wds.snoc(vs, w), Cal.saved(cl), bank,
          Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, '''+STR+''', Env.most(ev),
          Ic.state_inv.gs8('''+SIA('Nt.Wds.snoc(vs, w)','Mch.m(mc)')+''', hsi), hvs1, htop, hsp, {==}, hse,
          Ic.state_inv.inv('''+SIA('Nt.Wds.snoc(vs, w)','Mch.m(mc)')+''', hsi), hb, at)))
''')
DROP|={'out.ret'}
def swap_ret(p):
    i=p.index('      +t = Nv.Wds.length(vs)\n      out.ret(')
    return p[:i]+'''      +t = Nv.Wds.length(vs)
      +r1 = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r)
      +hsp = env_ok.hsp(ev, cl, Mch.m(mc), d, eo)
      ret.done(nf, e, we, r, ev, cl, bank, vs, st, mc, eve,
        ret.before(ev, cl, bank, vs, st, mc, pc, e, we, t, r, hsp, hsi,
          Is.exp.need.of_code(e, True{}, t, r1, Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), Nil{}, vs, Cal.saved(cl), bank, we, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, '''+STR+''', Env.most(ev), t,
            Ic.state_inv.gs8('''+SIA('vs','Mch.m(mc)')+''', hsi), K.le.refl(t), hvs_top, htop_o, hsp, env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo), hve,
            K.p2.fst(Ex.ExpOk(Is.ScrubExp(e), Env.n(ev)), Is.InstrWordsOk(Ex.Out.xs(r), Env.n(ev)), Is.need.ok.one(e, True{}, t, Ma.Op.return{}, Cd.Ref.any{}, 0, Cd.Word32.k{0}, r, Env.n(ev), t, env_ok.bools(ev), hve, hiw)), eve,
            Ic.state_inv.inv('''+SIA('vs','Mch.m(mc)')+''', hsi), hb, at)))
'''
RETDONE='''def ret.done(+nf: Nat, +e: Nt.Exp, +we: Nt.Wd, +r: Cd.Out, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +eve: {ExpRun(e, vs, st) == Some{we} : Maybe<&2, Nt.Wd>}, h: Arrives(Ex.Exp.budget(e), we, ev, cl, st, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.ret{e}, Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc):
  (+k, (+m1, (+hk, (+s3, b)))) = h
  out.end(Ex.Exp.budget(e), InsBound(nf, Nt.Ins.ret{e}, Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc, Nt.Wd.flat{Con{we, Nil{}}, 0n}, k, m1,
    K.le.add(Ex.Exp.budget(e), 2n), hk, s3,
    +tail => Equal.trans(Nt.Res, HopRun(nf, Nt.Ins.ret{e}, vs, st, ev, tail),
      Nt.Res.word(ExpRun(e, vs, st), w => Ho.done(w, St.nt(st, ev, tail))), Ho.done(we, St.nt(st, ev, tail)),
      ins.run.ret(nf, e, vs, St.nt(st, ev, tail), Env.fs(ev)),
      Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Ho.done(w, St.nt(st, ev, tail))), ExpRun(e, vs, st), Some{we}, eve)), Unit{}, b)

'''
H['exec.ret.of']=qual(RETDONE)+qual(re.sub(r'(?<![\w.])InsRun\(','HopRun(',swap_ret(ch['exec.ret.of'])).replace('w => Nt.Res.ret{w, St.nt(st, ev, Nil{})}','w => Ho.done(w, St.nt(st, ev, Nil{}))'))
def jump_true(n,p):
    F='f' if 'jump' in n else 'g'
    p=p.replace('+ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)','+ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)')
    # the end is at the place of the function: what may stand before its code comes with the next function
    c='f' if F=='f' else 'g'; b0='Ct.Exps.budget(es)' if F=='f' else 'b1'
    x=p.index('          j2 : Is.JumpOut5('); y=p.index('          with.jump5(',x); p=p[:x]+p[y:]
    p=re.sub(r'with\.jump5\(Nat\.add\('+re.escape(b0)+r', 2n\)',lambda _:'with.jump5('+b0,p).replace('ws_args, st, to_'+c+', mc,','ws_args, st, at_'+c+', mc,')
    p=re.sub(r'(?<![\w.])j2,','jo,',p).replace('=> hl_'+c+' =>','=> _ =>')
    i=p.rindex('              +eo1 : EnvOk('); j=p.rindex('              out.lift('); k=p.rindex('                +oks =>'); l=p.rindex('                go_callee(')
    b1='Ct.Exps.budget(es)' if F=='f' else 'b1'; bg='body_f' if F=='f' else 'body_g'; I_='Nt.Ins.jump{f, es}' if F=='f' else 'Nt.Ins.goto{e, es}'; at='at_f' if F=='f' else 'at_g'; hpl='hpl_f' if F=='f' else 'hpl_g'
    er=p[k:l].rstrip()
    assert er.endswith(','); er=er[:-1]
    er=er.replace('InsRun(p, %s, ws_args, st, ev, oks)'%bg,'Ho.tail(p, %s, ws_args, I.St.nt(st, ev, oks))'%F)
    hle='K.le.trans(%s, Nat.add(%s, 2n), Nat.add(Nat.add(%s, 2n), FnBound(p, Env.fs(ev))), K.le.add(%s, 2n), K.le.add(Nat.add(%s, 2n), FnBound(p, Env.fs(ev))))'%((b1,)*5)
    return p[:i]+f'''              out.end({b1}, InsBound(1n+p, {I_}, Env.fs(ev)), 1n+p, ev, cl, {I_}, vs, st, mc, Nt.Wd.flat{{Con{{Nt.Wd.fun{{{F}}}, ws_args}}, 1n+p}}, k1, m1,
                {hle}, hk1, s3_1,
{er},
                ({{==}}, Ct.le.add(1n, k1, p, p, hge1, K.le.refl(p))), (Bool.not(bank), ({at}, ({hpl}, (hsi_1, at_1)))))))
'''
def ins_fix(p):
    # callee
    a=p.split('exec.sub(p, ev, ')
    out_=a[0]
    for x in a[1:]:
        if x.startswith('Nt.Fn.rt{u}'):
            out_+='I.exec.sub(p, ev, '+x.replace('exec.ins(p, body_f','I.exec.ins(p, body_f',1)
        else: out_+='exec.sub(p, ev, '+x
    p=out_
    # jump, goto: no callee
    p=re.sub(r'hb0, at,\n        \+ws_args => \+g => [^\n]*\n          exec\.sub\(p, ev, g,[^\n]*\n[^\n]*\n[^\n]*at_1\)\)\)','hb0, at)',p)
    assert 'exec.sub(p, ev, g' not in p
    return p
def lift4(p):
    i=p.index('    case Tuple{+oks2, Inr{Inr{Inr{Tuple{+w_out')
    q=p[i:]
    q=q.replace('Tuple{s3_2, Tuple{hsi2, at2}}','Tuple{s3_2, Tuple{hs2, ht2}}')
    a=q.index('             (hsi2,\n'); b=q.index('at2))))),')
    q=q[:a]+'''             (spent.add(w_out, nf, nf2, k1, k2, hmore, enf, hs2), (%Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k1, k2), Mch.cfg(mc), Env.most(ev)),
                Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), Hs.steps.add(k1, k2, Mch.cfg(mc), Env.most(ev))) :
                There(w_out, ev, cl, St{ws3, gs_r3, pg3}, m2, gs2, _);
              ht2)))))),'''+q[b+len('at2))))),'):]
    q=q.replace('      +sp0 = Cal.sp(cl)\n','')
    return p[:i]+q
def nodat(p):
    p=re.sub(r'\n  hdat1: Dat\(cl, m1\), hb_tr1',r'\n  hb_tr1',p)
    p=re.sub(r'\n  \+hvs2_top: [^\n]*Env\.top\(ev\)\),','',p)
    p=p.replace('hvs_top, hvs2_top, hsp','hvs_top, hsp').replace('        dat.same3(cl, m1, m2, s3_2, hdat1), hsi2,','        hsi2,')
    p=p.replace('hvs1, env_ok.hvc(ev, cl, m_t, d, eo_t), env_ok.hsp','hvs1, env_ok.hsp').replace(' dat.same3(cl, m_t, m1, s3_1, env_ok.dat(ev, cl, m_t, d, eo_t)), hb_tr1',' hb_tr1')
    return p
def ret_check(p):
    p=nodat(p).replace('\n  hdat2: Dat(cl, m2),','')
    # true: before the return
    i=p.index('    case Some{True{}} +etrue:'); j=p.index('    case Some{False{}} +efalse:')
    t=p[i:j]
    a=t.index('      with.ret5('); b=t.index('        +k3 => +m3')
    t=t[:a]+'''      with.arrives(4n, Nt.Status.none(), ev, cl, st2, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2),
        ExecOut(bound, 1n+p, ev, cl, body, vs, st, mc),
        none.check(True{}, ev, cl, bank, vs, w_out, st2, q0, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_call, 4), kc_tr, hvs_top, hsp, hbool, hu, etrue, hsi2, hb_tr2, at2),
'''+t[b:]
    t=t.replace('s3_3 => hsi3 => at3 =>','s3_3 => ht3 =>').replace('          +sp0 = Cal.sp(cl)\n','')
    t=t.replace('(oks1, Inr{Inr{Inr{(Nt.Status.none(),','(oks1, Inr{Inr{Inr{(Nt.Wd.flat{Con{Nt.Status.none(), Nil{}}, 0n},')
    a=t.index('              (hsi3,\n'); b=t.index('at3))))),')
    t=t[:a]+'''              (Unit{}, (%Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k12, k3), Mch.cfg(mc), Env.most(ev)),
                 Sure.Steps(k3, Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), Env.most(ev)),
                 steps.add2(k1, k2, k3, Mch.cfg(mc), Env.most(ev))) :
                 Before(Nt.Status.none(), ev, cl, St{St.ws(st2), St.gs_r(st2), St.pg(st2)}, m3, gs2, _);
               ht3)))))),'''+t[b+len('at3))))),'):]
    t=t.replace('Nt.Res.ret{Nt.Status.none(), St.nt(st2, ev, tail)}','Ho.done(Nt.Status.none(), St.nt(st2, ev, tail))')
    f=p[j:]
    a=f.index('        Is.step.fix.none_check('); b=f.index('        +k3 => +m3')
    f=f[:a]+'''        none.check(False{}, ev, cl, bank, vs, w_out, st2, q0, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_call, 4), kc_tr, hvs_top, hsp, hbool, hu, efalse, hsi2, hb_tr2, at2),
'''+f[b:]
    p=p[:i]+t+f
    return '''def with.arrives(+b: Nat, +w: Nt.Wd, +ev: Env, +cl: Cal, +st: St, +mc: Mch, R: Type, h: Arrives(b, w, ev, cl, st, mc),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> L.Le(k1, b) -> Bl.Same3(Mch.m(mc), m1) -> Before(w, ev, cl, St{St.ws(st), St.gs_r(st), St.pg(st)}, m1, Mch.gs(mc), Sure.Steps(k1, Mch.cfg(mc), Env.most(ev))) -> R) -> R:
  (+k1, (+m1, (hk, (s3, b1)))) = h
  k(k1)(m1)(hk)(s3)(b1)

'''+p
