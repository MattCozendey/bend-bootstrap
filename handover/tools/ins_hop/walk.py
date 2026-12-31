import re
src=open('src/Compiler/Native/impl.bend').read()
w=src[src.index('type Wd is Data:'):]; w=w[:w.index('\n\n')]
W=[]
for c,a in re.findall(r'^  Wd\.(\w+)\{(.*)\}$',w,re.M):
    n=0 if not a.strip() else len(re.sub(r'List<&2, (Word\(8n\)|Wd)>','L',a).split(','))
    W.append((c,'Nt.Wd.%s{%s}'%(c,', '.join('_'*n)),n))
def others(skip,pre,post,body):
    o=''
    for c,p,n in W:
        if c in skip: continue
        q='Nt.Wd.%s{%s}'%(c,', '.join('+a%d'%i for i in range(n)))
        v='Nt.Wd.%s{%s}'%(c,', '.join('a%d'%i for i in range(n)))
        o+=f'    case {pre}{q}{post}:\n      {body.replace("@W",v)}\n'
    return o
CTX='+ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg'
CX='ev, st, m, gs, c'
CXL='ev, H.Low(), st, m, gs, c'
t=open('src/Targets/Spirv/Link/proofs/ins_hop.bend').read()
imps=''.join(l+'\n' for l in t.split('\n') if l.startswith('import') and not l.endswith(' as Ew'))
o='''# From a call of a lane to any later function
# ===========================================
#
# ./ins_hop.bend goes from a function to the one that it goes on with. FACT walk goes over all of them. A lane is before the first instruction of the function f, with its words (Comes). For the answers of the host there is a list oks, so
# that for the run of Native with oks: when it comes to a function with some words and a memory (Passes of ../../../../Compiler/Native/proofs/passes.bend), then so does the machine, in one step or more (Reached); when it ends with a
# word, then the machine is before the return with this word (Finished); when it is a trap, then the machine says so to the host (Failed). oks is the same for all of these ends, so what the machine did so far stays true of the run.

'''+imps+'''import ./ins_hop.bend as H
import ../../Model/impl.bend as Sv
import ../../../../Compiler/Native/proofs/passes.bend as P

# Ends of a walk
# --------------

type Aim is Data:
  Aim.stop{g: P.Stop}
  Aim.last{w: Nt.Wd, s: Nt.State}
  Aim.trap{}

def Reached(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs2 =>
    K.P2(L.Le(1n, k), K.P2(Bl.Same3(I.Mch.m(mc), m2), K.P2(Gw.GrantsKept(I.Mch.gs(mc), gs2), H.Comes(f, us, ev, H.Low(), st, m2, gs2, Sure.Steps(k, I.Mch.cfg(mc), I.Env.most(ev))))))>>>

# f: the function that returns
def Finished(+w: Nt.Wd, +ev: I.Env, +st: I.St, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs2 => Sigma<&2, &2, Nt.Fn, f =>
    K.P2(Bl.Same3(I.Mch.m(mc), m2), K.P2(Gw.GrantsKept(I.Mch.gs(mc), gs2), H.Before(w, I.Env.at(ev, f), H.Low(), st, m2, gs2, Sure.Steps(k, I.Mch.cfg(mc), I.Env.most(ev)))))>>>>

def Failed(+ev: I.Env, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Hs.Stop(I.Mch.cfg(mc), k, Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev))>

# the run up to the next function has the result r: it goes to the end a
def To(a: Aim, +r: Nt.Res, +fs: P.Fs()) -> Data:
  match a:
    case Aim.stop{+g}:
      Ho.Goes(r, fs, g)
    case Aim.last{+w, +s}:
      {Ho.Last(r, fs) == Nt.Res.ret{w, s} : Nt.Res}
    case Aim.trap{}:
      {Ho.Last(r, fs) == Nt.Res.trap{} : Nt.Res}

def Got(a: Aim, +ev: I.Env, +mc: I.Mch) -> Data:
  match a:
    case Aim.stop{P.Stop{_, +f, +us, Nt.State{+w2, +g2, +p2, _, _}}}:
      Reached(f, us, ev, I.St{w2, g2, p2}, mc)
    case Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      Finished(w, ev, I.St{w2, g2, p2}, mc)
    case Aim.trap{}:
      Failed(ev, mc)

def Walks(+nf: Nat, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Has.host(I.Env.most(ev)), I.Mch.gs(mc), oks), @+a: Aim -> To(a, H.HopRun(nf, b, us, st, ev, oks), I.Env.fs(ev)) -> Got(a, ev, mc))>

# Runs with no end
# ----------------

def Res.is_end(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case Nt.Res.trap{}:
      True{}
    case _:
      False{}

def Res.is_ret(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case _:
      False{}

def ends.not(-G: Type, -a: Nt.Res, -r: Nt.Res, e: {a == r : Nt.Res}, x: {Res.is_end(a) == False{} : Bool}, y: {Res.is_end(r) == True{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Res.is_end(r), False{}, Equal.sym(Bool, Res.is_end(r), True{}, y), (%e : {Res.is_end(_) == False{} : Bool}; x)))

def to.wrong(a: Aim, +fs: P.Fs(), -G: Type, h: To(a, Nt.Res.wrong{}, fs)) -> G:
  match a:
    case Aim.stop{+g}:
      Empty.absurd(G, h)
    case Aim.last{+w, +s}:
      ends.not(G, Nt.Res.wrong{}, Nt.Res.ret{w, s}, h, {==}, {==})
    case Aim.trap{}:
      ends.not(G, Nt.Res.wrong{}, Nt.Res.trap{}, h, {==}, {==})

def to.more(a: Aim, +fs: P.Fs(), -G: Type, h: To(a, Nt.Res.more{}, fs)) -> G:
  match a:
    case Aim.stop{+g}:
      Empty.absurd(G, h)
    case Aim.last{+w, +s}:
      ends.not(G, Nt.Res.more{}, Nt.Res.ret{w, s}, h, {==}, {==})
    case Aim.trap{}:
      ends.not(G, Nt.Res.more{}, Nt.Res.trap{}, h, {==}, {==})

def to.trap(a: Aim, +fs: P.Fs(), +ev: I.Env, +mc: I.Mch, h: To(a, Nt.Res.trap{}, fs), f: Failed(ev, mc)) -> Got(a, ev, mc):
  match a:
    case Aim.stop{+g}:
      Empty.absurd(Got(Aim.stop{g}, ev, mc), h)
    case Aim.last{+w, +s}:
      K.ft(Got(Aim.last{w, s}, ev, mc), Equal.cong(Nt.Res, Bool, x => Res.is_ret(x), Nt.Res.ret{w, s}, Nt.Res.trap{}, Equal.sym(Nt.Res, Nt.Res.trap{}, Nt.Res.ret{w, s}, h)))
    case Aim.trap{}:
      f

# the word and the state of the last function
def Res.word(r: Nt.Res) -> Nt.Wd:
  match r:
    case Nt.Res.ret{w, _}:
      w
    case _:
      Nt.Wd.none{}

def Res.state(r: Nt.Res) -> Nt.State:
  match r:
    case Nt.Res.ret{_, s}:
      s
    case _:
      Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}

def to.done(a: Aim, +fs: P.Fs(), +w: Nt.Wd, +st: I.St, +ev: I.Env, +mc: I.Mch, +oks: List<&2, Bool>, +us: List<&2, Nt.Wd>, h: To(a, Nt.Res.ret{Nt.Wd.flat{Con{w, us}, 0n}, I.St.nt(st, ev, oks)}, fs), f: Finished(w, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc)) -> Got(a, ev, mc):
  match a:
    case Aim.stop{+g}:
      Empty.absurd(Got(Aim.stop{g}, ev, mc), h)
    case Aim.last{+v, +s}:
      +e = {h : {Nt.Res.ret{w, I.St.nt(st, ev, oks)} == Nt.Res.ret{v, s} : Nt.Res}}
      %Equal.cong(Nt.Res, Nt.Wd, x => Res.word(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.ret{v, s}, e) : Got(Aim.last{_, s}, ev, mc)
      %Equal.cong(Nt.Res, Nt.State, x => Res.state(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.ret{v, s}, e) : Got(Aim.last{w, _}, ev, mc)
      f
    case Aim.trap{}:
      K.ft(Failed(ev, mc), Equal.cong(Nt.Res, Bool, x => Res.is_ret(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.trap{}, h))

# Two walks, one after the other
# ------------------------------

def add(+ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +k2: Nat) -> {Sure.Steps(Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)) == Sure.Steps(k2, I.Mch.cfg(I.Mch.step(mc, ev, k, m2, gs2)), I.Env.most(ev)) : Md.Cfg}:
  Hs.steps.add(k, k2, I.Mch.cfg(mc), I.Env.most(ev))

def reached.after(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Reached(f, us, ev, st, I.Mch.step(mc, ev, k, m2, gs2))) -> Reached(f, us, ev, st, mc):
  (+k2, (+m3, (+gs3, (+hk, (+s4, (+hg2, c)))))) = h
  (Nat.add(k, k2), (m3, (gs3, (Li.le([k, k2], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hk, Unit{}), {==}), (I.same3.trans(I.Mch.m(mc), m2, m3, s4, s3), (Ss.grants.kept.trans(I.Mch.gs(mc), gs2, gs3, hg, hg2),
    (%Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)), Sure.Steps(k2, I.Mch.cfg(I.Mch.step(mc, ev, k, m2, gs2)), I.Env.most(ev)), add(ev, mc, k, m2, gs2, k2)) : H.Comes(f, us, ev, H.Low(), st, m3, gs3, _); c)))))))

def finished.after(+w: Nt.Wd, +ev: I.Env, +st: I.St, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Finished(w, ev, st, I.Mch.step(mc, ev, k, m2, gs2))) -> Finished(w, ev, st, mc):
  (+k2, (+m3, (+gs3, (+f, (+s4, (+hg2, c)))))) = h
  (Nat.add(k, k2), (m3, (gs3, (f, (I.same3.trans(I.Mch.m(mc), m2, m3, s4, s3), (Ss.grants.kept.trans(I.Mch.gs(mc), gs2, gs3, hg, hg2),
    (%Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)), Sure.Steps(k2, I.Mch.cfg(I.Mch.step(mc, ev, k, m2, gs2)), I.Env.most(ev)), add(ev, mc, k, m2, gs2, k2)) : H.Before(w, I.Env.at(ev, f), H.Low(), st, m3, gs3, _); c)))))))

def failed.after(+ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, h: Failed(ev, I.Mch.step(mc, ev, k, m2, gs2))) -> Failed(ev, mc):
  (+k2, s) = h
  (Nat.add(k, k2), Hs.stop.after(k, k2, I.Mch.cfg(mc), Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev), s))

def got.after(a: Aim, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Got(a, ev, I.Mch.step(mc, ev, k, m2, gs2))) -> Got(a, ev, mc):
  match a:
    case Aim.stop{P.Stop{_, +f, +us, Nt.State{+w2, +g2, +p2, _, _}}}:
      reached.after(f, us, ev, I.St{w2, g2, p2}, mc, k, m2, gs2, s3, hg, h)
    case Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      finished.after(w, ev, I.St{w2, g2, p2}, mc, k, m2, gs2, s3, hg, h)
    case Aim.trap{}:
      failed.after(ev, mc, k, m2, gs2, h)

# Where the run up to the next function ends
# ------------------------------------------

def Done(w: Nt.Wd, '''+CTX+''') -> Data:
  Sigma<&2, &2, Nt.Wd, v => Sigma<&2, &2, List<&2, Nt.Wd>, us => K.P2({Nt.Wd.flat{Con{v, us}, 0n} == w : Nt.Wd}, H.Before(v, '''+CXL+'''))>>

def Next(w: Nt.Wd, '''+CTX+''') -> Data:
  Sigma<&2, &2, Nt.Fn, f => Sigma<&2, &2, List<&2, Nt.Wd>, us => Sigma<&2, &2, Nat, p => K.P2({Nt.Wd.flat{Con{Nt.Wd.fun{f}, us}, 1n+p} == w : Nt.Wd}, H.Comes(f, us, '''+CXL+'''))>>>

def Where(w: Nt.Wd, '''+CTX+''') -> Data:
  Either<&2, &2, Done(w, '''+CX+'''), Next(w, '''+CX+''')>

def ends.word(+us: List<&2, Nt.Wd>, '''+CTX+''', h: H.There.word(us, '''+CXL+''')) -> Where(Nt.Wd.flat{us, 0n}, '''+CX+'''):
  match us h:
    case Con{+v, +vs} b:
      Inl{(v, (vs, ({==}, b)))}
    case Nil{} e:
      Empty.absurd(Where(Nt.Wd.flat{Nil{}, 0n}, '''+CX+'''), e)

def ends.fun(v: Nt.Wd, +vs: List<&2, Nt.Wd>, +p: Nat, '''+CTX+''', h: H.There.fun(Con{v, vs}, '''+CXL+''')) -> Where(Nt.Wd.flat{Con{v, vs}, 1n+p}, '''+CX+'''):
  match v h:
    case Nt.Wd.fun{+f} b:
      Inr{(f, (vs, (p, ({==}, b))))}
'''+others(['fun'],'',' e','Empty.absurd(Where(Nt.Wd.flat{Con{@W, vs}, 1n+p}, '+CX+'), e)')+'''
def ends.funs(+us: List<&2, Nt.Wd>, +p: Nat, '''+CTX+''', h: H.There.fun(us, '''+CXL+''')) -> Where(Nt.Wd.flat{us, 1n+p}, '''+CX+'''):
  match us h:
    case Con{+v, +vs} b:
      ends.fun(v, vs, p, '''+CX+''', b)
    case Nil{} e:
      Empty.absurd(Where(Nt.Wd.flat{Nil{}, 1n+p}, '''+CX+'''), e)

def ends.at(n: Nat, +us: List<&2, Nt.Wd>, '''+CTX+''', h: H.There.at(n, us, '''+CXL+''')) -> Where(Nt.Wd.flat{us, n}, '''+CX+'''):
  match n:
    case 0n:
      ends.word(us, '''+CX+''', h)
    case 1n+(+p):
      ends.funs(us, p, '''+CX+''', h)

def ends.of(w: Nt.Wd, '''+CTX+''', h: H.There(w, '''+CXL+''')) -> Where(w, '''+CX+'''):
  match w h:
    case Nt.Wd.flat{+us, +n} b:
      ends.at(n, us, '''+CX+''', b)
'''+others(['flat'],'',' e','Empty.absurd(Where(@W, '+CX+'), e)')+'''
# Into the code of a function and back: as si.like and out.back of ./ins.bend
# ---------------------------------------------------------------------------

def si.in(+ev: I.Env, +f: Nt.Fn, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +m: Mm.Buffers, h: H.SI(ev, H.Low(), bank, vs, st, m)) -> H.SI(I.Env.at(ev, f), H.Low(), bank, vs, st, m):
  (hi, rest) = h
  (Al.inv.like(I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, vs, H.Cal.saved(H.Low()), bank,
    I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), Re.Marks.at(I.Env.ms(ev), f), Al.like.at(I.Env.ms(ev), f), m, hi), rest)

def si.back(+ev: I.Env, +f: Nt.Fn, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +m: Mm.Buffers, h: H.SI(I.Env.at(ev, f), H.Low(), bank, vs, st, m)) -> H.SI(ev, H.Low(), bank, vs, st, m):
  (hi, rest) = h
  (Al.inv.like(I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, vs, H.Cal.saved(H.Low()), bank,
    I.Env.ps(ev), I.Env.ls(ev), Re.Marks.at(I.Env.ms(ev), f), I.Env.ms(ev), Al.like.back(I.Env.ms(ev), f), m, hi), rest)

def pe.in(+ev: I.Env, +f: Nt.Fn, +m: Mm.Buffers, h: I.Env.pe(ev, m)) -> I.Env.pe(I.Env.at(ev, f), m):
  (hv, (h8, (h24, (hl, (hk, (hb, (hd, hin))))))) = h
  +bs = Ls.Source.bodies(I.Env.c(ev))
  +eh = Re.host.at(I.Env.ms(ev), f)
  ((%eh : {Va.Program.is_valid(_, Rp.Source.program(~Tune.layout(), I.Env.c(ev)), I.Env.ds(ev)) == True{} : Bool}; hv), (h8, (h24, (hl, (hk, (Al.bodies.labels.like(bs, I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), Re.Marks.at(I.Env.ms(ev), f), hb),
    (hd, Al.source.like(I.Env.c(ev), f, I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), m, hin))))))))

def place.back(g: Nt.Fn, +ev: I.Env, +f: Nt.Fn, +a: U32, h: Re.Place.at(I.Env.n(I.Env.at(ev, f)), g, a)) -> Re.Place.at(I.Env.n(ev), g, a):
  h

def comes.back(+g: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +f: Nt.Fn, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: H.Comes(g, us, I.Env.at(ev, f), H.Low(), st, m, gs, c)) -> H.Comes(g, us, ev, H.Low(), st, m, gs, c):
  (+bank, (+at_g, (pl, (si, at)))) = h
  (bank, (at_g, (place.back(g, ev, f, at_g, pl), (si.back(ev, f, bank, us, st, m, si), at))))

'''
o+=open('handover/tools/ins_hop/walk_tail.txt').read()
open('src/Targets/Spirv/Link/proofs/ins_walk.bend','w').write(o)
