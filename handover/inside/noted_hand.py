# what noted.py cannot make by itself
SP='src/Targets/Spirv/Build/proofs/lane/sim_spec.bend'
SP='src/Targets/Spirv/Build/proofs/lane/sim_spec.bend'; PT='src/Compiler/Select/proofs/own/sim_pt.bend'
keys={(PT,'At'),(SP,'Ends.call')}
force=keys|{(SP,'Is.call')}
PR='src/Targets/Spirv/Build/proofs/'
more={'Tp':PR+'lane_tops.bend','La':PR+'lanes_last.bend','N':PR+'lanes_now.bend','S':PR+'lanes_state.bend','Lg':LOG,'Ck':'src/Compiler/Native/proofs/checked.bend','K':'src/Shared/proofs/kit.bend','Hp':'src/Compiler/Runtime/proofs/gc_heap.bend','SsQ':'src/Compiler/Select/proofs/own/sim_spec.bend','Re':'src/Compiler/Select/proofs/rel.bend','Se':'src/Compiler/Select/proofs/sim_env.bend','ShQ':'src/Compiler/Select/proofs/own/sim_heap.bend','E9':'src/Compiler/Select/proofs/sim_entry.bend'}
# these say the top themselves, from the word wk of the frames fs that they have
W='Tp.Top{wk, Tp.Len(fs)}'; E='Tp.Top{N.Call.word(c, ws), Tp.Len(S.Call.frames(c))}'
tops={'sim_tail':{**{x:W for x in'give.end eval.exp eval.other eval.not eval.go app.goto app.imm.of app.imm app.fun app.go'.split()},'end.goto':E,'end.jump':E},'walk_end':{'give.by':W,'give':W},'walk_new':{x:W for x in'new.array new.array.at new.after new.tries new.tree new.hit.of new.hit new.by new.ds new.wrong new.novalue new.novalue.at new.term new'.split()}}
ends={('sim_tail',x) for x in'ret.end eval.end app.end apply.end jump.end'.split()}|{('sim_min','min.give'),('sim_op','push.go')}
extra={'sim_spec':"""# r is the jump g, and says which frames were made: those of the call c above the top t
def Made(+t: Tp.Top, +r: Nt.Res, +g: Nt.Res, +c: Own9.Call, +ws: List<&2, Nt.Wd>, +h: Own9.Here) -> Data:
  Hp.Ex(List<&2, Nat>, as => Gc.And({r == Lg.Logs(as, g) : Nt.Res}, Tp.Track(as, Tp.Here.mem(h), N.Call.word(c, ws), Tp.Top.word(t), Tp.Len(S.Call.frames(c)), Tp.Top.len(t))))

# as Is.call, for a block: from the point with the top t
def Is.callk(+own9: Ow.Own, +t: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And(Made(t, r, Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)), c, ws, h),
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9Q.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

# the last frame of the call c is the word w
def Last.frame(+c: Own9.Call, +ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  Gc.And({N.Call.word(c, ws) == w : Nt.Wd}, Hp.Ex(Fl.Frame, f => Hp.Ex(List<&2, Fl.Frame>, fs => {S.Call.frames(c) == Con{f, fs} : List<&2, Fl.Frame>})))

# for a function of the runtime: r is the jump g and no frame was made, or one, and it is the last one of the call c
def Made.one(+r: Nt.Res, +g: Nt.Res, +c: Own9.Call, +ws: List<&2, Nt.Wd>) -> Data:
  Gc.Alt({r == g : Nt.Res}, Hp.Ex(Nt.Wd, w => Gc.And({r == Lg.Note(g, Ck.Adr(w, 0n)) : Nt.Res}, Last.frame(c, ws, w))))

# as Is.call with no new frame, and v is the word of the frames of c
def Is.at(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, +v: Nt.Wd, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And(Gc.And({r == Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)) : Nt.Res}, {N.Call.word(c, ws) == v : Nt.Wd}),
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9Q.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))
"""}
extra['sim_end']="""def callk.since(+own9: Ow.Own, +t: Tp.Top, +gs: Cl.Funs(), +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, -r: Nt.Res, s: NwQ.Since(own9, x, h, i), g: Ss9Q0.Is.callk(own9, t, gs, i, x, c, p, r)) -> Ss9Q0.Is.callk(own9, t, gs, h, x, c, p, r):
  match g:
    case Tuple{+o, Tuple{+ws, Tuple{+j, Tuple{e, Tuple{f, Tuple{q, Tuple{a, Tuple{good, s2}}}}}}}}:
      (o, (ws, (j, (e, (f, (q, (a, (good, NwQ.join(own9, x, h, i, j, s, s2)))))))))

# A NEW FRAME: what the rest of the run says of the top w, the run with the frame at w says of the top before
def note.callk(+own9: Ow.Own, +t: Tp.Top, +gs: Cl.Funs(), +i: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, +r: Nt.Res, +w: Nt.Wd, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, il: Tp.Is.lane(own9), holds: SsQ.Here.holds(own9, i, Re.Frames.tree(Con{f, fs}), w), nx: {N.Frame.next(Tp.Here.mem(i), w) == Tp.Top.word(t) : Nt.Wd},
  g: Ss9Q0.Is.callk(own9, Tp.Top{w, 1n+Tp.Top.len(t)}, gs, i, x, c, p, r)) -> Ss9Q0.Is.callk(own9, t, gs, i, x, c, p, Lg.Log(Nt.Cell.frame{}, w, r)):
  match g:
    case Tuple{+o, Tuple{+ws, Tuple{+j, Tuple{Tuple{+as, Tuple{e, tr}}, Tuple{nm, Tuple{q, Tuple{a, Tuple{good, Tuple{+b, +after}}}}}}}}}:
      (o, (ws, (j, ((Con{Ck.Adr(w, 0n), as}, (Equal.cong(Nt.Res, Nt.Res, z => Lg.Note(z, Ck.Adr(w, 0n)), r, Lg.Logs(as, Ln9.Go.leg(p, o, ws, SsQ.Here.state(own9, j))), e), (w, ({==}, (Equal.trans(Nt.Wd, N.Frame.next(Tp.Here.mem(j), w), N.Frame.next(Tp.Here.mem(i), w), Tp.Top.word(t), Tp.next.stays(own9, il, b, i, j, after, f, fs, w, holds), nx), tr))))),
        (nm, (q, (a, (good, (b, after)))))))))

def note.memory(+gs: Cl.Funs(), -x: Ss.Fix, -t: Fl.Step, +r: Nt.Res, +w: Nt.Wd, g: Ss9Q0.Ends.memory(gs, x, t, r)) -> Ss9Q0.Ends.memory(gs, x, t, Lg.Log(Nt.Cell.frame{}, w, r)):
  match g:
    case Tuple{Tuple{+s, e}, why}:
      ((s, (%Equal.sym(Nt.Res, Lg.Strip(Lg.Note(r, Ck.Adr(w, 0n))), Lg.Strip(r), Lg.strip.note(r, Ck.Adr(w, 0n))) : {Leg.Last(_, gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}; e)), why)

def note.ends(+own9: Ow.Own, +t: Tp.Top, +gs: Cl.Funs(), +i: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -s: Fl.Step, +r: Nt.Res, +w: Nt.Wd, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, il: Tp.Is.lane(own9), holds: SsQ.Here.holds(own9, i, Re.Frames.tree(Con{f, fs}), w), nx: {N.Frame.next(Tp.Here.mem(i), w) == Tp.Top.word(t) : Nt.Wd},
  e: Ss9Q0.Ends(own9, Tp.Top{w, 1n+Tp.Top.len(t)}, gs, i, x, b, k, n, s, r)) -> Ss9Q0.Ends(own9, t, gs, i, x, b, k, n, s, Lg.Log(Nt.Cell.frame{}, w, r)):
  match e:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{Tuple{g, Inl{Tuple{+u, q}}}}}:
      Inr{Inl{(g, Inl{(u, (%Equal.sym(Nt.Res, r, Leg.done(Nt.Status.none(), u), q) : {Lg.Log(Nt.Cell.frame{}, w, _) == Leg.done(Nt.Status.none(), u) : Nt.Res}; {==}))})}}
    case Inr{Inl{Tuple{g, Inr{q}}}}:
      Inr{Inl{(g, Inr{(%Equal.sym(Nt.Res, r, Nt.Res.trap{}, q) : {Lg.Log(Nt.Cell.frame{}, w, _) == Nt.Res.trap{} : Nt.Res}; {==})})}}
    case Inr{Inr{Inl{Tuple{q, l}}}}:
      Inr{Inr{Inl{((%Equal.sym(Nt.Res, r, Nt.Res.more{}, q) : {Lg.Log(Nt.Cell.frame{}, w, _) == Nt.Res.more{} : Nt.Res}; {==}), l)}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{note.memory(gs, x, s, r, w, g)}}}}
    case Inr{Inr{Inr{Inr{(+j, (+u, (+c, (+p, (e1, (e2, (e3, (l, g))))))))}}}}:
      Inr{Inr{Inr{Inr{(j, (u, (c, (p, (e1, (e2, (e3, (l, note.callk(own9, t, gs, i, x, c, p, r, w, f, fs, il, holds, nx, g)))))))))}}}}
"""
more['Ln9']='src/Targets/Spirv/Build/proofs/lane/sim_spec.bend'; more['Leg']=LEG; more['SeQ']='src/Compiler/Select/proofs/own/sim_env.bend'; more['SpQ0']=OUT+'own_sim_pt.bend'; more['Ab']=PR+'lanes_tasks_above.bend'; more['Mk']='src/Compiler/Runtime/proofs/lane_marked.bend'
extra['sim_op']="""def lane.of(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ0.At(own9, top9, x, p, a)) -> Tp.Is.lane(own9):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{il, _}}}}}}}}:
      il

def got.last(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ0.At(own9, top9, x, p, a), +w: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.snoc(Sp.Pt.ls(p), w), Sp.Pt.n(p)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w))
"""
extra['sim_tail']="""def app.word(d0: Bool, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +wf: Nt.Wd, +wx: Nt.Wd, +wk: Nt.Wd) -> {N.Call.word(Ss.Call.block{f, Fl.Way.fun{d0}, vs, fs}, Own9.Call.ws(d0, wf, wx, wk)) == wk : Nt.Wd}:
  match d0:
    case True{}:
      {==}
    case False{}:
      {==}
"""
T9='@+t9: Tp.Top -> @+q: Sp.Pt -> SpQ0.At(own9, t9, x, q, room) -> Sn9Q0.Sim(own9, t9, gs, x, n, d, q)'
def lastp(t,x):
    # one more parameter, at the end
    i=t.index('('); d=0; j=i
    while 1:
        d+=(t[j] in '([{')-(t[j] in ')]}'); j+=1
        if d==0: return t[:j-1]+', '+x+t[j-1:]
def lasta(t,f,x,k=0):
    # one more argument of each call of f behind the place k
    i=k
    while (i:=t.find(f+'(',i))>=0:
        d=0; j=i+len(f)
        while 1:
            d+=(t[j] in '([{')-(t[j] in ')]}'); j+=1
            if d==0: break
        t=t[:j-1]+', '+x+t[j-1:]; i+=1
    return t
extra['sim_ctor']="""def box.helper(s: Nt.Special) -> {Ck.Among(Lg.Helpers(), Sl.Rt.box(s)) == True{} : Bool}:
  match s:
    case Nt.Special.zero{}:
      {==}
    case Nt.Special.succ{}:
      {==}
    case Nt.Special.wnil{}:
      {==}
    case Nt.Special.wcon{}:
      {==}
    case Nt.Special.u32{}:
      {==}
    case Nt.Special.none{}:
      {==}
"""
def ret9(t):
    # the type that a def gives
    m=re.search(r'\) ->\s*\n?\s*(Ss9Q0\.Ends\(.*)\):\n',t); return m[1]+')'
LG='Lg.Log(Nt.Cell.frame{}, w, '
def close(t,i):
    # the place behind the bracket that closes the one at i
    d=0
    while 1:
        d+=(t[i] in '([{')-(t[i] in ')]}'); i+=1
        if d==0: return i
def ats(ds):
    # the lemmas of sim_makes.bend once more, with the word of the frames of the call: Makes.at
    N9='goto jump give thunk eval.exp eval.rt eval.other eval.not eval.if eval'.split(); o=[]
    def one(n):
        t=ds[n]; V='N.Call.word(c, ws)' if n in('goto','jump') else 'wk'
        t=re.sub(r'(?<![\w.])('+'|'.join(re.escape(x) for x in sorted(N9,key=len,reverse=True))+r')\(',r'\1.at(',t)
        t=t.replace('Makes(own9, gs, h, x, n, ','Makes.at(own9, gs, h, x, n, '+V+', ').replace('same(own9, gs, h, x, n, ','same.at(own9, gs, h, x, n, '+V+', ')
        if n in('goto','jump'): t=re.sub(r'Inl\{(Lr0\.run\.(goto|jump)\([^()]*(\([^()]*\)[^()]*)*\))\}',lambda m:'('+m[1]+', {==})',t)
        return t
    return '''# Once more, with the word of the frames of the call
def Makes.at(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +v: Nt.Wd, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({n == 0n : Nat}, {r == Nt.Res.more{} : Nt.Res}), Hp.Ex(Nat, p => Gc.And({n == 1n+p : Nat}, Ss9Q0.Is.at(own9, gs, h0, x, c, p, v, r))))

def same.at(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -n: Nat, -v: Nt.Wd, -c: Ss.Call, -r: Nt.Res, -q: Nt.Res, g: {r == q : Nt.Res}, h: Makes.at(own9, gs, h0, x, n, v, c, q)) -> Makes.at(own9, gs, h0, x, n, v, c, r):
  %Equal.sym(Nt.Res, r, q, g) : Makes.at(own9, gs, h0, x, n, v, c, _)
  h

# A FRAME BEFORE THE CALL
def note.makes(+own9: Ow.Own, +gs: Cl.Funs(), +h: Ss.Here, +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Call, +r: Nt.Res, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, ef: {S.Call.frames(c) == Con{f, fs} : List<&2, Fl.Frame>}, m: Makes.at(own9, gs, h, x, n, w, c, r)) -> Makes(own9, gs, h, x, n, c, Lg.Log(Nt.Cell.frame{}, w, r)):
  match m:
    case Inl{Tuple{z, q}}:
      Inl{(z, (%Equal.sym(Nt.Res, r, Nt.Res.more{}, q) : {Lg.Log(Nt.Cell.frame{}, w, _) == Nt.Res.more{} : Nt.Res}; {==}))}
    case Inr{Tuple{+p, Tuple{np, Tuple{+o, Tuple{+ws, Tuple{+j, Tuple{Tuple{e, ew}, Tuple{nm, Tuple{q, Tuple{a, Tuple{good, s}}}}}}}}}}}:
      Inr{(p, (np, (o, (ws, (j, (Inr{(w, (Equal.cong(Nt.Res, Nt.Res, z => Lg.Note(z, Ck.Adr(w, 0n)), r, Ln9.Go.leg(p, o, ws, SsQ.Here.state(own9, j)), e), (ew, (f, (fs, ef)))))}, (nm, (q, (a, (good, s))))))))))}

'''+'\n'.join(one(n) for n in N9)
def third(t):
    # code.sim goes down in its code, and the top changes: so the top comes behind the code
    i=0
    while (i:=t.find('code.sim(',i))>=0:
        j=k=i+len('code.sim('); d=0; a=[]
        while d>=0:
            c=t[j]; d+=(c in '([{')-(c in ')]}')
            if d<0 or c==',' and d==0: a.append((k,j)); k=j+1
            j+=1
            if len(a)==5: break
        g=[t[x:y].strip() for x,y in a]; e=', '.join([g[0]]+g[2:]+[g[1]]); t=t[:a[0][0]]+e+t[a[-1][1]:]; i=a[0][0]
    return t
UQ='+uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}'
HELP={'proofs_leg_run':('Lr0.','run.call run.fix.call'),'sim_call':('Sc9Q0.','call.ret fix.ret fix.none fix.more'),'sim_tree':('Tr9Q0.','call.finds call.more call.any'),'walk_fast':('Fa9Q0.','more.end')}
def helped(f,n,t):
    # a call names a helper: u is one of Lg.Helpers, and the run leaves no mark
    own=f in HELP and n in HELP[f][1].split(); b=t.index(':\n') if own else 0
    if own: t=lastp(t,UQ); b=t.index(UQ)
    for g,(a,xs) in HELP.items():
        for x in xs.split():
            for q in ((x,) if g==f else (a+x,)):
                q9=re.compile(r'(?<![\w.])'+re.escape(q)+r'\('); i=b
                while (m:=q9.search(t,i)):
                    if t[max(0,m.start()-4):m.start()]=='def ': i=m.end(); continue
                    j=close(t,m.end()-1); t=t[:j-1]+', '+('uq' if own else '{==}')+t[j-1:]; i=m.end()
    if (f,n)==('proofs_leg_run','run.call'):
        i=t.index('Equal.trans('); a=t[i:]; k=a.index('Nt.Res.words(') if 'Nt.Res.words(' in a else -1
        W9='Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))'
        L='Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, s, fs)'; R='Nt.Res.then(Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))'
        t=t[:i]+f'Equal.trans(Nt.Res, {L}, {W9}, {R}, Lg.guard.yes(u, {W9}, uq), '+a.rstrip().replace(L,W9,1)+')\n'
    if (f,n)==('proofs_leg_run','run.fix.has'):
        i=t.index('v => Nt.Res.words(')+5; j=close(t,i+12); t=t[:i]+'Lg.Guard(u, '+t[i:j]+')'+t[j:]
    if (f,n)==('sim_ctor','box.end'): t=t.replace('t, exps, g, {==})','t, exps, g, box.helper(Nt.Special.of(k0)))')
    if (f,n)==('proofs_leg_run','run.fix.call'):
        W9='Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))'
        assert t.count(W9)==3; i=t.index(W9); j=t.index(W9,i+5); G='Lg.Guard(u, '+W9+')'; R='Leg.need(Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))'
        c=t.index('Equal.trans(',j); z=close(t,c+11)
        t=t[:i]+G+t[i+len(W9):j]+G+t[j+len(W9):c]+f'Equal.trans(Nt.Res, {G}, {W9}, {R}, Lg.guard.yes(u, {W9}, uq), '+t[c:z]+')'+t[z:]
    return t
MEMOF="""def memory.of(+own9: Ow.Own, +gs: Cl.Funs(), +x: Own9.Fix, +t: Fl.Step, +r: Nt.Res, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Own9.Here, +live: Own9Q.Here.live(own9, x, h), +e: {r == Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs) : Nt.Res}, ex: Hp.Ex(Nt.State, u => {Nt.Ins.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs) == Nt.Res.ret{Nt.Status.memory(), u} : Nt.Res}),
  why: Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool}, Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u)))))) -> Ends.memory(own9, gs, x, t, r):
  match ex:
    case Tuple{+s2, em}:
      ((s2, (%Equal.sym(Nt.Res, r, Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), e) : {Lg.Last(_, gs) == Nt.Res.ret{Nt.Status.memory(), s2} : Nt.Res};
        Equal.trans(Nt.Res, Lg.Last(Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), gs), Nt.Ins.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), Nt.Res.ret{Nt.Status.memory(), s2}, Equal.sym(Nt.Res, Nt.Ins.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), Lg.Last(Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), gs), Lg.last(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs)), em))),
        (why, (n, (h, ((%Equal.sym(Nt.Res, r, Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), e) : {Lg.Strip(_) == Leg.jump(n, Nt.Fn.rt{Sl9.Rt.output()}, SmA.Args(), Own9Q.Here.state(own9, h)) : Nt.Res}; out.jump(n, ls, Own9Q.Here.state(own9, h), gs)), live)))))
"""
OUTS="""
# without a word for a number the run goes on with Rt.output, and there is no memory
def Outs(+own9: Ow.Own, +x: Own9.Fix, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, q => Hp.Ex(Own9.Here, h => Gc.And({Lg.Strip(r) == Leg.jump(q, Nt.Fn.rt{Sl9.Rt.output()}, SmA.Args(), Own9Q.Here.state(own9, h)) : Nt.Res}, Own9Q.Here.live(own9, x, h))))

def out.jump(+n: Nat, +ls: List<&2, Nt.Wd>, s: Nt.State, +gs: Cl.Funs()) -> {Lg.Strip(Lg.run(1n+n, Sl9.Ins.memory(), ls, s, gs)) == Leg.jump(n, Nt.Fn.rt{Sl9.Rt.output()}, SmA.Args(), s) : Nt.Res}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}
"""
extra['sim_spec']+=OUTS
more['SmA']='src/Compiler/Select/proofs/sim_memory.bend'; more['Sl9']='src/Compiler/Select/impl.bend'
def noout(t):
    # Ends.memory also says how the run ends (Outs), so it knows the heap
    t=t.replace('Ends.memory(+gs','Ends.memory(+own9: Ow.Own, +gs').replace('Ends.memory(gs,','Ends.memory(own9, gs,').replace('More.or(+gs','More.or(+own9: Ow.Own, +gs').replace('More.or(gs,','More.or(own9, gs,')
    return t.replace('note.memory(+gs','note.memory(+own9: Ow.Own, +gs').replace('note.memory(gs,','note.memory(own9, gs,').replace('; e)), why)','; e)), (why, (q9, (h9, (Equal.trans(Nt.Res, Lg.Strip(Lg.Note(r, Ck.Adr(w, 0n))), Lg.Strip(r), Leg.jump(q9, Nt.Fn.rt{Sl9.Rt.output()}, SmA.Args(), SsQ.Here.state(own9, h9)), Lg.strip.note(r, Ck.Adr(w, 0n)), e9), l9)))))').replace('case Tuple{Tuple{+s, e}, why}:','case Tuple{Tuple{+s, e}, Tuple{why, Tuple{+q9, Tuple{+h9, Tuple{e9, l9}}}}}:')
for k9 in list(extra): extra[k9]=noout(extra[k9])
def hand(f,n,t):
    t=hand1(f,n,t)
    if (f,n)==('sim_spec','memory.of'): return MEMOF
    t=noout(t)
    if (f,n)==('sim_spec','Ends.memory'):
        i=t.index('    Gc.Alt('); t=t[:i]+'    Gc.And('+t[i+4:].rstrip()[:-1]+', Outs(own9, x, r)))\n'
    if (f,n) in (('sim_end','ends.step'),('walk_fast','ends.back')):
        t=re.sub(r'\{\((g|s), (Inl\{\w\}|Inr\{\(.*?\)\})\)\}(?=\}\}\})',r'{(\1, (\2, z9))}',t)
    if (f,n)==('sim_prim','prim.large'):
        i=t.index('memory.of(gs,'); t=t[:i]+t[i:].replace('memory.of(gs,','memory.of(own9, gs,',1).replace('1n+q, Sl.Ins.memory(), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), SpQ.Pt.state(own9, pt),\n','q, Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), Sp.Pt.h(pt), lv,\n',1); t=t.replace('(lv, _) = at','(+lv, _) = at')
    return t
def hand1(f,n,t):
    t=helped(f,n,hand0(f,n,t))
    return third(t) if 'code.sim(' in t else t
def hand0(f,n,t):
    k=(f,n)
    if f in tops and n in tops[f]: t=t.replace('top9',tops[f][n])
    if k==('proofs_leg_run','run.cell'):
        t=t.replace('== Lg.run(n, d, Nt.Wds.snoc(ls, w), k, fs) : Nt.Res}','== Lg.Log(t, w, Lg.run(n, d, Nt.Wds.snoc(ls, w), k, fs)) : Nt.Res}')
        return t.replace('w => s2 => Lg.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs)','+w => s2 => Lg.Log(t, w, Lg.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs))').replace('w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)','+w => s2 => Lg.Log(t, w, Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))')
    if k==('sim_spec','Is.call'):
        a='{r == Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)) : Nt.Res}'; assert a in t,t
        return t.replace(a,'Made.one(r, Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)), c, ws)').replace(' r: Nt.Res)',' +r: Nt.Res)')
    if k==('sim_spec','Ends.call'): return t.replace('Is.call(own9, ','Is.callk(own9, top9, ')
    if k==('own_sim_pt','At'): return re.sub(r'Ss\.T\(SgQ\.Frames\.good\(own9, Me9\.Pt\.fs\(p\)\)\)',lambda m:'Gc.And('+m[0]+', Tp.Topped(own9, top9, Me9.Pt.k(p), Me9.Pt.ls(p), Me9.Pt.h(p), Me9.Pt.fs(p)))',t)
    if k==('own_sim_pt','at.local'): return t.replace('(ge, gf)','(ge, (gf, Tp.topped.local(own9, top9, k, ls, h, fs, a, i, after, w, tp)))').replace('Tuple{ge, gf}','Tuple{ge, Tuple{gf, tp}}')
    if k==('own_sim_pt','at.frame'):
        t=t.replace('Tuple{ge, gf}','Tuple{ge, Tuple{gf, tp}}').replace('SgQ.push(own9, vs, fs, good, gf)','(SgQ.push(own9, vs, fs, good, gf), Tp.topped.new(own9, top9, k, ls, h, Fl.Frame{f, vs}, fs, l, w, got, tp))')
        t=t.replace('+z: Nt.Exp, ','+l: Nat, +w: Nt.Wd, got: {Nt.Wds.get(Me9.Pt.ls(p), l) == Some{w} : Maybe<&2, Nt.Wd>}, ').replace('(p, z, Fl','(p, Nt.Exp.loc{l}, Fl').replace('Exp.holds(own9, z,','Exp.holds(own9, Nt.Exp.loc{l},')
        return t.replace('-> At(own9, top9, ','-> At(own9, Tp.Top{w, 1n+Tp.Top.len(top9)}, ')
    if k==('own_sim_atoms','at.top'): return re.sub(r'(\n\s+)(case .*?):\n(\s+)(\w+)\n',lambda m:m[1]+m[2].replace(m[4]+'}','Tuple{'+m[4]+', _}}')+':\n'+m[3]+m[4]+'\n',t)
    if k==('own_sim_end','frame.word'):
        t=t.replace('SeQ.Evals(own9, Sp.Pt.k(p), Re.Frames.tree(Sp.Pt.fs(p)), Sp.Pt.ls(p), Sp.Pt.h(p))','Tp.Held(own9, top9, Sp.Pt.k(p), Sp.Pt.fs(p), Sp.Pt.ls(p), Sp.Pt.h(p))')
        t=t.replace('Tuple{top, _}','Tuple{top, Tuple{_, Tuple{_, tp}}}'); i=t.rindex('SeQ.exp.eval('); return t[:i]+'Tp.held(own9, top9, k, fs, ls, h, tp, '+t[i:].rstrip()+')\n'
    if k==('sim_atoms','cell.use'):
        L='Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs)'; assert L in t
        return t.replace(L,'Lg.Log(t, w, '+L+')')
    if k in ends:
        for a in('Own9Q.Frame.held(own9, pt)','SeQ.Evals(own9, Sp.Pt.k(pt), Re.Frames.tree(Sp.Pt.fs(pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt))'): t=t.replace(a,'Tp.Held(own9, top9, Sp.Pt.k(pt), Sp.Pt.fs(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt))')
        t=t.replace('SeQ.Evals(own9, k, Re.Frames.tree(fs), ls, h)','Tp.Held(own9, top9, k, fs, ls, h)')
        t,c=re.subn(r'Tuple\{\+wk, Tuple\{(\+?gk), (\+?hk)\}\}:\n(\s+)',lambda m:'Tuple{+wk, Tuple{'+m[1]+', Tuple{'+m[2]+', ek}}}:\n'+m[3]+('%ek : '+ret9(t).replace('top9','_')+'\n'+m[3] if n!='push.go' else ''),t); assert c==1,(k,c)
        if n=='jump.end': t=t.replace('      end.jump(','      %Tp.last.append(ws, wk, Nt.Wd.none{}) : '+ret9(t).replace('top9','Tp.Top{_, Tp.Len(Sp.Pt.fs(pt))}')+'\n      end.jump(')
        if n!='push.go': return t
    if f=='sim_makes' and n in('goto','jump'): return re.sub(r'(Lr0\.run\.(goto|jump)\([^()]*(\([^()]*\)[^()]*)*\))',lambda m:'Inl{'+m[1]+'}',t)
    if k==('sim_take','cell.any') or k==('sim_take','frame'):
        L='Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, j), gs)'; assert t.count('p('+L+')')==1; Q='t' if n=='cell.any' else 'Nt.Cell.frame{}'
        return t.replace(L,'Lg.Log('+Q+', w, '+L+')')
    if k==('sim_rapply','framed'): return t.replace('Mk9Q0.Makes(own9, gs, h3, x, n, ','Mk9Q0.Makes.at(own9, gs, h3, x, n, w, ').replace('Mk9Q0.jump(','Mk9Q0.jump.at(')
    if k==('sim_rapply','more'):
        R='Lg.run(n, Dp.Apply.call(t, 7n), [Sv.Val.word(v, i), w1, wk, w3, w4, w5, Sv.Val.word(rest, l), w], SsQ.Here.state(own9, h3), gs)'; assert t.count(R)==2
        D='Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{rest, Fl.Val.nil{}}}'
        t=t.replace(R,LG+R+')'); i=t.rindex('framed('); j=close(t,i+6)
        return t[:i]+f'Mk9Q0.note.makes(own9, gs, h3, x, n, w, Ss.Call.call{{t, q0, v, a, Con{{{D}, fs}}}}, {R}, {D}, fs, {{==}}, '+t[i:j]+')'+t[j:]
    if k==('sim_reval','pair.go') or k==('sim_reval','pair.last'):
        R='Lg.run(n, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)]), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], SsQ.Here.state(own9, h3), gs)'; assert R in t
        t=t.replace(R,LG+R+')')
        if n=='pair.go': return t
        i=t.index('Mk9Q0.eval.rt('); j=close(t,i+13); D='Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}'
        return t[:i]+f'Mk9Q0.note.makes(own9, gs, h3, x, n, w, Ss.Call.eval{{d, Con{{{D}, fs}}}}, {R}, {D}, fs, {{==}}, '+t[i:j].replace('eval.rt(','eval.rt.at(')+')'+t[j:]
    if f=='sim_rcall' and n in('eval','eval.on'):
        R='Lg.run(n, Sl.Ins.eval(Rt.L(2n), Rt.L(4n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], SsQ.Here.state(own9, h3), gs)'; assert R in t
        t=t.replace(R,LG+R+')')
        if n=='eval': return t
        i=t.index('Mk9Q0.eval('); j=close(t,i+10); D='Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}'
        return t[:i]+f'Mk9Q0.note.makes(own9, gs, h3, x, n, w, Ss.Eval.call(Fl.Val.is_data(u), u, Con{{{D}, fs}}), {R}, {D}, fs, Ab.eval.frames(Fl.Val.is_data(u), u, Con{{{D}, fs}}), '+t[i:j].replace('Mk9Q0.eval(','Mk9Q0.eval.at(')+')'+t[j:]
    if k==('sim_end','ends.since'): return t.replace('call.since(own9, ','callk.since(own9, top9, ')
    if k in(('sim_tail','end.goto'),('sim_tail','end.jump')): return re.sub(r'(Lr0\.run\.(goto|jump)\([^()]*(\([^()]*\)[^()]*)*\))',lambda m:'(Nil{}, ('+m[1]+', ({==}, {==})))',t)
    if k==('sim_tail','app.goto'):
        r=ret9(t); i=t.index('  end.goto('); return t[:i]+'  %app.word(d0, f1, Fl.Val.con{u, vs1}, fs, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk) : '+r.replace('Tp.Top{wk,','Tp.Top{_,')+'\n'+t[i:]
    if f=='own_sim_entry':
        K9={'run.point':('Nt.Exp.loc{Fl.Val.length(vs)}','ws'),'exp.point':('Nt.Exp.loc{1n}','ws'),'frame.point.of':('Nt.Exp.load{Nt.Exp.loc{1n}, 1n}','[w, y]'),'frame.point':('Nt.Exp.load{Nt.Exp.loc{1n}, 1n}','ws'),'fun.point.of':('Nt.Exp.loc{2n}','Con{w, Con{y, Con{k0, more}}}'),'fun.point':('Nt.Exp.loc{2n}','ws'),'start':('Me9.Way.frame(w, Fl.Val.length(vs))','ws')}
        if n in K9: t=lastp(t,'+tp9: Tp.Topped(own9, top9, '+K9[n][0]+', '+K9[n][1]+', h, fs)')
        t=re.sub(r'\(good, gf\)','(good, (gf, tp9))',t)
        if n=='exp.point': t=t.replace('(gf, tp9)','(gf, (%q : Tp.Topped(own9, top9, Nt.Exp.loc{1n}, _, h, fs); tp9))').replace('Tuple{q, Tuple{a, b}}','Tuple{+q, Tuple{a, b}}')
        if n in('frame.point','fun.point'):
            t=t.replace('Tuple{q, ','Tuple{+q, '); t=lasta(t,n+'.of','(%q : Tp.Topped(own9, top9, '+K9[n][0]+', _, h, fs); tp9)',t.index('match i'))
        if n=='start':
            b=t.index('  match w vs:'); u=t[b:]
            u=u.replace('  match w vs:','  match w vs tp9:').replace('case Fl.Way.run{} +vs0:','case Fl.Way.run{} +vs0 +tp:').replace('case Fl.Way.exp{} +vs0:','case Fl.Way.exp{} +vs0 +tp:').replace('case Fl.Way.fun{+d} +vs0:','case Fl.Way.fun{+d} +vs0 +tp:').replace('case Fl.Way.frame{} +vs0:','case Fl.Way.frame{} +vs0 +tp:')
            for q in('run.point','exp.point','fun.point','frame.point'): u=lasta(u,q,'tp')
            t=t[:b]+u
        return t
    if k==('walk_start','new.at'):
        W9=W; r=ret9(t); i=t.index('  Wn9Q0.new('); V='Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}'
        A='SpQ0.At(own9, @, x, Own9.Pt.of(3n, [w0, w1, w2, wk], h, '+V+', fs), Fl.Code.room(Sl.Code.new(fh, fl)))'; assert A.replace('@','top9') in t
        b=t[i:].replace('Wn9Q0.new(own9, top9,','Wn9Q0.new(own9,').replace('top9',W).replace(', at)',', at9)').replace(' at, w, k, nx)',' at9, w, k, nx)')
        return t[:i]+'  +ek = {Tp.topped.value(own9, top9, Nt.Exp.loc{3n}, [w0, w1, w2, wk], h, fs, wk, SpQ0.topped.of(own9, top9, x, Fl.Code.room(Sl.Code.new(fh, fl)), Own9.Pt.of(3n, [w0, w1, w2, wk], h, '+V+', fs), at), SeQ.exp.loc(own9, h, 3n, [w0, w1, w2, wk], wk, {==})) : {'+W+' == top9 : Tp.Top}}\n  +at9 = {(%Equal.sym(Tp.Top, '+W+', top9, ek) : '+A.replace('@','_')+'; at) : '+A.replace('@',W)+'}\n  %ek : '+r.replace('top9','_')+'\n'+b
    if f=='sim_block':
        V='w' if n=='plain.body' else 'Fl.Way.run{}'
        t=lastp(t,'+tp9: Tp.Topped(own9, top9, E9.Way.frame('+V+', Fl.Val.length(vs)), ws2, h2, fs)'); return lasta(t,'EQ0.start','tp9')
    if k==('sim_code','code.sim'):
        i=t.index('So9Q0.sim.push('); j=t.index('+q => +at2 => code.sim(own9, top9, ',i); t=t[:j]+'+t9 => +q => +at2 => code.sim(own9, t9, '+t[j+len('+q => +at2 => code.sim(own9, top9, '):]
    if f=='sim_ctor': t=re.sub(r'(So9Q0\.cell\.op\()',r'\1',t); return lasta(t,'So9Q0.cell.op','{==}')
    if f=='sim_op' and n=='cell.op':
        t=lastp(t,'+no: {Mk.is_frame(t) == False{} : Bool}'); return lasta(t,'cell.point','no',t.index('  Sa9Q0.cell.use('))
    if f=='sim_op' and n=='cell.point':
        t=lastp(t,'no: {Mk.is_frame(t) == False{} : Bool}'); L='Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs)'
        r=ret9(t); i=t.index('  Sa9Q0.bind.point('); assert L in r
        t=t[:i]+'  %Equal.sym(Nt.Res, Lg.Log(t, w, '+L+'), '+L+', Tp.log.not(t, w, '+L+', no)) : '+r.replace(L,'_')+'\n'+t[i:]; j=t.index(r); return t[:j]+r.replace(L,'Lg.Log(t, w, '+L+')')+t[j+len(r):]
    if f=='sim_op' and 'cell.op(' in t and n!='cell.op': t=lasta(t,'cell.op','{==}')
    if f=='sim_op':
        t=t.replace('ih: Sn9Q0.Continue(own9, top9, gs, x, n, d, room)','ih: '+T9) if n in('frame.point','push.made','push.go','push.op','sim.push') else t
        if n in('frame.point','push.made'):
            i=t.index(') ->\n'); t=t[:i]+t[i:].replace('Ends(own9, top9, ','Ends(own9, Tp.Top{w, 1n+Tp.Top.len(top9)}, ',1)
        if n=='frame.point':
            t=t.replace('  ih(','  ih(Tp.Top{w, 1n+Tp.Top.len(top9)}, ').replace('live, after), Sp.Pt.loc(pt), f, vs,','live, after), Sp.Pt.n(pt), w, got.last(own9, top9, x, Nat.add(a, room), pt, at, w), f, vs,')
        if n=='push.go':
            t=t.replace('Sa9Q0.cell.use(own9, top9, gs, x, fine, Sn.Code.steps(x), 1n, n, Fl.Step.next','Sa9Q0.cell.frame(own9, top9, gs, x, fine, Sn.Code.steps(x), 1n, n, Fl.Step.next').replace(', Nt.Cell.frame{}, Con{Nt.Exp.imm',', Con{Nt.Exp.imm',2)
            t=t.replace(', gs, ys, zs,',', gs, Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, wk, ws, zs, Fl.Frame{f, vs}, Sp.Pt.fs(pt), lane.of(own9, top9, x, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), pt, at), Equal.cong(Tp.Top, Nt.Wd, z => Tp.Top.word(z), Tp.Top{wk, Tp.Len(Sp.Pt.fs(pt))}, top9, ek), TREE,',1)
            m=re.search(r'Own9\.frames\.eq\(',t); i=m.start(); d=0; j=m.end()-1
            while 1:
                d+=(t[j] in '([{')-(t[j] in ')]}'); j+=1
                if d==0: break
            t=t.replace('TREE',t[i:j])
        return t
    return t

extra['sim_atoms']=""
after={'own_sim_pt':'''def topped.of(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(own9, top9, x, p, a)) -> Tp.Topped(own9, top9, Me9.Pt.k(p), Me9.Pt.ls(p), Me9.Pt.h(p), Me9.Pt.fs(p)):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, tp}}}}}}}:
      tp
''','sim_atoms':"""def cell.frame(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -y: Nat, -k: Nat, +n: Nat, -s: Fl.Step, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +here: SsQ.Here.live(own9, x, h), +fs: List<&2, Nt.Fun>, +h0: Nt.Wd, +wk: Nt.Wd, +rest: List<&2, Nt.Wd>, +zs: Gc.Tree, +f: Fl.Frame, +ff: List<&2, Fl.Frame>,
  +il: Tp.Is.lane(own9), +ek: {wk == Tp.Top.word(top9) : Nt.Wd}, +tree: {Gc.Tree.cell{Nt.Cell.frame{}, Nt.Cell.is_data(Nt.Cell.frame{}, Con{h0, Con{wk, rest}}), zs} == Re.Frames.tree(Con{f, ff}) : Gc.Tree},
  exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{Con{h0, Con{wk, rest}}} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQ.Made.here(own9, x, h, Nt.Cell.frame{}, Con{h0, Con{wk, rest}}, zs),
  go: @+w: Nt.Wd -> @+i: Ss.Here -> SsQ.Here.live(own9, x, i) -> SsQ.Here.after(own9, Nv.Wds.length(Con{h0, Con{wk, rest}}), h, i) -> SsQ.Here.holds(own9, i, Gc.Tree.cell{Nt.Cell.frame{}, Nt.Cell.is_data(Nt.Cell.frame{}, Con{h0, Con{wk, rest}}), zs}, w) ->
    Ss9Q0.Ends(own9, Tp.Top{w, 1n+Tp.Top.len(top9)}, gs, i, x, y, k, n, s, Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs))) -> Ss9Q0.Ends(own9, top9, gs, h, x, y, k, n, s, Lg.run(n, Nt.Ins.cell{Nt.Cell.frame{}, es, c}, ls, SsQ.Here.state(own9, h), fs)):
  match made:
    case Tuple{+w, Tuple{+i, Tuple{+g, Tuple{live, Tuple{+after, +holds}}}}}:
      +r = {Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs) : Nt.Res}
      St9Q0.ends.same(own9, top9, gs, h, x, y, k, n, s, Lg.run(n, Nt.Ins.cell{Nt.Cell.frame{}, es, c}, ls, SsQ.Here.state(own9, h), fs), Lg.Log(Nt.Cell.frame{}, w, r), Lr0.run.cell(n, Nt.Cell.frame{}, es, c, ls, SsQ.Here.state(own9, h), fs, Con{h0, Con{wk, rest}}, w, SsQ.Here.state(own9, i), exps, g),
        Sn9Q0.ends.since(own9, top9, gs, h, i, x, y, k, n, s, Lg.Log(Nt.Cell.frame{}, w, r), NwQ.one(own9, x, Nv.Wds.length(Con{h0, Con{wk, rest}}), h, i, after, NwQ.cell(own9, x, fine, h, here, Nt.Cell.frame{}, Con{h0, Con{wk, rest}}, w, i, g)),
          Sn9Q0.note.ends(own9, top9, gs, i, x, y, k, n, s, r, w, f, ff, il, (%tree : SsQ.Here.holds(own9, i, _, w); holds), Equal.trans(Nt.Wd, N.Frame.next(Tp.Here.mem(i), w), wk, Tp.Top.word(top9), Tp.cell.next(own9, h, i, h0, wk, rest, w, g), ek), go(w)(i)(live)(after)(holds))))
"""}
