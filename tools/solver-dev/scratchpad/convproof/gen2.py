out=[]
H='-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat'
def Bk(x,lv='l'): return 'V.Val.back(ns, %s, %s)'%(lv,x)
def CL(t,env,d): return 'V.Tm.close(ns, l, %s, %s, %sn)'%(t,env,d)
def LZ(t,env): return 'M.Val.Lazy{%s, %s}'%(t,env)
def LV(t,env): return 'M.Val.Lazy{%s, Con{C.Val.var(l), %s}}'%(t,env)
def LW(t,env): return 'M.Val.Lazy{%s, Con{C.Val.var(1n+l), Con{C.Val.var(l), %s}}}'%(t,env)
def TC(pairs):
    s='rest'
    for (lv,a,b) in reversed(pairs): s='Con{C.Todo.pair{%s, %s, %s}, %s}'%(lv,a,b,s)
    return 'Todo.Conv(ds, ns, %s)'%s
TY={'q':'Bk.Quan','p':'Bk.Quan','k':'T.Label','j':'T.Label','env':'List<&2, M.Val>','enw':'List<&2, M.Val>'}
def ty(n,tm): return TY.get(n, 'T.Tm' if n in tm else 'M.Val')
QE='{Th.Quan.is_eq(q, p) == True{} : Bool}'
def UN(t,env,d): return '{%s == %s : Bk.Term}'%(Bk(LV(t,env),'1n+l') if d==1 else Bk(LW(t,env),'2n+l'), CL(t,env,d))
def cast(c,fa,fb,ta,tb): return '(%%ua : Th.Conv<ds, _, %s>; %%ub : Th.Conv<ds, %s, _>; %s)'%(tb,fa,c)
# name, fields a, fields b, term-typed names, hyps, pairs, valA, valB, rewrite(fn of valA,valB)->str|None, conv expr
S=[]
S.append(('typ',['x'],['y'],[],[],[('l','x','y')],'M.Val.Typ{x}','M.Val.Typ{y}',None,'conv_typ(ds, %s, %s, c1)'%(Bk('x'),Bk('y'))))
TY2=dict(TY); 
S.append(('min',['x','y'],['z','w'],[],[],[('l','x','z'),('l','y','w')],'M.Val.Min{x, y}','M.Val.Min{z, w}',None,'conv_min(ds, %s, %s, %s, %s, c1, c2)'%(Bk('x'),Bk('y'),Bk('z'),Bk('w'))))
S.append(('tup',['q','x','y'],['p','z','w'],[],[('e',QE)],[('l','x','z'),('l','y','w')],'M.Val.Tup{q, x, y}','M.Val.Tup{%s, z, w}','Sp.quan_same(q, p, e)','conv_tup(ds, q, %s, %s, %s, %s, c1, c2)'%(Bk('x'),Bk('y'),Bk('z'),Bk('w'))))
S.append(('eql',['x','y','u'],['z','w','v'],[],[],[('l','x','z'),('l','y','w'),('l','u','v')],'M.Val.Eql{x, y, u}','M.Val.Eql{z, w, v}',None,'conv_eql(ds, %s, %s, %s, %s, %s, %s, c1, c2, c3)'%tuple(Bk(i) for i in 'xyuzwv')))
S.append(('prj',['h','env'],['g','enw'],['h','g'],[],[('l',LZ('h','env'),LZ('g','enw'))],'M.Val.Prj{h, env}','M.Val.Prj{g, enw}',None,'conv_prj(ds, %s, %s, c1)'%(CL('h','env',0),CL('g','enw',0))))
S.append(('mat',['k','h','m','env'],['j','g','n','enw'],['h','m','g','n'],[('e','{T.Label.is_eq(k, j) == True{} : Bool}')],[('l',LZ('h','env'),LZ('g','enw')),('l',LZ('m','env'),LZ('n','enw'))],'M.Val.Mat{k, h, m, env}','M.Val.Mat{%s, g, n, enw}','Sp.label_same(k, j, e)','conv_mat(ds, Mn.Label.back(ns, k), %s, %s, %s, %s, c1, c2)'%(CL('h','env',0),CL('m','env',0),CL('g','enw',0),CL('n','enw',0))))
S.append(('lam',['q','f','env'],['p','g','enw'],['f','g'],[('e','{Th.Quan.is_eq(Th.Quan.lin(q), Th.Quan.lin(p)) == True{} : Bool}'),('ua',UN('f','env',1)),('ub',UN('g','enw',1))],[('1n+l',LV('f','env'),LV('g','enw'))],'M.Val.Lam{q, f, env}','M.Val.Lam{p, g, enw}',None,'conv_lam(ds, q, p, %s, %s, e, %s)'%(CL('f','env',1),CL('g','enw',1),cast('c1',Bk(LV('f','env'),'1n+l'),None,None,CL('g','enw',1)))))
for nm,ct in (('all','All'),('sig','Sig')):
    S.append((nm,['q','x','f','env'],['p','y','g','enw'],['f','g'],[('e',QE),('ua',UN('f','env',1)),('ub',UN('g','enw',1))],[('l','x','y'),('1n+l',LV('f','env'),LV('g','enw'))],'M.Val.%s{q, x, f, env}'%ct,'M.Val.'+ct+'{%s, y, g, enw}','Sp.quan_same(q, p, e)','conv_%s(ds, q, %s, %s, %s, %s, c1, %s)'%(nm,Bk('x'),CL('f','env',1),Bk('y'),CL('g','enw',1),cast('c2',Bk(LV('f','env'),'1n+l'),None,None,CL('g','enw',1)))))
S.append(('rwt',['x','t','f','env'],['y','s','g','enw'],['t','f','s','g'],[('ua',UN('t','env',2)),('ub',UN('s','enw',2))],[('l','x','y'),('2n+l',LW('t','env'),LW('s','enw')),('l',LZ('f','env'),LZ('g','enw'))],'M.Val.Rigid{M.Head.Rwt{x, t, f, env}, Nil{}}','M.Val.Rigid{M.Head.Rwt{y, s, g, enw}, Nil{}}',None,'conv_rwt(ds, %s, %s, %s, %s, %s, %s, c1, %s, c3)'%(Bk('x'),CL('t','env',2),CL('f','env',0),Bk('y'),CL('s','enw',2),CL('g','enw',0),cast('c2',Bk(LW('t','env'),'2n+l'),None,None,CL('s','enw',2)))))
out.append('# The cases\n# ---------\n#\n# One lemma for each pair of weak heads of one form: when the pairs that C.Todo.parts gives\n# for it convert, the two heads convert. A binder asks ua and ub: its body on the new\n# variable, one level up, is its body as its term has it.\n')
for (n,fa,fb,tm,hy,pairs,va,vb,rw,cv) in S:
    sig=', '.join([H]+['+%s: %s'%(x,ty(x,tm)) for x in fa+fb]+['-rest: List<&2, C.Todo>']+['%s: %s'%h for h in hy]+['c: %s'%TC(pairs)])
    vbp=vb%fb[0] if '%s' in vb else vb
    pat='cr'
    for i in range(len(pairs),0,-1): pat='(c%d, %s)'%(i,pat)
    b='  match c:\n    case %s:\n'%pat
    if rw: b+='      %%%s : Done(ds, ns, l, %s, %s, rest)\n'%(rw,va,vb%'_')
    b+='      (%s, cr)'%cv
    out.append('def %s_done(%s) -> Done(ds, ns, l, %s, %s, rest):\n%s\n'%(n,sig,va,vbp,b))
# heads and labels that must be the same
R=[('var','i','j','Nat','{Nat.is_eq(i, j) == True{} : Bool}','K.eq.nat(i, j, e)','M.Val.Rigid{M.Head.Var{%s}, Nil{}}'),
   ('def','i','j','Nat','{Nat.is_eq(i, j) == True{} : Bool}','K.eq.nat(i, j, e)','M.Val.Rigid{M.Head.Def{%s}, Nil{}}'),
   ('out','i','j','List<&2, Word(8n)>','{Nm.Name.same(i, j) == True{} : Bool}','Sp.name_same(i, j, e)','M.Val.Rigid{M.Head.Out{%s}, Nil{}}'),
   ('lab','i','j','T.Label','{T.Label.is_eq(i, j) == True{} : Bool}','Sp.label_same(i, j, e)','M.Val.Lab{%s}')]
for (n,i,j,t,et,ep,v) in R:
    out.append('def %s_conv(%s, +i: %s, +j: %s, +e: %s) -> Th.Conv<ds, %s, %s>:\n  %%%s : Th.Conv<ds, %s, %s>\n  P.conv_refl(ds, %s)\n'%(n,H,t,t,et,Bk(v%'i'),Bk(v%'j'),ep,Bk(v%'i'),Bk(v%'_'),Bk(v%'i')))
RA=Bk('M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}'); RB=Bk('M.Val.Rigid{h, Con{M.Arg{%s, y}, yt}}'); AA='Bk.Term.App{q, %s, %s}'%(Bk('M.Val.Rigid{g, xt}'),Bk('x')); AB='Bk.Term.App{q, %s, %s}'%(Bk('M.Val.Rigid{h, yt}'),Bk('y'))
out.append("""# the term of a call with one argument more
def back_app(-ns: Sh.Names, -l: Nat, g: M.Head, -q: Bk.Quan, -x: M.Val, -xt: List<&2, M.Arg>) -> {%s == %s : Bk.Term}:
  match g:
"""%(RA,AA)+''.join('    case M.Head.%s:\n      {==}\n'%c for c in ['Var{i}','Def{d}','Out{k}','Cut{f}','Rwt{e, P, f, env}']))
out.append("""# an argument more on two calls that stay
def app_conv(%s, +g: M.Head, +h: M.Head, +q: Bk.Quan, +p: Bk.Quan, +x: M.Val, +y: M.Val, +xt: List<&2, M.Arg>, +yt: List<&2, M.Arg>, e: %s, cx: Th.Conv<ds, %s, %s>, cf: Th.Conv<ds, %s, %s>) -> Th.Conv<ds, %s, %s>:
  %%Sp.quan_same(q, p, e) : Th.Conv<ds, %s, %s>
  %%Equal.sym(Bk.Term, %s, %s, back_app(ns, l, g, q, x, xt)) : Th.Conv<ds, _, %s>
  %%Equal.sym(Bk.Term, %s, %s, back_app(ns, l, h, q, y, yt)) : Th.Conv<ds, %s, _>
  conv_app(ds, q, %s, %s, %s, %s, cf, cx)
"""%(H,QE,Bk('x'),Bk('y'),Bk('M.Val.Rigid{g, xt}'),Bk('M.Val.Rigid{h, yt}'),RA,RB%'p',RA,RB%'_',RA,AA,RB%'q',RB%'q',AB,AA,Bk('M.Val.Rigid{g, xt}'),Bk('x'),Bk('M.Val.Rigid{h, yt}'),Bk('y')))
out.append('''# a value that cannot take its argument is the head of its call
def cut_conv(%s, +f: M.Val, +g: M.Val, c: Th.Conv<ds, %s, %s>) -> Th.Conv<ds, %s, %s>:
  c

# the pairs of a C.Todo.if convert only when its test passed
def if_conv(-ds: List<&2, Bk.Def>, -ns: Sh.Names, c: Bool, -pairs: List<&2, C.Todo>, -rest: List<&2, C.Todo>, x: Todo.Conv(ds, ns, C.Todo.if(c, pairs, rest))) -> Sigma<{c == True{} : Bool}, _ => Todo.Conv(ds, ns, pairs)>:
  match c:
    case True{}:
      ({==}, x)
    case False{}:
      Empty.absurd(Sigma<{False{} == True{} : Bool}, _ => Todo.Conv(ds, ns, pairs)>, x)
'''%(H,Bk('f'),Bk('g'),Bk('M.Val.Rigid{M.Head.Cut{f}, Nil{}}'),Bk('M.Val.Rigid{M.Head.Cut{g}, Nil{}}')))
open('cases.bend','w').write('\n'.join(out)+'\n')
