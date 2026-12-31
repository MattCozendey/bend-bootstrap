# mkcut.py: writes cut.bend. The facts for one k are shown by Tt.by
from taut import *
B0='WORKTREE/src/Targets/Pair/proofs/link/'
o_=open(B0+'cut.bend').read(); o_=o_[:o_.index('# Another list of what was done')]
has=lambda xs,k:A(f'I.has({xs}, {k})')
eq=lambda j,k:A(f'U32.is_eq({j}, {k})')
sn=lambda v,k:A(f'seen({v}, {k})')
ls=lambda a,b:A(f'I.g.less(o, {a}, {b})')
hc=lambda j,xs,k:o(eq(j,k),has(xs,k))   # I.has(Con{j, xs}, k)
def OA(v,w,xs,ys,k): return so(o(sn(v,k),xs(k)),o(sn(w,k),ys(k)))
def OB(xs,ys,n,k): return so(ys(k),o(xs(k),an(ls(k,n),xs(n))))
def OC(v,w,xs,k): return so(sn(w,k),o(sn(v,k),xs(k)))
X=lambda k:has('xs',k); Y=lambda k:has('ys',k); XC=lambda k:hc('j','xs',k); YC=lambda k:hc('j','ys',k)
P1=lambda f,xs,ys,k:f"over.a(v, w, o, {xs}, {ys}, n, {k}, h)"
def P_(i,k,xs='xs',ys='ys'): return f"over.{i}(v, w, o, {xs}, {ys}, n, {k}, h)"
W3=('one','two','out')
U=lambda n:', '.join(['_']*n)
o_+=f'''# Another list of what was done
# -----------------------------

# all that was seen or is in xs is seen or in ys. What is in ys is in xs, or is older than n, which is in xs. All that is seen now was seen or is in xs
def Over.at(+v: L.View, +w: L.View, +o: I.Ranks(), +xs: L.Us(), +ys: L.Us(), +n: U32, +k: U32) -> Data:
  K.P2(So({bend(OA('v','w',X,Y,'k'))}), K.P2(So({bend(OB(X,Y,'n','k'))}), So({bend(OC('v','w',X,'k'))})))

def Over(+v: L.View, +w: L.View, +o: I.Ranks(), +xs: L.Us(), +ys: L.Us(), +n: U32) -> Data:
  Ev.Every(k => Over.at(v, w, o, xs, ys, n, k))
'''
for i,(f,t) in enumerate((('a',OA('v','w',X,Y,'k')),('b',OB(X,Y,'n','k')),('c',OC('v','w',X,'k')))):
    pat=['Tuple{a, _}','Tuple{_, Tuple{a, _}}','Tuple{_, Tuple{_, a}}'][i]
    o_+=f'''
def over.{f}.of(-v: L.View, -w: L.View, -o: I.Ranks(), -xs: L.Us(), -ys: L.Us(), -n: U32, -k: U32, h: Over.at(v, w, o, xs, ys, n, k)) -> So({bend(t)}):
  match h:
    case {pat}:
      a

def over.{f}(-v: L.View, -w: L.View, -o: I.Ranks(), -xs: L.Us(), -ys: L.Us(), -n: U32, +k: U32, h: Over(v, w, o, xs, ys, n)) -> So({bend(t)}):
  over.{f}.of(v, w, o, xs, ys, n, k, Ev.out(j => Over.at(v, w, o, xs, ys, n, j), h, k))
'''
o_+=f'''
type Shift is Data:
  Shift{{v: L.View, w: L.View, o: I.Ranks(), xs: L.Us(), ys: L.Us(), n: U32, j: U32, ks: L.Us(), e: U32}}

def cons.know(q: Shift) -> Data:
  match q:
    case Shift{{+v, +w, +o, +xs, +ys, +n, _, _, _}}:
      Over(v, w, o, xs, ys, n)

def cons.goal(q: Shift, +k: U32) -> Data:
  match q:
    case Shift{{+v, +w, +o, +xs, +ys, +n, +j, _, _}}:
      Over.at(v, w, o, Con{{j, xs}}, Con{{j, ys}}, n, k)

def cons.each(+q: Shift, +h: cons.know(q), +k: U32) -> cons.goal(q, k):
  match q:
    case Shift{{+v, +w, +o, +xs, +ys, +n, +j, _, _}}:
      Tuple{{{tb(OA('v','w',XC,YC,'k'),[(OA('v','w',X,Y,'k'),P_('a','k'))])},
        Tuple{{{tb(OB(XC,YC,'n','k'),[(OB(X,Y,'n','k'),P_('b','k'))])},
          {tb(OC('v','w',XC,'k'),[(OC('v','w',X,'k'),P_('c','k'))])}}}}}

def over.cons(+v: L.View, +w: L.View, +o: I.Ranks(), +xs: L.Us(), +ys: L.Us(), +n: U32, +j: U32, +h: Over(v, w, o, xs, ys, n)) -> Over(v, w, o, Con{{j, xs}}, Con{{j, ys}}, n):
  Ev.in(~Shift, ~cons.know, ~cons.goal, ~cons.each, Shift{{v, w, o, xs, ys, n, j, Nil{{}}, 0}}, h)

# The jobs with it
# ----------------

def chain.at(+a: Nat, +b: Nat, +c: Nat, x: Bool, y: Bool, ex: {{Nat.is_lt(a, b) == x : Bool}}, ey: {{Nat.is_lt(b, c) == y : Bool}}) -> So(Tt.so(x && y, Nat.is_lt(a, c))):
  match x y:
    case False{{}} _:
      {{==}}
    case True{{}} False{{}}:
      {{==}}
    case True{{}} True{{}}:
      K.lt.le.lt(a, b, c, ex, K.lt.weak(b, c, ey))

def older(+o: I.Ranks(), +a: U32, +b: U32, +c: U32) -> So({bend(so(an(ls('a','b'),ls('b','c')),ls('a','c')))}):
  chain.at(I.rank(o, a), I.rank(o, b), I.rank(o, c), I.g.less(o, a, b), I.g.less(o, b, c), {{==}}, {{==}})

def not.self(n: Nat) -> So(Bool.not(Nat.is_lt(n, n))):
  match n:
    case 0n:
      {{==}}
    case 1n+m:
      not.self(m)

def wait.know(q: Shift) -> Data:
  match q:
    case Shift{{+v, +w, +o, +xs, +ys, +n, _, +ks, +e}}:
      K.P2(Over(v, w, o, xs, ys, n), Ev.Every(k => Wait.at(v, o, xs, ks, e, k)))

def wait.goal(q: Shift, +k: U32) -> Data:
  match q:
    case Shift{{_, +w, +o, _, +ys, _, _, +ks, +e}}:
      Wait.at(w, o, ys, ks, e, k)

def wait.a(-v: L.View, -o: I.Ranks(), -xs: L.Us(), -ks: L.Us(), -n: U32, +k: U32, h: Ev.Every(j => Wait.at(v, o, xs, ks, n, j))) -> So({bend(so(has('ks','k'),o(sn('v','k'),X('k'))))}):
  K.p2.fst(So({bend(so(has('ks','k'),o(sn('v','k'),X('k'))))}), So({bend(so(X('k'),ls('k','n')))}), Ev.out(j => Wait.at(v, o, xs, ks, n, j), h, k))

def wait.b(-v: L.View, -o: I.Ranks(), -xs: L.Us(), -ks: L.Us(), -n: U32, +k: U32, h: Ev.Every(j => Wait.at(v, o, xs, ks, n, j))) -> So({bend(so(X('k'),ls('k','n')))}):
  K.p2.snd(So({bend(so(has('ks','k'),o(sn('v','k'),X('k'))))}), So({bend(so(X('k'),ls('k','n')))}), Ev.out(j => Wait.at(v, o, xs, ks, n, j), h, k))

def wait.each(+q: Shift, +hs: wait.know(q), +k: U32) -> wait.goal(q, k):
  match q hs:
    case Shift{{+v, +w, +o, +xs, +ys, +n, _, +ks, +e}} Tuple{{+h, +g}}:
      Tuple{{{tb(so(has('ks','k'),o(sn('w','k'),Y('k'))),[(so(has('ks','k'),o(sn('v','k'),X('k'))),"wait.a(v, o, xs, ks, e, k, g)"),(OA('v','w',X,Y,'k'),P_('a','k'))])},
        {tb(so(Y('k'),ls('k','e')),[(so(X('k'),ls('k','e')),"wait.b(v, o, xs, ks, e, k, g)"),(so(X('n'),ls('n','e')),"wait.b(v, o, xs, ks, e, n, g)"),(OB(X,Y,'n','k'),P_('b','k')),(so(an(ls('k','n'),ls('n','e')),ls('k','e')),"older(o, k, n, e)")])}}}

def job.over(j: L.Job, -l: L.Link, +v: L.View, +w: L.View, +o: I.Ranks(), +xs: L.Us(), +ys: L.Us(), +n: U32, +h: Over(v, w, o, xs, ys, n), g: Job(j, l, v, o, xs)) -> Job(j, l, w, o, ys):
  match j g:
    case L.Job.visit{{_}} a:
      a
    case L.Job.emit{{+e, +x}} Tuple{{a, Tuple{{+b, +c}}}}:
      Tuple{{a, Tuple{{{tb(no(sn('w','e')),[(OC('v','w',X,'e'),P_('c','e')),(no(sn('v','e')),'b'),(so(X('e'),ls('e','e')),"wait.b(v, o, xs, L.Shape.kids(x), e, e, c)"),(no(ls('e','e')),'not.self(I.rank(o, e))')])},
        Ev.in(~Shift, ~wait.know, ~wait.goal, ~wait.each, Shift{{v, w, o, xs, ys, n, 0, L.Shape.kids(x), e}}, Tuple{{h, c}})}}}}

def jobs.over(js: List<&2, L.Job>, -l: L.Link, +v: L.View, +w: L.View, +o: I.Ranks(), +xs: L.Us(), +ys: L.Us(), +n: U32, +h: Over(v, w, o, xs, ys, n), g: Jobs(js, l, v, o, xs)) -> Jobs(js, l, w, o, ys):
  match js g:
    case Nil{{}} _:
      Unit{{}}
    case Con{{+j, r}} Tuple{{a, b}}:
      Tuple{{job.over(j, l, v, w, o, xs, ys, n, h, a), jobs.over(r, l, v, w, o, Con{{Job.node(j), xs}}, Con{{Job.node(j), ys}}, n, over.cons(v, w, o, xs, ys, n, Job.node(j), h), b)}}

# One job
# -------
'''
# the node n is there already
N1=lambda k:o(eq('n',k),F); Nl=lambda k:F
sv=("so(eq,seen)",)
o_+=f'''
def eq.seen(b: Bool, +v: L.View, +n: U32, +k: U32, e: {{U32.is_eq(n, k) == b : Bool}}, h: So(seen(v, n))) -> So(Tt.so(b, seen(v, k))):
  match b:
    case True{{}}:
      %Q.eq.of(n, k, e) : So(seen(v, _))
      h
    case False{{}}:
      {{==}}

def skip.know(q: Shift) -> Data:
  match q:
    case Shift{{+v, _, _, _, _, +n, _, _, _}}:
      So(seen(v, n))

def skip.goal(q: Shift, +k: U32) -> Data:
  match q:
    case Shift{{+v, _, +o, _, _, +n, _, _, _}}:
      Over.at(v, v, o, [n], Nil{{}}, n, k)

def skip.each(+q: Shift, +h: skip.know(q), +k: U32) -> skip.goal(q, k):
  match q:
    case Shift{{+v, _, +o, _, _, +n, _, _, _}}:
      Tuple{{{tb(OA('v','v',N1,Nl,'k'),[(so(eq('n','k'),sn('v','k')),'eq.seen(U32.is_eq(n, k), v, n, k, {==}, h)')])},
        Tuple{{{tb(OB(N1,Nl,'n','k'),[])}, {tb(OC('v','v',N1,'k'),[])}}}}}

# w: v with the node n
def put.know(q: Shift) -> Data:
  match q:
    case Shift{{+v, +w, _, _, _, +n, _, _, _}}:
      Ev.Every(k => So({bend(same(sn('w','k'),o(eq('n','k'),sn('v','k'))))}))

def put.goal(q: Shift, +k: U32) -> Data:
  match q:
    case Shift{{+v, +w, +o, _, _, +n, _, _, _}}:
      Over.at(v, w, o, [n], Nil{{}}, n, k)

def put.each(+q: Shift, +h: put.know(q), +k: U32) -> put.goal(q, k):
  match q:
    case Shift{{+v, +w, +o, _, _, +n, _, _, _}}:
      Tuple{{{tb(OA('v','w',N1,Nl,'k'),[(same(sn('w','k'),o(eq('n','k'),sn('v','k'))),'Ev.out(j => So('+bend(same(sn('w','j'),o(eq('n','j'),sn('v','j'))))+'), h, k)')])},
        Tuple{{{tb(OB(N1,Nl,'n','k'),[])}, {tb(OC('v','w',N1,'k'),[(same(sn('w','k'),o(eq('n','k'),sn('v','k'))),'Ev.out(j => So('+bend(same(sn('w','j'),o(eq('n','j'),sn('v','j'))))+'), h, k)')])}}}}}

# the children come first. zs: the children in the other order
def open.know(q: Shift) -> Data:
  match q:
    case Shift{{_, _, +o, _, +zs, +n, _, _, _}}:
      Ev.Every(k => So({bend(so(has('zs','k'),ls('k','n')))}))

def open.goal(q: Shift, +k: U32) -> Data:
  match q:
    case Shift{{+v, _, +o, _, +zs, +n, _, _, _}}:
      Over.at(v, v, o, [n], Con{{n, zs}}, n, k)

def open.each(+q: Shift, +h: open.know(q), +k: U32) -> open.goal(q, k):
  match q:
    case Shift{{+v, _, +o, _, +zs, +n, _, _, _}}:
      Tuple{{{tb(OA('v','v',N1,lambda k:hc('n','zs',k),'k'),[])},
        Tuple{{{tb(OB(N1,lambda k:hc('n','zs',k),'n','k'),[(so(has('zs','k'),ls('k','n')),'Ev.out(j => So('+bend(so(has('zs','j'),ls('j','n')))+'), h, k)'),(eq('n','n'),'At.eq.refl(n)')])}, {tb(OC('v','v',N1,'k'),[])}}}}}

# the order of a list does not matter
def back(ks: L.Us(), +xs: L.Us()) -> L.Us():
  List.reverse.go(&2, U32, ks, xs)

def back.has(ks: L.Us(), +xs: L.Us(), +k: U32) -> So({bend(same(A('I.has(back(ks, xs), k)'),o(has('ks','k'),X('k'))))}):
  match ks:
    case Nil{{}}:
      {tb(same(X('k'),o(F,X('k'))),[])}
    case Con{{+j, +r}}:
      {tb(same(A('I.has(back(r, Con{j, xs}), k)'),o(o(eq('j','k'),has('r','k')),X('k'))),[(same(A('I.has(back(r, Con{j, xs}), k)'),o(has('r','k'),o(eq('j','k'),X('k')))),'back.has(r, Con{j, xs}, k)')])}

# the children are there
def Nodes(ks: L.Us(), -l: L.Link) -> Data:
  match ks:
    case Nil{{}}:
      Unit
    case Con{{k, r}}:
      K.P2(So(I.l.node(l, k)), Nodes(r, l))

def visits(ks: L.Us(), +js: List<&2, L.Job>, -l: L.Link, +v: L.View, +o: I.Ranks(), +xs: L.Us(), h: Nodes(ks, l), g: Jobs(js, l, v, o, back(ks, xs))) -> Jobs(L.Jobs.visit(ks, js), l, v, o, xs):
  match ks h:
    case Nil{{}} _:
      g
    case Con{{+k, +r}} Tuple{{a, b}}:
      Tuple{{a, visits(r, js, l, v, o, Con{{k, xs}}, b, g)}}
'''
o_=o_.replace("import ./blocks.bend as Bl\n","import ./blocks.bend as Bl\n")
open(B0+'cut.bend','w').write(o_)
