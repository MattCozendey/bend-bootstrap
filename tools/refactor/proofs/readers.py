import re
p='src/Theory/proofs/read_terms.bend'; s=open(p,encoding='utf8').read().split('\n# Shapes\n')[0].rstrip('\n')+'\n'
s=s.replace('def Bs() -> Type:','def Bs() -> Data:')
C=[('Var',['i']),('Ref',['k']),('Ann',['x','T']),('Let',['q','v','f']),('Typ',['q']),('Min',['a','b']),('All',['q','A','B']),('Lam',['q','f']),('App',['q','f','x']),('Sig',['q','A','B']),('Tup',['q','a','b']),('Prj',['h']),('Enu',['ks']),('Lab',['k']),('Mat',['k','h','m']),('Efq',[]),('Eql',['a','b','T']),('Rfl',[]),('Rwt',['e','M','f'])]
tup=lambda a,b: f'Bk.Term.Tup{{Bk.Quan.Q1{{}}, {a}, {b}}}'
lab=lambda k: f'Bk.Term.Lab{{{k}}}'
END=tup(lab('k'),lab('u')); CELL=tup(lab('k'),tup('w',tup('r',lab('u')))); BIT=tup(lab('k'),tup(tup(lab('b'),lab('u1')),tup('w',lab('u2'))))
def wrap(items,ind,w=170):
    out=[];c=''
    for it in items:
        if '\n' in it or len(c)+len(it)>w:
            if c: out.append(c)
            c=''
        c+=(' ' if c else '')+it+','
        if '\n' in it: out.append(c); c=''
    if c: out.append(c)
    return ('\n'+ind).join(out)[:-1]
# a table: v is the variable at the hole of ctx; P gives the goal at a term; no(term) the miss; next gives what follows at Lab/Tup
def table(v,ctx,P,no,lab_=None,tup_=None,ind='  '):
    it=[]
    for c,fs in C:
        if c=='Lab' and lab_: it.append('+'+lab_[0]+' => '+lab_[1](ind+'  ')); continue
        if c=='Tup' and tup_:
            a,b,nx=tup_; q='z'
            g=lambda x: ctx(f'Bk.Term.Tup{{{x}, {a}, {b}}}')
            it.append(f"+q => +{a} => +{b} => quan.by(q, z => {P(g('z'))}, {no(g('Bk.Quan.Q0{}'))},\n{ind}  {nx(ind+'  ')},\n{ind}  {no(g('Bk.Quan.Q2{}'))})"); continue
        us=['n'+str(i) for i in range(len(fs))]
        t=f"Bk.Term.{c}{{{', '.join(us)}}}"; n=no(ctx(t))
        it.append(''.join((f'+{x} => ' if re.search(r'\b'+x+r'\b',n) else '_ => ') for x in us)+n)
    return f"by({v}, z => {P(ctx('z'))},\n{ind}{wrap(it,ind)})"
def deep(kind,P,no,hit):
    # kind -> nested positions
    T=lambda v,ctx,l=None,t=None: (lambda ind: table(v,ctx,P,no,l,t,ind))
    if kind=='end':
        return T('t',lambda x:x,None,('a','b',T('a',lambda x:tup(x,'b'),('k',T('b',lambda x:tup(lab('k'),x),('u',lambda i:hit))))))('  ')
    if kind=='cell':
        d=T('d',lambda x:tup(lab('k'),tup('w',tup('r',x))),('u',lambda i:hit))
        c=T('c',lambda x:tup(lab('k'),tup('w',x)),None,('r','d',d))
        b=T('b',lambda x:tup(lab('k'),x),None,('w','c',c))
        return T('t',lambda x:x,None,('a','b',T('a',lambda x:tup(x,'b'),('k',b))))('  ')
    if kind=='bytes':
        d=T('d',lambda x:tup(lab('k'),tup('w',tup('r',x))),('u',lambda i:hit[1]))
        c=T('c',lambda x:tup(lab('k'),tup('w',x)),None,('r','d',d))
        b=T('b',lambda x:tup(lab('k'),x),('u',lambda i:hit[0]),('w','c',c))
        return T('t',lambda x:x,None,('a','b',T('a',lambda x:tup(x,'b'),('k',b))))('  ')
    if kind=='bit':
        X=lambda x,y: tup(lab('k'),tup(x,y))
        z=T('d',lambda v:X(tup(lab('b'),lab('u1')),tup('w',v)),('u2',lambda i:hit))
        y=T('y',lambda v:X(tup(lab('b'),lab('u1')),v),None,('w','d',z))
        xu=T('g',lambda v:X(tup(lab('b'),v),'y'),('u1',y))
        xb=T('e',lambda v:X(tup(v,'g'),'y'),('b',xu))
        x=T('x',lambda v:X(v,'y'),None,('e','g',xb))
        bb=T('c',lambda v:tup(lab('k'),v),None,('x','y',x))
        return T('t',lambda v:v,None,('a','c',T('a',lambda v:tup(v,'c'),('k',bb))))('  ')
M=lambda t: f'Maybe<&2, {t}>'
s+='''
# Shapes
# ------

type Two is Data:
  Two{a: Bk.Term, b: Bk.Term}

type Tag is Data:
  Tag{k: Bs(), b: Bk.Term}

type Last is Data:
  Last{w: Bk.Term, u: Bs()}

type End is Data:
  End{k: Bs(), u: Bs()}

type Cell is Data:
  Cell{k: Bs(), w: Bk.Term, r: Bk.Term, u: Bs()}

type Bit is Data:
  Bit{k: Bs(), b: Bs(), u1: Bs(), w: Bk.Term, u2: Bs()}

def lab(t: Bk.Term) -> Maybe<&2, Bs()>:
  match t:
    case Bk.Term.Lab{k}:
      Some{k}
    case _:
      None{}

def pair(t: Bk.Term) -> Maybe<&2, Two>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, a, b}:
      Some{Two{a, b}}
    case _:
      None{}

def tag.if(k: Maybe<&2, Bs()>, b: Bk.Term) -> Maybe<&2, Tag>:
  match k:
    case Some{x}:
      Some{Tag{x, b}}
    case None{}:
      None{}

def tag.of(p: Maybe<&2, Two>) -> Maybe<&2, Tag>:
  match p:
    case Some{Two{a, b}}:
      tag.if(lab(a), b)
    case None{}:
      None{}

def last.if(w: Bk.Term, u: Maybe<&2, Bs()>) -> Maybe<&2, Last>:
  match u:
    case Some{x}:
      Some{Last{w, x}}
    case None{}:
      None{}

def last.of(p: Maybe<&2, Two>) -> Maybe<&2, Last>:
  match p:
    case Some{Two{w, d}}:
      last.if(w, lab(d))
    case None{}:
      None{}

def end.if(k: Bs(), u: Maybe<&2, Bs()>) -> Maybe<&2, End>:
  match u:
    case Some{x}:
      Some{End{k, x}}
    case None{}:
      None{}

def end.of(g: Maybe<&2, Tag>) -> Maybe<&2, End>:
  match g:
    case Some{Tag{k, b}}:
      end.if(k, lab(b))
    case None{}:
      None{}

# two labels
def end(t: Bk.Term) -> Maybe<&2, End>:
  end.of(tag.of(pair(t)))

def cell.if(k: Bs(), w: Bk.Term, l: Maybe<&2, Last>) -> Maybe<&2, Cell>:
  match l:
    case Some{Last{r, u}}:
      Some{Cell{k, w, r, u}}
    case None{}:
      None{}

def cell.two(k: Bs(), p: Maybe<&2, Two>) -> Maybe<&2, Cell>:
  match p:
    case Some{Two{w, c}}:
      cell.if(k, w, last.of(pair(c)))
    case None{}:
      None{}

def cell.of(g: Maybe<&2, Tag>) -> Maybe<&2, Cell>:
  match g:
    case Some{Tag{k, b}}:
      cell.two(k, pair(b))
    case None{}:
      None{}

# a label, two terms and a label
def cell(t: Bk.Term) -> Maybe<&2, Cell>:
  cell.of(tag.of(pair(t)))

def bit.if(k: Bs(), e: Maybe<&2, End>, l: Maybe<&2, Last>) -> Maybe<&2, Bit>:
  match e l:
    case Some{End{b, u1}} Some{Last{w, u2}}:
      Some{Bit{k, b, u1, w, u2}}
    case _ _:
      None{}

def bit.two(k: Bs(), p: Maybe<&2, Two>) -> Maybe<&2, Bit>:
  match p:
    case Some{Two{x, y}}:
      bit.if(k, end(x), last.of(pair(y)))
    case None{}:
      None{}

def bit.of(g: Maybe<&2, Tag>) -> Maybe<&2, Bit>:
  match g:
    case Some{Tag{k, b}}:
      bit.two(k, pair(b))
    case None{}:
      None{}

# a label, a Bool, a term and a label
def bit(t: Bk.Term) -> Maybe<&2, Bit>:
  bit.of(tag.of(pair(t)))

# Terms by shape
# --------------
#
# A term has the shape that its reader takes, or the reader gives nothing.

'''
W0='Pg.Program.unword(0n, {})'; WS='Pg.Program.unword(1n+p, {})'
def view(nm,ty,targs,extra,kind,shape,rd,rt,fs,S_):
    T=lambda t: f'{ty}<{targs}{t}>'
    return f'''type {ty}<{'-p: Nat, ' if targs else ''}-t: Bk.Term> is Data:
  {ty}{{{', '.join(a+': '+('Bk.Term' if a in 'wr' else 'Bs()') for a in fs)}, e: {{{S_} == t : Bk.Term}}}}
  {ty}No{{hs: {{{kind}(t) == None{{}} : Maybe<&2, {shape}>}}, h: {{{rd.format('t')} == None{{}} : {rt}}}}}

def {nm}({extra}t: Bk.Term) -> {T('t')}:
  {deep(kind,T,lambda t:ty+'No{{==}, {==}}',ty+'{'+', '.join(fs)+', {==}}')}

'''
s+=view('is_bare','Bare','','','end','End',W0,'Maybe<&2, Word(0n)>',['k','u'],END)
s+=view('is_bits','Bits','p, ','-p: Nat, ','bit','Bit',WS,'Maybe<&2, Word(1n+p)>',['k','b','u1','w','u2'],BIT)
s+=view('is_do','Do','','','cell','Cell','Ss.Session.unstep.as_do({})','Maybe<&2, Ss.Session.DoPayload>',['k','w','r','u'],CELL)
s+=f'''# as bytes nest, their shape is one to do induction on
type Bytes<-t: Bk.Term> is Data:
  Nil_{{k: Bs(), u: Bs(), e: {{{END} == t : Bk.Term}}}}
  Con_{{k: Bs(), w: Bk.Term, r: Bk.Term, u: Bs(), e: {{{CELL} == t : Bk.Term}}, s: Bytes<r>}}
  No{{he: {{end(t) == None{{}} : Maybe<&2, End>}}, hc: {{cell(t) == None{{}} : Maybe<&2, Cell>}}, h: {{Pg.Program.unbytes(t) == None{{}} : Maybe<&2, List<&2, Word(8n)>>}}}}

'''.replace('Nil_','Nought').replace('Con_','More')

# levels of bytes: the goal has the bytes of the rest as a hypothesis
no='No{{==}, {==}, {==}}'
def lv(v,ctx,H,l,t,ind,missl):
    return table(v,ctx,lambda x:'@s: '+H(x)+f' -> Bytes<{x}>' if H else f'Bytes<{x}>',lambda x:missl+no,l,t,ind)
def T2(v,ctx,hyp,l,t,ind):
    # the hypothesis is on the hole alone
    it=table(v,ctx,lambda x:'@@'+x+'@@',lambda x:'_ => '+no,l,t,ind)
    def r(m):
        x=m[1]
        pre,post=ctx('\0').split('\0'); h=x[len(pre):len(x)-len(post)] if post else x[len(pre):]
        return f'({hyp(h)} -> Bytes<{x}>)'
    return re.sub(r'@@(.*?)@@',r,it)
c1=lambda x:tup(lab('k'),x); c2=lambda x:tup(lab('k'),tup('w',x)); c3=lambda x:tup(lab('k'),tup('w',tup('r',x)))
d=lambda i: table('d',c3,lambda x:f'(Bytes<r> -> Bytes<{x}>)',lambda x:'_ => '+no,('u',lambda j:'s => More{k, w, r, u, {==}, s}'),None,i)
c=lambda i: T2('c',c2,lambda h:f'First({h})',None,('r','d',d),i)
b=T2('b',c1,lambda h:f'Third({h})',('u',lambda j:'_ => Nought{k, u, {==}}'),('w','c',c),'  ')
a=table('a',lambda x:tup(x,'b'),lambda x:f'(Third(b) -> Bytes<{x}>)',lambda x:'_ => '+no,('k',lambda i:'tail(k, b)'),None,'  ')
s+=f"""# the bytes of the first of a pair; of the first of its second
def First(t: Bk.Term) -> Data:
  match t:
    case Bk.Term.Tup{{_, a, _}}:
      Bytes<a>
    case _:
      Unit

def Third(t: Bk.Term) -> Data:
  match t:
    case Bk.Term.Tup{{_, _, b}}:
      First(b)
    case _:
      Unit

def tail(+k: Bs(), b: Bk.Term) -> (Third(b) -> Bytes<{tup(lab('k'),'b')}>):
  {b}

def first(a: Bk.Term, +b: Bk.Term) -> (Third(b) -> Bytes<{tup('a','b')}>):
  {a}

def whole(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, s: Third(b)) -> Bytes<Bk.Term.Tup{{q, a, b}}>:
  match q:
    case Bk.Quan.Q0{{}}:
      {no}
    case Bk.Quan.Q1{{}}:
      first(a, b)(s)
    case Bk.Quan.Q2{{}}:
      {no}

def Below(+t: Bk.Term) -> Data:
  K.P2(Bytes<t>, K.P2(First(t), Third(t)))

def join(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, x: Below(a), y: Below(b)) -> Below(Bk.Term.Tup{{q, a, b}}):
  (x0, _) = x
  (_, y1) = y
  (y2, y3) = y1
  (whole(q, a, b, y3), (x0, y2))

def all(t: Bk.Term) -> Below(t):
  match t:
"""
for q,fs in C:
    if q=='Tup': s+="    case Bk.Term.Tup{+q, +a, +b}:\n      join(q, a, b, all(a), all(b))\n"
    else: s+=f"    case Bk.Term.{q}{{{', '.join('_' for _ in fs)}}}:\n      ({no}, (Unit{{}}, Unit{{}}))\n"
s+="""
def bytes(t: Bk.Term) -> Bytes<t>:
  K.p2.fst(Bytes<t>, K.P2(First(t), Third(t)), all(t))
"""
open(p,'w',encoding='utf8',newline='\n').write(s)
L='@+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}'
P='@+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}'
F='-f: Bk.Term -> Bk.Term'
m=r'''
# Maps
# ----
#
# f keeps labels (l) and pairs of Q1 (p). A proof takes l and p as often as it uses them.

def Two.map(f: Bk.Term -> Bk.Term, g: Bk.Term -> Bk.Term, m: Maybe<&2, Two>) -> Maybe<&2, Two>:
  match m:
    case Some{Two{a, b}}:
      Some{Two{f(a), g(b)}}
    case None{}:
      None{}

def Tag.map(f: Bk.Term -> Bk.Term, m: Maybe<&2, Tag>) -> Maybe<&2, Tag>:
  match m:
    case Some{Tag{k, b}}:
      Some{Tag{k, f(b)}}
    case None{}:
      None{}

def Last.map(f: Bk.Term -> Bk.Term, m: Maybe<&2, Last>) -> Maybe<&2, Last>:
  match m:
    case Some{Last{w, u}}:
      Some{Last{f(w), u}}
    case None{}:
      None{}

def Cell.map(f: Bk.Term -> Bk.Term, g: Bk.Term -> Bk.Term, m: Maybe<&2, Cell>) -> Maybe<&2, Cell>:
  match m:
    case Some{Cell{k, w, r, u}}:
      Some{Cell{k, f(w), g(r), u}}
    case None{}:
      None{}

def Bit.map(f: Bk.Term -> Bk.Term, m: Maybe<&2, Bit>) -> Maybe<&2, Bit>:
  match m:
    case Some{Bit{k, b, u1, w, u2}}:
      Some{Bit{k, b, u1, f(w), u2}}
    case None{}:
      None{}

def tag.keep.if(@F, k: Maybe<&2, Bs()>, +b: Bk.Term) -> {Tag.map(f, tag.if(k, b)) == tag.if(k, f(b)) : Maybe<&2, Tag>}:
  match k:
    case Some{_}:
      {==}
    case None{}:
      {==}

def tag.keep.of(@F, m: Maybe<&2, Two>, l: @L) -> {Tag.map(f, tag.of(m)) == tag.of(Two.map(f, f, m)) : Maybe<&2, Tag>}:
  match m:
    case Some{Two{+a, +b}}:
      %l(a) : {Tag.map(f, tag.if(lab(a), b)) == tag.if(_, f(b)) : Maybe<&2, Tag>}
      tag.keep.if(f, lab(a), b)
    case None{}:
      {==}

def tag.keep(@F, +t: Bk.Term, l: @L, p: @P) -> {Tag.map(f, tag.of(pair(t))) == tag.of(pair(f(t))) : Maybe<&2, Tag>}:
  %p(t) : {Tag.map(f, tag.of(pair(t))) == tag.of(_) : Maybe<&2, Tag>}
  tag.keep.of(f, pair(t), l)

def last.keep.if(@F, +w: Bk.Term, u: Maybe<&2, Bs()>) -> {Last.map(f, last.if(w, u)) == last.if(f(w), u) : Maybe<&2, Last>}:
  match u:
    case Some{_}:
      {==}
    case None{}:
      {==}

def last.keep.of(@F, m: Maybe<&2, Two>, l: @L) -> {Last.map(f, last.of(m)) == last.of(Two.map(f, f, m)) : Maybe<&2, Last>}:
  match m:
    case Some{Two{+w, +d}}:
      %l(d) : {Last.map(f, last.if(w, lab(d))) == last.if(f(w), _) : Maybe<&2, Last>}
      last.keep.if(f, w, lab(d))
    case None{}:
      {==}

def last.keep(@F, +t: Bk.Term, l: @L, p: @P) -> {Last.map(f, last.of(pair(t))) == last.of(pair(f(t))) : Maybe<&2, Last>}:
  %p(t) : {Last.map(f, last.of(pair(t))) == last.of(_) : Maybe<&2, Last>}
  last.keep.of(f, pair(t), l)

def end.keep.of(@F, m: Maybe<&2, Tag>, l: @L) -> {end.of(m) == end.of(Tag.map(f, m)) : Maybe<&2, End>}:
  match m:
    case Some{Tag{+k, +b}}:
      %l(b) : {end.if(k, lab(b)) == end.if(k, _) : Maybe<&2, End>}
      {==}
    case None{}:
      {==}

def end.keep(@F, +t: Bk.Term, l1: @L, l2: @L, p: @P) -> {end(t) == end(f(t)) : Maybe<&2, End>}:
  %tag.keep(f, t, l1, p) : {end(t) == end.of(_) : Maybe<&2, End>}
  end.keep.of(f, tag.of(pair(t)), l2)

def cell.keep.if(@F, +k: Bs(), +w: Bk.Term, l: Maybe<&2, Last>) -> {Cell.map(f, f, cell.if(k, w, l)) == cell.if(k, f(w), Last.map(f, l)) : Maybe<&2, Cell>}:
  match l:
    case Some{Last{_, _}}:
      {==}
    case None{}:
      {==}

def cell.keep.two(@F, +k: Bs(), m: Maybe<&2, Two>, l: @L, p: @P) -> {Cell.map(f, f, cell.two(k, m)) == cell.two(k, Two.map(f, f, m)) : Maybe<&2, Cell>}:
  match m:
    case Some{Two{+w, +c}}:
      %last.keep(f, c, l, p) : {Cell.map(f, f, cell.if(k, w, last.of(pair(c)))) == cell.if(k, f(w), _) : Maybe<&2, Cell>}
      cell.keep.if(f, k, w, last.of(pair(c)))
    case None{}:
      {==}

def cell.keep.of(@F, m: Maybe<&2, Tag>, l: @L, p1: @P, p2: @P) -> {Cell.map(f, f, cell.of(m)) == cell.of(Tag.map(f, m)) : Maybe<&2, Cell>}:
  match m:
    case Some{Tag{+k, +b}}:
      %p1(b) : {Cell.map(f, f, cell.two(k, pair(b))) == cell.two(k, _) : Maybe<&2, Cell>}
      cell.keep.two(f, k, pair(b), l, p2)
    case None{}:
      {==}

def cell.keep(@F, +t: Bk.Term, l1: @L, l2: @L, p1: @P, p2: @P, p3: @P) -> {Cell.map(f, f, cell(t)) == cell(f(t)) : Maybe<&2, Cell>}:
  %tag.keep(f, t, l1, p1) : {Cell.map(f, f, cell(t)) == cell.of(_) : Maybe<&2, Cell>}
  cell.keep.of(f, tag.of(pair(t)), l2, p2, p3)

def bit.keep.if(@F, +k: Bs(), e: Maybe<&2, End>, l: Maybe<&2, Last>) -> {Bit.map(f, bit.if(k, e, l)) == bit.if(k, e, Last.map(f, l)) : Maybe<&2, Bit>}:
  match e l:
    case Some{End{_, _}} Some{Last{_, _}}:
      {==}
    case Some{End{_, _}} None{}:
      {==}
    case None{} Some{Last{_, _}}:
      {==}
    case None{} None{}:
      {==}

def bit.keep.two(@F, +k: Bs(), m: Maybe<&2, Two>, l1: @L, l2: @L, l3: @L, p1: @P, p2: @P) -> {Bit.map(f, bit.two(k, m)) == bit.two(k, Two.map(f, f, m)) : Maybe<&2, Bit>}:
  match m:
    case Some{Two{+x, +y}}:
      %end.keep(f, x, l1, l2, p1) : {Bit.map(f, bit.if(k, end(x), last.of(pair(y)))) == bit.if(k, _, last.of(pair(f(y)))) : Maybe<&2, Bit>}
      %last.keep(f, y, l3, p2) : {Bit.map(f, bit.if(k, end(x), last.of(pair(y)))) == bit.if(k, end(x), _) : Maybe<&2, Bit>}
      bit.keep.if(f, k, end(x), last.of(pair(y)))
    case None{}:
      {==}

def bit.keep.of(@F, m: Maybe<&2, Tag>, l1: @L, l2: @L, l3: @L, p1: @P, p2: @P, p3: @P) -> {Bit.map(f, bit.of(m)) == bit.of(Tag.map(f, m)) : Maybe<&2, Bit>}:
  match m:
    case Some{Tag{+k, +b}}:
      %p1(b) : {Bit.map(f, bit.two(k, pair(b))) == bit.two(k, _) : Maybe<&2, Bit>}
      bit.keep.two(f, k, pair(b), l1, l2, l3, p2, p3)
    case None{}:
      {==}

def bit.keep(@F, +t: Bk.Term, l1: @L, l2: @L, l3: @L, l4: @L, p1: @P, p2: @P, p3: @P, p4: @P) -> {Bit.map(f, bit(t)) == bit(f(t)) : Maybe<&2, Bit>}:
  %tag.keep(f, t, l1, p1) : {Bit.map(f, bit(t)) == bit.of(_) : Maybe<&2, Bit>}
  bit.keep.of(f, tag.of(pair(t)), l2, l3, l4, p2, p3, p4)

# where a reader gives nothing at t, it gives nothing at f(t)
'''
def none(nm,ty,targs,extra,kind,rd,rt,shape,fs,S_,nl,np,mp,cons):
    ls=[f'l{i+1}' for i in range(nl)]; ps=[f'p{i+1}' for i in range(np)]
    hyp=', '.join([a+': @L' for a in ls]+[a+': @P' for a in ps]); r=rd.format('f(t)')
    k=f'{kind}.keep(f, t, {", ".join(ls+ps)})'
    im=mp.format(kind+'(t)'); en=mp.format('None{}')
    # {kind(f t) == None}
    return f'''def {nm}({extra}@F, +t: Bk.Term, s: {ty}<{targs}f(t)>, {hyp}, h: {{{kind}(t) == None{{}} : Maybe<&2, {shape}>}}) -> {{{r} == None{{}} : {rt}}}:
  match s:
    case {ty}{{{', '.join('+'+x for x in fs)}, +e}}:
      K.none.some({shape}, {{{r} == None{{}} : {rt}}}, {shape}{{{', '.join(fs)}}},
        (%h : {{{mp.format('_')} == Some{{{shape}{{{', '.join(fs)}}}}} : Maybe<&2, {shape}>}}; (%Equal.sym(Maybe<&2, {shape}>, {im}, {kind}(f(t)), {k}) : {{_ == Some{{{shape}{{{', '.join(fs)}}}}} : Maybe<&2, {shape}>}}; (%e : {{{kind}(_) == Some{{{shape}{{{', '.join(fs)}}}}} : Maybe<&2, {shape}>}}; {{==}}))))
    case {ty}No{{_, h0}}:
      h0

'''
m+=none('bare.none','Bare','','','end',W0,'Maybe<&2, Word(0n)>','End',['k','u'],END,2,1,'{}','')
m+=none('bits.none','Bits','p, ','-p: Nat, ','bit',WS,'Maybe<&2, Word(1n+p)>','Bit',['k','b','u1','w','u2'],BIT,4,4,'Bit.map(f, {})','')
m+=none('do.none','Do','','','cell','Ss.Session.unstep.as_do({})','Maybe<&2, Ss.Session.DoPayload>','Cell',['k','w','r','u'],CELL,2,3,'Cell.map(f, f, {})','')
s=open(p,encoding='utf8').read().rstrip('\n')+'\n'+m.replace('@F',F).replace('@L',L).replace('@P',P).rstrip('\n')+'\n'
open(p,'w',encoding='utf8',newline='\n').write(s)
g='{Pg.Program.unbytes(f(t)) == None{} : Maybe<&2, List<&2, Word(8n)>>}'
def ab(kind,shape,fs,mp,k):
    sh=f"{shape}{{{', '.join(fs)}}}"
    return f'''      K.none.some({shape}, {g}, {sh},
        (%h{kind[0]} : {{{mp.format('_')} == Some{{{sh}}} : Maybe<&2, {shape}>}}; (%Equal.sym(Maybe<&2, {shape}>, {mp.format(kind+'(t)')}, {kind}(f(t)), {k}) : {{_ == Some{{{sh}}} : Maybe<&2, {shape}>}}; (%e : {{{kind}(_) == Some{{{sh}}} : Maybe<&2, {shape}>}}; {{==}}))))
'''
b=f'''
def bytes.none({F}, +t: Bk.Term, s: Bytes<f(t)>, l1: {L}, l2: {L}, l3: {L}, l4: {L}, p1: {P}, p2: {P}, p3: {P}, p4: {P}, he: {{end(t) == None{{}} : Maybe<&2, End>}}, hc: {{cell(t) == None{{}} : Maybe<&2, Cell>}}) -> {g}:
  match s:
    case Nought{{+k, +u, +e}}:
{ab('end','End',['k','u'],'{}','end.keep(f, t, l1, l2, p1)')}    case More{{+k, +w, +r, +u, +e, _}}:
{ab('cell','Cell',['k','w','r','u'],'Cell.map(f, f, {})','cell.keep(f, t, l3, l4, p2, p3, p4)')}    case No{{_, _, h}}:
      h
'''
s=open(p,encoding='utf8').read().rstrip('\n')+'\n'+b
open(p,'w',encoding='utf8',newline='\n').write(s)
