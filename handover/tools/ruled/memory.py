# Writes src/Targets/Spirv/Machine/proofs/may_memory.bend from may.bend beside it: python3 handover/tools/ruled/memory.py, from the root. The lemmas on Fine once more, for the words of the memory that a rule allows
import re
D='src/Targets/Spirv/Machine/proofs/'
s=open(D+'may.bend').read()
body=s[s.index('def Touches.may('):]
def cut(name,new):
    global body
    m=re.search(r'(?m)^def '+re.escape(name)+r'\([\s\S]*?(?=^(?:def|#)|\Z)',body); body=body[:m.start()]+new+body[m.end():]
body=body.replace('two: U32','two: Ck.Rule')
body=re.sub(r'(U32\.is_eq\((?:b|c|_)), 0\)',r'\1, 1)',body)
cut('Word.quiet',''); cut('word.quiet',''); cut('or.map','')
cut('Place.quiet','')
for n in re.findall(r'(?m)^def ((?:pages|answer|arrays|none)(?:\.\w+)?|loose)\(',body): cut(n,'') # what a stricter turn may, a looser one may too: there is one kind here
body=body.replace('Place.quiet(w, i)','False{}').replace('Place.quiet(w, e)','False{}').replace('Place.quiet(_, e)','False{}').replace('Place.quiet(v, e)','False{}')
a=body.index('def place.quiet('); b=body.index('def quiet.one('); p=body[a:b]
p=p[:p.index('  match i:')]+'  far(Bool.not(U32.is_eq(b, 1)), w, b, j, two, {==}, h)\n\n'
body=body[:a]+p+body[b:]
body=body.replace('; %Equal.sym(Bool, w, v, ev) : Yes(Bool.not(U32.is_eq(c, 1)) || False{});',';').replace('Inl{((ev, eb), ej)}','Inl{((_, eb), ej)}')
body=body.replace(', Writes(two, j), e)',', Ck.Put.ok(two, Word.of(j)), e)').replace(', Reads.in(two, j), e)',', Ck.Ok(two, Word.of(j)), e)')
body=re.sub(r'(?m)^# .*word c, whatever.*\n','',body).replace('# Code whose places in control are fixed in its text\n# --------------------------------------------------','# Code with no place in the memory\n# --------------------------------')
head='''import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./run.bend as R
import ./together.bend as T
import ./touched.bend as To

# The words of the memory that a turn touches
# ===========================================
#
# GENERATED from may.bend by handover/tools/ruled/memory.py. There a turn touches only the words of control that it may touch; here only the words of the buffer 1 that a rule of ../../../../Compiler/Native/proofs/checked.bend allows. A turn may touch each
# word of the other buffers.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the word of Native of which i is a half
def Word.of(+i: U32) -> Nat:
  U32.to_nat(U32.shrn(i, 1n))

def Touch.may(+two: Ck.Rule, t: T.Touch) -> Bool:
  match t:
    case T.Touch{False{}, b, +i}:
      Bool.not(U32.is_eq(b, 1)) || Ck.Ok(two, Word.of(i))
    case T.Touch{True{}, b, +i}:
      Bool.not(U32.is_eq(b, 1)) || Ck.Put.ok(two, Word.of(i))

'''
t=(head+body).replace('two','zo'); t=t.replace('# zo facts','# two facts').replace('Two','Two')
open(D+'may_memory.bend','w').write(t); print('may_memory',t.count('\n'),'lines')

# operand_memory.bend: the operands of a turn, from operand_may.bend. turn_memory.bend: a whole turn, from step.bend
def defs(n):
    s=open(D+n+'.bend').read(); return {re.match(r'def ([\w.]+)',p)[1]:re.split(r'(?m)^#',p)[0].rstrip()+'\n\n' for p in re.split(r'(?m)^(?=def |type )',s)[1:] if p.startswith('def')}, ''.join(l+'\n' for l in s.split('\n') if l.startswith('import'))
def zo(p):
    p=re.sub(r'\bMy\.((?!map\b|Yes\b|Reads\b|Loads\b)\w+(?:\.\w+)*)\(two, ',r'My.\1(zo, ',p)
    p=re.sub(r'\bload\((\d), Ma\.(\w+)\(\), Ma\.(\w+)\(\), two, ',r'load(\1, Ma.\2(), Ma.\3(), zo, ',p)
    p=p.replace('Nil{}, two, ','Nil{}, zo, ').replace('My.next.is','My.next.is')
    return p
def args(s,i):
    d=0; out=[]; b=i+1
    for j in range(i,len(s)):
        if s[j] in '([{': d+=1
        elif s[j] in ')]}':
            d-=1
            if d==0: out.append(s[b:j].strip()); return out,j
        elif s[j]==',' and d==1: out.append(s[b:j].strip()); b=j+1
def each(p,name,f):
    i=0
    while True:
        i=p.find(name+'(',i)
        if i<0: return p
        if i and re.match(r'[\w.]',p[i-1]): i+=1; continue
        a,j=args(p,i+len(name)); t=f(a,p[i:j+1]); p=p[:i]+t+p[j+1:]; i+=len(name)
O,imp=defs('operand_may'); out=''
for k in ('load','x','y'):
    p=O[k]
    if k=='load': p=p.replace('+two: U32','+zo: Ck.Rule'); p=re.sub(r'\btwo\b','zo',p); out+=p; continue
    e='pa, pe' if k=='x' else 'pb, pe'
    p=zo(p); p=p.replace('def '+k+'(','def '+k+'(+zo: Ck.Rule, ',1); assert ' g: O.Arg(' in p; p=p.replace(' g: O.Arg(o, two, ',' g: Got(o, ',1)
    m=re.search(r' go: @',p); p=p[:m.start()]+' +gz: Arg.fine(o, zo, pe),'+p[m.start():]
    p=each(p,'K.and.l',lambda a,t:'{==}' if 'My.Reads' in t else t); p=each(p,'K.and.r',lambda a,t:'{==}' if 'My.Reads' in t else t)
    p=each(p,'My.one',lambda a,t:'My.one('+', '.join(a[:3]+['{==}','{==}'])+')')
    J='U32.add(O.Right(p, 2n), O.Left(pe, 1n))'
    def ev(a,t):
        if 'Sh.Exp.at{0' not in a[2]: return t
        # a: zo, U, e, d, k, i, vs, m, fine of e, go
        vs=a[6]; b=a[9]; b=b[b.index('=>')+2:].strip().replace('m, x, {==}, +y => {==}, {==}, {==})','m, '+J+', {==}, +y => {==}, K.and.l(Half.ok(zo, '+J+'), Half.ok(zo, U32.add('+J+', 1)), gz), K.and.r(Half.ok(zo, '+J+'), Half.ok(zo, U32.add('+J+', 1)), gz))')
        b=re.sub(r'\bok, x, ','ok, '+J+', ',b)
        a0='fp, pa' if k=='x' else 'fp, pb'
        e2='R.back(U32, q => {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, q, a => Me.Bin.eval(Sh.Bin.shr{}, a, 2)), +a => Maybe.bind(&2, U32, U32, Some{O.Left(pe, 1n)}, b => Some{U32.add(a, b)})) == Some{'+J+'} : Maybe<&2, U32>}, Me.Read(m, 0, O.Left(U32.add('+a0+'), 1n)), p, g0, {==})'
        return 'My.set.is('+', '.join(a[:8]+[J,e2,a[8],b])+')'
    p=each(p,'My.set.any',ev)
    out+=p
head=lambda t: re.sub(r'import ./may.bend as My\n','import ./may_memory.bend as My\nimport ../../../../Compiler/Native/proofs/checked.bend as Ck\n',t)
note=lambda f: '\n# GENERATED from '+f+' by handover/tools/ruled/memory.py: the same for the words of the memory (./may_memory.bend)\n\n'
ARG='''# the word j of the memory may be read
def Half.ok(+zo: Ck.Rule, +j: U32) -> Bool:
  Ck.Ok(zo, My.Word.of(j))

# the operand o, whose place in a cell is e, reads both halves from the memory only where the rule allows it
def Arg.fine(o: O.Mode, +zo: Ck.Rule, +e: U32) -> Data:
  match o:
    case O.Mode.cell{+p}:
      My.Yes(Half.ok(zo, U32.add(O.Right(p, 2n), O.Left(e, 1n))) && Half.ok(zo, U32.add(U32.add(O.Right(p, 2n), O.Left(e, 1n)), 1)))
    case O.Mode.local{}:
      Unit
    case O.Mode.const{}:
      Unit
    case O.Mode.reg{}:
      Unit

# what an operand gives: as O.Arg, without that the turn may read its place in control
def Got(o: O.Mode, -a: U32, -e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32) -> Data:
  match o:
    case O.Mode.local{}:
      K.P2(Unit, O.Two(m, 0, O.Left(U32.add(a, fp), 1n), l, h))
    case O.Mode.const{}:
      O.Two(m, 3, U32.add(pc, a), l, h)
    case O.Mode.cell{p}:
      K.P2(Unit, K.P2(F.At(m, 0, O.Left(U32.add(fp, a), 1n), p), O.Two(m, 1, U32.add(O.Right(p, 2n), O.Left(e, 1n)), l, h)))
    case O.Mode.reg{}:
      K.P2(Unit, O.Two(m, 0, O.Left(U32.add(a, 0), 1n), l, h))

def got(+two: U32, o: O.Mode, -a: U32, -e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32, g: O.Arg(o, two, a, e, pc, fp, m, l, h)) -> Got(o, a, e, pc, fp, m, l, h):
  match o g:
    case O.Mode.local{} Tuple{_, t}:
      (Unit{}, t)
    case O.Mode.const{} t:
      t
    case O.Mode.cell{+p} Tuple{_, t}:
      (Unit{}, t)
    case O.Mode.reg{} Tuple{_, t}:
      (Unit{}, t)

def got.answer(+two: U32, o: O.Mode, -a: U32, -e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32, g: An.operand_Arg(two, o, a, e, pc, fp, m, l, h)) -> Got(o, a, e, pc, fp, m, l, h):
  match o g:
    case O.Mode.local{} Tuple{_, t}:
      (Unit{}, t)
    case O.Mode.const{} t:
      t
    case O.Mode.cell{+p} Tuple{_, t}:
      (Unit{}, t)
    case O.Mode.reg{} Tuple{_, t}:
      (Unit{}, t)

def got.pages(+two: U32, o: O.Mode, -a: U32, -e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32, g: Pa.operand_Arg(two, o, a, e, pc, fp, m, l, h)) -> Got(o, a, e, pc, fp, m, l, h):
  match o g:
    case O.Mode.local{} Tuple{_, t}:
      (Unit{}, t)
    case O.Mode.const{} t:
      t
    case O.Mode.cell{+p} Tuple{_, t}:
      (Unit{}, t)
    case O.Mode.reg{} Tuple{_, t}:
      (Unit{}, t)

def got.arrays(+two: U32, o: O.Mode, -a: U32, -e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32, g: Aa.operand_Arg(two, o, a, e, pc, fp, m, l, h)) -> Got(o, a, e, pc, fp, m, l, h):
  match o g:
    case O.Mode.local{} Tuple{_, t}:
      (Unit{}, t)
    case O.Mode.const{} t:
      t
    case O.Mode.cell{+p} Tuple{_, t}:
      (Unit{}, t)
    case O.Mode.reg{} Tuple{_, t}:
      (Unit{}, t)

'''
imp+='import ./answers.bend as An\nimport ./pages.bend as Pa\nimport ./arrays.bend as Aa\n'
if 'as K\n' not in imp: imp+='import ../../../../Shared/proofs/kit.bend as K\n'
open(D+'operand_memory.bend','w').write(head(imp)+note('operand_may.bend')+ARG+out.rstrip()+'\n')

# the whole turn
S_,imp=defs('step')
def unit(p):
    p=each(p,'T.Is',lambda a,t:'Unit')
    p=p.replace('e0 => Unit','_ => Unit')
    return p
t=S_['turn']; t=zo(t); t=unit(t)
t=t.replace('def turn(','def turn(+zo: Ck.Rule, ',1).replace(', +z: T.Kept','')
t=t.replace('i: Ins(two, m, pc, fp, n, e1, d1, x1, x2, y1, y2),','i: Ins.got(zo, m, pc, fp, n, e1, d1, x1, x2, y1, y2),',1)
t=t.replace('  (g0, g1) = j1\n','  ((g0, z0), (g1, z1)) = j1\n')
t=each(t,'R.set',lambda a,x:'r'); t=each(t,'F.fetch',lambda a,x:'r')
for k,g,z in (('Om.x','g0','z0'),('Om.y','g1','z1')):
    def f(a,x,k=k,g=g,z=z):
        i=a.index(g); return k+'(zo, '+', '.join(a[:i+1]+[z]+a[i+1:])+')'
    t=each(t,k,f)
t=t.replace('Rest.may(','Rest.memory(')
t=re.sub(r'(def Rest.memory|(?<![\w.])Rest.memory)\((?!\+)',lambda m:m[0]+'zo, ',t)
r=zo(S_['Rest.may']).replace('def Rest.may(','def Rest.memory(+zo: Ck.Rule, ',1)
o=zo(S_['Op.may']).replace('def Op.may(','def Op.memory(+zo: Ck.Rule, ',1)
q=S_['Op.quiet'].replace('def Op.quiet(','def Op.quiet(+zo: Ck.Rule, ',1).replace('Op.may(','Op.memory(zo, ').replace(', two, U32.and(n, 127)',', zo, U32.and(n, 127)')
i_=S_['Ins'].replace('def Ins(+two: U32, ','def Ins(+two: U32, +zo: Ck.Rule, ',1).replace('K.P2(O.Arg(p, two, a, e, pc, fp, m, xl, xh), O.Arg(q, two, b, e, pc, fp, m, yl, yh))','K.P2(K.P2(O.Arg(p, two, a, e, pc, fp, m, xl, xh), Om.Arg.fine(p, zo, e)), K.P2(O.Arg(q, two, b, e, pc, fp, m, yl, yh), Om.Arg.fine(q, zo, e)))')
hd=imp+'import ./answers.bend as An\nimport ./pages.bend as Pa\nimport ./arrays.bend as Aa\n'
hd=hd.replace('import ./may.bend as My\n','import ./may_memory.bend as My\nimport ../../../../Compiler/Native/proofs/checked.bend as Ck\n')
hd=re.sub(r'import ./operand_may.bend as Om','import ./operand_memory.bend as Om',hd)
REST='''def last(+zo: Ck.Rule, +vs: List<&2, U32>, +m: Mm.Buffers) -> My.Fine(zo, Ma.Tested(T.Last()), 0, 0, vs, m):
  My.quiet(Ma.Tested(T.Last()), zo, 0, 0, vs, m, {==}, {==})

# what comes after the operation touches no word of the memory, however it ends
'''
P5='  (+c, (+a, (+b, (+p, (+q, (h, (g, ((x, zx), (y, zy)))))))) = i\n'.replace('))))))))',')))))))))')
AR='p, a, e, pc, fp, m, xl, xh'; BR='q, b, e, pc, fp, m, yl, yh'
def turned(name,ty,f): return f'def {name}(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, i: {ty}(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> Ins.got(zo, m, pc, fp, n, e, d, xl, xh, yl, yh):\n'+P5+f'  (c, (a, (b, (p, (q, (h, (g, ((Om.{f}(two, {AR}, x), zx), (Om.{f}(two, {BR}, y), zy)))))))))\n\n'
i_+=re.sub(r'O\.Arg\((\w), two, ',r'Om.Got(\1, ',i_.replace('def Ins(+two: U32, ','def Ins.got('))+'# the instruction of a turn that may read the answer of the host\n'+re.sub(r'O\.Arg\((\w), two, ',r'An.operand_Arg(two, \1, ',i_.replace('def Ins(','def Ins.answer('))+'# the instruction of a turn that may read how many pages there are\n'+re.sub(r'O\.Arg\((\w), two, ',r'Pa.operand_Arg(two, \1, ',i_.replace('def Ins(','def Ins.pages('))+'# the instruction of a turn that may read how many pages the arrays have\n'+re.sub(r'O\.Arg\((\w), two, ',r'Aa.operand_Arg(two, \1, ',i_.replace('def Ins(','def Ins.arrays('))+turned('ins.got','Ins','got')+turned('answer.got','Ins.answer','got.answer')+turned('pages.got','Ins.pages','got.pages')+turned('arrays.got','Ins.arrays','got.arrays')
body=i_+o+q+S_['Rest']+r+REST+t
L=S_['Rest.may']; sig=L[L.index('(')+1:L.index(') -> Data')]
VS=re.search(r'\[run, left[^\]]*\]',L)[0]
nm=', '.join(re.findall(r'\+(\w+):',sig))
body=body.replace(REST,REST+f'''def rest(+zo: Ck.Rule, {sig}, h: Op.memory(zo, {nm})) -> Rest.memory(zo, {nm}):
  +vs : List<&2, U32> = {VS}
  +cs = Ma.Ops.cases(Ma.Ops.all())
  +k = U32.and(n, 127)
  My.next.is(Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, vs, m), +x => T0.Both(T0.Code.touches(cs, 0, x, 0, vs, m), T0.After(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => T0.Code.touches(Ma.Tested(T.Last()), 0, 0, 0, ws, ds))), zo, k, {{==}},
    My.both(T0.Code.touches(cs, 0, k, 0, vs, m), T0.After(Me.Code.run(cs, 0, k, 0, vs, m), ws => ds => T0.Code.touches(Ma.Tested(T.Last()), 0, 0, 0, ws, ds)), zo, h,
      My.after(Me.Code.run(cs, 0, k, 0, vs, m), ws => ds => T0.Code.touches(Ma.Tested(T.Last()), 0, 0, 0, ws, ds), zo, +ws => +ds => _ => last(zo, ws, ds))))

''')
hd+='import ./together.bend as T0\n'
if 'as K\n' not in hd: hd+='import ../../../../Shared/proofs/kit.bend as K\n'
hd=''.join(l+'\n' for l in dict.fromkeys(hd.strip().split('\n')) if l=='import Base' or re.search(r'(?<![\w.])'+l.split(' as ')[-1]+r'\.',body))
open(D+'turn_memory.bend','w').write(hd+note('step.bend')+body.rstrip()+'\n')

# op_memory.bend: the operations that touch the memory, each with what the rule must allow. All others are Op.quiet
N='run left pc next fp alt sp two acc code pe pa pb pd xl xh yl yh rl rh many to ok u w fs fe fm'.split()
VARS='+pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32'
IX={'U':23,'W':24,'Acc':8,'RL':18,'RH':19,'Many':20}
def start(k): return ['run','left','pc','U32.add(pc, 4)','fp','alt','sp','two','acc',str(k),'e','pa','pb','d','x1','x2','y1','y2','x1','x2','0','fp','ok','u','w','fs','fe','fm']
def V(v): return '['+', '.join(v)+']'
def code(ops):
    if not ops: return 'Ma.End()'
    o=ops[0]; r=code(ops[1:])
    return f"Ma.Let(Ma.{ {'Many':'Many.var'}.get(o[1],o[1]) }(), {o[2]}, {r})" if o[0]=='let' else f"Ma.Put({o[1]}, {o[2]}, {o[3]}, {r})"
def prove(k,ops,vs,mm='m',ev=0):
    if not ops: return '{==}'
    o=ops[0]; c=code(ops[1:]); pad='\n    '
    if o[0]=='let':
        _,v,e,val,he,a=o
        if val is None:
            x=f'a{ev}'; ws=list(vs); ws[IX[v]]=x
            return f"My.set.any(zo, Ma.{ {'Many':'Many.var'}.get(v,v) }(), {e}, {c}, {k}, {k}, {V(vs)}, {mm}, {a}, +{x} =>{pad}{prove(k,ops[1:],ws,mm,ev+1)})"
        ws=list(vs); ws[IX[v]]=val
        return f"My.set.is(zo, Ma.{v}(), {e}, {c}, {k}, {k}, {V(vs)}, {mm}, {val}, {he}, {a},{pad}{prove(k,ops[1:],ws,mm,ev)})"
    _,b,at,e,j,ae,t=o; n=f'c{ev}'
    return f"My.put(zo, {b}, {at}, {e}, {c}, {k}, {k}, {V(vs)}, {mm}, {j}, {{==}}, {{==}}, {ae}, {t}, +{n} =>{pad}{prove(k,ops[1:],vs,n,ev+1)})"
U_='Ma.V(Ma.U())'; plus=lambda n: f'Ma.Add({U_}, Ma.K({n}))'; at1=lambda i: f'Sh.Exp.at{{1, {i}}}'
rd=lambda j,p: f'My.one(T.Touch{{False{{}}, 1, {j}}}, Nil{{}}, zo, {p}, {{==}})'
E_='{==}'
def both(p,q,h): return f'K.and.l({p}, {q}, {h})',f'K.and.r({p}, {q}, {h})'
out='''# the word j of the memory may be written
def Half.put(+zo: Ck.Rule, +j: U32) -> Bool:
  Ck.Put.ok(zo, My.Word.of(j))

# both halves of a word may be read, or written
def Pair.ok(+zo: Ck.Rule, +j: U32) -> Bool:
  Om.Half.ok(zo, j) && Om.Half.ok(zo, U32.add(j, 1))

def Pair.put(+zo: Ck.Rule, +j: U32) -> Bool:
  Half.put(zo, j) && Half.put(zo, U32.add(j, 1))

'''
def op(name,k,prem,ops,extra=''):
    global out
    nm=', '.join(re.findall(r'\+(\w+):',VARS))
    out+=f"def {name}(+zo: Ck.Rule, {VARS}{extra}, {prem}) -> S.Op.memory(zo, {k}, {nm}):\n  {prove(k,ops,start(k))}\n\n"
def give(): return [('let','Many','Ma.K(1)',None,None,E_)]
J='U32.add(O.Right(x1, 2n), O.Left(y1, 1n))'; J1=f'U32.add({J}, 1)'
p,q=both(f'Om.Half.ok(zo, {J})',f'Om.Half.ok(zo, {J1})','p')
op('load',41,f'+p: My.Yes(Pair.ok(zo, {J}))',[('let','U','Ma.Add(Ma.Shr(Ma.X(), 2), Ma.Shl(Ma.Y(), 1))',J,E_,E_),('let','RL',at1(U_),None,None,rd(J,p)),('let','RH',at1(plus(1)),None,None,rd(J1,q))]+give())
B='U32.add(x1, y1)'
op('byte',42,f'+p: My.Yes(Om.Half.ok(zo, O.Right({B}, 2n)))',[('let','U','Ma.Add(Ma.X(), Ma.Y())',B,E_,E_),('let','RL',f'Ma.And(Ma.Shift(Sh.Bin.shr{{}}, {at1(f"Ma.Shr({U_}, 2)")}, Ma.Shl({U_}, 3)), Ma.K(255))',None,None,rd(f'O.Right({B}, 2n)','p')),('let','RH','Ma.K(Wo.High(Wo.Kind.word(8n), 16))',None,None,E_)]+give())
J='U32.add(O.Right(x1, 2n), O.Left(d, 1n))'; J1=f'U32.add({J}, 1)'
p,q=both(f'Half.put(zo, {J})',f'Half.put(zo, {J1})','p')
op('store',55,f'+p: My.Yes(Pair.put(zo, {J}))',[('let','U','Ma.Add(Ma.Shr(Ma.X(), 2), Ma.Shl(Ma.V(Ma.PD()), 1))',J,E_,E_),('put',1,U_,'Ma.Y()',J,E_,p),('put',1,plus(1),'Ma.YH()',J1,E_,q)])
J='O.Right(x1, 2n)'
p,q=both(f'Om.Half.ok(zo, {J})',f'Half.put(zo, {J})','p')
op('put',56,f'+p: My.Yes(Om.Half.ok(zo, {J}) && Half.put(zo, {J}))',[('let','U','Ma.Shr(Ma.X(), 2)',J,E_,E_),('let','W','Ma.Shl(Ma.X(), 3)','O.Left(x1, 3n)',E_,E_),
  ('put',1,U_,f'Ma.Join(Ma.And({at1(U_)}, Ma.Xor(Ma.Shift(Sh.Bin.shl{{}}, Ma.K(255), Ma.V(Ma.W())), Ma.K(4294967295))), Ma.Shift(Sh.Bin.shl{{}}, Ma.Y(), Ma.V(Ma.W())))',J,rd(J,p),q)])
J='U32.add(O.Right(h, 2n), O.Left(d, 1n))'
HE='R.back(U32, q => {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, q, a => Me.Bin.eval(Sh.Bin.shr{}, a, 2)), +a => Maybe.bind(&2, U32, U32, Some{O.Left(d, 1n)}, b => Some{U32.add(a, b)})) == Some{'+J+'} : Maybe<&2, U32>}, Me.Read(m, 0, 16), h, r, {==})'
LU=('let','U','Ma.Add(Ma.Shr(Sh.Exp.at{0, Ma.K(16)}, 2), Ma.Shl(Ma.V(Ma.PD()), 1))',J,HE,E_)
Jn=lambda n:f'U32.add({J}, {n})'
p,q=both(f'Half.put(zo, {J})',f'Half.put(zo, {Jn(1)})','p')
EX=', +h: U32, +r: F.At(m, 0, 16, h)'
op('cell',59,f'+p: My.Yes(Pair.put(zo, {J}))',[LU,('put',1,U_,'Ma.X()',J,E_,p),('put',1,plus(1),'Ma.XH()',Jn(1),E_,q),('let','Acc','Ma.And(Ma.V(Ma.Acc()), Ma.XH())',None,None,E_)],EX)
A2=f'Half.put(zo, {Jn(2)}) && Half.put(zo, {Jn(3)})'
p2,q2=both(f'Half.put(zo, {Jn(2)})',f'Half.put(zo, {Jn(3)})','p2')
op('cell_two',60,f'+p: My.Yes(Pair.put(zo, {J})), +p2: My.Yes({A2})',[LU,('put',1,U_,'Ma.X()',J,E_,p),('put',1,plus(1),'Ma.XH()',Jn(1),E_,q),('put',1,plus(2),'Ma.Y()',Jn(2),E_,p2),('put',1,plus(3),'Ma.YH()',Jn(3),E_,q2),
  ('let','Acc','Ma.And(Ma.V(Ma.Acc()), Ma.And(Ma.XH(), Ma.YH()))',None,None,E_)],EX)
hd='''import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../../shared/word.bend as Wo
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../impl.bend as Ma
import ./run.bend as R
import ./fetch.bend as F
import ./together.bend as T
import ./operand.bend as O
import ./may_memory.bend as My
import ./operand_memory.bend as Om
import ./turn_memory.bend as S
'''
open(D+'op_memory.bend','w').write(hd+'\n# GENERATED by handover/tools/ruled/memory.py: the six operations that touch the memory. For each other one S.Op.quiet of ./turn_memory.bend holds by computing\n\n'+out.rstrip()+'\n')
