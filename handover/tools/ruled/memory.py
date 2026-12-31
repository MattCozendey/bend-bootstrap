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
for n in ('loose.or','loose.touch','loose.con','loose'): cut(n,'')
body=body.replace('Place.quiet(w, i)','False{}').replace('Place.quiet(w, e)','False{}').replace('Place.quiet(_, e)','False{}').replace('Place.quiet(v, e)','False{}')
a=body.index('def place.quiet('); b=body.index('def quiet.one('); p=body[a:b]
p=p[:p.index('  match i:')]+'  far(Bool.not(U32.is_eq(b, 1)), w, b, j, two, {==}, h)\n\n'
body=body[:a]+p+body[b:]
body=body.replace('; %Equal.sym(Bool, w, v, ev) : Yes(Bool.not(U32.is_eq(c, 1)) || False{});',';').replace('Inl{((ev, eb), ej)}','Inl{((_, eb), ej)}')
body=body.replace(', Writes(two, j), e)',', Ck.Put.ok(two, Word.of(j)), e)').replace(', Reads(j), e)',', Ck.Ok(two, Word.of(j)), e)')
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
    p=zo(p); p=p.replace('def '+k+'(','def '+k+'(+zo: Ck.Rule, ',1)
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

'''
if 'as K\n' not in imp: imp+='import ../../../../Shared/proofs/kit.bend as K\n'
open(D+'operand_memory.bend','w').write(head(imp)+note('operand_may.bend')+ARG+out.rstrip()+'\n')
