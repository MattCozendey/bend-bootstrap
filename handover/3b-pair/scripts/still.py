import re
src=open('src/Targets/Wasm/Model/shared/exec.bend',encoding='utf-8').read().replace('\r','')
chunks=re.split(r'\n(?=def |type |# )',src)
defs={}
for c in re.split(r'\n(?=def |type )',src):
    m=re.match(r'def ([\w.]+)\(',c)
    if m:
        lines=[]
        for l in c.split('\n'):
            if l.startswith('#'): break
            lines.append(l)
        defs[m.group(1)]='\n'.join(lines).rstrip()
def depth_scan(s):
    d=0
    for i,ch in enumerate(s):
        if ch in '({[': d+=1
        elif ch in ')}]': d-=1
        elif ch=='<' and re.match(r'[&\w-]',s[i+1:i+2] or ' '): d+=1
        elif ch=='>' and s[i-1] not in '=-': d-=1
        yield i,ch,d
def split(s):
    out=[];st=0
    for i,ch,d in depth_scan(s):
        if ch==',' and d==0: out.append(s[st:i].strip()); st=i+1
    if s[st:].strip(): out.append(s[st:].strip())
    return out
def parse(name):
    t=defs[name]
    i=t.index('(')
    d=0
    for j in range(i,len(t)):
        if t[j]=='(':d+=1
        if t[j]==')':
            d-=1
            if d==0: break
    params=split(t[i+1:j].replace('\n',' '))
    k=t.index(':\n',j)
    return params,t[j+1:k].strip(),t[k+2:]
def pre(s): return re.sub(r'(?<![\w.])Wasm\.',r'Ex.Wasm.',s)
def patvars(p):
    # mark lowercase pattern variables with +
    return re.sub(r'(?<![\w.+])([a-z]\w*)(?![\w.{]|n\b)',lambda m: '+'+m.group(1),p)
SIG={}
for k in 'i32 i64 f32 f64 v128 null func exn extern'.split(): SIG['Sx.Wasm.Value.'+k]=('V',1)
SIG.update({'Con':('L',2),'Nil':('L',0),'None':('M',0),'Some':('M',1),'Sx.Wasm.Memarg':('A',3),'Wasm.Tab':('T',4),'Wasm.Label':('B',5),'Sx.Wasm.Functype':('F',2),'Mm.Wasm.Mem':('E',4),'U32':('U',1),'Sx.Wasm.Catch.tag':('C',2),'Sx.Wasm.Catch.tag_ref':('C',2),'Sx.Wasm.Catch.all':('C',1),'Sx.Wasm.Catch.all_ref':('C',1)})
def ctors(t): return [(k,v[1]) for k,v in SIG.items() if v[0]==t]
def pp(e):
    e=e.strip().lstrip('+')
    if e.endswith('}'):
        k=e.index('{'); return (e[:k],[pp(x) for x in split(e[k+1:-1])])
    if re.match(r'\d+n$',e): return ('#'+e,[])
    return None
def show(p):
    if p is None: return '_'
    return p[0][1:] if p[0][0]=='#' else p[0]+'{'+', '.join(map(show,p[1]))+'}'
def spec(rows,c,a):
    o=[]
    for r in rows:
        if r[0] is None: o.append([None]*a+r[1:])
        elif r[0][0]==c: o.append(r[0][1]+r[1:])
    return o
def missing(rows,n):
    if n==0: return [] if rows else [[]]
    heads=[r[0][0] for r in rows if r[0] is not None]
    if not heads: return [[None]+m for m in missing([r[1:] for r in rows],n-1)]
    out=[]
    if heads[0][0]=='#':
        for h in dict.fromkeys(heads): out+=[[(h,[])]+m for m in missing(spec(rows,h,0),n-1)]
        top=max(int(h[1:-1]) for h in heads)
        for m in missing([r[1:] for r in rows if r[0] is None],n-1):
            out+=[[('#%dn'%j,[])]+m for j in range(top+1) if '#%dn'%j not in heads]+[[('#%dn+_'%(top+1),[])]+m]
        return out
    for c,a in ctors(SIG[heads[0]][0]):
        for m in missing(spec(rows,c,a),a+n-1): out.append([(c,m[:a])]+m[a:])
    return out
def toks(s):
    out=[];st=0;s=s+' '
    for i,ch,d in depth_scan(s):
        if ch==' ' and d==0:
            if s[st:i].strip(): out.append(s[st:i].strip())
            st=i+1
    return out
NAMES='''pushed push vpushed exec.unop exec.binop exec.eqz exec.relop exec.cvtop exec.vec.of exec.vec exec.is_null exec.drop exec.select exec.global_get exec.global_set
exec.table_get.of exec.table_get exec.table_set.of exec.table_set exec.table_size.of exec.table_size exec.table_fill.of exec.table_fill exec.table_copy.of exec.table_copy exec.table_init.of exec.table_init exec.elem_drop
loaded vload.at exec.vload vload_lane.at exec.vload_lane exec.memory_size.of exec.memory_size exec.data_drop'''.split()
STEPS='''step.end step.br.to step.br step.set step.tee step.block step.if step.br_if.if step.br_if step.br_table step.br_on_null step.br_on_non_null step.called step.invoke.of step.invoke step.call_ref step.checked step.indirect step.call_indirect step.catch step.thrown step.throw step.throw_ref'''.split()
HAND={'plain.if','exec.as_non_null','exec.table_grow','step.checked.if','step.caught','step.handle','step.throw.of'}
known={'Wasm.'+n for n in NAMES+STEPS}|{'Wasm.'+n for n in HAND}
def call(e):
    m=re.match(r'([\w.]+)\((.*)\)$',e,re.S)
    if not m: return None
    return m.group(1),split(m.group(2))
def leaf(e):
    e=e.strip()
    c=call(e)
    if c:
        f,a=c
        if f in ('Wasm.plain.if','Wasm.step.checked.if'):
            v,b=a[2].split('=>',1); v=v.strip()
            return f"{f[5:]}({pre(a[0])}, {pre(a[1])}, {v} => {pre(b.strip())}, {v} => {leaf(b)})"
        if f in known: return f"{f[5:]}({', '.join(pre(x) for x in a)})"
        raise Exception(e)
    m=re.match(r'Wasm\.(Plain|Step)\.\w+\{(.*)\}$',e,re.S)
    assert m,e
    last=split(m.group(2))[-1]
    c=call(last)
    if c:
        assert c[0].startswith('Wasm.Store.with_'),e
        return f"{c[0][5:]}({', '.join(pre(x) for x in c[1])})"
    assert re.match(r'^s2?$',last),e
    return '{==}'
def gen(n):
    params,ret,body=parse('Wasm.'+n)
    kind=ret.split('.')[-1]
    ps=[];names=[]
    for p in params:
        nm,ty=p.split(':',1); q=nm[0] if nm[0] in '+-~' else ''; nm=nm.lstrip('+-~')
        fn='->' in ty
        ps.append(('-' if q=='-' else '' if fn else '+')+nm+':'+pre(ty)); names.append(nm)
    out=[f"def {n}({', '.join(ps)}) -> {{{kind}.mems(Ex.Wasm.{n}({', '.join(names)})) == Ex.Wasm.Store.mems(s) : MS()}}:"]
    L=body.split('\n'); i=0; rows={}
    while i<len(L):
        l=L[i]; ind=len(l)-len(l.lstrip()); t=l.strip()
        if not t: i+=1; continue
        if t.startswith('match '): out.append(pre(l)); i+=1; continue
        if t.startswith('case '):
            m=re.match(r'case (.*?):(\s+\S.*)?$',t)
            assert not m.group(2),t
            row=[pp(x) for x in toks(m.group(1))]
            if ind not in rows or L[i-1].strip().startswith('match '): rows[ind]=[]
            if all(x is None for x in row) and rows[ind] and any(x for r in rows[ind] for x in r) and re.match(r'^[_ ]+$',m.group(1)):
                j=i+1; b2=''
                while j<len(L) and L[j].strip() and len(L[j])-len(L[j].lstrip())>ind: b2+=' '+L[j].strip(); j+=1
                if not b2.strip().startswith('match'):
                    for v in missing(rows[ind],len(row)):
                        out.append(' '*ind+'case '+pre(' '.join(map(show,v)))+':'); out.append(' '*ind+'  '+leaf(b2))
                    i=j; continue
            rows[ind].append(row)
            out.append(' '*ind+'case '+pre(patvars(m.group(1)))+':'); i+=1; continue
        # statement
        j=i+1; txt=t
        while j<len(L) and L[j].strip() and (len(L[j])-len(L[j].lstrip())>ind or L[j].strip()[0] in ')}'): txt+=' '+L[j].strip(); j+=1
        i=j
        if re.match(r'\+?\w+ = ',txt): out.append(' '*ind+pre(txt) if txt[0]=='+' else ' '*ind+'+'+pre(txt)); continue
        m=re.match(r'\((\w+), (\w+)\) = (.*)$',txt)
        if m: out.append(' '*ind+f"(+{m.group(1)}, +{m.group(2)}) = {pre(m.group(3))}"); continue
        out.append(' '*ind+leaf(txt))
    return '\n'.join(out)
head='''# What an instruction does to the memories
# ========================================
#
# An instruction that is no store, no bulk write and no grow leaves the memories of the store as they were.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/shared/num/simd.bend as Sm
import ../shared/exec.bend as Ex

def MS() -> Data:
  List<&2, Mm.Wasm.Mem>

def Plain.store(p: Ex.Wasm.Plain) -> Ex.Wasm.Store:
  match p:
    case Ex.Wasm.Plain.ok{_, s}:
      s
    case Ex.Wasm.Plain.trap{s}:
      s

def Plain.mems(p: Ex.Wasm.Plain) -> MS():
  Ex.Wasm.Store.mems(Plain.store(p))

def Step.store(t: Ex.Wasm.Step) -> Ex.Wasm.Store:
  match t:
    case Ex.Wasm.Step.next{_, s}:
      s
    case Ex.Wasm.Step.call{_, _, s}:
      s
    case Ex.Wasm.Step.tail{_, s}:
      s
    case Ex.Wasm.Step.done{_, s}:
      s
    case Ex.Wasm.Step.trap{s}:
      s
    case Ex.Wasm.Step.throw{_, s}:
      s

def Step.mems(t: Ex.Wasm.Step) -> MS():
  Ex.Wasm.Store.mems(Step.store(t))

# The store with another part
# ---------------------------
'''
TY={'bits':'List<&2, Bool>','tables':'List<&2, Ex.Wasm.Tab>','globals':'List<&2, Sx.Wasm.Value>','elems':'List<&2, List<&2, Sx.Wasm.Value>>','datas':'List<&2, List<&2, Word(8n)>>','exns':'List<&2, Ex.Wasm.Exn>','grows':'List<&2, Bool>'}
W=[]
for k,t in TY.items():
    W.append(f'''def Store.with_{k}(+s: Ex.Wasm.Store, -x: {t}) -> {{Ex.Wasm.Store.mems(Ex.Wasm.Store.with_{k}(s, x)) == Ex.Wasm.Store.mems(s) : MS()}}:
  match s:
    case Ex.Wasm.Store{{_, _, _, _, _, _, _, _}}:
      {{==}}''')
W.append('''def Store.with_table(+s: Ex.Wasm.Store, +x: U32, +t: Ex.Wasm.Tab) -> {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_table(s, x, t)) == Ex.Wasm.Store.mems(s) : MS()}:
  Store.with_tables(s, Ex.Wasm.put(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x, t))

def Store.grow(+ok: Bool, +s: Ex.Wasm.Store) -> {Ex.Wasm.Store.mems(granted(Ex.Wasm.Store.grow(ok, s))) == Ex.Wasm.Store.mems(s) : MS()}:
  match ok:
    case True{}:
      Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n))
    case False{}:
      {==}''')
hand1='''# Numbers, references, variables and tables
# -----------------------------------------

def plain.if(+ok: Bool, +s: Ex.Wasm.Store, -more: Ex.Wasm.Store -> Ex.Wasm.Plain, h: @+t: Ex.Wasm.Store -> {Plain.mems(more(t)) == Ex.Wasm.Store.mems(t) : MS()}) -> {Plain.mems(Ex.Wasm.plain.if(ok, s, more)) == Ex.Wasm.Store.mems(s) : MS()}:
  match ok:
    case True{}:
      h(s)
    case False{}:
      {==}

def as_non_null.if(ok: Bool, -a: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) -> {Plain.mems(Bool.pick(Ex.Wasm.Plain, ok, Ex.Wasm.Plain.trap{s}, Ex.Wasm.Plain.ok{a, s})) == Ex.Wasm.Store.mems(s) : MS()}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def exec.as_non_null(+stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.as_non_null(stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+v, +rest}:
      as_non_null.if(Ex.Wasm.is_null(v), Con{v, rest}, s)
    case Nil{}:
      {==}

def table_grow.done(r: Bool & Ex.Wasm.Store, +x: U32, +is64: Bool, +size: Word(64n), +max: Maybe<&2, Word(64n)>, +refs: Ex.Wasm.Refs, +n: Word(64n), +v: Sx.Wasm.Value, +stack: List<&2, Sx.Wasm.Value>) ->
  {Plain.mems(Ex.Wasm.exec.table_grow.done(r, x, is64, size, max, refs, n, v, stack)) == Ex.Wasm.Store.mems(granted(r)) : MS()}:
  (ok, +s) = r
  match ok:
    case True{}:
      Store.with_table(s, x, Ex.Wasm.Tab{is64, Word.add(64n, size, n), max, Ex.Wasm.Refs.splice(refs, Ex.Wasm.Refs.all{v}, size)})
    case False{}:
      {==}

def table_grow.of(+t: Maybe<&2, Ex.Wasm.Tab>, +x: U32, +n: Word(64n), +v: Sx.Wasm.Value, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) ->
  {Plain.mems(Ex.Wasm.exec.table_grow.of(t, x, n, v, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t:
    case Some{Ex.Wasm.Tab{+is64, +size, +max, +refs}}:
      +ok: Bool = Mm.Wasm.Mem.grow.max(Word.add(80n, Mm.Wasm.Mem.wide(size), Mm.Wasm.Mem.wide(n)), max) && Cmp.is_le(Word.cmp(80n, Word.add(80n, Mm.Wasm.Mem.wide(size), Mm.Wasm.Mem.wide(n)), Ex.Wasm.Tab.limit(is64)))
      Equal.trans(MS(), Plain.mems(Ex.Wasm.exec.table_grow.done(Ex.Wasm.Store.grow(ok, s), x, is64, size, max, refs, n, v, stack)), Ex.Wasm.Store.mems(granted(Ex.Wasm.Store.grow(ok, s))), Ex.Wasm.Store.mems(s),
        table_grow.done(Ex.Wasm.Store.grow(ok, s), x, is64, size, max, refs, n, v, stack), Store.grow(ok, s))
    case None{}:
      {==}

def exec.table_grow(+x: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_grow(x, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+n, Con{+v, +rest}}:
      table_grow.of(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), x, Ex.Wasm.addr(n), v, rest, s)
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
'''
hand2='''# Control
# -------

def step.plain(p: Ex.Wasm.Plain, -rest: List<&2, Sx.Wasm.Instr>, -labels: List<&2, Ex.Wasm.Label>, -results: Nat, -locals: List<&2, Sx.Wasm.Value>) -> {Step.mems(Ex.Wasm.step.plain(p, rest, labels, results, locals)) == Plain.mems(p) : MS()}:
  match p:
    case Ex.Wasm.Plain.ok{_, _}:
      {==}
    case Ex.Wasm.Plain.trap{_}:
      {==}

def step.checked.if(+ok: Bool, +s: Ex.Wasm.Store, -more: Ex.Wasm.Store -> Ex.Wasm.Step, h: @+t: Ex.Wasm.Store -> {Step.mems(more(t)) == Ex.Wasm.Store.mems(t) : MS()}) -> {Step.mems(Ex.Wasm.step.checked.if(ok, s, more)) == Ex.Wasm.Store.mems(s) : MS()}:
  match ok:
    case True{}:
      h(s)
    case False{}:
      {==}
'''
hand3='''def step.caught(+c: Maybe<&2, Sx.Wasm.Catch>, +a: U32, +fields: List<&2, Sx.Wasm.Value>, +h: Nat, +outer: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, -more: Unit -> Ex.Wasm.Step,
  g: @u: Unit -> {Step.mems(more(u)) == Ex.Wasm.Store.mems(s) : MS()}) -> {Step.mems(Ex.Wasm.step.caught(c, a, fields, h, outer, results, stack, locals, s, more)) == Ex.Wasm.Store.mems(s) : MS()}:
  match c:
    case None{}:
      g(Unit{})
    case Some{+k}:
      step.catch(k, a, fields, List.drop(&2, Sx.Wasm.Value, stack, Nat.sub(List.length(&2, Sx.Wasm.Value, stack), h)), outer, results, locals, s)

def step.handle(+a: U32, +t: U32, +fields: List<&2, Sx.Wasm.Value>, labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.handle(a, t, fields, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match labels:
    case Nil{}:
      {==}
    case Con{Ex.Wasm.Label{_, _, _, +h, +cs}, +outer}:
      step.caught(Ex.Wasm.catch.find(t, cs), a, fields, h, outer, results, stack, locals, s, u => Ex.Wasm.step.handle(a, t, fields, outer, results, stack, locals, s), u => step.handle(a, t, fields, outer, results, stack, locals, s))

def step.throw.of(+t: Maybe<&2, Sx.Wasm.Functype>, +x: U32, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.throw.of(t, x, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t:
    case None{}:
      {==}
    case Some{Sx.Wasm.Functype{+ps, _}}:
      +p = List.length(&2, Sx.Wasm.Valtype, ps)
      +fields = List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, p))
      +a = U32.from_nat(List.length(&2, Ex.Wasm.Exn, Ex.Wasm.Store.exns(s)))
      +es = List.append(&2, Ex.Wasm.Exn, Ex.Wasm.Store.exns(s), [Ex.Wasm.Exn{x, fields}])
      Equal.trans(MS(), Step.mems(Ex.Wasm.step.handle(a, x, fields, labels, results, List.drop(&2, Sx.Wasm.Value, stack, p), locals, Ex.Wasm.Store.with_exns(s, es))), Ex.Wasm.Store.mems(Ex.Wasm.Store.with_exns(s, es)), Ex.Wasm.Store.mems(s),
        step.handle(a, x, fields, labels, results, List.drop(&2, Sx.Wasm.Value, stack, p), locals, Ex.Wasm.Store.with_exns(s, es)), Store.with_exns(s, es))
'''
g='''def granted(r: Bool & Ex.Wasm.Store) -> Ex.Wasm.Store:
  (_, s) = r
  s
'''
parts=[head,g]+W+[hand1]+[gen(n) for n in NAMES]+[hand2]
i=STEPS.index('step.catch')
parts+=[gen(n) for n in STEPS[:i+1]]+[hand3]+[gen(n) for n in STEPS[i+1:]]
open('src/Targets/Wasm/Model/proofs/still.bend','w',encoding='utf-8',newline='\n').write('\n\n'.join(p.strip('\n') for p in parts)+'\n')
