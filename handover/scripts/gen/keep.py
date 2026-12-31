import re
P='src/Targets/Pair/proofs/link/'
def args_at(s,i):
    d=1;j=i;a=i;out=[]
    while d:
        ch=s[j]
        if ch in '([{': d+=1
        elif ch in ')]}':
            d-=1
            if d==0: out.append((a,j))
        elif ch=='<' : pass
        elif ch==',' and d==1: out.append((a,j)); a=j+1
        j+=1
    return out,j
def params(line,i):
    # split header params, <..> aware
    d=1;j=i;a=i;out=[];g=0
    while d:
        ch=line[j]
        if ch in '([{': d+=1
        elif ch in ')]}':
            d-=1
            if d==0: out.append(line[a:j]);break
        elif ch=='<': g+=1
        elif ch=='>' and line[j-1] not in '-=': g-=1
        elif ch==',' and d==1 and g==0: out.append(line[a:j]); a=j+1
        j+=1
    return out
def defs(s):
    d={}
    for m in re.finditer(r'^def ([\w.]+)\(',s,re.M):
        ps=params(s,m.end())
        idx=[k for k,p in enumerate(ps) if re.match(r'\s*[+-]?v: L\.Who$',p)]
        if idx: d[m.group(1)]=idx[0]
    return d
def conv(s,loc,mods):
    """puts b before the role in each def and call. loc: name->index; mods: alias->(name->index)"""
    i=0; rx=re.compile(r'(?<![\w.])((?:[A-Z]\w*\.)?)([A-Za-z][\w.]*)\(')
    while True:
        m=rx.search(s,i)
        if not m: return s
        i=m.end()
        whole=m.group(1)+m.group(2)
        idx=None
        if whole in loc: idx=loc[whole]
        else:
            for a,t in mods.items():
                if whole.startswith(a+'.') and whole[len(a)+1:] in t: idx=t[whole[len(a)+1:]]
        if idx is None: continue
        if s[max(0,m.start()-4):m.start()]=='def ':
            ps=params(s,i); pos=i+sum(len(p)+1 for p in ps[:idx])
            sign='-' if ps[idx].strip()[0]=='-' else ('+' )
            ins=(' ' if idx else '')+sign+'b: '+BASE+(',' if idx else ', ')
            s=s[:pos]+ins+s[pos:]; i=pos+len(ins) if idx==0 else i
            if idx!=0: i=m.end()
        else:
            a,e=args_at(s,i); pos=a[idx][0]
            ins=' b,' if idx else 'b, '
            s=s[:pos]+ins+s[pos:]
BASE='Base'

def freeb(s):
    "a Bool or a local named b gets the name yes"
    s=re.sub(r'Tuple\{a, b\}:\n(\s+says\(.*), b\)\n',r'Tuple{a, z}:\n\1, z)\n',s)
    out=[]
    for chunk in re.split(r'(?m)^(?=def )',s):
        if re.match(r'def [^\n]*[(, +-]b: Bool',chunk) or re.search(r'(?m)^\s+\+b = ',chunk):
            chunk=re.sub(r'(?<![\w.:{])b: Bool','yes: Bool',chunk)
            keep=chunk.replace('old(b, ','old(@@, ')
            keep=re.sub(r'(match [^\n]*)\bb\b',r'\1yes',keep)
            keep=re.sub(r'(?<![\w.])b(?![\w.:])','yes',keep)
            chunk=keep.replace('old(@@, ','old(b, ')
        out.append(chunk)
    return ''.join(out)
conv0=conv
def conv(s,loc,mods):
    out=[]
    for chunk in re.split(r'(?m)^(?=def )',s):
        m=re.match(r'def ([\w.]+)\(',chunk)
        sh=set()
        if m: sh={x for p in params(chunk,m.end()) for x in re.findall(r'^\s*[+~-]?([\w.]+):',p)}
        out.append(conv0(chunk,{k:v for k,v in loc.items() if k not in sh},mods))
    return ''.join(out)
