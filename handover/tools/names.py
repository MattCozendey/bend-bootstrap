# names that a proof takes from a file which does not define them: preflight misses some
import re,sys,os
f=sys.argv[1]; s=open(f).read(); s=re.sub(r"#.*","",s); d=os.path.dirname(f)
im=dict((m[2],os.path.normpath(os.path.join(d,m[1]))) for m in re.finditer(r"import (\S+) as (\w+)",s))
b=s[s.rindex("import "):]
for a,p in im.items():
  t=open(p).read()
  for n in sorted(set(re.findall(r"(?<![\w.])"+a+r"\.([\w.]*\w)",b))):
    if not re.search(r"^\s*(def|law|type|proof)?\s*-?"+re.escape(n)+r"\b(?!\.)",t,re.M): print(a,n,p)
own=set(re.findall(r"^(?:def|law|type)\s+~?([\w.]+)",s,re.M))|set(re.findall(r"^  ([A-Z][\w.]*)\{",s,re.M))
std=set("Nat List Equal Maybe Bool U32 Empty Unit Sigma Either Tuple".split())
for n in sorted(set(re.findall(r"(?<![\w.])([A-Z]\w*\.[\w.]*\w)",b))):
  a=n.split(".")[0]
  if a not in im and a not in std and n not in own: print("no import:",n)
