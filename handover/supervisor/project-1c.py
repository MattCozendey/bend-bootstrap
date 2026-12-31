import re
from pathlib import Path
root=Path("src/Compiler")
p=root/"shared.bend"
s=p.read_text()
s+='''

# Specialize a projected limit so only this number goes into the program.
def limit(~n: Nat) -> Nat:
  n
'''
p.write_bytes(s.replace('\n\n\n# Specialize','\n\n# Specialize').encode())
for module in ("Drive","Build","Face","Select"):
 p=root/module/"impl.bend"
 s=p.read_text()
 if module=="Drive":
    i=s.index('# at most how big a value is that is not built\ndef Node.room')
    j=s.index('def St.big(',i)
    s=s[:i]+'''def Node.closure_limit(limits: Cfg.Limits) -> Nat:
  match limits:
    case Cfg.Limits{_, _, _, Cfg.Search{_, _, n, _, _, _}, _, _, _, _}:
      n

def Node.row_limit(limits: Cfg.Limits) -> Nat:
  match limits:
    case Cfg.Limits{_, _, _, Cfg.Search{_, _, _, n, _, _}, _, _, _, _}:
      n

def Node.limit(limits: Cfg.Limits) -> Nat:
  match limits:
    case Cfg.Limits{_, _, _, Cfg.Search{_, _, _, _, n, _}, _, _, _, _}:
      n

# at most how big a value is that is not built
def Node.room(~limits: Cfg.Limits, nd: Node) -> Nat:
  match nd:
    case Node.fun{_, _, _}:
      Node.closure_limit(limits)
    case Node.pap{_, _, _}:
      Node.closure_limit(limits)
    case Node.exp{_, _}:
      Node.closure_limit(limits)
    case Node.row{_}:
      Node.row_limit(limits)
    case _:
      Node.limit(limits)

'''+s[j:]
    i=s.index('# how much code of other defs a def of the size z may take\ndef Growth.of')
    j=s.index('# the oracle of a def of the size z',i)
    s=s[:i]+'''def Growth.initial(limits: Cfg.Limits) -> Nat:
  match limits:
    case Cfg.Limits{_, _, _, _, _, Cfg.Cost{n, _, _, _}, _, _}:
      n

def Growth.rate(limits: Cfg.Limits) -> Nat:
  match limits:
    case Cfg.Limits{_, _, _, _, _, Cfg.Cost{_, n, _, _}, _, _}:
      n

# how much code of other defs a def of the size z may take
def Growth.of(~limits: Cfg.Limits, +z: Nat) -> Nat:
  Nat.add(Growth.initial(limits), Nat.mul(Growth.rate(limits), z))

def Acts.initial(limits: Cfg.Limits) -> Nat:
  match limits:
    case Cfg.Limits{_, _, _, _, _, Cfg.Cost{_, _, n, _}, _, _}:
      n

def Acts.rate(limits: Cfg.Limits) -> Nat:
  match limits:
    case Cfg.Limits{_, _, _, _, _, Cfg.Cost{_, _, _, n}, _, _}:
      n

# how many acts a def of the size z may take
def Acts.of(~limits: Cfg.Limits, +z: Nat) -> Nat:
  Nat.add(Acts.initial(limits), Nat.mul(Acts.rate(limits), z))

'''+s[j:]
    s=re.sub(r'(Node\.room|Growth\.of|Acts\.of)\(limits,',r'\1(~limits,',s)
 s=re.sub(r'([\w.]+\(limits\))',r'Cfg.limit(~\1)',s)
 p.write_bytes(s.encode())
 print(module,s.count('Cfg.limit(~'))
