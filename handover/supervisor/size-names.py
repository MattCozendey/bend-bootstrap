# the names of numbers written out as numbers, in one text (shared by size-join.py and its merge driver)
import re,os
NUMS='src/Shared/proofs/nums.bend'; MOVED='src/Compiler/Flat/proofs/weight_nums.bend'
def plain(t,f):
    here=lambda q:os.path.normpath(os.path.join(os.path.dirname(f),q)).replace(os.sep,'/') in(NUMS,MOVED)
    x=next((m[2] for m in re.finditer(r'^import (\S+) as (\w+)$',t,re.M) if here(m[1])),None)
    if x:
        t=re.sub(r'(?<![\w.])'+x+r'\.n(\d+)\(\)',r'\1n',t)
        t=re.sub(r'^import (\S+) as \w+\n',lambda m:'' if here(m[1]) else m[0],t,flags=re.M)
    return t
def numbers(t): return {int(x) for x in re.findall(r'^def n(\d+)\(',t,re.M)}

# never touched, by any script here: basal folders, the laws' own files, code and models
QUIET=('src/solver_contract/','src/Book/','bend/')
def allowed(f):
    f=f.replace(os.sep,'/')
    return f.endswith('.bend') and ('/proofs/' in f or f.endswith('/proof.bend')) and not f.startswith(QUIET) and not f.endswith('spec.bend') and '/impl' not in f and '/Model/' not in f and f!=NUMS
