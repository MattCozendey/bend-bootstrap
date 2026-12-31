# no_ps.py : the parts of a step as imports, and not as the template parameter ~ps (run it from the root of the repo; it can run twice)
#
# The front end puts the value of a template parameter into each copy, evaluated to its end. For ps that is the text of all proofs of the parts, so no use of pair_step.bend compiles.
# With imports the p.* of pair_step.bend are names, and each copy stays small.
import re, os
P='src/Targets/Pair/proofs/link/'
NAMES={'hear':'Jh.hear()','hear.calm':'Jc.Hear.calm(Unit{})','act':'Js.act()','act.calm':'Jc.Act.calm(Unit{})','wake':'Js.wakes()','wake.calm':'Jc.Wake.calm(Unit{})','died':'Jd.died()','died.calm':'Jc.Died.calm(Unit{})',
 'fell':'Js.fell()','taken.calm':'Jc.Taken.calm(Unit{})','told.one':'Jt.proven(~A, ~read_a)','told.two':'Jt.proven(~B, ~read_b)','told.calm':'Jm.proven(Unit{})','give':'Js.give()','give.calm':'Jc.Give.calm(Unit{})',
 'clean':'Js.clean()','clean.calm':'Jc.Clean.calm(Unit{})','launch':'Jn.proven(Unit{})','launch.full':'Jc.Launch.full(Unit{})','say':'Jy.Say(Unit{})','say.full':'Jc.Say.full(Unit{})'}
IMPORTS='''import ./pair_calm.bend as Jc
import ./told_calm.bend as Jm
import ./told_pair.bend as Jt
import ./pair_p_hear.bend as Jh
import ./pair_p_small.bend as Js
import ./pair_p_ended.bend as Jd
import ./pair_p_launch.bend as Jn
import ./pair_say.bend as Jy
'''
def strip(s):
    s=re.sub(r', ~ps: (St\.)?Parts\(~A, ~B, ~read_a, ~read_b\)','',s)
    return re.sub(r', ~ps(?![\w:])','',s)
f=P+'pair_step.bend'; s=open(f).read()
if '~ps' in s:
    s=strip(s)
    chunks=re.split(r'(?m)^(?=def |# )',s); out=[]
    for c in chunks:
        m=re.match(r'def (get|p)\.([\w.]+)\(',c)
        if m and m.group(2) in NAMES:
            if m.group(1)=='get': continue
            head=c.split('\n')[0]; c=head+'\n  '+NAMES[m.group(2)]+'\n\n'
        out.append(c)
    s=''.join(out)
    i=s.rindex('\nimport '); j=s.index('\n',i+1)+1
    s=s[:j]+IMPORTS+s[j:]
    open(f,'w').write(s)
for g in os.listdir(P):
    if g in('pair_step.bend',) or not g.startswith('pair_') or not g.endswith('.bend'): continue
    s=open(P+g).read()
    if '~ps' in s:
        s=re.sub(r', ~first: Pp\.First\(Unit\{\}\)','',strip(s))
        s=re.sub(r', ~first(?![\w:])','',s)
        s=re.sub(r'def p\.first\(~first: Pp\.First\(Unit\{\}\)\) -> Pp\.First\(Unit\{\}\):\n  first\n','def p.first() -> Pp.First(Unit{}):\n  Jf.proven(Unit{})\n',s).replace('p.first(~first)','p.first()')
        if 'Jf.proven' in s and ' as Jf' not in s:
            i=s.rindex('\nimport '); j=s.index('\n',i+1)+1; s=s[:j]+'import ./pair_p_first.bend as Jf\n'+s[j:]
        open(P+g,'w').write(s)
