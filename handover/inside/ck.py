# what the runs of checked.bend do at the functions with a mark, in the text of a run that is made from impl.bend
import re
def called(o,ws='ws',s='s',ck='Ck.',run='Ins.run(',b='b',f='Nt.Fn.rt{f}',p='p'):
    return f'{ck}Call.run({o}, {f}, {ws}, {s}, Nt.Ins.run({p}, {b}, {ws}, {s}, fs), +ws2 => +s0 => {ck}{run}{o}, {p}, {b}, ws2, s0, fs))'
def plain(z,ck='Ck.'): return z.replace('Nt.Fun.find(fs, ',ck+'Plain.find(fs, ').replace('Nt.Fun.named(fs, ',ck+'Plain.named(fs, ')
# t: a def with a case for each instruction. An Ins.call may come to a mark; every other way to a function finds one without a mark
def arms(t,o='own9',ck='Ck.'):
    out=[]
    for a in re.split(r'(?m)^(?=    case )',t):
        run=f'{ck}Ins.run({o}, p, b, ws, s, fs)'
        if re.match(r'    case (?:1n\+\(\+p\)|\+n0|0n) Nt\.Ins\.call\{',a):
            if run in a:
                a=a.replace('Nt.Ins.call{f,','Nt.Ins.call{+f,').replace(run,called(o,ck=ck))
                a=re.sub(r'(?<![\w+])b =>','+b =>',a)
        else: a=plain(a,ck)
        out.append(a)
    return ''.join(out)
