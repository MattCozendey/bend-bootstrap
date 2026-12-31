# what the runs of checked.bend do at the functions with a mark, in the text of a run that is made from impl.bend
import re
RUN='Ck.Ins.run(own9, p, b, ws, s, fs)'
# the first call of the text (Ins.call) may come to a mark; every other way to a function finds one without a mark
def call_of(t,run=RUN,ck='Ck.'):
    i=t.index('Nt.Ins.call{f,') if 'Nt.Ins.call{f,' in t else t.index('Nt.Ins.call{+f,'); j=t.index('case 0n Nt.Ins.fix',i)
    a,c,z=t[:i],t[i:j],t[j:]
    assert run in c,c
    c=c.replace('Nt.Ins.call{f,','Nt.Ins.call{+f,').replace(run,f'{ck}Call.run(own9, Nt.Fn.rt{{f}}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => {run.replace("ws, s, fs","ws2, s0, fs")})')
    c=re.sub(r'(List\.length\(&2, Nt\.Wd, ws\)\), )(\+?)b =>',r'\1+b =>',c)
    return a+c+plain(z,ck)
def plain(z,ck='Ck.'): return z.replace('Nt.Fun.find(fs, ',ck+'Plain.find(fs, ').replace('Nt.Fun.named(fs, ',ck+'Plain.named(fs, ')
