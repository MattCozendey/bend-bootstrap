# Makes src/Targets/Spirv/Machine/proofs/answers.bend and src/Targets/Spirv/Link/proofs/decode_answers.bend: the lemmas about one turn that need
# May.Reads, copied for the wider rule of may_answer.bend (a turn that may read the words 4 and 5 of control).
# Use, from the root of the repo: python3 handover/tools/answers.py
import glob, os, re
from os.path import basename, dirname, join, normpath, relpath

BASE = 'src/Targets/Spirv/'
M = BASE + 'Machine/proofs/'
MAY, ANSWER = M + 'may.bend', M + 'may_answer.bend'
DECODE = BASE + 'Link/proofs/decode.bend'
OUT, OUT_DECODE = M + 'answers.bend', BASE + 'Link/proofs/decode_answers.bend'
ROOTS = [(M + 'does.bend', 'none'), (M + 'does.bend', 'one'), (M + 'tests.bend', 'turn'), (M + 'values.bend', 'move'), (M + 'changes.bend', 'set'),
         (M + 'step.bend', 'Turns'), (DECODE, 'instr')]
ORDER = ['operand', 'operand_may', 'step', 'given', 'op_may', 'does', 'tests', 'values', 'changes', 'decode']
# they do not need the rule; only a short name in them looks like it
FREE = {('operand', 'Right'), ('operand', 'Left'), ('step', 'Place')} | {('decode', n) for n in
        ('shr12.cat4', 'pack.e', 'shr8.cat4', 'cat4.x', 'pack.x', 'shr10.cat4', 'cat4.y', 'pack.y')}
END = r'(?=^(?:def|type|#|import) |\Z)'

text_of, defs, imports, ctors = {}, {}, {}, {}
for f in glob.glob(BASE + '**/*.bend', recursive=True):
    if f in (OUT, OUT_DECODE):
        continue
    t = text_of[f] = open(f).read()
    imports[f] = {m[2]: normpath(join(dirname(f), m[1])) for m in re.finditer(r'^import (\S+) as (\w+)', t, re.M)}
    ctors[f] = set()
    for m in re.finditer(r'^(def|type) ([\w.]+)(.*?)' + END, t, re.M | re.S):
        defs[(f, m[2])] = m[3]
        if m[1] == 'type':
            ctors[f] |= {m[2]} | set(re.findall(r'^  ([A-Z][\w.]*)\{', m[0], re.M))


def refs(f, body):
    far = {(imports[f][m[1]], m[2].rstrip('.')) for m in re.finditer(r'\b([A-Z]\w*)\.([\w.]+)', body) if m[1] in imports[f]}
    near = {(f, m[1]) for m in re.finditer(r'(?<![\w.])(\w+(?:\.\w+)*)', body)}
    return {k for k in far | near if k in defs}


calls = {k: refs(k[0], v) for k, v in defs.items()}
needs, more = {(MAY, 'Reads')}, True
while more:
    new = {k for k in defs if k not in needs and k[0] != ANSWER and calls[k] & needs}
    needs |= new
    more = bool(new)

short = lambda f: basename(f)[:-5]
took = set()


def take(k):
    if k in took or k not in needs or k[0] == MAY:
        return
    took.add(k)
    for r in calls[k]:
        take(r)


for r in ROOTS:
    assert r in defs, r
    take(r)
took = {k for k in took if (short(k[0]), k[1]) not in FREE}
place = {k: [m[1] for m in re.finditer(r'^def ([\w.]+)', text_of[k[0]], re.M)].index(k[1]) for k in took}
took_list = sorted(took, key=lambda k: (ORDER.index(short(k[0])), place[k]))
target = lambda k: OUT_DECODE if k[0] == DECODE else OUT
name = lambda k: short(k[0]) + '_' + k[1]


def make(out, title):
    used = {}

    def alias(p):
        p = ANSWER if p == MAY else p
        words = relpath(p, BASE)[:-5].replace('/', '_').split('_')
        return used.setdefault(p, 'In' + ''.join(w.capitalize() for w in words if w not in ('proofs', '..')))

    def put(k):
        return name(k) if target(k) == out else alias(OUT) + '.' + name(k)

    parts = []
    for k in took_list:
        if target(k) != out:
            continue
        f = k[0]

        def dotted(m):
            a, n = m[1], m[2]
            if a in imports[f]:
                p = imports[f][a]
                return put((p, n)) if (p, n) in took else alias(p) + '.' + n
            full = a + '.' + n
            return put((f, full)) if (f, full) in took else alias(f) + '.' + full if full in ctors[f] or (f, full) in defs else m[0]

        def plain(m):
            n = m[1]
            return put((f, n)) + m[2] if (f, n) in took else alias(f) + '.' + n + m[2] if (f, n) in defs or n in ctors[f] else m[0]

        t = defs[k].rstrip() + '\n'
        t = re.sub(r'(?<![\w.])([A-Za-z]\w*)\.((?:\w+\.)*\w+)', dotted, t)
        t = re.sub(r'(?<![\w.])([A-Za-z]\w*)([({])', plain, t)
        t = re.sub(r'(?<=: )([A-Z]\w*)(?=[,})\s])', lambda m: alias(f) + '.' + m[1] if m[1] in ctors[f] else m[1], t)
        parts.append('def ' + name(k) + t)
    lines = []
    for p, a in sorted(used.items()):
        r = relpath(p, dirname(out))
        lines.append('import %s as %s\n' % (r if r.startswith('.') else './' + r, a))
    open(out, 'w').write(title + '\nimport Base\n' + ''.join(lines) + '\n' + '\n'.join(parts))
    print(out, len(parts))


make(OUT, '''# A turn that reads the answer of the host
# ========================================
#
# As the lemmas of ./operand.bend, ./step.bend, ./given.bend, ./does.bend, ./tests.bend, ./values.bend and ./changes.bend, for a turn that may
# read the words 4 and 5 of control (./may_answer.bend). Made from these files by handover/tools/answers.py: run it again when one of them changes.
''')
make(OUT_DECODE, '''# The code of an instruction that reads the answer of the host
# ============================================================
#
# As ./decode.bend, for ../../Machine/proofs/answers.bend. Made from it by handover/tools/answers.py: run it again when it changes.
''')
