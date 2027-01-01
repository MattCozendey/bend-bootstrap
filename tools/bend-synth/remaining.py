#!/usr/bin/env python3
# Integration scan of the Bend proof tree. Usage: remaining.py [ROOT_FILE] (default src/main.bend)
# Writes REMAINING.txt, CRITICAL.txt, LAWS.txt and WIRING.txt to $OUT (default .cache/remaining); see remaining.sh.
import os, re, sys, subprocess, collections
REPO = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
os.chdir(REPO)
S = os.environ.get("OUT", ".cache/remaining")
os.makedirs(S, exist_ok=True)
root = os.path.normpath(sys.argv[1] if len(sys.argv) > 1 else "src/main.bend")

IMP = re.compile(r'^import\s+(\S+)\s+as\s+(\w+)')
DECL = re.compile(r'^(?:@unsafe\s+)?(def|law|type)\s+([A-Za-z_][\w.]*)')

files = {}
for d, _, fs in os.walk("src"):
    for f in fs:
        if f.endswith(".bend"):
            p = os.path.normpath(os.path.join(d, f))
            files[p] = open(p).read().split("\n")

imports, alias, decls, todos = {}, {}, {}, {}
for p, lines in files.items():
    imports[p], alias[p], decls[p], todos[p] = [], {}, [], []
    cur = None
    for i, l in enumerate(lines, 1):
        m = IMP.match(l)
        if m:
            t = os.path.normpath(os.path.join(os.path.dirname(p), m.group(1)))
            imports[p].append(t); alias[p][m.group(2)] = t
            continue
        m = DECL.match(l)
        if m:
            kind, nm = m.groups()
            a = nm.split(".")[0]
            if "." in nm and a in alias[p]:
                key = (alias[p][a], nm[len(a) + 1:])
            else:
                key = (p, nm)
            cur = (kind, key, i)
            decls[p].append(cur)
        if "?TODO" in l and not l.lstrip().startswith("#") and cur:
            todos[p].append((cur, i))

# reachability
reach, stack = set(), [root]
while stack:
    f = stack.pop()
    if f in reach or f not in files: continue
    reach.add(f); stack += imports[f]
def closure(f):
    seen, st = set(), [f]
    while st:
        g = st.pop()
        if g in seen or g not in files: continue
        seen.add(g); st += imports[g]
    return seen
clo = {f: closure(f) for f in files}

# cycles (DFS)
cycles, color = [], {}
def dfs(f, path):
    color[f] = 1; path.append(f)
    for g in imports.get(f, []):
        if g not in files: continue
        if color.get(g) == 1: cycles.append(path[path.index(g):] + [g])
        elif not color.get(g): dfs(g, path)
    path.pop(); color[f] = 2
sys.setrecursionlimit(10000)
for f in sorted(files):
    if not color.get(f): dfs(f, [])

# laws / fills
laws, fills = {}, collections.defaultdict(list)
for p in files:
    for kind, key, i in decls[p]:
        if kind == "law": laws[key] = (p, i)
        elif kind == "def": fills[key].append((p, i))
double = {k: v for k, v in fills.items() if k in laws and len(v) > 1}
dupdef = {k: v for k, v in fills.items() if k not in laws and len(v) > 1}

# law uses outside the fill's import closure
uses_bad = []
for p in files:
    text = "\n".join(re.sub(r'#.*', '', l) for l in files[p])
    for a, t in alias[p].items():
        for nm in set(re.findall(r'(?<![\w.])' + re.escape(a) + r'\.([A-Za-z_][\w.]*)', text)):
            for cand in [nm] + [nm.rsplit(".", k)[0] for k in range(1, nm.count(".") + 1)]:
                key = (t, cand)
                if key in laws:
                    fl = fills.get(key, [])
                    if fl and not any(ff in clo[p] for ff, _ in fl):
                        uses_bad.append((p, key, [ff for ff, _ in fl]))
                    break

def owner(p):
    try:
        out = subprocess.run(["git", "log", "-1", "--format=%h %s", "--", p], capture_output=True, text=True).stdout.strip()
        return out or "untracked"
    except Exception:
        return "?"

# REMAINING.txt
out = ["# holes across the tree reachable from " + root + " (re-run: " + S + "/remaining.sh)", ""]
tot_t = tot_l = 0
def holes(fs):
    global tot_t, tot_l
    res = []
    for p in sorted(fs):
        hs = []
        seen = set()
        for (kind, key, di), li in todos[p]:
            if (key, di) in seen: continue
            seen.add((key, di)); hs.append("  ?TODO  %s  %s:%d" % (key[1], p, li)); tot_t += 1
        for kind, key, i in decls[p]:
            if kind == "law" and key not in fills:
                hs.append("  LAW    %s  %s:%d" % (key[1], p, i)); tot_l += 1
        if hs: res += ["== " + p + "   [last commit: " + owner(p) + "]"] + hs + [""]
    return res
out += holes(reach)
rt, rl = tot_t, tot_l
out += ["", "# ---- files NOT reachable from " + root + " (will be reachable once wired) ----", ""]
tot_t = tot_l = 0
unreach = [f for f in files if f not in reach]
out += holes(unreach)
out.insert(1, "# reachable: %d ?TODO defs, %d unfilled laws; unreachable: %d ?TODO defs, %d unfilled laws" % (rt, rl, tot_t, tot_l))
open(S + "/REMAINING.txt", "w").write("\n".join(out) + "\n")

# WIRING.txt
w = ["# wiring report for " + root, "", "## files NOT reachable (%d)" % len(unreach)]
w += ["  " + f for f in sorted(unreach)]
w += ["", "## import cycles (%d)" % len(cycles)] + ["  " + " -> ".join(c) for c in cycles]
w += ["", "## laws whose fill lives outside reachable tree"]
for k, v in sorted(fills.items()):
    if k in laws and laws[k][0] in reach and not any(ff in reach for ff, _ in v):
        w.append("  %s (%s) filled in %s" % (k[1], k[0], [ff for ff, _ in v]))
w += ["", "## law used in a file that does not import its fill (%d)" % len(uses_bad)]
w += ["  %s uses %s::%s ; fill in %s" % (p, k[0], k[1], fl) for p, k, fl in sorted(uses_bad)]
w += ["", "## laws filled twice (%d)" % len(double)]
w += ["  %s::%s  %s" % (k[0], k[1], v) for k, v in sorted(double.items())]
w += ["", "## defs declared twice under one canonical name (%d)" % len(dupdef)]
w += ["  %s::%s  %s" % (k[0], k[1], v) for k, v in sorted(dupdef.items())]
open(S + "/WIRING.txt", "w").write("\n".join(w) + "\n")
print("\n".join(out[:2]))
print("unreachable files:", len(unreach), " cycles:", len(cycles), " bad law uses:", len(uses_bad), " double fills:", len(double), " dup defs:", len(dupdef))
print("see", S + "/REMAINING.txt and", S + "/WIRING.txt")

# ---- def-level dependency: which holes the top theorems really depend on ----
TOK = re.compile(r'[A-Za-z_][\w.]*')
body = {}   # key -> set of keys referenced
for p, lines in files.items():
    ds = decls[p]
    for j, (kind, key, i) in enumerate(ds):
        end = ds[j + 1][2] - 1 if j + 1 < len(ds) else len(lines)
        txt = "\n".join(re.sub(r'#.*', '', l) for l in lines[i - 1:end])
        refs = set()
        for t in set(TOK.findall(txt)):
            a = t.split(".")[0]
            parts = t.split(".")
            if a in alias[p] and len(parts) > 1:
                tgt, parts = alias[p][a], parts[1:]
            else:
                tgt = p
            for n in range(len(parts), 0, -1):
                k = (tgt, ".".join(parts[:n]))
                if k in body or any(k == kk for _, kk, _ in decls.get(tgt, [])):
                    refs.add(k); break
        body.setdefault(key, set()).update(refs)
for k, v in fills.items():          # a law depends on its fill(s)
    if k in laws:
        body.setdefault(k, set()).update(set())
fillkey = {}
for p in files:
    for kind, key, i in decls[p]:
        pass
todo_keys = {}
for p in files:
    for (kind, key, di), li in todos[p]:
        todo_keys[key] = "%s:%d" % (p, li)
roots = [key for kind, key, i in decls.get(os.path.normpath("src/Compiler/Wasm/proof.bend"), []) if kind == "def"]
dep, st = set(), list(roots)
while st:
    k = st.pop()
    if k in dep: continue
    dep.add(k)
    st += list(body.get(k, ()))
crit = sorted((v, k[1]) for k, v in todo_keys.items() if k in dep)
critlaw = sorted("%s:%d  %s" % (laws[k][0], laws[k][1], k[1]) for k in dep if k in laws and k not in fills)
dead = sorted((v, k[1]) for k, v in todo_keys.items() if k not in dep)
o = ["# holes that src/Compiler/Wasm/proof.bend's theorems depend on (def-level call graph, conservative)",
     "# %d ?TODO on the critical path, %d unfilled laws on it, %d ?TODO NOT on it (dead / superseded / not yet wired)" % (len(crit), len(critlaw), len(dead)), ""]
o += ["  CRIT ?TODO  %s  %s" % (n, loc) for loc, n in crit]
o += ["  CRIT LAW    " + l for l in critlaw]
o += ["", "# not on the critical path:"] + ["  off  ?TODO  %s  %s" % (n, loc) for loc, n in dead]
open(S + "/CRITICAL.txt", "w").write("\n".join(o) + "\n")
print(o[1]); print("see", S + "/CRITICAL.txt")

# ---- law table: fill, live/any users, fill in user's closure ----
users = collections.defaultdict(set)
for k, refs in body.items():
    for r in refs:
        if r in laws and r != k:
            # user file = the file whose decl k sits in
            pass
declfile = {}
for p in files:
    for kind, key, i in decls[p]:
        declfile.setdefault(key, p)
for p in files:
    for kind, key, i in decls[p]:
        for r in body.get(key, ()):
            if r in laws and r != key and not any(p == ff for ff, _ in fills.get(r, [])):
                users[r].add(p)
lt = ["# laws: file:line  name  | fill | users (files referencing it, comments stripped) ; '!' = user does not import the fill", ""]
for k in sorted(laws, key=lambda k: laws[k]):
    fl = [ff for ff, _ in fills.get(k, [])]
    us = sorted(users.get(k, ()))
    mark = ["%s%s" % ("!" if fl and not any(f in clo[u] for f in fl) else "", u.replace("src/Compiler/", "")) for u in us]
    lt.append("%s:%d  %s | fill: %s | users: %s" % (laws[k][0].replace("src/Compiler/", ""), laws[k][1], k[1],
              ",".join(f.replace("src/Compiler/", "") for f in fl) or "NONE", " ".join(mark)))
open(S + "/LAWS.txt", "w").write("\n".join(lt) + "\n")
print("see", S + "/LAWS.txt")
