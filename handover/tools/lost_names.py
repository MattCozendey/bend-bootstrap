# lost_names.py [ROOT]: each Alias.name of a .bend file under src that the imported file does not have (def, law, type or constructor).
# A merge of two branches can lose a name without a conflict; the front end then says only "an application past its head's known type".
import glob, os, re, sys

ROOT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else ".") + "/"
files = glob.glob(ROOT + "src/**/*.bend", recursive=True)
texts = {f: re.sub(r"(?m)#.*$", "", open(f).read()) for f in files}
names = {f: set(re.findall(r"(?m)^(?:def|law|type) ([\w.]+)", s)) | set(re.findall(r"(?m)^  ([\w.]+)\{", s)) for f, s in texts.items()}
for f, s in sorted(texts.items()):
    s = re.sub(r'"[^"\n]*"', '""', s)
    seen = set()
    for path, alias in re.findall(r"(?m)^import (\S+\.bend) as (\w+)", s):
        to = os.path.normpath(os.path.join(os.path.dirname(f), path))
        if to not in names:
            print(f"{f[len(ROOT):]}: no file {path}")
            continue
        for m in re.finditer(r"(?<![\w.])" + alias + r"\.([\w.]*\w)", s):
            if m.group(1) not in names[to] and m.group(1) not in seen:
                seen.add(m.group(1))
                print(f"{f[len(ROOT):]}:{s[:m.start()].count(chr(10)) + 1}: {alias}.{m.group(1)} is not in {to[len(ROOT):]}")
