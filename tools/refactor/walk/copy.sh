R=/mnt/c/Users/mathe/source/repos/bend-bootstrap; D=/tmp/walk_wasm; mkdir -p $D; cd $R
tar -cf - --exclude='*.lean' --exclude=zz_walk src tools package.json tsconfig.json AGENTS.md 2>/dev/null | tar -xf - -C $D
for l in bend node_modules bin; do [ -e $R/$l ] && ln -sfn $R/$l $D/$l; done
cd $D; git init -q . 2>/dev/null; git config core.autocrlf false; git config user.email x@x; git config user.name x; printf 'bend\nnode_modules\nbin\n' > .git/info/exclude; git add -A >/dev/null 2>&1; git commit -qm base; git log --oneline | head -1; ls; which python3; du -sh src
(CHK_TIMEOUT=80 tools/bend-synth/chk.sh src/Targets/shared/walk.bend 2>&1 | tail -2)
