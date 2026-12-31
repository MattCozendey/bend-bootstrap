# makes a clean copy of merge/5-gates with the files that are not committed yet, and goes into it
repo=REPOS/bend-bootstrap; tree=REPOS/bb-merge/5-gates
run=$(mktemp -d /var/tmp/sup-5-XXXXXX); cd "$run"
git --git-dir="$repo/.git" archive merge/5-gates -- src tools bin frozen package.json tsconfig.json bun.lock | tar -x
for d in src/Targets/shared/tests src/Targets/Spirv/tests src/Targets/Pair; do [ -d "$tree/$d" ] && mkdir -p "$d" && cp -r "$tree/$d/." "$d/"; done
mkdir -p bend/bench/runtime; ln -s "$repo/bend/bend2" bend/bend2; cp -r "$repo/bend/bench/runtime/tree-bitonic" bend/bench/runtime/; ln -s "$repo/node_modules" node_modules; mkdir -p .cache
