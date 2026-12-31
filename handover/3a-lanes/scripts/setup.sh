set -u
repo=REPOS/bend-bootstrap
old=$(cat ../3a-runtime/.cache/merge/path)
run=$(mktemp -d /var/tmp/bbmerge-3lanes-XXXXXXXX)
git --git-dir="$repo/.git" archive merge/3a-lanes -- src tools bin frozen lakefile.lean lean-toolchain lake-manifest.json package.json tsconfig.json bun.lock | tar -x -C "$run"
ln -s "$(readlink -f "$old/bend")" "$run/bend"
ln -s "$(readlink -f "$old/node_modules")" "$run/node_modules"
mkdir -p "$run/.cache/merge"
echo "$run" > .cache/merge/path
echo "$run"
cd "$run"
export CHK_TIMEOUT=300
bad=0
bun run preflight src/Compiler/Select/forks.bend src/Targets/shared/lanes.bend src/Targets/Spirv/Machine/{impl,peers}.bend || bad=1
bash tools/bend-synth/chk.sh src/Compiler/Select/forks.bend || bad=1
bash tools/bend-synth/chk.sh src/Targets/shared/lanes.bend || bad=1
bash tools/bend-synth/chk.sh src/Targets/Spirv/Machine/impl.bend '^(Machine|Lane|Turn)' || bad=1
bash tools/bend-synth/chk.sh src/Targets/Spirv/Machine/peers.bend || bad=1
bash tools/bend-synth/chk.sh src/Targets/Spirv/Machine/proofs/lanes.bend || bad=1
bash tools/bend-synth/chk.sh src/Targets/Spirv/Machine/proofs/dispatch.bend || bad=1
exit $bad
