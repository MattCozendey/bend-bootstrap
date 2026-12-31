# HERE: this folder. TREES: a folder with checkouts of the source named new, old, 3c, ml, part (each with bend/ filled). REPOS: the folder that holds the repos.
HERE=${HERE:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}; TREES=${TREES:-/tmp/size-trees}
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
C=$HERE/size-cap.ts
cd $TREES/part; TOP=400 bun $C src/zz_comment.bend src/zz_blank.bend src/zz_code.bend src/zz_spaced.bend 2>&1 | cut -c1-220
cd $TREES/ml; for r in src/front.bend src/Targets/Spirv/Link/proofs/grow.bend; do printf 'import Base\nimport ./%s as Zz\n\nlaw zz_open:\n  {True{} == True{} : Bool}\n' "${r#src/}" > src/zz_open.bend; TOP=500 bun $C src/zz_open.bend $r 2>&1 | cut -c1-220; done; rm src/zz_open.bend
