export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
C=REPOS/bend-bootstrap/.cache/merge/size-cap.ts
cd /var/tmp/bbmerge-size-part; TOP=400 bun $C src/zz_comment.bend src/zz_blank.bend src/zz_code.bend src/zz_spaced.bend 2>&1 | cut -c1-220
cd /var/tmp/bbmerge-size-ml; for r in src/front.bend src/Targets/Spirv/Link/proofs/grow.bend; do printf 'import Base\nimport ./%s as Zz\n\nlaw zz_open:\n  {True{} == True{} : Bool}\n' "${r#src/}" > src/zz_open.bend; TOP=500 bun $C src/zz_open.bend $r 2>&1 | cut -c1-220; done; rm src/zz_open.bend
