# all.sh FILE.bend [width] [lines]: our solver judges every def of the file
cd "$(git rev-parse --show-toplevel)"; S=.cache/work
D=$(grep -o '^def [A-Za-z0-9_.]*' $1 | cut -c5-); bash handover/worker/part.sh $1 $D; grep -v '^found\|limit of its own\|ask:' $S/o_part_$(basename $1 .bend) | cut -c1-${2:-260} | head -${3:-12}
