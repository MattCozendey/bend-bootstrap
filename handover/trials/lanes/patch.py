# patch.py MACHINE_RS LOOK_RS: the host of a copy reads all lanes after each dispatch (look.rs)
import sys
p, q = sys.argv[1:]; s = open(p).read(); a = "        tally.dispatches += 1;\n"
assert s.count(a) == 1 and "fn look" not in s
s = s.replace("1_500_000_000", "60_000_000_000").replace(a, a + '        if std::env::var("CHECK").is_ok() { look(h, tally.dispatches, round.groups as u64, c[0])? }\n')
open(p, "w").write(s + open(q).read())
