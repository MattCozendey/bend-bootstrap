// a snapshot of a session before its first turn, and of one restored twice, go on as a new session does
import { readFileSync } from "node:fs";
import { getSession, getSnapshot, getTurn } from "/home/user/bend-bootstrap/src/Session/host.ts";
const [modulePath = "", bookPath = ""] = process.argv.slice(2);
const module = new WebAssembly.Module(readFileSync(modulePath));
const cmds = [Buffer.concat([Buffer.from("B"), readFileSync(bookPath)]), Buffer.from("C"), Buffer.from("S")];
const text = (s: ReturnType<typeof getSession>) => cmds.map((c) => Buffer.from(getTurn(s, c)).toString("latin1")).join("|");
const plain = text(getSession(module));
const first = getSnapshot(getSession(module));
const again = getSnapshot(getSession(module, getSnapshot(getSession(module, first))));
console.log("first snapshot", first.length, "bytes; again", again.length, "; same replies:", text(getSession(module, first)) === plain, text(getSession(module, again)) === plain);
