. "$PSScriptRoot/copy.ps1"; Set-Location "$S/win"; $env:SPVHOST="$W/src/Targets/Spirv/Model/host/target/release/spvhost.exe"; $env:SPV_DEVICE='Intel'
$f="$S/win/src/Targets/Pair/Model/raw.ts"; $good=[IO.File]::ReadAllText($f)
$ms=@(@('a value goes over wrong','hold(host, bytes);','hold(host, new Uint8Array(bytes.length));'),
 @('a replay sends old requests again','const old = [...asked];','const old: Asked[] = [];'),
 @('a freed handle stays','(held.delete(handle) ? [] : undefined)','(held.has(handle) ? [] : undefined)'),
 @('a lost helper counts as done','if (end.kind !== "reply") stop(found);','if (end.kind === "lost") return getStop(host, { kind: "halt", bytes: new Uint8Array(8) }); if (end.kind !== "reply") stop(found);'))
foreach ($m in $ms) { if (!$good.Contains($m[1])) { "no place for: $($m[0])"; continue }
  [IO.File]::WriteAllText($f,$good.Replace($m[1],$m[2])); "== $($m[0])"
  bun src/Targets/Pair/tests/raw.ts 2>&1 | Select-String 'failures'; bun src/Targets/Pair/tests/gate.ts "$S/win/.cache/pair-Intel" 7 2>&1 | Select-String 'failures|^FAIL|wrong' | Select-Object -First 5 }
[IO.File]::WriteAllText($f,$good); exit 0
