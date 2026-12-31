param([string]$Name,[string]$Command,[string]$Mode='Light',[int]$Tail=40)
Set-Location REPOS\bb-merge\3a-lanes
& .cache\merge\wait.ps1 -Name $Name -Command $Command -Mode $Mode *> ".cache\merge\last-$Name.txt"
$c=$LASTEXITCODE
if ($c -in 90,91) { Get-Content ".cache\merge\last-$Name.txt" -Tail 2; "exit $c"; exit $c }
Get-Content "REPOS\bend-bootstrap\.cache\merge\$Name.log" | Select-String -NotMatch '^(CHECK|\$ sh)' | Select-Object -Last $Tail
"exit $c"
