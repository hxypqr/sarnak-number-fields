# Build and audit this optional extension against previously compiled project modules.
[CmdletBinding()]
param(
    [string]$Project = (Join-Path $PSScriptRoot '../../lean'),
    [string]$Packages,
    [string]$Lean = 'lean',
    [ValidateRange(1,128)][int]$Jobs = 2
)
$ErrorActionPreference = 'Stop'
$projectRoot = (Resolve-Path -LiteralPath $Project).Path
if (-not $Packages) { $Packages = Join-Path $projectRoot '.lake/packages' }
$packageRoot = (Resolve-Path -LiteralPath $Packages).Path
$leanPath = (Get-Command -Name $Lean -CommandType Application | Select-Object -First 1).Source
$projectLib = Join-Path $projectRoot '.lake/build/lib/lean'
foreach ($name in 'AnalyticKPackage','TowerComparisonConclusion') {
    if (-not (Test-Path -LiteralPath "$projectLib/SarnakK/$name.olean")) {
        throw "First build SarnakK.$name in $projectRoot."
    }
}
$vendor = Join-Path $PSScriptRoot 'vendor/flt'
$digests = [ordered]@{
    'LICENSE' = '746BC52848EABF8765635FE532E0680756A10B18E7B3FB26E7433AB4EDF34034'
    'NOTICE' = '42B1821F19A6AAA25E6811D22AB8F2FDC6433D4A37BC810B1CFAFA5B6DD6B0B6'
    'ATTRIBUTION.md' = '698FB76C8D80B2ED78EBD48B271F2EE5815B3654FB8EC5C699B21B16CE0D9698'
    'FLTReuse/M1868db956c866c8d.lean' = 'A53F25971F8C957A7A55FAB6D28F01CEDCEADF11540F58A7A6061D176DF67E48'
    'FLTReuse/M84a19a4b46484342.lean' = 'F1B024712900103FBBF68FF2A13CD4C564A6561D4349B969036B3C5F91263FFF'
    'FLTReuse/Mb863247be1ef9c3e.lean' = 'F58A22D201819DA918476C0EE0D16AE8B6CDA615AE45037B925D59CDDD082A52'
}
foreach ($file in $digests.Keys) {
    if ((Get-FileHash -LiteralPath "$vendor/$file" -Algorithm SHA256).Hash -ne $digests[$file]) {
        throw "Digest mismatch for $file. The vendored input must match the pinned bytes."
    }
}
$out = Join-Path $PSScriptRoot '.build'
New-Item -ItemType Directory -Path "$out/FLTReuse" -Force | Out-Null
$oldLeanPath = $env:LEAN_PATH
$oldThreadCount = $env:LEAN_NUM_THREADS
$oldPath = $env:PATH
$deps = Get-ChildItem -LiteralPath $packageRoot -Directory | ForEach-Object {
    $lib = Join-Path $_.FullName '.lake/build/lib/lean'
    if (Test-Path -LiteralPath $lib) { $lib }
}
Push-Location -LiteralPath $PSScriptRoot
try {
    $sep = [System.IO.Path]::PathSeparator
    $env:PATH = (Split-Path $leanPath) + $sep + $oldPath
    $env:LEAN_NUM_THREADS = "$Jobs"
    $env:LEAN_PATH = (@($out,$projectLib) + @($deps)) -join $sep
    $version = & $leanPath --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.35\.0[ ,]') {
        throw "Expected Lean 4.35.0. Found $version"
    }
    Write-Output $version
    $common = @("-j$Jobs",'-DautoImplicit=false')
    $vendorOptions = @('-Dbackward.privateInPublic=true','-Dweak.backward.proofsInPublic=true')
    foreach ($module in 'M1868db956c866c8d','M84a19a4b46484342','Mb863247be1ef9c3e') {
        Write-Output "Checking FLTReuse.$module"
        & $leanPath @common @vendorOptions -R $vendor -o "$out/FLTReuse/$module.olean" "$vendor/FLTReuse/$module.lean" *> "$out/$module.log"
        if ($LASTEXITCODE -ne 0) {
            Get-Content -LiteralPath "$out/$module.log" -Tail 35
            throw "Lean rejected FLTReuse.$module. Inspect .build/$module.log."
        }
    }
    Write-Output 'Checking AllFields'
    & $leanPath @common -o "$out/AllFields.olean" AllFields.lean
    if ($LASTEXITCODE -ne 0) { throw 'The AllFields proof failed.' }
    & $leanPath @common Audit.lean *> "$out/Audit.log"
    $status = $LASTEXITCODE
    $audit = Get-Content -LiteralPath "$out/Audit.log" -Raw
    Write-Output $audit
    if ($status -ne 0) { throw 'The audit failed to compile.' }
    $targets = [regex]::Matches((Get-Content -LiteralPath 'Audit.lean' -Raw),'(?m)^#print axioms (\S+)')
    if ($targets.Count -eq 0) { throw 'Missing audit targets.' }
    $allowed = @('propext','Classical.choice','Quot.sound')
    foreach ($target in $targets) {
        $name = $target.Groups[1].Value
        $match = [regex]::Match($audit,"'" + [regex]::Escape($name) + "' depends on axioms:\s*\[([^\]]*)\]")
        if (-not $match.Success) { throw "No axiom report for $name." }
        foreach ($dep in ($match.Groups[1].Value -split ',')) {
            if ($dep.Trim() -cnotin $allowed) { throw "Unexpected axiom for $name ($dep)." }
        }
    }
    Write-Output "Audited $($targets.Count) declarations."
}
finally {
    $env:LEAN_PATH = $oldLeanPath
    $env:LEAN_NUM_THREADS = $oldThreadCount
    $env:PATH = $oldPath
    Pop-Location
}
