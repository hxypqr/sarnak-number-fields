# Compile the precise pinned source closure, then the comparison bridge and its audit.
[CmdletBinding()]
param(
    [string]$Project = (Join-Path $PSScriptRoot '../../lean'),
    [string]$Packages,
    [Parameter(Mandatory)][string]$Source,
    [string]$Lean = 'lean',
    [ValidateRange(1,2)][int]$Workers = 2,
    [ValidateRange(1,128)][int]$Jobs = 2,
    [int]$Through = 0,
    [switch]$VerifyOnly,
    [switch]$Reuse,
    [switch]$ModulesOnly
)
$ErrorActionPreference = 'Stop'
$projectRoot = (Resolve-Path -LiteralPath $Project).Path
$previousRoot = $PSScriptRoot
$sourceRoot = (Resolve-Path -LiteralPath $Source).Path
if (-not $Packages) { $Packages = Join-Path $projectRoot '.lake/packages' }
$packageRoot = (Resolve-Path -LiteralPath $Packages).Path
$leanPath = (Get-Command -Name $Lean -CommandType Application | Select-Object -First 1).Source
$projectLib = Join-Path $projectRoot '.lake/build/lib/lean'
foreach ($name in 'AnalyticKPackage','AnalyticKSource','AnalyticKUnconditional','TowerComparisonConclusion','TowerInternal','TowerKModels','TowerKDetected') {
    if (-not (Test-Path -LiteralPath "$projectLib/SarnakK/$name.olean")) {
        throw "First build SarnakK.$name in $projectRoot."
    }
}
function Get-PinnedGitBlob {
    param([string]$Path)
    $bytes = [System.IO.File]::ReadAllBytes($Path)
    $header = [System.Text.Encoding]::ASCII.GetBytes('blob ' + $bytes.Length + [char]0)
    $all = [byte[]]::new($header.Length + $bytes.Length)
    $header.CopyTo($all,0)
    $bytes.CopyTo($all,$header.Length)
    $sha = [System.Security.Cryptography.SHA1]::Create()
    try {
        return [System.BitConverter]::ToString($sha.ComputeHash($all)).Replace('-','').ToLowerInvariant()
    }
    finally { $sha.Dispose() }
}
$modules = Get-Content -LiteralPath "$PSScriptRoot/sources.json" -Raw | ConvertFrom-Json
if ($Through -gt 0) {
    if (-not $ModulesOnly) { throw 'Use -ModulesOnly for a partial run.' }
    $modules = @($modules | Where-Object { $_.level -le $Through })
}
$files = [ordered]@{
    'LICENSE' = '57bc88a15a0ee8266c259b2667e64608d3f7e292'
    'vendor/flt/LICENSE' = '6f101c9faa913e222f966b68c5ce9890fe50344f'
    'vendor/flt/NOTICE' = '5411679f5f1878e72d1622a88c54b8fbb3f29282'
    'vendor/flt/ATTRIBUTION.md' = 'ac80b9de81c8132d3bccc57f13463b293a340422'
}
$levels = @{}
foreach ($entry in $modules) {
    if ($entry.path -notmatch '^(src/Hecke(General|Skeleton)/[A-Za-z0-9/]+|vendor/flt/FLTReuse/M[a-f0-9]{16})\.lean$') {
        throw "Invalid source path $($entry.path)."
    }
    if ($entry.module -cne ($entry.path -replace '^(src|vendor/flt)/','' -replace '\.lean$','' -replace '/','.')) {
        throw "Path mismatch for $($entry.module)."
    }
    foreach ($dep in $entry.deps) {
        if (-not $levels.ContainsKey($dep) -or $levels[$dep] -ge $entry.level) {
            throw "Unexpected import order for $dep."
        }
    }
    $levels[$entry.module] = $entry.level
    $files[$entry.path] = $entry.blob
}
foreach ($file in $files.Keys) {
    if ((Get-PinnedGitBlob -Path "$sourceRoot/$file") -ne $files[$file]) {
        throw "Git blob mismatch for $file. Check revision and line endings."
    }
}
Write-Output "Verified $($modules.Count) source modules and four license files."
if ($VerifyOnly) { return }
$out = Join-Path $PSScriptRoot '.build'
New-Item -ItemType Directory -Path "$out/log" -Force | Out-Null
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
    $opts = $common + @('-Dbackward.privateInPublic=true','-Dweak.backward.proofsInPublic=true','-DrelaxedAutoImplicit=false')
    $rechecked = @{}
    foreach ($wave in ($modules | Group-Object level | Sort-Object { [int]$_.Name })) {
        $todo = @()
        foreach ($entry in $wave.Group) {
            $olean = "$out/$($entry.module.Replace('.','/')).olean"
            $stamp = "$out/log/$($entry.module).ok"
            $valid = $Reuse -and (Test-Path -LiteralPath $olean) -and (Test-Path -LiteralPath $stamp)
            if ($valid) {
                $valid = (Get-Content -LiteralPath $stamp -Raw).Trim() -ceq "$version $($entry.blob)"
                foreach ($dep in $entry.deps) {
                    if ($rechecked.ContainsKey($dep)) { $valid = $false }
                }
            }
            if (-not $valid) {
                $todo += $entry
                $rechecked[$entry.module] = $true
            }
        }
        if (-not $todo.Count) { continue }
        Write-Output "Compiling $($todo.Count) modules at import level $($wave.Name)."
        $failed = @($todo | ForEach-Object -Parallel {
            $ErrorActionPreference = 'Stop'
            $entry = $_
            $options = $using:opts
            $bin = $using:leanPath
            $root = $using:sourceRoot
            $output = $using:out
            $label = $entry.module
            if ($label -eq 'FLTReuse.M9685560aae711685') {
                # Lean 4.35.0 needs more type-class search steps for the finite-place measure.
                $options = $options + @('-DsynthInstance.maxHeartbeats=800000','-DmaxHeartbeats=3200000')
            }
            $source = "$root/$($entry.path)"
            $dir = if ($entry.path.StartsWith('src/')) { "$root/src" } else { "$root/vendor/flt" }
            if ($label -in @('FLTReuse.Mbbd20d45a2a367d5','FLTReuse.M30522dff17530fac','FLTReuse.M5f45d95373ba8300')) {
                # Mathlib moved QuasiMeasurePreserving and the deprecated alias no longer
                # resolves projection syntax. Keep the verified upstream file untouched.
                $original = [System.IO.File]::ReadAllText($source)
                $old = 'exact h1.mono_left Measure.restrict_le_self.absolutelyContinuous'
                $new = 'exact _root_.MeasureTheory.QuasiMeasurePreserving.mono_left h1 Measure.restrict_le_self.absolutelyContinuous'
                if ($original.Split($old, [System.StringSplitOptions]::None).Length -ne 2) {
                    throw "Expected one application of mono_left in $label."
                }
                $notice = '/- Modified locally for Mathlib 4.35.0 by spelling out MeasureTheory.QuasiMeasurePreserving.mono_left. -/'
                $dir = "$output/compat"
                $source = "$dir/$($label.Replace('.','/')).lean"
                New-Item -ItemType Directory -Path "$dir/FLTReuse" -Force | Out-Null
                [System.IO.File]::WriteAllText($source, ($notice + [char]10 + $original.Replace($old,$new)), [System.Text.UTF8Encoding]::new($false))
            }
            $olean = "$output/$($label.Replace('.','/')).olean"
            New-Item -ItemType Directory -Path (Split-Path $olean) -Force | Out-Null
            $log = "$output/log/$label.log"
            $stamp = "$output/log/$label.ok"
            Set-Content -LiteralPath $stamp -Value 'pending'
            & $bin @options -R $dir -o $olean $source *> $log
            if ($LASTEXITCODE -ne 0) {
                Write-Output $label
            } else {
                Set-Content -LiteralPath $stamp -Value "$using:version $($entry.blob)"
            }
        } -ThrottleLimit $Workers)
        if ($failed.Count) {
            foreach ($label in $failed) {
                Get-Content -LiteralPath "$out/log/$label.log" -Tail 12
            }
            throw "Rejected modules at level $($wave.Name) ($failed)."
        }
    }
    if ($ModulesOnly) { Write-Output 'Completed the selected source modules.'; return }
    & $leanPath @common -R $previousRoot -o "$out/AllFields.olean" "$previousRoot/AllFields.lean"
    if ($LASTEXITCODE -ne 0) { throw 'The AllFields proof failed.' }
    & $leanPath @common -o "$out/NonNorm.olean" NonNorm.lean
    if ($LASTEXITCODE -ne 0) { throw 'The NonNorm proof failed.' }
    & $leanPath @common -o "$out/Arithmetic.olean" Arithmetic.lean
    if ($LASTEXITCODE -ne 0) { throw 'The Arithmetic proof failed.' }
    & $leanPath @common -o "$out/Detected.olean" Detected.lean
    if ($LASTEXITCODE -ne 0) { throw 'The Detected proof failed.' }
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
