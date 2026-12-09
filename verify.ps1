# SPDX-License-Identifier: MIT
[CmdletBinding()]
param([string] $LeanBootstrap, [string] $PythonExecutable, [switch] $SkipEnumeration)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
if ($PSVersionTable.PSVersion.Major -lt 7 -or !$IsWindows) {
    throw 'PowerShell 7 or later on Windows is required.'
}

$clock = [Diagnostics.Stopwatch]::StartNew()
$argsToBuild = @{ Clean = $true; Modules = @('Audit') }
if ($LeanBootstrap) { $argsToBuild.LeanBootstrap = $LeanBootstrap }
$log = @(& (Join-Path $PSScriptRoot 'dev.ps1') @argsToBuild |
    ForEach-Object { $_ -split '\r?\n' })
foreach ($line in $log) { $line }
if (!($log -match 'Lean \(version 4\.14\.0') -or
    !($log -match '^OK Audit, peak \d+ MiB$')) {
    throw 'Did not find the expected toolchain and clean audit completion.'
}
$audits = @($log | Where-Object { $_ -match "depends on axioms:|does not depend on any axioms" })
$allowed = @('propext','Classical.choice','Quot.sound')
foreach ($line in $audits) {
    if ($line -match 'depends on axioms:\s*\[([^\]]*)\]') {
        $names = @($Matches[1] -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ })
        foreach ($name in $names) {
            if ($name -cnotin $allowed) { throw "Unexpected axiom: $name" }
        }
    }
}
foreach ($name in @('Uniform.graph_holroydTalbot','Uniform.DepthEightFinish.depth_eight_star_bound',
    'Uniform.LongBound.long_star_bound','Uniform.minimumRank_exact')) {
    if (!($audits -match ("^'" + [regex]::Escape($name) + "' "))) {
        throw "Expected proof audit is missing: $name"
    }
}
if (!$SkipEnumeration) {
    if ($PythonExecutable) {
        $python = (Resolve-Path -LiteralPath $PythonExecutable).Path
    } else {
        $exe = Get-Command python -All -CommandType Application -ErrorAction SilentlyContinue |
            Where-Object { $_.Source -notmatch '[\/](?:PyManager|WindowsApps)[\/]' } |
            Select-Object -First 1
        if (!$exe) { throw 'Pass -PythonExecutable with the path to an installed Python interpreter.' }
        $python = $exe.Source
    }
    & $python -B -I (Join-Path $PSScriptRoot 'verify-small.py')
    if ($LASTEXITCODE -ne 0) { throw 'Independent graph checks failed.' }
}
$clock.Stop()
$modules = @($log | Where-Object { $_ -match '^OK [\w.]+, peak \d+ MiB$' })
$peak = $modules | ForEach-Object { if ($_ -match 'peak (\d+) MiB') { [int]$Matches[1] } } |
    Measure-Object -Maximum
"PASS: $($modules.Count) clean modules, $($audits.Count) axiom reports, " +
    "peak $($peak.Maximum) MiB, $([Math]::Round($clock.Elapsed.TotalSeconds,1)) seconds."
