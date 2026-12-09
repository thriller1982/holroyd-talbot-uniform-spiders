# SPDX-License-Identifier: MIT
[CmdletBinding()]
param([ValidateSet('en','zh','manuscript')] [string[]]$Language = @('en','zh'))

$ErrorActionPreference = 'Stop'
$engine = (Get-Command xelatex.exe).Source
$install = Split-Path (Split-Path (Split-Path (Split-Path $engine)))
$run = Join-Path $PSScriptRoot ('.build-' + [Guid]::NewGuid().ToString('N'))
$config = Join-Path $run 'config'
$data = Join-Path $run 'data'
$scratch = Join-Path $run 'temp'
$null = New-Item -ItemType Directory -Path $run, $config, $data, $scratch
$startup = Join-Path $run 'miktexstartup.ini'
@"
[Auto]
Config=Portable
[Paths]
UserConfig=$config
UserData=$data
UserInstall=$install
[Core]
NoRegistry=true
"@ | Set-Content -LiteralPath $startup -Encoding utf8NoBOM
$fontDir = Join-Path $config 'fontconfig/config'
$null = New-Item -ItemType Directory -Force -Path $fontDir
$fontCache = [Security.SecurityElement]::Escape((Join-Path $data 'font-cache'))
$windowsFonts = [Security.SecurityElement]::Escape((Join-Path $env:WINDIR 'Fonts'))
$texFonts = [Security.SecurityElement]::Escape((Join-Path $install 'fonts/opentype'))
@"
<?xml version="1.0"?>
<!DOCTYPE fontconfig SYSTEM "urn:fontconfig:fonts.dtd">
<fontconfig>
  <dir>$windowsFonts</dir>
  <dir>$texFonts</dir>
  <cachedir>$fontCache</cachedir>
</fontconfig>
"@ | Set-Content -LiteralPath (Join-Path $fontDir 'fonts.conf') -Encoding utf8NoBOM

$settings = @{
    MIKTEX_USERCONFIG = $config
    MIKTEX_USERDATA = $data
    MIKTEX_USERINSTALL = $install
    MIKTEX_USERSTARTUPFILE = $startup
    MIKTEX_COMMONSTARTUPFILE = $startup
    MIKTEX_CORE_NOREGISTRY = 'true'
    FONTCONFIG_PATH = $fontDir
    FONTCONFIG_FILE = (Join-Path $fontDir 'fonts.conf')
    TEMP = $scratch
    TMP = $scratch
    OMP_NUM_THREADS = '1'
}
$previous = @{}
foreach ($key in $settings.Keys) {
    $previous[$key] = [Environment]::GetEnvironmentVariable($key, 'Process')
    [Environment]::SetEnvironmentVariable($key, $settings[$key], 'Process')
}

Push-Location -LiteralPath $run
try {
    foreach ($lang in $Language) {
        $base = if ($lang -eq 'manuscript') { 'manuscript' } else { "paper-$lang" }
        Copy-Item -LiteralPath (Join-Path $PSScriptRoot "$base.tex") -Destination .
        for ($pass = 1; $pass -le 2; $pass++) {
            & $engine --disable-installer --disable-write18 --halt-on-error --interaction=nonstopmode "$base.tex" *> "$base-pass-$pass.txt"
            if ($LASTEXITCODE -ne 0) { throw "$base pass $pass failed in $(Split-Path -Leaf $run)." }
        }
        $layoutWarnings = Select-String -LiteralPath "$base.log" -Pattern 'Overfull|Missing character|LaTeX (Font )?Warning:'
        if ($layoutWarnings | Where-Object { $_.Line -notmatch 'LaTeX Warning: You have requested release' }) {
            throw "$base has typography or reference warnings in $(Split-Path -Leaf $run)."
        }
        foreach ($command in @('pdfinfo', 'pdffonts')) {
            & $command "$base.pdf" > "$base-$command.txt"
            if ($LASTEXITCODE -ne 0) { throw "$command failed for $base." }
        }
        & pdftotext -layout -enc UTF-8 "$base.pdf" "$base-text.txt"
        if ($LASTEXITCODE -ne 0) { throw "pdftotext failed for $base." }
        & pdftoppm -r 115 -png "$base.pdf" "$base-page"
        if ($LASTEXITCODE -ne 0) { throw "pdftoppm failed for $base." }
    }
    Write-Output (Split-Path -Leaf $run)
} finally {
    Pop-Location
    foreach ($key in $settings.Keys) {
        [Environment]::SetEnvironmentVariable($key, $previous[$key], 'Process')
    }
}


