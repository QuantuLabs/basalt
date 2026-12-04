$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'

$repo = 'QuantuLabs/basalt'
$target = 'x86_64-pc-windows-msvc'
$dir = if ($env:BASALT_INSTALL_DIR) { $env:BASALT_INSTALL_DIR } else { Join-Path $env:LOCALAPPDATA 'Programs\basalt' }

if ([System.Runtime.InteropServices.RuntimeInformation]::OSArchitecture -ne 'X64') {
    throw "basalt install: no prebuilt binary for this architecture; build from source (docs/INSTALL.md)"
}

$version = $env:BASALT_VERSION
if (-not $version) {
    $version = (Invoke-RestMethod "https://api.github.com/repos/$repo/releases/latest").tag_name
}
$version = $version -replace '^v', ''
if ($version -notmatch '^\d+\.\d+\.\d+$') { throw "basalt install: cannot read a release version from '$version'" }

$base = if ($env:BASALT_DOWNLOAD_URL) { $env:BASALT_DOWNLOAD_URL } else { "https://github.com/$repo/releases/download/v$version" }
if ($base -notmatch '^https://' -and $base -notmatch '^http://127\.0\.0\.1[:/]') {
    throw "basalt install: refusing download base '$base': only https:// is accepted"
}
$file = "basalt-$version-$target.exe"
New-Item -ItemType Directory -Force -Path $dir | Out-Null
$dir = (Resolve-Path -LiteralPath $dir).ProviderPath
$dest = Join-Path $dir 'basalt.exe'
$tmp = Join-Path $dir ('.basalt-install.' + [System.IO.Path]::GetRandomFileName())
New-Item -ItemType Directory -Path $tmp | Out-Null
try {
    Write-Host "Downloading basalt $version for $target"
    Invoke-WebRequest "$base/$file" -OutFile (Join-Path $tmp $file) -UseBasicParsing
    Invoke-WebRequest "$base/SHA256SUMS" -OutFile (Join-Path $tmp 'SHA256SUMS') -UseBasicParsing

    $want = $null
    foreach ($line in Get-Content (Join-Path $tmp 'SHA256SUMS')) {
        $parts = $line -split '\s+', 2
        if ($parts.Count -eq 2 -and $parts[1].TrimStart('*') -eq $file) { $want = $parts[0].ToLower() }
    }
    if (-not $want) { throw "basalt install: $file is not listed in SHA256SUMS" }
    $got = (Get-FileHash (Join-Path $tmp $file) -Algorithm SHA256).Hash.ToLower()
    if ($got -ne $want) { throw "basalt install: checksum mismatch for $file (expected $want, got $got); nothing installed" }

    if ((Test-Path -LiteralPath $dest) -and -not (Test-Path -LiteralPath $dest -PathType Leaf)) {
        throw "basalt install: $dest exists and is not a file; nothing installed"
    }
    Move-Item -Force -LiteralPath (Join-Path $tmp $file) -Destination $dest
    Write-Host "Installed $dest (sha256 $got)"
} finally {
    Remove-Item -Recurse -Force -LiteralPath $tmp
}

$found = Get-Command basalt -CommandType Application -ErrorAction SilentlyContinue | Select-Object -First 1
if ($found -and $found.Source -ne $dest) {
    Write-Host "Note: 'basalt' on your PATH is $($found.Source), not $dest. Put $dir before its folder in your user Path."
}

$userPath = [Environment]::GetEnvironmentVariable('Path', 'User')
if (-not (($userPath -split ';') -contains $dir)) {
    Write-Host "Note: $dir is not on your PATH. To add it for your user, run:"
    Write-Host "  [Environment]::SetEnvironmentVariable('Path', `"$dir;`$([Environment]::GetEnvironmentVariable('Path','User'))`", 'User')"
}
Write-Host 'Type basalt to open your wallet.'
