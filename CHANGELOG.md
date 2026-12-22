# Changelog

All notable changes to unpack. Versions follow [semantic versioning](https://semver.org/spec/v2.0.0.html).

## 1.1.0 (2026-12-22)

### Features

- Extract Base64-encoded deflate, zlib and gzip JavaScript payloads, including JSON envelopes, as `js-compressed-payload`.

### Security

- Small hostile files could abort the process, exhaust memory or run for minutes in the PyInstaller, Nuitka, shellcode-stage, PowerShell, Python, Lua and JavaScript decoders. Work and output are now bounded per file.
- One bogus PyInstaller entry no longer discards the whole bundle: the rest is recovered and `MemoryStats::failure` says why it is incomplete. Decoys no longer hide an XOR-encoded PE.
- Recovered names never hold control, invisible or direction-changing characters.
- The CLI replaces links planted in its output directory instead of writing through them, refuses a default output directory that is a link, accepts file names that are not UTF-8, and takes `--` to end its options.

## 1.0.1 (2026-12-20)

### Fixes

- Nuitka 4 one-file programs are now unpacked; they dropped the `KAY` marker, so we used to find nothing.
- PyInstaller archives with a doctored cookie magic, or a decoy copy, are now found by the cookie's layout.
- Modules from PyInstaller archives without a PYZ now get a real `pyc` magic, not zeros that no reader accepts.
- Live malware samples no longer ship in the source tree; tests read them from `HOSTILE_CORPUS` instead.

## 1.0.0 (2026-12-16)

### Features

- Extract inline PowerShell, `-EncodedCommand`, and cmd.exe scripts from Windows shortcut arguments without executing anything.

## 0.1.0 (2026-12-08)

### Features

- `unpack` digs out hidden files, three layers deep by default, never launching samples or external programs.
- Every output directory gets a manifest of sources, methods, sizes and hashes; `--max-bytes` caps output.
- Extracts PyInstaller bundles, Nuitka one-file payloads, Node single-executable PEs and x86 MPRESS LZMA resources.
- Decrypts Donut 0.9.3 through 1.1 loader modules; staged loaders yield only their server URL.
- Cracks recognized RC4, AES-GCM and XOR envelopes in PEs and shellcode, plus PowerShell-to-EXE scripts.
- Rebuilds analysis-only x86 NRV2B memory images; the library also repairs bad checksums on PE32 `UPX` images.
- Deobfuscates js-confuser, obfuscator.io string tables and decimal Packer without any JavaScript runtime.
- Recovers literal-encoded payloads from JavaScript, Python, PowerShell, Prometheus-obfuscated Lua and certutil batch scripts.
- Rips hidden AppleScript and text from Mach-O strings, integer tables and ChaCha20 envelopes.
- Also decodes Base64 or XOR PEs, MIME attachments, DOS COM stubs, ColdFusion templates and installer `Distribution` XML scripts.
