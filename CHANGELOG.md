# Changelog

All notable changes to unpack. Versions follow [semantic versioning](https://semver.org/spec/v2.0.0.html).

## Unreleased

### Fixes

- Extract Nuitka 4 one-file payloads, whose table of contents replaced the `KAY` marker. They read as having no payload.
- Extract a PyInstaller archive whose cookie magic was changed, or hidden behind a stray copy, by the cookie's layout.
- Give modules of a PyInstaller archive without a PYZ the pyc magic of their Python release, not a zeroed header that no reader takes for bytecode.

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
