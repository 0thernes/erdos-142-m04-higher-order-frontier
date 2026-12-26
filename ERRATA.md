# Manifest erratum and development provenance

The immutable v1.0.0 commit 37f8afa70ebc0f93fa1d171680aac8aa4e2433ce remains the historical release, with successful [CI 51217047730](https://github.com/0thernes/erdos-142-m04-higher-order-frontier/actions/runs/51217047730). Its original CHECKSUMS.sha256 had 28 entries. Twenty-six matched Git bytes; two recorded the actual Windows CRLF checkout bytes instead of Git's normalized LF bytes. These are exact line-ending differences, not evidence of changed Lean or LaTeX semantics.

| File | Recorded Windows CRLF SHA-256 | Actual immutable Git LF SHA-256 |
| --- | --- | --- |
| M04Frontier/GowersU4AndAllOrderHierarchy.lean | a027b0183850b38ea7480b337a10c444fdcafa1e86cfdd6c16f2e30876371d94 | b2b991067f2feff1142e4a0a888ec86a0d27783a1cde67b6c3c55f1b1e055ed8 |
| paper/main.tex | 856d2f461946edb5596f8af89cc346d3131ec5e040c96077e1dece24e532ca69 | 6e0e56236d33b7686f1dabdf78b64b32cf33498ef736ed3b715f8d264cdd4b05 |

The exact prior Git LF manifest and Windows CRLF counterpart are preserved, explicitly historical, in history/. They must not be used as current-tree manifests. The new root CHECKSUMS.sha256 covers every tracked payload file except itself using exact staged Git bytes. LF source checkout and binary archive handling are explicit in .gitattributes. Original Lean modules, original monograph sources/PDF/tarball, citation metadata and the original CI steps remain unchanged; the additive proof packet has separate portable checks. This manifest repair does not constitute a fresh semantic replay of Lean, and no new Lean theorem is claimed. The historical release version is not silently reissued.

## Development M04-T5 count clarification

The original independent arithmetic narrative counts 35 exact occupancy sizes. The actual exact-size list has 36 (0 through 23 inclusive,36,39 through49). The additive independent paper review and [replay](proof-packets/m04-f7-line-plane-supersaturation-2026-12-26/final-replay.json) confirm 36. This corrects reporting only, not any occupancy bound. The first review is retained unchanged except LF normalization in its publication copy.
