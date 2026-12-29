# Doubly Exponential Quantum Channel Discrimination with One Qubit of Memory

[Paper](paper/Quantum_Discrimination_and_Memory.pdf) · [Interactive companion](companion/dist/Quantum_Feedback.html) · [Lean statements](Challenge.lean)

The companion is a single HTML file. On GitHub, select **Download raw file** and open it in a browser. It runs offline and includes the paper.

## Lean formalization

| Result | Source |
| --- | --- |
| Theorem 1 | [Classification](Challenge.lean#L58), [parallel bound](Challenge.lean#L95), [sharpness](Challenge.lean#L104) |
| Theorem 2 | [Threshold](Challenge.lean#L155), [finite height](Challenge.lean#L162), [infinite height](Challenge.lean#L179), [exponential regime](Challenge.lean#L190) |
| Spin detector | [Optimal protocol](Challenge.lean#L235), [loss of a sign](Challenge.lean#L304), [batches](Challenge.lean#L388) |

[Equation index](docs/Equations.md) · [Notation](docs/PaperMap.md) · [Theorem types](docs/Statements.md) · [Offline proof reader](Read.html)

## Verification

Lean 4.33.1. Dependencies are pinned in [lake-manifest.json](lake-manifest.json). Run from the repository root with Elan, Git and Bash installed.

```sh
bash verify.sh
python3 verification/reader.py --check
```

The first command builds the proofs, checks Figure 2, audits axiom dependencies and replays the declarations in the kernel. The second checks the reader and indexes.

[Build logs](logs/) · [Companion source](companion/README.md)
