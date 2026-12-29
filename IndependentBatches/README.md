# Rainbow clique packings with independent batches and sparse tails

逐片彩虹团打包的独立批次扩张与指定团延拓

In edge-coloured simple graphs, seek vertex-disjoint copies of the targets in a list. Each copy must be rainbow, with colours reusable across copies. Each target extends a clique by an independent batch and a sparse ordered tail. Above an explicit host order, a two-pair partition test gives the maximum of edge count plus colour count minus n(n−1)/2 over n-vertex hosts avoiding the list, with equality cases. Extending prescribed cliques uses an additional triple test and vertex-loss hypotheses. Lean covers these sufficient conditions and extremal results. General necessity arguments for repeated identical targets are given separately on paper.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

QingCaiA · [Previous archive](https://zenodo.org/records/25684633)

## Reading guide

For a fixed single target in a sufficiently large complete host, see [Jiang and Pikhurko, Theorem 4](https://pikhurko.github.io/E/JiangPikhurko09jgt.pdf#page=3). Full rebuilding requires the [previous public ZIP](https://zenodo.org/records/25684633) with the digest in [the dependency list](公开归档.json).

### 自由扩张与指定团延拓

[Report](研究结论.md) · [Lean](Lean/Transfer.lean) · [Verification or companion evidence](Lean/README.md)

From the release directory with Python 3.11 or later run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 检验.py
~~~

## Scope and reuse

This archive contains the new module or modules of the series. The links above point to the relevant verification instructions and inherited inputs. Archived Lean checks refer to the supplied formal statements and their assumptions. Rechecking the archive does not rerun every Lean build. Where used, LEAN_BIN denotes the selected distribution’s bin directory and LEAN_PACKAGES the directory of prebuilt Lake packages. Paths in the verification guides have been made portable. The original Lean files are unchanged.

Earlier and third-party materials retain their notices. See the associated Zenodo record for licensing.
