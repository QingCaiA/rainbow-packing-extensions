# Individually rainbow clique packings and ordered extensions

In an edge-coloured simple graph, the target copies must be vertex-disjoint. Each copy has distinct edge colours, but colours may recur across copies. The extremal results require the host order bounds in each study.

**逐片彩虹团打包与有序扩张**　在边染色简单图中，各副本顶点不交，单个副本内的边色两两不同，不同副本可以重色。各项极值结论都要求宿主阶数达到相应范围。

| Study · 专题 | Scope · 适用范围 |
| --- | --- |
| [Ordered extensions · 有序扩张](#base-results) | Sharp edge-plus-colour bounds and equality cases for avoiding the specified lists of targets.<br>求规避指定目标列表时边数与色数之和的紧界，并刻画等号情形。 |
| [Batch attachments · 批次连接](BatchExtensions/README.md) | Extremal results and near-extremal equivalence for the specified attachment rules. Sharpness of these rules does not imply an optimal order cutoff.<br>在给定连接规则下讨论极值和近极值等价性。连接规则的尖锐性不表示宿主阶数门槛最优。 |
| [Independent batches · 独立批次](IndependentBatches/README.md) | An independent batch and a sparse ordered tail extend each clique. The two-pair partition test yields extremal results. Sufficient conditions for extending prescribed cliques include a triple test and vertex-loss hypotheses. Lean covers the sufficient conditions and extremal results. General necessity for repeated identical targets is treated on paper.<br>每个团接上独立批次和稀疏有序余部。两对划分检验给出极值结果。延拓指定团的充分条件包括三元检验和顶点损失假设。Lean 核验充分条件与极值结果，重复同型目标的一般必要性另有纸笔论证。 |

<details>
<summary>Study notes and verification · 研究说明与核验范围</summary>

## [Rainbow clique packings with independent batches and sparse tails](IndependentBatches/README.md)

逐片彩虹团打包的独立批次扩张与指定团延拓

In edge-coloured simple graphs, seek vertex-disjoint copies of the targets in a list. Each copy must be rainbow, with colours reusable across copies. Each target extends a clique by an independent batch and a sparse ordered tail. Above an explicit host order, a two-pair partition test gives the maximum of edge count plus colour count minus n(n−1)/2 over n-vertex hosts avoiding the list, with equality cases. Extending prescribed cliques uses an additional triple test and vertex-loss hypotheses. Lean covers these sufficient conditions and extremal results. General necessity arguments for repeated identical targets are given separately on paper.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

[Report and source](IndependentBatches/README.md) · [Previous snapshot](https://github.com/QingCaiA/rainbow-packing-extensions/tree/6a94ab4466b9a4ac3e5bea2594e2f67231195587)

---

## [Version 2 · 团上共接与可变漏接的逐片彩虹混合打包](BatchExtensions/README.md)

**Exact extremal bounds for vertex-disjoint rainbow packings with shared and variable clique neighbourhoods**

In general edge-coloured simple hosts of sufficiently large order, we give the exact maximum edge-plus-colour count for avoiding a prescribed list of vertex-disjoint, individually rainbow clique extensions, with equality cases and near-extremal equivalence. Colours may repeat across pieces. Sharpness concerns two specified attachment rules, not the order cutoff. The fixed single-piece complete-host case overlaps Jiang and Pikhurko (2009).

This software archive contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal verification covers the stated Lean declarations. QingCaiA directed the research. OpenAI Codex developed proofs, code and documentation. Gemini Helium provided static review of selected materials. No independent human peer review or claim of priority.

[Report](BatchExtensions/研究结论.md) · [Reproduction](BatchExtensions/Lean/README.md) · [Previous snapshot](https://github.com/QingCaiA/rainbow-packing-extensions/tree/6700339cc81079c2786195a32e7021bb1362b0a5)

</details>

## Base results

**一般边染色图中的逐片彩虹团与有序扩张混合打包**

**Exact extremal results for vertex-disjoint rainbow cliques and ordered extensions**

QingCaiA · 2026-12-27 · 技术报告与可复核材料 / Technical report and verification materials

在显式的充分阶数范围，确定一般宿主中禁止指定逐片彩虹打包的最大边数与色数之和，以及全部等号图。从任意固定阶团推广到以同一大小团为核心、逐步加入受限旧邻点的新点所得图，允许混合形状。近极值区间另有存在性等价。

In an explicit linear range we determine the largest sum of edges and colours avoiding vertex-disjoint, individually rainbow copies, including heterogeneous ordered extensions of a clique. We characterize equality and give a near-extremal existence equivalence. Colours can recur between different copies.

## 阅读顺序

读 [团的精确式](Kr/研究结论.md) 与 [一般扩张定理](R73-nonclique/数学证明.md)。[团基线附录](R73-nonclique/团基线证明.md) 沿承前一工程，个别解释性表述已澄清。[团复现](Kr/Lean/README.md) 与 [混合复现](R73-nonclique/Lean/README.md) 分开运行。

[Fits](R73-nonclique/Lean/Pack/Ordered.lean) 要求每片至少 d+2 点。[CoreShape](R73-nonclique/Lean/Pack/Classes.lean#L31) 同时给出部大小下界与上界。[exact_transfer](R73-nonclique/Lean/Pack/Master.lean#L39) 固定同一底集。读等号结构时须同时满足相应阶数前提。

## 结论的适用范围

各片内全部边异色，跨片可重色。非团扩张要求每片至少 d+2 点，新点至多有 d−1 个旧邻点。起点仅为充分范围，不宣称覆盖所有非团或达到最优起点。

## 来源和相关工作

[基线命题 1.5](https://arxiv.org/pdf/2402.18053#page=2) · [完全宿主的单片定理 4](https://pikhurko.github.io/E/JiangPikhurko09jgt.pdf#page=3) · [整并图异色问题](https://arxiv.org/abs/2612.37521) · [三角形前作](https://doi.org/10.5281/zenodo.25656486)

## 复现与归属

此合辑按研究对象收录稿件、证明源码、锁定信息和历史检查记录。Lean 4.19.0。保留了各工程的隔离目录，重复依赖和声明不能累加为新成果。包含相同模块名的工程必须分开构建。依赖不随包分发，按各目录中的清单和说明准备。先按 UTF-8 读取文件，保持原有换行。若须指定工具目录，请把示例中的路径换为当地实际路径。带有原作者授权、归属和历史说明的文件按原样保留。历史说明内相对于旧仓库的链接应在相应旧版本查看。

在本目录运行 \`python -I -B -X utf8 verify_bundle.py\`，仅核对文件内容与目录清单。重新编译和内核检查须另按各工程说明执行。内层摘要随复现路径或文稿的更正重新生成，证明源码与源包逐字节一致。数学结论由各工程的实际声明限定。独立复查者应核对原文和形式声明是否对应。

本工作由 QingCaiA 发起和选择研究方向，OpenAI Codex 参与数学推导、程序、形式化及材料整理。材料经过 AI 辅助审读，未取得独立人类同行评议或全球优先权认证。原文件中的历史状态按其形成时间理解。各子目录已有的许可和归属按其原文适用，本合辑不为其余材料新增授权。
