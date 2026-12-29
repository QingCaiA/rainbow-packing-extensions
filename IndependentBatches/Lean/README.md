# Lean 4.19.0　入口和验收方法

数学总入口是 [Transfer.lean](Transfer.lean)。导入后打开 Pack 和 Pack.Blocks。输入域、公式和两种量词见[中文证明](../数学证明.md)。[关键签名与公理输出](verification/Audit.out) · [重放输出](verification/Replay.out) · [逐文件摘要和耗时](verification/checks.json)。

## 怎样复用

1. 在 [Labels.lean](Labels.lean) 构造 PairTest。X 是 $d-2$ 个单点，A 是一对，余下两点为另一对。每个批次点的较早邻点必须漏一指定单点，或完全避开其中一对。第二个测试 TripleTest 中 X 是 $d-1$ 个单点，余下为一组三点。
2. [Place.lean](Place.lean) 中 Plan 的布尔值控制是否还要求第二项。Plan false 只要求第一项，连同团、独立批次和尾部的合法顺序。Plan true 要求两项。$L(i)$ 记录标号小于 $i$ 的目标邻点，团标号从 0 开始，批次终点和片阶为半开区间的右端。Plan 限制标签范围，列池选择保证不重用顶点。
3. [T4.lean](T4.lean) 中 exact_list 接受每个位置的 Plan false 以及同一片阶上界 $r$。用 [Scale.lean](Scale.lean) 的 threshold 起算。其中 near 是严格近界等价，upper 和 witness 分别给规避上界与完全图可达性，equality 给双向等号结构。HasTiles 和 Mixed 来自原包。Mixed 中每一片独立存在 CopyOn，各片的支撑两两不交。有限颜色集可先单射编号为自然数，顶点任取线性序，每条无向实边以一次有序出现计数。
4. 如果输入含指定的宿主团，改用 [Assigned.lean](Assigned.lean) 的 assigned。假设每点删损、空间和 Room 条件成立，输入索引族 $J_i$ 及禁集，得到每片的 WithRoot。它要求前 $d+2$ 个像的**集合**恰是 $J_i$，没有钉死预先指定的团内双射。取禁集为空、$z=\sum_i |F_i|$，scale 给出空间与 Flexible，flexible_room 转成 Room。逐片入口为 prescribed。[Anchored.lean](Anchored.lean) 保持尾部每步旧团的像。
5. 只有第一项时用 [FreeRoot.lean](FreeRoot.lean) 的 free_root。它输出避禁集的副本，允许换团。[Holdout.lean](Holdout.lean) 示范如何为任意批次重数证明 path_plan，再用 relax 和 exact_list 得到 path_exact。

## 对照与证据范围

* [Blocks](Blocks.lean) 的 two_pairs、dichotomy 调用旧 many_rows 和 common_rows 再作四行配对。[Fault](Fault.lean) 给没有可用配对时的三点障碍。[Raw](Raw.lean) 固定原始行并按当前团和禁集过滤。
* [Savings](Savings.lean)、[Four](Four.lean)、[Complete](Complete.lean)、[Switch](Switch.lean) 分别处理第二对的选择、颜色、补团、换团。正文的 $Y$ 直接用过滤后缺列交给 $b-13a$，Lean 的 switch 先在原始缺列上估计再计过滤损失，使用稍弱的 $b-16a$。两者都满足 find_pair 所需余量。complete_four 保留四点，repair 和 switch 的公开结论只输出好团，不承诺与原团相交的基数。
* 形式化覆盖一般宿主、非诱导、逐片全部目标边互异、异质打包的两路充分性、锐值和等号、近界、留出正例。§7 的一般必要性、等号分数下指定团不可延拓、留出题换序排除、渐近阶与文献对应为纸笔论证。两项旧锐例另有公开原包声明，未为这两项单独重放旧总包。
* [Audit.lean](Audit.lean) 对 47 个本线公开定理逐项打印传递公理。私有的 reserve 由主入口调用。独立进程运行 [Replay.lean](Replay.lean)，重建仅含直接外部依赖的环境，拒绝跳过 unsafe、partial、项目公理、基底已有项目声明及非同一重复，逐个检查重放后存在性。这个过程仍使用 Lean 的实现和预编译的外部环境。
* 批次的颜色核对、有序尾部、列表归纳、得分传递和重放代码部分改写自 QingCaiA 的 [公开 v2](https://zenodo.org/records/25684633)，保留 [MIT 许可](LICENSE)。重编前请将[父版 ZIP](https://zenodo.org/records/25684633/files/rainbow-packing-extensions-v2.zip) 放在本目录，以[归档清单](../公开归档.json)核对 SHA-256。本版不再分发父版 ZIP。

## 隔离重编

在本目录的 PowerShell 中执行。Python 3.11，关闭 Python 优化，使用 Lean 4.19.0 提交 6caaee842e94 和父包 lake-manifest 锁定的预构建依赖。依赖目录设置如下，其他环境更换前两项。工作目录用不存在的新路径。验证器不会请求联网。

~~~powershell
$ErrorActionPreference = 'Stop'
$bin = $env:LEAN_BIN
$packages = $env:LEAN_PACKAGES
$w = Join-Path (Get-Location) ("..\..\work\replay-" + [guid]::NewGuid().ToString('N'))
python -B -X utf8 verify.py --bin $bin --packages $packages --archive rainbow-packing-extensions-v2.zip --work $w
if ($LASTEXITCODE -ne 0) { throw '重编、审计或重放失败' }
Get-Content -LiteralPath (Join-Path $w 'checks.json') -Encoding UTF8 -ErrorAction Stop
~~~

正式运行不加 --quick。该选项仅供开发，可能复用开发目录的字节码并跳过验收。正式入口按导入闭包编译原包必要模块及本线所有数学模块，构建目录初始不存在。只把新构建目录和外部包的编译路径放进 LEAN_PATH。单线程、警告即错误，分开捕获标准输出和错误流，检查进程码和禁用的证明捷径。工具链及 Mathlib 等外部依赖没有从源码重建。请勿把内核重放理解为原题对应、优先权或独立人类评审的证明。
