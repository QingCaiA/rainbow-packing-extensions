# Lean 4.19.0 共接扩张复现

[研究结论](../研究结论.md) · [数学证明](../数学证明.md) · [逐项核对](../声明对应.md) · [声明索引](../声明索引.md)

数学根为 [Pack.lean](Pack.lean)，最终定理在 [Pack/StatementBatch.lean](Pack/StatementBatch.lean)。不要以某一个子模块替代真实根入口。`Pack.exact_shared`、`Pack.exact_omission` 都带有一般宿主的全称量词、完全宿主取等见证、规避上界、等号双向刻画和严格近界存在性等价。全量审计用 [Audit.lean](Audit.lean)，第一次重放用原样的 [Replay.lean](Replay.lean)，逐槽复核用 [Details.lean](Details.lean)。

## 复现命令

使用 Python 3.11、Git、Lean 4.19.0 提交 6caaee842e94 以及 [manifest](lake-manifest.json) 中的九包及相应预编译构建。在解压后的 Lean 目录中运行下列 Windows PowerShell。以下路径仅为示例，须换成相应路径，外部构建请在项目之外准备。工作目录必须新建或为空，禁止把老项目预编译文件放入包搜索路径。下面的命令不覆盖归档记录。

~~~powershell
$ErrorActionPreference = 'Stop'
$bin = 'C:\Lean\lean-4.19.0-windows\bin'
$packages = 'C:\Dependencies\.lake\packages'
$env:PATH = "$bin;$env:PATH"
$env:LEAN_NUM_THREADS = '1'
$env:GIT_OPTIONAL_LOCKS = '0'
$w = Join-Path (Get-Location) ("..\..\work\recheck-" + [guid]::NewGuid().ToString('N'))
python -B -X utf8 certify.py --packages $packages --work $w
if ($LASTEXITCODE -ne 0) { throw '重编、审计或交叉检查失败' }
Get-Content -LiteralPath (Join-Path $w 'clean\verification\result.txt') -Encoding utf8 -ErrorAction Stop
~~~

如从归档单独解压到其他位置，请把 `$w` 设在自己可写的独立临时目录。本轮在项目根执行的正式命令为 `python -B -X utf8 outputs\Lean\certify.py --packages $packages --work work\accept01 --record`，同上设置 PATH、单线程。记录只拷贝到空的 verification。成功要求进程退出码 0，内层检查末行为 PASS all checks，外层有 [result.txt](verification/result.txt)。重跑环境生成的 [external.sha256](verification/external.sha256) 可与归档逐字节比对，文件集合因平台或额外缓存不同可有差异。程序验证本次构建前后的外部快照一致，固定九包 Git 提交与工作树，并不自动下载依赖。

## 来源与锁

* 开题前核验 A-R73-NC-20261227-01 的原目录 SHA-256 清单、压缩包和候选稿，工具链、九个提交与状态。[原始摘要](parent/lock.json) · [父项输入](parent/parent.sha256)。父包 SHA-256 为 `98e7f97b1be5d454acd2721cb7bbbf72c16a6474e7f2efaef24461aa8c0eaf5b`，候选稿为 `66e837e1cf44100dfbfc8f28cd702fe5e91526f67bfc66cf1a19c1a8ffc6452b`。
* 父项原核验器已经在独立副本重跑，[原样脚本](parent/verify.py) 和 [本轮父项复跑记录](parent/verification/check.txt) 保留，40 个模块，762 个声明，673 个定理，154 个公开具名证明，36 份主证明项。parent 子目录中的入口、审计、说明和 focus 是历史输入，原相对链接指向当时的包结构。复原父项时按 parent.sha256 从 parent 优先、当前 Lean 根其次取文件即可。39 个旧数学源文件和原 Replay、Lake 文件、锁、许可证均原样保留。父项还校验原 R73 固定提交与团基线清单。
* 当前 [verify.py](verify.py) 相对于父项只在原重放之后插入额外独立重放和日志保存，删除这段附加代码后必须与父项逐字节一致。父项 focus 的 36 条不变，另加本轮 65 条。准备命令 `python -B -X utf8 verify.py --prepare` 仅在源码开发阶段生成数学入口和审计命令，不能作为验收。正式验证会重新推导并比对二者。
* [certify.py](certify.py) 锁住 75 份输入、4,232 份外部文件。外部快照含 Lean 可执行文件、所选运行库和标准库、九包路径下已存在的 olean，覆盖面大于实际导入。Cli 在本机没有编译目录，未导入其中任何模块。仅复制输入至新建目录。编译进程只用独立空构建目录与九包标准库路径，再由 Lean 加上工具链标准库。每个数学模块和总入口使用 `lean -j1 -DwarningAsError=true`，环境变量 LEAN_NUM_THREADS=1。命令、版本、Git 前后核对和输入摘要都在正式记录中。

## 哪些检查通过了

| 检查 | 本轮结果和证据 |
|---|---|
| 干净重编 | 55 个 Pack 子模块和真实 Pack 总入口共 56 个，全部可达。[完整日志](verification/check.txt) 和 [真实进程输出](verification/process.txt) 在统一换行后相同，[控制台副本](verification/console.txt) 与完整日志逐字节相同 |
| 审计 | [原始输出](verification/Audit.raw.txt) 包含 219 个公开具名定理和引理的签名、公理，另有三个图结构证明投影。101 个定理另打印证明项。[摘录](verification/statements.txt) 带完整日志行号。全部传递公理的并集只含 propext、Classical.choice、Quot.sound |
| 两次重放 | [原重放输出](verification/Replay.raw.txt) 和 [逐槽输出](verification/Details.jsonl) 来自分别启动的 Lean 进程。基底仅由项目的直接外部导入构造，外部闭包 2,163 模块。每次用 Environment.replay，基底拒绝已有项目名，项目拒绝 unsafe、partial 和公理。逐槽复核还比较新增集合、声明种类、层级、类型、定义体、证明项、重建的构造子与递归子 |
| 全部声明 | [汇总](verification/cross.json) 共 1,049 槽，1,049 个唯一声明，940 个定理、90 个定义、5 个归纳类型、9 个构造子、5 个递归子，其中 39 个声明为私有。重复槽 0。两检查器都拒绝非同一定理的重名。Pack 总入口无自有声明，单列为 0 槽。逐槽 JSONL 为每个原始声明列签名、类型、私有标记、重复标记与逐条传递公理 |
| 输入一致 | [本地文件](verification/inputs.sha256) · [外部快照](verification/external.sha256) · [最终状态](verification/result.txt)。正式运行后逐项复核。外部预编译依赖和 Lean 工具链没有在本轮从零重建 |

原图表示、团基线与有序尾部沿用 QingCaiA 本地链条。上游 [R73 源码](https://github.com/QingCaiA/rainbow-packing-frontier/tree/5bb3c7e4faf4904b1ee50567be28daf5ca408b02)、[父项归属记录](parent/README.md)、[MIT 许可](LICENSE) 保留。Finish 和 BatchGrow 分别改写前作 Extend、SumGrow 的相应证明。其余来源与先例见[查新](../查新.md)。OpenAI Codex 参与研究、形式化及复核。未作独立人类同行评审。
