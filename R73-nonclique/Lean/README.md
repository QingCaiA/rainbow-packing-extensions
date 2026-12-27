# 非团族续研的 Lean 复现

[研究结论](../研究结论.md) · 既有工作见专题首页 · [主声明及公理](verification/statements.txt)

入口 [Pack.lean](Pack.lean)。用 Lean 4.19.0（6caaee842e94）、Python 3.11 和 Git。以下命令在本目录运行，默认不改写验收存档。

~~~powershell
$ErrorActionPreference = 'Stop'
$bin = Split-Path -Parent (Get-Command lean.exe -ErrorAction Stop).Source
$packages = (Resolve-Path -LiteralPath '.\.lake\packages' -ErrorAction Stop).Path
$env:PATH = "$bin;$env:PATH"
python -B -X utf8 verify.py --packages $packages
if ($LASTEXITCODE -ne 0) { throw '验收未通过' }
~~~

其他机器须设置等价路径，并按 [manifest](lake-manifest.json) 准备相同 Git 提交和匹配的依赖构建，保持源码字节不变。验收须退出码 0 且末行 PASS all checks。项目数学库每次从空临时目录单线程串行构建，仅把该目录与九个依赖的标准构建路径置入 LEAN_PATH，警告均按错误处理。未使用工作目录的增量缓存。九包均核对 Git 提交和工作树，含未跟踪文件，忽略 Git 排除项。当前机器的 Cli 包无编译目录，本项目不依赖导入其中的 Lean 模块。

可选的 `--record` 在运行中保存 [控制台](verification/console.txt) 及两个核验进程合并标准输出和错误流的原始字节 [Audit](verification/Audit.raw.txt) 和 [Replay](verification/Replay.raw.txt)。成功后生成 [汇总日志](verification/check.txt) 和带原始行号的主声明摘录。汇总与控制台均使用 UTF-8 和 LF，按字节核对。

复现交付版本时直接运行上面的命令。如开发者变动源码，先把要展示证明项的定理或引理全名逐行写入 [focus.txt](focus.txt)，再运行 `python -B -X utf8 verify.py --prepare`。准备步骤只会按 `Pack/*.lean` 的依赖重建入口和审计文件，并做静态检查。此后须独立验收，若入口或审计命令过时将报错。

[Audit.lean](Audit.lean) 从 Pack 入口获取所有项目模块，检查全体声明的传递公理并集，仅允许 propext、Classical.choice、Quot.sound。对源码明确命名的公开定理和引理逐一打印签名和公理，核对这些名字确属项目中的定理，再从 Lean 环境补列有源位置的其他公开证明，例如结构体的命题投影。主声明另用 `#print` 打印证明项。

[Replay.lean](Replay.lean) 在独立进程中仅以外部导入建基底，拒绝 unsafe、partial、项目公理及基底已有同名声明。对项目全部声明（包括私有及自动生成声明）执行 Environment.replay 并检查存在性。若不同模块有重名定理，须参数、类型、证明项及关联声明相同，记录重复次数，按唯一声明重放。构造子和递归子由内核重新生成并核对。验证器检查模块可达性、重放计数、输入文件 SHA-256 和依赖版本。核验工具与数学库分开。外部 Lean 工具链、mathlib 及其依赖使用固定版本的已有构建，未在本轮从源码重放。

## 归属

- 直接父项为本地 A-R73-KR-20261227-01，原归档 R73-Kr-local.zip 的 SHA-256 为 `ceb63e07f0a3bed024eef6a763c6733431659d8a19f73a1c94a5d920755921e8`。[kr.sha256](kr.sha256) 记录该版 Lean 目录的来源文件摘要，排除旧验收输出。24 个原有 Pack 模块、重放器、依赖配置、基础清单和许可均逐字节核对。总入口、审计器、验证器及本说明在本轮调整。新增证明模块由终验日志单独列出哈希。

- 本地续研沿用 [QingCaiA/R73 固定提交](https://github.com/QingCaiA/rainbow-packing-frontier/tree/5bb3c7e4faf4904b1ee50567be28daf5ca408b02)。Basic、Holes、Stars、Deletion、Replay、两份 Lake 配置和工具链文件按 [base.sha256](base.sha256) 校对，保留原 Lake 包名。Reading 的输入编码、Price 的删点恒等式、Audit 和 verify.py 从前作改写。保留 [MIT 许可](LICENSE)。前作历史含 [R65](https://github.com/QingCaiA/rainbow-triangle-packing/tree/671319952b2ae3e0254a576cf7e8335fab57ec72)，更早工具归属见 [原说明](https://github.com/QingCaiA/rainbow-packing-frontier/blob/5bb3c7e4faf4904b1ee50567be28daf5ca408b02/NOTICE.md)。
- 单团上界参考 Xu 等与 [Google DeepMind 公开证明](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Combinatorics/EdgeColoring/AntiRamseyClique.lean) 的计数思路，另在 Pack 表示下实现。未引入该库源码或预编译证明。其他成果与构造归属见专题首页的相关工作。研究、形式化与文稿由 OpenAI Codex 参与完成。
