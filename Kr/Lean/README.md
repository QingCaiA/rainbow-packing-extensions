# 本地复现

[研究结论](../研究结论.md) · [数学证明](../数学证明.md) · 相关工作见专题首页

入口 [Pack.lean](Pack.lean)。用 Lean 4.19.0（6caaee842e94）、Python 3.11 和 Git。以下命令在本目录运行，默认不改写验收存档。

~~~powershell
$ErrorActionPreference = 'Stop'
$bin = Split-Path -Parent (Get-Command lean.exe -ErrorAction Stop).Source
$packages = (Resolve-Path -LiteralPath '.\.lake\packages' -ErrorAction Stop).Path
$env:PATH = "$bin;$env:PATH"
python -B -X utf8 verify.py --packages $packages
if ($LASTEXITCODE -ne 0) { throw '验收未通过' }
~~~

其他机器须设置等价路径，并按 [manifest](lake-manifest.json) 准备相同 Git 提交和匹配的依赖构建。源码使用 UTF-8 和 LF。末行须为 PASS all checks。传入 --record 才在成功后重写 [verification/check.txt](verification/check.txt)。Windows 下控制台存档可能使用 CRLF，按行内容比对。项目数学库每次从空临时目录串行构建，仅把该目录与九个包的构建路径置入 LEAN_PATH，警告均按错误处理，不依赖工作目录的旧 olean。

[Audit.lean](Audit.lean) 从 Pack 入口获取所有项目模块，检查全体声明的传递公理并集，另对每个公开具名定理及引理打印签名和公理。[Replay.lean](Replay.lean) 独立进程从外部导入重建环境，拒绝 unsafe、partial、项目公理与已有同名声明，再对全部项目声明执行 Environment.replay 并检查存在性。核验工具与数学库分开。外部 Lean 工具链、mathlib 及其依赖使用固定版本的已有构建，未在本轮从源码重放。验证器检查提交和工作树、输入文件 SHA-256、公开声明表、模块可达性、重放计数及重复项。

## 归属

- 本地续研沿用 [QingCaiA/R73 固定提交](https://github.com/QingCaiA/rainbow-packing-frontier/tree/5bb3c7e4faf4904b1ee50567be28daf5ca408b02)。Basic、Holes、Stars、Deletion、Replay、两份 Lake 配置和工具链文件按 [base.sha256](base.sha256) 校对，保留原 Lake 包名。Reading 的输入编码、Price 的删点恒等式、Audit 和 verify.py 从前作改写。保留 [MIT 许可](LICENSE)。前作历史含 [R65](https://github.com/QingCaiA/rainbow-triangle-packing/tree/671319952b2ae3e0254a576cf7e8335fab57ec72)，更早工具归属见 [原说明](https://github.com/QingCaiA/rainbow-packing-frontier/blob/5bb3c7e4faf4904b1ee50567be28daf5ca408b02/NOTICE.md)。
- 单团上界参考 Xu 等与 [Google DeepMind 公开证明](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Combinatorics/EdgeColoring/AntiRamseyClique.lean) 的计数思路，另在 Pack 表示下实现。未引入该库源码或预编译证明。其他成果与构造归属见专题首页的相关工作。研究、形式化与文稿由 OpenAI Codex 参与完成。
