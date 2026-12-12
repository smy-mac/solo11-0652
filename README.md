# resolution-proof-blocks

RPB1 是离线 SAT 工具可用的自有归结证书格式。组件以 Python 3.11 标准库实现，验证结论以包内 CNF 为前提。调用方需确认内嵌公理与待证明公式的一致性。切片只保留指定子句的传递依赖，切片公理是原 CNF 的子集。子集不可满足时，加入其他公理也不可能产生满足赋值。

```sh
python3 -B -m resolution_proof_blocks encode proof.jsonl -o proof.rpb
python3 -B -m resolution_proof_blocks verify proof.rpb
python3 -B -m resolution_proof_blocks decode proof.rpb -o roundtrip.jsonl
python3 -B -m resolution_proof_blocks slice proof.rpb 3 -o slice.rpb
```

归档交接 `handoff` 把主证书中标记的临时公理与各候选补证的派生记录合并成单个普通 RPB1 成品。主证书最终记录必须是派生出的空子句；每个被最终依赖实际用到的临时子句（按子句内容判定，主证书中同子句的未标记副本也不能保留为永久公理）都须由某个候选补证里 ID 指向的派生记录以完全相同的子句兑现。候选补证的传递依赖公理中若出现任一已标记临时子句，该候选不得兑现。每个交接至多标记 6 个临时公理 ID，每个 ID 至多列 3 个候选；同一补证文件可提供多个派生 ID。所有列出的补证（包括最终未采用的）都会完整解码校验，截断、尾随字节、CRC、推导错误或候选 ID 不指向派生步骤都会拒绝交接并指出出错输入与包内零基偏移。搜索按参数顺序枚举组合，第一个编码字节数不超过 `--cap`（含恰好相等）的组合发布；可兑现组合全部超限时类别为 `archive_budget`，没有可兑现候选时为 `no_redeemable`，二者可区分。成品与普通 RPB1 完全兼容，收件人用原 `verify` 得 `verified_unsat`，再用成品最终 ID 运行 `slice` 得到与成品逐字节相同的完整依赖；公理按子句全局去重，同一补证中被多个根共享的派生只保留一条。发布沿用 `atomic_output` 的同目录合作锁、暂存与原子替换约定，规划与编码全部成功后才触碰目标，失败时原归档不变、原目标不存在则仍缺席，输出路径不得是任一输入文件。

```sh
python3 -B -m resolution_proof_blocks handoff main.rpb -o archive.rpb --cap 2400 \
  --temp 1 --temp 2 \
  --candidate 1 long-x.rpb 257 --candidate 1 short-x.rpb 3 \
  --candidate 2 long-y.rpb 257 --candidate 2 short-y.rpb 3
```

成功时 stdout 为单行 JSON，含 `status`、`A`、`S`、`final`、`bytes`（实际发布文件总字节，含包头、块头与校验字段）、`sha256` 与每个承诺实际采用的 `selection`（临时 ID、补证路径、派生 ID、子句）。相同输入与相同选中组合的成品字节稳定。

种子 52763 的 12 份基线证书交接回归（预热一轮 + 三个独立干净目录各一轮，逐份交接测量，子进程固定 2 CPU / 2048 MiB / 128 PID 限制，并含同目标双进程争用、损坏未采用候选、依赖临时公理候选与有效重投）由可执行脚本提供：

```sh
python3 -B tools/handoff_regression.py
# 可选：--work-root DIR --report-dir DIR --certs 12 --rounds 3 [--no-warmup] [--no-rlimits]
```

脚本在工作根下生成 `warmup/` 与 `round-1..3/`（每份证书独立目录，含主证书、长/短补证、全部成品与切片），写出 `handoff-regression-report.json`（含每次交接的文件大小、sha256、采用选择、verify/slice 结果、三轮最大成品字节、跨轮稳定性与争用结果）及其 sha256；任一检查失败时退出非零。

输入 `-` 从 stdin 读取，文件输入需为稳定的普通文件。写命令将数据写入指定文件。成功时 stdout 输出 `status`、`A`、`S`、`final`；最终 ID 指向实际推导出的空子句时状态为 `verified_unsat`，其余合法证明为 `incomplete`。失败时退出非零，stderr 给出错误类别，适用时附零基字节偏移。EOF 是成功条件，使用管道时写入端需关闭。CLI 从开始读取 stdin 起等待最多 90 秒。库的同步调用由调用者管理传输期限，基线控制器为子进程设期限并强制回收超时进程。

文本采用严格 UTF-8 JSON Lines，标签必须使用下例的 ASCII 字面量。每行以 LF 结束。布尔、浮点、BOM、额外字段和空行均会被拒绝。公理按输入次序编号，随后为派生步骤。子句文字为绝对值 1 至 2²⁰ 的整数，严格升序，无重复或互补文字。左前件含正 pivot，右前件含负 pivot，两前件不同且必须早于当前步骤。删除对应 pivot 后合并去重，声明子句必须与结果相同。公理非空，每条派生都须通过检查。

```jsonl
["proof",2,1,3]
["axiom",1,[1]]
["axiom",2,[-1]]
["resolve",3,1,2,1,[]]
```

文本行限 16 KiB（含 LF）、两层数组、512 个词法令牌（标点计入，空白不计）及每个整数十位数字。二进制子句宽度上限为 256。宽度接近上限的二进制记录可能超过文本令牌限额，`decode` 会在发布前拒绝这样的输出。二进制线格式参见 [FORMAT.md](FORMAT.md)。

库入口为 `Proof(axioms, steps, final)`、`Step(left, right, pivot, clause)`、`encode(proof, sink)`、`Decoder()` 和 `slice_proof(proof, id)`。容器和子句使用元组。`feed` 可在任意字节边界分段，`finish()` 在调用方确认 EOF 后交付不可变证书。完成或首次失败后实例终止，`reset()` 后可复用。独立实例可交错使用。编码支持短写，接收者发生 I/O 错误时调用者需作废该次输出。

逻辑活跃预算为每条 `16 + 4 × 宽度` 字节之和，限 8 MiB。公理保存为文字元组，步骤使用带槽的不可变对象，各持有一次声明子句。ID 直接索引公理或步骤，切片整数索引和依赖栈受记录和边数约束，切片重用文字元组。Python 元组、整数和解释器也占用内存，进程峰值 RSS 另行实测。归结在比较前扣两前件及声明的文字数，累计限 2²²；比较采用线性合并。单次传输至多 64 KiB。

写命令在调用方控制的本地普通目录中，以稳定锁文件协调同目标的合作进程。忙时立即失败。`.rpb1-` 为保留文件名前缀。持锁进程检查目标类型、输入 inode 及遗留暂存的属主、模式和链接数，然后独占创建同目录暂存。发布顺序为写入、同步暂存、原子替换、同步目录。替换前失败保留原目标，强杀遗留暂存可在重跑时清理。若报告 `publication_uncertain`，替换已发生但目录同步失败，可用 `verify` 或先重新编码再比较目标字节来核验。以上依赖本地文件系统的锁、替换与同步语义，以及目录内进程遵守锁约定。

```sh
python3 -B -m unittest discover -s tests
python3 -B tools/verify_baseline.py --report-dir "$(mktemp -d)"
```

基线离线编译检查、运行全量测试，并用两个独立进程处理正式混合负载。测试以私有同步栅栏在暂存同步完成后强杀进程。最终 JSON 行包含输入摘要、测试日志、各轮计时和 worker 的进程生命周期峰值 RSS。输出位置由参数指定，缺省使用自动清理的临时目录。
