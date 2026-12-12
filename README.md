# resolution-proof-blocks

RPB1 是离线 SAT 工具可用的自有归结证书格式。组件以 Python 3.11 标准库实现，验证结论以包内 CNF 为前提。调用方需确认内嵌公理与待证明公式的一致性。切片只保留指定子句的传递依赖，切片公理是原 CNF 的子集。子集不可满足时，加入其他公理也不可能产生满足赋值。

```sh
python3 -B -m resolution_proof_blocks encode proof.jsonl -o proof.rpb
python3 -B -m resolution_proof_blocks verify proof.rpb
python3 -B -m resolution_proof_blocks decode proof.rpb -o roundtrip.jsonl
python3 -B -m resolution_proof_blocks slice proof.rpb 3 -o slice.rpb
python3 -B -m resolution_proof_blocks handoff proof.rpb -o proof.h2 --slot 4352
python3 -B -m resolution_proof_blocks restore proof.h2 -o proof.rpb --slot 4352
```

`handoff` 把一份已完整验明的 RPB1 编码为可装入固定槽位（默认 4,352 字节，最大 32 MiB）
的自包含交接件；`restore` 仅凭交接件恢复出与原件逐字节一致的 RPB1。派生声明子句不进
交接件，由前件和 pivot 在接收端重算，再以规范化线格式编码，原件长度与 CRC 随件携带并
在发布前比对。交接格式见 [HANDOFF.md](HANDOFF.md)。两命令同样接受普通文件和 stdin
（`-`），成功摘要分别附 `handoff_bytes` 与 `rpb_bytes`。槽位不足报 `slot_budget`，与
输入内容非法（`magic`、`pivot`、`resolvent`、`reference` 等）明确区分。截断、尾随字节、
完整性错误、解压超限，以及完整性通过但归结或引用非法，都不会留下成功产物。

输入 `-` 从 stdin 读取，文件输入需为稳定的普通文件。写命令将数据写入指定文件。成功时 stdout 输出 `status`、`A`、`S`、`final`；最终 ID 指向实际推导出的空子句时状态为 `verified_unsat`，其余合法证明为 `incomplete`。失败时退出非零，stderr 给出错误类别，适用时附零基字节偏移。EOF 是成功条件，使用管道时写入端需关闭。CLI 从开始读取 stdin 起等待最多 90 秒。库的同步调用由调用者管理传输期限，基线控制器为子进程设期限并强制回收超时进程。

文本采用严格 UTF-8 JSON Lines，标签必须使用下例的 ASCII 字面量。每行以 LF 结束。布尔、浮点、BOM、额外字段和空行均会被拒绝。公理按输入次序编号，随后为派生步骤。子句文字为绝对值 1 至 2²⁰ 的整数，严格升序，无重复或互补文字。左前件含正 pivot，右前件含负 pivot，两前件不同且必须早于当前步骤。删除对应 pivot 后合并去重，声明子句必须与结果相同。公理非空，每条派生都须通过检查。

```jsonl
["proof",2,1,3]
["axiom",1,[1]]
["axiom",2,[-1]]
["resolve",3,1,2,1,[]]
```

文本行限 16 KiB（含 LF）、两层数组、512 个词法令牌（标点计入，空白不计）及每个整数十位数字。二进制子句宽度上限为 256。宽度接近上限的二进制记录可能超过文本令牌限额，`decode` 会在发布前拒绝这样的输出。二进制线格式参见 [FORMAT.md](FORMAT.md)。

库入口为 `Proof(axioms, steps, final)`、`Step(left, right, pivot, clause)`、`encode(proof, sink)`、`Decoder()` 和 `slice_proof(proof, id)`。交接入口为 `HandoffBuilder`、`HandoffReader`、`pack_semantic(proof)` 与 `unpack_semantic(payload)`。容器和子句使用元组。`feed` 可在任意字节边界分段，`finish()` 在调用方确认 EOF 后交付不可变证书。完成或首次失败后实例终止，`reset()` 后可复用。独立实例可交错使用。编码支持短写，接收者发生 I/O 错误时调用者需作废该次输出。

逻辑活跃预算为每条 `16 + 4 × 宽度` 字节之和，限 8 MiB。公理保存为文字元组，步骤使用带槽的不可变对象，各持有一次声明子句。ID 直接索引公理或步骤，切片整数索引和依赖栈受记录和边数约束，切片重用文字元组。Python 元组、整数和解释器也占用内存，进程峰值 RSS 另行实测。归结在比较前扣两前件及声明的文字数，累计限 2²²；比较采用线性合并。单次传输至多 64 KiB。

写命令在调用方控制的本地普通目录中，以稳定锁文件协调同目标的合作进程。忙时立即失败。`.rpb1-` 为保留文件名前缀。持锁进程检查目标类型、输入 inode 及遗留暂存的属主、模式和链接数，然后独占创建同目录暂存。发布顺序为写入、同步暂存、原子替换、同步目录。替换前失败保留原目标，强杀遗留暂存可在重跑时清理。若报告 `publication_uncertain`，替换已发生但目录同步失败，可用 `verify` 或先重新编码再比较目标字节来核验。以上依赖本地文件系统的锁、替换与同步语义，以及目录内进程遵守锁约定。

```sh
python3 -B -m unittest discover -s tests
python3 -B tools/verify_baseline.py --report-dir "$(mktemp -d)"
python3 -B tools/measure_handoff.py --report-dir "$(mktemp -d)"
```

基线离线编译检查、运行全量测试，并用两个独立进程处理正式混合负载。测试以私有同步栅栏在暂存同步完成后强杀进程。最终 JSON 行包含输入摘要、测试日志、各轮计时和 worker 的进程生命周期峰值 RSS。输出位置由参数指定，缺省使用自动清理的临时目录。

`measure_handoff.py` 用种子 52763 的全部 12 份基线证书（各 520 公理、516 步），在一轮预热后于全新目录独立重做三轮，逐份收发并逐字节对照，再从实际落盘文件抽查最终记录与第一条链在终点负单位归结前导出的正单位子句。报告以 36 份正式交接件中的最大实际字节数为准（固定 2 CPU、2048 MiB、128 PID 由离线运行器施加，工具记录观测到的 cgroup 限制并在不符时告警）。
