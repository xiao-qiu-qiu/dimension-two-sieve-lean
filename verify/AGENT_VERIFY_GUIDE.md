# TwoSieve（维数二筛限 4.210）独立复验指南（AI Agent / 人工通用）

> **给人类朋友的懒人用法**：把本压缩包解压后，直接让你的 AI Agent（Codex / Claude Code / Antigravity / Cursor 等）读取本目录，然后复制下面这段发给它：
>
> ```text
> 请严格按照本目录下的 AGENT_VERIFY_GUIDE.md，对这份「维数二筛限 4.210（TwoSieve）」的 Lean 4.36.0 证明做一次彻底的独立复验：
> 1. 校验文件 SHA-256 并解压离线内核证明包 TwoSieve-4.36.0-offline.zip；
> 2. 先在 10 秒内用 Replay-TwoSieve.py --inspect-only 和 check-export-types.py 核对哈希、公理表和精确 421/100 指数；
> 3. 再用官方 Lean 4.36.0 的 leanchecker 在清空 LEAN_PATH 的空目录里跑完整内核回放（注意：因为 108 万步网格与 34 轮对偶证书全在内核实时归约，单核需约 60–90 分钟，请耐心等完不要误杀！）；
> 4. 等待期间逐行审查 Main.lean、Statement.lean、Ideal.lean、Replay-TwoSieve.py 和 check-export-types.py，并可选编译运行 cert/Dual.cpp 复核 11 轮独立大整数计算；
> 5. 最后按指南末尾的模板给我输出一份客观、挑剔的独立核验报告。
> ```

---

## ⚠️ 重要耗时提示（必读！）

与其他只需几分钟的导出包不同，本项目把 **1,080,000 步细网格递推、58,001 个粗点表和 34 轮共 13,493 个对偶试验行** 全部放进了 Lean 4 默认内核的 `decide +kernel`（绝不使用不安全的 `native_decide`）中实时归约验证。因此：
- **快速结构/哈希/公理/类型预检**（`--inspect-only` + `check-export-types.py`）：仅需 **~10 秒**；
- **完整 `leanchecker --from-export` 内核重放**：单核耗时约 **60–90 分钟**（作者本机实测 80 分钟），CPU 持续占满 1 个核心、内存约 4–8 GiB，**长时间无输出属于正常计算，切勿误判卡死提前中断！**

---

## 给 AI Agent 的执行规范

你的任务是扮演**极度挑剔的独立第三方审稿人**，独立核验这份宣称在 **Lean 4.36.0** 中无条件证明了：
- 维数二下界筛限 `4.210`（`TwoSieve.lower_sieve_4210`，严格低于 DHR `4.266450...`）；
- 双禁类覆盖 $m \le C k^{4.210}$（`TwoSieve.two_class_cover_4210`）；
- 全体二次数域统一 Martin 理想避开界 $D(1 + \omega(N\mathfrak{a}))^{4.210}$（`TwoSieve.martin_4210`）；

的形式化证明。**不要轻信现成日志，必须亲手跑命令并亲眼审查顶层源码。**

整个离线内核核验只需 **Python 3** 和 **Lean 4.36.0**，**不需要**下载 Mathlib 或 Lake 缓存。

---

### 阶段 1：校验文件完整性并解压离线包

1. 对照目录中的 `SHA256SUMS.txt` 校验 `TwoSieve-4.36.0-offline.zip` 的 SHA-256：
   - 预期值：`c44a4b8b0205a6d2ebc1b3e025a2a802a434cb509210b6b764f319822a80c821`
2. 解压到新建干净子目录 `twosieve_verify/`（解压出的 `two-sieve-export.jsonl` 约 **681.5 MB**，请确保至少有 2 GB 磁盘空间）：
   - **Windows PowerShell**：
     ```powershell
     Expand-Archive -Path .\TwoSieve-4.36.0-offline.zip -DestinationPath .\twosieve_verify -Force
     ```
   - **macOS / Linux**：
     ```bash
     unzip -o TwoSieve-4.36.0-offline.zip -d twosieve_verify
     ```

---

### 阶段 2：准备官方 Lean 4.36.0 工具链（仅需 `leanchecker`）

导出文件使用 **Lean 4.36.0（export format 3.1.0）**，必须用同版本 `leanchecker`：
1. 若已有 Lean 4.36.0，检查 `lean --version` 与 `leanchecker --help`。
2. 若装有 `elan`：`elan toolchain install leanprover/lean4:v4.36.0`。
3. 否则从 `https://github.com/leanprover/lean4/releases/tag/v4.36.0` 下载官方发布包解压。

---

### 阶段 3：审计脚本 + 秒级预检 + 完整空环境内核回放

1. **先通读 `twosieve_verify/Replay-TwoSieve.py` 与 `twosieve_verify/check-export-types.py`**（纯 Python 标准库），确认：
   - `Replay-TwoSieve.py` 严格校验 `two-sieve-export.jsonl` SHA-256、三条目标存在证明项、公理集合严格限于 `propext`、`Classical.choice`、`Quot.sound` 且无 `isUnsafe` 公理，并删除 `LEAN_PATH` 在空临时目录调用 `leanchecker --from-export`；
   - `check-export-types.py` 直接解析导出 AST 里的实数指数（验证确为 `421/100` 与 `1/50000`）和依赖链。
2. **先运行秒级预检**：
   ```bash
   cd twosieve_verify
   python -B Replay-TwoSieve.py --inspect-only
   python -B check-export-types.py two-sieve-export.jsonl
   ```
3. **启动完整空环境内核回放**（单核约 **60–90 分钟**，建议挂后台并在等待期间完成阶段 4 审查）：
   ```bash
   python -B Replay-TwoSieve.py --bin <LEAN_436_BIN>
   ```
4. **必须亲自确认的通过标准**：
   - 退出码 **`0`**；
   - `SHA256 08f6eb19e688f73aa97382ff75a971dfc7da04c23625ee92702d1c39dfb78044`；
   - `681479991 bytes, 58367 theorem entries`；
   - `Targets TwoSieve.lower_sieve_4210, TwoSieve.two_class_cover_4210, TwoSieve.martin_4210`；
   - `Axioms Classical.choice, Quot.sound, propext`；
   - `Lean default kernel accepts the solution`。

---

### 阶段 4：最核心的“防偷换概念”审查（不可跳过！）

请逐行阅读本目录下的 `Main.lean`、`Statement.lean` 与 `Ideal.lean`（以及包内的 `Audit.log`），核死下面 **6 条清单**：

1. **零自定义包装的双禁类覆盖（`TwoSieve.two_class_cover_4210`）**：确认量词为 `∃ C, ∀ k ≥ 1, ∀ P : Finset ℕ, ... P.card ≤ k → ∀ bad, (∀ p ∈ P, (bad p).card ≤ if p = 2 then 1 else 2) → ∀ a m, ... → (m : ℝ) ≤ C * k ^ (421/100)`，无任何隐藏假设或额外对数因子。
2. **维数二筛假设核对（`TwoSieve.lower_sieve_4210` & `Statement.lean`）**：
   - 确认 `Balanced B z g` 确为双向局部维数二条件 `|∑_{p<u} g(p) log p - 2 log u| ≤ B` 与 `0 ≤ g p ≤ min (B/p) (1 - 1/B)`；
   - 确认 `remainder` 确为 `∑ d ∈ D, 3 ^ d.card * |r d|`（带 $3^{\omega(d)}$ 权重）；
   - 确认 `moduli` 截断为 `∏ p ∈ d, p < z ^ (421/100)`，归一化常数 `A = 8 * exp (2 * eulerMascheroniConstant)`，系数 `1/50000 - ε`。
3. **Martin 容许条件精确核对（`Ideal.lean`）**：确认 `TwoSieve.martin_4210` 对所有 `Module.finrank ℚ K = 2`（实二次 + 虚二次）成立，常数 `D` 在数域 `K` 与理想 `a` 之前选取；且 `Martin.Admissible a α` 确为「若 `(2) ∣ a`，则不存在两个不同素理想 `P ≠ Q` 使 `(2) = P * Q` 且 `(2, α) = P`」，恰好只排除奇偶全被覆盖的唯一平凡障碍。
4. **验证无 `native_decide` 偷鸡**：确认公理表不含 `Lean.ofReduceBool` 或 `Lean.trustCompiler`（仅标准三公理）。
5. **交叉核对导出表达式**：用 `check-export-types.py` 确认导出 JSONL 里的三条定理指数确为 `421/100`、系数确为 `1/50000`。
6. **（可选）独立 C++/Python 复算 11 轮证书**：运行 `cert/RConstant.py` 与 `g++ -O3 -std=c++17 -ftrapv cert/Dual.cpp -o Dual && ./Dual`，验证独立 11 轮大整数计算在第 10 轮给出 `21828000 / 10^12 > 20000000 / 10^12`。

---

## 建议 Agent 输出的独立核验报告模板

1. **验证结论**（通过 / 存疑 / 失败，一句话定性）
2. **运行环境**（操作系统、CPU、Lean 精确版本、Python 版本、内核回放实际耗时）
3. **离线内核回放实测结果**（实测 SHA-256、定理数、公理表、`check-export-types.py` 输出、`leanchecker` 原样输出与退出码）
4. **防作弊 6 项审查结果**（逐项打钩并引用文件与行号）
5. **论文与边界核对**（确认论文声明、双向维数假设与非双生素数间隔界边界均诚实准确）
