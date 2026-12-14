# 维数二下界筛限 4.210 与双禁类覆盖（Lean 4 无条件形式化）

> [English README](README.md) · [中文论文 PDF](paper/dimension_two_sieve_paper_zh.pdf) · [英文论文 PDF](paper/dimension_two_sieve_paper.pdf) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md)

本仓库包含**维数二下界筛限 4.210**（严格打破 Diamond–Halberstam–Richert 经典筛限 `4.266450...`）、**整数双禁类无对数因子覆盖界 $O(k^{4.210})$** 以及**全体二次数域（实二次 + 虚二次）统一 Martin 理想避开界 $O((1+k)^{4.210})$** 的 **Lean 4.36.0 无条件形式化证明**、**全内核实算对偶证书**、中英双语论文与离线内核回放工具。

---

## 核心定理

1. **维数二下界筛限 4.210（`TwoSieve.lower_sieve_4210`）：** 在双向局部维数二假设（`Balanced B z g`）与带 $3^{\omega(d)}$ 权重的余项假设（至水平 $z^{4.210}$）下，对一切有限非负样本一致给出
   $$\liminf \frac{S(z)}{A X V(z)} \ge \frac{1}{50{,}000}, \qquad A = 8 e^{2\gamma}.$$
2. **双禁类覆盖上界（`TwoSieve.two_class_cover_4210`）：** 存在绝对常数 $C$，使用至多 $k \ge 1$ 个不同素数（每个奇素数最多禁 2 类，素数 2 最多禁 1 类），完全覆盖的连续整数长度至多 $C k^{4.210}$（无额外对数因子）。
3. **全体二次数域统一 Martin 理想避开界（`TwoSieve.martin_4210`）：** 存在绝对常数 $D$，对**所有二次数域**（实二次与虚二次统一覆盖，`Module.finrank ℚ K = 2`）、任意非零整理想 $\mathfrak{a}$ 与满足 Martin 在素数 2 处容许条件的 $\alpha \in \mathcal{O}_K$，每个长度 $\ge D(1 + \omega(N\mathfrak{a}))^{4.210}$ 的闭实区间必含整数 $n$ 满足 $\mathfrak{a} + (\alpha + n)\mathcal{O}_K = \mathcal{O}_K$（严格改进 Martin 2023 的指数 `4.27`）。

---

## 全内核实算证书与最小上游依赖

- **几乎零外部依赖、不用 Siegel 定理**：除 Mathlib 外，全项目唯一外部导入仅为锁定版 Goldbach 证明仓中的一条初等 Mertens 引理（并已从 Mathlib 独立复编核对）。
- **零 `native_decide` 硬算认证**：1,080,000 步细网格（$R = 40{,}000$）、58,001 个粗点以及 34 轮共 454 组 13,493 个试验行全部通过 Lean 默认内核的 `decide +kernel` 严格归约认证，核得 $20{,}062{,}851 / 10^{12} > 1/50{,}000$（正余量 $62{,}851 / 10^{12}$）。
- **全量审计**：177 个模块、24,343 条声明、6,611 条定理；零 `sorry`、零自设公理，传递公理并集严格等于 `propext`、`Classical.choice`、`Quot.sound`。

---

## 离线内核复验（无需 Mathlib / Lake）

> **重要耗时提醒**：由于 108 万步细网格与 34 轮对偶证书全部在 Lean 默认内核中实时归约，完整单核 `leanchecker --from-export` 重放耗时约 **80 分钟**（并非卡死！）。建议先用 `--inspect-only` 与 `check-export-types.py` 在 **10 秒内**完成 SHA-256、公理表与指数表达式核查，再挂后台运行完整内核回放。

从本仓库 **GitHub Release (`v1.0.0`)** 下载 142.6 MB 离线包 `TwoSieve-4.36.0-offline.zip`，解压后使用官方 **Lean 4.36.0** 与 Python 3 运行：

```bash
# 第一步（约 10 秒）：核对 SHA-256、3 条目标、3 条标准公理与精确 421/100 指数
python -B Replay-TwoSieve.py --inspect-only
python -B check-export-types.py two-sieve-export.jsonl

# 第二步（单核约 80 分钟）：空环境完整内核重放
python -B Replay-TwoSieve.py --bin /path/to/lean-4.36.0/bin
```

预期退出码 `0`，SHA-256 精确匹配 `08f6eb19e688f73aa97382ff75a971dfc7da04c23625ee92702d1c39dfb78044`，且输出 `Lean default kernel accepts the solution`。另附 [`cert/`](cert/) 目录中的独立 C++/Python 11 轮大整数验证代码（秒级出结果）。

*(注：为保持 `git clone` 轻盈，139 份核心逻辑源码直接置于 `lean/src/`，其余 38 份约 103 MB 生成整数表 `.lean` 数据文件打包在 Release `v1.0.0` 的 `TwoSieve-4.36.0-CertData-Sources.zip` 中。)*

---

## AI 贡献声明与致谢

> 本研究采用人机协作的研究模式。核心数学证明、对偶证书构造与 Lean 4 形式化主要由 AI 系统（GPT-6.3-Astra，经由 Dots 与 Codex）完成（*developed primarily by AI systems*）；**Gemini 4 Neon**（Antigravity）协助完成了顶层声明与公理独立审查、离线复验包与指南整理、英文定稿修订、中文论文编校及开源仓库构建。人类作者负责选题、研究方向引导、工作流编排、独立复验组织、学术规范审查与论文整理，并对最终发表成果承担责任。

特别致谢 Lean 4、Mathlib、[Goldbach 证明仓](https://github.com/CGandGameEngineLearner/goldbach-proofs)、`PrimeNumberTheoremAnd` 与 Sushaan Kandukoori 的 `erdos-straus-lean`（提供初等 Mertens 引理，均为 Apache-2.0 协议）。
