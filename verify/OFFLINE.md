# 维数二筛 4.210 离线复验

在解压目录使用 Lean 4.36.0。`two-sieve-export.jsonl` 包含三个证明及其传递依赖。`Main.lean` 展示原始声明，`Audit.log` 列出 Lean 展开的类型、相关定义和公理。`WholeAudit.log` 记录项目全部 177 个模块的公理审计。复验入口使用 JSONL。

```powershell
python -B Replay-TwoSieve.py
```

若 `leanchecker` 位于其他目录，用 `--bin` 指定 Lean 4.36.0 的 `bin` 目录。脚本核对 SHA-256、版本、目标及公理，移除子进程的 `LEAN_PATH`，在空临时目录中执行 `leanchecker --from-export`。以退出码 0 及 `Lean default kernel accepts the solution` 为成功标志。也可直接使用下列命令。

```powershell
leanchecker --from-export two-sieve-export.jsonl
```

`python -B check-export-types.py two-sieve-export.jsonl` 另查导出表达式中三个实数幂的指数、主定理系数和两条应用的直接依赖。

## 三条结论

- `TwoSieve.lower_sieve_4210` 对双向局部维数为二、余项满足原稿加权条件的有限非负样本，统一给出水平 $z^{421/100}$ 下 $S(z)/(AXV(z))$ 的下极限至少 $1/50000$，其中 $A=8e^{2\gamma}$。
- `TwoSieve.two_class_cover_4210` 对至多 $k\ge1$ 个素数，每个奇素数至多禁两类、2 至多禁一类，完全覆盖的连续整数个数至多为 $C k^{421/100}$。
- `TwoSieve.martin_4210` 对二次数域的非零整理想，令 $k$ 为绝对范数的不同有理素因子数。满足 Martin 在 2 处限制时，每个长度至少为 $D(1+k)^{421/100}$ 的闭实区间中都有整数 $n$ 使 $\mathfrak a+(\alpha+n)=\mathcal O_K$。常数对域统一。

## 来源

数学输入为 *A lower sieve in dimension two by charging exact single hits* 及配套对偶推导和整数证书。本次 Lean 形式化由 AI 系统完成。Lean 证书使用 $R=40000$，34 轮末值为 $20062851/10^{12}$。

Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 随证明导出所需声明。上游 Apache 2.0 许可见 `LICENSE-Apache-2.0.txt`。

素数加权和使用 `WeightedTorusJets.Mertens.prime_log_div_bounded_error`。依照上游模块的来源记录，该部分出自 Goldbach `5a7853e`，改编自 `PrimeNumberTheoremAnd` 的 `IEANTN/Mertens.lean`，版本 `c39a751132c88b6e8080b74c74023fd95b3d8be0`。同一模块的倒数和与素数乘积部分注明来自 Sushaan Kandukoori 的 `erdos-straus-lean`，版本 `f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660`。两项来源均采用 Apache 2.0。
