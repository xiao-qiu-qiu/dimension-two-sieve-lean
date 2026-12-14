# A Lower Sieve in Dimension Two at Level 4.210 (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF](paper/dimension_two_sieve_paper.pdf) · [中文论文 PDF](paper/dimension_two_sieve_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional **Lean 4.36.0** formalization, kernel-verified dual certificate, and self-contained manuscript proving a **dimension-two lower sieve bound at level $z^{4.210}$** (improving on the classical Diamond–Halberstam–Richert lower sieve threshold $\beta_2 = 4.266450\ldots$), together with **logarithm-free $O(k^{4.210})$ covering bounds** for two forbidden classes per odd prime and for **Martin's ideal avoidance problem uniformly across all quadratic number fields** (both real and imaginary).

---

## Main Results

1. **Dimension-Two Lower Sieve at Level $4.210$ (`TwoSieve.lower_sieve_4210`):** Under a two-sided dimension-two local density hypothesis (`Balanced B z g`) and a $3^{\omega(d)}$-weighted remainder bound up to $Y = z^{4.210}$, uniformly in all finite nonnegative weighted samples,
   $$\liminf \frac{S(z)}{A X V(z)} \ge \frac{1}{50{,}000}, \qquad A = 8 e^{2\gamma}.$$
2. **Two-Class Covering Bound (`TwoSieve.two_class_cover_4210`):** There exists an absolute constant $C$ such that at most $k \ge 1$ distinct primes, forbidding at most $2$ residue classes per odd prime and at most $1$ class at $p = 2$, cannot completely cover more than $C k^{4.210}$ consecutive integers.
3. **Uniform Quadratic Field Ideal Avoidance (`TwoSieve.martin_4210`):** There exists an absolute constant $D$ such that for **every quadratic number field** $K$ (`Module.finrank ℚ K = 2`, real or imaginary), every nonzero ideal $\mathfrak{a} \subset \mathcal{O}_K$, and every $\alpha \in \mathcal{O}_K$ satisfying Martin's admissibility condition at $p = 2$, every closed real interval $[x, y]$ of length at least $D\big(1 + \omega(N\mathfrak{a})\big)^{4.210}$ contains an integer $n$ with $\mathfrak{a} + (\alpha + n)\mathcal{O}_K = \mathcal{O}_K$.

### Comparison with Prior Literature

| Reference | Context | Exponent / Threshold | Formalization |
|---|---|---|---|
| Diamond–Halberstam–Richert (DHR) | Dimension-2 lower sieve limit $\beta_2$ | `4.266450...` | Paper + tables |
| D. E. Martin (IMRN 2023, Prop. 3.2) | Imaginary quadratic ideal covering | `4.27` | Paper |
| **This repository** | **Two-sided dim-2 sieve + all quadratic fields** | **`4.210` (no log factor)** | **Lean 4.36.0 (`decide +kernel`)** |

---

## Top-Level Formal Statements

In [`lean/src/Main.lean`](lean/src/Main.lean), all three theorems are exported in namespace `TwoSieve`. In particular, `TwoSieve.two_class_cover_4210` uses zero custom definitions:

```lean
theorem two_class_cover_4210 :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k →
    ∀ bad : ℕ → Finset ℤ, (∀ p ∈ P, (bad p).card ≤ if p = 2 then 1 else 2) →
    ∀ (a : ℤ) (m : ℕ),
      (∀ n : ℤ, a ≤ n → n < a + m → ∃ p ∈ P, ∃ b ∈ bad p, n ≡ b [ZMOD (p : ℤ)]) →
      (m : ℝ) ≤ C * (k : ℝ) ^ (421/100 : ℝ)
```

In `TwoSieve.martin_4210`, the only project-defined predicate is `TwoSieve.Martin.Admissible` ([`lean/src/Ideal.lean`](lean/src/Ideal.lean)), which rules out the exact local parity obstruction where $(2)$ splits as $PQ$ ($P \ne Q$), $(2) \mid \mathfrak{a}$, and $(2, \alpha) = P$.

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

> **Runtime Note:** Because all **1,080,000 fine-grid steps**, **58,001 coarse points**, and **34 rounds (13,493 trial rows)** are verified directly inside Lean's default kernel (via `decide +kernel`, never `native_decide`), a full single-core `leanchecker --from-export` replay takes **~80 minutes** (not hung!). You can verify the SHA-256, axiom closure, and exported types in **~10 seconds** first using `--inspect-only` and `check-export-types.py`.

Download **`TwoSieve-4.36.0-offline.zip`** (142.6 MB) from the **GitHub Release (`v1.0.0`)** assets, unzip it to a clean directory, and run with official **Lean 4.36.0** and Python 3:

```bash
# Step 1 (~10 seconds): verify SHA-256, 3 targets, 3 standard axioms, and exact 421/100 exponents
python -B Replay-TwoSieve.py --inspect-only
python -B check-export-types.py two-sieve-export.jsonl

# Step 2 (~80 minutes single-core): full empty-environment Lean 4.36.0 kernel replay
python -B Replay-TwoSieve.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA256 08f6eb19e688f73aa97382ff75a971dfc7da04c23625ee92702d1c39dfb78044`
- `681479991 bytes, 58367 theorem entries`
- `Targets TwoSieve.lower_sieve_4210, TwoSieve.two_class_cover_4210, TwoSieve.martin_4210`
- `Axioms Classical.choice, Quot.sound, propext`
- `Lean default kernel accepts the solution`

Independent fast C++/Python 11-round integer verification is also included in [`cert/`](cert/) (`python3 RConstant.py`, `g++ -O3 -std=c++17 -ftrapv Dual.cpp -o Dual && ./Dual`).

---

## Verification Summary & Repository Layout

- **Whole-corpus audit**: 177 modules rebuilt cleanly from scratch, 24,343 declarations, 6,611 theorems; zero `sorry`, zero `native_decide`, zero custom axioms; axiom union strictly `propext`, `Classical.choice`, `Quot.sound`.
- **In-kernel certificate**: $R = 40{,}000$, 1,080,000 fine steps, 58,001 coarse points, 34 rounds (454 groups, 13,493 trial rows), kernel-verified value $20{,}062{,}851 / 10^{12} > 1/50{,}000$ (margin $62{,}851 / 10^{12}$).
- **Minimal external dependencies**: Only Mathlib plus a single elementary Mertens lemma (rebuilt independently from Mathlib); **no Siegel theorem** is used anywhere.
- **Note on large data tables**: The 139 core logic `.lean` files (`0.86 MB`) are tracked directly in `lean/src/`; the 38 generated integer-table data files (`GridFullData.lean`, `Row00Data.lean`–`Row33Data.lean`, 103 MB uncompressed) are bundled in `TwoSieve-4.36.0-CertData-Sources.zip` on Release `v1.0.0` to keep `git clone` fast.

---

## Scope and Honest Boundaries

1. **Comparison scope**: `4.210` strictly improves on the DHR lower-sieve threshold `4.266450...` under two-sided local dimension-two density (`Balanced`) and $3^{\omega(d)}$-weighted remainders; it is not claimed to be optimal over all conceivable sieves.
2. **Not a twin-prime gap theorem**: Corollary 2 and `two_class_cover_4210` bound local residue-class coverings; they do not give gaps between actual twin primes.
3. **Peer review**: Lean kernel verification guarantees logical soundness from the three standard axioms; external mathematical peer review and priority checks remain open and welcome.

---

## AI Contribution Statement & Acknowledgements

> This work was conducted through human–AI collaboration. The core mathematical proof, dual certificate design, and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex). **Gemini 4 Neon** (via Antigravity) assisted with independent top-level statement/axiom auditing, verification-kit packaging, manuscript editing, the Chinese edition, and repository organization. The human author was responsible for problem selection, research direction, workflow orchestration, coordination of independent verification, academic integrity review, and manuscript preparation, and assumes responsibility for the published results.

**Upstream & Community Acknowledgements:**
- **Lean 4.36.0** and **Mathlib** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- Elementary Mertens lemma (`WeightedTorusJets.Mertens.prime_log_div_bounded_error`) from the locked [Goldbach proof repository](https://github.com/CGandGameEngineLearner/goldbach-proofs) (commit `db8f5430ed530c5e27ef5c3cd4e66cd443203cff`), adapted from `PrimeNumberTheoremAnd` (`IEANTN/Mertens.lean`, commit `c39a7511...`) and Sushaan Kandukoori's `erdos-straus-lean` (commit `f6c99eaa...`), all Apache-2.0 licensed.
