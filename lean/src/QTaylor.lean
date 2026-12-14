import QInterpolation

namespace TwoSieve
open MeasureTheory Set

variable {μ : Measure ℝ}

private theorem tangent_lower {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : HasDerivAt f v x) :
    v * (y-x) ≤ f y - f x := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := hf.le_slope_of_hasDerivAt hx hy h hd
    rwa [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
  · simp
  · have hs := hf.slope_le_of_hasDerivAt hy hx h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

theorem Law.q_taylor (h : Law μ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |q μ y - q μ x - deriv (q μ) x * (y-x)| ≤ 2*(y-x)^2 := by
  have hd : HasDerivAt (fun z : ℝ => 2*z^2) (4*x) x := by
    convert ((hasDerivAt_id' x).pow 2).const_mul 2 using 1
    ring
  have hs (s : ℝ) (hs : |s| ≤ 1) :=
    tangent_lower (q_convex_shift h s hs) hx hy (hd.add ((h.q_hasDerivAt x).const_mul s))
  rw [abs_le]
  constructor
  · linarith only [hs 1 (by norm_num)]
  · linarith only [hs (-1) (by norm_num)]

theorem Law.q_lipschitz (h : Law μ) (x y : ℝ) : |q μ y - q μ x| ≤ 11*|y-x| := by
  have hle (a b : ℝ) (ha : a < b) : |q μ b - q μ a| ≤ 11*|b-a| := by
    obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope (q μ) (deriv (q μ)) ha
      h.q_continuous.continuousOn (fun z _ => h.q_hasDerivAt z)
    have hh := h.q_deriv_bound c
    rwa [he, abs_div, div_le_iff₀ (abs_pos.mpr (sub_pos.mpr ha).ne')] at hh
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact hle _ _ hxy
  · simp
  · rw [abs_sub_comm, abs_sub_comm y]
    exact hle _ _ hxy

end TwoSieve
