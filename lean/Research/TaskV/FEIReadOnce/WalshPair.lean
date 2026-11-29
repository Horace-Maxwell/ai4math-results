import Research.TaskV.FEIReadOnce.Challenge

namespace Fei.ReadOnceDrop
open Finset

variable {n : ℕ}

/-- Embed a frequency or a point with the distinguished coordinate absent. -/
abbrev withoutCoord (i : Fin (n+1)) (s : Cube n) : Cube (n+1) :=
  s.map i.succAboveEmb

private theorem coord_absent (i : Fin (n+1)) (s : Cube n) : i ∉ withoutCoord i s := by
  simp [withoutCoord, mem_map, Fin.succAbove_ne]

/-- The same split applies to both the point sum and the frequency sum. -/
theorem sum_cube_split (i : Fin (n+1)) (g : Cube (n+1) → ℝ) :
    ∑ t, g t = (∑ s : Cube n, g (withoutCoord i s)) +
      ∑ s : Cube n, g (insert i (withoutCoord i s)) := by
  classical
  let e := i.succAboveEmb
  have hm : (univ.map (mapEmbedding e).toEmbedding : Finset (Cube (n+1))) =
      (univ.map e).powerset := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨s, _, rfl⟩ := mem_map.mp ht
      exact mem_powerset.mpr (map_subset_map.mpr (subset_univ s))
    · simp [Cube]
  rw [← powerset_univ, Fin.univ_succAbove n i, cons_eq_insert,
      sum_powerset_insert (coord_absent i univ), ← hm, sum_map, sum_map]
  rfl

private theorem character_lift (i : Fin (n+1)) (s x : Cube n) :
    character (withoutCoord i s) (withoutCoord i x) = character s x := by
  simp [character, withoutCoord, prod_map]

private theorem character_insert_lift (i : Fin (n+1)) (s x : Cube n) :
    character (insert i (withoutCoord i s)) (withoutCoord i x) = character s x := by
  simp [character, withoutCoord, prod_map, Fin.succAbove_ne]

private theorem character_at_insert (i : Fin (n+1)) (t : Cube (n+1)) (x : Cube n) :
    character t (insert i (withoutCoord i x)) =
      (if i ∈ t then -1 else 1) * character t (withoutCoord i x) := by
  simp [character, prod_insert (coord_absent i x)]

/-- The coefficients of the two restrictions are the sum and difference of the paired coefficients. -/
theorem coeff_fixCoord_pair (f : Cube (n+1) → Bool) (i : Fin (n+1)) (s : Cube n) :
    let a := coeff f (withoutCoord i s)
    let b := coeff f (insert i (withoutCoord i s))
    coeff (fixCoord f i false) s = a + b ∧ coeff (fixCoord f i true) s = a - b := by
  dsimp only
  unfold coeff
  rw [sum_cube_split i (fun x => value f x * character (withoutCoord i s) x),
      sum_cube_split i (fun x => value f x * character (insert i (withoutCoord i s)) x)]
  simp only [character_at_insert, character_lift, character_insert_lift,
    ite_eq_right (coord_absent i s), mem_insert_self, ite_true, one_mul, neg_one_mul,
    mul_neg, sum_neg_distrib, pow_succ]
  have h0 (x : Cube n) : value (fixCoord f i false) x = value f (withoutCoord i x) := rfl
  have h1 (x : Cube n) : value (fixCoord f i true) x = value f (insert i (withoutCoord i x)) := rfl
  simp only [h0, h1]
  constructor <;> ring

/-- Half the negative of a single natural-log spectral entropy term.
    Mathlib's real logarithm satisfies `log x = log |x|`, also at zero. -/
noncomputable def logWeight (x : ℝ) : ℝ := x ^ 2 * Real.log x

noncomputable def dropKernel (u : ℝ) : ℝ :=
  logWeight (u+1) + logWeight (u-1) - 2 * logWeight u

private theorem logWeight_neg (x : ℝ) : logWeight (-x) = logWeight x := by
  simp [logWeight, Real.log_neg_eq_log]

private theorem logWeight_mul (b u : ℝ) :
    logWeight (b*u) = b^2 * logWeight u + u^2 * logWeight b := by
  by_cases hb : b = 0
  · simp [hb, logWeight]
  by_cases hu : u = 0
  · simp [hu, logWeight]
  rw [logWeight, Real.log_mul hb hu]
  unfold logWeight
  ring

private theorem dropKernel_abs (u : ℝ) : dropKernel |u| = dropKernel u := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  unfold dropKernel
  rw [show -u+1 = -(u-1) by ring, show -u-1 = -(u+1) by ring]
  simp only [logWeight_neg]
  ring

/-- Includes the zero-derivative case since it contributes zero to the full drop. -/
theorem pair_charge (a b : ℝ) :
    logWeight (a+b) + logWeight (a-b) - 2*logWeight a - 2*logWeight b =
      b^2 * dropKernel |a/b| := by
  by_cases hb : b = 0
  · simp [hb, logWeight]
    ring
  rw [dropKernel_abs]
  generalize hu : a / b = u
  have ha : a = b*u := by rw [← hu]; field_simp
  rw [ha, show b*u+b = b*(u+1) by ring, show b*u-b = b*(u-1) by ring]
  simp only [logWeight_mul, dropKernel]
  ring

theorem influenceAt_eq_sum_pair (f : Cube (n+1) → Bool) (i : Fin (n+1)) :
    influenceAt f i = ∑ s : Cube n, (coeff f (insert i (withoutCoord i s)))^2 := by
  unfold influenceAt
  rw [sum_cube_split i]
  simp [mass]

private theorem entropyNatLog_eq {m : ℕ} (f : Cube m → Bool) :
    entropyNatLog f = ∑ s : Cube m, -2 * logWeight (coeff f s) := by
  unfold entropyNatLog
  apply sum_congr rfl
  intro s _
  rw [mass, Real.log_pow]
  unfold logWeight
  push_cast
  ring

/-- Full coordinate entropy drop expressed using only the original Walsh coefficients. -/
theorem drop_eq_sum_kernel (f : Cube (n+1) → Bool) (i : Fin (n+1)) :
    drop f i = ∑ s : Cube n,
      let a := coeff f (withoutCoord i s)
      let b := coeff f (insert i (withoutCoord i s))
      b^2 * dropKernel |a/b| := by
  unfold drop
  simp only [entropyNatLog_eq]
  rw [sum_cube_split i (fun t => -2 * logWeight (coeff f t))]
  simp only [← sum_add_distrib, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  obtain ⟨hp, hm⟩ := coeff_fixCoord_pair f i s
  rw [hp, hm, ← pair_charge]
  ring

/-- At a relevant coordinate these squared coefficients give probability weights,
    and their kernel average is exactly the normalized drop. -/
theorem normalized_drop (f : Cube (n+1) → Bool) (i : Fin (n+1))
    (hi : 0 < influenceAt f i) :
    (∑ s : Cube n, (coeff f (insert i (withoutCoord i s)))^2 / influenceAt f i) = 1 ∧
    drop f i / influenceAt f i = ∑ s : Cube n,
      let a := coeff f (withoutCoord i s)
      let b := coeff f (insert i (withoutCoord i s))
      (b^2 / influenceAt f i) * dropKernel |a/b| := by
  constructor
  · rw [← sum_div, ← influenceAt_eq_sum_pair, div_self hi.ne']
  · dsimp only
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div, drop_eq_sum_kernel]

end Fei.ReadOnceDrop


