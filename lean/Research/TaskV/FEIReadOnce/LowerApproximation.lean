import Research.TaskV.FEIReadOnce.CutoffLimit

namespace Fei.ReadOnceDrop
open Set Filter MeasureTheory
open scoped Topology

/-- Interchanging a Walsh pair leaves its entropy charge unchanged. -/
theorem dropKernel_reciprocal {u : ℝ} (hu : 0 ≤ u) :
    dropKernel u = u^2 * dropKernel u⁻¹ := by
  have h := pair_charge 1 u
  have h' := pair_charge u 1
  rw [one_div, abs_of_nonneg (inv_nonneg.mpr hu)] at h
  rw [div_one, abs_of_nonneg hu, one_pow, one_mul] at h'
  have even : logWeight (1-u) = logWeight (u-1) := by
    have hneg (x : ℝ) : logWeight (-x) = logWeight x := by
      simp [logWeight, Real.log_neg_eq_log]
    exact (congrArg logWeight (show 1-u = -(u-1) by ring)).trans (hneg _)
  rw [even, add_comm 1 u] at h
  linarith

/-- In reciprocal coordinates the terminal charge is the difference quotient of F at zero. -/
theorem terminal_charge_limit :
    Tendsto (fun u : ℝ => dropKernel u / u) atTop (𝓝 0) := by
  have hd : HasDerivAt dropKernel 0 0 := by
    simpa only [kernelSlope_zero] using dropKernel_hasDeriv 0
  have h := hd.tendsto_slope_zero_right.comp tendsto_inv_atTop_nhdsGT_zero
  have h0 : dropKernel 0 = 0 := by norm_num [dropKernel, logWeight]
  apply (show Tendsto (fun u : ℝ => dropKernel u⁻¹ / u⁻¹) atTop (𝓝 0) by
    simpa [Function.comp_def, h0, div_eq_mul_inv, mul_comm] using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [dropKernel_reciprocal hu.le]
  field_simp

theorem diagonalIntegral_limit :
    Tendsto diagonalIntegral atTop (𝓝 (Real.pi^2/2)) := by
  have hu : Tendsto (fun m : ℝ => 1+2*m) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_id (α := ℝ))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
    change m ≤ 1+2*m
    linarith
  have h := diagonalCutoff_limit.sub (terminal_charge_limit.comp hu)
  simpa only [Function.comp_def, diagonalCutoff, pathKernel, add_sub_cancel_right, sub_zero] using h

/-- Every subcritical threshold is exceeded already on a bounded interval,
    with a positive margin for approximating its integral by a finite path. -/
theorem exists_finite_diagonal_margin {c : ℝ} (hc : c < Real.pi^2/2) :
    ∃ m : ℝ, 0 < m ∧ c < diagonalIntegral m := by
  obtain ⟨m, hm, h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (diagonalIntegral_limit.eventually (lt_mem_nhds hc))).exists
  exact ⟨m, hm, h⟩

private theorem kernel_one_tangent {u : ℝ} (hu : 1 ≤ u) :
    dropKernel u ≤ u * dropKernel 1 := by
  rcases hu.eq_or_lt with h | h
  · simp [← h]
  have hs := dropKernel_strictConcave.concaveOn.slope_le_of_hasDerivAt
    (show (1:ℝ) ∈ Ici 1 by simp) hu h (dropKernel_hasDeriv 1)
  rw [slope_def_field] at hs
  have h1 : kernelSlope 1 = dropKernel 1 := by
    norm_num [kernelSlope_one, dropKernel, logWeight]
  rw [h1] at hs
  linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hs]

/-- The tangent at one passes through the origin. Concavity then makes F(u)/u
    decrease on the whole radial integration interval. -/
theorem kernel_ratio_antitone : AntitoneOn (fun u : ℝ => dropKernel u / u) (Ici 1) := by
  intro a ha b hb hab
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rcases ha.eq_or_lt with rfl | h₁
  · simpa [div_le_iff₀ hb0, mul_comm] using kernel_one_tangent hb
  rcases hab.eq_or_lt with rfl | h₂
  · rfl
  have hs := dropKernel_strictConcave.concaveOn.slope_anti_adjacent
    (show (1:ℝ) ∈ Ici 1 by simp) hb h₁ h₂
  have ht : (dropKernel a - dropKernel 1)/(a-1) ≤ dropKernel a/a := by
    apply (div_le_div_iff₀ (sub_pos.mpr h₁) ha0).mpr
    linarith [kernel_one_tangent ha]
  have h := (div_le_div_iff₀ (sub_pos.mpr h₂) ha0).mp (hs.trans ht)
  apply (div_le_div_iff₀ hb0 ha0).mpr
  linarith

/-- Geometric left sums use exactly the successive masses of a path with pass
    probability 1/r and depth d. -/
noncomputable def geometricLowerSum (r : ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, dropKernel (r^j) * ((r^j)⁻¹-(r^(j+1))⁻¹)

private theorem kernel_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => dropKernel u / u^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply dropKernel_contDiff.continuous.continuousOn.div (continuous_pow 2).continuousOn
  intro u hu
  rw [uIcc_of_le hab] at hu
  exact pow_ne_zero _ (ha.trans_le hu.1).ne'

private theorem geometric_cell {r a : ℝ} (hr : 1 ≤ r) (ha : 1 ≤ a) :
    (∫ u in a..(a*r), dropKernel u / u^2) ≤
      r * (dropKernel a * (a⁻¹-(a*r)⁻¹)) := by
  have ha0 : 0 < a := by linarith
  have hab : a ≤ a*r := le_mul_of_one_le_right ha0.le hr
  let k := r * dropKernel a
  have nz (u : ℝ) (hu : u ∈ uIcc a (a*r)) : u ≠ 0 := by
    rw [uIcc_of_le hab] at hu
    exact (ha0.trans_le hu.1).ne'
  have hint : IntervalIntegrable (fun u : ℝ => k/u^2) volume a (a*r) :=
    (continuousOn_const.div (continuous_pow 2).continuousOn
      (fun u hu => pow_ne_zero _ (nz u hu))).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab (kernel_integrable ha0 hab) hint
    (fun u (hu : u ∈ Icc a (a*r)) => by
      apply div_le_div_of_nonneg_right _ (sq_nonneg u)
      have hu0 := ha0.trans_le hu.1
      have h := (div_le_div_iff₀ hu0 ha0).mp (kernel_ratio_antitone ha (ha.trans hu.1) hu.1)
      have h' := mul_le_mul_of_nonneg_left hu.2 (dropKernel_nonneg ha0.le)
      apply (le_of_mul_le_mul_right _ ha0)
      dsimp [k]
      linarith only [h,h'])
  have hd (u : ℝ) (hu : u ∈ uIcc a (a*r)) :
      HasDerivAt (fun x : ℝ => -k / x) (k/u^2) u := by
    convert (hasDerivAt_const u (-k)).div (hasDerivAt_id' u) (nz u hu) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint] at hmono
  convert hmono using 1
  dsimp [k]
  ring

theorem geometricLowerSum_bound {r : ℝ} (hr : 1 ≤ r) (d : ℕ) :
    (∫ u in (1:ℝ)..r^d, dropKernel u / u^2) ≤ r * geometricLowerSum r d := by
  induction d with
  | zero => simp [geometricLowerSum]
  | succ d ih =>
    have ha := one_le_pow₀ hr (n := d)
    have ha0 := zero_lt_one.trans_le ha
    have hab := le_mul_of_one_le_right ha0.le hr
    rw [pow_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (kernel_integrable zero_lt_one ha) (kernel_integrable ha0 hab)]
    simp only [geometricLowerSum, Finset.sum_range_succ, mul_add, pow_succ r d] at ih ⊢
    linarith only [ih, geometric_cell hr ha]

private theorem integral_radius_limit :
    Tendsto (fun t : ℝ => ∫ u in (1:ℝ)..t, dropKernel u / u^2) atTop (𝓝 (Real.pi^2/2)) := by
  have ht : Tendsto (fun t : ℝ => (t-1)/2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2*b+1, fun t h => ?_⟩
    linarith
  convert diagonalIntegral_limit.comp ht using 1
  funext t
  change _ = ∫ u in (1:ℝ)..(1+2*((t-1)/2)), dropKernel u / u^2
  rw [show 1+2*((t-1)/2) = t by ring]

/-- For any fixed geometric ratio the loss is at most the factor r,
    uniformly in the depth. -/
theorem exists_geometricLowerSum_gt {r c : ℝ} (hr : 1 < r) (hc : r*c < Real.pi^2/2) :
    ∃ d : ℕ, c < geometricLowerSum r d := by
  have lim := integral_radius_limit.comp (tendsto_pow_atTop_atTop_of_one_lt hr)
  obtain ⟨d, hd⟩ := (lim.eventually (lt_mem_nhds hc)).exists
  refine ⟨d, ?_⟩
  exact lt_of_mul_lt_mul_left ((show r*c < _ from hd).trans_le (geometricLowerSum_bound hr.le d))
    (by linarith : 0 ≤ r)

/-- Both parameters are finite, and the grid uses only pass probabilities
    1 - 2^(-ν), available from ν fresh Boolean literals. -/
theorem exists_dyadic_lower_sum {c : ℝ} (hc : c < Real.pi^2/2) :
    ∃ ν d : ℕ, 0 < ν ∧ c < geometricLowerSum (1-(1/2:ℝ)^ν)⁻¹ d := by
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)
  have hq : Tendsto (fun ν : ℕ => 1-(1/2:ℝ)^ν) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hz
  have lim : Tendsto (fun ν : ℕ => (1-(1/2:ℝ)^ν)⁻¹*c) atTop (𝓝 c) := by
    simpa using (hq.inv₀ (by norm_num)).mul_const c
  obtain ⟨ν, hν, h⟩ := ((eventually_gt_atTop (0:ℕ)).and (lim.eventually (gt_mem_nhds hc))).exists
  have hq0 : 0 < 1-(1/2:ℝ)^ν := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hν.ne')
  have hq1 : 1-(1/2:ℝ)^ν < 1 := sub_lt_self _ (by positivity)
  obtain ⟨d,hd⟩ := exists_geometricLowerSum_gt ((one_lt_inv₀ hq0).mpr hq1) h
  exact ⟨ν,d,hν,hd⟩

variable {n : ℕ}

/-- Each next gate passes with probability 1/r and its blocking sign is
    opposite the signed displacement of the inner part of the path. -/
def LowerGridPath (r : ℝ) : List (Bool × Formula n) → Prop
  | [] => True
  | z::bs => LowerGridPath r bs ∧ passProb z = r⁻¹ ∧ blockSign z.1 * pathDrift bs ≤ 0

theorem lowerGridPath_bound {r : ℝ} (hr : 1 < r) (bs : List (Bool × Formula n))
    (hg : LowerGridPath r bs) :
    passProduct bs = (r^bs.length)⁻¹ ∧ geometricLowerSum r bs.length ≤ pathHitSum bs := by
  have hr0 := zero_lt_one.trans hr
  induction bs with
  | nil => simp [passProduct, geometricLowerSum, pathHitSum]
  | cons z bs ih =>
    obtain ⟨hin, hp, hs⟩ := hg
    obtain ⟨hprod,hlower⟩ := ih hin
    let a := r^bs.length
    have ha : 0 < a := pow_pos hr0 _
    have hmass : 0 ≤ a⁻¹ - (a*r)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ ha (le_mul_of_one_le_right ha.le hr.le))
    have hcharge : dropKernel a ≤ hitCharge z bs := by
      unfold hitCharge
      apply dropKernel_strictMono.monotoneOn (show a ∈ Ici 0 from ha.le)
        (Set.mem_Ici.mpr (abs_nonneg (pathDrift bs - blockSign z.1 / passProduct bs)))
      change a ≤ |pathDrift bs - blockSign z.1 / passProduct bs|
      rw [hprod]
      change a ≤ |pathDrift bs - blockSign z.1 / a⁻¹|
      cases hz : z.1
      · simp [hz, blockSign] at hs ⊢
        exact le_trans (by linarith : a ≤ pathDrift bs + a) (le_abs_self _)
      · simp [hz, blockSign] at hs ⊢
        exact le_trans (by linarith : a ≤ -(pathDrift bs - a)) (neg_le_abs _)
    have product : passProduct (z::bs) = passProb z * passProduct bs := by rfl
    constructor
    · rw [product, hp, hprod, List.length_cons, pow_succ, mul_inv_rev]
    · rw [List.length_cons]
      simp only [geometricLowerSum, Finset.sum_range_succ] at hlower ⊢
      rw [pow_succ r bs.length]
      change _ + dropKernel a * (a⁻¹-(a*r)⁻¹) ≤ _
      rw [pathHitSum, hp, hprod]
      have h := mul_le_mul_of_nonneg_left hcharge hmass
      simpa only [mul_inv_rev, mul_comm] using add_le_add hlower h

/-- It suffices to realize the indicated dyadic paths by finite read-once
    formulas. No convergence condition on the formula witnesses is required. -/
theorem sharpFromBelow_of_lowerGridPaths
    (realize : ∀ (ν d : ℕ), 0 < ν →
      ∃ (n : ℕ) (a : Formula (n+1)) (i : Fin (n+1)),
        a.ReadOnce ∧ 0 < influenceAt a.eval i ∧ (a.siblingBlocks i).length = d ∧
          LowerGridPath (1-(1/2:ℝ)^ν)⁻¹ (a.siblingBlocks i)) : SharpFromBelow := by
  intro c hc
  obtain ⟨ν,d,hν,hd⟩ := exists_dyadic_lower_sum hc
  obtain ⟨n,a,i,hr,hi,hlen,hpath⟩ := realize ν d hν
  have hq0 : 0 < 1-(1/2:ℝ)^ν := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hν.ne')
  have hq1 : 1-(1/2:ℝ)^ν < 1 := sub_lt_self _ (by positivity)
  obtain ⟨hprod, hsum⟩ := lowerGridPath_bound ((one_lt_inv₀ hq0).mpr hq1) _ hpath
  refine ⟨n,a,i,hr,hi,(lt_div_iff₀ hi).mp ?_⟩
  rw [normalized_drop_path_sum a i hr hi]
  rw [hlen] at hsum
  refine (hd.trans_le hsum).trans_le (le_add_of_nonneg_right (mul_nonneg ?_ (dropKernel_nonneg (abs_nonneg _))))
  rw [hprod]
  positivity

end Fei.ReadOnceDrop
