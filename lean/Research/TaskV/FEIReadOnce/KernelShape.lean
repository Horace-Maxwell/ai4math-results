import Research.TaskV.FEIReadOnce.WalshPair

namespace Fei.ReadOnceDrop
open Set Filter
open scoped Topology

noncomputable def kernelSlope (u : ℝ) : ℝ :=
  2 * ((u+1) * Real.log (u+1) + (u-1) * Real.log (u-1) - 2 * (u * Real.log u))

private theorem weight_hasDeriv (x : ℝ) :
    HasDerivAt logWeight (2 * (x * Real.log x) + x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_mul, mul_zero, add_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have eq_slope : slope logWeight 0 = fun y => y * Real.log y := by
      funext y
      rw [slope_def_field]
      by_cases hy : y = 0
      · simp [hy, logWeight]
      · simp only [logWeight, sub_zero]
        field_simp
        all_goals ring
    rw [eq_slope]
    simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
  · have h := ((hasDerivAt_id' x).pow 2).mul (Real.hasDerivAt_log hx)
    change HasDerivAt logWeight ((2:ℝ) * x^(2-1) * 1 * Real.log x + x^2 * x⁻¹) x at h
    convert h using 1
    all_goals first | rfl | (field_simp; ring)

theorem dropKernel_hasDeriv (x : ℝ) : HasDerivAt dropKernel (kernelSlope x) x := by
  have hp := (weight_hasDeriv (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  have hm := (weight_hasDeriv (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)
  have h := (hp.add hm).sub ((weight_hasDeriv x).const_mul 2)
  convert h using 1
  all_goals first | rfl | (unfold kernelSlope; ring)

theorem dropKernel_contDiff : ContDiff ℝ 1 dropKernel := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (dropKernel_hasDeriv x).differentiableAt, ?_⟩
  rw [show deriv dropKernel = kernelSlope from funext fun x => (dropKernel_hasDeriv x).deriv]
  unfold kernelSlope
  fun_prop

theorem kernelSlope_zero : kernelSlope 0 = 0 := by norm_num [kernelSlope]
theorem kernelSlope_one : kernelSlope 1 = 4 * Real.log 2 := by
  norm_num [kernelSlope]
  all_goals ring

/-- Above one this is a strict midpoint inequality for x log x. Below one
    the three terms of the centered difference have the same positive sign. -/
theorem kernelSlope_pos {x : ℝ} (hx : 0 < x) : 0 < kernelSlope x := by
  by_cases h : 1 ≤ x
  · have mid := Real.strictConvexOn_mul_log.2
      (show x-1 ∈ Ici (0:ℝ) by exact sub_nonneg.mpr h)
      (show x+1 ∈ Ici (0:ℝ) by change 0 ≤ x+1; linarith)
      (by linarith) (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, show (1:ℝ)/2 * (x-1) + (1:ℝ)/2 * (x+1) = x by ring] at mid
    unfold kernelSlope
    linarith
  · have hlt : x < 1 := lt_of_not_ge h
    have hneg : Real.log (x-1) < 0 := by
      rw [show x-1 = -(1-x) by ring, Real.log_neg_eq_log]
      exact Real.log_neg (by linarith) (by linarith)
    have h₁ := mul_pos (show 0 < x+1 by linarith) (Real.log_pos (show 1 < x+1 by linarith))
    have h₂ := mul_pos_of_neg_of_neg (show x-1 < 0 by linarith) hneg
    have h₃ := mul_neg_of_pos_of_neg hx (Real.log_neg hx hlt)
    unfold kernelSlope
    linarith

theorem dropKernel_strictMono : StrictMonoOn dropKernel (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) dropKernel_contDiff.continuous.continuousOn ?_
  intro x hx
  rw [(dropKernel_hasDeriv x).deriv]
  exact kernelSlope_pos (by simpa using hx)

theorem dropKernel_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ dropKernel x := by
  have h := dropKernel_strictMono.monotoneOn (show (0:ℝ) ∈ Ici 0 by simp) hx hx
  simpa [dropKernel, logWeight] using h

/-- The total real logarithm equals the logarithm of the absolute value.
    The derivative statement excludes the two singularities on the nonnegative axis. -/
theorem kernelSlope_hasDeriv {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) :
    HasDerivAt kernelSlope (2 * Real.log (1 - 1 / x^2)) x := by
  have hp : x+1 ≠ 0 := by linarith
  have hm : x-1 ≠ 0 := sub_ne_zero.mpr h1
  have hplus := (Real.hasDerivAt_mul_log hp).comp x ((hasDerivAt_id' x).add_const 1)
  have hminus := (Real.hasDerivAt_mul_log hm).comp x ((hasDerivAt_id' x).sub_const 1)
  have h := ((hplus.add hminus).sub ((Real.hasDerivAt_mul_log hx.ne').const_mul 2)).const_mul 2
  convert h using 1
  · rfl
  have eqarg : 1 - 1 / x^2 = (x+1)*(x-1)/x^2 := by field_simp; ring
  rw [eqarg, Real.log_div (mul_ne_zero hp hm) (pow_ne_zero _ hx.ne'), Real.log_mul hp hm,
    Real.log_pow]
  push_cast
  ring

theorem dropKernel_strictConcave : StrictConcaveOn ℝ (Ici 1) dropKernel := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici _) dropKernel_contDiff.continuous.continuousOn ?_
  intro x hx
  have hx' : 1 < x := by simpa using hx
  change deriv (deriv dropKernel) x < 0
  rw [show deriv dropKernel = kernelSlope from funext fun y => (dropKernel_hasDeriv y).deriv,
    (kernelSlope_hasDeriv (by linarith : 0 < x) hx'.ne').deriv]
  have hsq : 1 < x^2 := by nlinarith
  have hpos : 0 < 1 - 1/x^2 := by rw [sub_pos, div_lt_one (by positivity)]; exact hsq
  have hlt : 1 - 1/x^2 < 1 := sub_lt_self _ (by positivity)
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg hpos hlt)

/-- Kernel on a horizontal or vertical path step, evaluated at the other coordinate. -/
noncomputable def pathKernel (t : ℝ) : ℝ := dropKernel (1 + 2*t)

theorem pathKernel_contDiff : ContDiff ℝ 1 pathKernel := by
  exact dropKernel_contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => 1+2*t))

theorem pathKernel_hasDeriv (t : ℝ) :
    HasDerivAt pathKernel (2 * kernelSlope (1+2*t)) t := by
  have h := (dropKernel_hasDeriv (1+2*t)).comp t
    (((hasDerivAt_id' t).const_mul 2).const_add 1)
  change HasDerivAt pathKernel (kernelSlope (1+2*t) * (2*1)) t at h
  simpa only [mul_one, mul_comm 2 (kernelSlope _)] using h

theorem pathKernel_strictMono : StrictMonoOn pathKernel (Ici 0) := by
  intro x hx y hy hxy
  apply dropKernel_strictMono
  · change 0 ≤ 1 + 2*x; change 0 ≤ x at hx; linarith
  · change 0 ≤ 1 + 2*y; change 0 ≤ y at hy; linarith
  · linarith

theorem pathKernel_strictConcave : StrictConcaveOn ℝ (Ici 0) pathKernel := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have h := dropKernel_strictConcave.2
    (show 1+2*x ∈ Ici (1:ℝ) by change 1 ≤ 1+2*x; linarith)
    (show 1+2*y ∈ Ici (1:ℝ) by change 1 ≤ 1+2*y; linarith)
    (fun h => hxy (by linarith)) ha hb hab
  simp only [smul_eq_mul, pathKernel] at h ⊢
  have hab' : a*(1+2*x) + b*(1+2*y) = 1+2*(a*x+b*y) := by linarith only [hab]
  rwa [hab'] at h

theorem pathKernel_deriv_antitone : AntitoneOn (deriv pathKernel) (Ici 0) :=
  pathKernel_strictConcave.concaveOn.antitoneOn_deriv
    (fun x _ => (pathKernel_hasDeriv x).differentiableAt)

/-- Scalar curl of A dx + B dy with A = g(y)/(1+x+y)^2 and B = g(x)/(1+x+y)^2. -/
noncomputable def pathCurl (x y : ℝ) : ℝ :=
  deriv (fun u => pathKernel u / (1+u+y)^2) x -
  deriv (fun v => pathKernel v / (1+x+v)^2) y

theorem pathCurl_eq (x y : ℝ) (h : 1+x+y ≠ 0) :
    pathCurl x y = ((1+x+y) * (deriv pathKernel x - deriv pathKernel y) -
      2 * (pathKernel x - pathKernel y)) / (1+x+y)^3 := by
  have hx := (pathKernel_hasDeriv x).differentiableAt.hasDerivAt
  have hy := (pathKernel_hasDeriv y).differentiableAt.hasDerivAt
  have dx := hx.div ((((hasDerivAt_id' x).const_add 1).add_const y).pow 2) (pow_ne_zero 2 h)
  have dy := hy.div (((hasDerivAt_id' y).const_add (1+x)).pow 2) (pow_ne_zero 2 h)
  change deriv (pathKernel / (fun u => 1+u+y)^2) x - deriv (pathKernel / (fun v => 1+x+v)^2) y = _
  rw [dx.deriv, dy.deriv]
  simp only [Pi.pow_apply]
  field_simp
  all_goals ring

/-- Below the diagonal the curl is nonpositive, and above it the curl is nonnegative. -/
theorem pathCurl_sign {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (y ≤ x → pathCurl x y ≤ 0) ∧ (x ≤ y → 0 ≤ pathCurl x y) := by
  have hγ : 0 < 1+x+y := by linarith
  rw [pathCurl_eq _ _ hγ.ne']
  constructor
  · intro h
    have h₁ := pathKernel_deriv_antitone hy hx h
    have h₂ := pathKernel_strictMono.monotoneOn hy hx h
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hγ.le (sub_nonpos.mpr h₁)).trans
        (mul_nonneg (by norm_num) (sub_nonneg.mpr h₂)))) (by positivity)
  · intro h
    have h₁ := pathKernel_deriv_antitone hx hy h
    have h₂ := pathKernel_strictMono.monotoneOn hx hy h
    exact div_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr h₂)).trans (mul_nonneg hγ.le (sub_nonneg.mpr h₁)))) (by positivity)

/-- The first kernel on the extension back to the diagonal strictly exceeds
    the endpoint kernel, including when the endpoint is on the diagonal. -/
theorem terminal_kernel_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dropKernel |x-y| < pathKernel (max x y) := by
  have hmax : 0 ≤ max x y := hx.trans (le_max_left _ _)
  have hxy : |x-y| ≤ max x y := abs_le.mpr
    ⟨by linarith [le_max_right x y], by linarith [le_max_left x y]⟩
  change dropKernel |x-y| < dropKernel (1+2*max x y)
  apply dropKernel_strictMono
  · exact abs_nonneg (x-y)
  · change 0 ≤ 1+2*max x y; linarith
  · linarith

end Fei.ReadOnceDrop
