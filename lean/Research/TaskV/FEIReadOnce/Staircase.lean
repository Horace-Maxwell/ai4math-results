import Research.TaskV.FEIReadOnce.KernelShape
import Research.TaskV.FEIReadOnce.PathDrop

namespace Fei.ReadOnceDrop
open Set MeasureTheory

/-- Integral of the path form along the diagonal from (0,0) to (m,m). -/
noncomputable def diagonalIntegral (m : ℝ) : ℝ :=
  ∫ u in (1:ℝ)..(1+2*m), dropKernel u / u^2

private theorem diagonal_hasDeriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt diagonalIntegral (2 * pathKernel x / (1+2*x)^2) x := by
  let f := fun u : ℝ => dropKernel u / u^2
  have hc {u : ℝ} (hu : 0 < u) : ContinuousAt f u :=
    dropKernel_contDiff.continuous.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero _ hu.ne')
  have hi : IntervalIntegrable f volume 1 (1+2*x) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    intro u hu
    exact (hc (by linarith [hu.1])).continuousWithinAt
  have hm : Measurable f := dropKernel_contDiff.continuous.measurable.div (measurable_id.pow_const 2)
  have H := intervalIntegral.integral_hasDerivAt_right hi hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (hc (by linarith))
  have h := H.comp x (((hasDerivAt_id' x).const_mul 2).const_add 1)
  change HasDerivAt diagonalIntegral (pathKernel x / (1+2*x)^2 * (2*1)) x at h
  convert h using 1
  all_goals ring

/-- The comparison potential subtracts from the diagonal integral the exact cost
    of increasing the smaller coordinate up to the larger one. -/
noncomputable def diagonalBound (x y : ℝ) : ℝ :=
  let m := max x y
  diagonalIntegral m - pathKernel m * ((1+x+y)⁻¹ - (1+2*m)⁻¹)

private noncomputable def residual (y x : ℝ) : ℝ :=
  diagonalIntegral x + pathKernel x / (1+2*x) - (pathKernel x - pathKernel y) / (1+x+y)

private theorem residual_deriv {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivAt (residual y) ((pathKernel x-pathKernel y)/(1+x+y)^2 -
      deriv pathKernel x * ((1+x+y)⁻¹-(1+2*x)⁻¹)) x := by
  have h₁ : 1+2*x ≠ 0 := by linarith
  have h₂ : 1+x+y ≠ 0 := by linarith
  have hg := (pathKernel_hasDeriv x).differentiableAt.hasDerivAt
  have hdiag := (((hasDerivAt_id' x).const_mul 2).const_add 1)
  have hsum := ((hasDerivAt_id' x).const_add 1).add_const y
  have h := ((diagonal_hasDeriv hx).add (hg.div hdiag h₁)).sub
    ((hg.sub_const (pathKernel y)).div hsum h₂)
  convert h using 1
  all_goals first | rfl | (field_simp; ring)

private theorem residual_mono {y : ℝ} (hy : 0 ≤ y) : MonotoneOn (residual y) (Ici y) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx
    exact (residual_deriv (hy.trans hx) hy).continuousAt.continuousWithinAt
  · intro x hx
    exact (residual_deriv (hy.trans (interior_subset hx)) hy).differentiableAt.differentiableWithinAt
  intro x hx
  have hxy : y < x := by simpa using hx
  have hx₀ := hy.trans hxy.le
  rw [(residual_deriv hx₀ hy).deriv]
  have hs := pathKernel_strictConcave.concaveOn.deriv_le_slope
    (show y ∈ Ici 0 from hy) (show x ∈ Ici 0 from hx₀) hxy (pathKernel_hasDeriv x).differentiableAt
  rw [slope_def_field] at hs
  have ht := (le_div_iff₀ (sub_pos.mpr hxy)).mp hs
  have hd : 0 ≤ deriv pathKernel x := by
    rw [(pathKernel_hasDeriv x).deriv]
    exact mul_nonneg (by norm_num) (kernelSlope_pos (by linarith)).le
  have hγ : 0 < 1+x+y := by linarith
  have hΓ : 0 < 1+2*x := by linarith
  calc
    0 ≤ ((pathKernel x - pathKernel y - deriv pathKernel x * (x-y)) * (1+2*x) +
          (deriv pathKernel x * (x-y)) * ((1+2*x)-(1+x+y))) / ((1+x+y)^2*(1+2*x)) := by
        apply div_nonneg _ (by positivity)
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht) hΓ.le)
          (mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hxy.le)) (by linarith))
    _ = _ := by field_simp; ring

private theorem residual_max (x y : ℝ) :
    diagonalBound x y + pathKernel y / (1+x+y) = residual y (max x y) := by
  rcases le_total x y with h | h
  · simp only [diagonalBound, residual, max_eq_right h]
    rw [show 1+y+y = 1+2*y by ring]
    simp [div_eq_mul_inv]
    all_goals ring
  · simp only [diagonalBound, residual, max_eq_left h, div_eq_mul_inv]
    ring

theorem horizontal_step {x X y : ℝ} (hy : 0 ≤ y) (h : x ≤ X) :
    diagonalBound x y + pathKernel y * ((1+x+y)⁻¹-(1+X+y)⁻¹) ≤ diagonalBound X y := by
  have hm := residual_mono hy (le_max_right x y) (le_max_right X y) (max_le_max_right y h)
  rw [← residual_max, ← residual_max] at hm
  simp only [div_eq_mul_inv] at hm
  linarith only [hm]

theorem vertical_step {x y Y : ℝ} (hx : 0 ≤ x) (h : y ≤ Y) :
    diagonalBound x y + pathKernel x * ((1+x+y)⁻¹-(1+x+Y)⁻¹) ≤ diagonalBound x Y := by
  have hs := horizontal_step (x := y) (X := Y) hx h
  simpa only [diagonalBound, max_comm y x, max_comm Y x, add_right_comm 1 y x,
    add_right_comm 1 Y x] using hs

variable {n : ℕ}

private theorem pass_limits (z : Bool × Formula n) : 0 ≤ passProb z ∧ passProb z ≤ 1 := by
  unfold passProb cubeMean
  have h0 (x : Cube n) : 0 ≤ passWeight z.1 z.2 x := by unfold passWeight; split <;> norm_num
  have h1 (x : Cube n) : passWeight z.1 z.2 x ≤ 1 := by unfold passWeight; split <;> norm_num
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun x _ => h0 x)) (by positivity)
  · apply (div_le_one (by positivity)).mpr
    calc
      _ ≤ ∑ _x : Cube n, (1:ℝ) := Finset.sum_le_sum (fun x _ => h1 x)
      _ = _ := by simp [Cube]

private theorem prod_cons (z : Bool × Formula n) (bs : List (Bool × Formula n)) :
    passProduct (z::bs) = passProb z * passProduct bs := by simp [passProduct, passProb]

private theorem prod_nonneg (bs : List (Bool × Formula n)) : 0 ≤ passProduct bs := by
  induction bs with
  | nil => simp [passProduct]
  | cons z bs ih => rw [prod_cons]; exact mul_nonneg (pass_limits z).1 ih

private theorem factors_le_product (a : Formula n) (i : Fin n) :
    (a.pathFactors i).prod ≤ passProduct (a.siblingBlocks i) := by
  induction a with
  | const _ => simp [Formula.pathFactors, Formula.siblingBlocks, passProduct]
  | lit j neg => by_cases h : i = j <;> simp [Formula.pathFactors, Formula.siblingBlocks, passProduct, h]
  | conj a b ha hb | disj a b ha hb =>
    by_cases h : i ∈ a.vars
    · simp only [Formula.siblingBlocks, ite_eq_left h, prod_cons]
      change (if i ∈ a.vars then _ :: a.pathFactors i else _ :: b.pathFactors i).prod ≤ _
      rw [ite_eq_left h, List.prod_cons]
      apply mul_le_mul_of_nonneg_left ha
      first | exact (pass_limits (true,b)).1 | exact (pass_limits (false,b)).1
    · simp only [Formula.siblingBlocks, ite_eq_right h, prod_cons]
      change (if i ∈ a.vars then _ :: a.pathFactors i else _ :: b.pathFactors i).prod ≤ _
      rw [ite_eq_right h, List.prod_cons]
      apply mul_le_mul_of_nonneg_left hb
      first | exact (pass_limits (true,a)).1 | exact (pass_limits (false,a)).1

/-- Endpoint after the horizontal (+) and vertical (-) gates, read from the leaf. -/
noncomputable def stairX (bs : List (Bool × Formula n)) : ℝ :=
  ((passProduct bs)⁻¹ - 1 + pathDrift bs)/2

noncomputable def stairY (bs : List (Bool × Formula n)) : ℝ :=
  ((passProduct bs)⁻¹ - 1 - pathDrift bs)/2

private theorem endpoint_gamma (bs : List (Bool × Formula n)) :
    1 + stairX bs + stairY bs = (passProduct bs)⁻¹ := by unfold stairX stairY; ring

private theorem endpoint_drift (bs : List (Bool × Formula n)) :
    stairX bs - stairY bs = pathDrift bs := by unfold stairX stairY; ring

private theorem staircase_induction (bs : List (Bool × Formula n)) (hp : 0 < passProduct bs) :
    0 ≤ stairX bs ∧ 0 ≤ stairY bs ∧ pathHitSum bs ≤ diagonalBound (stairX bs) (stairY bs) := by
  induction bs with
  | nil => simp [stairX, stairY, passProduct, pathDrift, pathHitSum, diagonalBound, diagonalIntegral]
  | cons z bs ih =>
    have hpp := hp
    rw [prod_cons] at hpp
    have htail : 0 < passProduct bs := by
      rcases mul_pos_iff.mp hpp with h | h
      · exact h.2
      · exact ((prod_nonneg bs).not_gt h.2).elim
    obtain ⟨hx,hy,hbound⟩ := ih htail
    have hle : passProduct (z::bs) ≤ passProduct bs := by
      rw [prod_cons]
      exact mul_le_of_le_one_left htail.le (pass_limits z).2
    have hstep := one_div_le_one_div_of_le hp hle
    simp only [one_div] at hstep
    rcases z with ⟨on,b⟩
    cases on with
    | true =>
      let next := (true,b)::bs
      have hy' : stairY next = stairY bs := by simp [next, stairY, pathDrift, blockSign]; ring
      have hx' : stairX bs ≤ stairX next := by simp [next, stairX, pathDrift, blockSign]; linarith
      have charge : hitCharge (true,b) bs = pathKernel (stairY bs) := by
        have h : pathDrift bs - (passProduct bs)⁻¹ = -(1+2*stairY bs) := by unfold stairY; ring
        change dropKernel |pathDrift bs - 1/passProduct bs| = dropKernel (1+2*stairY bs)
        rw [one_div, h, abs_neg, abs_of_nonneg (by linarith)]
      have hs := horizontal_step hy hx'
      have hg := endpoint_gamma next
      rw [hy'] at hg
      rw [endpoint_gamma, hg, inv_inv, inv_inv] at hs
      refine ⟨hx.trans hx', hy' ▸ hy, ?_⟩
      change pathHitSum bs + _ * hitCharge (true,b) bs ≤ diagonalBound (stairX next) (stairY next)
      rw [hy', charge]
      change diagonalBound _ _ + _ * (passProduct bs - passProduct next) ≤ _ at hs
      rw [show passProduct next = passProb (true,b) * passProduct bs from prod_cons _ _] at hs
      linarith only [hs, hbound]
    | false =>
      let next := (false,b)::bs
      have hx' : stairX next = stairX bs := by simp [next, stairX, pathDrift, blockSign]; ring
      have hy' : stairY bs ≤ stairY next := by simp [next, stairY, pathDrift, blockSign]; linarith
      have charge : hitCharge (false,b) bs = pathKernel (stairX bs) := by
        have h : pathDrift bs - (-1)/passProduct bs = 1+2*stairX bs := by
          unfold stairX; ring
        simp only [hitCharge, blockSign, Bool.false_eq_true, ite_false, h, pathKernel,
          abs_of_nonneg (show 0 ≤ 1+2*stairX bs by linarith)]
      have hs := vertical_step hx hy'
      have hg := endpoint_gamma next
      rw [hx'] at hg
      rw [endpoint_gamma, hg, inv_inv, inv_inv] at hs
      refine ⟨hx' ▸ hx, hy.trans hy', ?_⟩
      change pathHitSum bs + _ * hitCharge (false,b) bs ≤ diagonalBound (stairX next) (stairY next)
      rw [hx', charge]
      rw [show passProduct next = passProb (false,b) * passProduct bs from prod_cons _ _] at hs
      linarith only [hs, hbound]

/-- The sum of all gate charges plus the cost of closing the staircase to the diagonal. -/
theorem closed_staircase_le (bs : List (Bool × Formula n)) (hp : 0 < passProduct bs) :
    let m := max (stairX bs) (stairY bs)
    pathHitSum bs + pathKernel m * (passProduct bs - (1+2*m)⁻¹) ≤ diagonalIntegral m := by
  obtain ⟨_,_,h⟩ := staircase_induction bs hp
  unfold diagonalBound at h
  simp only [endpoint_gamma, inv_inv] at h
  exact le_sub_iff_add_le.mp h

/-- A finite diagonal cutoff bound for the original frozen full entropy drop. -/
theorem normalized_drop_lt_diagonal_cutoff (a : Formula (n+1)) (i : Fin (n+1)) (hr : a.ReadOnce)
    (hi : 0 < influenceAt a.eval i) :
    let bs := a.siblingBlocks i
    let m := max (stairX bs) (stairY bs)
    drop a.eval i / influenceAt a.eval i < diagonalIntegral m + pathKernel m / (1+2*m) := by
  let bs := a.siblingBlocks i
  have hp : 0 < passProduct bs := (hi.trans_le (by
    rw [influenceAt_path_prod a i hr]; exact factors_le_product a i))
  obtain ⟨hx,hy,_⟩ := staircase_induction bs hp
  have hend := terminal_kernel_lt hx hy
  rw [endpoint_drift] at hend
  have hterminal := mul_lt_mul_of_pos_left hend hp
  have hclose := closed_staircase_le bs hp
  dsimp only at hclose ⊢
  rw [normalized_drop_path_sum a i hr hi]
  change pathHitSum bs + passProduct bs * dropKernel |pathDrift bs| < _
  simp only [div_eq_mul_inv]
  linarith only [hterminal, hclose]

/-- Each axis-aligned segment carries exactly the reciprocal difference used
    for the corresponding discrete gate charge. -/
theorem step_charge_integral {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) :
    (∫ u in a..b, pathKernel c / (1+u+c)^2) =
      pathKernel c * ((1+a+c)⁻¹-(1+b+c)⁻¹) := by
  have hpos {u : ℝ} (hu : u ∈ uIcc a b) : 0 < 1+u+c := by
    rw [uIcc_of_le hab] at hu
    linarith [hu.1]
  have H (u : ℝ) (hu : u ∈ uIcc a b) :
      HasDerivAt (fun t => -(pathKernel c) / (1+t+c)) (pathKernel c / (1+u+c)^2) u := by
    have h := (hasDerivAt_const u (-pathKernel c)).div (((hasDerivAt_id' u).const_add 1).add_const c)
      (hpos hu).ne'
    convert h using 1
    all_goals first | rfl | ring
  have hint : IntervalIntegrable (fun t : ℝ => pathKernel c / (1+t+c)^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div continuousAt_const
    · fun_prop
    · exact pow_ne_zero _ (hpos hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H hint]
  simp only [div_eq_mul_inv]
  ring

/-- The diagonal cutoff with its terminal term has a nonnegative derivative. -/
noncomputable def diagonalCutoff (m : ℝ) : ℝ :=
  diagonalIntegral m + pathKernel m / (1+2*m)

theorem diagonalCutoff_hasDeriv {m : ℝ} (hm : 0 ≤ m) :
    HasDerivAt diagonalCutoff (deriv pathKernel m / (1+2*m)) m := by
  have hΓ : 1+2*m ≠ 0 := by linarith
  have h := (diagonal_hasDeriv hm).add ((pathKernel_hasDeriv m).differentiableAt.hasDerivAt.div
    (((hasDerivAt_id' m).const_mul 2).const_add 1) hΓ)
  convert h using 1
  all_goals first | rfl | (field_simp; ring)

theorem diagonalCutoff_mono : MonotoneOn diagonalCutoff (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro m hm; exact (diagonalCutoff_hasDeriv hm).continuousAt.continuousWithinAt
  · intro m hm
    exact (diagonalCutoff_hasDeriv (interior_subset hm : m ∈ Ici (0:ℝ))).differentiableAt.differentiableWithinAt
  intro m hm
  have hm' : 0 < m := by simpa using hm
  rw [(diagonalCutoff_hasDeriv hm'.le).deriv, (pathKernel_hasDeriv m).deriv]
  exact div_nonneg (mul_nonneg (by norm_num) (kernelSlope_pos (by linarith)).le) (by linarith)

/-- An evaluation of just this scalar limit now suffices for the frozen strict upper bound. -/
theorem strictUpper_of_diagonalCutoff_limit
    (hlim : Filter.Tendsto diagonalCutoff Filter.atTop (nhds (Real.pi^2/2))) : StrictUpper := by
  intro n a i hr hi
  let bs := a.siblingBlocks i
  let m := max (stairX bs) (stairY bs)
  have hp : 0 < passProduct bs := hi.trans_le (by
    rw [influenceAt_path_prod a i hr]; exact factors_le_product a i)
  have hm : 0 ≤ m := (staircase_induction bs hp).1.trans (le_max_left _ _)
  have hb : diagonalCutoff m ≤ Real.pi^2/2 := by
    apply ge_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop m] with t ht
    exact diagonalCutoff_mono hm (hm.trans ht) ht
  exact (div_lt_iff₀ hi).mp ((normalized_drop_lt_diagonal_cutoff a i hr hi).trans_le hb)

end Fei.ReadOnceDrop
