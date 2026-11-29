import Research.TaskV.FEIReadOnce.Staircase

namespace Fei.ReadOnceDrop
open Set Filter
open scoped Topology

/-- Odd reciprocal-square series with radial parameter in [0,1]. -/
noncomputable def oddPrimitive (t : ℝ) : ℝ :=
  ∑' n : ℕ, t ^ (2*n+1) / (2*(n:ℝ)+1)^2

private theorem odd_sum : HasSum (fun n : ℕ => (1:ℝ)/(2*(n:ℝ)+1)^2) (Real.pi^2/8) := by
  let f (n : ℕ) := (1:ℝ)/(n:ℝ)^2
  have allSum : HasSum f (Real.pi^2/6) := hasSum_zeta_two
  have ev : HasSum (fun n : ℕ => f (2*n)) (Real.pi^2/24) := by
    convert allSum.div_const 4 using 1
    · funext n; simp [f, mul_pow]; ring
    · ring
  have so : Summable (fun n : ℕ => f (2*n+1)) :=
    allSum.summable.comp_injective (fun a b h => by omega)
  have joint := ev.even_add_odd so.hasSum
  have ident := joint.unique allSum
  have value : (∑' n : ℕ, f (2*n+1)) = Real.pi^2/8 := by linarith
  simpa [f, value] using (value ▸ so.hasSum : HasSum (fun n : ℕ => f (2*n+1)) (Real.pi^2/8))

theorem oddPrimitive_continuous : ContinuousOn oddPrimitive (Icc 0 1) := by
  refine continuousOn_tsum (u := fun n : ℕ => (1:ℝ)/(2*(n:ℝ)+1)^2) ?_ odd_sum.summable ?_
  · intro n; fun_prop
  · intro n x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hx.1])]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (sq_nonneg _)

theorem oddPrimitive_one : oddPrimitive 1 = Real.pi^2/8 := by
  simpa [oddPrimitive] using odd_sum.tsum_eq

theorem oddPrimitive_zero : oddPrimitive 0 = 0 := by simp [oddPrimitive]

private theorem powerTerm_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^(2*n+1)/(2*(n:ℝ)+1)^2) (x^(2*n)/(2*(n:ℝ)+1)) x := by
  have h := ((hasDerivAt_id' x).pow (2*n+1)).div_const ((2*(n:ℝ)+1)^2)
  convert h using 1
  simp
  field_simp

theorem oddPrimitive_deriv {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt oddPrimitive ((Real.log (1+x)-Real.log (1-x))/(2*x)) x := by
  obtain ⟨r, hxr, hr⟩ := exists_between hx1
  have hr0 := hx.trans hxr
  let term (n : ℕ) (t : ℝ) := t^(2*n+1)/(2*(n:ℝ)+1)^2
  let slopeTerm (n : ℕ) (t : ℝ) := t^(2*n)/(2*(n:ℝ)+1)
  have bound (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-r) r) : ‖slopeTerm n t‖ ≤ r^n := by
    have htr : |t| ≤ r := (abs_lt.mpr ht).le
    dsimp only [slopeTerm]
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : 0 < 2*(n:ℝ)+1)]
    calc
      _ ≤ |t|^(2*n) := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ ≤ r^(2*n) := by gcongr
      _ ≤ r^n := pow_le_pow_of_le_one hr0.le hr.le (by omega)
  have hh := hasDerivAt_tsum_of_isPreconnected (g := term) (g' := slopeTerm)
    (summable_geometric_of_lt_one hr0.le hr) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => powerTerm_deriv n y) bound (y₀ := (0:ℝ))
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨by linarith, hr0⟩)
    (by simp [term]) (show x ∈ Ioo (-r) r from ⟨by linarith,hxr⟩)
  have logSeries := (Real.hasSum_log_sub_log_of_abs_lt_one
    (show |x| < 1 by rwa [abs_of_pos hx])).div_const (2*x)
  have hs : HasSum (fun n : ℕ => slopeTerm n x)
      ((Real.log (1+x)-Real.log (1-x))/(2*x)) := by
    apply logSeries.congr_fun
    intro n
    unfold slopeTerm
    rw [pow_succ]
    field_simp
  rw [← hs.tsum_eq]
  exact hh

/-- The cancellation of the large logarithms in the slope, in reciprocal coordinates. -/
noncomputable def logPair (t : ℝ) : ℝ :=
  (1+t)*Real.log (1+t) + (1-t)*Real.log (1-t)

private theorem logPair_continuous : Continuous logPair :=
  (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

private theorem logPair_deriv {t : ℝ} (hp : 0 < 1+t) (hm : 0 < 1-t) :
    HasDerivAt logPair (Real.log (1+t) - Real.log (1-t)) t := by
  have h := ((Real.hasDerivAt_mul_log hp.ne').comp t ((hasDerivAt_id' t).const_add 1)).add
    ((Real.hasDerivAt_mul_log hm.ne').comp t ((hasDerivAt_id' t).const_sub 1))
  convert h using 1
  all_goals first | rfl | ring

private theorem slope_inv {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    kernelSlope t⁻¹ = 2*t⁻¹ * logPair t := by
  have hp : t⁻¹+1 = t⁻¹*(1+t) := by field_simp
  have hm : t⁻¹-1 = t⁻¹*(1-t) := by field_simp
  unfold kernelSlope logPair
  rw [hp,hm,Real.log_mul (inv_ne_zero ht.ne') (by linarith : 1+t ≠ 0),
    Real.log_mul (inv_ne_zero ht.ne') (by linarith : 1-t ≠ 0)]
  ring

private noncomputable def balance (t : ℝ) : ℝ :=
  diagonalCutoff ((t⁻¹-1)/2) - 2*logPair t/t + 4*oddPrimitive t

private theorem scale_nonneg {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : 0 ≤ (t⁻¹-1)/2 := by
  have hi := one_div_le_one_div_of_le ht h1
  simp only [one_div, inv_one] at hi
  linarith

private theorem balance_deriv {t : ℝ} (ht : 0 < t) (h1 : t < 1) : HasDerivAt balance 0 t := by
  let m := (t⁻¹-1)/2
  have he : 1 + 2*m = t⁻¹ := by unfold m; ring
  have hd := (diagonalCutoff_hasDeriv (scale_nonneg ht h1.le)).comp t
    (((hasDerivAt_inv ht.ne').sub_const 1).div_const 2)
  have hcut : HasDerivAt (fun r : ℝ => diagonalCutoff ((r⁻¹-1)/2)) (-2 * logPair t / t^2) t := by
    change HasDerivAt _ (deriv pathKernel m / (1+2*m) * (-(t^2)⁻¹/2)) t at hd
    rw [(pathKernel_hasDeriv m).deriv,he,slope_inv ht h1] at hd
    convert hd using 1
    all_goals first | rfl | field_simp
  have hg := ((logPair_deriv (by linarith : 0 < 1+t) (by linarith : 0 < 1-t)).const_mul 2).div
    (hasDerivAt_id' t) ht.ne'
  have h := (hcut.sub hg).add ((oddPrimitive_deriv ht h1).const_mul 4)
  convert h using 1
  all_goals first | rfl | (field_simp; ring)

private theorem balance_const {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : balance t = balance 1 := by
  rcases lt_or_eq_of_le h1 with hlt | rfl
  · have hc : ContinuousOn balance (Icc t 1) := by
      intro x hx
      have hx0 := ht.trans_le hx.1
      have hscale : ContinuousAt (fun y : ℝ => (y⁻¹-1)/2) x := by fun_prop (disch := positivity)
      have hcut : ContinuousAt (fun y : ℝ => diagonalCutoff ((y⁻¹-1)/2)) x :=
        (diagonalCutoff_hasDeriv (scale_nonneg hx0 hx.2)).continuousAt.comp (f := fun y : ℝ => (y⁻¹-1)/2) hscale
      have hg := ((continuousAt_const (y := (2:ℝ))).mul (logPair_continuous.continuousAt (x := x))).div
        continuousAt_id hx0.ne'
      have hs := oddPrimitive_continuous.mono (show Icc t 1 ⊆ Icc 0 1 from
        fun _ h => ⟨ht.le.trans h.1,h.2⟩) x hx
      exact (hcut.sub hg).continuousWithinAt.add (continuousWithinAt_const.mul hs)
    obtain ⟨c,hc',h⟩ := exists_hasDerivAt_eq_slope balance (fun _ => (0:ℝ)) hlt hc
      (fun x hx => balance_deriv (ht.trans hx.1) hx.2)
    have he : balance 1 - balance t = 0 := by
      exact (div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  · rfl

theorem cutoff_reciprocal {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    diagonalCutoff ((t⁻¹-1)/2) =
      Real.pi^2/2 + 2*logPair t/t - 4*oddPrimitive t := by
  have h := balance_const ht h1
  have hzero : diagonalCutoff 0 = 4 * Real.log 2 := by
    norm_num [diagonalCutoff,diagonalIntegral,pathKernel,dropKernel,logWeight]
  have hone : logPair 1 = 2*Real.log 2 := by norm_num [logPair]
  simp only [balance, inv_one,sub_self,zero_div,hzero,hone,oddPrimitive_one,div_one] at h
  linarith

theorem diagonalCutoff_limit : Tendsto diagonalCutoff atTop (𝓝 (Real.pi^2/2)) := by
  let t (m : ℝ) := (1+2*m)⁻¹
  have hu : Tendsto (fun m : ℝ => 1+2*m) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_id (α := ℝ))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
    change m ≤ 1+2*m
    linarith
  have ht : Tendsto t atTop (𝓝[>] (0:ℝ)) := tendsto_inv_atTop_nhdsGT_zero.comp hu
  have hrange : ∀ᶠ m in atTop, 0 < t m ∧ t m ≤ 1 := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
    have h : 1 ≤ 1+2*m := by linarith
    refine ⟨inv_pos.mpr (lt_of_lt_of_le zero_lt_one h), ?_⟩
    simpa [t, one_div] using one_div_le_one_div_of_le zero_lt_one h
  have hunit : Tendsto t atTop (𝓝[Icc 0 1] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.mono_right inf_le_left, hrange.mono (fun _ h => ⟨h.1.le,h.2⟩)⟩
  have hR : Tendsto (fun m => oddPrimitive (t m)) atTop (𝓝 0) := by
    simpa only [oddPrimitive_zero, Function.comp_def] using
      (oddPrimitive_continuous 0 (show (0:ℝ) ∈ Icc 0 1 by simp)).tendsto.comp hunit
  have hL0 : HasDerivAt logPair 0 0 := by
    simpa using (logPair_deriv (t := 0) (by norm_num) (by norm_num))
  have hL : Tendsto (fun m => logPair (t m) / t m) atTop (𝓝 0) := by
    have h := hL0.tendsto_slope_zero_right.comp ht
    simpa [Function.comp_def, logPair, div_eq_mul_inv, mul_comm] using h
  have lim := (tendsto_const_nhds (x := Real.pi^2/2) |>.add (hL.const_mul 2)).sub (hR.const_mul 4)
  apply (show Tendsto (fun m => Real.pi^2/2 + 2*(logPair (t m)/t m) - 4*oddPrimitive (t m))
    atTop (𝓝 (Real.pi^2/2)) by simpa using lim).congr'
  filter_upwards [hrange] with m hm
  have h := cutoff_reciprocal hm.1 hm.2
  have e : ((t m)⁻¹-1)/2 = m := by simp [t]
  rw [e] at h
  simpa only [mul_div_assoc] using h.symm

/-- The strict upper half of the frozen read-once sharp constant challenge. -/
theorem strictUpper : StrictUpper := strictUpper_of_diagonalCutoff_limit diagonalCutoff_limit

end Fei.ReadOnceDrop
