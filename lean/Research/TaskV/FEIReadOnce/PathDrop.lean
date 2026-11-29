import Research.TaskV.FEIReadOnce.BlockMass

namespace Fei.ReadOnceDrop
open Finset
variable {n : ℕ}

def blockSign (on : Bool) : ℝ := if on then 1 else -1

noncomputable def passProb (z : Bool × Formula n) := cubeMean (passWeight z.1 z.2)

/-- Offset inherited by the child when the sibling frequency is empty. -/
noncomputable def passOffset (z : Bool × Formula n) (t : ℝ) : ℝ :=
  blockSign z.1 + (t - blockSign z.1) / passProb z

private def zeroMode (s : Cube n) : ℝ := if s = ∅ then 1 else 0

private theorem coeff_const (c : ℝ) (s : Cube n) :
    realCoeff (fun _ => c) s = c * zeroMode s := by
  by_cases h : s = ∅
  · subst s; simp [realCoeff, cubeMean, character, zeroMode, Cube]
  · have hout : ¬s ⊆ ∅ := by simpa using h
    rw [realCoeff_outside (B := ∅) (fun _ _ _ => rfl) hout]
    simp [zeroMode, h]

private theorem coeff_sub_const (f : Cube n → ℝ) (t : ℝ) (s : Cube n) :
    realCoeff (fun x => f x - t) s = realCoeff f s - t * zeroMode s := by
  rw [← coeff_const]
  simp [realCoeff, cubeMean, sub_mul, sum_sub_distrib, sub_div]

noncomputable def shiftedCoeff (f : Cube n → Bool) (t : ℝ) (s : Cube n) :=
  coeff f s - t * zeroMode s

private theorem gate_affine (on : Bool) (a b : Formula n) (hd : Disjoint a.vars b.vars)
    (s : Cube n) (t : ℝ) :
    shiftedCoeff (applyGate on a b).eval t s =
      shiftedCoeff a.eval (blockSign on) (s \ b.vars) *
        realCoeff (passWeight on b) (s ∩ b.vars) + (blockSign on - t) * zeroMode s := by
  let c := blockSign on
  let g (x : Cube n) := (value a.eval x - c) * passWeight on b x
  have h (x : Cube n) : value (applyGate on a b).eval x - t = g x + (c - t) := by
    cases on <;> cases ha : a.eval x <;> cases hb : b.eval x <;>
      simp [applyGate, Formula.eval, passWeight, value, g, c, blockSign, ha, hb]
    all_goals ring
  have ha : SupportedOn b.varsᶜ (fun x => value a.eval x - c) := by
    intro x y hx
    simp only [value, a.eval_supported x y (fun j hj => hx j (mem_compl.mpr (disjoint_left.mp hd hj)))]
  have hb : SupportedOn b.vars (passWeight on b) :=
    fun x y hx => by simp only [passWeight, b.eval_supported x y hx]
  have add : realCoeff (fun x => g x + (c-t)) s = realCoeff g s + (c-t) * zeroMode s := by
    rw [← coeff_const]
    simp [realCoeff, cubeMean, add_mul, sum_add_distrib, add_div]
  change realCoeff (value (applyGate on a b).eval) s - t * zeroMode s = _
  rw [← coeff_sub_const, funext h, add]
  unfold g
  rw [realCoeff_split _ ha hb, coeff_sub_const]
  rfl

noncomputable def modeRatio (f : Cube n → Bool) (i : Fin n) (t : ℝ) (s : Cube n) : ℝ :=
  shiftedCoeff f t (s.erase i) / coeff f s

/-- A nonempty sibling mode resets the offset to the blocking sign. -/
theorem gate_mode_ratio (on : Bool) (a b : Formula n) (hd : Disjoint a.vars b.vars)
    (i : Fin n) (hi : i ∉ b.vars) (s : Cube n) (hs : i ∈ s)
    (hn : coeff (applyGate on a b).eval s ≠ 0) (t : ℝ) :
    modeRatio (applyGate on a b).eval i t s =
      modeRatio a.eval i (if s ∩ b.vars = ∅ then passOffset (on,b) t else blockSign on)
        (s \ b.vars) := by
  have den := coeff_gate_block on a b hd hi hs
  have nz := mul_ne_zero_iff.mp (den ▸ hn)
  have inter : s.erase i ∩ b.vars = s ∩ b.vars := by ext j; simp only [mem_inter, mem_erase]; grind
  have diff : s.erase i \ b.vars = (s \ b.vars).erase i := by ext j; simp [and_assoc]
  unfold modeRatio
  rw [gate_affine on a b hd, den, inter, diff]
  by_cases hv : s ∩ b.vars = ∅
  · have hz : realCoeff (passWeight on b) (s ∩ b.vars) = passProb (on,b) := by
      simp [hv, realCoeff, character, passProb]
    have hp : passProb (on,b) ≠ 0 := hz ▸ nz.2
    have he : s \ b.vars = s := by
      ext j
      have hh : ¬(j ∈ s ∧ j ∈ b.vars) := fun hj => notMem_empty j (hv ▸ mem_inter.mpr hj)
      simp only [mem_sdiff]; tauto
    rw [ite_eq_left hv, hz, he]
    rw [he] at nz
    unfold shiftedCoeff passOffset
    field_simp
    all_goals ring
  · have he : s.erase i ≠ ∅ := by
      intro hem
      apply hv
      rw [← inter, hem, empty_inter]
    simp only [ite_eq_right hv, zeroMode, ite_eq_right he, mul_zero, add_zero]
    field_simp [nz.1, nz.2]

/-- Start at the root and transport the offset to the leaf, resetting it at every hit. -/
noncomputable def pathOffset : List (Bool × Formula n) → ℝ → Cube n → ℝ
  | [], t, _ => t
  | z::bs, t, s => pathOffset bs
      (if s ∩ z.2.vars = ∅ then passOffset z t else blockSign z.1) s

private def RatioLaw (f : Cube n → Bool) (A : Cube n) (i : Fin n)
    (bs : List (Bool × Formula n)) : Prop :=
  ∀ s u, (∀ j ∈ A, j ∈ s ↔ j ∈ u) → i ∈ s → coeff f s ≠ 0 → ∀ t,
    |modeRatio f i t s| = |pathOffset bs t u|

private theorem extend_ratio (on : Bool) (a b : Formula n) (i : Fin n)
    (hd : Disjoint a.vars b.vars) (hi : i ∉ b.vars)
    (ih : RatioLaw a.eval a.vars i (a.siblingBlocks i)) :
    RatioLaw (applyGate on a b).eval (a.vars ∪ b.vars) i ((on,b)::a.siblingBlocks i) := by
  intro s u hu hs hn t
  rw [gate_mode_ratio on a b hd i hi s hs hn]
  have den := coeff_gate_block on a b hd hi hs
  have nz := mul_ne_zero_iff.mp (den ▸ hn)
  have hb : s ∩ b.vars = u ∩ b.vars := by
    ext j
    by_cases hj : j ∈ b.vars
    · simp [hj, hu j (mem_union_right _ hj)]
    · simp [hj]
  have ha : ∀ j ∈ a.vars, j ∈ s \ b.vars ↔ j ∈ u := by
    intro j hj
    simp [disjoint_left.mp hd hj, hu j (mem_union_left _ hj)]
  rw [ih _ u ha (mem_sdiff.mpr ⟨hs,hi⟩) nz.1, hb]
  rfl

private theorem node_ratio (on : Bool) (a b : Formula n) (i : Fin n)
    (hd : Disjoint a.vars b.vars) (ha : RatioLaw a.eval a.vars i (a.siblingBlocks i))
    (hb : RatioLaw b.eval b.vars i (b.siblingBlocks i)) :
    let g := applyGate on a b
    RatioLaw g.eval g.vars i (g.siblingBlocks i) := by
  dsimp only
  have hv : (applyGate on a b).vars = a.vars ∪ b.vars := by cases on <;> rfl
  rw [hv]
  by_cases hi : i ∈ a.vars
  · have hs : (applyGate on a b).siblingBlocks i = (on,b)::a.siblingBlocks i := by
      cases on <;> simp [applyGate, Formula.siblingBlocks, hi]
    rw [hs]
    exact extend_ratio on a b i hd (disjoint_left.mp hd hi) ha
  · have hs : (applyGate on a b).siblingBlocks i = (on,a)::b.siblingBlocks i := by
      cases on <;> simp [applyGate, Formula.siblingBlocks, hi]
    have hc : (applyGate on a b).eval = (applyGate on b a).eval := by
      funext x
      cases on <;> simp [applyGate, Formula.eval, Bool.and_comm, Bool.or_comm]
    rw [hs, hc, union_comm]
    exact extend_ratio on b a i hd.symm hi hb

private theorem lit_ratio (j : Fin n) (neg : Bool) (i : Fin n) :
    RatioLaw (Formula.lit j neg).eval {j} i [] := by
  intro s u _ hs hn t
  let a : Formula n := .lit j neg
  have dep : SupportedOn {j} (value a.eval) := fun x y h => by
    simp only [value, a.eval_supported x y h]
  have hsub : s ⊆ {j} := by
    by_contra! hout
    exact hn (realCoeff_outside dep (by simpa using hout))
  have hij : i = j := mem_singleton.mp (hsub hs)
  subst j
  have heq : s = {i} := subset_antisymm hsub (singleton_subset_iff.mpr hs)
  subst s
  have chi (x : Cube n) : character {i} x = if i ∈ x then -1 else 1 := by
    unfold character
    simp only [prod_ite_mem, prod_const]
    by_cases h : i ∈ x <;> simp [inter_comm x, h]
  have mean0 : cubeMean (character {i}) = 0 := by
    have h := realCoeff_outside (s := {i}) (B := ∅) (f := fun _ => 1)
      (fun _ _ _ => rfl) (by simp)
    simpa [realCoeff] using h
  have v (x : Cube n) : value a.eval x = (if neg then -1 else 1) * character {i} x := by
    cases neg <;> by_cases h : i ∈ x <;> simp [value, a, Formula.eval, chi, h]
  have va : coeff a.eval ∅ = 0 := by
    change realCoeff (value a.eval) ∅ = _
    simp only [realCoeff, v, character, Finset.notMem_empty, ite_false, prod_const_one, mul_one]
    change cubeMean (fun x => (if neg then -1 else 1) * character {i} x) = 0
    unfold cubeMean at mean0 ⊢
    rw [← mul_sum, mul_div_assoc, mean0, mul_zero]
  have vb : coeff a.eval {i} = if neg then -1 else 1 := by
    have sqv (x : Cube n) : value a.eval x * character {i} x = (if neg then -1 else 1) := by
      rw [v, chi]; split_ifs <;> norm_num
    simp only [coeff, sqv]
    cases neg <;> simp [Cube]
  change |(coeff a.eval (({i} : Cube n).erase i) - t * zeroMode (({i} : Cube n).erase i)) /
    coeff a.eval {i}| = |t|
  cases neg <;> simp [zeroMode, va, vb]

private theorem formula_ratio (a : Formula n) (i : Fin n) (hr : a.ReadOnce) :
    RatioLaw a.eval a.vars i (a.siblingBlocks i) := by
  induction a with
  | const b =>
    intro s u _ hs hn
    have dep : SupportedOn (∅ : Cube n) (value (Formula.const b).eval) := fun _ _ _ => rfl
    exact (hn (realCoeff_outside dep (fun h => (notMem_empty i) (h hs)))).elim
  | lit j neg => exact lit_ratio j neg i
  | conj a b ha hb => exact node_ratio true a b i hr.2.2 (ha hr.1) (hb hr.2.1)
  | disj a b ha hb => exact node_ratio false a b i hr.2.2 (ha hr.1) (hb hr.2.1)

theorem mode_ratio_on_path (a : Formula n) (i : Fin n) (hr : a.ReadOnce) (s : Cube n)
    (hs : i ∈ s) (hn : coeff a.eval s ≠ 0) (t : ℝ) :
    |modeRatio a.eval i t s| = |pathOffset (a.siblingBlocks i) t s| :=
  formula_ratio a i hr s s (fun _ _ => Iff.rfl) hs hn t

noncomputable def emptyOffset : List (Bool × Formula n) → ℝ → ℝ
  | [], t => t
  | z::bs, t => emptyOffset bs (passOffset z t)

/-- Signed displacement accumulated from the leaf to the root. -/
noncomputable def pathDrift : List (Bool × Formula n) → ℝ
  | [] => 0
  | z::bs => pathDrift bs + blockSign z.1 * ((passProduct (z::bs))⁻¹ - (passProduct bs)⁻¹)

theorem emptyOffset_eq (bs : List (Bool × Formula n)) (t : ℝ) :
    emptyOffset bs t = t / passProduct bs - pathDrift bs := by
  induction bs generalizing t with
  | nil => simp [emptyOffset, passProduct, pathDrift]
  | cons z bs ih =>
    rw [emptyOffset, ih, pathDrift]
    simp [passOffset, passProduct, passProb, div_eq_mul_inv, mul_inv_rev]
    all_goals ring

private theorem offset_miss (bs : List (Bool × Formula n)) (s : Cube n)
    (h : ∀ z ∈ bs, s ∩ z.2.vars = ∅) (t : ℝ) : pathOffset bs t s = emptyOffset bs t := by
  induction bs generalizing t with
  | nil => rfl
  | cons z bs ih =>
    obtain ⟨hz,hs⟩ := List.forall_mem_cons.mp h
    simp only [pathOffset, hz, ite_true, emptyOffset, ih hs]

private theorem offset_first (outer inner : List (Bool × Formula n)) (z : Bool × Formula n)
    (s : Cube n) (hem : ∀ w ∈ inner, s ∩ w.2.vars = ∅) (hh : s ∩ z.2.vars ≠ ∅) (t : ℝ) :
    pathOffset (outer ++ z::inner) t s = emptyOffset inner (blockSign z.1) := by
  induction outer generalizing t with
  | nil => simp [pathOffset, hh, offset_miss inner s hem]
  | cons w ws ih => exact ih _

theorem first_hit_ratio (a : Formula n) (i : Fin n) (hr : a.ReadOnce) (s : Cube n)
    (hs : i ∈ s) (hn : coeff a.eval s ≠ 0) (outer inner : List (Bool × Formula n))
    (z : Bool × Formula n) (hpath : a.siblingBlocks i = outer ++ z::inner)
    (hem : ∀ w ∈ inner, s ∩ w.2.vars = ∅) (hh : s ∩ z.2.vars ≠ ∅) :
    |coeff a.eval (s.erase i) / coeff a.eval s| =
      |pathDrift inner - blockSign z.1 / passProduct inner| := by
  have h := mode_ratio_on_path a i hr s hs hn 0
  rw [hpath, offset_first outer inner z s hem hh, emptyOffset_eq, abs_sub_comm] at h
  simpa [modeRatio, shiftedCoeff] using h

theorem no_hit_ratio (a : Formula n) (i : Fin n) (hr : a.ReadOnce) (s : Cube n)
    (hs : i ∈ s) (hn : coeff a.eval s ≠ 0) (hem : ∀ w ∈ a.siblingBlocks i, s ∩ w.2.vars = ∅) :
    |coeff a.eval (s.erase i) / coeff a.eval s| = |pathDrift (a.siblingBlocks i)| := by
  have h := mode_ratio_on_path a i hr s hs hn 0
  rw [offset_miss _ _ hem, emptyOffset_eq] at h
  simpa [modeRatio, shiftedCoeff] using h

noncomputable def hitCharge (z : Bool × Formula n) (inner : List (Bool × Formula n)) : ℝ :=
  dropKernel |pathDrift inner - blockSign z.1 / passProduct inner|

private noncomputable def hitValue : List (Bool × Formula n) → Cube n → ℝ
  | [], _ => 0
  | z::bs, s => hitValue bs s + (if (∀ w ∈ bs, s ∩ w.2.vars = ∅) ∧ s ∩ z.2.vars ≠ ∅
      then 1 else 0) * hitCharge z bs

/-- Sum of the first-hit probabilities times their entropy kernels. -/
noncomputable def pathHitSum : List (Bool × Formula n) → ℝ
  | [] => 0
  | z::bs => pathHitSum bs + (passProduct bs - passProduct bs * passProb z) * hitCharge z bs

private theorem kernel_partition (bs : List (Bool × Formula n)) (t : ℝ) (s : Cube n) :
    dropKernel |pathOffset bs t s| = hitValue bs s +
      (if ∀ w ∈ bs, s ∩ w.2.vars = ∅ then 1 else 0) * dropKernel |emptyOffset bs t| := by
  induction bs generalizing t with
  | nil => simp [pathOffset, hitValue, emptyOffset]
  | cons z bs ih =>
    rw [pathOffset, ih, hitValue, emptyOffset]
    simp only [List.forall_mem_cons]
    by_cases hm : ∀ w ∈ bs, s ∩ w.2.vars = ∅
    · by_cases hz : s ∩ z.2.vars = ∅
      · rw [ite_eq_left hm, ite_eq_left hz, ite_eq_left (And.intro hz hm),
          ite_eq_right (fun h => h.2 hz)]
        ring
      · rw [ite_eq_left hm, ite_eq_right hz, ite_eq_left (And.intro hm hz),
          ite_eq_right (fun h => hz h.1)]
        simp [hitCharge, emptyOffset_eq, abs_sub_comm (blockSign z.1 / passProduct bs)]
    · have nh : ¬((∀ w ∈ bs, s ∩ w.2.vars = ∅) ∧ s ∩ z.2.vars ≠ ∅) := fun h => hm h.1
      have ne : ¬(s ∩ z.2.vars = ∅ ∧ ∀ w ∈ bs, s ∩ w.2.vars = ∅) := fun h => hm h.2
      rw [ite_eq_right hm, ite_eq_right nh, ite_eq_right ne]
      ring

private theorem mass_add_scale (f : Cube n → Bool) (i : Fin n) (w k : Cube n → ℝ) (c : ℝ) :
    spectralMass f i (fun s => w s + k s * c) = spectralMass f i w + spectralMass f i k * c := by
  simp only [spectralMass, mul_add, sum_add_distrib, ← mul_assoc, sum_mul]

private theorem mass_hits (a : Formula n) (i : Fin n) (hr : a.ReadOnce)
    (hi : 0 < influenceAt a.eval i) (bs outer : List (Bool × Formula n))
    (hs : a.siblingBlocks i = outer ++ bs) :
    spectralMass a.eval i (hitValue bs) = influenceAt a.eval i * pathHitSum bs := by
  induction bs generalizing outer with
  | nil => simp [hitValue, pathHitSum, spectralMass]
  | cons z bs ih =>
    rcases z with ⟨on,b⟩
    have ht := ih (outer ++ [(on,b)]) (by simpa [List.append_assoc] using hs)
    have hp := first_hit_probability a i hr hi outer bs on b hs
    have hm := (div_eq_iff hi.ne').mp hp
    change spectralMass _ _ (fun s => hitValue bs s + _ * hitCharge (on,b) bs) = _
    rw [mass_add_scale, ht, hm, pathHitSum]
    unfold passProb
    ring

private theorem drop_as_mass (f : Cube (n+1) → Bool) (i : Fin (n+1)) :
    drop f i = spectralMass f i (fun s => dropKernel |modeRatio f i 0 s|) := by
  rw [drop_eq_sum_kernel, spectralMass, sum_cube_split i]
  have ha (s : Cube n) : i ∉ withoutCoord i s := by simp [withoutCoord, mem_map]
  simp [ha, modeRatio, shiftedCoeff, mass]

/-- Exact normalized full entropy drop for a finite read-once formula. -/
theorem normalized_drop_path_sum (a : Formula (n+1)) (i : Fin (n+1)) (hr : a.ReadOnce)
    (hi : 0 < influenceAt a.eval i) :
    let bs := a.siblingBlocks i
    drop a.eval i / influenceAt a.eval i =
      pathHitSum bs + passProduct bs * dropKernel |pathDrift bs| := by
  let bs := a.siblingBlocks i
  have transport : spectralMass a.eval i (fun s => dropKernel |modeRatio a.eval i 0 s|) =
      spectralMass a.eval i (fun s => dropKernel |pathOffset bs 0 s|) := by
    apply sum_congr rfl
    intro s _
    by_cases h : i ∈ s
    · by_cases hn : coeff a.eval s = 0
      · simp [h, mass, hn]
      · dsimp only
        rw [mode_ratio_on_path a i hr s h hn]
    · simp [h]
  have hp := (div_eq_iff hi.ne').mp (all_empty_probability a i hr hi)
  have ht := mass_hits a i hr hi bs [] rfl
  rw [drop_as_mass, transport, funext (kernel_partition bs 0), mass_add_scale, ht, hp, emptyOffset_eq]
  simp only [zero_div, zero_sub, abs_neg]
  change (_ + _ * influenceAt a.eval i * _) / influenceAt a.eval i = _
  field_simp
  all_goals ring

end Fei.ReadOnceDrop
