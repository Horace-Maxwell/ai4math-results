import Research.TaskV.FEIReadOnce.WalshPair

namespace Fei.ReadOnceDrop
open Finset

noncomputable def cubeMean {n : ℕ} (v : Cube n → ℝ) : ℝ :=
  (∑ x, v x) / (2 : ℝ)^n

private theorem mean_faces {n : ℕ} (i : Fin (n+1)) (v : Cube (n+1) → ℝ) :
    cubeMean v = (cubeMean (fun x => v (withoutCoord i x)) +
      cubeMean (fun x => v (insert i (withoutCoord i x)))) / 2 := by
  simp only [cubeMean, sum_cube_split i v, pow_succ]
  ring

/-- The Walsh inner product equals the uniform inner product of the sign functions. -/
theorem walsh_inner {n : ℕ} (f g : Cube n → Bool) :
    ∑ s, coeff f s * coeff g s = cubeMean (fun x => value f x * value g x) := by
  induction n with
  | zero =>
    have hd : (default : Cube 0) = ∅ := Subsingleton.elim _ _
    simp [cubeMean, coeff, character, Cube, hd]
  | succ n ih =>
    let i : Fin (n+1) := 0
    let inner (b : Bool) := ∑ s, coeff (fixCoord f i b) s * coeff (fixCoord g i b) s
    calc
      _ = (inner false + inner true) / 2 := by
        unfold inner
        rw [sum_cube_split i, ← sum_add_distrib, ← sum_add_distrib, sum_div]
        apply sum_congr rfl
        intro s _
        obtain ⟨f₀, f₁⟩ := coeff_fixCoord_pair f i s
        obtain ⟨g₀, g₁⟩ := coeff_fixCoord_pair g i s
        rw [f₀, f₁, g₀, g₁]
        ring
      _ = _ := by
        unfold inner
        rw [ih, ih, mean_faces i (fun x => value f x * value g x)]
        rfl

/-- Indicator that the two settings of the coordinate give different Boolean outputs. -/
def pivotal {n : ℕ} (f : Cube n → Bool) (i : Fin n) (x : Cube n) : ℝ :=
  if f (x.erase i) = f (insert i x) then 0 else 1

private theorem energy_distance {n : ℕ} (f g : Cube n → Bool) :
    (∑ s, (coeff f s - coeff g s)^2 / 4) = cubeMean (fun x => if f x = g x then 0 else 1) := by
  calc
    _ = ((∑ s, coeff f s * coeff f s) + (∑ s, coeff g s * coeff g s) -
          2 * ∑ s, coeff f s * coeff g s) / 4 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by
      simp only [walsh_inner, cubeMean]
      rw [← add_div, ← mul_div_assoc, ← sub_div, mul_sum, ← sum_add_distrib, ← sum_sub_distrib,
        div_right_comm, sum_div]
      congr 1
      apply sum_congr rfl
      intro x _
      cases hf : f x <;> cases hg : g x <;> norm_num [value, hf, hg]

/-- Spectral influence is the uniform probability of a pivotal input. -/
theorem influenceAt_eq_pivotal {n : ℕ} (f : Cube n → Bool) (i : Fin n) :
    influenceAt f i = cubeMean (pivotal f i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [influenceAt_eq_sum_pair]
    have ha (x : Cube n) : i ∉ withoutCoord i x := by simp [withoutCoord, mem_map]
    calc
      _ = ∑ s, (coeff (fixCoord f i false) s - coeff (fixCoord f i true) s)^2 / 4 := by
        apply sum_congr rfl
        intro s _
        obtain ⟨hp, hm⟩ := coeff_fixCoord_pair f i s
        rw [hp, hm]
        ring
      _ = _ := by
        rw [energy_distance, mean_faces i (pivotal f i)]
        simp [pivotal, fixCoord, erase_eq_of_notMem, ha, withoutCoord]

/-- Agreement on the listed coordinates determines the result. -/
def SupportedOn {n : ℕ} {α : Type*} (s : Cube n) (f : Cube n → α) : Prop :=
  ∀ x y, (∀ j ∈ s, j ∈ x ↔ j ∈ y) → f x = f y

private def mix {n : ℕ} (s x y : Cube n) := (x ∩ s) ∪ (y \ s)

private theorem mix_twice {n : ℕ} (s x y : Cube n) :
    mix s (mix s x y) (mix s y x) = x := by
  ext j
  by_cases hj : j ∈ s <;> simp [mix, hj]

/-- Uniform cube averages factor for functions of disjoint sets of coordinates. -/
theorem mean_mul_disjoint {n : ℕ} {s t : Cube n} {f g : Cube n → ℝ}
    (hf : SupportedOn s f) (hg : SupportedOn t g) (hst : Disjoint s t) :
    cubeMean (fun x => f x * g x) = cubeMean f * cubeMean g := by
  let swap : Cube n × Cube n ≃ Cube n × Cube n :=
    { toFun := fun (x,y) => (mix s x y, mix s y x)
      invFun := fun (x,y) => (mix s x y, mix s y x)
      left_inv := fun (x,y) => by simp [mix_twice]
      right_inv := fun (x,y) => by simp [mix_twice] }
  have left (x y : Cube n) : f (mix s x y) = f x :=
    hf _ _ fun j hj => by simp [mix, hj]
  have right (x y : Cube n) : g (mix s x y) = g y :=
    hg _ _ fun j hj => by
      have hs : j ∉ s := fun h => Finset.disjoint_left.mp hst h hj
      simp [mix, hs]
  have eqsum := swap.sum_comp (fun z => f z.1 * g z.1)
  change (∑ z : Cube n × Cube n, f (mix s z.1 z.2) * g (mix s z.1 z.2)) =
    ∑ z : Cube n × Cube n, f z.1 * g z.1 at eqsum
  simp only [left, right, Fintype.sum_prod_type] at eqsum
  simp [Cube, nsmul_eq_mul, ← mul_sum, ← sum_mul] at eqsum
  unfold cubeMean
  field_simp
  linarith

theorem Formula.eval_supported {n : ℕ} (a : Formula n) : SupportedOn a.vars a.eval := by
  induction a with
  | const b => intro x y h; rfl
  | lit i neg =>
    intro x y h
    have eqi := h i (by simp [vars])
    cases neg <;> simp [eval, eqi]
  | conj a b ha hb =>
    intro x y h
    exact congrArg₂ (· && ·) (ha x y (fun j hj => h j (mem_union_left _ hj)))
      (hb x y (fun j hj => h j (mem_union_right _ hj)))
  | disj a b ha hb =>
    intro x y h
    exact congrArg₂ (· || ·) (ha x y (fun j hj => h j (mem_union_left _ hj)))
      (hb x y (fun j hj => h j (mem_union_right _ hj)))

private theorem pivotal_supported {n : ℕ} (a : Formula n) (i : Fin n) :
    SupportedOn a.vars (pivotal a.eval i) := by
  intro x y h
  have e := a.eval_supported (x.erase i) (y.erase i) (fun j hj => by simp [h j hj])
  have u := a.eval_supported (insert i x) (insert i y) (fun j hj => by simp [h j hj])
  simp only [pivotal, e, u]

/-- AND passes its left input when the sibling is true, OR when it is false. -/
def passWeight {n : ℕ} (isAnd : Bool) (b : Formula n) (x : Cube n) : ℝ :=
  if b.eval x = isAnd then 1 else 0

theorem influenceAt_gate {n : ℕ} (a b : Formula n) (i : Fin n) (isAnd : Bool)
    (hab : Disjoint a.vars b.vars) (hi : i ∉ b.vars) :
    influenceAt (if isAnd then (Formula.conj a b).eval else (Formula.disj a b).eval) i =
      influenceAt a.eval i * cubeMean (passWeight isAnd b) := by
  have passSupp : SupportedOn b.vars (passWeight isAnd b) := by
    intro x y h
    simp only [passWeight, b.eval_supported x y h]
  have point (x : Cube n) :
      pivotal (if isAnd then (Formula.conj a b).eval else (Formula.disj a b).eval) i x =
        pivotal a.eval i x * passWeight isAnd b x := by
    have eq₀ := b.eval_supported (x.erase i) x (fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji])
    have eq₁ := b.eval_supported (insert i x) x (fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji])
    cases isAnd <;> cases hb : b.eval x <;>
      simp [pivotal, passWeight, Formula.eval, eq₀, eq₁, hb]
  rw [influenceAt_eq_pivotal, influenceAt_eq_pivotal, ← mean_mul_disjoint (pivotal_supported a i) passSupp hab]
  exact congrArg cubeMean (funext point)

private noncomputable def gateFactors {n : ℕ} (isAnd : Bool) (i : Fin n) (a b : Formula n)
    (left right : List ℝ) : List ℝ :=
  if i ∈ a.vars then cubeMean (passWeight isAnd b) :: left
  else cubeMean (passWeight isAnd a) :: right

/-- Sibling pass probabilities from root to leaf. An absent coordinate contributes
    a terminal zero factor, and a literal bearing the coordinate has empty product one. -/
noncomputable def Formula.pathFactors {n : ℕ} (i : Fin n) : Formula n → List ℝ
  | .const _ => [0]
  | .lit j _ => if i = j then [] else [0]
  | .conj a b => gateFactors true i a b (a.pathFactors i) (b.pathFactors i)
  | .disj a b => gateFactors false i a b (a.pathFactors i) (b.pathFactors i)

private theorem gateFactors_prod {n : ℕ} (isAnd : Bool) (a b : Formula n) (i : Fin n)
    (hab : Disjoint a.vars b.vars) (left right : List ℝ)
    (ha : influenceAt a.eval i = left.prod) (hb : influenceAt b.eval i = right.prod) :
    influenceAt (if isAnd then (Formula.conj a b).eval else (Formula.disj a b).eval) i =
      (gateFactors isAnd i a b left right).prod := by
  by_cases hi : i ∈ a.vars
  · rw [influenceAt_gate a b i isAnd hab (Finset.disjoint_left.mp hab hi), ha]
    simp [gateFactors, hi, mul_comm]
  · have swap : (if isAnd then (Formula.conj a b).eval else (Formula.disj a b).eval) =
          (if isAnd then (Formula.conj b a).eval else (Formula.disj b a).eval) := by
      funext x
      cases isAnd <;> simp [Formula.eval, Bool.and_comm, Bool.or_comm]
    rw [swap, influenceAt_gate b a i isAnd hab.symm hi, hb]
    simp [gateFactors, hi, mul_comm]

/-- On a read-once formula the frozen spectral influence is the product along the path. -/
theorem influenceAt_path_prod {n : ℕ} (a : Formula n) (i : Fin n) (hr : a.ReadOnce) :
    influenceAt a.eval i = (a.pathFactors i).prod := by
  induction a with
  | const b => simp [influenceAt_eq_pivotal, Formula.pathFactors, pivotal, Formula.eval, cubeMean]
  | lit j neg =>
    rw [influenceAt_eq_pivotal]
    by_cases h : i = j
    · subst j
      cases neg <;> simp [Formula.pathFactors, pivotal, Formula.eval, cubeMean, Cube]
    · have hj := Ne.symm h
      cases neg <;> simp [Formula.pathFactors, pivotal, Formula.eval, cubeMean, h, hj]
  | conj a b ha hb =>
    exact gateFactors_prod true a b i hr.2.2 _ _ (ha hr.1) (hb hr.2.1)
  | disj a b ha hb =>
    exact gateFactors_prod false a b i hr.2.2 _ _ (ha hr.1) (hb hr.2.1)

end Fei.ReadOnceDrop
