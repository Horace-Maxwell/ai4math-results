import Research.TaskV.FEIReadOnce.GateInfluence

namespace Fei.ReadOnceDrop
open Finset
variable {n : ℕ}

/-- Walsh coefficient of a real-valued signal in the frozen normalization. -/
noncomputable def realCoeff (f : Cube n → ℝ) (s : Cube n) : ℝ :=
  cubeMean (fun x => f x * character s x)

private theorem char_swap (s x : Cube n) : character s x = character x s := by
  simp only [character, prod_ite_mem, prod_const, inter_comm x s]

private theorem char_split (s B x : Cube n) :
    character s x = character (s \ B) x * character (s ∩ B) x := by
  rw [char_swap s, char_swap (s \ B), char_swap (s ∩ B)]
  unfold character
  have hd : Disjoint (s \ B) (s ∩ B) := disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2
  rw [← prod_union hd]
  congr 1
  ext j
  grind

private theorem char_depends {s A : Cube n} (h : s ⊆ A) : SupportedOn A (character s) := by
  intro x y hxy
  rw [char_swap s x, char_swap s y]
  exact prod_congr rfl (fun j hj => by simp [hxy j (h hj)])

private theorem prod_depends {A : Cube n} {f g : Cube n → ℝ}
    (hf : SupportedOn A f) (hg : SupportedOn A g) : SupportedOn A (fun x => f x * g x) :=
  fun x y h => congrArg₂ (· * ·) (hf x y h) (hg x y h)

theorem realCoeff_split (B : Cube n) {f g : Cube n → ℝ}
    (hf : SupportedOn Bᶜ f) (hg : SupportedOn B g) (s : Cube n) :
    realCoeff (fun x => f x * g x) s = realCoeff f (s \ B) * realCoeff g (s ∩ B) := by
  unfold realCoeff
  have step (x : Cube n) : f x * g x * character s x =
      (f x * character (s \ B) x) * (g x * character (s ∩ B) x) := by
    rw [char_split s B]; ring
  simp_rw [step]
  exact mean_mul_disjoint (prod_depends hf (char_depends (by intro j hj; simpa using (mem_sdiff.mp hj).2)))
    (prod_depends hg (char_depends inter_subset_right)) disjoint_compl_left

private theorem mean_char_zero {s : Cube n} (hs : s.Nonempty) : cubeMean (character s) = 0 := by
  obtain ⟨j,hj⟩ := hs
  let sign (k : Fin n) : ℝ := if k ∈ s then -1 else 1
  have h := Finset.prod_one_add (f := sign) (univ : Cube n)
  simp only [powerset_univ] at h
  change (∑ x : Cube n, ∏ k ∈ x, sign k) / _ = _
  rw [← h, prod_eq_zero (mem_univ j) (by simp [sign, hj]), zero_div]

theorem realCoeff_outside {B s : Cube n} {f : Cube n → ℝ} (hf : SupportedOn B f)
    (hs : ¬s ⊆ B) : realCoeff f s = 0 := by
  have h := realCoeff_split B (f := fun _ => 1) (fun _ _ _ => rfl) hf s
  have hzero : realCoeff (fun _ => 1) (s \ B) = 0 := by
    simpa [realCoeff] using mean_char_zero (sdiff_nonempty.mpr hs)
  simpa [hzero] using h

private theorem pass_depends (on : Bool) (b : Formula n) :
    SupportedOn b.vars (passWeight on b) :=
  fun x y h => by simp only [passWeight, b.eval_supported x y h]

def applyGate (on : Bool) (a b : Formula n) := if on then Formula.conj a b else Formula.disj a b

private theorem value_outside_sibling {a b : Formula n} (hd : Disjoint a.vars b.vars) :
    SupportedOn b.varsᶜ (value a.eval) := by
  intro x y h
  unfold value
  rw [a.eval_supported x y (fun j hj => h j (mem_compl.mpr (disjoint_left.mp hd hj)))]

/-- For a frequency containing the active coordinate, the blocking part has no coefficient. -/
theorem coeff_gate_block (on : Bool) (a b : Formula n) {i : Fin n} {s : Cube n}
    (hd : Disjoint a.vars b.vars) (hi : i ∉ b.vars) (his : i ∈ s) :
    coeff (applyGate on a b).eval s =
      coeff a.eval (s \ b.vars) * realCoeff (passWeight on b) (s ∩ b.vars) := by
  let block (x : Cube n) : ℝ := (if on then 1 else -1) * (1 - passWeight on b x)
  have hb : SupportedOn b.vars block := fun x y h => by
    simp only [block, pass_depends on b x y h]
  have decomp (x : Cube n) : value (applyGate on a b).eval x =
      value a.eval x * passWeight on b x + block x := by
    cases on <;> cases ha : a.eval x <;> cases hb' : b.eval x <;>
      norm_num [applyGate, value, Formula.eval, block, passWeight, ha, hb']
  change realCoeff (value (applyGate on a b).eval) s = _
  have add (f g : Cube n → ℝ) :
      realCoeff (fun x => f x + g x) s = realCoeff f s + realCoeff g s := by
    simp [realCoeff, cubeMean, add_mul, sum_add_distrib, add_div]
  rw [funext decomp, add, realCoeff_outside hb (fun h => hi (h his)), add_zero]
  exact realCoeff_split _ (value_outside_sibling hd) (pass_depends on b) s

/-- Partition the frequency sum by its restrictions to a block and its complement. -/
private theorem sum_by_block (B : Cube n) (g : Cube n → ℝ) :
    ∑ s, g s = ∑ u ∈ Bᶜ.powerset, ∑ v ∈ B.powerset, g (u ∪ v) := by
  rw [← sum_product']
  apply sum_nbij' (fun s => (s \ B, s ∩ B)) (fun p => p.1 ∪ p.2)
  · intro s _
    simp only [mem_product, mem_powerset]
    exact ⟨fun j hj => mem_compl.mpr (mem_sdiff.mp hj).2, inter_subset_right⟩
  · simp
  · intro s _
    ext j
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    have hu' := mem_powerset.mp hu
    have hv' := mem_powerset.mp hv
    apply Prod.ext <;> ext j <;> simp only [mem_sdiff, mem_union, mem_inter]
    · have aux : j ∈ u → j ∉ B := fun hj => mem_compl.mp (hu' hj)
      have aux₂ : j ∈ v → j ∈ B := fun h => hv' h
      tauto
    · have aux : j ∈ u → j ∉ B := fun hj => mem_compl.mp (hu' hj)
      have aux₂ : j ∈ v → j ∈ B := fun h => hv' h
      tauto
  · intro s _
    congr 1
    ext j
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto

noncomputable def spectralMass (f : Cube n → Bool) (i : Fin n) (w : Cube n → ℝ) : ℝ :=
  ∑ s, (if i ∈ s then mass f s else 0) * w s

private theorem spectralMass_one (f : Cube n → Bool) (i : Fin n) :
    spectralMass f i (fun _ => 1) = influenceAt f i := by simp [spectralMass, influenceAt]

/-- Product law for an arbitrary test on each side of a disjoint gate. -/
theorem spectralMass_tensor (on : Bool) (a b : Formula n) (i : Fin n)
    (hd : Disjoint a.vars b.vars) (hi : i ∉ b.vars) (w k : Cube n → ℝ) :
    spectralMass (applyGate on a b).eval i (fun s => w (s \ b.vars) * k (s ∩ b.vars)) =
      spectralMass a.eval i w * ∑ v ∈ b.vars.powerset, realCoeff (passWeight on b) v ^ 2 * k v := by
  let A (s : Cube n) := (if i ∈ s then mass a.eval s else 0) * w s
  have small : spectralMass a.eval i w = ∑ u ∈ b.varsᶜ.powerset, A u := by
    symm
    apply sum_subset (subset_univ _)
    intro s _ hs
    have hz : realCoeff (value a.eval) s = 0 :=
      realCoeff_outside (value_outside_sibling hd) (fun h => hs (mem_powerset.mpr h))
    change coeff a.eval s = 0 at hz
    by_cases h : i ∈ s <;> simp [A, h, mass, hz]
  rw [small]
  unfold spectralMass
  rw [sum_by_block b.vars, sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  have H₁ := mem_powerset.mp hu
  have H₂ := mem_powerset.mp hv
  have du : (u ∪ v) \ b.vars = u := by
    ext j
    have a₁ : j ∈ u → j ∉ b.vars := fun h => mem_compl.mp (H₁ h)
    have a₂ : j ∈ v → j ∈ b.vars := fun h => H₂ h
    simp only [mem_sdiff, mem_union]; tauto
  have dv : (u ∪ v) ∩ b.vars = v := by
    ext j
    have a₁ : j ∈ u → j ∉ b.vars := fun h => mem_compl.mp (H₁ h)
    have a₂ : j ∈ v → j ∈ b.vars := fun h => H₂ h
    simp only [mem_inter, mem_union]; tauto
  have hiv : i ∉ v := fun h => hi (H₂ h)
  by_cases hui : i ∈ u
  · have h := coeff_gate_block on a b hd hi (mem_union_left v hui)
    rw [du, dv] at h
    simp [A, hui, du, dv, mass, h]
    ring
  · simp [A, hui, hiv]

private theorem gate_influence (on : Bool) (a b : Formula n) (i : Fin n)
    (hd : Disjoint a.vars b.vars) (hi : i ∉ b.vars) :
    influenceAt (applyGate on a b).eval i = influenceAt a.eval i * cubeMean (passWeight on b) := by
  cases on
  · exact influenceAt_gate a b i false hd hi
  · exact influenceAt_gate a b i true hd hi

private theorem block_energy (on : Bool) (b : Formula n) (i : Fin n) (hi : i ∉ b.vars) :
    ∑ v ∈ b.vars.powerset, realCoeff (passWeight on b) v ^ 2 = cubeMean (passWeight on b) := by
  let a : Formula n := .lit i false
  have hd : Disjoint a.vars b.vars := by simpa [a, Formula.vars] using hi
  have hone : influenceAt a.eval i = 1 := by
    simp [influenceAt_eq_pivotal, pivotal, a, Formula.eval, cubeMean, Cube]
  have h := spectralMass_tensor on a b i hd hi (fun _ => 1) (fun _ => 1)
  simpa [spectralMass_one, gate_influence on a b i hd hi, hone] using h.symm

/-- Conditions on the Walsh frequency inside one sibling's variables. -/
inductive BlockEvent where
  | free | empty | hit
  deriving DecidableEq

def BlockEvent.indicator (e : BlockEvent) (v : Cube n) : ℝ :=
  match e with
  | .free => 1
  | .empty => if v = ∅ then 1 else 0
  | .hit => if v = ∅ then 0 else 1

def BlockEvent.prob (e : BlockEvent) (p : ℝ) : ℝ :=
  match e with
  | .free => 1
  | .empty => p
  | .hit => 1-p

private theorem block_charge (on : Bool) (b : Formula n) (i : Fin n) (hi : i ∉ b.vars)
    (e : BlockEvent) :
    (∑ v ∈ b.vars.powerset, realCoeff (passWeight on b) v ^ 2 * e.indicator v) =
      cubeMean (passWeight on b) * e.prob (cubeMean (passWeight on b)) := by
  let Z := passWeight on b
  have atZero : realCoeff Z ∅ = cubeMean Z := by simp [realCoeff, character]
  have emptySum : (∑ v ∈ b.vars.powerset, realCoeff Z v ^ 2 * BlockEvent.empty.indicator v) =
      cubeMean Z ^ 2 := by
    simp [BlockEvent.indicator, mul_ite, atZero]
  cases e with
  | free => simpa [BlockEvent.indicator, BlockEvent.prob] using block_energy on b i hi
  | empty => simpa [BlockEvent.prob, sq] using emptySum
  | hit =>
    have complement (v : Cube n) : realCoeff Z v ^ 2 * BlockEvent.hit.indicator v =
        realCoeff Z v ^ 2 - realCoeff Z v ^ 2 * BlockEvent.empty.indicator v := by
      by_cases h : v = ∅ <;> simp [BlockEvent.indicator, h]
    change (∑ v ∈ b.vars.powerset, realCoeff Z v ^ 2 * BlockEvent.hit.indicator v) = _
    simp_rw [complement]
    rw [sum_sub_distrib, emptySum, block_energy on b i hi]
    simp only [BlockEvent.prob, Z]
    ring

/-- Ordered from the root towards the queried leaf. -/
def Formula.siblingBlocks (i : Fin n) : Formula n → List (Bool × Formula n)
  | .const _ | .lit _ _ => []
  | .conj a b => if i ∈ a.vars then (true,b) :: a.siblingBlocks i else (true,a) :: b.siblingBlocks i
  | .disj a b => if i ∈ a.vars then (false,b) :: a.siblingBlocks i else (false,a) :: b.siblingBlocks i

def testBlocks : List (Bool × Formula n) → List BlockEvent → Cube n → ℝ
  | (_,b)::bs, e::es, s => testBlocks bs es s * e.indicator (s ∩ b.vars)
  | _, _, _ => 1

noncomputable def eventProduct : List (Bool × Formula n) → List BlockEvent → ℝ
  | (on,b)::bs, e::es => eventProduct bs es * e.prob (cubeMean (passWeight on b))
  | _, _ => 1

private theorem blocks_vars (a : Formula n) (i : Fin n) :
    ∀ z ∈ a.siblingBlocks i, z.2.vars ⊆ a.vars := by
  induction a with
  | const _ | lit _ _ => simp [Formula.siblingBlocks]
  | conj a b ha hb | disj a b ha hb =>
    intro z hz
    by_cases h : i ∈ a.vars
    · simp only [Formula.siblingBlocks, ite_eq_left h, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact subset_union_right
      · exact (ha _ hz).trans subset_union_left
    · simp only [Formula.siblingBlocks, ite_eq_right h, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact subset_union_left
      · exact (hb _ hz).trans subset_union_right

private theorem test_supported {A : Cube n} (bs : List (Bool × Formula n))
    (hs : ∀ z ∈ bs, z.2.vars ⊆ A) (es : List BlockEvent) : SupportedOn A (testBlocks bs es) := by
  induction bs generalizing es with
  | nil => intro x y h; cases es <;> rfl
  | cons z bs ih =>
    rcases z with ⟨on,b⟩
    cases es with
    | nil => intro x y h; rfl
    | cons e es =>
      intro x y h
      have hxy : x ∩ b.vars = y ∩ b.vars := by
        ext j
        by_cases hj : j ∈ b.vars
        · simp [hj, h j (hs (on,b) (by simp) hj)]
        · simp [hj]
      have ht := ih (fun w hw => hs w (List.mem_cons_of_mem _ hw)) es x y h
      simp only [testBlocks, ht, hxy]

private theorem extend_event (on : Bool) (a b : Formula n) (i : Fin n)
    (hd : Disjoint a.vars b.vars) (hi : i ∉ b.vars)
    (ih : ∀ es, spectralMass a.eval i (testBlocks (a.siblingBlocks i) es) =
      influenceAt a.eval i * eventProduct (a.siblingBlocks i) es) (es : List BlockEvent) :
    spectralMass (applyGate on a b).eval i (testBlocks ((on,b)::a.siblingBlocks i) es) =
      influenceAt (applyGate on a b).eval i * eventProduct ((on,b)::a.siblingBlocks i) es := by
  cases es with
  | nil => simp [testBlocks, eventProduct, spectralMass_one]
  | cons e es =>
    let w := testBlocks (a.siblingBlocks i) es
    have hw := test_supported (a.siblingBlocks i) (blocks_vars a i) es
    have heq (s : Cube n) : w s = w (s \ b.vars) := by
      apply hw
      intro j hj
      simp [disjoint_left.mp hd hj]
    have lift : testBlocks ((on,b)::a.siblingBlocks i) (e::es) =
        fun s => w (s \ b.vars) * e.indicator (s ∩ b.vars) :=
      funext fun s => congrArg (· * e.indicator (s ∩ b.vars)) (heq s)
    rw [lift, spectralMass_tensor on a b i hd hi, block_charge on b i hi e,
      gate_influence on a b i hd hi]
    change spectralMass a.eval i (testBlocks (a.siblingBlocks i) es) * _ = _
    rw [ih]
    simp only [eventProduct]
    ring

private theorem node_event (on : Bool) (a b : Formula n) (i : Fin n) (hd : Disjoint a.vars b.vars)
    (ihA : ∀ es, spectralMass a.eval i (testBlocks (a.siblingBlocks i) es) =
      influenceAt a.eval i * eventProduct (a.siblingBlocks i) es)
    (ihB : ∀ es, spectralMass b.eval i (testBlocks (b.siblingBlocks i) es) =
      influenceAt b.eval i * eventProduct (b.siblingBlocks i) es) (es : List BlockEvent) :
    let g := applyGate on a b
    spectralMass g.eval i (testBlocks (g.siblingBlocks i) es) =
      influenceAt g.eval i * eventProduct (g.siblingBlocks i) es := by
  dsimp only
  by_cases hi : i ∈ a.vars
  · have hs : (applyGate on a b).siblingBlocks i = (on,b)::a.siblingBlocks i := by
      cases on <;> simp [applyGate, Formula.siblingBlocks, hi]
    rw [hs]
    exact extend_event on a b i hd (disjoint_left.mp hd hi) ihA es
  · have hs : (applyGate on a b).siblingBlocks i = (on,a)::b.siblingBlocks i := by
      cases on <;> simp [applyGate, Formula.siblingBlocks, hi]
    have hc : (applyGate on a b).eval = (applyGate on b a).eval := by
      funext x
      cases on <;> simp [applyGate, Formula.eval, Bool.and_comm, Bool.or_comm]
    rw [hs, hc]
    exact extend_event on b a i hd.symm hi ihB es

/-- Under coordinate spectral mass, any prescribed pattern of empty/nonempty
    sibling blocks has product probability after normalization by the influence. -/
theorem path_event_mass (a : Formula n) (i : Fin n) (hr : a.ReadOnce) (es : List BlockEvent) :
    spectralMass a.eval i (testBlocks (a.siblingBlocks i) es) =
      influenceAt a.eval i * eventProduct (a.siblingBlocks i) es := by
  induction a generalizing es with
  | const b | lit j neg =>
    cases es <;> simp [Formula.siblingBlocks, testBlocks, eventProduct, spectralMass_one]
  | conj a b ha hb => exact node_event true a b i hr.2.2 (ha hr.1) (hb hr.2.1) es
  | disj a b ha hb => exact node_event false a b i hr.2.2 (ha hr.1) (hb hr.2.1) es

noncomputable def passProduct (bs : List (Bool × Formula n)) : ℝ :=
  (bs.map (fun z => cubeMean (passWeight z.1 z.2))).prod

private theorem empty_test (bs : List (Bool × Formula n)) (s : Cube n) :
    testBlocks bs (List.replicate bs.length .empty) s =
      if ∀ z ∈ bs, s ∩ z.2.vars = ∅ then 1 else 0 := by
  induction bs with
  | nil => simp [testBlocks]
  | cons z bs ih =>
    rcases z with ⟨on,b⟩
    simp only [List.length_cons, List.replicate_succ, testBlocks, BlockEvent.indicator, ih,
      List.forall_mem_cons]
    split_ifs <;> simp_all

private theorem empty_product (bs : List (Bool × Formula n)) :
    eventProduct bs (List.replicate bs.length .empty) = passProduct bs := by
  induction bs with
  | nil => simp [eventProduct, passProduct]
  | cons z bs ih =>
    rcases z with ⟨on,b⟩
    simp [List.replicate_succ, eventProduct, BlockEvent.prob, ih, passProduct, mul_comm]

private theorem free_prefix (outer rest : List (Bool × Formula n)) (es : List BlockEvent) (s : Cube n) :
    testBlocks (outer ++ rest) (List.replicate outer.length .free ++ es) s = testBlocks rest es s ∧
    eventProduct (outer ++ rest) (List.replicate outer.length .free ++ es) = eventProduct rest es := by
  induction outer with
  | nil => simp
  | cons z outer ih =>
    rcases z with ⟨on,b⟩
    simpa [List.replicate_succ, testBlocks, eventProduct, BlockEvent.indicator, BlockEvent.prob] using ih

/-- The last list contains exactly the siblings closer to the leaf than the designated block.
    Under positive influence, the mass of the first nonempty block is the drop in prefix products. -/
theorem first_hit_probability (a : Formula n) (i : Fin n) (hr : a.ReadOnce)
    (hi : 0 < influenceAt a.eval i) (outer inner : List (Bool × Formula n))
    (on : Bool) (b : Formula n) (hs : a.siblingBlocks i = outer ++ (on,b)::inner) :
    spectralMass a.eval i (fun s =>
      if (∀ z ∈ inner, s ∩ z.2.vars = ∅) ∧ s ∩ b.vars ≠ ∅ then 1 else 0) /
      influenceAt a.eval i =
      passProduct inner - passProduct inner * cubeMean (passWeight on b) := by
  let tailTests : List BlockEvent := .hit :: List.replicate inner.length .empty
  let tests := List.replicate outer.length BlockEvent.free ++ tailTests
  have law := path_event_mass a i hr tests
  rw [hs] at law
  have ht (s : Cube n) : testBlocks (outer ++ (on,b)::inner) tests s =
      if (∀ z ∈ inner, s ∩ z.2.vars = ∅) ∧ s ∩ b.vars ≠ ∅ then 1 else 0 := by
    rw [(free_prefix outer ((on,b)::inner) tailTests s).1]
    simp only [tailTests, testBlocks, empty_test, BlockEvent.indicator]
    split_ifs <;> simp_all
  rw [funext ht, (free_prefix outer ((on,b)::inner) tailTests ∅).2] at law
  rw [law]
  simp only [tailTests, eventProduct, empty_product, BlockEvent.prob]
  field_simp

/-- All sibling frequencies are empty with probability equal to the full pass product. -/
theorem all_empty_probability (a : Formula n) (i : Fin n) (hr : a.ReadOnce)
    (hi : 0 < influenceAt a.eval i) :
    spectralMass a.eval i (fun s =>
      if ∀ z ∈ a.siblingBlocks i, s ∩ z.2.vars = ∅ then 1 else 0) / influenceAt a.eval i =
      passProduct (a.siblingBlocks i) := by
  let bs := a.siblingBlocks i
  have h := path_event_mass a i hr (List.replicate bs.length .empty)
  change spectralMass a.eval i (testBlocks bs _) = influenceAt a.eval i * eventProduct bs _ at h
  rw [funext (empty_test bs), empty_product] at h
  rw [h]
  field_simp
  rfl

end Fei.ReadOnceDrop
