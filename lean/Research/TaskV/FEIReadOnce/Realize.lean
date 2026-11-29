import Research.TaskV.FEIReadOnce.LowerApproximation

namespace Fei.ReadOnceDrop
open Finset

variable {n : ℕ}

/-- A sibling on s blocks precisely on the one all-absent assignment to s.
    Its polarity is chosen for the parent gate. -/
private theorem exists_sibling (s : Cube n) (on : Bool) :
    ∃ b : Formula n, b.vars = s ∧ b.ReadOnce ∧
      ∀ x, b.eval x = on ↔ ¬ Disjoint x s := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.const (!on), rfl, trivial, ?_⟩
    cases on <;> simp [Formula.eval]
  | @insert j s hj ih =>
    obtain ⟨b, hb, hr, he⟩ := ih
    cases on with
    | false =>
      refine ⟨.conj (.lit j true) b, ?_, ?_, ?_⟩
      · simp [Formula.vars, hb]
      · exact ⟨trivial, hr, by simpa [Formula.vars, hb] using hj⟩
      · intro x
        simp [Formula.eval, he, Finset.disjoint_insert_right]
    | true =>
      refine ⟨.disj (.lit j false) b, ?_, ?_, ?_⟩
      · simp [Formula.vars, hb]
      · exact ⟨trivial, hr, by simpa [Formula.vars, hb] using hj⟩
      · intro x
        simp [Formula.eval, he, Finset.disjoint_insert_right]
        tauto

/-- Count all extensions of the unique blocking assignment to the whole cube. -/
private theorem sibling_probability (s : Cube n) (on : Bool) (b : Formula n)
    (he : ∀ x, b.eval x = on ↔ ¬ Disjoint x s) :
    passProb (on,b) = 1-(1/2:ℝ)^s.card := by
  classical
  have point (x : Cube n) : passWeight on b x =
      1 - (if Disjoint x s then (1:ℝ) else 0) := by
    simp only [passWeight, he]
    split_ifs <;> norm_num
  have coll : univ.filter (fun x : Cube n => Disjoint x s) = (univ \ s).powerset := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    rw [Finset.disjoint_left]
    simp only [subset_iff, mem_sdiff, mem_univ, true_and]
  have hcard : s.card ≤ n := by simpa using card_le_univ s
  have hpow : (2:ℝ)^n = 2^(n-s.card)*2^s.card := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  unfold passProb cubeMean
  simp only [point, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_boole, coll,
    card_powerset, card_sdiff_of_subset (subset_univ _), Fintype.card_fin, Cube, Fintype.card_finset]
  push_cast
  rw [one_div, inv_pow]
  field_simp
  nlinarith only [hpow]

/-- Allocate d disjoint blocks of width ν from an arbitrary pool that excludes i. -/
private theorem realize_pool (ν : ℕ) (i : Fin n) (d : ℕ)
    (pool : Cube n) (hi : i ∉ pool) (size : pool.card = d*ν) :
    ∃ a : Formula n, a.vars = insert i pool ∧ a.ReadOnce ∧
      influenceAt a.eval i = (1-(1/2:ℝ)^ν)^d ∧
      (a.siblingBlocks i).length = d ∧ LowerGridPath (1-(1/2:ℝ)^ν)⁻¹ (a.siblingBlocks i) := by
  classical
  induction d generalizing pool with
  | zero =>
    have hp : pool = ∅ := card_eq_zero.mp (by simpa using size)
    subst pool
    let a : Formula n := .lit i false
    refine ⟨a, by simp [a, Formula.vars], trivial, ?_, rfl, trivial⟩
    rw [influenceAt_path_prod a i trivial]
    simp [a, Formula.pathFactors]
  | succ d ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨s, hs, hw⟩ := exists_subset_card_eq (show ν ≤ pool.card by omega)
    have rest : (pool \ s).card = d*ν := by rw [card_sdiff_of_subset hs, size, hw]; omega
    obtain ⟨a, hv, hr, hI, hlen, hpath⟩ := ih (pool \ s)
      (fun h => hi (mem_sdiff.mp h).1) rest
    let on : Bool := decide (pathDrift (a.siblingBlocks i) ≤ 0)
    have orient : blockSign on * pathDrift (a.siblingBlocks i) ≤ 0 := by
      by_cases h : pathDrift (a.siblingBlocks i) ≤ 0
      · simp [on, h, blockSign]
      · simp [on, h, blockSign]; linarith
    obtain ⟨b, hvb, hrb, he⟩ := exists_sibling s on
    have hprob := sibling_probability s on b he
    rw [hw] at hprob
    have ib : i ∉ b.vars := by rw [hvb]; exact fun h => hi (hs h)
    have ia : i ∈ a.vars := by simp [hv]
    have dis : Disjoint a.vars b.vars := by
      rw [hv, hvb, Finset.disjoint_left]
      intro j hj hjs
      rcases mem_insert.mp hj with rfl | hmem
      · exact hi (hs hjs)
      · exact (mem_sdiff.mp hmem).2 hjs
    let next := if on then Formula.conj a b else Formula.disj a b
    have path : next.siblingBlocks i = (on,b)::a.siblingBlocks i := by
      cases h : on <;> simp [next, h, Formula.siblingBlocks, ia]
    have vals : next.vars = insert i pool := by
      have hu : (pool \ s) ∪ s = pool := sdiff_union_of_subset hs
      cases h : on <;> simp [next, h, Formula.vars, hv, hvb, insert_union, hu]
    have reads : next.ReadOnce := by
      cases h : on <;> simp [next, h, Formula.ReadOnce, hr, hrb, dis]
    refine ⟨next, vals, reads, ?_, by simp [path, hlen], ?_⟩
    · have gate := influenceAt_gate a b i on dis ib
      have ev : next.eval = (if on then (Formula.conj a b).eval else (Formula.disj a b).eval) := by
        cases h : on <;> simp [next,h]
      rw [ev,gate,hI,pow_succ]
      exact congrArg ((1-(1/2:ℝ)^ν)^d * ·) hprob
    · rw [path]
      exact ⟨hpath, by simpa using hprob, orient⟩

theorem realize_lower_grid (ν d : ℕ) :
    ∃ a : Formula (d*ν+1), a.ReadOnce ∧
      influenceAt a.eval 0 = (1-(1/2:ℝ)^ν)^d ∧ (a.siblingBlocks 0).length = d ∧
        LowerGridPath (1-(1/2:ℝ)^ν)⁻¹ (a.siblingBlocks 0) := by
  let pool : Cube (d*ν+1) := univ.erase 0
  obtain ⟨a, _, hr, hi, hl, hp⟩ := realize_pool ν 0 d pool (by simp [pool])
    (by simp [pool, card_erase_of_mem])
  exact ⟨a,hr,hi,hl,hp⟩

/-- Every threshold below π²/2 is exceeded by a relevant coordinate of a finite formula. -/
theorem sharpFromBelow : SharpFromBelow := by
  apply sharpFromBelow_of_lowerGridPaths
  intro ν d hν
  obtain ⟨a,hr,hi,hl,hp⟩ := realize_lower_grid ν d
  refine ⟨d*ν,a,0,hr,?_,hl,hp⟩
  rw [hi]
  exact pow_pos (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hν.ne')) d

end Fei.ReadOnceDrop
