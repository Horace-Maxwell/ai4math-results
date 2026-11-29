import Research.TaskV.FEIReadOnce.Realize

namespace Fei.ReadOnceDrop

theorem check_upper : StrictUpper := strictUpper
theorem check_lower : SharpFromBelow := sharpFromBelow

/-- The attainable ratios for finite formulas at coordinates of positive influence. -/
def attainableRatios : Set ℝ := {x | ∃ (n : ℕ) (a : Formula (n+1)) (i : Fin (n+1)),
  a.ReadOnce ∧ 0 < influenceAt a.eval i ∧ x = drop a.eval i / influenceAt a.eval i}

/-- The least upper bound in the original question, including nonattainment. -/
theorem exact_supremum : IsLUB attainableRatios (Real.pi^2/2) ∧
    Real.pi^2/2 ∉ attainableRatios := by
  have upper {x : ℝ} (hx : x ∈ attainableRatios) : x < Real.pi^2/2 := by
    obtain ⟨n,a,i,hr,hi,rfl⟩ := hx
    exact (div_lt_iff₀ hi).mpr (check_upper n a i hr hi)
  refine ⟨⟨fun _ hx => (upper hx).le, ?_⟩, fun h => (lt_irrefl _) (upper h)⟩
  intro y hy
  by_contra! h
  obtain ⟨n,a,i,hr,hi,hd⟩ := check_lower y h
  have hmem : drop a.eval i / influenceAt a.eval i ∈ attainableRatios := ⟨n,a,i,hr,hi,rfl⟩
  exact (not_lt_of_ge (hy hmem)) ((lt_div_iff₀ hi).mpr hd)

-- Four disjoint blocks of three variables and one distinguished leaf.
example : ∃ a : Formula 13, a.ReadOnce ∧ influenceAt a.eval 0 = (7/8:ℝ)^4 ∧
    (a.siblingBlocks 0).length = 4 ∧ LowerGridPath (8/7) (a.siblingBlocks 0) := by
  convert realize_lower_grid 3 4 using 1
  norm_num

#print StrictUpper
#print SharpFromBelow
#print axioms Fei.ReadOnceDrop.strictUpper
#print axioms Fei.ReadOnceDrop.diagonalIntegral_limit
#print axioms Fei.ReadOnceDrop.exists_dyadic_lower_sum
#print axioms Fei.ReadOnceDrop.lowerGridPath_bound
#print axioms Fei.ReadOnceDrop.sharpFromBelow_of_lowerGridPaths
#print axioms Fei.ReadOnceDrop.realize_lower_grid
#print axioms Fei.ReadOnceDrop.sharpFromBelow
#print axioms Fei.ReadOnceDrop.check_upper
#print axioms Fei.ReadOnceDrop.check_lower
#print axioms Fei.ReadOnceDrop.exact_supremum

end Fei.ReadOnceDrop
