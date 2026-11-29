import Research.TaskV.FEIReadOnce.Challenge

namespace Fei.ReadOnceDrop
open Finset

private def andPair : Formula 2 := .conj (.lit 0 false) (.lit 1 false)

example : andPair.ReadOnce := by simp [andPair, Formula.ReadOnce, Formula.vars]
example : ¬ (Formula.disj (.lit (0 : Fin 2) false) (.lit 0 true)).ReadOnce := by
  simp [Formula.ReadOnce, Formula.vars]
example : (Formula.lit (0 : Fin 1) true).eval ∅ = true := by decide
example : fixCoord andPair.eval (0 : Fin 2) false {0} = false := by decide
example : fixCoord andPair.eval (1 : Fin 2) true {0} = true := by decide
example : fixCoord (fun x : Cube 3 => decide (1 ∈ x ∧ 2 ∈ x)) 1 true {1} = true := by decide
example : fixCoord (fun x : Cube 3 => decide (1 ∈ x ∧ 2 ∈ x)) 1 true {0} = false := by decide

private theorem cube2 : (univ : Finset (Cube 2)) = {∅, {0}, {1}, {0,1}} := by decide
private theorem cube1 : (univ : Finset (Cube 1)) = {∅, {0}} := by decide

private theorem sumTwo (g : Cube 2 → ℝ) :
    (∑ s : Cube 2, g s) = g ∅ + (g {0} + (g {1} + g {0,1})) := by
  rw [cube2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem sumOne (g : Cube 1 → ℝ) : (∑ s : Cube 1, g s) = g ∅ + g {0} := by
  rw [cube1, Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem pairMass (s : Cube 2) : mass andPair.eval s = 1 / 4 := by
  have h := mem_univ s
  rw [cube2] at h
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    rw [mass, coeff, sumTwo] <;>
    norm_num [character, value, andPair, Formula.eval,
      Finset.prod_insert (by decide : (0 : Fin 2) ∉ ({1} : Cube 2))]

example : influenceAt andPair.eval 0 = 1 / 2 := by
  rw [influenceAt, sumTwo]
  norm_num [pairMass]

private theorem oneEntropy (g : Cube 1 → Bool) : entropyNatLog g = 0 := by
  rw [entropyNatLog, sumOne]
  unfold mass coeff
  rw [sumOne, sumOne]
  cases h0 : g ∅ <;> cases h1 : g {0} <;> norm_num [value, h0, h1, character]

example : drop andPair.eval 0 = Real.log 4 := by
  rw [drop, oneEntropy, oneEntropy]
  unfold entropyNatLog
  rw [sumTwo]
  simp only [pairMass, one_div, Real.log_inv]
  ring

end Fei.ReadOnceDrop
