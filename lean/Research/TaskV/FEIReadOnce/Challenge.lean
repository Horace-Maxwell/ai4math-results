import Research.TaskV.FEI.Challenge

/-! Read-once AND/OR formulas, natural-log Fourier entropy, and its full
    change under a single restriction. Points record their negative coordinates. -/
namespace Fei.ReadOnceDrop
open Finset

inductive Formula (n : ℕ) where
  | const (b : Bool)
  | lit (i : Fin n) (negated : Bool)
  | conj (left right : Formula n)
  | disj (left right : Formula n)
  deriving DecidableEq

def Formula.vars {n : ℕ} : Formula n → Finset (Fin n)
  | .const _ => ∅
  | .lit i _ => {i}
  | .conj a b | .disj a b => a.vars ∪ b.vars

def Formula.ReadOnce {n : ℕ} : Formula n → Prop
  | .const _ | .lit _ _ => True
  | .conj a b | .disj a b => a.ReadOnce ∧ b.ReadOnce ∧ Disjoint a.vars b.vars

def Formula.eval {n : ℕ} (a : Formula n) (x : Cube n) : Bool :=
  match a with
  | .const b => b
  | .lit i negated => if negated then decide (i ∉ x) else decide (i ∈ x)
  | .conj u v => u.eval x && v.eval x
  | .disj u v => u.eval x || v.eval x

noncomputable def entropyNatLog {n : ℕ} (f : Cube n → Bool) : ℝ :=
  ∑ s : Cube n, -(mass f s * Real.log (mass f s))

def fixCoord {n : ℕ} (f : Cube (n+1) → Bool) (i : Fin (n+1))
    (negative : Bool) (x : Cube n) : Bool :=
  let rest := x.map i.succAboveEmb
  f (if negative then insert i rest else rest)

noncomputable def influenceAt {n : ℕ} (f : Cube n → Bool) (i : Fin n) : ℝ :=
  ∑ s : Cube n, if i ∈ s then mass f s else 0

noncomputable def drop {n : ℕ} (f : Cube (n+1) → Bool) (i : Fin (n+1)) : ℝ :=
  entropyNatLog f - (entropyNatLog (fixCoord f i false) + entropyNatLog (fixCoord f i true)) / 2

def StrictUpper : Prop :=
  ∀ (n : ℕ) (a : Formula (n+1)) (i : Fin (n+1)),
    a.ReadOnce → 0 < influenceAt a.eval i →
    drop a.eval i < (Real.pi ^ 2 / 2) * influenceAt a.eval i

def SharpFromBelow : Prop :=
  ∀ c : ℝ, c < Real.pi ^ 2 / 2 →
    ∃ (n : ℕ) (a : Formula (n+1)) (i : Fin (n+1)),
      a.ReadOnce ∧ 0 < influenceAt a.eval i ∧ c * influenceAt a.eval i < drop a.eval i

end Fei.ReadOnceDrop
