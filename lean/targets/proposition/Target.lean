import Mathlib

open Finset SimpleGraph

def wishpool_target_prop : Prop := by
  classical
  let count {m n : ℕ} (G : SimpleGraph (Fin m × Fin n)) : ℕ :=
    ((univ : Finset (Fin m × Fin n)).powerset.filter fun S =>
      ∀ v, v ∈ (S : Set (Fin m × Fin n)) ∨
        ∃ w ∈ (S : Set (Fin m × Fin n)), G.Adj v w).card
  let growth (a m n : ℕ) : ℝ := (a : ℝ) ^ (1 / (m * n : ℕ) : ℝ)
  exact
    ∃ μ : ℝ, μ ∈ Set.Icc 1 2 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, 3 ≤ N ∧ ∀ m n : ℕ, N ≤ m → N ≤ n →
        |growth (count (pathGraph m □ pathGraph n)) m n - μ| < ε ∧
        |growth (count (cycleGraph m □ pathGraph n)) m n - μ| < ε
