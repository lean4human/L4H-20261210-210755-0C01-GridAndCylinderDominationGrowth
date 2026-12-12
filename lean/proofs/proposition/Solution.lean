-- trureturing-ref: fca071cf48479747718d76e99737324269da6f70
import Target
import D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth

open Finset SimpleGraph

private noncomputable def targetCount {m n : ℕ} (G : SimpleGraph (Fin m × Fin n)) : ℕ := by
  classical
  exact ((univ : Finset (Fin m × Fin n)).powerset.filter fun S =>
    ∀ v, v ∈ (S : Set (Fin m × Fin n)) ∨
      ∃ w ∈ (S : Set (Fin m × Fin n)), G.Adj v w).card

private theorem targetCount_eq {m n : ℕ} (G : SimpleGraph (Fin m × Fin n)) :
    targetCount G =
      D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth.count G := by
  classical
  let e : Finset (Fin m × Fin n) ↪ Set (Fin m × Fin n) :=
    ⟨fun S => (S : Set (Fin m × Fin n)), Finset.coe_injective⟩
  have h :
      ((univ : Finset (Fin m × Fin n)).powerset.filter fun (S : Set (Fin m × Fin n)) =>
        ∀ v, v ∈ S ∨ ∃ w ∈ S, G.Adj v w) =
        (D5.S3.Combinatorics.Graph.DominatingSetAverage.domSets G).map e := by
    ext S
    simp [D5.S3.Combinatorics.Graph.DominatingSetAverage.domSets,
      SimpleGraph.IsDominating, e]
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, ha⟩
  change
    ((univ : Finset (Fin m × Fin n)).powerset.filter fun (S : Set (Fin m × Fin n)) =>
      ∀ v, v ∈ S ∨ ∃ w ∈ S, G.Adj v w).card =
      (D5.S3.Combinatorics.Graph.DominatingSetAverage.domSets G).card
  rw [h, Finset.card_map]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  simpa only [wishpool_target_prop,
    D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth.JointGrowth,
    D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth.grid,
    D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth.cylinder,
    D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth.growth,
    ← targetCount_eq, targetCount] using
    D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth.result
