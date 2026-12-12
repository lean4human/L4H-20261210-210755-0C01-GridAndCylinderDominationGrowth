-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth

open D5.S3.Combinatorics.Graph
open D5.S3.Combinatorics.Graph.Domination

private noncomputable def targetCount {m n : ℕ} (G : SimpleGraph (Fin m × Fin n)) : ℕ := by
  classical
  exact (Finset.filter
    (fun S : Finset (Fin m × Fin n) =>
      ∀ v, v ∈ (S : Set (Fin m × Fin n)) ∨
        ∃ w ∈ (S : Set (Fin m × Fin n)), G.Adj v w)
    (Finset.powerset (Finset.univ : Finset (Fin m × Fin n)))).card

private theorem targetCount_eq {m n : ℕ} (G : SimpleGraph (Fin m × Fin n)) :
    targetCount G = MertensGridGrowth.count G := by
  classical
  unfold targetCount MertensGridGrowth.count
  apply congrArg Finset.card
  apply Finset.ext
  intro S
  have hS : S ∈ (Finset.univ : Finset (Fin m × Fin n)).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ S)
  simp only [Finset.mem_filter, hS, true_and, DominatingSetAverage.mem_domSets,
    SimpleGraph.IsDominating]

theorem wishpool_solution : wishpool_target_prop := by
  have jointGrowth := MertensGridGrowth.result
  simp only [MertensGridGrowth.JointGrowth, ← targetCount_eq] at jointGrowth
  exact jointGrowth
