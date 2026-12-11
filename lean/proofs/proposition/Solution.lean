-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph
open D5.S3.Combinatorics.Graph.Domination

private theorem targetCount_eq {m n : ℕ} (G : SimpleGraph (Fin m × Fin n))
    [DecidablePred (fun S : Finset (Fin m × Fin n) =>
      ∀ v, v ∈ (S : Set (Fin m × Fin n)) ∨
        ∃ w ∈ (S : Set (Fin m × Fin n)), G.Adj v w)] :
    ((univ : Finset (Fin m × Fin n)).powerset.filter (fun S =>
      ∀ v, v ∈ (S : Set (Fin m × Fin n)) ∨
        ∃ w ∈ (S : Set (Fin m × Fin n)), G.Adj v w)).card =
      MertensGridGrowth.count G := by
  unfold MertensGridGrowth.count DominatingSetAverage.domSets
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter, SimpleGraph.IsDominating]

-- Trureturing revision 5f1bb01d92f79c036c93b564d2a7931573620ef4.
theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, targetCount_eq, MertensGridGrowth.JointGrowth,
    MertensGridGrowth.grid, MertensGridGrowth.cylinder, MertensGridGrowth.growth]
    using MertensGridGrowth.result
