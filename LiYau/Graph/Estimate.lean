import LiYau.Graph.Local
import LiYau.Graph.Geodesic
import LiYau.Graph.Volume
import LiYau.Tree.Weak

/-! # Scale-invariant kernel and weak-solution estimates on finite metric graphs -/
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace MetricGraph
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

variable {ι : Type*} {a b c d : ℝ}
namespace Network
variable (G : Network ι X) {i j : ι}

open LiYau.Tree FormData.IsDirichlet.Kernel
variable [Nonempty X]

include G in
theorem nontrivial : Nontrivial X := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,_⟩ := G.cover x
  have b : ∃ t > 0, t ∈ interior (G.edge i).dom := by
    rcases (G.edge i).shape with ⟨L,h,e⟩|e
    · rw [e,interior_Icc]
      exact ⟨L/2,by positivity,by exact ⟨by positivity,by linarith⟩⟩
    rw [e,interior_Ici]; exact ⟨1,one_pos,by simp⟩
  obtain ⟨t,p,j⟩ := b
  exact ⟨(G.edge i).γ t,(G.edge i).γ 0,fun h => p.ne' (G.glue j (G.edge i).start.1 h).2⟩

variable [Fintype ι]
def atlas : Tree.Atlas X := by
  let : Nontrivial X := G.nontrivial
  let : ProperSpace X := G.proper
  let : GeodesicSpace X := G.geodesic
  exact Classical.choice G.localTree.atlas

variable [MeasurableSpace X] [BorelSpace X]
/-- Example finite-graphs. Both constants depend only on the edge count.
Loops, parallel edges, and half-lines are allowed. -/
theorem estimates :
    let : Nontrivial X := G.nontrivial
    let : ProperSpace X := G.proper
    let : GeodesicSpace X := G.geodesic
    let : IsLocallyFiniteMeasure (μH[1] : Measure X) := G.locally_finite
    let T := G.atlas
    let C := 2*((Fintype.card ι : ℝ)+1)
    0 < treeA C ∧ 1 ≤ treeDelta C ∧ T.dirichlet.Kernel T.heatKernel ∧
      T.dirichlet.HasLY T.dominant T.heatKernel (treeA C) 0 (treeDelta C) ∧
      T.dirichlet.WeakLY T.dominant (treeA C) 0 (treeDelta C) := by
  intro _ _ _ _ T C
  have e (x : X) (r : ℝ) (i : 0 < r) := G.volume x i
  exact ⟨output_pos (tree_one C),output_ge (tree_one C),T.kernel,T.global e,T.weak_global e⟩

end Network
end MetricGraph
end
end LiYau
