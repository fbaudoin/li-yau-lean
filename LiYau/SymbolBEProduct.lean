import LiYau.SymbolBE

/-! # Product rules for the iterated energy calculation -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
set_option backward.isDefEq.respectTransparency false
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {v : X → ℝ}
local notation "G" => A.pair

theorem pair_reg (b : CMDiff ∞ v) (c : CMDiff ∞ f) : CMDiff ∞ (G v f) :=
  VectorForm.smooth (A.grad b) c

theorem pair_leibniz (b : CMDiff ∞ v) (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) :
    G v (f*g) x = f x * G v g x + g x * G v f x :=
  VectorForm.horizontal_mul (A.grad b) c d x

theorem pair_plus (b : CMDiff ∞ v) (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) :
    G v (f+g) x = G v f x + G v g x :=
  congrFun (field_add (A.grad b) c d) x

theorem pair_scale (b : CMDiff ∞ v) (c : CMDiff ∞ f) (r : ℝ) (x : X) :
    G v (r • f) x = r * G v f x :=
  congrFun (field_scale (A.grad b) r c) x

theorem product_energy (c : CMDiff ∞ f) (d : CMDiff ∞ g) :
    G (f*g) (f*g) = (g*g)*G f f + (f*g)*G f g + (f*g)*G f g + (f*f)*G g g := by
  ext x
  rw [A.pair_leibniz (c.mul d) c d,A.pair_comm (f*g) g,A.pair_comm (f*g) f,
    A.pair_leibniz d c d,A.pair_leibniz c c d,A.pair_comm g f]
  simp only [Pi.mul_apply,Pi.add_apply]
  ring

theorem mixed_square (f g : X → ℝ) (x : X) :
    (G f g x)^2 ≤ G f f x * G g g x := by
  let a := mvfderiv I f x
  let b := mvfderiv I g x
  have H (r : ℝ) : 0 ≤ G f f x + 2*r*G f g x + r^2 * G g g x := by
    have e := A.nonneg x (a + r • b)
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,A.symm x a b] at e
    change 0 ≤ a (A.map x a) + 2*r*b (A.map x a) + r^2*b (A.map x b)
    linarith
  exact discrim_le_zero (a:=G g g x) (b:=2*G f g x) (c:=G f f x)
    (fun r => by linarith [H r]) |> fun h => by unfold discrim at h;linarith
end DiffusionSymbol
end
end LiYau
