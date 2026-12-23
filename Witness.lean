import ReversibleQuintics

/-! Exact coefficients of the shifted Shi pullback. -/
noncomputable section
namespace ReversibleQuintics
open QuadraticODE FourCycles

/-- Coordinates in the order used in the paper. -/
theorem example16_eq (x y : ℝ) :
    example16 (x,y) =
      (y * Shi.Y (y^2 - 20000001) (x^2 - 1), x * Shi.X (y^2 - 20000001) (x^2 - 1)) := by
  simp only [example16, pull, square, Shi.eval, sub_eq_add_neg]

#print axioms example16_eq
end ReversibleQuintics
