import Solution
import SquareReduction

/-!
Gerko's `Solution` supplies the exact quadratic theorem. The analytic
hypotheses for the square pullback remain explicit in the final statement.
-/
noncomputable section
namespace ReversibleQuintics
open QuadraticODE

def example16 : VF := pull (-1,-20000001) FourCycles.Shi.field.eval

theorem sharp_of_transfer (avoid : AxisAvoidance) (transfer : BranchTransfer) :
    SharpSquareBound :=
  sharp_of_claim Palomar.bound avoid transfer

#print axioms sharp_of_transfer
end ReversibleQuintics

#check ReversibleQuintics.sharp_of_transfer
