import SquareReduction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! The quotient in the companion note. Here m = k+1, the number of
prescribed reflection lines. No smoothness assumption on the target
field is needed for either identity. -/
noncomputable section
namespace ReversibleQuintics.Mirrors
open QuadraticODE Complex
open scoped ComplexConjugate

def invariants (k : ℕ) (z : ℂ) : Point :=
  (z.re^2 + z.im^2, (z^(k+1)).re)

def raiseField (k : ℕ) (V : VF) (z : ℂ) : ℂ :=
  let v := V (invariants k z)
  I * (conj (z^k) * ↑(v.1/2) - z * ↑(v.2/((k:ℝ)+1)))

private theorem reflects (k : ℕ) {w : ℂ} (hw : w^(k+1) = 1)
    (hu : w.re^2 + w.im^2 = 1) (z : ℂ) :
    invariants k (w * conj z) = invariants k z := by
  apply Prod.ext
  · simp [invariants]
    linear_combination (z.re^2+z.im^2)*hu
  · simp [invariants,mul_pow,hw,← map_pow]

/-- Reflection in a line through zero has the form z ↦ w * conj z.
The conditions on w select the m equally spaced lines. -/
theorem reversing (k : ℕ) (V : VF) {w : ℂ} (hw : w^(k+1) = 1)
    (hu : w.re^2 + w.im^2 = 1) (z : ℂ) :
    raiseField k V (w * conj z) = -(w * conj (raiseField k V z)) := by
  have hn : w * conj w = 1 := by
    apply Complex.ext <;> simp
    · nlinarith
    · ring
  have he : conj (w^k) = w := by
    calc
      _ = conj (w^k) * (w * conj w) := by rw [hn,mul_one]
      _ = w * conj (w^(k+1)) := by rw [pow_succ,map_mul]; ring
      _ = w := by simp [hw]
  have hz : conj ((conj z)^k) = z^k := by simp
  simp only [raiseField,reflects k hw hu,mul_pow,map_mul,map_sub,
    he,hz,starRingEnd_self_apply,Complex.conj_I,Complex.conj_ofReal]
  ring

private theorem velocities (k : ℕ) (V : VF) (z : ℂ) :
    let v := V (invariants k z)
    let w := raiseField k V z
    (2*z.re*w.re + 2*z.im*w.im, ((↑(k+1 : ℕ) : ℂ) * z^k * w).re) =
      (z^(k+1)).im • v := by
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  apply Prod.ext <;>
    simp only [raiseField,pow_succ,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.natCast_re,Complex.natCast_im,Nat.cast_add,Nat.cast_one,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im] <;>
    field_simp <;> ring

/-- The factor Im(z^m) can have either sign. No division at a mirror. -/
theorem projection (k : ℕ) (V : VF) {z : ℝ → ℂ} {t : ℝ}
    (h : HasDerivAt z (raiseField k V (z t)) t) :
    HasDerivAt (fun r => invariants k (z r))
      ((z t ^ (k+1)).im • V (invariants k (z t))) t := by
  have hx := reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hy := imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hs := (hx.pow 2).add (hy.pow 2)
  have ht := reCLM.hasFDerivAt.comp_hasDerivAt t (h.pow (k+1))
  rw [← velocities k V (z t)]
  convert! hs.prodMk ht using 1
  apply Prod.ext <;> simp

/-- In a sector the quotient is s' = P(s) + b t,
t' = Q(s) + t R(s). Use the first velocity as the new second coordinate. -/
theorem lienard (P Q R : ℝ → ℝ) (b : ℝ) {s u : ℝ → ℝ} {a D : ℝ}
    (hP : HasDerivAt P D (s a)) (hs : HasDerivAt s (P (s a)+b*u a) a)
    (hu : HasDerivAt u (Q (s a)+u a*R (s a)) a) :
    HasDerivAt (fun t => P (s t)+b*u t)
      ((D+R (s a))*(P (s a)+b*u a) + b*Q (s a)-P (s a)*R (s a)) a := by
  convert! (hP.comp a hs).add (hu.const_mul b) using 1
  ring

#print axioms reversing
#print axioms projection
#print axioms lienard
end ReversibleQuintics.Mirrors
