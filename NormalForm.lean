import Nests

/-! A parity projection works directly on polynomial functions. The two
reflection identities are pointwise equalities of velocities. No condition
on the support or on the coefficients is assumed. -/
noncomputable section
namespace ReversibleQuintics
open QuadraticODE Set Axis
abbrev MP := QuadraticODE.Polynomial

def atMost (d : ℕ) (f : Point → ℝ) : Prop :=
  ∃ p : MP, p.totalDegree ≤ d ∧ ∀ z, f z = MvPolynomial.eval ![z.1,z.2] p

def degreeLE (d : ℕ) (F : VF) : Prop :=
  atMost d (fun z => (F z).1) ∧ atMost d (fun z => (F z).2)

namespace Parity
open MvPolynomial

private def pick (b : Bool) (i j : ℕ) : Prop :=
  if b then i % 2 = 0 ∧ j % 2 = 1 else i % 2 = 1 ∧ j % 2 = 0

open scoped Classical in
private def lower (b : Bool) (p : MP) : MP :=
  ∑ k ∈ p.support, if pick b (k 0) (k 1) then
    C (p.coeff k) * (X 0 ^ (k 0 / 2) * X 1 ^ (k 1 / 2)) else 0

private theorem lower_le (b : Bool) {n : ℕ} {p : MP} (hp : p.totalDegree ≤ 2*n+2) :
    (lower b p).totalDegree ≤ n := by
  unfold lower
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro k hk
  have hh := (MvPolynomial.le_totalDegree hk).trans hp
  have hd : k 0 + k 1 ≤ 2*n+2 := by
    simpa [Finsupp.sum_fintype,Fin.sum_univ_two] using hh
  split_ifs with h
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow,totalDegree_X_pow]
    cases b <;> simp [pick] at h <;> omega
  · simp

private def part (b : Bool) (f : Point → ℝ) (x y : ℝ) : ℝ :=
  if b then (f (x,y) + f (-x,y) - f (x,-y) - f (-x,-y))/4
  else (f (x,y) - f (-x,y) + f (x,-y) - f (-x,-y))/4

private theorem pow_half (x : ℝ) (i : ℕ) :
    x^i = (x^2)^(i/2) * x^(i%2) := by
  rw [← pow_mul,← pow_add,Nat.div_add_mod]

open scoped Classical in
private theorem one_term (b : Bool) (x y c : ℝ) (i j : ℕ) :
    part b (fun z => c * (z.1^i * z.2^j)) x y =
      (if b then y else x) *
        (if pick b i j then c * ((x^2)^(i/2) * (y^2)^(j/2)) else 0) := by
  unfold part
  dsimp only
  rw [pow_half x i,pow_half (-x) i,pow_half y j,pow_half (-y) j]
  have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
  cases b <;> rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    simp [pick,hi,hj] <;> ring

private theorem expand (p : MP) (x y : ℝ) :
    eval ![x,y] p = ∑ k ∈ p.support, p.coeff k * (x^(k 0) * y^(k 1)) := by
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.prod_univ_two]
  rfl

private theorem recover (b : Bool) (p : MP) (x y : ℝ) :
    part b (fun z => eval ![z.1,z.2] p) x y =
      (if b then y else x) * eval ![x^2,y^2] (lower b p) := by
  classical
  calc
    _ = ∑ k ∈ p.support, part b
          (fun z => p.coeff k * (z.1^(k 0) * z.2^(k 1))) x y := by
      cases b <;> simp only [part,ite_true,Bool.false_eq_true,ite_false,expand,
        div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _ = _ := by
      rw [lower,map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [one_term]
      split_ifs <;> simp_all [pick]

theorem reduce {F : VF} {n : ℕ} (hf : degreeLE (2*n+2) F) (hr : ∀ b, Rev b F) :
    ∃ V : VF, degreeLE n V ∧ F = pull 0 V := by
  obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := hf
  let V : VF := fun z => (eval ![z.1,z.2] (lower true p),eval ![z.1,z.2] (lower false q))
  refine ⟨V,⟨⟨_,lower_le true hp,fun _ => rfl⟩,⟨_,lower_le false hq,fun _ => rfl⟩⟩,?_⟩
  funext z
  rcases z with ⟨x,y⟩
  have hx := hr true (x,y)
  have hy := hr false (x,y)
  have hd := hr true (x,-y)
  simp [Axis.flip] at hx hy hd
  have ep' : (fun z : Point => eval ![z.1,z.2] p) = (fun z => (F z).1) :=
    funext fun z => (ep z).symm
  have eq' : (fun z : Point => eval ![z.1,z.2] q) = (fun z => (F z).2) :=
    funext fun z => (eq z).symm
  apply Prod.ext
  · have e := recover true p x y
    rw [ep'] at e
    simp [pull,square,V]
    refine Eq.trans ?_ e
    simp [part,hd,hx,hy]
    ring
  · have e := recover false q x y
    rw [eq'] at e
    simp [pull,square,V]
    refine Eq.trans ?_ e
    simp [part,hd,hx,hy]
    ring
end Parity

theorem normal_form {F : VF} (hf : degreeLE 6 F) (hr : ∀ b, Rev b F) :
    ∃ V : VF, quadratic V ∧ F = pull 0 V := by
  obtain ⟨V,⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩,he⟩ := Parity.reduce (n := 2) hf hr
  exact ⟨V,⟨p,q,hp,hq,fun z => Prod.ext (ep z) (eq z)⟩,he⟩

theorem perpendicular_profiles {F : VF} (hf : degreeLE 6 F) (hr : ∀ b, Rev b F) :
    (cycles F).encard ≤ 16 ∧
    ∃ (n k : ℕ) (p q : ℚ), allowedProfile n k ∧ p < q ∧ profile F n k ∧
      ∀ t ∈ Icc (p:ℝ) (q:ℝ), profile (sweep t) n k ∧
        (cycles (sweep t)).encard = (cycles F).encard := by
  obtain ⟨V,hV,rfl⟩ := normal_form hf hr
  exact ⟨sharp_square_bound.1 _ _ hV,universal_sweep _ _ hV⟩

#print axioms Parity.reduce
#print axioms normal_form
#print axioms perpendicular_profiles
end ReversibleQuintics
