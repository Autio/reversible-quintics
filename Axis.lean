import SquareReduction
import FourCycles.PolynomialField
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Reversing axes and isolation. We use a symmetric truncation only to
construct a global comparison flow. The periodic trajectories constructed
near the given orbit stay strictly inside the unchanged box. -/
noncomputable section
namespace ReversibleQuintics
open QuadraticODE Set Filter Metric
open scoped Topology NNReal

def Sol (F : VF) (z : ℝ → Point) := ∀ t, HasDerivAt z (F (z t)) t

theorem Sol.cont {F : VF} {z : ℝ → Point} (h : Sol F z) : Continuous z :=
  continuous_iff_continuousAt.mpr fun t => (h t).continuousAt

theorem Sol.shift {F : VF} {z : ℝ → Point} (h : Sol F z) (s : ℝ) :
    Sol F (fun t => z (t+s)) := by
  intro t
  simpa [Function.comp_def] using (h (t+s)).scomp t ((hasDerivAt_id' t).add_const s)

theorem quad_smooth {v : VF} (hv : quadratic v) : ContDiff ℝ 1 v := by
  obtain ⟨F,rfl⟩ := (FourCycles.Field.representable_iff v).mpr hv
  unfold FourCycles.Field.eval FourCycles.Poly.eval
  fun_prop

theorem pull_smooth (a : Point) {v : VF} (hv : quadratic v) : ContDiff ℝ 1 (pull a v) := by
  have h := quad_smooth hv
  unfold pull square
  fun_prop

theorem lipBox {F : VF} (h : ContDiff ℝ 1 F) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K F (closedBall 0 R) := by
  have hc : Continuous (fun x => ‖fderiv ℝ F x‖₊) := (h.continuous_fderiv le_rfl).nnnorm
  obtain ⟨K,hK⟩ := ((isCompact_closedBall (0 : Point) R).image hc).bddAbove
  exact ⟨K,(convex_closedBall (0 : Point) R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => h.differentiable le_rfl x) (fun x hx => hK (mem_image_of_mem _ hx))⟩

namespace Axis

def flip (b : Bool) (x : Point) : Point :=
  if b then (-x.1,x.2) else (x.1,-x.2)

def coord (b : Bool) (x : Point) : ℝ := if b then x.1 else x.2

def Rev (b : Bool) (F : VF) := ∀ x, F (flip b x) = -flip b (F x)

theorem rev_pull (a : Point) (v : VF) (b : Bool) : Rev b (pull a v) := by
  intro x
  cases b <;> simp [flip,pull,square]

theorem fixed {b : Bool} {x : Point} (h : coord b x = 0) : flip b x = x := by
  cases b <;> simp [coord] at h <;> simp [flip,h]

theorem coord_cont (b : Bool) : Continuous (coord b) := by
  cases b <;> simp [coord] <;> fun_prop

theorem coord_flip (b : Bool) (x : Point) : coord b (flip b x) = -coord b x := by
  cases b <;> simp [coord,flip]

def clip (R : ℝ) (x : Point) : Point :=
  (max (-R) (min R x.1), max (-R) (min R x.2))

theorem clip_mem {R : ℝ} (hR : 0 ≤ R) (x : Point) : clip R x ∈ closedBall (0 : Point) R := by
  simp only [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, clip, max_le_iff,
    abs_le]
  constructor <;> constructor <;> grind

theorem clip_eq {R : ℝ} {x : Point} (hx : ‖x‖ ≤ R) : clip R x = x := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le] at hx
  simp [clip,min_eq_right hx.1.2,min_eq_right hx.2.2,max_eq_right hx.1.1,max_eq_right hx.2.1]

theorem clip_rev {F : VF} {b : Bool} (hr : Rev b F) {R : ℝ} (hR : 0 ≤ R) :
    Rev b (F ∘ clip R) := by
  have e (x : ℝ) : max (-R) (min R (-x)) = -max (-R) (min R x) := by grind
  intro x
  have he : clip R (flip b x) = flip b (clip R x) := by cases b <;> simp [flip,clip,e]
  simp only [Function.comp_apply,he,hr _]

theorem boundedClip {F : VF} (h : ContDiff ℝ 1 F) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K L : ℝ≥0, LipschitzWith K (F ∘ clip R) ∧ ∀ x, ‖(F ∘ clip R) x‖ ≤ (L : ℝ) := by
  obtain ⟨K,hK⟩ := lipBox h R
  obtain ⟨L,hL⟩ := ((isCompact_closedBall (0 : Point) R).image h.continuous.nnnorm).bddAbove
  have hc : LipschitzWith 1 (clip R) := by
    have h1 : LipschitzWith 1 (@Prod.fst ℝ ℝ) := LipschitzWith.prod_fst
    have h2 : LipschitzWith 1 (@Prod.snd ℝ ℝ) := LipschitzWith.prod_snd
    simpa [clip] using ((h1.const_min R).const_max (-R)).prodMk ((h2.const_min R).const_max (-R))
  refine ⟨K,L,?_,fun x => hL (mem_image_of_mem _ (clip_mem hR x))⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  exact (hK.dist_le_mul _ (clip_mem hR x) _ (clip_mem hR y)).trans
    (mul_le_mul_of_nonneg_left (hc.dist_le_mul_of_le_one x y le_rfl) (by positivity))

variable {F : VF} {K L : ℝ≥0} {z w : ℝ → Point}

theorem unique (lip : LipschitzWith K F) (hz : Sol F z) (hw : Sol F w)
    {t : ℝ} (he : z t = w t) : z = w :=
  ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => univ)
    (fun _ => lip.lipschitzOnWith) (fun x => ⟨hz x,trivial⟩) (fun x => ⟨hw x,trivial⟩) he

theorem global (lip : LipschitzWith K F) (bd : ∀ x, ‖F x‖ ≤ (L : ℝ)) (x : Point) :
    ∃ z, z 0 = x ∧ Sol F z := by
  have localSol (r : ℝ) (hr : 0 < r) : ∃ f : ℝ → Point, f 0 = x ∧
      ∀ t ∈ Ioo (-r) r, HasDerivAt f (F (f t)) t := by
    let a : ℝ≥0 := ⟨L*r,by positivity⟩
    let t₀ : Icc (-r) r := ⟨0,by constructor <;> linarith⟩
    have hpl : IsPicardLindelof (fun _ => F) t₀ x a 0 L K :=
      ⟨fun _ _ => lip.lipschitzOnWith, fun _ _ => continuousOn_const,
       fun _ _ y _ => bd y, by simp [a,t₀]⟩
    obtain ⟨f,hf,hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨f,hf,fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose f hf hd using localSol
  have compat (r s : ℝ) (hr : 0 < r) (hs : 0 < s) {t : ℝ} (ht : |t| < r) (hu : |t| < s) :
      f r hr t = f s hs t := by
    have H : 0 < min r s := lt_min hr hs
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-(min r s)) (min r s) from ⟨by linarith,H⟩)
      (fun u h => ⟨hd r hr u ⟨by linarith [h.1,min_le_left r s],by linarith [h.2,min_le_left r s]⟩,trivial⟩)
      (fun u h => ⟨hd s hs u ⟨by linarith [h.1,min_le_right r s],by linarith [h.2,min_le_right r s]⟩,trivial⟩)
      ((hf r hr).trans (hf s hs).symm)
    exact abs_lt.mp (lt_min ht hu)
  let g := fun t : ℝ => f (|t|+1) (by positivity) t
  refine ⟨g,hf _ _,?_⟩
  intro t
  have ht : |t| < |t|+1 := by linarith
  have he : g =ᶠ[𝓝 t] f (|t|+1) (by positivity) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with u hu
    exact compat _ _ _ _ (by linarith : |u| < |u|+1) hu
  rw [he.eq_of_nhds]
  exact (hd _ _ t (abs_lt.mp ht)).congr_of_eventuallyEq he

theorem symm (lip : LipschitzWith K F) {b : Bool} (hr : Rev b F) (hz : Sol F z)
    {s : ℝ} (hs : coord b (z s) = 0) (t : ℝ) : z (2*s-t) = flip b (z t) := by
  have he : (fun r => flip b (z (2*s-r))) = z := by
    refine unique lip ?_ hz (t:=s) (by rw [show 2*s-s=s by ring]; exact fixed hs)
    intro r
    have hd : HasDerivAt (fun u => z (2*s-u)) (-F (z (2*s-r))) r := by
      simpa [Function.comp_def] using
        (hz (2*s-r)).scomp r ((hasDerivAt_id' r).const_sub (2*s))
    have h1 := hd.hasFDerivAt.fst.hasDerivAt
    have h2 := hd.hasFDerivAt.snd.hasDerivAt
    rw [hr]
    cases b
    · simpa [flip] using h1.prodMk h2.neg
    · simpa [flip] using h1.neg.prodMk h2
  simpa [show 2*s-(2*s-t) = t by ring] using (congrFun he (2*s-t)).symm

theorem periods (lip : LipschitzWith K F) {b : Bool} (hr : Rev b F) (hz : Sol F z)
    {s t : ℝ} (hs : coord b (z s) = 0) (ht : coord b (z t) = 0) :
    Function.Periodic z (2*(t-s)) := by
  intro x
  rw [show x+2*(t-s) = 2*t-(2*s-x) by ring, symm lip hr hz ht, symm lip hr hz hs]
  cases b <;> simp [flip]

end Axis
end ReversibleQuintics
