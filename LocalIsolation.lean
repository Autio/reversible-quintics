import FourCycles.CycleIsolation
import FourCycles.Statement
import Mathlib.Tactic

/-!
Isolation relative to a flow domain. A closed set that locally contains
the trajectories through its points can meet a sufficiently small tube of
an isolated quadratic cycle only by meeting the cycle itself.
-/
noncomputable section
namespace ReversibleQuintics
open Set Filter FourCycles FourCycles.Retention
open scoped Topology

/-- Only the portions of trajectories in V have to belong to E. -/
def Follows (v : Plane → Plane) (V E : Set Plane) : Prop :=
  ∀ (z : ℝ → Plane) (t : ℝ), z t ∈ V → z t ∈ E →
    (∀ᶠ u in 𝓝 t, HasDerivAt z (v (z u)) u) → ∀ᶠ u in 𝓝 t, z u ∈ E

theorem follows_segment {v : Plane → Plane} {V E : Set Plane} (hc : IsClosed E)
    (hf : Follows v V E) {z : ℝ → Plane} {T : ℝ} (ht : 0 ≤ T)
    (hz : ∀ t ∈ Icc 0 T, z t ∈ V ∧ ∀ᶠ u in 𝓝 t, HasDerivAt z (v (z u)) u) :
    z 0 ∈ E ↔ z T ∈ E := by
  let A := z ⁻¹' E
  let B := Icc (0:ℝ) T
  have hcov : B ⊆ interior A ∪ interior Aᶜ := by
    intro t h
    obtain ⟨hv,hd⟩ := hz t h
    by_cases hm : z t ∈ E
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (hf z t hv hm hd))
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr
        (hd.self_of_nhds.continuousAt.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hm)))
  have he (t u : ℝ) (h1 : t ∈ B) (h2 : u ∈ B) (h3 : z t ∈ E) : z u ∈ E := by
    by_contra hn
    obtain ⟨x,_,ha,hb⟩ := isPreconnected_Icc (interior A) (interior Aᶜ)
      isOpen_interior isOpen_interior hcov
      ⟨t,h1,(hcov h1).resolve_right (fun h => interior_subset h h3)⟩
      ⟨u,h2,(hcov h2).resolve_left (fun h => hn (interior_subset h))⟩
    exact interior_subset hb (interior_subset ha)
  exact ⟨he _ _ (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht),
    he _ _ (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht)⟩

/-- A nearest intersection of a relatively invariant closed set with an
increasing return map must be fixed. On either side of zero the intermediate
value theorem supplies a closer preimage if the nearest point moves. -/
theorem nearest_zero {P : ℝ → ℝ} {S : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hc : IsClosed S) (hne : (Icc (-r) r ∩ S).Nonempty)
    (hp : ContinuousOn P (Icc (-r) r)) (hm : StrictMonoOn P (Icc (-r) r))
    (h0 : P 0 = 0) (hu : ∀ x ∈ Icc (-r) r, P x = x → x = 0)
    (hi : ∀ x ∈ Icc (-r) r, x ∈ S ↔ P x ∈ S) : (0:ℝ) ∈ S := by
  obtain ⟨x,⟨hx,hs⟩,hmin⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn hne
    continuous_abs.continuousOn
  have hz : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have least (y) (hy : y ∈ Icc (-r) r) (hy' : y ∈ S) : |x| ≤ |y| := hmin ⟨hy,hy'⟩
  have hpx : |x| ≤ |P x| := by
    by_contra! h
    have hh := abs_lt.mp (h.trans_le (abs_le.mpr hx))
    exact h.not_ge (least _ ⟨hh.1.le,hh.2.le⟩ ((hi _ hx).mp hs))
  have heq : P x = x := by
    rcases lt_trichotomy x 0 with hn|h|hp'
    · have hneg : P x < 0 := (hm hx hz hn).trans_eq h0
      rw [abs_of_neg hn,abs_of_neg hneg] at hpx
      have hj : Icc x 0 ⊆ Icc (-r) r := Icc_subset_Icc hx.1 hz.2
      obtain ⟨y,hy,he⟩ := intermediate_value_Icc hn.le (hp.mono hj)
        (show x ∈ Icc (P x) (P 0) by rw [h0]; constructor <;> linarith)
      have hl := least y (hj hy) ((hi y (hj hy)).mpr (by rwa [he]))
      rw [abs_of_neg hn,abs_of_nonpos hy.2] at hl
      exact (show y = x by linarith [hy.1]) ▸ he
    · rwa [h]
    · have hpos : 0 < P x := h0.symm.trans_lt (hm hz hx hp')
      rw [abs_of_pos hp',abs_of_pos hpos] at hpx
      have hj : Icc 0 x ⊆ Icc (-r) r := Icc_subset_Icc hz.1 hx.2
      obtain ⟨y,hy,he⟩ := intermediate_value_Icc hp'.le (hp.mono hj)
        (show x ∈ Icc (P 0) (P x) by rw [h0]; exact ⟨hp'.le,hpx⟩)
      have hl := least y (hj hy) ((hi y (hj hy)).mpr (by rwa [he]))
      rw [abs_of_pos hp',abs_of_nonneg hy.1] at hl
      exact (show y = x by linarith [hy.2]) ▸ he
  exact hu x hx heq ▸ hs

#print axioms nearest_zero
end ReversibleQuintics
