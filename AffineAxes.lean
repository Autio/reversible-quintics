import NormalForm

/-! Any affine image of the two coordinate reflections is allowed.
No metric condition is needed on the simultaneous change of basis. -/
noncomputable section
namespace ReversibleQuintics
open QuadraticODE Set Axis

namespace Degree
open MvPolynomial
theorem add {d : ℕ} {f g : Point → ℝ} (hf : atMost d f) (hg : atMost d g) :
    atMost d (fun z => f z + g z) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),fun z => by simp only [map_add,ep,eq]⟩

theorem scale {d : ℕ} {f : Point → ℝ} (c : ℝ) (hf : atMost d f) :
    atMost d (fun z => c * f z) := by
  obtain ⟨p,hp,ep⟩ := hf
  refine ⟨C c * p,(totalDegree_mul _ _).trans (by simpa using hp),fun z => ?_⟩
  simp [ep]

theorem mul {a b d : ℕ} {f g : Point → ℝ} (hf : atMost a f) (hg : atMost b g) (h : a+b ≤ d) :
    atMost d (fun z => f z * g z) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p*q,(totalDegree_mul _ _).trans ((Nat.add_le_add hp hq).trans h),
    fun z => by simp only [map_mul,ep,eq]⟩

theorem subst {d e : ℕ} {f : Point → ℝ} {G : VF} (hf : atMost d f) (hg : degreeLE e G) :
    atMost (d*e) (fun z => f (G z)) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := hg
  refine ⟨∑ k ∈ p.support, C (p.coeff k) * (a^(k 0) * b^(k 1)),?_,?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro k hk
    have hh := (MvPolynomial.le_totalDegree hk).trans hp
    have hd : k 0 + k 1 ≤ d := by simpa [Finsupp.sum_fintype,Fin.sum_univ_two] using hh
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_mul _ _).trans ?_
    have h := Nat.mul_le_mul_right e hd
    rw [Nat.add_mul] at h
    exact (Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ha))
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hb))).trans h
  · intro z
    change f (G z) = _
    rw [ep,MvPolynomial.eval_eq',map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fin.prod_univ_two]
    have h₁ : (G z).1 = eval ![z.1,z.2] a := ea z
    have h₂ : (G z).2 = eval ![z.1,z.2] b := eb z
    simp [h₁,h₂]

theorem squared (a : Point) : degreeLE 2 (square a) := by
  constructor
  · refine ⟨X 0^2+C a.1,(totalDegree_add _ _).trans (by simp),?_⟩
    intro z
    simp [square]
  · refine ⟨X 1^2+C a.2,(totalDegree_add _ _).trans (by simp),?_⟩
    intro z
    simp [square]

theorem raise_degree {d : ℕ} {V : VF} (a : Point) (hv : degreeLE d V) :
    degreeLE (2*d+1) (pull a V) := by
  have hx : atMost 1 (fun z => z.1) := ⟨X 0,by simp,fun z => by simp⟩
  have hy : atMost 1 (fun z => z.2) := ⟨X 1,by simp,fun z => by simp⟩
  have h := show 1 + d*2 ≤ 2*d+1 by omega
  have p := Degree.subst hv.1 (squared a)
  have q := Degree.subst hv.2 (squared a)
  exact ⟨mul hy p h,mul hx q h⟩
end Degree

/-- All even degree ceilings collapse to the preceding odd one. -/
theorem even_drop {d : ℕ} {F : VF} (hf : degreeLE (2*d+2) F) (hr : ∀ b, Rev b F) :
    degreeLE (2*d+1) F := by
  obtain ⟨V,hV,rfl⟩ := Parity.reduce hf hr
  exact Degree.raise_degree 0 hV

abbrev BasisMap := Point ≃L[ℝ] Point

def chart (p : Point) (A : BasisMap) : Point ≃ₜ Point :=
  A.toHomeomorph.trans (Homeomorph.addLeft p)

def inFrame (p : Point) (A : BasisMap) (F : VF) : VF :=
  fun z => A.symm (F (chart p A z))

/-- The two affine involutions fix p plus the two basis lines.
Their linear parts act on velocities. -/
def reversesIn (p : Point) (A : BasisMap) (F : VF) : Prop :=
  ∀ (b : Bool) (x : Point),
    F (chart p A (Axis.flip b ((chart p A).symm x))) = -A (Axis.flip b (A.symm (F x)))

theorem frame_rev (p : Point) (A : BasisMap) {F : VF} (hr : reversesIn p A F) :
    ∀ b, Rev b (inFrame p A F) := by
  intro b z
  have h := hr b (chart p A z)
  rw [Homeomorph.symm_apply_apply] at h
  simp only [inFrame,h,map_neg,ContinuousLinearEquiv.symm_apply_apply]

private theorem coord_linear (A : BasisMap) (z : Point) :
    A z = z.1 • A (1,0) + z.2 • A (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  simp

theorem chart_degree (p : Point) (A : BasisMap) : degreeLE 1 (chart p A) := by
  have hx : atMost 1 (fun z => z.1) := ⟨MvPolynomial.X 0,by simp,fun z => by simp⟩
  have hy : atMost 1 (fun z => z.2) := ⟨MvPolynomial.X 1,by simp,fun z => by simp⟩
  have hc (c : ℝ) : atMost 1 (fun _ => c) := ⟨MvPolynomial.C c,by simp,fun z => by simp⟩
  have h (z : Point) : chart p A z = p + (z.1 • A (1,0) + z.2 • A (0,1)) :=
    congrArg (p + ·) (coord_linear A z)
  constructor
  · simp only [h,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    simpa only [mul_comm] using Degree.add (hc p.1)
      (Degree.add (Degree.scale (A (1,0)).1 hx) (Degree.scale (A (0,1)).1 hy))
  · simp only [h,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    simpa only [mul_comm] using Degree.add (hc p.2)
      (Degree.add (Degree.scale (A (1,0)).2 hx) (Degree.scale (A (0,1)).2 hy))

theorem frame_degree (p : Point) (A : BasisMap) {d : ℕ} {F : VF} (hf : degreeLE d F) :
    degreeLE d (inFrame p A F) := by
  have hx := Degree.subst hf.1 (chart_degree p A)
  have hy := Degree.subst hf.2 (chart_degree p A)
  rw [Nat.mul_one] at hx hy
  have hg : degreeLE d (F ∘ chart p A) := ⟨hx,hy⟩
  have hl := chart_degree 0 A.symm
  have h₁ := Degree.subst hl.1 hg
  have h₂ := Degree.subst hl.2 hg
  have h : degreeLE (1*d) ((chart 0 A.symm) ∘ (F ∘ chart p A)) := ⟨h₁,h₂⟩
  have he : chart 0 A.symm ∘ (F ∘ chart p A) = inFrame p A F := by
    funext z
    change 0 + A.symm (F (chart p A z)) = _
    rw [zero_add]
    rfl
  rwa [he,one_mul] at h

namespace FrameTransfer

private theorem orbit_map {F G : VF} (H : Point ≃ₜ Point)
    (hs : ∀ z, Sol F z → Sol G (H ∘ z)) {C : Set Point} (hc : closedOrbit F C) :
    closedOrbit G (H '' C) := by
  obtain ⟨z,hz,⟨a,b,hab⟩,⟨T,ht,hp⟩,rfl⟩ := hc
  refine ⟨H ∘ z,hs z hz,⟨a,b,fun e => hab (H.injective e)⟩,⟨T,ht,?_⟩,?_⟩
  · intro t
    simp only [Function.comp_apply,hp t]
  · exact Set.range_comp _ _

private theorem cycle_map {F G : VF} (H : Point ≃ₜ Point)
    (hs : ∀ z, Sol F z → Sol G (H ∘ z)) (ht : ∀ z, Sol G z → Sol F (H.symm ∘ z))
    {C : Set Point} (hc : C ∈ cycles F) : H '' C ∈ cycles G := by
  obtain ⟨hC,U,hu,hsub,hi⟩ := hc
  refine ⟨orbit_map H hs hC,H '' U,H.isOpenMap _ hu,image_mono hsub,?_⟩
  rintro D hd ⟨w,hw,x,hx,rfl⟩
  have he := hi _ (orbit_map H.symm ht hd)
    ⟨x,⟨H x,hw,H.symm_apply_apply _⟩,hx⟩
  rw [← he,image_image]
  simp

private theorem forward (p : Point) (A : BasisMap) (F : VF) (z : ℝ → Point)
    (h : Sol (inFrame p A F) z) : Sol F (chart p A ∘ z) := by
  intro t
  have hd := (A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h t)).const_add p
  change HasDerivAt (fun s => p + A (z s)) (A (A.symm (F (chart p A (z t))))) t at hd
  rw [A.apply_symm_apply] at hd
  exact hd

private theorem backward (p : Point) (A : BasisMap) (F : VF) (z : ℝ → Point)
    (h : Sol F z) : Sol (inFrame p A F) ((chart p A).symm ∘ z) := by
  intro t
  have hd := A.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((h t).const_add (-p))
  simp only [Function.comp_apply,inFrame,Homeomorph.apply_symm_apply]
  exact hd

theorem cycles_chart (p : Point) (A : BasisMap) (F : VF) :
    cycles F = Set.image (chart p A) '' cycles (inFrame p A F) := by
  refine Subset.antisymm ?_ ?_
  · intro C hc
    refine ⟨_,cycle_map (chart p A).symm (backward p A F) (forward p A F) hc,?_⟩
    rw [image_image]
    simp
  · rintro _ ⟨C,hc,rfl⟩
    exact cycle_map (chart p A) (forward p A F) (backward p A F) hc

theorem same_count (p : Point) (A : BasisMap) (F : VF) :
    (cycles F).encard = (cycles (inFrame p A F)).encard := by
  rw [cycles_chart p A F]
  apply Set.InjOn.encard_image
  intro C _ D _ h
  have e := congrArg (Set.image (chart p A).symm) h
  simpa only [image_image,Homeomorph.symm_apply_apply,Set.image_id'] using e

end FrameTransfer

/-- The count is in the original plane. Profiles use the coordinates of the
two given axes. This also covers simultaneous affine images of the mirrors. -/
theorem affine_profiles (p : Point) (A : BasisMap) {F : VF}
    (hf : degreeLE 6 F) (hr : reversesIn p A F) :
    (cycles F).encard ≤ 16 ∧
    ∃ (n k : ℕ) (u v : ℚ), allowedProfile n k ∧ u < v ∧ profile (inFrame p A F) n k ∧
      ∀ t ∈ Icc (u:ℝ) (v:ℝ), profile (sweep t) n k ∧
        (cycles (sweep t)).encard = (cycles F).encard := by
  rw [FrameTransfer.same_count p A F]
  exact perpendicular_profiles (frame_degree p A hf) (frame_rev p A hr)

#print axioms even_drop
#print axioms frame_degree
#print axioms FrameTransfer.same_count
#print axioms affine_profiles

/-- Put a model back into the original plane by the inverse frame change. -/
def place (p : Point) (A : BasisMap) (V : VF) : VF :=
  inFrame (-(A.symm p)) A.symm V

theorem placed (p : Point) (A : BasisMap) (V : VF) :
    inFrame p A (place p A V) = V := by
  funext z
  change A.symm (A (V (-(A.symm p) + A.symm (p + A z)))) = V z
  simp [map_add,← add_assoc]

theorem place_rev (p : Point) (A : BasisMap) {V : VF} (hr : ∀ b, Rev b V) :
    reversesIn p A (place p A V) := by
  have he (z) : A.symm (place p A V (chart p A z)) = V z :=
    congrFun (placed p A V) z
  intro b x
  obtain ⟨z,rfl⟩ := (chart p A).surjective x
  apply A.symm.injective
  simp only [Homeomorph.symm_apply_apply,he,map_neg,A.symm_apply_apply,hr b z]

theorem model_degree (a : Point) : degreeLE 5 (pull a FourCycles.Shi.field.eval) := by
  obtain ⟨p,q,hp,hq,h⟩ := shi_quadratic
  have hv : degreeLE 2 FourCycles.Shi.field.eval :=
    ⟨⟨p,hp,fun z => congrArg Prod.fst (h z)⟩,⟨q,hq,fun z => congrArg Prod.snd (h z)⟩⟩
  exact Degree.raise_degree a hv

/-- Even after the two mirrors have been fixed, a single family realizes
every allowed grouping. The degree and total refer to the untransformed plane. -/
theorem affine_realization (p : Point) (A : BasisMap) (n k : ℕ) (h : allowedProfile n k) :
    ∃ a b : ℚ, a < b ∧ ∀ t ∈ Icc (a:ℝ) (b:ℝ),
      let F := place p A (sweep t)
      degreeLE 5 F ∧ reversesIn p A F ∧ profile (inFrame p A F) n k ∧
        (cycles F).encard = 4 * ((n:ℕ∞) + (k:ℕ∞)) := by
  obtain ⟨a,b,hab,hs⟩ := all_seven n k h
  refine ⟨a,b,hab,?_⟩
  intro t ht
  obtain ⟨hprofile,hcount⟩ := hs t ht
  refine ⟨frame_degree _ _ (model_degree (sweepOffset t)),place_rev _ _ (rev_pull _ _),?_,?_⟩
  · rw [placed]
    exact hprofile
  · rw [FrameTransfer.same_count p A,placed]
    exact hcount

/-- Upper bound and witness with the same affine mirrors. -/
theorem sharp_in_every_frame (p : Point) (A : BasisMap) :
    (∀ F, degreeLE 6 F → reversesIn p A F → (cycles F).encard ≤ 16) ∧
    ∃ F, degreeLE 5 F ∧ reversesIn p A F ∧ (cycles F).encard = 16 := by
  refine ⟨fun _ hf hr => (affine_profiles p A hf hr).1,place p A example16,
    frame_degree _ _ (model_degree (-1,-20000001)),place_rev _ _ (rev_pull _ _),?_⟩
  rw [FrameTransfer.same_count p A,placed]
  exact example16_count

#print axioms affine_realization
#print axioms sharp_in_every_frame

end ReversibleQuintics
