import Witness

noncomputable section
namespace ReversibleQuintics
open QuadraticODE FourCycles Set

/-! ## The equilibrium inside each lifted curve

Extend a chosen square root across the boundary by using an odd
homeomorphism. The extension is used only for the topology of the
complement. The differential equation still lives on the open branch.
-/

private def oddRoot (x : ℝ) : ℝ := Real.sqrt x - Real.sqrt (-x)
private def oddSq (x : ℝ) : ℝ := x * |x|

private theorem sq_after_root (x : ℝ) : oddSq (oddRoot x) = x := by
  rcases le_total 0 x with h|h
  · rw [oddSq,oddRoot,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h),sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _),← pow_two,Real.sq_sqrt h]
  · rw [oddSq,oddRoot,Real.sqrt_eq_zero_of_nonpos h,zero_sub,abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _),neg_mul,← pow_two,Real.sq_sqrt (neg_nonneg.mpr h),neg_neg]

private theorem root_after_sq (x : ℝ) : oddRoot (oddSq x) = x := by
  rcases le_total 0 x with h|h
  · rw [oddRoot,oddSq,abs_of_nonneg h,← pow_two,Real.sqrt_sq h,
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _)),sub_zero]
  · rw [oddRoot,oddSq,abs_of_nonpos h,mul_neg,← pow_two,neg_neg,
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _)),zero_sub,
      Real.sqrt_sq_eq_abs,abs_of_nonpos h,neg_neg]

private def orient (i : Bool) (x : ℝ) : ℝ := if i then x else -x

private theorem orient_twice (i : Bool) (x : ℝ) : orient i (orient i x) = x := by
  cases i <;> simp [orient]

private def fullRoot (a : ℝ) (i : Bool) : ℝ ≃ₜ ℝ where
  toFun x := orient i (oddRoot (x-a))
  invFun x := oddSq (orient i x) + a
  left_inv x := by simp only [orient_twice,sq_after_root,sub_add_cancel]
  right_inv x := by simp only [add_sub_cancel_right,root_after_sq,orient_twice]
  continuous_toFun := by cases i <;> simp [orient,oddRoot] <;> fun_prop
  continuous_invFun := by cases i <;> simp [orient,oddSq] <;> fun_prop

def wholeBranch (a : Point) (s : SignPair) : Plane ≃ₜ Plane :=
  (fullRoot a.1 s.1).prodCongr (fullRoot a.2 s.2)

private theorem fullRoot_pos {x a : ℝ} (i : Bool) (hx : a < x) :
    fullRoot a i x = root i (x-a) := by
  change orient i (oddRoot (x-a)) = _
  rw [oddRoot,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr hx.le)),sub_zero]
  rfl

theorem wholeBranch_eq {a z : Point} (s : SignPair) (hz : z ∈ box a) :
    wholeBranch a s z = lift a s z :=
  Prod.ext (fullRoot_pos s.1 hz.1) (fullRoot_pos s.2 hz.2)

theorem inside_box {a z : Point} {C : Orbit} (hc : C ⊆ box a) (hz : Surrounds C z) :
    z ∈ box a := by
  let X : Frame := ⟨(0,-1),(1,0),by norm_num [wedge]⟩
  let Y : Frame := ⟨(1,0),(0,1),by norm_num [wedge]⟩
  obtain ⟨t,ht,hit⟩ := X.surrounds_ray hz (-1) (by norm_num)
  obtain ⟨u,hu,hit'⟩ := Y.surrounds_ray hz (-1) (by norm_num)
  have hx : (z.1-t,z.2) ∈ C := by
    simpa [X,Frame.point,Frame.x,Frame.y,wedge,sub_eq_add_neg] using hit
  have hy : (z.1,z.2-u) ∈ C := by
    simpa [Y,Frame.point,Frame.x,Frame.y,wedge,sub_eq_add_neg] using hit'
  exact ⟨lt_trans (hc hx).1 (sub_lt_self _ ht),lt_trans (hc hy).2 (sub_lt_self _ hu)⟩

/-- All equilibria inside a lifted cycle are accounted for. The forward
    direction even rules out additional equilibria on the coordinate axes. -/
theorem branch_nest_iff {a : Point} {v : VF} (hv : quadratic v) (s : SignPair)
    {C : Orbit} (hc : C ∈ visible a v) (z : Point) :
    piece a (s,C) ∈ QuadraticODE.nest (pull a v) (wholeBranch a s z) ↔
      C ∈ QuadraticODE.nest v z := by
  have hbox : C ⊆ box a := fun _ h => hc.2 _ h
  have he : piece a (s,C) = wholeBranch a s '' C := by
    rw [piece_eq s hbox]
    exact Set.image_congr (fun _ hz => (wholeBranch_eq s (hbox hz)).symm)
  have hin : Surrounds (piece a (s,C)) (wholeBranch a s z) ↔ Surrounds C z := by
    rw [he]
    constructor
    · intro h
      have hh := Conjugacy.surrounds_map (wholeBranch a s).symm h
      rw [image_image] at hh
      simpa using hh
    · exact Conjugacy.surrounds_map _
  have hzero (h : Surrounds C z) : pull a v (wholeBranch a s z) = 0 ↔ v z = 0 := by
    have hz := inside_box hbox h
    obtain ⟨hx,hy⟩ := nonzero_coord (lift_sector s hz)
    rw [wholeBranch_eq s hz,pull,square_lift s hz]
    simp [Prod.ext_iff,mul_eq_zero,hx,hy]
  constructor
  · rintro ⟨_,hz,hs⟩
    have h := hin.mp hs
    exact ⟨hc.1,(hzero h).mp hz,h⟩
  · rintro ⟨_,hz,hs⟩
    have hp : piece a (s,C) ∈ cycles (pull a v) := by
      rw [piece_eq s hbox]
      exact lift_cycle hv s hc
    exact ⟨hp,(hzero hs).mpr hz,hin.mpr hs⟩

/-- A mark means the unique equilibrium in a bounded component of
    the complement. This uses precisely the upstream definition of nest. -/
def marked (v : VF) (C : Orbit) (p : Point) : Prop :=
  ∀ z, C ∈ QuadraticODE.nest v z ↔ z = p

theorem mark_lift {F : FourCycles.Field} (hv : quadratic F.eval) {a : Point} (s : SignPair) {C : Orbit} (hc : C ∈ visible a F.eval)
    {p : Plane} (hp : C ∈ F.nest p) :
    marked (pull a F.eval) (piece a (s,C)) (wholeBranch a s p) := by
  intro z
  obtain ⟨w,rfl⟩ := (wholeBranch a s).surjective z
  rw [branch_nest_iff hv s hc,(wholeBranch a s).injective.eq_iff]
  constructor
  · rintro ⟨_,hz,hs⟩
    obtain ⟨b,_,_,hu⟩ := disk_marks F C hp.1
    exact (hu w hz hs).trans (hu p hp.2.1 hp.2.2).symm
  · rintro rfl
    exact ⟨hc.1,hp.2.1,hp.2.2⟩

#print axioms branch_nest_iff
#print axioms mark_lift

/-- In every quadrant the cycles split into two specified groups. Within a
    group they enclose the same equilibrium, different between the groups.
    An empty group makes no assertion about the location of its mark. -/
def profile (v : VF) (n k : ℕ) : Prop :=
  ∀ s : SignPair, ∃ (p q : Point) (A B : Set Orbit), p ≠ q ∧
    {C ∈ cycles v | C ⊆ sector s} = A ∪ B ∧ Disjoint A B ∧
    A.encard = ↑n ∧ B.encard = ↑k ∧
    (∀ C ∈ A, marked v C p) ∧ (∀ C ∈ B, marked v C q)

theorem profile_of_visible {F : FourCycles.Field} (hv : quadratic F.eval)
    {u w : Plane} (hne : u ≠ w) {a : Point} {S T : Set Orbit} {n k : ℕ}
    (h : visible a F.eval = S ∪ T)
    (hs : S ⊆ F.nest u) (ht : T ⊆ F.nest w)
    (hn : S.encard = ↑n) (hk : T.encard = ↑k) :
    profile (pull a F.eval) n k := by
  intro s
  let f : Orbit → Orbit := fun C => piece a (s,C)
  have ih : InjOn f (visible a F.eval) := by
    intro C hc D hd he
    have hh : (s,C) = (s,D) := distinct a F.eval
      (show (s,C) ∈ (univ : Set SignPair) ×ˢ visible a F.eval from ⟨mem_univ _,hc⟩)
      (show (s,D) ∈ (univ : Set SignPair) ×ˢ visible a F.eval from ⟨mem_univ _,hd⟩) he
    exact congrArg Prod.snd hh
  have hs' : S ⊆ visible a F.eval := by rw [h]; exact subset_union_left
  have ht' : T ⊆ visible a F.eval := by rw [h]; exact subset_union_right
  refine ⟨wholeBranch a s u,wholeBranch a s w, f '' S, f '' T,
    (wholeBranch a s).injective.ne hne, ?_, ?_, (ih.mono hs').encard_image.trans hn,
    (ih.mono ht').encard_image.trans hk, ?_, ?_⟩
  · rw [← image_union,← h]
    ext C
    constructor
    · rintro ⟨hc,hsub⟩
      exact (branchTransfer a _ hv s C hsub).mp hc
    · rintro ⟨D,hd,rfl⟩
      have hsub : f D ⊆ sector s := fun _ hz => hz.1
      exact ⟨(branchTransfer a _ hv s _ hsub).mpr ⟨D,hd,rfl⟩,hsub⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨C,hc,rfl⟩ ⟨D,hd,he⟩
    have heq : D = C := ih (ht' hd) (hs' hc) he
    exact Set.disjoint_left.mp ((disk_marks F).disjoint hne) (hs hc) (heq ▸ ht hd)
  · rintro _ ⟨C,hc,rfl⟩
    exact mark_lift hv s (hs' hc) (hs hc)
  · rintro _ ⟨C,hc,rfl⟩
    exact mark_lift hv s (ht' hc) (ht hc)

/-- The same polynomial path in the two offsets attains (n,0) and (n,1)
    for every n from zero to three. On each interval the statement is about
    the actual equilibria enclosed by the quintic limit cycles. -/
theorem paired_profiles (n : ℕ) (hn : n ≤ 3) :
    ∃ p q : ℚ, p < q ∧ ∀ t ∈ Icc (p:ℝ) (q:ℝ),
      profile (sweep t) n 0 ∧ profile (sweep (mate t)) n 1 ∧
      (cycles (sweep t)).encard = 4 * (n:ℕ∞) ∧
      (cycles (sweep (mate t))).encard = 4 * ((n:ℕ∞)+1) := by
  obtain ⟨B,hB,_,h⟩ := paired_sweep
  obtain ⟨S,p,q,hsub,hcard,hpq,hpair⟩ := h n hn
  have hs : S ⊆ Shi.field.nest 0 := fun _ hC => (hsub hC).2.1
  have hne : (0 : Plane) ≠ (1,0) := by simp [Prod.ext_iff]
  refine ⟨p,q,hpq,?_⟩
  intro t ht
  obtain ⟨hi,lo,cn,cm⟩ := hpair t ht
  refine ⟨?_,?_,cn,cm⟩
  · exact profile_of_visible (F := Shi.field) shi_quadratic hne (a := sweepOffset t) (S := S) (T := ∅)
      (by rw [hi,union_empty]) hs (empty_subset _) hcard (by simp)
  · exact profile_of_visible (F := Shi.field) shi_quadratic hne (a := sweepOffset (mate t)) (S := S) (T := {B})
      (by rw [lo,union_comm,singleton_union]) hs (singleton_subset_iff.mpr hB.2.1) hcard (by simp)

#print axioms paired_profiles

end ReversibleQuintics
