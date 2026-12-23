import ReversibleQuintics

/-!
# A specified rational quintic with sixteen limit cycles

The coordinate order is (u,v) = (y_Shi,x_Shi). We retain the bounds
on the curves in the annuli and polygon of Gerko's lower-bound proof.
The barrier and retiming steps follow FourCycles.StarCycles and
FourCycles.Shi, and the translated orbit uses FourCycles.FourLower.
-/
noncomputable section
namespace ReversibleQuintics
open QuadraticODE FourCycles Set
open FourCycles.Barriers

/-- Vary only the first offset. -/
def shiFamily (c : ℝ) : VF := pull (c, -20000001) Shi.field.eval

theorem shi_quadratic : quadratic Shi.field.eval :=
  (FourCycles.Field.representable_iff _).mp ⟨Shi.field,rfl⟩

/-- Coordinates and constants in the order used in the paper. -/
theorem example16_eq (x y : ℝ) :
    example16 (x,y) =
      let u := x^2 - 1
      let v := y^2 - 20000001
      let ν : ℝ := -(1/10^336)
      let a : ℝ := 5 - 1/10^56
      let b : ℝ := 25 - 9*(1/10^56) + 8*(1/10^168)
      (y * (v*(1+v-b*u) - ν*u*(u-1)), x * (u*(u-1) + (ν+a*u)*v - 10*v^2)) := by
  have hn : Shi.ν = -(1/10^336) := by
    simp only [Shi.ν, ← pow_mul, Nat.reduceMul]
  simp only [example16, pull, square, Shi.eval, Shi.Y, Shi.X, hn, Shi.a, Shi.b,
    Shi.δ, Shi.ε, sub_eq_add_neg]

/-- Small enough to separate these curves from the translated polygon. -/
def nearOrigin : Set Orbit :=
  {C | C ∈ Shi.field.cycles ∧ ∀ z ∈ C, |z.1| < 1/100 ∧ |z.2| < 1/100}

def farFromOrigin (C : Orbit) : Prop :=
  ∀ z ∈ C, 3/100 ≤ z.1 ∧ -20000000 ≤ z.2

private theorem barrier_signs (j : ℕ) (hj : j ≤ 3) :
    song.Outward ((-1)*(-1)^j) (level 3 j) := by
  interval_cases j
  · simpa [level] using song_oval1
  · simpa [level] using song_oval2
  · simpa [level] using song_oval3
  · simpa [level, show (-1:ℝ)^3 = -1 by norm_num] using song_oval4

/-- These three cycles enclose the origin and clear the higher horizontal cut. -/
def innerThree : Set Orbit :=
  {C | C ∈ nearOrigin ∧ C ∈ Shi.field.nest 0 ∧ ∀ z ∈ C, -(1/1000000) < z.2}

/-- Retain both the size bound and the disjoint open band for each curve. -/
private theorem band_cycle (i : Fin 3) :
    ∃ C ∈ innerThree, ∀ z ∈ C,
      song.P z.1 z.2 ∈ Ioo ((level 3 i)^2) ((level 3 (i.val+1))^2) := by
  have ho := barrier_signs (i.val+1) i.isLt
  rw [pow_succ,mul_neg_one,mul_neg] at ho
  have hs : (-1:ℝ)*(-1)^i.val ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  obtain ⟨C,hC,hband⟩ := song.nest_in_annulus song_good hs
    (level_pos 3 i) (level_order i.isLt) (level_bound i.isLt) (barrier_signs i i.isLt.le) ho
  have h := (song.retime _ hs).nest hC
  change id '' C ∈ (song.field 1).nest 0 at h
  rw [image_id, Shi.exact_jet] at h
  have bounds (z : Plane) (hz : z ∈ C) : |z.1| < 1/1000000 ∧ |z.2| < 1/1000000 := by
    have ha := song.axes z.1 z.2 song_good (Real.sqrt_nonneg _) (song.radius_sq song_good z.1 z.2)
    have hr := (hband hz).1.trans (show Data.R < 1/1000000 by norm_num [Data.R])
    exact ⟨ha.1.trans_lt hr,ha.2.1.trans_lt hr⟩
  have hn : C ∈ nearOrigin := by
    refine ⟨h.1,?_⟩
    intro z hz
    obtain ⟨hx,hy⟩ := bounds z hz
    constructor <;> linarith
  exact ⟨C,⟨hn,h,fun z hz => (abs_lt.mp (bounds z hz).2).1⟩,fun _ hz => (hband hz).2⟩

theorem three_inner : 3 ≤ innerThree.encard := by
  choose f hf hsub using band_cycle
  have hd (i j : Fin 3) (hij : i < j) : f i ≠ f j := by
    intro he
    obtain ⟨z,hz⟩ : (f i).Nonempty := by
      obtain ⟨z,_,_,_,hz⟩ := (hf i).1.1.1
      exact ⟨z 0,hz ▸ mem_range_self 0⟩
    have h1 := (hsub i z hz).2
    have h2 := (hsub j z (he ▸ hz)).1
    have hle := level_mono 3 (show i.val+1 ≤ j.val from hij)
    exact (h2.trans h1).not_ge (pow_le_pow_left₀ (level_pos 3 (i.val+1)).le hle 2)
  have hi : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hh|hh|hh
    · exact (hd i j hh he).elim
    · exact hh
    · exact (hd j i hh he.symm).elim
  simpa using hi.encard_range.symm.le.trans (encard_le_encard (range_subset_iff.mpr hf))

theorem three_near : 3 ≤ nearOrigin.encard :=
  three_inner.trans (encard_le_encard (fun _ h => h.1))

/-- The fourth loop crosses a downward ray beyond the inner ellipse. -/
def outerMark (D : Orbit) : Prop :=
  farFromOrigin D ∧ D ∈ Shi.field.nest (1,0) ∧ ∃ z ∈ D, z.2 ≤ -(1/100000)

open FourCycles.Shi in
theorem fourth_dips : ∃ D, outerMark D := by
  obtain ⟨C,hC,hs⟩ := FourCycles.Rotation.cycle_of_section compact_K turns inward shifted_zero
    (by norm_num [r]) (by norm_num [r,roof]) section_left section_right
  have hs0 := surrounds_origin hC.1 (hs.trans interior_subset)
  have hn := translate.nest (show C ∈ shifted.nest 0 from ⟨hC,shifted_zero,hs0⟩)
  have he : translate.map 0 = (1,0) := by change ((1,0):Plane)+0 = (1,0); simp
  rw [he] at hn
  let B : Frame := ⟨(1,0),(0,1),by norm_num [wedge]⟩
  obtain ⟨t,ht,hit⟩ := B.surrounds_ray hs0 (-1) (by norm_num)
  have hpt : ((0,-t) : Plane) ∈ C := by
    simpa [B,Frame.x,Frame.y,Frame.point,wedge] using hit
  have hk0 : ((0,-t) : Plane) ∈ K := interior_subset (hs hpt)
  have hel := hk0 .inner
  norm_num [g,ellipse,r] at hel
  have ht' : 1/100000 ≤ t := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self ht.le h]
  refine ⟨translate.map '' C, ?_, hn, translate.map (0,-t), mem_image_of_mem _ hpt, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hk : z ∈ K := interior_subset (hs hz)
    have hl := hk .left
    change 3/100 ≤ 1 + z.1 ∧ -20000000 ≤ 0 + z.2
    refine ⟨floor_bound hk,?_⟩
    simp only [g,wall] at hl
    linarith
  · change 0 + -t ≤ -(1/100000)
    linarith

theorem one_far : ∃ D ∈ Shi.field.cycles, farFromOrigin D := by
  obtain ⟨D,hD⟩ := fourth_dips
  exact ⟨D,hD.2.1.1,hD.1⟩

theorem shi_four : (cycles Shi.field.eval).encard = 4 := by
  apply le_antisymm (Palomar.bound.1 _ shi_quadratic).2.1
  rw [cycles_eq]
  exact Shi.four_cycles

/-- No fifth orbit can lie outside the four enclosures. -/
theorem shi_decomposition :
    ∃ D, farFromOrigin D ∧ cycles Shi.field.eval = insert D nearOrigin := by
  obtain ⟨D,hD,hfar⟩ := one_far
  have hd : D ∉ nearOrigin := by
    intro h
    obtain ⟨z,_,_,_,hz⟩ := hD.1
    have hm : z 0 ∈ D := hz.subset (mem_range_self 0)
    have h1 := (hfar _ hm).1
    have h2 := (abs_lt.mp (h.2 _ hm).1).2
    linarith
  have hf : (cycles Shi.field.eval).Finite :=
    Set.finite_of_encard_le_coe (k := 4) (by rw [shi_four]; norm_num)
  refine ⟨D,hfar,(hf.eq_of_subset_of_encard_le' ?_ ?_).symm⟩
  · rw [cycles_eq]
    exact insert_subset hD (fun _ h => h.1)
  · rw [shi_four,encard_insert_of_notMem hd]
    exact (show (4:ℕ∞) ≤ 3 + 1 by norm_num).trans (add_le_add three_near (le_refl 1))

theorem shi_visible : visible (-1,-20000001) Shi.field.eval = cycles Shi.field.eval := by
  obtain ⟨D,hfar,hall⟩ := shi_decomposition
  refine Subset.antisymm (fun _ h => h.1) ?_
  intro C hc
  refine ⟨hc,?_⟩
  intro z hz
  change -1 < z.1 ∧ -20000001 < z.2
  rw [hall,mem_insert_iff] at hc
  rcases hc with rfl | hn
  · obtain ⟨h1,h2⟩ := hfar z hz
    constructor <;> linarith
  · obtain ⟨h1,h2⟩ := hn.2 z hz
    constructor <;> linarith [(abs_lt.mp h1).1,(abs_lt.mp h2).1]

/-- The particular field with the coefficients printed in the note. -/
theorem example16_count : (cycles example16).encard = 16 := by
  rw [example16,exact_count _ _ shi_quadratic,shi_visible,shi_four]
  norm_num

#print axioms example16_eq
#print axioms shi_decomposition
#print axioms example16_count

/-! ## Moving the vertical cut

At a leftmost point of a periodic trajectory the horizontal speed
vanishes. On the small square, Shi.Y has at most one zero in v for
a given u. Thus distinct cycles there have different left endpoints.
The fourth cycle is already separated by the polygon bound.
-/

def leftEdge (C : Orbit) : ℝ := sInf (Prod.fst '' C)

theorem left_point {C : Orbit} (hc : C ∈ cycles Shi.field.eval) :
    ∃ z ∈ C, z.1 = leftEdge C ∧ Shi.Y z.2 z.1 = 0 ∧ ∀ w ∈ C, z.1 ≤ w.1 := by
  have hk := orbitCompact hc.1
  obtain ⟨f,hf,_,_,rfl⟩ := hc.1
  obtain ⟨_,⟨t,rfl⟩,hm⟩ := hk.exists_isMinOn (range_nonempty f) continuous_fst.continuousOn
  have hl : IsLeast (Prod.fst '' range f) (f t).1 := by
    refine ⟨mem_image_of_mem _ (mem_range_self t),?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hm hw
  have he : IsLocalMin (fun s => (f s).1) t :=
    Filter.Eventually.of_forall fun s => hm (mem_range_self s)
  have hz := he.hasDerivAt_eq_zero (hf t).fst
  rw [Shi.eval] at hz
  exact ⟨f t,mem_range_self t,hl.csInf_eq.symm,hz,fun w hw => hm hw⟩

private theorem near_unique {C D : Orbit} (hc : C ∈ cycles Shi.field.eval)
    (hd : D ∈ cycles Shi.field.eval) (hC : C ∈ nearOrigin) (hD : D ∈ nearOrigin)
    (he : leftEdge C = leftEdge D) : C = D := by
  obtain ⟨z,hz,ez,hz0,_⟩ := left_point hc
  obtain ⟨w,hw,ew,hw0,_⟩ := left_point hd
  have hu : z.1 = w.1 := ez.trans (he.trans ew.symm)
  rw [← hu] at hw0
  have hp : 0 < 1 + z.2 + w.2 - Shi.b*z.1 := by
    obtain ⟨_,_,_,_,hb,hb'⟩ := Shi.coeff_bounds
    obtain ⟨hx,hy⟩ := hC.2 z hz
    have hz' := (abs_lt.mp hy).1
    have hw' := (abs_lt.mp (hD.2 w hw).2).1
    have hmul := mul_le_mul_of_nonneg_left (abs_lt.mp hx).2.le (show 0 ≤ Shi.b by linarith)
    linarith
  have heq : (z.2 - w.2) * (1 + z.2 + w.2 - Shi.b*z.1) = 0 := by
    unfold Shi.Y at hz0 hw0
    linear_combination hz0 - hw0
  have hzw := Prod.ext hu (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hp.ne'))
  exact sameOrbit (quad_smooth shi_quadratic) hc.1 hd.1 hz (hzw.symm ▸ hw)

theorem left_injective : InjOn leftEdge (cycles Shi.field.eval) := by
  obtain ⟨B,hB,hall⟩ := shi_decomposition
  have apart (C : Orbit) (hc : C ∈ nearOrigin) : leftEdge C < leftEdge B := by
    obtain ⟨z,hz,ez,_,_⟩ := left_point (show C ∈ cycles Shi.field.eval by rw [hall,mem_insert_iff]; exact Or.inr hc)
    obtain ⟨w,hw,ew,_,_⟩ := left_point (show B ∈ cycles Shi.field.eval by rw [hall,mem_insert_iff]; exact Or.inl rfl)
    rw [← ez,← ew]
    linarith [(abs_lt.mp (hc.2 _ hz).1).2,(hB _ hw).1]
  intro C hc D hd he
  have hc' := hall.subset hc
  have hd' := hall.subset hd
  rcases mem_insert_iff.mp hc' with rfl | hn
  · rcases mem_insert_iff.mp hd' with rfl | hn'
    · rfl
    · exact ((apart _ hn').ne he.symm).elim
  · rcases mem_insert_iff.mp hd' with rfl | hn'
    · exact ((apart _ hn).ne he).elim
    · exact near_unique hc hd hn hn' he

/-- All four curves clear the fixed horizontal boundary. -/
theorem shi_cut (c : ℝ) : visible (c,-20000001) Shi.field.eval =
    {C ∈ cycles Shi.field.eval | c < leftEdge C} := by
  ext C
  constructor
  · rintro ⟨hc,h⟩
    obtain ⟨z,hz,ez,_,_⟩ := left_point hc
    exact ⟨hc,ez ▸ (show c < z.1 from (h z hz).1)⟩
  · rintro ⟨hc,h⟩
    obtain ⟨z,hz,ez,_,hmin⟩ := left_point hc
    have hv := shi_visible.symm.subset hc
    exact ⟨hc,fun w hw => ⟨h.trans_le (ez ▸ hmin w hw), (hv.2 w hw).2⟩⟩

/-- All four transition values, without taking any numerical approximations.
At a transition the touching curve is excluded by the strict inequality. -/
theorem shi_staircase :
    ∃ T : Set ℝ, T.encard = 4 ∧ ∀ c : ℝ,
      (cycles (shiFamily c)).encard = 4 * (T ∩ Ioi c).encard := by
  refine ⟨leftEdge '' cycles Shi.field.eval, left_injective.encard_image.trans shi_four, ?_⟩
  intro c
  have he : leftEdge '' visible (c,-20000001) Shi.field.eval =
      (leftEdge '' cycles Shi.field.eval) ∩ Ioi c := by
    rw [shi_cut]
    ext x
    constructor
    · rintro ⟨C,⟨hc,hm⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hc,hm⟩
    · rintro ⟨⟨C,hc,rfl⟩,hm⟩
      exact ⟨C,⟨hc,hm⟩,rfl⟩
  have hi : InjOn leftEdge (visible (c,-20000001) Shi.field.eval) :=
    left_injective.mono (fun _ h => h.1)
  rw [shiFamily,exact_count _ _ shi_quadratic,← he,hi.encard_image]

/-- Two explicit rational cuts, 1/100 and 2/100, bracket a four-cycle interval. -/
theorem shi_four_interval (c : ℝ) (hc : c ∈ Icc (1/100:ℝ) (2/100)) :
    (cycles (shiFamily c)).encard = 4 := by
  obtain ⟨B,hB,hall⟩ := shi_decomposition
  have he : visible (c,-20000001) Shi.field.eval = {B} := by
    apply Subset.antisymm
    · rintro C ⟨hC,hv⟩
      rcases mem_insert_iff.mp (hall.subset hC) with h | h
      · exact mem_singleton_iff.mpr h
      · obtain ⟨f,_,_,_,hf⟩ := hC.1
        have hm : f 0 ∈ C := hf.subset (mem_range_self 0)
        have h1 : c < (f 0).1 := (hv _ hm).1
        exact ((abs_lt.mp (h.2 _ hm).1).2.not_ge (hc.1.trans h1.le)).elim
    · refine singleton_subset_iff.mpr ⟨hall.symm.subset (mem_insert _ _),?_⟩
      intro z hz
      obtain ⟨h1,h2⟩ := hB _ hz
      change c < z.1 ∧ -20000001 < z.2
      constructor <;> linarith [hc.2]
  rw [shiFamily,exact_count _ _ shi_quadratic,he,encard_singleton,mul_one]

/-- A rational upper endpoint still strictly below every surviving threshold. -/
private theorem rational_gap {S : Set ℝ} (hf : S.Finite) (c : ℝ) (h : ∀ x ∈ S, c < x) :
    ∃ d : ℚ, c < (d:ℝ) ∧ ∀ x ∈ S, (d:ℝ) < x := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,hm⟩ := hf.isCompact.exists_isMinOn hn continuous_id.continuousOn
    obtain ⟨d,h1,h2⟩ := exists_rat_btwn (h x hx)
    exact ⟨d,h1,fun y hy => h2.trans_le (hm hy)⟩
  · obtain ⟨d,hd,_⟩ := exists_rat_btwn (lt_add_one c)
    exact ⟨d,hd,fun x hx => (hn ⟨x,hx⟩).elim⟩

def selected (c : ℝ) : Set Orbit := {C ∈ cycles Shi.field.eval | c < leftEdge C}

private theorem next_cut (c : ℝ) (n : ℕ) (hn : (selected c).encard = ↑(n+1 : ℕ)) :
    ∃ d : ℚ, c < (d:ℝ) ∧ (selected d).encard = ↑n := by
  have hf := finite_of_encard_eq_coe hn
  have hp : (selected c).Nonempty := encard_pos.mp (by rw [hn]; positivity)
  obtain ⟨_,⟨C,hC,rfl⟩,hm⟩ :=
    (hf.image leftEdge).isCompact.exists_isMinOn (hp.image leftEdge) continuous_id.continuousOn
  let T := selected c \ {C}
  have ht : T.Finite := hf.subset sdiff_subset
  have habove : ∀ x ∈ leftEdge '' T, leftEdge C < x := by
    rintro _ ⟨D,hD,rfl⟩
    have hle : leftEdge C ≤ leftEdge D := hm (mem_image_of_mem _ hD.1)
    exact lt_of_le_of_ne hle fun e => hD.2 (mem_singleton_iff.mpr (left_injective hC.1 hD.1.1 e).symm)
  obtain ⟨d,h1,h2⟩ := rational_gap (ht.image leftEdge) _ habove
  have hcd := hC.2.trans h1
  have he : selected d = T := by
    ext D
    constructor
    · rintro ⟨hd,h⟩
      refine ⟨⟨hd,hcd.trans h⟩,?_⟩
      intro heq
      have he := mem_singleton_iff.mp heq
      exact h1.not_ge (show (d:ℝ) ≤ leftEdge C by rw [← he]; exact h.le)
    · intro hd
      exact ⟨hd.1.1,h2 _ (mem_image_of_mem _ hd)⟩
  refine ⟨d,hcd,?_⟩
  rw [he]
  unfold T
  rw [encard_sdiff (singleton_subset_iff.mpr hC)
    (finite_singleton C),hn,encard_singleton]
  have hsub := (ENat.natCast_sub (n+1) 1).symm
  rw [Nat.add_sub_cancel] at hsub
  simpa only [Nat.cast_one] using hsub

/-- Every intermediate number of quadratic cycles occurs at a rational cut. -/
theorem selected_count (n : ℕ) (hn : n ≤ 4) : ∃ c : ℚ, (selected c).encard = ↑n := by
  have base : (selected (-1)).encard = 4 := by
    change {C ∈ cycles Shi.field.eval | -1 < leftEdge C}.encard = 4
    rw [← shi_cut,shi_visible,shi_four]
  obtain ⟨c3,_,h3⟩ := next_cut (-1) 3 (by simpa using base)
  obtain ⟨c2,_,h2⟩ := next_cut c3 2 h3
  obtain ⟨c1,_,h1⟩ := next_cut c2 1 h2
  obtain ⟨c0,_,h0⟩ := next_cut c1 0 h1
  interval_cases n
  · exact ⟨c0,h0⟩
  · exact ⟨c1,h1⟩
  · exact ⟨c2,h2⟩
  · exact ⟨c3,h3⟩
  · exact ⟨-1,by simpa using base⟩

/-- Each total persists on a nondegenerate interval with rational endpoints. -/
theorem shi_intervals (n : ℕ) (hn : n ≤ 4) :
    ∃ a b : ℚ, a < b ∧ ∀ c ∈ Icc (a:ℝ) (b:ℝ),
      (cycles (shiFamily c)).encard = 4 * (n:ℕ∞) := by
  obtain ⟨a,ha⟩ := selected_count n hn
  have hf := finite_of_encard_eq_coe ha
  obtain ⟨b,hb,hgap⟩ := rational_gap (hf.image leftEdge) a (by
    rintro _ ⟨C,hC,rfl⟩
    exact hC.2)
  refine ⟨a,b,by exact_mod_cast hb,?_⟩
  intro c hc
  have he : visible (c,-20000001) Shi.field.eval = selected a := by
    rw [shi_cut]
    exact Subset.antisymm (fun _ h => ⟨h.1,hc.1.trans_lt h.2⟩)
      (fun C h => ⟨h.1,hc.2.trans_lt (hgap _ (mem_image_of_mem _ h))⟩)
  rw [shiFamily,exact_count _ _ shi_quadratic,he,ha]

/-- Every count for the entire square family occurs already along this rational line. -/
theorem square_spectrum (a : Point) (v : VF) (hv : quadratic v) :
    ∃ q : ℚ, (cycles (pull a v)).encard = (cycles (shiFamily q)).encard := by
  have h4 : (visible a v).encard ≤ 4 :=
    (encard_le_encard (show visible a v ⊆ cycles v from fun _ h => h.1)).trans
      (Palomar.bound.1 _ hv).2.1
  have hf := finite_of_encard_le_coe (s := visible a v) (k := 4) (by simpa using h4)
  obtain ⟨n,hn⟩ := hf.exists_encard_eq_coe
  rw [hn] at h4
  obtain ⟨q,r,hqr,h⟩ := shi_intervals n (by exact_mod_cast h4)
  have hle : (q:ℝ) ≤ (r:ℝ) := by exact_mod_cast hqr.le
  exact ⟨q,by rw [exact_count _ _ hv,hn,h q (left_mem_Icc.mpr hle)]⟩

/-- We know which equilibria the four curves enclose, and which one
    the horizontal cut removes. -/
theorem marked_decomposition :
    ∃ B, outerMark B ∧ B ∉ innerThree ∧ cycles Shi.field.eval = insert B innerThree := by
  obtain ⟨B,hB⟩ := fourth_dips
  have hn : B ∉ innerThree := by
    intro h
    obtain ⟨z,hz,hl⟩ := hB.2.2
    linarith [h.2.2 z hz]
  have hf : (cycles Shi.field.eval).Finite :=
    Set.finite_of_encard_le_coe (k := 4) (by rw [shi_four]; norm_num)
  refine ⟨B,hB,hn,(hf.eq_of_subset_of_encard_le' ?_ ?_).symm⟩
  · rw [cycles_eq]
    exact insert_subset hB.2.1.1 (fun _ h => h.1.1)
  · rw [shi_four,encard_insert_of_notMem hn]
    exact (show (4:ℕ∞) ≤ 3 + 1 by norm_num).trans (add_le_add three_inner (le_refl 1))

/-- The vertical cut selects these members of the nest at zero. -/
def smallAt (c : ℝ) : Set Orbit := {C ∈ innerThree | c < leftEdge C}

/-- Any horizontal cut in this band clears the inner nest and removes B. -/
theorem high_cut {c d : ℝ} (hd : d ∈ Icc (-(1/100000 : ℝ)) (-(1/1000000))) :
    visible (c,d) Shi.field.eval = smallAt c := by
  obtain ⟨B,hB,_,hall⟩ := marked_decomposition
  ext C
  constructor
  · rintro ⟨hc,h⟩
    rcases mem_insert_iff.mp (hall.subset hc) with rfl | hi
    · obtain ⟨z,hz,hz'⟩ := hB.2.2
      exact ((h _ hz).2.not_ge (hz'.trans hd.1)).elim
    · obtain ⟨z,hz,ez,_,_⟩ := left_point hc
      exact ⟨hi,ez ▸ (show c < z.1 from (h z hz).1)⟩
  · rintro ⟨hi,he⟩
    have hc : C ∈ cycles Shi.field.eval := hall.symm.subset (mem_insert_of_mem _ hi)
    obtain ⟨z,_,ez,_,hm⟩ := left_point hc
    exact ⟨hc,fun w hw => ⟨he.trans_le (ez ▸ hm w hw),hd.2.trans_lt (hi.2.2 w hw)⟩⟩

/-- At the same vertical cut, lowering the horizontal line adds precisely B. -/
theorem low_cut {B : Orbit} (hB : outerMark B) (hall : cycles Shi.field.eval = insert B innerThree)
    {c d : ℝ} (hc : c ≤ 2/100) (hd : d ≤ -20000001) :
    visible (c,d) Shi.field.eval = insert B (smallAt c) := by
  ext C
  constructor
  · rintro ⟨hC,h⟩
    rcases mem_insert_iff.mp (hall.subset hC) with hcb | hi
    · exact mem_insert_iff.mpr (Or.inl hcb)
    · obtain ⟨z,hz,ez,_,_⟩ := left_point hC
      exact mem_insert_of_mem _ ⟨hi,ez ▸ (show c < z.1 from (h z hz).1)⟩
  · intro h
    rcases mem_insert_iff.mp h with rfl | hi
    · refine ⟨hall.symm.subset (mem_insert _ _),?_⟩
      intro z hz
      obtain ⟨h1,h2⟩ := hB.1 z hz
      change c < z.1 ∧ d < z.2
      constructor <;> linarith
    · have hC : C ∈ cycles Shi.field.eval := hall.symm.subset (mem_insert_of_mem _ hi.1)
      obtain ⟨z,_,ez,_,hm⟩ := left_point hC
      refine ⟨hC,fun w hw => ⟨hi.2.trans_le (ez ▸ hm w hw),?_⟩⟩
      change d < w.2
      linarith [hi.1.2.2 w hw]


/-- Clamp a cut to the short window in which B always survives.
    A nonempty selection contains B, since B is the rightmost curve. -/
private theorem window {B : Orbit} (hB : outerMark B)
    (hall : cycles Shi.field.eval = insert B innerThree)
    {q : ℝ} (hn : (selected q).Nonempty) :
    ∃ c : ℝ, -1 ≤ c ∧ c < 2/100 ∧ selected c = selected q := by
  have hb : B ∈ cycles Shi.field.eval := hall.symm.subset (mem_insert _ _)
  have he : 2/100 < leftEdge B := by
    obtain ⟨z,hz,ez,_,_⟩ := left_point hb
    rw [← ez]
    linarith [(hB.1 z hz).1]
  have small (C : Orbit) (hC : C ∈ cycles Shi.field.eval) (hi : C ∈ innerThree) :
      leftEdge C < 1/100 := by
    obtain ⟨z,hz,ez,_,_⟩ := left_point hC
    rw [← ez]
    exact (abs_lt.mp (hi.1.2 z hz).1).2
  have hq : q < leftEdge B := by
    obtain ⟨C,hC,h⟩ := hn
    rcases mem_insert_iff.mp (hall.subset hC) with hcb | hi
    · exact hcb ▸ h
    · exact h.trans ((small C hC hi).trans (lt_trans (by norm_num) he))
  refine ⟨max (-1) (min q (1/100)), le_max_left _ _,
    max_lt (by norm_num) ((min_le_right _ _).trans_lt (by norm_num)), ?_⟩
  ext C
  constructor
  · rintro ⟨hc,hh⟩
    refine ⟨hc,?_⟩
    rcases mem_insert_iff.mp (hall.subset hc) with hcb | hi
    · rw [hcb]; exact hq
    · exact (min_lt_iff.mp ((le_max_right _ _).trans_lt hh)).resolve_right
        (small C hc hi).not_gt
  · rintro ⟨hc,h⟩
    have h1 := shi_visible.symm.subset hc
    rw [shi_cut] at h1
    exact ⟨hc,max_lt h1.2 ((min_le_left _ _).trans_lt h)⟩

/-- All four sizes of the small nest occur on intervals of positive length.
    The actual selection stays fixed on each such interval. -/
theorem inner_intervals (n : ℕ) (hn : n ≤ 3) :
    ∃ a b : ℝ, -1 ≤ a ∧ a < b ∧ b ≤ 2/100 ∧
      ∃ S : Set Orbit, S ⊆ innerThree ∧ S.encard = ↑n ∧
        ∀ c ∈ Icc a b, smallAt c = S := by
  obtain ⟨B,hB,hout,hall⟩ := marked_decomposition
  obtain ⟨q,hq⟩ := selected_count (n+1) (by omega)
  obtain ⟨a,ha,ha',hea⟩ := window hB hall (q := (q:ℝ))
    (encard_pos.mp (by rw [hq]; positivity))
  have hs : (selected a).encard = ↑(n+1 : ℕ) := by rw [hea,hq]
  have he : selected a = insert B (smallAt a) := by
    have h := low_cut hB hall ha'.le (le_refl (-20000001))
    rw [shi_cut] at h
    exact h
  have hmem : {B} ⊆ selected a := by rw [he]; exact singleton_subset_iff.mpr (mem_insert _ _)
  have hdiff : smallAt a = selected a \ {B} := by
    rw [he]
    ext C
    constructor
    · intro hc
      exact ⟨mem_insert_of_mem _ hc,fun eq => hout ((mem_singleton_iff.mp eq) ▸ hc.1)⟩
    · rintro ⟨hc,hnc⟩
      exact (mem_insert_iff.mp hc).resolve_left (fun h => hnc (mem_singleton_iff.mpr h))
  have hf := finite_of_encard_eq_coe hs
  obtain ⟨b,hb,hgap⟩ := rational_gap (hf.image leftEdge) a (by
    rintro _ ⟨C,hC,rfl⟩
    exact hC.2)
  refine ⟨a,min (b:ℝ) (2/100),ha,lt_min hb ha',min_le_right _ _,smallAt a,
    fun _ h => h.1,?_,?_⟩
  · rw [hdiff,encard_sdiff hmem (finite_singleton B),hs,encard_singleton]
    have hsub := (ENat.natCast_sub (n+1) 1).symm
    rw [Nat.add_sub_cancel] at hsub
    simpa only [Nat.cast_one] using hsub
  · intro c hc
    refine Subset.antisymm (fun _ h => ⟨h.1,hc.1.trans_lt h.2⟩) ?_
    intro C hC
    have h : C ∈ selected a := he.symm.subset (mem_insert_of_mem _ hC)
    exact ⟨hC.1,(hc.2.trans (min_le_left _ _)).trans_lt (hgap _ (mem_image_of_mem _ h))⟩


/-! ## A single parabola through all eight marked selections

At t and at -20000002-t, the vertical line is in exactly the same place.
The two horizontal lines are on opposite sides of the fourth loop's minimum.
-/

def sweepX (t : ℝ) : ℝ := t * (20000002 + t)
def sweepOffset (t : ℝ) : Point := (sweepX t, t - 1/200000)
def sweep (t : ℝ) : VF := pull (sweepOffset t) Shi.field.eval
def mate (t : ℝ) : ℝ := -20000002 - t

theorem mate_x (t : ℝ) : sweepX (mate t) = sweepX t := by
  unfold sweepX mate
  ring

private theorem sweep_window {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 2/100) :
    ∃ p q : ℚ, p < q ∧ ∀ t ∈ Icc (p:ℝ) (q:ℝ),
      t ∈ Icc (-(1/1000000 : ℝ)) (1/1000000) ∧ sweepX t ∈ Icc a b := by
  let l : ℝ := -(1/1000000)
  let r : ℝ := 1/1000000
  have hlr : l ≤ r := by norm_num [l,r]
  have hl : sweepX l ≤ a := (show sweepX l ≤ -1 by norm_num [sweepX,l]).trans ha
  have hr : b ≤ sweepX r := hb.trans (by norm_num [sweepX,r])
  have hc : Continuous sweepX := by unfold sweepX; fun_prop
  have hmono : MonotoneOn sweepX (Icc l r) := by
    intro x hx y hy hxy
    have hp : 0 ≤ 20000002 + x + y := by
      have h := hx.1
      dsimp [l] at h
      linarith
    unfold sweepX
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hp]
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc hlr hc.continuousOn
    (show a ∈ Icc (sweepX l) (sweepX r) from ⟨hl,hab.le.trans hr⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc hlr hc.continuousOn
    (show b ∈ Icc (sweepX l) (sweepX r) from ⟨hl.trans hab.le,hr⟩)
  have hxy : x < y := by
    by_contra! h
    have hh := hmono hy hx h
    rw [ey,ex] at hh
    exact hab.not_ge hh
  obtain ⟨p,hxp,hpy⟩ := exists_rat_btwn hxy
  obtain ⟨q,hpq,hqy⟩ := exists_rat_btwn hpy
  refine ⟨p,q,by exact_mod_cast hpq,?_⟩
  intro t ht
  have hxt := hxp.le.trans ht.1
  have hty := ht.2.trans hqy.le
  have hm : t ∈ Icc l r := ⟨hx.1.trans hxt,hty.trans hy.2⟩
  rw [← ex,← ey]
  exact ⟨hm,hmono hx hm hxt,hmono hm hy hty⟩

/-- At paired parameter values the same n origin cycles survive. Exactly one
    of the two cuts also admits the cycle surrounding (1,0). The selection,
    not just its cardinality, persists on a rational interval. -/
theorem paired_sweep :
    ∃ B, outerMark B ∧ B ∉ innerThree ∧
      ∀ n : ℕ, n ≤ 3 → ∃ (S : Set Orbit) (p q : ℚ),
        S ⊆ innerThree ∧ S.encard = ↑n ∧ p < q ∧ ∀ t ∈ Icc (p:ℝ) (q:ℝ),
          visible (sweepOffset t) Shi.field.eval = S ∧
          visible (sweepOffset (mate t)) Shi.field.eval = insert B S ∧
          (cycles (sweep t)).encard = 4 * (n:ℕ∞) ∧
          (cycles (sweep (mate t))).encard = 4 * ((n:ℕ∞) + 1) := by
  obtain ⟨B,hB,hout,hall⟩ := marked_decomposition
  refine ⟨B,hB,hout,?_⟩
  intro n hn
  obtain ⟨a,b,ha,hab,hb,S,hS,hnS,hfix⟩ := inner_intervals n hn
  obtain ⟨p,q,hpq,hw⟩ := sweep_window ha hab hb
  refine ⟨S,p,q,hS,hnS,hpq,?_⟩
  intro t ht
  obtain ⟨⟨ht1,ht2⟩,hx⟩ := hw t ht
  have hi : visible (sweepOffset t) Shi.field.eval = S :=
    (high_cut (c := sweepX t) (d := t - 1/200000) (by constructor <;> linarith)).trans (hfix _ hx)
  have lo : visible (sweepOffset (mate t)) Shi.field.eval = insert B S := by
    rw [sweepOffset,mate_x,low_cut hB hall (hx.2.trans hb) (by unfold mate; linarith),hfix _ hx]
  have hnot : B ∉ S := fun h => hout (hS h)
  refine ⟨hi,lo,?_,?_⟩
  · rw [sweep,exact_count _ _ shi_quadratic,hi,hnS]
  · rw [sweep,exact_count _ _ shi_quadratic,lo,encard_insert_of_notMem hnot,hnS]

#print axioms inner_intervals
#print axioms mate_x
#print axioms paired_sweep

#print axioms fourth_dips
#print axioms marked_decomposition
#print axioms high_cut
#print axioms low_cut

#print axioms left_injective
#print axioms shi_staircase
#print axioms shi_four_interval
#print axioms shi_intervals
#print axioms square_spectrum
end ReversibleQuintics
