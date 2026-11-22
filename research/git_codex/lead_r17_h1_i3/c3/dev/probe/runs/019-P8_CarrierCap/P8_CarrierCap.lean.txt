import I3WReductionR3
import DifferentialGeometry.Topology.PlanarJordan.InnermostDisk

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies
open NativeComparisonTransport I3C I3U I3V

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Planar Schoenflies cap parametrization and contour-component lemma -/

private theorem sphere_coord_bound {z : Disk 2} (hz : z ∈ cutCircle) :
    -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ z 0 ^ 2 + z 1 ^ 2 = 1 := by
  have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hsq : ∑ i : Fin 2, ‖z i‖ ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq z
    rw [h1] at this
    have h2 := congrArg (· ^ 2) this.symm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2
    simpa using h2
  rw [Fin.sum_univ_two] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  have h0sq : z 0 ^ 2 ≤ 1 := by linarith [sq_nonneg (z 1)]
  have h0abs : |z 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; exact h0sq
  exact ⟨(abs_le.mp h0abs).1, (abs_le.mp h0abs).2, hsq⟩

private theorem eq_of_sq_eq_same_sign {a b : ℝ} (h : a ^ 2 = b ^ 2)
    (hs : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hab | hab
  · exact hab
  · rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith

/-- Topological Schoenflies homeomorphism of `Disk 2` mapping `cutDisk` onto `C.carrier`,
the upper semicircle onto `range C.edge`, and the lower semicircle onto `range C.curved`. -/
theorem boundaryCutR2_schoenflies {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) :
    ∃ F : Disk 2 ≃ₜ Disk 2,
      F '' cutCircle = range C.edge ∪ range C.curved ∧
      F '' cutBall = Schoenflies.inside (range C.edge ∪ range C.curved) ∧
      F '' cutDisk = C.carrier ∧
      F '' {z : Disk 2 | z ∈ cutCircle ∧ 0 ≤ z 1} = range C.edge ∧
      F '' {z : Disk 2 | z ∈ cutCircle ∧ z 1 ≤ 0} = range C.curved := by
  let u (z : cutCircle) : unitInterval :=
    ⟨(z.val 0 + 1) / 2, by
      obtain ⟨hlo, hhi, _⟩ := sphere_coord_bound z.property
      exact ⟨by linarith, by linarith⟩⟩
  have huCont : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val).add
      continuous_const).div_const 2
  have hL : 0 < C.d - C.a := sub_pos.mpr C.ordered
  let param (t : unitInterval) : Icc C.a C.d :=
    ⟨C.a + (C.d - C.a) * t.val,
      ⟨le_add_of_nonneg_right (mul_nonneg hL.le t.property.1),
       by have := mul_le_mul_of_nonneg_left t.property.2 hL.le; linarith⟩⟩
  have hParamCont : Continuous param :=
    Continuous.subtype_mk (continuous_const.add (continuous_const.mul continuous_subtype_val)) _
  have hParamInj : Injective param := fun s t h => Subtype.ext <|
    mul_left_cancel₀ hL.ne' (add_left_cancel (congrArg Subtype.val h))
  have hParamSurj : Surjective param := fun ⟨v, hv⟩ =>
    ⟨⟨(v - C.a) / (C.d - C.a), ⟨div_nonneg (sub_nonneg.mpr hv.1) hL.le,
      (div_le_one hL).mpr (sub_le_sub_right hv.2 C.a)⟩⟩,
     Subtype.ext (by change C.a + (C.d - C.a) * ((v - C.a) / (C.d - C.a)) = v; field_simp [hL.ne']; ring)⟩
  let eTop : cutCircle → Disk 2 := fun z => C.edge (param (u z))
  let eBot : cutCircle → Disk 2 := fun z => C.curved (u z)
  let e : cutCircle → Disk 2 := fun z => if 0 ≤ z.val 1 then eTop z else eBot z
  have hAgree (z : cutCircle) (hz : z.val 1 = 0) : eTop z = eBot z := by
    obtain ⟨_, _, hsq⟩ := sphere_coord_bound z.property
    rw [hz, zero_pow two_ne_zero, add_zero] at hsq
    rcases sq_eq_one_iff.mp hsq with hx | hx
    · have hu1 : u z = 1 := Subtype.ext (by dsimp [u]; rw [hx]; norm_num)
      dsimp [eTop, eBot]; rw [hu1, C.curved.target]
      exact congrArg C.edge (Subtype.ext (by dsimp [param]; ring))
    · have hu0 : u z = 0 := Subtype.ext (by dsimp [u]; rw [hx]; norm_num)
      dsimp [eTop, eBot]; rw [hu0, C.curved.source]
      exact congrArg C.edge (Subtype.ext (by simp [param]))
  have heCont : Continuous e := by
    let A : Set cutCircle := {z | 0 ≤ z.val 1}
    let B' : Set cutCircle := {z | z.val 1 ≤ 0}
    have hA : IsClosed A := isClosed_le continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val)
    have hB' : IsClosed B' := isClosed_le
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val) continuous_const
    have hcA : ContinuousOn e A :=
      (C.edge_cont.comp (hParamCont.comp huCont)).continuousOn.congr fun z hz => ite_eq_left hz
    have hcB : ContinuousOn e B' :=
      (C.curved.continuous.comp huCont).continuousOn.congr fun z hz => by
        dsimp [e]; split_ifs with h0
        · exact hAgree z (le_antisymm hz h0)
        · rfl
    have hCov : A ∪ B' = univ := eq_univ_of_forall fun z => le_total 0 (z.val 1)
    exact continuousOn_univ.mp (hCov ▸ hcA.union_of_isClosed hcB hA hB')
  have huEq (z w : cutCircle) (h : u z = u w) : z.val 0 = w.val 0 := by
    have h' := congrArg Subtype.val h; dsimp [u] at h'; linarith
  have hNotEnd (w : cutCircle) (hw : ¬ 0 ≤ w.val 1) : u w ≠ 0 ∧ u w ≠ 1 := by
    have hsq := (sphere_coord_bound w.property).2.2
    have hwNeg : w.val 1 < 0 := lt_of_not_ge hw
    have hwSqPos : 0 < w.val 1 ^ 2 := sq_pos_of_ne_zero hwNeg.ne
    constructor
    · intro h0
      have hx : w.val 0 = -1 := by have := congrArg Subtype.val h0; dsimp [u] at this; linarith
      rw [hx] at hsq; norm_num at hsq; linarith
    · intro h1
      have hx : w.val 0 = 1 := by have := congrArg Subtype.val h1; dsimp [u] at this; linarith
      rw [hx] at hsq; norm_num at hsq; linarith
  have heInj : Injective e := by
    intro z w he
    have hsqZ := (sphere_coord_bound z.property).2.2
    have hsqW := (sphere_coord_bound w.property).2.2
    dsimp [e] at he
    split_ifs at he with hz hw hw
    · have hx := huEq z w (hParamInj (C.edge_emb he))
      have hySq : z.val 1 ^ 2 = w.val 1 ^ 2 := by rw [hx] at hsqZ; linarith
      have hy := eq_of_sq_eq_same_sign hySq (Or.inl ⟨hz, hw⟩)
      exact Subtype.ext (by ext i; fin_cases i <;> assumption)
    · obtain ⟨h0, h1⟩ := hNotEnd w hw
      have hIn := C.curved_inside (u w) h0 h1
      dsimp [eTop, eBot] at he; rw [← he] at hIn
      exact False.elim ((mem_ball_zero_iff.mp hIn).ne (mem_sphere_zero_iff_norm.mp (C.edge_on_circle _)))
    · obtain ⟨h0, h1⟩ := hNotEnd z hz
      have hIn := C.curved_inside (u z) h0 h1
      dsimp [eTop, eBot] at he; rw [he] at hIn
      exact False.elim ((mem_ball_zero_iff.mp hIn).ne (mem_sphere_zero_iff_norm.mp (C.edge_on_circle _)))
    · have hx := huEq z w (C.curved_emb.injective he)
      have hySq : z.val 1 ^ 2 = w.val 1 ^ 2 := by rw [hx] at hsqZ; linarith
      have hy := eq_of_sq_eq_same_sign hySq (Or.inr ⟨le_of_not_ge hz, le_of_not_ge hw⟩)
      exact Subtype.ext (by ext i; fin_cases i <;> assumption)
  have hTopImg : e '' {z : cutCircle | 0 ≤ z.val 1} = range C.edge := by
    ext p; constructor
    · rintro ⟨z, hz, rfl⟩; dsimp [e]; rw [ite_eq_left (show 0 ≤ z.val 1 from hz)]; exact mem_range_self _
    · rintro ⟨v, rfl⟩
      obtain ⟨t, rfl⟩ := hParamSurj v
      let x : ℝ := 2 * t.val - 1
      have hx2 : x ^ 2 ≤ 1 := sub_nonpos.mp (by
        rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
        exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [x]; linarith [t.property.2])
          (by dsimp [x]; linarith [t.property.1]))
      let y : ℝ := Real.sqrt (1 - x ^ 2)
      let w : Disk 2 := WithLp.toLp 2 ![x, y]
      have hwS : w ∈ cutCircle := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [w, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          y, Real.sq_sqrt (sub_nonneg.mpr hx2)]
        norm_num
      have hwy : 0 ≤ w 1 := Real.sqrt_nonneg _
      refine ⟨⟨w, hwS⟩, hwy, ?_⟩
      dsimp [e]; rw [ite_eq_left hwy]; dsimp [eTop]
      have hut : u ⟨w, hwS⟩ = t := Subtype.ext (by dsimp [u, w, x]; ring)
      rw [hut]
  have hBotImg : e '' {z : cutCircle | z.val 1 ≤ 0} = range C.curved := by
    ext p; constructor
    · rintro ⟨z, hz, rfl⟩
      dsimp [e]; split_ifs with h0
      · rw [hAgree z (le_antisymm hz h0)]; exact mem_range_self _
      · exact mem_range_self _
    · rintro ⟨t, rfl⟩
      let x : ℝ := 2 * t.val - 1
      have hx2 : x ^ 2 ≤ 1 := sub_nonpos.mp (by
        rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
        exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [x]; linarith [t.property.2])
          (by dsimp [x]; linarith [t.property.1]))
      let y : ℝ := -Real.sqrt (1 - x ^ 2)
      let w : Disk 2 := WithLp.toLp 2 ![x, y]
      have hwS : w ∈ cutCircle := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [w, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          y, neg_sq, Real.sq_sqrt (sub_nonneg.mpr hx2)]
        norm_num
      have hwy : w 1 ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
      refine ⟨⟨w, hwS⟩, hwy, ?_⟩
      have hut : u ⟨w, hwS⟩ = t := Subtype.ext (by dsimp [u, w, x]; ring)
      dsimp [e]; split_ifs with h0
      · rw [hAgree ⟨w, hwS⟩ (le_antisymm hwy h0)]; dsimp [eBot]; rw [hut]
      · dsimp [eBot]; rw [hut]
  have hRange : range e = range C.edge ∪ range C.curved := by
    rw [← hTopImg, ← hBotImg, ← image_union, show {z : cutCircle | 0 ≤ z.val 1} ∪
      {z : cutCircle | z.val 1 ≤ 0} = univ from eq_univ_of_forall fun z => le_total 0 (z.val 1),
      image_univ]
  have heEmb : IsEmbedding e := (heCont.isClosedEmbedding heInj).isEmbedding
  obtain ⟨F, hFe, hFBall, hFDisk⟩ :=
    PlanarJordan.exists_homeomorph_extending_circle_embedding_image_ball heEmb
  refine ⟨F, ?_, hRange ▸ hFBall, C.carrier_eq_inside.symm ▸ (hRange ▸ hFDisk), ?_, ?_⟩
  · ext p; constructor
    · rintro ⟨z, hz, rfl⟩; rw [hFe ⟨z, hz⟩, ← hRange]; exact mem_range_self _
    · intro hp; rw [← hRange] at hp; obtain ⟨z, rfl⟩ := hp; exact ⟨z.val, z.property, hFe z⟩
  · rw [← hTopImg]; ext p; constructor
    · rintro ⟨z, ⟨hzS, hzY⟩, rfl⟩; exact ⟨⟨z, hzS⟩, hzY, (hFe ⟨z, hzS⟩).symm⟩
    · rintro ⟨z, hzY, rfl⟩; exact ⟨z.val, ⟨z.property, hzY⟩, hFe z⟩
  · rw [← hBotImg]; ext p; constructor
    · rintro ⟨z, ⟨hzS, hzY⟩, rfl⟩; exact ⟨⟨z, hzS⟩, hzY, (hFe ⟨z, hzS⟩).symm⟩
    · rintro ⟨z, hzY, rfl⟩; exact ⟨z.val, ⟨z.property, hzY⟩, hFe z⟩

/-- The curved arc of a `BoundaryCutR2` is a complete connected component of `diskFrontierPreimage`. -/
theorem boundaryCutR2_curved_is_component {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) :
    range C.curved = connectedComponentIn (diskFrontierPreimage N (E.disk C.i).read) (C.curved 0) := by
  let L := diskFrontierPreimage N (E.disk C.i).read
  have h0S : C.curved 0 ∈ cutCircle := by
    rw [C.curved.source]; exact C.edge_on_circle ⟨C.a, le_rfl, C.ordered.le⟩
  have h1S : C.curved 1 ∈ cutCircle := by
    rw [C.curved.target]; exact C.edge_on_circle ⟨C.d, C.ordered.le, le_rfl⟩
  obtain ⟨α, hαEmb, hαR, hα0, hα1, hαIn⟩ :=
    actual_contour_component_arc (E.disk C.i) (E.boundary C.i) (C.curved_level 0) h0S
  have hSub : range C.curved ⊆ range α := by
    rw [hαR]
    exact (isConnected_range C.curved.continuous).2.subset_connectedComponentIn
      (mem_range_self 0)
      (by rintro _ ⟨t, rfl⟩; exact C.curved_level t)
  rw [← hαR]
  apply Subset.antisymm hSub
  intro z hz
  have hαInj := hαEmb.injective
  let eα : unitInterval ≃ₜ range α :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun t => ⟨α t, mem_range_self t⟩)
        ⟨fun a b h => hαInj (congrArg Subtype.val h), fun ⟨_, t, rfl⟩ => ⟨t, rfl⟩⟩)
      (hαEmb.continuous.subtype_mk _)
  let g : unitInterval → unitInterval := fun t => eα.symm ⟨C.curved t, hSub (mem_range_self t)⟩
  have hgCont : Continuous g := eα.symm.continuous.comp (C.curved.continuous.subtype_mk _)
  have hEnd (t : unitInterval) (ht : C.curved t ∈ cutCircle) : g t = 0 ∨ g t = 1 := by
    by_contra! h
    have hIn := hαIn (g t) h.1 h.2
    have hEq : α (g t) = C.curved t := congrArg Subtype.val (eα.apply_symm_apply _)
    rw [hEq] at hIn
    exact (mem_ball_zero_iff.mp hIn).ne (mem_sphere_zero_iff_norm.mp ht)
  have h01 : g 0 ≠ g 1 := fun h => by
    have hEq : C.curved 0 = C.curved 1 := by
      have h1 := congrArg (fun u => (eα u).val) h
      simpa [g, eα] using h1
    rw [C.curved.source, C.curved.target] at hEq
    exact C.ordered.ne (congrArg Subtype.val (C.edge_emb hEq))
  have hHit0 : (0 : unitInterval) ∈ range g := by
    rcases hEnd 0 h0S with h0 | h0
    · exact ⟨0, h0⟩
    · rcases hEnd 1 h1S with h1 | h1
      · exact ⟨1, h1⟩
      · exact (h01 (h0.trans h1.symm)).elim
  have hHit1 : (1 : unitInterval) ∈ range g := by
    rcases hEnd 0 h0S with h0 | h0
    · rcases hEnd 1 h1S with h1 | h1
      · exact (h01 (h0.trans h1.symm)).elim
      · exact ⟨1, h1⟩
    · exact ⟨0, h0⟩
  have hSurj : Surjective g := by
    intro u
    obtain ⟨t₀, ht₀⟩ := hHit0
    obtain ⟨t₁, ht₁⟩ := hHit1
    have hu : u.val ∈ Icc (g t₀).val (g t₁).val := by rw [ht₀, ht₁]; exact u.property
    obtain ⟨t, _, ht⟩ := (isPreconnected_univ.image (fun s => (g s).val)
      (continuous_subtype_val.comp hgCont).continuousOn).Icc_subset
      ⟨t₀, mem_univ _, rfl⟩ ⟨t₁, mem_univ _, rfl⟩ hu
    exact ⟨t, Subtype.ext ht⟩
  obtain ⟨u, rfl⟩ := hz
  obtain ⟨t, ht⟩ := hSurj u
  refine ⟨t, ?_⟩
  have hEq : α (g t) = C.curved t := congrArg Subtype.val (eα.apply_symm_apply _)
  rw [ht] at hEq; exact hEq.symm

end Poincare4D.H1.Handle.I3W
