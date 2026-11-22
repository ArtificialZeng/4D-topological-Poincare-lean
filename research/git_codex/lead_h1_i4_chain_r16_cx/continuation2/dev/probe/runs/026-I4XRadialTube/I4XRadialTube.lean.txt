import I4XTubeReduction
import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

section Normal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def OpenNormalBall (E : Type) [NormedAddCommGroup E] := {x : E | ‖x‖ < 1}

def OpenNormalShell (E : Type) [NormedAddCommGroup E] (a : ℝ) :=
  {x : E | a < ‖x‖ ∧ ‖x‖ < 1}

private theorem norm_radialClamp (r : ℝ) (x : E) (hx : 0 < ‖x‖) :
    ‖(max r ‖x‖ / ‖x‖) • x‖ = max r ‖x‖ := by
  have hn : 0 ≤ max r ‖x‖ := hx.le.trans (le_max_right _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn hx.le)]
  exact div_mul_cancel₀ _ hx.ne'

/-- The explicit radial retraction from the open annulus to the retained
half-closed annulus at the radius of the drilled cavity. -/
def radialClamp (a r : ℝ) (ha : 0 ≤ a) (hr : r < 1) :
    C(OpenNormalShell E a, OpenNormalBall E) := by
  let f (x : OpenNormalShell E a) := (max r ‖x.val‖ / ‖x.val‖) • x.val
  have hp (x : OpenNormalShell E a) : 0 < ‖x.val‖ := ha.trans_lt x.property.1
  have hf : Continuous f := by
    dsimp [f]
    have hn : Continuous (fun x : OpenNormalShell E a => ‖x.val‖) :=
      continuous_norm.comp continuous_subtype_val
    exact (((continuous_const.max hn).div hn (fun x => (hp x).ne')).smul continuous_subtype_val)
  have hf_mem (x : OpenNormalShell E a) : f x ∈ OpenNormalBall E := by
    show ‖f x‖ < 1
    rw [show ‖f x‖ = max r ‖x.val‖ from norm_radialClamp r x.val (hp x)]
    exact max_lt_iff.mpr ⟨hr, x.property.2⟩
  exact ⟨fun x => ⟨f x, hf_mem x⟩, hf.subtype_mk hf_mem⟩

theorem radialClamp_norm (a r : ℝ) (ha : 0 ≤ a) (hr : r < 1)
    (x : OpenNormalShell E a) :
    ‖(radialClamp a r ha hr x).val‖ = max r ‖x.val‖ :=
  norm_radialClamp r x.val (ha.trans_lt x.property.1)

theorem radialClamp_fixed (a r : ℝ) (ha : 0 ≤ a) (hr : r < 1)
    (x : OpenNormalShell E a) (hx : r ≤ ‖x.val‖) :
    (radialClamp a r ha hr x : E) = x.val := by
  change (max r ‖x.val‖ / ‖x.val‖) • x.val = _
  rw [max_eq_right hx, div_self (ha.trans_lt x.property.1).ne', one_smul]

/-- A ball and its annular normal overlap supply the two simply connected
normal pieces in the obstruction construction. -/
theorem normalBall_simplyConnected : SimplyConnectedSpace (OpenNormalBall E) := by
  have he : OpenNormalBall E = Metric.ball (0 : E) 1 := by
    ext x
    change ‖x‖ < 1 ↔ _
    simp only [Metric.mem_ball, dist_zero_right]
  rw [he]
  let : ContractibleSpace (Metric.ball (0 : E) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩
  infer_instance

theorem normalShell_simplyConnected (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    [SimplyConnectedSpace (Metric.sphere (0 : E) 1)] :
    SimplyConnectedSpace (OpenNormalShell E a) :=
  simplyConnectedSpace_annulus ha ha'

end Normal

section TubeCover
variable {E L Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Z] [T2Space Z] [TopologicalSpace L] [CompactSpace L]

private def tubeClosedPart {B : Set Z} (e : B ≃ₜ OpenNormalBall E × L) (r : ℝ) : Set Z :=
  Subtype.val '' {b : B | ‖(e b).1.val‖ ≤ r}

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space Z] [CompactSpace L] in
private theorem mem_tubeClosedPart {B : Set Z} (e : B ≃ₜ OpenNormalBall E × L)
    (r : ℝ) (b : B) : b.val ∈ tubeClosedPart e r ↔ ‖(e b).1.val‖ ≤ r := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact Subtype.ext he ▸ hy
  · intro hb
    exact ⟨b, hb, rfl⟩

omit [NormedSpace ℝ E] [T2Space Z] in
private theorem tubeClosedPart_compact {B : Set Z} (e : B ≃ₜ OpenNormalBall E × L)
    {r : ℝ} (hr : r < 1) : IsCompact (tubeClosedPart e r) := by
  let C : Set E := {x | ‖x‖ ≤ r}
  have hC : IsCompact C := by
    have he : C = Metric.closedBall (0 : E) r := by
      ext x
      change ‖x‖ ≤ r ↔ _
      simp only [Metric.mem_closedBall, dist_zero_right]
    rw [he]
    exact isCompact_closedBall _ _
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let f (p : C × L) := (e.symm (⟨p.1.val, p.1.property.trans_lt hr⟩, p.2)).val
  have hf : Continuous f :=
    continuous_subtype_val.comp (e.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk continuous_snd))
  convert isCompact_range hf using 1
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(⟨(e b).1.val, hb⟩, (e b).2), congrArg Subtype.val (e.symm_apply_apply b)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨e.symm (⟨b.1.val, b.1.property.trans_lt hr⟩, b.2),
      by change ‖(e (e.symm _)).1.val‖ ≤ r; rw [e.apply_symm_apply]; exact b.1.property, rfl⟩

/-- The closed smaller tube splits the overlap into a normal shell and the
unchanged longitudinal coordinate. -/
def tubeOverlapChart {B : Set Z} (e : B ≃ₜ OpenNormalBall E × L)
    (a : ℝ) : (↑((tubeClosedPart e a)ᶜ ∩ B)) ≃ₜ OpenNormalShell E a × L where
  toFun x := by
    let b : B := ⟨x.val, x.property.2⟩
    exact (⟨(e b).1.val, lt_of_not_ge fun h =>
      x.property.1 ((mem_tubeClosedPart e a b).mpr h), (e b).1.property⟩, (e b).2)
  invFun p := by
    let b := e.symm (⟨p.1.val, p.1.property.2⟩, p.2)
    refine ⟨b.val, ?_, b.property⟩
    intro hm
    have hle := (mem_tubeClosedPart e a b).mp hm
    change ‖(e (e.symm _)).1.val‖ ≤ a at hle
    rw [e.apply_symm_apply] at hle
    exact (not_le_of_gt p.1.property.1) hle
  left_inv x := by
    apply Subtype.ext
    change (e.symm (e ⟨x.val, x.property.2⟩)).val = x.val
    rw [e.symm_apply_apply]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change (e (e.symm (⟨p.1.val, p.1.property.2⟩, p.2))).1.val = p.1.val
      rw [e.apply_symm_apply]
    · change (e (e.symm (⟨p.1.val, p.1.property.2⟩, p.2))).2 = p.2
      rw [e.apply_symm_apply]
  continuous_toFun := by
    let i : (↑((tubeClosedPart e a)ᶜ ∩ B)) → B := fun x => ⟨x.val, x.property.2⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    have he := e.continuous.comp hi
    exact ((continuous_subtype_val.comp (continuous_fst.comp he)).subtype_mk _).prodMk
      (continuous_snd.comp he)
  continuous_invFun := by
    exact (continuous_subtype_val.comp (e.symm.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd))).subtype_mk _

/-- The explicit annular clamp glues to the identity beyond the drilling
radius and gives the open cover used for path reflection. -/
def radialDrillingCover {X Y : Set Z} (hYX : Y ⊆ X)
    [PreconnectedSpace X] [LocallyPathConnectedSpace X] [PathConnectedSpace L]
    [SimplyConnectedSpace (Metric.sphere (0 : E) 1)]
    {B : Set X} (hB : IsOpen B) (e : B ≃ₜ OpenNormalBall E × L)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hout : ∀ x : X, x ∉ B → x.val ∈ Y)
    (hcut : ∀ b : B, b.val.val ∈ Y ↔ r ≤ ‖(e b).1.val‖) :
    DrillingOpenCover Y X hYX := by
  classical
  let a := r / 2
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have har : a < r := by dsimp [a]; linarith
  let A : Set X := (tubeClosedPart e a)ᶜ
  let T : Set A := Subtype.val ⁻¹' B
  let S : Set A := Subtype.val ⁻¹' (tubeClosedPart e r)ᶜ
  have hA : IsOpen A := (tubeClosedPart_compact e (har.trans hr1)).isClosed.isOpen_compl
  have hcover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hb : x ∈ B
    · exact Or.inr hb
    · apply Or.inl
      rintro ⟨y, _, he⟩
      exact hb (he ▸ y.property)
  let et := tubeOverlapChart e a
  let : SimplyConnectedSpace (OpenNormalBall E) := normalBall_simplyConnected
  let : SimplyConnectedSpace (OpenNormalShell E a) := normalShell_simplyConnected a ha0 (har.trans hr1)
  let : PathConnectedSpace (↑(A ∩ B)) := et.symm.surjective.pathConnectedSpace et.symm.continuous
  let : PathConnectedSpace B := e.symm.surjective.pathConnectedSpace e.symm.continuous
  let z₀ : (↑(A ∩ B)) := Classical.choice inferInstance
  let : PathConnectedSpace A := cover_left_pathConnected A B hA hB hcover z₀.val z₀.property
  have hleft (y : Y) : inc Y X hYX y ∈ A := by
    intro hy
    obtain ⟨b, hb, he⟩ := hy
    have hby : b.val.val ∈ Y := by rw [he]; exact y.property
    exact (not_le_of_gt har) ((hcut b).mp hby |>.trans hb)
  let mapLocal : C((↑(A ∩ B)), X) :=
    ⟨fun x => (e.symm (radialClamp a r ha0 hr1 (et x).1, (et x).2)).val,
      continuous_subtype_val.comp (e.symm.continuous.comp
        ((radialClamp a r ha0 hr1).continuous.comp (continuous_fst.comp et.continuous) |>.prodMk
          (continuous_snd.comp et.continuous)))⟩
  have hfix (x : (↑(A ∩ B))) (hx : r ≤ ‖(et x).1.val‖) : mapLocal x = x.val := by
    have he : (radialClamp a r ha0 hr1 (et x).1, (et x).2) = e ⟨x.val, x.property.2⟩ := by
      apply Prod.ext
      · apply Subtype.ext
        exact radialClamp_fixed a r ha0 hr1 (et x).1 hx
      · rfl
    change (e.symm _).val = _
    rw [he, e.symm_apply_apply]
  let mapX (x : A) : X := if hx : x.val ∈ B then mapLocal ⟨x.val, x.property, hx⟩ else x.val
  have hT : IsOpen T := hB.preimage continuous_subtype_val
  have hS : IsOpen S := (tubeClosedPart_compact e hr1).isClosed.isOpen_compl.preimage continuous_subtype_val
  have hST : T ∪ S = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ B
    · exact Or.inl hx
    · apply Or.inr
      rintro ⟨y, _, he⟩
      exact hx (he ▸ y.property)
  have hgon : ContinuousOn mapX T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : T => (⟨x.val.val, x.val.property, x.property⟩ : (↑(A ∩ B)))) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    convert mapLocal.continuous.comp hc using 1
    funext x
    exact dite_eq_left x.property
  have hgoff : ContinuousOn mapX S := by
    apply continuous_subtype_val.continuousOn.congr
    intro x hx
    by_cases hb : x.val ∈ B
    · have hg : r ≤ ‖(et ⟨x.val, x.property, hb⟩).1.val‖ :=
        (lt_of_not_ge fun hl => hx ((mem_tubeClosedPart e r ⟨x.val, hb⟩).mpr hl)).le
      exact (dite_eq_left hb).trans (hfix _ hg)
    · exact dite_eq_right hb
  have hgcont : Continuous mapX :=
    continuousOn_univ.mp (hST ▸ ((continuousOn_union_iff_of_isOpen hT hS).mpr ⟨hgon, hgoff⟩))
  have hgoes (x : A) : (mapX x).val ∈ Y := by
    by_cases hb : x.val ∈ B
    · dsimp only [mapX]
      rw [dite_eq_left hb]
      let t : (↑(A ∩ B)) := ⟨x.val, x.property, hb⟩
      let b := e.symm (radialClamp a r ha0 hr1 (et t).1, (et t).2)
      apply (hcut b).mpr
      change r ≤ ‖(e (e.symm _)).1.val‖
      rw [e.apply_symm_apply, radialClamp_norm]
      exact le_max_left _ _
    · dsimp only [mapX]
      rw [dite_eq_right hb]
      exact hout x.val hb
  let retreat : C(A,Y) := ⟨fun x => ⟨(mapX x).val, hgoes x⟩,
    (continuous_subtype_val.comp hgcont).subtype_mk _⟩
  refine ⟨A, B, hA, hB, hcover, z₀.val, z₀.property, inferInstance, inferInstance, inferInstance,
    overlap_right_iso_of_product_charts z₀.val z₀.property et e (fun _ => rfl), hleft, retreat, ?_⟩
  intro y
  apply Subtype.ext
  let x : A := ⟨inc Y X hYX y, hleft y⟩
  change (mapX x).val = y.val
  by_cases hx : x.val ∈ B
  · dsimp only [mapX]
    rw [dite_eq_left hx]
    exact congrArg Subtype.val (hfix ⟨x.val, x.property, hx⟩ ((hcut ⟨x.val, hx⟩).mp y.property))
  · dsimp only [mapX]
    rw [dite_eq_right hx]
    rfl

end TubeCover

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The topological normal data of a detected compact regular tube suffice;
the retraction and homotopy reflection are consequences of its coordinates. -/
theorem admissibleObstructedTail_of_radial_tube (R : OriginalRealization U)
    {d m n k : ℕ} {X : Set (W U)} (N : NeatFrontier U X) (ht : TailInput R d m n k X)
    (g : W U → ℝ) (H : InteriorCutFunction X g) (hK : IsCompact {x | g x ≤ 0})
    {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [SimplyConnectedSpace (Metric.sphere (0 : E) 1)]
    [TopologicalSpace L] [CompactSpace L] [PathConnectedSpace L]
    {B : Set X} (hB : IsOpen B) (e : B ≃ₜ OpenNormalBall E × L)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hout : ∀ x : X, x ∉ B → 0 ≤ g x.val)
    (hcut : ∀ b : B, 0 ≤ g b.val.val ↔ r ≤ ‖(e b).1.val‖)
    (map : C(L, X)) (hmap : ∀ a, g (map a).val = 0)
    (a : integralSingularHomology 1 L) (ha : integralSingularHomologyMap 1 map a ≠ 0) :
    AdmissibleObstructedTail R d := by
  let : LocallyPathConnectedSpace X := H1I2.neat_locallyPathConnected N
  let : PathConnectedSpace X := ⟨⟨map (Classical.choice inferInstance)⟩,
    H1I2.neat_all_joined R N (ht.invariants.1 (by decide)) k ht.deep⟩
  let T := radialDrillingCover (X := X) (Y := cutTail X g) inter_subset_left hB e hr0 hr1
    (fun x hx => ⟨x.property, hout x hx⟩) (fun b => ⟨fun hb => (hcut b).mp hb.2,
      fun hb => ⟨b.val.property, (hcut b).mpr hb⟩⟩)
  exact admissibleObstructedTail_of_detected_cut_cover R N ht g H hK T map hmap a ha

end Poincare4D.H1.Handle.I4X
