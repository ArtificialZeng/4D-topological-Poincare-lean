import I4UDisk2Lift
import I4UPairedSquareClass
import I4SBandPersistence

/-!
# Frontier-Confined Band Relative `π₁` & Step-2 Preservation (`I4UFrontierRelPi1`)

Fixed-band invariant `FrontierRelPi1InBand s B₂ Y` (replacing `Stage2BandState` to eliminate the
top-of-band `b₁ = b₂` obstruction): `frontier Y ⊆ B₂` and every path in `Y ∩ B₂` staying in
`frontier Y` between points of `sideSet U s` straightens inside `Y ∩ B₂` into `Y ∩ B₂ ∩ sideSet U s`.

Proves UNCONDITIONALLY (standard axioms only):
1. `frontierRelPi1InBand_of_bandRelPi1From`
2. `frontier_loop_has_paired_square_of_frontierRelPi1InBand` &
   `connected_frontier_class_has_paired_square_of_frontierRelPi1InBand`
3. `frontierRelPi1InBand_of_single_interior_two`
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4U
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I4T
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def diskIso {k m : ℕ} (h : k = m) : Disk m ≃ₗᵢ[ℝ] Disk k := by
  subst h; exact LinearIsometryEquiv.refl ℝ (Disk k)

def clampUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  (max 1 ‖v‖)⁻¹ • v

lemma clampUnit_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (clampUnit (E := E)) :=
  ((continuous_const.max continuous_norm).inv₀
    (fun v => ((zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left 1 ‖v‖)).ne')).smul continuous_id

lemma clampUnit_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    clampUnit v ∈ closedBall (0 : E) 1 := by
  have hp : 0 < max 1 ‖v‖ := (zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  rw [mem_closedBall_zero_iff, clampUnit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_eq_div, div_le_iff₀ hp, one_mul]
  exact le_max_right _ _

lemma clampUnit_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ∈ closedBall (0 : E) 1) : clampUnit v = v := by
  simp [clampUnit, max_eq_left (mem_closedBall_zero_iff.mp hv)]

def FrontierRelPi1InBand (s : Side) (B₂ Y : Set (W U)) : Prop :=
  frontier Y ⊆ B₂ ∧
  ∀ (x y : (Y ∩ B₂ ∩ sideSet U s : Set (W U)))
    (γ : Path (⟨x.val, x.property.1⟩ : (Y ∩ B₂ : Set (W U))) ⟨y.val, y.property.1⟩),
    (∀ t, (γ t).val ∈ frontier Y) →
    ∃ δ : Path x y,
      Path.Homotopic γ (δ.map (⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩ :
        C((Y ∩ B₂ ∩ sideSet U s : Set (W U)), (Y ∩ B₂ : Set (W U)))).continuous)

theorem frontierRelPi1InBand_of_bandRelPi1From {s : Side} {B₁ B₂ Y : Set (W U)}
    (hF : frontier Y ⊆ B₁) (hBand : BandRelPi1From s B₁ B₂ Y) :
    FrontierRelPi1InBand s B₂ Y := by
  refine ⟨hF.trans hBand.1, fun x y γ hγF => ?_⟩
  have hx1 : x.val ∈ B₁ := hF (by have h := hγF 0; rwa [congrArg Subtype.val γ.source] at h)
  have hy1 : y.val ∈ B₁ := hF (by have h := hγF 1; rwa [congrArg Subtype.val γ.target] at h)
  let x1 : (Y ∩ B₁ ∩ sideSet U s : Set (W U)) := ⟨x.val, ⟨x.property.1.1, hx1⟩, x.property.2⟩
  let y1 : (Y ∩ B₁ ∩ sideSet U s : Set (W U)) := ⟨y.val, ⟨y.property.1.1, hy1⟩, y.property.2⟩
  let γ1 : Path (⟨x1.val, x1.property.1⟩ : (Y ∩ B₁ : Set (W U))) ⟨y1.val, y1.property.1⟩ :=
    ⟨⟨fun t => ⟨(γ t).val, (γ t).property.1, hF (hγF t)⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun w : (Y ∩ B₂ : Set (W U)) => w.val) γ.source),
      Subtype.ext (congrArg (fun w : (Y ∩ B₂ : Set (W U)) => w.val) γ.target)⟩
  obtain ⟨_, δ, hδ⟩ := hBand.2 x1 y1 γ1
  have hγ_eq : γ1.map (⟨fun z => ⟨z.val, z.property.1, hBand.1 z.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩ : C((Y ∩ B₁ : Set (W U)), (Y ∩ B₂ : Set (W U)))).continuous = γ :=
    Path.ext (funext fun _ => Subtype.ext rfl)
  rw [hγ_eq] at hδ; exact ⟨δ, hδ⟩

theorem frontier_loop_has_paired_square_of_frontierRelPi1InBand {s : Side} {X B₂ : Set (W U)}
    (hX : IsClosed X) (hF : FrontierRelPi1InBand s B₂ X) (x₀ : frontierSide s X)
    (γ : Path (⟨x₀.val, x₀.property.1⟩ : frontier X) ⟨x₀.val, x₀.property.1⟩) :
    ∃ H : C(unitInterval × unitInterval, X),
      (∀ z, (H z).val ∈ B₂) ∧ (∀ t, (H (0, t)).val = (γ t).val) ∧
      (∀ t, (H (1, t)).val ∈ sideSet U s) ∧
      (∀ t, (H (t, 0)).val = x₀.val) ∧ (∀ t, (H (t, 1)).val = x₀.val) := by
  let xB : (X ∩ B₂ ∩ sideSet U s : Set (W U)) :=
    ⟨x₀.val, ⟨hX.frontier_subset x₀.property.1, hF.1 x₀.property.1⟩, x₀.property.2⟩
  let γB : Path (⟨xB.val, xB.property.1⟩ : (X ∩ B₂ : Set (W U))) ⟨xB.val, xB.property.1⟩ :=
    ⟨⟨fun t => ⟨(γ t).val, hX.frontier_subset (γ t).property, hF.1 (γ t).property⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun w : frontier X => w.val) γ.source),
      Subtype.ext (congrArg (fun w : frontier X => w.val) γ.target)⟩
  obtain ⟨δ, ⟨H⟩⟩ := hF.2 xB xB γB (fun t => (γ t).property)
  refine ⟨⟨fun q => ⟨(H q).val, (H q).property.1⟩, (continuous_subtype_val.comp H.continuous).subtype_mk _⟩,
    fun q => (H q).property.2,
    fun t => by change (H (0, t)).val = (γ t).val; rw [H.apply_zero t]; rfl,
    fun t => by change (H (1, t)).val ∈ sideSet U s; rw [H.apply_one t]; exact (δ t).property.2,
    fun t => by change (H (t, 0)).val = x₀.val; rw [H.eq_fst t (Or.inl rfl)]; exact congrArg (fun w : frontier X => w.val) γ.source,
    fun t => by change (H (t, 1)).val = x₀.val; rw [H.eq_fst t (Or.inr rfl)]; exact congrArg (fun w : frontier X => w.val) γ.target⟩

theorem connected_frontier_class_has_paired_square_of_frontierRelPi1InBand
    (R : OriginalRealization U) (n : ℕ) {X B₂ : Set (W U)} (N : NeatFrontier U X)
    (hK : IsCompact (compactCompl X)) (hAF : I4ArchFree (minusSide n) X)
    (hConn : Subsingleton (ConnectedComponents (frontier X)))
    (hF : FrontierRelPi1InBand (minusSide n) B₂ X) (x₀ : frontierSide (minusSide n) X)
    (g : integralRelativeHomology 2 (minusBoundary n X)) :
    ∃ (γ : Path (⟨x₀.val, x₀.property.1⟩ : frontier X) ⟨x₀.val, x₀.property.1⟩)
      (H : C(unitInterval × unitInterval, X)) (f : C(UnitDisk, X))
      (hf : MapsTo f unitDiskBoundary (minusBoundary n X)) (c : integralRelativeHomology 2 unitDiskBoundary),
      (∀ z, (H z).val ∈ B₂) ∧ (∀ t, (H (0, t)).val = (γ t).val) ∧ (∀ t, (H (1, t)).val ∈ sideSet U (minusSide n)) ∧
      (∀ t, (H (t, 0)).val = x₀.val) ∧ (∀ t, (H (t, 1)).val = x₀.val) ∧
      (∀ z, (f z).val ∈ B₂) ∧ integralRelativeHomologyMap 2 f hf c = g := by
  obtain ⟨γ, hγMB, hγX⟩ := connected_frontier_class_has_frontier_loop R n N hK hAF hConn x₀ g
  obtain ⟨H, hHB, hH0, hH1, hHt0, hHt1⟩ := frontier_loop_has_paired_square_of_frontierRelPi1InBand (neat_isClosed N) hF x₀ γ
  obtain ⟨f, hf, c, hfB, hfg⟩ := band_disk_of_paired_square R n N hK x₀ g γ hγMB hγX H hHB hH0 hH1 hHt0 hHt1
  exact ⟨γ, H, f, hf, c, hHB, hH0, hH1, hHt0, hHt1, hfB, hfg⟩

/-- Step 2 preservation: ANY single `.interior` `k = 2` subtraction with
`closure O ⊆ B₂ ∩ interiorStratum U` preserves `FrontierRelPi1InBand s B₂`. -/
theorem frontierRelPi1InBand_of_single_interior_two {s : Side} {X B₂ : Set (W U)}
    (N : NeatFrontier U X) (hB₂ : IsOpen B₂) (hF : FrontierRelPi1InBand s B₂ X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior) (hk : (S 0).k = 2)
    {O : Set (W U)} (hO_cl : closure O ⊆ B₂) (hO_int : closure O ⊆ interiorStratum U)
    (Res : HandleResultR2 X N .subtract S O) :
    FrontierRelPi1InBand s B₂ Res.tail := by
  let Y := Res.tail
  let T := trace .subtract X Y
  have hT_sub : T ⊆ B₂ := trace_subset_of_closure_subset N hF.1 hO_cl Res
  have hfrY_sub : frontier Y ⊆ B₂ := fun w hw => hT_sub ⟨Res.nested (Res.closed.frontier_subset hw), hw.2⟩
  refine ⟨hfrY_sub, fun x y γ hγF => ?_⟩
  have hSide := (single_interior_side_eq (subset_closure.trans hO_int) Res s).1
  have hx_frX : x.val ∈ frontier X :=
    (frontier_eq_off_support Res fun h => (sideSet_disjoint_interiorStratum s).le_bot ⟨x.property.2, hO_int h⟩).mp
      (by have h := hγF 0; rwa [congrArg Subtype.val γ.source] at h)
  have hy_frX : y.val ∈ frontier X :=
    (frontier_eq_off_support Res fun h => (sideSet_disjoint_interiorStratum s).le_bot ⟨y.property.2, hO_int h⟩).mp
      (by have h := hγF 1; rwa [congrArg Subtype.val γ.target] at h)
  have huD : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
    ext z; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  obtain ⟨hcore_sub, Hcore, hcore0, hcoreT, hcore1, hcorefix, _, _⟩ := Res.retract_core
  rw [huD] at hcore_sub hcore1 hcorefix
  let XB := (X ∩ B₂ : Set (W U))
  let FX : Set XB := {z | z.val ∈ frontier X}
  have hdom : coreDom (S 0).placement (S 0).k = closedBall (0 : Disk (S 0).k) 1 := by rw [hp]; rfl
  have harc : attachArc (S 0).placement (S 0).k = sphere (0 : Disk (S 0).k) 1 := by rw [hp]; rfl
  let e2 : Disk 2 ≃ₗᵢ[ℝ] Disk (S 0).k := diskIso hk
  let fD : Disk 2 → XB := fun v =>
    ⟨(S 0).core (e2 (clampUnit v)),
      (hcore_sub (Or.inr ⟨_, hdom.symm ▸ (by simpa [e2.norm_map] using clampUnit_mem v), rfl⟩)).1,
      hT_sub (hcore_sub (Or.inr ⟨_, hdom.symm ▸ (by simpa [e2.norm_map] using clampUnit_mem v), rfl⟩))⟩
  let Kcore : Set XB := FX ∪ fD '' closedBall 0 1
  let incFX : C(FX, Kcore) := ⟨fun z => ⟨z.val, Or.inl z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let xFX : FX := ⟨⟨x.val, Res.nested x.property.1.1, x.property.1.2⟩, hx_frX⟩
  let yFX : FX := ⟨⟨y.val, Res.nested y.property.1.1, y.property.1.2⟩, hy_frX⟩
  have hγT (t : unitInterval) : (γ t).val ∈ T := ⟨Res.nested (Res.closed.frontier_subset (hγF t)), (hγF t).2⟩
  have h1K (t : unitInterval) : (⟨Hcore (1, ⟨(γ t).val, hγT t⟩), (hcoreT 1 _).1, hT_sub (hcoreT 1 _)⟩ : XB) ∈ Kcore := by
    rcases hcore1 ⟨(γ t).val, hγT t⟩ with hfr | ⟨v, hv, hfv⟩
    · exact Or.inl hfr
    · have hv' : v ∈ closedBall (0 : Disk (S 0).k) 1 := hdom ▸ hv
      have hvb : e2.symm v ∈ closedBall (0 : Disk 2) 1 := by
        simpa [mem_closedBall_zero_iff, e2.symm.norm_map] using hv'
      refine Or.inr ⟨e2.symm v, hvb, Subtype.ext ?_⟩
      change (S 0).core (e2 (clampUnit (e2.symm v))) = _
      rw [clampUnit_eq hvb, e2.apply_symm_apply]; exact hfv
  let γ1 : Path (incFX xFX) (incFX yFX) :=
    ⟨⟨fun t => ⟨⟨Hcore (1, ⟨(γ t).val, hγT t⟩), (hcoreT 1 _).1, hT_sub (hcoreT 1 _)⟩, h1K t⟩,
      ((Hcore.continuous.comp (continuous_const.prodMk
        ((continuous_subtype_val.comp γ.continuous).subtype_mk hγT))).subtype_mk _).subtype_mk _⟩,
      Subtype.ext (Subtype.ext (by
        have hs : (γ 0).val = x.val := congrArg Subtype.val γ.source
        exact (hcorefix 1 ⟨(γ 0).val, hγT 0⟩ (Or.inl (hs.symm ▸ hx_frX))).trans hs)),
      Subtype.ext (Subtype.ext (by
        have ht : (γ 1).val = y.val := congrArg Subtype.val γ.target
        exact (hcorefix 1 ⟨(γ 1).val, hγT 1⟩ (Or.inl (ht.symm ▸ hy_frX))).trans ht))⟩
  obtain ⟨γ2, hγ2⟩ := disk2_attachment_lifts_paths (isClosed_frontier.preimage continuous_subtype_val) fD
    (((S 0).smooth.continuous.comp (e2.continuous.comp clampUnit_cont)).subtype_mk _)
    (fun u hu v hv huv => e2.injective ((hdom ▸ (S 0).injOn)
      (by simpa [mem_closedBall_zero_iff, e2.norm_map] using hu) (by simpa [mem_closedBall_zero_iff, e2.norm_map] using hv)
      (by simpa only [fD, Subtype.ext_iff, clampUnit_eq hu, clampUnit_eq hv] using huv)))
    (by rintro _ ⟨v, hv, rfl⟩; change (S 0).core (e2 (clampUnit v)) ∈ frontier X; rw [clampUnit_eq (sphere_subset_closedBall hv)]
        exact (S 0).attaching ⟨e2 v, harc.symm ▸ (by simpa [mem_sphere_zero_iff_norm, e2.norm_map] using hv), rfl⟩)
    (by rintro _ ⟨v, hv, rfl⟩ hfr; change (S 0).core (e2 (clampUnit v)) ∈ frontier X at hfr
        rw [clampUnit_eq (ball_subset_closedBall hv)] at hfr
        have hv_in : e2 v ∈ coreDom (S 0).placement (S 0).k \ attachArc (S 0).placement (S 0).k := by
          rw [hdom, harc]; exact ⟨by simpa [mem_closedBall_zero_iff, e2.norm_map] using ball_subset_closedBall hv,
            fun hs => (mem_ball_zero_iff.mp hv).ne (by simpa [mem_sphere_zero_iff_norm, e2.norm_map] using hs)⟩
        exact hfr.2 ((S 0).side ⟨e2 v, hv_in, rfl⟩)) xFX yFX γ1
  let xX : (X ∩ B₂ ∩ sideSet U s : Set (W U)) := ⟨x.val, ⟨Res.nested x.property.1.1, x.property.1.2⟩, x.property.2⟩
  let yX : (X ∩ B₂ ∩ sideSet U s : Set (W U)) := ⟨y.val, ⟨Res.nested y.property.1.1, y.property.1.2⟩, y.property.2⟩
  let γX : Path (⟨xX.val, xX.property.1⟩ : XB) ⟨yX.val, yX.property.1⟩ :=
    γ.map (continuous_subtype_val.subtype_mk fun z => ⟨Res.nested z.property.1, z.property.2⟩)
  let γ2X : Path (⟨xX.val, xX.property.1⟩ : XB) ⟨yX.val, yX.property.1⟩ := γ2.map continuous_subtype_val
  obtain ⟨δX, hδX⟩ := hF.2 xX yX γ2X (fun t => (γ2 t).property)
  have hγ_γ1 : Path.Homotopic γX (γ1.map continuous_subtype_val) :=
    ⟨{ toFun := fun q => ⟨Hcore (q.1, ⟨(γ q.2).val, hγT q.2⟩), (hcoreT q.1 _).1, hT_sub (hcoreT q.1 _)⟩
       continuous_toFun := (Hcore.continuous.comp (continuous_fst.prodMk
         ((continuous_subtype_val.comp (γ.continuous.comp continuous_snd)).subtype_mk fun q => hγT q.2))).subtype_mk _
       map_zero_left := fun _ => Subtype.ext (hcore0 _), map_one_left := fun _ => Subtype.ext rfl
       prop' := fun a _ ht => Subtype.ext (by
         rcases ht with rfl | rfl
         · exact hcorefix a ⟨(γ 0).val, hγT 0⟩ (Or.inl ((congrArg Subtype.val γ.source).symm ▸ hx_frX))
         · exact hcorefix a ⟨(γ 1).val, hγT 1⟩ (Or.inl ((congrArg Subtype.val γ.target).symm ▸ hy_frX))) }⟩
  have hγ_δX : Path.Homotopic γX (δX.map (⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩ :
      C((X ∩ B₂ ∩ sideSet U s : Set (W U)), XB)).continuous) := by
    have hmap := hγ2.symm.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Kcore, XB))
    have hEq : (γ2.map incFX.continuous).map (continuous_subtype_val (p := Kcore)) = γ2X := Path.ext (funext fun _ => rfl)
    rw [hEq] at hmap; exact (hγ_γ1.trans hmap).trans hδX
  let toY : C((X ∩ B₂ ∩ sideSet U s : Set (W U)), (Y ∩ B₂ ∩ sideSet U s : Set (W U))) :=
    ⟨fun z => ⟨z.val, ⟨(hSide.symm.subset ⟨z.property.1.1, z.property.2⟩).1, z.property.1.2⟩, z.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  let δY : Path x y := δX.map toY.continuous
  refine ⟨δY, ?_⟩
  let C₀ := Res.cocore 0
  have hDomC : cocoreDom (S 0).placement (S 0).k = closedBall (0 : CD (S 0).k) 1 := by rw [hp]; rfl
  let YB : Set B₂ := {w | w.val ∈ Y}
  let c : CD (S 0).k → B₂ := fun z =>
    ⟨C₀.map (clampUnit z), (C₀.in_support.trans (subset_closure.trans hO_cl)) (mem_image_of_mem _ (hDomC.symm ▸ clampUnit_mem z))⟩
  let eY : YB ≃ₜ (Y ∩ B₂ : Set (W U)) :=
    { toFun := fun z => ⟨z.val.val, z.property, z.val.property⟩, invFun := fun z => ⟨⟨z.val, z.property.2⟩, z.property.1⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let : LocallyPathConnectedSpace Y := H1I2.neat_locallyPathConnected Res.neat
  let : LocallyPathConnectedSpace YB := lpc_inter_open hB₂
  have : SimplyConnectedSpace (sphere (0 : CD (S 0).k) 1) := simplyConnectedSpace_cdSphere _ (S 0).one_le (S 0).le_two
  obtain ⟨_, _, reflect⟩ := diskAttachment_reflects (Y := YB)
    (Res.closed.preimage continuous_subtype_val) c ((C₀.continuous.comp clampUnit_cont).subtype_mk _)
    (fun u hu v hv he => (hDomC ▸ C₀.injOn) hu hv (by simpa only [c, Subtype.ext_iff, clampUnit_eq hu, clampUnit_eq hv] using he))
    (by rintro _ ⟨v, hv, rfl⟩; change C₀.map (clampUnit v) ∈ Y; rw [clampUnit_eq (sphere_subset_closedBall hv)]
        exact Res.closed.frontier_subset (C₀.boundary ⟨v, ⟨hv, hDomC.symm ▸ sphere_subset_closedBall hv⟩, rfl⟩))
    (by rintro _ ⟨v, hv, rfl⟩ hy; change C₀.map (clampUnit v) ∈ Y at hy; rw [clampUnit_eq (ball_subset_closedBall hv)] at hy
        have h := C₀.inside ⟨v, ⟨hv, hDomC.symm ▸ ball_subset_closedBall hv⟩, rfl⟩
        exact h.2 (Res.closed.frontier_eq.symm ▸ ⟨hy, h.1.2⟩))
  let K := YB ∪ c '' closedBall 0 1
  obtain ⟨_, Hcoc, _, hStay, hEnd, hFix, _, _⟩ := Res.retract_cocore
  let raw (z : XB) := if hz : z.val ∈ T then Hcoc (1, ⟨z.val, hz⟩) else z.val
  have hfix (z : XB) (hz : z.val ∈ Y) : raw z = z.val := by
    dsimp only [raw]; split_ifs with h
    · exact hFix 1 ⟨z.val, h⟩ (Or.inl (Res.closed.frontier_eq.symm ▸ ⟨hz, h.2⟩))
    · rfl
  have hrawc : Continuous raw := by
    refine continuousOn_univ.mp ((eq_univ_of_forall fun z : XB =>
      if hy : z.val ∈ Y then Or.inr hy else Or.inl ⟨z.property.1, fun h => hy (interior_subset h)⟩ :
      {z : XB | z.val ∈ T} ∪ {z : XB | z.val ∈ Y} = univ) ▸
      ContinuousOn.union_of_isClosed ?_ (continuous_subtype_val.continuousOn.congr hfix)
        (((neat_isClosed N).sdiff isOpen_interior).preimage continuous_subtype_val) (Res.closed.preimage continuous_subtype_val))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Hcoc.continuous.comp (continuous_const.prodMk ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).congr
      fun w => by change Hcoc (1, ⟨w.val.val, w.property⟩) = raw w.val; dsimp only [raw]; rw [dite_eq_left (show w.val.val ∈ T from w.property)]
  have hrawB (z : XB) : raw z ∈ B₂ := by
    dsimp only [raw]; split_ifs with h; exact hT_sub (hStay 1 ⟨z.val, h⟩); exact z.property.2
  have hrawK (z : XB) : (⟨raw z, hrawB z⟩ : B₂) ∈ K := by
    dsimp only [raw]; split_ifs with h
    · rcases hEnd ⟨z.val, h⟩ with he | he
      · exact Or.inl (Res.closed.frontier_subset he)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp he; rw [Subsingleton.elim i 0] at hi; obtain ⟨v, hv, hv'⟩ := hi
        exact Or.inr ⟨v, hDomC ▸ hv, Subtype.ext (by change C₀.map (clampUnit v) = _; rw [clampUnit_eq (hDomC ▸ hv), hv'])⟩
    · exact Or.inl (by change z.val ∈ Y; by_contra hn; exact h ⟨z.property.1, fun hi => hn (interior_subset hi)⟩)
  let r : C(XB, K) := ⟨fun z => ⟨⟨raw z, hrawB z⟩, hrawK z⟩, (hrawc.subtype_mk _).subtype_mk _⟩
  let p := γ.map eY.symm.continuous
  let q := (δY.map (⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩ :
      C((Y ∩ B₂ ∩ sideSet U s : Set (W U)), (Y ∩ B₂ : Set (W U)))).continuous).map eY.symm.continuous
  obtain ⟨H⟩ := hγ_δX
  have hKhom : (p.map (subMap (subset_union_left : YB ⊆ K)).continuous).Homotopic
      (q.map (subMap (subset_union_left : YB ⊆ K)).continuous) :=
    ⟨{ toFun := fun z => r (H z), continuous_toFun := r.continuous.comp H.continuous
       map_zero_left := fun t => Subtype.ext (Subtype.ext (by change raw (H (0, t)) = (γ t).val; rw [H.apply_zero]; exact hfix _ (γ t).property.1))
       map_one_left := fun t => Subtype.ext (Subtype.ext (by change raw (H (1, t)) = (δX t).val; rw [H.apply_one]; exact hfix _ (toY (δX t)).property.1.1))
       prop' := fun a t ht => Subtype.ext (Subtype.ext (by change raw (H (a, t)) = (γ t).val; rw [H.eq_fst a ht]; exact hfix _ (γ t).property.1)) }⟩
  exact (reflect _ _ p q hKhom).map ⟨eY, eY.continuous⟩

end Poincare4D.H1.Handle.I4U
