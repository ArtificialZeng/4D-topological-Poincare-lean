import I3VDetector

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3DiskSource I3AttachingCircle

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev diskIso : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr

private theorem homotopy_subtype {Z : Type} [TopologicalSpace Z] {A : Set Z} {p q : A}
    {l r : Path p q}
    (H : (l.map continuous_subtype_val).Homotopy (r.map continuous_subtype_val))
    (hH : ∀ z, H z ∈ A) : l.Homotopic r :=
  ⟨{ toFun := fun z => ⟨H z, hH z⟩
     continuous_toFun := H.continuous.subtype_mk _
     map_zero_left := fun t => Subtype.ext (H.map_zero_left t)
     map_one_left := fun t => Subtype.ext (H.map_one_left t)
     prop' := fun u t ht => Subtype.ext (H.prop' u t ht) }⟩

/-- Case B lower bound: if `Y = Y₁ ⊔ X₂` with `X₁ ⊆ Y₁ ⊆ (interior X₂)ᶜ`, any linked
state on `Y` has complexity at least 2 (some disk must cross both `frontier Y₁` and `frontier X₂`). -/
theorem split_caseB_two_contours {B X₁ X₂ Y Y₁ : Set (W U)} {L : NeatFrontier U Y} {n : ℕ}
    (hY : Y = Y₁ ∪ X₂) (hY₁ : IsClosed Y₁) (hX₂ : IsClosed X₂) (hDisj : Disjoint Y₁ X₂)
    (hX₁Y₁ : X₁ ⊆ Y₁) (hY₁Sub : Y₁ ⊆ (interior X₂)ᶜ)
    {T : Type} [TopologicalSpace T] (D : OutsideComponentDetector X₁ X₂ .bottom T)
    (S' : ExchangeState B n L) (hLink' : ExchangeGeometry.MarkedReads S'.geometry) :
    2 ≤ S'.complexity := by
  classical
  let E := S'.geometry
  let Wc : Set (W U) := (interior X₂)ᶜ
  let θ₁ : C(Y₁, T) := D.map.comp (inc Y₁ Wc hY₁Sub)
  obtain ⟨F, hFY₁, hFX₂⟩ := closed_union_map hY₁ hX₂ θ₁ (ContinuousMap.const X₂ D.value)
    (fun z h1 h2 => (disjoint_left.mp hDisj h1 h2).elim)
  let θY : C(Y, T) :=
    ⟨fun y => F ⟨y.val, hY ▸ y.property⟩,
      F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hθY₁ (y : Y) (hy : y.val ∈ Y₁) : θY y = D.map ⟨y.val, hY₁Sub hy⟩ := hFY₁ ⟨y.val, hy⟩
  have hθX₂ (y : Y) (hy : y.val ∈ X₂) : θY y = D.value := hFX₂ ⟨y.val, hy⟩
  have hSideY (y : Y) (hs : y.val ∈ sideSet U .bottom) : θY y = D.value := by
    have hyU : y.val ∈ Y₁ ∪ X₂ := hY ▸ y.property
    rcases hyU with h1 | h2
    · exact (hθY₁ y h1).trans (D.side_const ⟨y.val, hY₁Sub h1⟩ hs)
    · exact hθX₂ y h2
  have hCompInY₁ : ∀ (k : Fin E.presentation.count) (C : DiskMarkComparison E.presentation k (E.disk k).read),
      ((E.presentation.mark k).path 0).val ∈ Y₁ →
      (∀ t, ((E.presentation.mark k).path t).val ∈ Y₁) ∧
      (∀ t, C.left t ∈ Y₁) ∧ (∀ t, C.right t ∈ Y₁) ∧ (∀ z, C.compare z ∈ Y₁) := by
    intro k C h0
    let M := E.presentation.mark k
    have hPathY₁ : ∀ t, (M.path t).val ∈ Y₁ := by
      have hSub := connected_in_disjoint_closed hY₁ hX₂ hDisj
        ((isConnected_range (continuous_subtype_val.comp M.path.continuous)).2)
        (by rintro _ ⟨t, rfl⟩; exact hY ▸ (M.path t).property)
        (mem_range_self 0) h0
      exact fun t => hSub (mem_range_self t)
    have hLeftY₁ : ∀ t, C.left t ∈ Y₁ := by
      have h1 : C.left 1 ∈ Y₁ := by
        rw [C.left.target]
        have he : M.left.val = (M.path 0).val := (congrArg Subtype.val M.path.source).symm
        exact he.symm ▸ h0
      have hSub := connected_in_disjoint_closed hY₁ hX₂ hDisj
        (isConnected_range C.left.continuous).2
        (by rintro _ ⟨t, rfl⟩; exact hY ▸ (C.left_mem t).1)
        (mem_range_self 1) h1
      exact fun t => hSub (mem_range_self t)
    have hRightY₁ : ∀ t, C.right t ∈ Y₁ := by
      have h0r : C.right 0 ∈ Y₁ := by
        rw [C.right.source]
        have he : M.right.val = (M.path 1).val := (congrArg Subtype.val M.path.target).symm
        exact he.symm ▸ hPathY₁ 1
      have hSub := connected_in_disjoint_closed hY₁ hX₂ hDisj
        (isConnected_range C.right.continuous).2
        (by rintro _ ⟨t, rfl⟩; exact hY ▸ (C.right_mem t).1)
        (mem_range_self 0) h0r
      exact fun t => hSub (mem_range_self t)
    have hCompHit : C.compare (0, 0) ∈ Y₁ := by
      have h00 : C.compare (0, 0) = ((C.left.trans (E.presentation.ambientMark k)).trans C.right) 0 :=
        C.compare.map_zero_left 0
      rw [h00, Path.source]
      exact C.left.source ▸ hLeftY₁ 0
    have hCompY₁ : ∀ z, C.compare z ∈ Y₁ := by
      have hSub := connected_in_disjoint_closed hY₁ hX₂ hDisj
        (isConnected_range C.compare.continuous).2
        (by rintro _ ⟨z, rfl⟩; exact hY ▸ C.compare_mem z)
        (mem_range_self (0, 0)) hCompHit
      exact fun z => hSub (mem_range_self z)
    exact ⟨hPathY₁, hLeftY₁, hRightY₁, hCompY₁⟩
  have hExists : ∃ k : Fin E.presentation.count,
      (E.presentation.mark k).side = .bottom ∧
      ((E.presentation.mark k).path 0).val ∈ Y₁ ∧
      ∃ z₂ ∈ cutDisk, (E.disk k).read z₂ ∈ interior X₂ := by
    by_contra! hAll
    have hMarks : ∀ k (hk : (E.presentation.mark k).side = .bottom),
        (((E.presentation.mark k).path.map θY.continuous).cast
          (hSideY _ (hk ▸ (E.presentation.mark k).left.property.2)).symm
          (hSideY _ (hk ▸ (E.presentation.mark k).right.property.2)).symm).Homotopic
          (Path.refl D.value) := by
      intro k hk
      let M := E.presentation.mark k
      by_cases h0 : (M.path 0).val ∈ Y₁
      · have hDiskSub : ∀ z ∈ cutDisk, (E.disk k).read z ∈ Wc := hAll k hk h0
        obtain ⟨C⟩ := hLink' k
        obtain ⟨hPathY₁, hLeftY₁, hRightY₁, hCompY₁⟩ := hCompInY₁ k C h0
        let f := (E.disk k).read
        let Fdisk (z : ClosedDisk) := f (diskIso z.val)
        have hFc : Continuous Fdisk := continuousOn_iff_continuous_domRestrict.mp
          ((E.disk k).smooth.continuousOn.comp diskIso.continuous.continuousOn (DGP.diskMap diskIso))
        have hTip (t : unitInterval) (ht : t = 0 ∨ t = 1) :
            upperSemicircle t = lowerSemicircle t :=
          (diskQuotient_eq_iff (1, t) (0, t)).mpr ⟨rfl, Or.inr (by simpa using ht)⟩
        let u : Path C.p C.q :=
          ⟨⟨fun t => Fdisk (upperSemicircle t), hFc.comp upperSemicircle.continuous⟩,
            (congrArg Fdisk (hTip 0 (Or.inl rfl))).trans ((C.read_lower 0).symm.trans C.lower.source),
            (congrArg Fdisk (hTip 1 (Or.inr rfl))).trans ((C.read_lower 1).symm.trans C.lower.target)⟩
        let Hdisk : C.lower.Homotopy u :=
          { toFun := Fdisk ∘ diskQuotient
            continuous_toFun := hFc.comp diskQuotient.continuous
            map_zero_left := fun t => (C.read_lower t).symm
            map_one_left := fun _ => rfl
            prop' := by
              intro v t ht
              have he := (diskQuotient_eq_iff (v, t) (0, t)).mpr ⟨rfl, Or.inr (by simpa using ht)⟩
              exact (congrArg Fdisk he).trans (C.read_lower t).symm }
        let Tsq := C.compare.trans Hdisk
        have hTsq : ∀ z, Tsq z ∈ Wc :=
          I3Collar.trans_mem _ _ (fun z => hY₁Sub (hCompY₁ z))
            (fun z => hDiskSub _ (DGP.diskMap diskIso (diskQuotient z).property))
        let pW : Wc := ⟨C.p, hY₁Sub (C.left.source ▸ hLeftY₁ 0)⟩
        let qW : Wc := ⟨C.q, hY₁Sub (C.right.target ▸ hRightY₁ 1)⟩
        let lW : Wc := ⟨M.left.val, hY₁Sub (C.left.target ▸ hLeftY₁ 1)⟩
        let rW : Wc := ⟨M.right.val, hY₁Sub (C.right.source ▸ hRightY₁ 0)⟩
        let ls : Path pW lW :=
          ⟨⟨fun t => ⟨C.left t, hY₁Sub (hLeftY₁ t)⟩, C.left.continuous.subtype_mk _⟩,
            Subtype.ext C.left.source, Subtype.ext C.left.target⟩
        let ms : Path lW rW :=
          ⟨⟨fun t => ⟨(M.path t).val, hY₁Sub (hPathY₁ t)⟩,
              (continuous_subtype_val.comp M.path.continuous).subtype_mk _⟩,
            Subtype.ext (congrArg (Subtype.val : Y → W U) M.path.source),
            Subtype.ext (congrArg (Subtype.val : Y → W U) M.path.target)⟩
        let rs : Path rW qW :=
          ⟨⟨fun t => ⟨C.right t, hY₁Sub (hRightY₁ t)⟩, C.right.continuous.subtype_mk _⟩,
            Subtype.ext C.right.source, Subtype.ext C.right.target⟩
        let us : Path pW qW :=
          ⟨⟨fun t => ⟨u t, hDiskSub _ (DGP.diskMap diskIso (upperSemicircle t).property)⟩,
              u.continuous.subtype_mk _⟩,
            Subtype.ext u.source, Subtype.ext u.target⟩
        have hStart : (((ls.trans ms).trans rs).map continuous_subtype_val) =
            ((C.left.trans (E.presentation.ambientMark k)).trans C.right) := by
          apply Path.ext
          simp only [Path.map_trans]
          rfl
        have hEnd : us.map continuous_subtype_val = u := Path.ext rfl
        have hHomW : ((ls.trans ms).trans rs).Homotopic us :=
          homotopy_subtype (Tsq.cast hStart.symm hEnd.symm) hTsq
        have hpV : D.map pW = D.value := D.side_const pW
          (by change C.p ∈ sideSet U .bottom; rw [← C.left.source, ← hk]; exact (C.left_mem 0).2)
        have hqV : D.map qW = D.value := D.side_const qW
          (by change C.q ∈ sideSet U .bottom; rw [← C.right.target, ← hk]; exact (C.right_mem 1).2)
        have hlV : D.map lW = D.value := D.side_const lW (hk ▸ M.left.property.2)
        have hrV : D.map rW = D.value := D.side_const rW (hk ▸ M.right.property.2)
        obtain ⟨H⟩ := hHomW
        have hMapH : (((ls.trans ms).trans rs).map D.map.continuous |>.cast hpV.symm hqV.symm).Homotopic
            ((us.map D.map.continuous).cast hpV.symm hqV.symm) :=
          ⟨(H.map D.map).pathCast hpV.symm hqV.symm⟩
        let γ_mark : Path D.value D.value :=
          ((M.path.map θY.continuous).cast (hSideY _ (hk ▸ M.left.property.2)).symm
            (hSideY _ (hk ▸ M.right.property.2)).symm)
        have hUeq : (us.map D.map.continuous).cast hpV.symm hqV.symm = Path.refl D.value := by
          apply Path.ext
          funext t
          apply D.side_const
          change (E.disk k).read (Complex.orthonormalBasisOneI.repr (upperSemicircle t).val) ∈ sideSet U .bottom
          rw [(E.boundary k).upper_exact t, ← hk]
          exact (E.boundary k).upper_side (longitude t).property
        have hLeq : (ls.map D.map.continuous).cast hpV.symm hlV.symm = Path.refl D.value := by
          apply Path.ext; funext t; exact D.side_const _ (hk ▸ (C.left_mem t).2)
        have hReq : (rs.map D.map.continuous).cast hrV.symm hqV.symm = Path.refl D.value := by
          apply Path.ext; funext t; exact D.side_const _ (hk ▸ (C.right_mem t).2)
        have hMeq : (ms.map D.map.continuous).cast hlV.symm hrV.symm = γ_mark := by
          apply Path.ext
          funext t
          exact (hθY₁ (M.path t) (hPathY₁ t)).symm
        have hLHS : (((ls.trans ms).trans rs).map D.map.continuous).cast hpV.symm hqV.symm =
            (((ls.map D.map.continuous).cast hpV.symm hlV.symm).trans
              ((ms.map D.map.continuous).cast hlV.symm hrV.symm)).trans
              ((rs.map D.map.continuous).cast hrV.symm hqV.symm) := by
          apply Path.ext
          funext t
          simp [Path.trans_apply]
        rw [hLHS, hLeq, hMeq, hReq, hUeq] at hMapH
        exact (Path.Homotopic.trans_refl γ_mark).symm.trans
          (((Path.Homotopic.refl_trans γ_mark).symm.hcomp (Path.Homotopic.refl _)).trans hMapH)
      · have h02 : (M.path 0).val ∈ X₂ :=
          (show (M.path 0).val ∈ Y₁ ∪ X₂ from hY ▸ (M.path 0).property).resolve_left h0
        have hPathX₂ : ∀ t, (M.path t).val ∈ X₂ := by
          have hSub := connected_in_disjoint_closed hX₂ hY₁ hDisj.symm
            (isConnected_range (continuous_subtype_val.comp M.path.continuous)).2
            (by rintro _ ⟨t, rfl⟩; exact union_comm Y₁ X₂ ▸ hY ▸ (M.path t).property)
            (mem_range_self 0) h02
          exact fun t => hSub (mem_range_self t)
        have hEq : ((M.path.map θY.continuous).cast
            (hSideY _ (hk ▸ M.left.property.2)).symm
            (hSideY _ (hk ▸ M.right.property.2)).symm) = Path.refl D.value := by
          apply Path.ext
          funext t
          exact hθX₂ (M.path t) (hPathX₂ t)
        rw [hEq]
    let j₁ : C(X₁, Y) := inc X₁ Y (hX₁Y₁.trans (hY.symm ▸ subset_union_left))
    let pY : SidePart .bottom Y := intoSide .bottom (hX₁Y₁.trans (hY.symm ▸ subset_union_left)) D.base
    let γY : Path (intoTail .bottom Y pY) (intoTail .bottom Y pY) := D.loop.map j₁.continuous
    have hNull := relativeWord_null_under_map θY D.value hSideY hMarks
      (E.presentation.spans .bottom pY pY γY) rfl
    apply D.essential
    have hp : D.map (inc X₁ Wc D.hSub (intoTail .bottom X₁ D.base)) = D.value :=
      D.side_const _ D.base.property.2
    have hEq1 : ((D.loop.map (inc X₁ Wc D.hSub).continuous).map D.map.continuous).cast
        hp.symm hp.symm =
        (γY.map θY.continuous).cast (hSideY _ pY.property.2).symm (hSideY _ pY.property.2).symm := by
      apply Path.ext
      funext t
      exact (hθY₁ (j₁ (D.loop t)) (hX₁Y₁ (D.loop t).property)).symm
    have hEq2 : (Path.refl (D.map (inc X₁ Wc D.hSub (intoTail .bottom X₁ D.base)))).cast
        hp.symm hp.symm = Path.refl D.value := by
      apply Path.ext
      funext t
      exact hp
    obtain ⟨H⟩ := hNull
    exact ⟨((H.cast hEq1.symm hEq2.symm).pathCast hp hp).cast
      (by apply Path.ext; funext t; rfl) (by apply Path.ext; funext t; rfl)⟩
  obtain ⟨k, _, hkY₁, z₂, hz₂, hz₂Int⟩ := hExists
  obtain ⟨C⟩ := hLink' k
  obtain ⟨_, _, _, hCompY₁⟩ := hCompInY₁ k C hkY₁
  let z₁ : Disk 2 := diskIso (lowerSemicircle 0).val
  have hz₁ : z₁ ∈ cutDisk := DGP.diskMap diskIso (lowerSemicircle 0).property
  have hz₁Y₁ : (E.disk k).read z₁ ∈ Y₁ := by
    have hEq : (E.disk k).read z₁ = C.compare (1, 0) :=
      (C.read_lower 0).symm.trans (C.compare.map_one_left 0).symm
    exact hEq ▸ hCompY₁ (1, 0)
  have hFinE : Finite E.Components := S'.finite_contours
  have hFinK : Finite (contourComponents L (E.disk k).read) :=
    Finite.of_injective (fun c => (⟨k, c⟩ : E.Components)) (fun a b h => by cases h; rfl)
  have h2 := two_frontier_components_of_split_hits (L := L) hY hY₁ hX₂ hDisj
    (E.disk k).smooth.continuousOn hz₁ hz₂ hz₁Y₁ (interior_subset hz₂Int) hFinK
  change 2 ≤ Nat.card E.Components
  exact h2.trans (Nat.card_le_card_of_injective (fun c => (⟨k, c⟩ : E.Components))
    (fun a b h => by cases h; rfl))

end Poincare4D.H1.Handle.I3V
