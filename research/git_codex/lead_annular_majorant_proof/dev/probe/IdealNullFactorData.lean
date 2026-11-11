import IdealAnnularFactors
import IdealAssembly
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Metric Topology
open Poincare4D (LargeFiberValues)
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking (StarLikeChart IsFlatTwoCell restrictPiece)
open Poincare4D.StarLikeSubtype (starLikeSubtype_holds)

theorem disk_null_star {P θ} (M : AlphaCoreModel P θ) (hA : AdmissibleDesign P θ) :
    (∀ δ : ℝ, 0 < δ → (LargeFiberValues M.α₂ δ).Finite) ∧
    (∀ y, (M.α₂ ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (M.α₂ ⁻¹' {y}))) := by
  obtain ⟨hP,hne,ρ,ε,κ,W,hρ,hF,hsep⟩ := hA
  let π := M.π
  let α₂ := M.α₂
  have hπ : IsStepOneMap P π := M.stepOne
  have hα₂ : IsDiskQuotient P θ π α₂ := M.disk
  obtain ⟨-,hdisj,hnull⟩ := idealDiskNull_holds P hP hne ρ ε κ W θ hρ hF π hπ
  constructor
  · intro δ hδ
    refine ((hnull δ hδ).biUnion (t := fun i => α₂ '' (Subtype.val ⁻¹' (π '' placedDisk i.2 (θ i.1 i.2))))
      fun i hi => ?_).subset ?_
    · refine Set.Subsingleton.finite ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact (hα₂.2.2 u v).2 (Or.inr ⟨i.1, i.2, hi.1, hu, hv⟩)
    · rintro y ⟨u, v, hu, hv, hd⟩
      have huv : u ≠ v := by
        rintro rfl
        rw [dist_self] at hd
        linarith
      rcases (hα₂.2.2 u v).1 (hu.trans hv.symm) with h | ⟨e, p, hp, hue, hve⟩
      · exact absurd h huv
      · obtain ⟨x, hx, hxu⟩ := hue
        obtain ⟨x', hx', hxv⟩ := hve
        have hd' : δ ≤ dist (π x) (π x') := by
          rw [hxu, hxv]
          exact hd
        exact mem_biUnion (show ((e, p) : List Bool × List Step) ∈ {i : List Bool × List Step | i.2 ∈ P i.1 ∧
            ∃ x ∈ placedDisk i.2 (θ i.1 i.2), ∃ x' ∈ placedDisk i.2 (θ i.1 i.2), δ ≤ dist (π x) (π x')} from
          ⟨hp, x, hx, x', hx', hd'⟩) ⟨u, ⟨x, hx, hxu⟩, hu⟩
  · intro y hnt
    obtain ⟨e, p, hp, hfib⟩ := diskQuotient_fibre hdisj hα₂ hnt
    obtain ⟨u, hu, -⟩ := hnt
    rw [hfib] at hu ⊢
    have hflat : IsFlatTwoCell (π '' placedDisk p (θ e p)) :=
      (idealLemma81_holds P hP hne ρ ε κ W θ hρ hF π hπ e p hp (hsep e p hp)).2
    exact starLikeSubtype_holds.1 (isOpen_image_coreU hP π hπ)
      (image_mono (placedDisk_subset_coreU hne hρ hF hp)) (image_mono coreU_subset_coreK) ⟨u, hu⟩
      hflat.nonempty_starLikeChart

theorem hole_null_star {P θ} (M : AlphaCoreModel P θ)
    (hs : idealStepThreeTarget) (hA : AdmissibleDesign P θ) :
    (∀ δ : ℝ, 0 < δ → (LargeFiberValues M.α₃ δ).Finite) ∧
    (∀ y, (M.α₃ ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (M.α₃ ⁻¹' {y}))) := by
  obtain ⟨hP,hne,ρ,ε,κ,W,hρ,hF,hsep⟩ := hA
  let π := M.π
  let α₂ := M.α₂
  have hπ : IsStepOneMap P π := M.stepOne
  have hα₂ : IsDiskQuotient P θ π α₂ := M.disk
  let α₃ := M.α₃
  have hα₃ : IsHoleQuotient P π α₂ α₃ := M.hole
  obtain ⟨-,hHdisj,hHnull,-,-⟩ := (idealHoles_holds P hP hne ρ ε κ W θ hρ hF π hπ).2.2.2 α₂ hα₂
  have hstar := hs P hP hne ρ ε κ W θ hρ hF hsep π hπ α₂ hα₂
  constructor
  · intro δ hδ
    refine ((hHnull δ hδ).biUnion (t := fun i => α₃ '' holeImage π α₂ i.1 i.2) fun i hi => ?_).subset ?_
    · refine Set.Subsingleton.finite ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact (hα₃.2.2 u v).2 (Or.inr ⟨i.1, i.2, hi.1, hu, hv⟩)
    · rintro y ⟨u, v, hu, hv, hd⟩
      have huv : u ≠ v := by
        rintro rfl
        rw [dist_self] at hd
        linarith
      rcases (hα₃.2.2 u v).1 (hu.trans hv.symm) with h | ⟨e, p, hp, hue, hve⟩
      · exact absurd h huv
      · exact mem_biUnion (show ((e, p) : List Bool × List Step) ∈ {i : List Bool × List Step | i.2 ∈ P i.1 ∧
            ∃ u ∈ holeImage π α₂ i.1 i.2, ∃ u' ∈ holeImage π α₂ i.1 i.2, δ ≤ dist u u'} from
          ⟨hp, u, hue, v, hve, hd⟩) ⟨u, hue, hu⟩
  · intro y hnt
    obtain ⟨e, p, hp, hfib⟩ := holeQuotient_fibre hHdisj hα₃ hnt
    rw [hfib]
    exact hstar e p hp
end Poincare4D.AnnularLayers
