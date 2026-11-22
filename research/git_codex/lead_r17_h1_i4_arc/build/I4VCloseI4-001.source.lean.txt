import I4VSideCollarHomotopy
import I4VHomotopicArcSite

/-!
# Closing I4: Proof of `I4HomotopicHalfArcLeaf` and Frozen `i4GeometryWR22` (`I4VCloseI4`)

Proves UNCONDITIONALLY (zero open hypotheses, zero recursive defs, standard axioms only):
1. **T2 Gate Root**: `Poincare4D.H1.Handle.I4V.i4HomotopicHalfArcLeaf_holds (R : OriginalRealization U) :
   I4U.I4HomotopicHalfArcLeaf R`.
2. **T3 Gate Root**: `Poincare4D.H1.Handle.I4V.i4GeometryWR22_holds (R : OriginalRealization U) :
   I4C.i4GeometryWR22 R` — closes H1 Improvement 4 completely (I4 open leaves: 1 → 0).
3. Non-vacuity witness on arbitrary anchored homotopy 4-spheres (`exists_anchored_i4_closed`).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4V
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle.I4S Poincare4D.H1.Handle.I4T Poincare4D.H1.Handle.I4U
open Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- **T2 GATE ROOT (PROVED UNCONDITIONALLY)**: every side loop `δ` based at `x₀ ∈ frontierSide`
inside `X ∩ band R m b₂ ∩ sideSet U (minusSide n)` is path-homotopic in that subspace to a loop
in `frontier X ∪ (S 0).disk` for ONE `.half (minusSide n)` `k = 1` handle site `(S, O)` with
`closure O ⊆ band R m b₂`. -/
theorem i4HomotopicHalfArcLeaf_holds (R : OriginalRealization U) :
    I4U.I4HomotopicHalfArcLeaf R := by
  intro m n b₂ _ X N _ hState x₀ xS δ
  let s := minusSide n
  -- Step 1: isolate `range δ` inside an open `O` with `closure O ⊆ band R m b₂`
  let K : Set (W U) := range (fun t => (δ t).val)
  have hK_comp : IsCompact K := isCompact_range (continuous_subtype_val.comp δ.continuous)
  have hK_band : K ⊆ band R m b₂ := by rintro _ ⟨t, rfl⟩; exact (δ t).property.1.2
  obtain ⟨O, hO, hKO, hOcl⟩ := band_open_between_compact R hK_comp hK_band
  have hx₀O : x₀.val ∈ O := hKO ⟨0, congrArg Subtype.val δ.source⟩
  -- Step 2: split `x₀` to a distinct nearby point `b ∈ frontierSide s X ∩ O` along `β`
  obtain ⟨b, β, hne, hβ⟩ := exists_nearby_distinct_frontierSide N hO x₀ hx₀O
  have hbO : b.val ∈ O := by simpa using (hβ 1).2
  -- Step 3: lift `δ` and `β` into `M_O := X ∩ sideSet U s ∩ O` and form `αO = δO * βO : x₀ → b`
  let MO := (X ∩ sideSet U s ∩ O : Set (W U))
  let aO : MO := ⟨x₀.val, ⟨(neat_isClosed N).frontier_subset x₀.property.1, x₀.property.2⟩, hx₀O⟩
  let bO : MO := ⟨b.val, ⟨(neat_isClosed N).frontier_subset b.property.1, b.property.2⟩, hbO⟩
  let δO : Path aO aO :=
    ⟨⟨fun t => ⟨(δ t).val, ⟨(δ t).property.1.1, (δ t).property.2⟩, hKO ⟨t, rfl⟩⟩,
      (continuous_subtype_val.comp δ.continuous).subtype_mk _⟩,
      Subtype.ext (show (δ 0).val = x₀.val from congrArg Subtype.val δ.source),
      Subtype.ext (show (δ 1).val = x₀.val from congrArg Subtype.val δ.target)⟩
  let βO : Path aO bO :=
    ⟨⟨fun t => ⟨β t, ⟨(neat_isClosed N).frontier_subset (hβ t).1.1, (hβ t).1.2⟩, (hβ t).2⟩,
      β.continuous.subtype_mk _⟩, Subtype.ext β.source, Subtype.ext β.target⟩
  let αO : Path aO bO := δO.trans βO
  -- Step 4: build a half `ArcRequest` homotopic to `αO` in `MO`
  obtain ⟨A, hpA, hsuppA, hsrcA, htgtA, hApath, hα_hom⟩ :=
    exists_homotopic_half_arcRequest N hO hx₀O hbO hne αO
  -- Step 5: apply the strengthened homotopy-retaining arc-site supplier!
  have hApath' : ∀ t, A.path t ∈ X ∩ sideSet U s ∩ A.support := by rw [hsuppA]; exact hApath
  obtain ⟨S0, hk1, hpl, hdisk, cA, hcA_disk, hcA_hom⟩ :=
    singleHalfOneSite_homotopic_of_arcRequest N A hpA hApath'
  rw [hsuppA] at hdisk
  -- Cast `cA` and `hcA_hom` along `hsuppA, hsrcA, htgtA` back into `MO`
  let toMO : C((X ∩ sideSet U s ∩ A.support : Set (W U)), MO) :=
    ⟨fun w => ⟨w.val, hsuppA ▸ w.property⟩, continuous_subtype_val.subtype_mk _⟩
  let cO : Path aO bO := (cA.map toMO.continuous).cast (Subtype.ext hsrcA.symm) (Subtype.ext htgtA.symm)
  have hcO_disk (t : unitInterval) : (cO t).val ∈ S0.disk := hcA_disk t
  have hcO_α : Path.Homotopic cO αO := by
    let aA : (X ∩ sideSet U s ∩ A.support : Set (W U)) := ⟨A.source, A.path.source ▸ hApath' 0⟩
    let bA : (X ∩ sideSet U s ∩ A.support : Set (W U)) := ⟨A.target, A.path.target ▸ hApath' 1⟩
    have hm := (hcA_hom.map toMO).pathCast (Subtype.ext (a1 := aO) hsrcA.symm) (Subtype.ext (a1 := bO) htgtA.symm)
    have hR : ((⟨⟨fun t => ⟨A.path t, hApath' t⟩, A.path.continuous.subtype_mk hApath'⟩,
        Subtype.ext A.path.source, Subtype.ext A.path.target⟩ : Path aA bA).map toMO.continuous).cast
        (Subtype.ext (a1 := aO) hsrcA.symm) (Subtype.ext (a1 := bO) htgtA.symm) =
        ⟨⟨fun t => ⟨A.path t, hApath t⟩, A.path.continuous.subtype_mk hApath⟩,
          Subtype.ext (A.path.source.trans hsrcA), Subtype.ext (A.path.target.trans htgtA)⟩ := by
      apply Path.ext; funext t; rfl
    rw [hR] at hm
    exact hm.trans hα_hom.symm
  -- Step 6: close loop `δ'O = cO * βO⁻¹` in `MO` and show `δO ≃ δ'O`
  let δ'O : Path aO aO := cO.trans βO.symm
  have hδO_hom : Path.Homotopic δO δ'O := by
    have h1 : Path.Homotopic δ'O ((δO.trans βO).trans βO.symm) :=
      hcO_α.hcomp (Path.Homotopic.refl βO.symm)
    have h2 : Path.Homotopic ((δO.trans βO).trans βO.symm) (δO.trans (βO.trans βO.symm)) :=
      Path.Homotopic.trans_assoc δO βO βO.symm
    have h3 : Path.Homotopic (δO.trans (βO.trans βO.symm)) (δO.trans (Path.refl aO)) :=
      (Path.Homotopic.refl δO).hcomp (Path.Homotopic.trans_symm βO)
    exact ((h1.trans h2).trans (h3.trans (Path.Homotopic.trans_refl δO))).symm
  -- Step 7: map `δ'O` and `hδO_hom` into `X ∩ band R m b₂ ∩ sideSet U s`
  let toBand : C(MO, (X ∩ band R m b₂ ∩ sideSet U s : Set (W U))) :=
    ⟨fun w => ⟨w.val, ⟨w.property.1.1, hOcl (subset_closure w.property.2)⟩, w.property.1.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  let δ' : Path xS xS := δ'O.map toBand.continuous
  have hδ_eq : δO.map toBand.continuous = δ := by apply Path.ext; funext t; rfl
  refine ⟨fun _ => S0, hpl, hk1, O, hO, hdisk, hOcl, δ', fun t => ?_, hδ_eq ▸ hδO_hom.map toBand⟩
  change (δ'O t).val ∈ frontier X ∪ S0.disk
  rw [Path.trans_apply]; split_ifs
  · exact Or.inr (hcO_disk _)
  · rw [Path.symm_apply]; exact Or.inl (hβ _).1.1

/-- **T3 GATE ROOT (PROVED UNCONDITIONALLY)**: closes frozen `I4C.i4GeometryWR22 R`
for EVERY `R : OriginalRealization U` (I4 open leaves: 1 → 0). -/
theorem i4GeometryWR22_holds (R : OriginalRealization U) : I4C.i4GeometryWR22 R :=
  I4U.i4GeometryWR22_of_homotopic_half_arc R (i4HomotopicHalfArcLeaf_holds R)

/-- Non-vacuity witness on arbitrary homotopy 4-spheres (Rule 3.2): discharges I4 completely inside
the anchored H1 assembly, leaving only I3 (separate lane) and proved I5. -/
theorem exists_anchored_i4_closed
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
          I4C.i4GeometryWR22 R ∧
          (i3GeometryW R → i5GeometryW R → H1Target R) := by
  obtain ⟨c, hc, U, R, init, meets, _, hasm⟩ := I4U.exists_anchored_r24_homotopic_half_arc h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, init, meets, i4GeometryWR22_holds R, fun h3 h5 =>
    hasm h3 (i4HomotopicHalfArcLeaf_holds R) h5⟩

end Poincare4D.H1.Handle.I4V
