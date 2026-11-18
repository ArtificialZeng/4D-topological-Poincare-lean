import H3MiddleSheetTubes
import H3MiddleIntervals
import H3MiddleCornerAlignment

noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner

namespace Poincare4D.H3.OriginalMiddleEdge

def chartTimes (δ : ℝ) (γd γa : ℝ → ℂ) (Wd Wa : Set ℂ) : Set ℝ :=
  Ioo (δ/2) (1-δ/2) ∩ (γd ⁻¹' Wd ∩ γa ⁻¹' Wa)

section Pair

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The same maximal open middle interval is used for the two tube charts.
The closed trimmed interval sits strictly inside it. -/
structure TubePair (d a : C(Sphere2, X)) (χd χa : NativeChart) (γd γa : ℝ → ℂ)
    (δ rd ra : ℝ) (Ud Ua : Set X) where
  descending : SheetTube d χd γd δ rd Ud
  ascending : SheetTube a χa γa δ ra Ua
  domains_disjoint : Disjoint descending.chart.target ascending.chart.target
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_lt : lower < δ
  upper_gt : 1-δ < upper
  upper_lt : upper < 1
  contains_trim : trim δ ⊆ Ioo lower upper
  supported : Ioo lower upper ⊆ chartTimes δ γd γa descending.base ascending.base
  maximal : ∀ l u, trim δ ⊆ Ioo l u →
    Ioo l u ⊆ chartTimes δ γd γa descending.base ascending.base → Ioo l u ⊆ Ioo lower upper
  d_read : nativeMiddleArcChartProperty descending.chart descending.base Ud (range d)
    descending.radius lower upper descending.extension.map γd (sheetRead d χd ∘ γd)
  a_read : nativeMiddleArcChartProperty ascending.chart ascending.base Ua (range a)
    ascending.radius lower upper ascending.extension.map γa (sheetRead a χa ∘ γa)
  d_native : ContMDiffOn 𝓘(ℝ, ℝ) JFour ∞ (sheetRead d χd ∘ γd) (Ioo lower upper)
  a_native : ContMDiffOn 𝓘(ℝ, ℝ) JFour ∞ (sheetRead a χa ∘ γa) (Ioo lower upper)

omit [T2Space X] in
private theorem SheetTube.literal_smooth_on {f : C(Sphere2, X)} {χ : NativeChart} {γ : ℝ → ℂ}
    {δ r : ℝ} {V : Set X} (N : SheetTube f χ γ δ r V) {A : Set ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hA : MapsTo γ A N.base) :
    ContMDiffOn 𝓘(ℝ, ℝ) JFour ∞ (sheetRead f χ ∘ γ) A := by
  apply (N.extension.smooth.comp hγ.contMDiff).contMDiffOn.congr
  intro t ht
  exact (N.extension.agrees_on_disk (ball_subset_closedBall (N.base_in_disk (hA ht)))).symm

theorem tubePair_exists (d a : C(Sphere2, X)) (χd χa : NativeChart) {γd γa : ℝ → ℂ}
    {δ rd ra : ℝ} {Ud Ua : Set X}
    (Ld : SheetRoom d χd γd δ rd Ud) (La : SheetRoom a χa γa δ ra Ua)
    (hrooms : Disjoint Ud Ua)
    (Ad : DiskAdmission (sheetRead d χd) rd) (Aa : DiskAdmission (sheetRead a χa) ra)
    (hδ : 0 < δ) (hhalf : δ < 1/2) (hd : ContDiff ℝ ∞ γd) (ha : ContDiff ℝ ∞ γa)
    (hid : InjOn γd (Icc (0 : ℝ) 1)) (hia : InjOn γa (Icc (0 : ℝ) 1))
    (hrd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γd t ≠ 0)
    (hra : ∀ t ∈ Icc (0 : ℝ) 1, deriv γa t ≠ 0) :
    Nonempty (TubePair d a χd χa γd γa δ rd ra Ud Ua) := by
  obtain ⟨Nd⟩ := sheetTube_exists d χd Ld Ad hδ hhalf hd.continuous
  obtain ⟨Na⟩ := sheetTube_exists a χa La Aa hδ hhalf ha.continuous
  let O := chartTimes δ γd γa Nd.base Na.base
  have hO : IsOpen O := isOpen_Ioo.inter
    ((Nd.open_base.preimage hd.continuous).inter (Na.open_base.preimage ha.continuous))
  have hK : trim δ ⊆ O := by
    intro t ht
    have h₀ := ht.1
    have h₁ := ht.2
    refine ⟨⟨by linarith,by linarith⟩, Nd.trace_in_base ⟨t,ht,rfl⟩,
      Na.trace_in_base ⟨t,ht,rfl⟩⟩
  obtain ⟨l,u,hl,hld,huδ,hu,hTrim,hSmall,hMax⟩ :=
    maximal_trim_interval hδ hhalf hO hK (show O ⊆ Ioo (δ/2) (1-δ/2) from inter_subset_left)
  have hI : Ioo l u ⊆ Icc (0 : ℝ) 1 := fun _ ht =>
    ⟨(hl.trans ht.1).le, (ht.2.trans hu).le⟩
  have hBd : MapsTo γd (Ioo l u) Nd.base := fun _ ht => (hSmall ht).2.1
  have hBa : MapsTo γa (Ioo l u) Na.base := fun _ ht => (hSmall ht).2.2
  exact ⟨⟨Nd,Na,hrooms.mono Nd.target_in_room Na.target_in_room,l,u,hl,hld,huδ,hu,hTrim,
    hSmall,hMax,Nd.arcChartProperty hd hI hid hrd hBd,Na.arcChartProperty ha hI hia hra hBa,
    Nd.literal_smooth_on hd hBd,Na.literal_smooth_on ha hBa⟩⟩

end Pair

section Original

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true} {δ : ℝ}

abbrev OriginalTubes (V : OriginalRooms C δ) :=
  letI := (T.Nsmooth i 7).charts
  letI := (T.Nsmooth i 7).manifold
  TubePair (B.d k) (B.a j) χd χa (descCurve C) (ascCurve C) δ V.rd V.ra V.U_d V.U_a

theorem original_tubes (V : OriginalRooms C δ) (hδ : 0 < δ) (hhalf : δ < 1/2)
    (Ad : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.d k) χd) V.rd)
    (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) V.ra) :
    Nonempty (OriginalTubes V) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  exact tubePair_exists (B.d k) (B.a j) χd χa V.d_room V.a_room V.disjoint_rooms
    Ad Aa hδ hhalf (curve_smooth C.descending) (ascCurve_smooth C)
    (curve_injOn C.descending) (ascCurve_injOn C) (fun _ ht => curve_regular C.descending ht)
    (ascCurve_regular C)

/-- Both literal tube charts on the same open interval, with the cut
parameters themselves in their respective corner overlaps. -/
theorem original_middle_tubes_literal
    (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁)
    (V : OriginalRooms C δ) (align : CornerAlignment N₀ N₁ δ)
    (Ad : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.d k) χd) V.rd)
    (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) V.ra) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    ∃ F : OriginalTubes V,
      δ ∈ Ioo F.lower F.upper ∩ firstBand N₀.model.radius ∧
      1-δ ∈ Ioo F.lower F.upper ∩ secondBand N₁.model.radius ∧
      Ioo F.lower F.upper ∩ firstBand N₀.model.radius = Ioo F.lower F.upper ∩ Iio N₀.model.radius ∧
      Ioo F.lower F.upper ∩ secondBand N₁.model.radius =
        Ioo F.lower F.upper ∩ Ioi (1-N₁.model.radius) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨F⟩ := original_tubes V align.1 align.2.1 Ad Aa
  have h₀ := align.2.2.2.2.2.1
  have h₁ := align.2.2.2.2.2.2.1
  have hI : Ioo F.lower F.upper ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨(F.lower_pos.trans ht.1).le,(ht.2.trans F.upper_lt).le⟩
  refine ⟨F,⟨F.contains_trim h₀.1,h₀.2⟩,⟨F.contains_trim h₁.1,h₁.2⟩,?_ ,?_⟩
  · ext t
    exact ⟨fun ⟨ht, _, hr⟩ => ⟨ht,hr⟩,fun ⟨ht,hr⟩ => ⟨ht,hI ht,hr⟩⟩
  · ext t
    exact ⟨fun ⟨ht, _, hr⟩ => ⟨ht,hr⟩,fun ⟨ht,hr⟩ => ⟨ht,hI ht,hr⟩⟩

end Original
end Poincare4D.H3.OriginalMiddleEdge
