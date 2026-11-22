import B2SBornOldExit

noncomputable section
set_option autoImplicit false
open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}
  {F : NativeBirthField B O} {lo hi width : ℝ}

local notation "p" => e (axis B.localBirth.r)

private def bornCoordinateTranslation (v : E5) : Diffeomorph IE IE E5 E5 ∞ where
  toEquiv :=
    { toFun := fun x => x + v
      invFun := fun x => x - v
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

/-- Apply the accepted old-slice consumer at the actual face. Its chart is
exactly the original height chart, translated along coordinate zero. -/
theorem exists_native_born_old_marked_exit (Q : NativeBornOldChamber F lo hi width)
    {ε : ℝ} (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ∃ G : NativeBornTubeFlow F (bornOldTube B ε lo hi width),
      let L := bornOldExitTime B ε lo
      0 < L ∧
      (∀ z : Circle, bornFlowCylinder G ε (0,z) = bornAttachingCircle F ε z) ∧
      (∀ t ∈ Icc 0 L, ∀ z : Circle, bornFlowCylinder G ε (t,z) ∈ bornOldTube B ε lo hi width) ∧
      (∀ t ∈ Icc 0 L, ∀ z : Circle, B.f (bornFlowCylinder G ε (t,z)) = B.f p-ε-t) ∧
      IsEmbedding (fun q : (Icc 0 L ×ˢ (univ : Set Circle)) => bornFlowCylinder G ε q.val) ∧
      ContMDiff (𝓡 1) IE ∞ (fun z : Circle => e.symm (bornFlowCylinder G ε (L,z))) ∧
      (∀ z : Circle, bornFlowCylinder G ε (L,z) ∉ F.K ∧
        e.symm (bornFlowCylinder G ε (L,z)) ∈ bornOldFace lo hi width ∧
        e (e.symm (bornFlowCylinder G ε (L,z))) = bornFlowCylinder G ε (L,z) ∧
        S.f (bornFlowCylinder G ε (L,z)) = h₀+lo ∧
        bornFlowCylinder G ε (L,z) ∈ interior Z.carrier \ closure D.N ∧
        (fun x => (⟨x,G.field x⟩ : TangentBundle fiveModel (W U))) =ᶠ[𝓝 (bornFlowCylinder G ε (L,z))]
          (fun x => ⟨x,(-dfV fiveModel S.f S.V x)⁻¹ • S.V x⟩)) := by
  obtain ⟨G,hL,hstays,hExit⟩ := exists_native_born_old_box_exit Q hε hr
  let L := bornOldExitTime B ε lo
  let ψ := (bornCoordinateTranslation (axis lo)).toPartialDiffeomorph.trans e
  let M := (fun y : E5 => y - axis lo) '' bornOldFace lo hi width
  have hM : M ⊆ ψ.source := by
    rintro _ ⟨y,hy,rfl⟩
    change (y - axis lo ∈ (univ : Set E5)) ∧ y - axis lo + axis lo ∈ e.source
    exact ⟨mem_univ _, by simpa using B.ball_source (Q.box_in hy.1)⟩
  have hψ (y : E5) (hy : y ∈ ψ.source) : S.f (ψ y) = (h₀+lo)+y 0 := by
    change S.f (e (y + axis lo)) = _
    have hs : y + axis lo ∈ e.source := hy.2
    rw [Q.old_height _ hs]
    simp only [Pi.add_apply,axis,ite_true]
    ring
  have hexit (z : Circle) : bornFlowCylinder G ε (L,z) ∈ (ψ '' M) \ F.K := by
    obtain ⟨⟨y,hy,he⟩,hout⟩ := hExit z
    refine ⟨⟨y-axis lo,⟨y,hy,rfl⟩,?_⟩,hout⟩
    change e (y-axis lo+axis lo) = _
    simpa using he
  have hlevel : B.f p-ε-L = h₀+lo := by unfold L bornOldExitTime; ring
  obtain ⟨hheight,hEmb,hRead,hmark⟩ :=
    bornFlowCylinder_to_old_slice G hε hr hL hlevel hstays ψ hψ hM hexit
  refine ⟨G,hL,fun z => G.zero _,hstays,hheight,hEmb,?_,?_⟩
  · have h := hRead.add (contMDiff_const (c := axis lo))
    have heq : (fun z : Circle => ψ.symm (bornFlowCylinder G ε (L,z)) + axis lo) =
        (fun z : Circle => e.symm (bornFlowCylinder G ε (L,z))) := by
      funext z
      change e.symm (bornFlowCylinder G ε (L,z)) - axis lo + axis lo = _
      simp
    rw [← heq]
    exact h
  · intro z
    let x := bornFlowCylinder G ε (L,z)
    obtain ⟨⟨y,hy,hey⟩,hout⟩ := hExit z
    have hsrc := B.ball_source (Q.box_in hy.1)
    have hread : e.symm x = y := by
      change e y = x at hey
      rw [← hey]
      exact e.left_inv hsrc
    have hreg : x ∈ G.region := G.tube_in (hstays L ⟨hL.le,le_rfl⟩ z)
    exact ⟨hout, hread.symm ▸ hy, by rw [hread]; exact hey, (hmark z).2.2.1,
      (G.region_in hreg).2.1, G.germ_old hreg hout⟩

end Poincare4D.B2S
