import TypeIIComponentDescendantRead
import TypeIIDescendantTrace

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-COMPONENT-DESCENDANTS: the fixed-first-component descendant trace

`componentDescendant_holds : originalRamifiedComponentDescendantTraceTarget`.

1. **The family.** `P b ξ = (−σ_b ξ, c_b ξ)` explicitly. Its norm bound, original lift and uniqueness come from the
   SAME `ramifiedChild_holds`. The read combines `read_hatch`, the exact child equality, and the definitional first
   step of `stdPath` at `v₀.val`, with `v₀.property`.
2. **Descent.** `stdPath_routed` and injectivity of `toPair` and `stdPath` give the pointwise iff, hence the exact
   formula. Coverage puts the piece inside `descPiece 0 (h, v₀)`, which is the two-disk union of the SAME
   `ramifiedComponent_holds`.
3. **Nesting.** The open set `interior (old piece) \ range G_¬b` contains the point (`desc_nested`) and lies in the
   refined parent piece, by the coverage of the parent.
4. **Depth one.** `relStd … 1 = stdPattern sign′ k′` definitionally, then the SAME `inverse_holds` with the genuine
   second phase.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIComponentDescendant

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead tubeOf hatch toPair_injective)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf hatchMap hatchAngle parentSign diskUinv hatchParam)

/-- **The fixed-first-component descendant trace and native next inverse** (frozen
`originalRamifiedComponentDescendantTraceTarget`). -/
theorem componentDescendant_holds : originalRamifiedComponentDescendantTraceTarget := by
  intro T D w L h v₀ a k sign m v z G α σ ζ c hB0
  have hch := Poincare4D.ActualTypeIIRamifiedHatch.ramifiedChild_holds T D w L h v₀ hB0
  have hcomp := Poincare4D.ActualTypeIIRamifiedHatch.ramifiedComponent_holds T D w L h v₀ hB0
  obtain ⟨hK, -, -, -, -, -, -, hdisj, hembF, hembT, -, -⟩ := hcomp
  have hc2 : ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2), ‖c b ξ‖ ≤ 2 := fun b ξ => (hch b ξ).2.1
  let P : Bool → closedBall (0 : ℂ) 2 → Parameters := fun b ξ =>
    (-((σ b ξ : ℝ) : Real.Angle), ⟨c b ξ, mem_closedBall_zero_iff.2 (hc2 b ξ)⟩)
  -- (1) the original lift, uniqueness and the full read
  have hlift : ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
      ∃ zB : closedBall (0 : ℂ) 2, (zB : ℂ) = z b ξ ∧ hatchParam T D w h zB = stdPattern sign k (P b ξ) ∧
        ∀ p' : Parameters, stdPattern sign k p' = hatchParam T D w h zB → p' = P b ξ := by
    intro b ξ
    obtain ⟨-, -, -, -, zB, p, hzB, hp1, hp2, hpe, huniq⟩ := hch b ξ
    have hpP : p = P b ξ := Prod.ext hp1 (Subtype.ext hp2)
    exact ⟨zB, hzB, hpP ▸ hpe, fun p' hp' => (huniq p' hp').trans hpP⟩
  have hread : ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
      sourceRead T D w L (G b ξ) = toPair (stdPath T (D + 1 + 1) v₀.val (P b ξ)) := by
    intro b ξ
    obtain ⟨zB, hzB, hpe, -⟩ := hlift b ξ
    have hG : G b ξ = hatchMap h zB := by
      show hatchMap h (z b ξ) = _
      rw [← hzB]
    have ha : a = w := v₀.property
    rw [hG, Poincare4D.ActualTypeIIHatchMeridian.read_hatch T D w L h zB, hpe]
    show _ = toPair (stdPath T (D + 1) a (stdPattern sign k (P b ξ)))
    rw [congrArg (stdPath T (D + 1)) ha]
  -- every component point lies in the hatch
  have hhatch : ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2), G b ξ ∈ hatch h := by
    intro b ξ
    rw [Poincare4D.ActualTypeIIHatchMeridian.hatch_eq_image]
    exact ⟨z b ξ, mem_closedBall_zero_iff.2 (hch b ξ).1, rfl⟩
  -- (2) the pointwise iff and the exact formula
  have hmemPt : ∀ (j : ℕ) (u : Desc T D w j), ancestor T (D + 1 + 1) j (liftVertex u) = v₀.val →
      ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
        G b ξ ∈ descPiece T D w L j (h, u) ↔ P b ξ ∈ range (relStd T (D + 1 + 1) j (liftVertex u)) := by
    intro j u hr b ξ
    have hpath := stdPath_routed u v₀.val hr
    constructor
    · rintro ⟨-, hrd⟩
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hrd
      rw [hread b ξ, hpath] at hq
      exact ⟨q, Poincare4D.ActualDepthDesign.injective_stdPath T (D + 1 + 1) v₀.val (toPair_injective hq)⟩
    · rintro ⟨q, hq⟩
      refine ⟨hhatch b ξ, ?_⟩
      show sourceRead T D w L (G b ξ) ∈ tubeOf T (D + 1 + (j + 1)) u.val
      rw [hread b ξ]
      exact ⟨_, ⟨q, rfl⟩, by rw [hpath, Function.comp_apply, hq]⟩
  have hformula : ∀ (j : ℕ) (u : Desc T D w j), ancestor T (D + 1 + 1) j (liftVertex u) = v₀.val →
      ∀ b : Bool, descPiece T D w L j (h, u) ∩ range (G b) =
        G b '' {ξ : closedBall (0 : ℂ) 2 | P b ξ ∈ range (relStd T (D + 1 + 1) j (liftVertex u))} := by
    intro j u hr b
    ext x
    constructor
    · rintro ⟨hx, ξ, rfl⟩
      exact ⟨ξ, (hmemPt j u hr b ξ).1 hx, rfl⟩
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨(hmemPt j u hr b ξ).2 hξ, ξ, rfl⟩
  -- coverage by the two first disks
  have hsub0 : ∀ (j : ℕ) (u : Desc T D w j), ancestor T (D + 1 + 1) j (liftVertex u) = v₀.val →
      descPiece T D w L j (h, u) ⊆ descPiece T D w L 0 (h, v₀) := by
    intro j u hr p ⟨hph, hpr⟩
    refine ⟨hph, ?_⟩
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hpr
    rw [stdPath_routed u v₀.val hr, Function.comp_apply] at hq
    exact ⟨_, ⟨relStd T (D + 1 + 1) j (liftVertex u) q, rfl⟩, hq⟩
  have hunion : ∀ (j : ℕ) (u : Desc T D w j), ancestor T (D + 1 + 1) j (liftVertex u) = v₀.val →
      descPiece T D w L j (h, u) =
        (descPiece T D w L j (h, u) ∩ range (G false)) ∪ (descPiece T D w L j (h, u) ∩ range (G true)) := by
    intro j u hr
    rw [← inter_union_distrib_left]
    refine (inter_eq_left.2 ?_).symm
    exact (hsub0 j u hr).trans (hK ▸ subset_rfl)
  have hclosed : ∀ b : Bool, IsClosed (range (G b)) := fun b => by
    cases b
    · exact hembF.isClosed_range
    · exact hembT.isClosed_range
  -- (2′) strict nesting in the ambient source
  have hnest : ∀ (j : ℕ) (u : Desc T D w (j + 1)), ancestor T (D + 1 + 1) (j + 1) (liftVertex u) = v₀.val →
      ancestor T (D + 1 + 1) j (liftVertex (par T D w j u)) = v₀.val →
      ∀ b : Bool, descPiece T D w L (j + 1) (h, u) ∩ range (G b) ⊆
        interior (descPiece T D w L j (h, par T D w j u) ∩ range (G b)) := by
    intro j u _ hpr b x hx
    have hx1 : x ∈ interior (descPiece T D w L j (h, par T D w j u)) :=
      Poincare4D.ActualTypeIIDescendantTrace.desc_nested T D w L j h u hx.1
    have hdisjb : Disjoint (range (G b)) (range (G (!b))) := by
      cases b
      · exact hdisj
      · exact hdisj.symm
    have hO : IsOpen (interior (descPiece T D w L j (h, par T D w j u)) \ range (G (!b))) :=
      isOpen_interior.sdiff (hclosed (!b))
    have hxO : x ∈ interior (descPiece T D w L j (h, par T D w j u)) \ range (G (!b)) :=
      ⟨hx1, fun hxr => Set.disjoint_left.1 hdisjb hx.2 hxr⟩
    refine interior_maximal ?_ hO hxO
    rintro y ⟨hy1, hy2⟩
    have hy := interior_subset hy1
    have hyu := (hunion j (par T D w j u) hpr).subset hy
    refine ⟨hy, ?_⟩
    rcases hyu with ⟨-, hyF⟩ | ⟨-, hyT⟩
    · cases b
      · exact hyF
      · exact absurd hyF hy2
    · cases b
      · exact absurd hyT hy2
      · exact hyT
  -- (3) the depth-one consumer
  have hdepth : ∀ u : Desc T D w 1,
      (T.children (D + 1 + 1) (liftVertex u)).1 = v₀.val →
      ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2),
        let a' := (T.children (D + 1 + 1) (liftVertex u)).1
        let k' := (T.children (D + 1 + 1) (liftVertex u)).2
        let sign' := T.sign (D + 1 + 1) a'
        let m' := sign' k' ^^ true
        let θ := (toPair (P b ξ)).1
        let Z := (toPair (P b ξ)).2
        let v' := (childC (n := T.kinkCount (D + 1 + 1) a'))⁻¹ • (Z - childA k')
        let y' : Real.Angle × ℂ := (angleH.symm ((childPhase sign' k' v')⁻¹ * angleH θ), conjIf m' v')
        let x' := tubeChart.symm y'
        let c' := conjIf (sign' k') ((((angleH x'.1 ^ 2)⁻¹ : Circle) : ℂ) * x'.2)
        (G b ξ ∈ descPiece T D w L 1 (h, u) ↔ y' ∈ tubeChart.target ∧ ‖x'.2‖ ≤ 2) ∧
        (y' ∈ tubeChart.target → ‖x'.2‖ ≤ 2 →
          ‖c'‖ ≤ 2 ∧
          ∃ p' : Parameters, p'.1 = -x'.1 ∧ (p'.2 : ℂ) = c' ∧ stdPattern sign' k' p' = P b ξ ∧
            ∀ p'' : Parameters, stdPattern sign' k' p'' = P b ξ → p'' = p') := by
    intro u ha' b ξ a' k' sign' m' θ Z v' y' x' c'
    have hr : ancestor T (D + 1 + 1) 1 (liftVertex u) = v₀.val := ha'
    have hiff := hmemPt 1 u hr b ξ
    have hrange : range (relStd T (D + 1 + 1) 1 (liftVertex u)) = range (stdPattern sign' k') := rfl
    have hinv := Poincare4D.ActualTypeIIHatchMeridian.inverse_holds sign' k' θ Z
    refine ⟨?_, ?_⟩
    · rw [hiff, hrange, ← toPair_injective.mem_set_image]
      exact hinv.1
    · intro hyT hx2
      obtain ⟨-, hnorm, p, hp1, hp2, hpe, huniq⟩ := hinv.2 hyT hx2
      refine ⟨hnorm.trans_le hx2, p, hp1, hp2, toPair_injective hpe, fun p'' hp'' => huniq p'' ?_⟩
      rw [hp'']
  exact ⟨P, fun _ _ => ⟨rfl, rfl⟩, hlift, hread,
    fun j u hr => ⟨hformula j u hr, hmemPt j u hr,
      ((Poincare4D.ActualTypeIIDescendantTrace.isCompact_descPiece T D w L j (h, u)).inter_right (hclosed false)),
      ((Poincare4D.ActualTypeIIDescendantTrace.isCompact_descPiece T D w L j (h, u)).inter_right (hclosed true)),
      hdisj.mono inter_subset_right inter_subset_right, hunion j u hr⟩,
    hnest, fun u => hdepth u⟩

end Poincare4D.ActualTypeIIComponentDescendant
