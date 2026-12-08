import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_04_SimultaneousGuidingChords4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_05_AffineCleanChordOnPartnerCap4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

/-!
# Simultaneous regular 4D parameter tubes along actual crossing guides

The tubes constructed here contain the complete original guiding chords.
They are locally finite and physically pairwise disjoint. A source-local
push can use the chart at its own selected crossing; the assertion does
not require the chart room to omit the retained partner sheet.

An endpoint on the original partner boundary is not yet a wall patch or
a receiving annulus. In the self-hit case in particular the actual own
boundary cannot be the image of an interior point of a replacement cap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Classical ContDiff Manifold

/-- Coordinate segment of a straightened guiding chart. -/
def cdxSolV3BGuideAxis : Set Euc4 :=
  range (fun t : unitInterval => WithLp.toLp 2 ![t.1, 0, 0, 0])

private theorem guide_axis_compact : IsCompact cdxSolV3BGuideAxis := by
  apply isCompact_range
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i; exact continuous_subtype_val; all_goals exact continuous_const)

section Actual
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {Idx : Type} {Kobs : Set M} {b : Idx → FramedDiskBoundary M Kobs}
  {C₀ : ∀ x, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
  {Zo : Set M} {Zc : Idx → Set M}
  {G : Extra05EGenericCapFamily b C₀ orient Zo Zc}

/-- A simultaneous family of actual four-dimensional straightening
charts. Each chart sends the unit axis to the chosen partner core chord;
it has a positive-width closed tube on which the maps remain injective,
and the open tubes (including the closed thinner tubes) have physically
disjoint and locally finite images. -/
theorem cdxSolV3B_actual_simultaneous_guiding_tubes
    (Sel : Extra05EPunctureSelection G) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    ∃ (d : Idx → Euc 2) (L ρ : S2BPuncIdx Sel → ℝ)
      (γ : S2BPuncIdx Sel → C(unitInterval, ClosedD2))
      (Ψ : S2BPuncIdx Sel → SmoothEucDiffeo 4),
      (∀ i, ‖d i‖ = 1) ∧ (∀ p, 0 < L p) ∧ (∀ p, 0 < ρ p) ∧
      (∀ p t, (γ p t).1 = (v p).1 + (t.1 * L p) • d (y p)) ∧
      (∀ p, γ p 0 = v p) ∧ (∀ p, ‖(γ p 1).1‖ = 1) ∧
      (∀ p t, t.1 < 1 → (G.C (y p)).disc.core (γ p t) ∉ Zo) ∧
      (∀ p t, (G.C (y p)).disc.core (γ p t) ∉ Zc (y p)) ∧
      (∀ p t, 0 < t.1 → ∀ (i : Idx) (w : ClosedD2),
        (i,w) ≠ (y p, γ p t) →
        (G.C (y p)).disc.core (γ p t) ≠ (G.C i).disc.core w) ∧
      let F := fun p : S2BPuncIdx Sel => (G.C (y p)).disc.extMap ∘ (Ψ p).toEquiv
      let U := fun p : S2BPuncIdx Sel => thickening (2 * ρ p) cdxSolV3BGuideAxis
      (∀ (p : S2BPuncIdx Sel) (t : unitInterval), F p (WithLp.toLp 2 ![t.1,0,0,0]) = (G.C (y p)).disc.core (γ p t)) ∧
      (∀ p, F p (WithLp.toLp 2 ![0,0,0,0]) = (G.C p.1).disc.core p.2.1) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F p) (U p)) ∧
      (∀ p z, z ∈ U p → Function.Bijective (fderiv ℝ (chartAt Euc4 (F p z) ∘ F p) z)) ∧
      (∀ p, InjOn (F p) (U p)) ∧
      (∀ p, cthickening (ρ p) cdxSolV3BGuideAxis ⊆ U p) ∧
      Pairwise (fun p q => Disjoint (F p '' U p) (F q '' U q)) ∧
      LocallyFinite (fun p => F p '' U p) := by
  classical
  intro y v
  obtain ⟨d,L,γ,hd,hL,hγ,hγ0,hγ1,_,hHit,hZo,hZc,hClean,hInj,hDisj⟩ :=
    cdxSolV3B_actual_disjoint_guiding_chords Sel
  obtain ⟨W,hW,hWT,hWpw,hWlf,_⟩ := cdxSolV3B_actual_guiding_chord_rooms Sel γ hγ0 hClean hDisj
    (fun _ => univ) (fun _ => univ) (fun _ => isOpen_univ) (fun _ => isOpen_univ)
    (fun _ => mem_univ _) (fun _ _ => mem_univ _)
  let Ψ (p : S2BPuncIdx Sel) := swAlphaBody05_affineStrip4D (v p).1 (d (y p)) (hd _) (hL p)
  let F (p : S2BPuncIdx Sel) : Euc4 → M := (G.C (y p)).disc.extMap ∘ (Ψ p).toEquiv
  have hAxis (p : S2BPuncIdx Sel) (t : unitInterval) :
      (Ψ p).toEquiv (WithLp.toLp 2 ![t.1,0,0,0]) =
      handleToEuc4 (γ p t,⟨0,mem_closedBall_self zero_le_one⟩) := by
    rw [swAlphaBody05_affineStrip4D_axis]
    change euc2ProdToEuc4 ((v p).1 + (t.1 * L p) • d (y p),0) =
      euc2ProdToEuc4 ((γ p t).1,0)
    rw [hγ]
  have hFaxis (p : S2BPuncIdx Sel) (t : unitInterval) :
      F p (WithLp.toLp 2 ![t.1,0,0,0]) = (G.C (y p)).disc.core (γ p t) := by
    change (G.C (y p)).disc.extMap ((Ψ p).toEquiv _) = _
    rw [hAxis, (G.C (y p)).disc.extMap_eq]
    rfl
  have hFcd (p : S2BPuncIdx Sel) :
      ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F p) :=
    (G.C (y p)).disc.contMDiff_extMap.comp (Ψ p).contDiff_toFun.contMDiff
  have hroom (p : S2BPuncIdx Sel) : ∃ (R : ℝ), 0 < R ∧
      (∀ z ∈ thickening R cdxSolV3BGuideAxis, F p z ∈ W p) ∧
      (∀ z ∈ thickening R cdxSolV3BGuideAxis,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (F p z) ∘ F p) z)) ∧
      InjOn (F p) (thickening R cdxSolV3BGuideAxis) := by
    obtain ⟨V,hV,hVD,hVbij⟩ := (G.C (y p)).exists_open_bij_nhds
    let U₀ : Set Euc4 := ((Ψ p).toEquiv ⁻¹' V) ∩ (F p ⁻¹' W p)
    have hU₀ : IsOpen U₀ := (hV.preimage (Ψ p).contDiff_toFun.continuous).inter
      ((hW p).preimage (hFcd p).continuous)
    have hAxisU : cdxSolV3BGuideAxis ⊆ U₀ := by
      rintro _ ⟨t,rfl⟩
      refine ⟨?_,?_⟩
      · change (Ψ p).toEquiv (WithLp.toLp 2 ![t.1,0,0,0]) ∈ V
        rw [hAxis]
        exact hVD ⟨_,mem_univ _,rfl⟩
      · change F p (WithLp.toLp 2 ![t.1,0,0,0]) ∈ W p
        rw [hFaxis]
        exact hWT p ⟨t,rfl⟩
    have hBij (z : Euc4) (hz : z ∈ U₀) :
        Function.Bijective (fderiv ℝ (chartAt Euc4 (F p z) ∘ F p) z) := by
      obtain ⟨_,_,hreg⟩ := cdx25B2_precomp_regular
        (U := (univ : Set Euc4)) isOpen_univ hV
        (G.C (y p)).disc.contMDiff_extMap.contMDiffOn hVbij
        (Ψ p).contDiff_toFun.contDiffOn (fun z' _ => (Ψ p).bijective_fderiv z')
      exact hreg z ⟨mem_univ _,hz.1⟩
    have hInjAxis : InjOn (F p) cdxSolV3BGuideAxis := by
      rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ h
      rw [hFaxis,hFaxis] at h
      rw [hInj p h]
    obtain ⟨R,hR,hsub,hinj⟩ := r2b_injOn_open_nhds_of_compact hU₀ guide_axis_compact hAxisU
      (hFcd p).contMDiffOn hBij hInjAxis
    exact ⟨R,hR,fun z hz => (hsub hz).2,fun z hz => hBij z (hsub hz),hinj⟩
  choose R hR hSub hBij hI using hroom
  let ρ (p : S2BPuncIdx Sel) := R p / 2
  have h2 (p : S2BPuncIdx Sel) : 2 * ρ p = R p := by dsimp [ρ]; ring
  have hImg (p : S2BPuncIdx Sel) : F p '' thickening (2 * ρ p) cdxSolV3BGuideAxis ⊆ W p := by
    rw [h2]
    exact image_subset_iff.mpr (hSub p)
  refine ⟨d,L,ρ,γ,Ψ,hd,hL,fun p => half_pos (hR p),hγ,hγ0,hγ1,hZo,hZc,hClean,hFaxis,?_,
    fun p => (hFcd p).contMDiffOn,?_,?_,?_,?_,hWlf.subset hImg⟩
  · intro p
    exact (hFaxis p 0).trans (hHit p)
  · intro p z hz
    change z ∈ thickening (2 * ρ p) cdxSolV3BGuideAxis at hz
    rw [h2] at hz
    exact hBij p z hz
  · intro p
    change InjOn (F p) (thickening (2 * ρ p) cdxSolV3BGuideAxis)
    rw [h2]
    exact hI p
  · intro p
    change cthickening (ρ p) cdxSolV3BGuideAxis ⊆ thickening (2 * ρ p) cdxSolV3BGuideAxis
    rw [h2]
    exact cthickening_subset_thickening' (hR p) (half_lt_self (hR p)) _
  · exact fun p q hpq => (hWpw hpq).mono (hImg p) (hImg q)

/-- A literal boundary endpoint is not a valid image for a moved interior
source point of the very same cap. This is independent of the choice of
guiding chord and of the local diffeomorphism used to make the push. -/
theorem cdxSolV3B_self_partner_own_boundary_forbidden
    (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
    (hself : (Sel.partner p.1 p.2).1 = p.1)
    (C' : SmoothCap4D (b p.1)) (q : attachingRegion) :
    C'.disc.core p.2.1 ≠ (G.C (Sel.partner p.1 p.2).1).disc.framing q.1 := by
  intro h
  have he : (G.C (Sel.partner p.1 p.2).1).disc.framing q.1 =
      (G.C p.1).disc.framing q.1 :=
    congrArg (fun i : Idx => (G.C i).disc.framing q.1) hself
  rw [he,(G.C p.1).disc.agrees_boundary] at h
  let zero : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hu : (p.2.1 : Euc 2) ∈ OpenD2 :=
    mem_ball_zero_iff.mpr ((Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2)
  exact disjoint_left.mp C'.open_disj_bdy ⟨(p.2.1,zero),hu,rfl⟩ ⟨q,h.symm⟩

end Actual
#print axioms cdxSolV3B_actual_simultaneous_guiding_tubes
#print axioms cdxSolV3B_self_partner_own_boundary_forbidden

end Poincare4DModern.Core
