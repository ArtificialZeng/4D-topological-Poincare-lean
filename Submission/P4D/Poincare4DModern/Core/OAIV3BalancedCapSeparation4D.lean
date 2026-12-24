import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIV3TripleFreeCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18WholeCapThinning4D
import Submission.P4D.Poincare4DModern.Core.OAIControlledTransverseFactory4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The exact first-layer target for the OAI route (BKKPR 17.3,
17.7). Core separation plus the full attaching regions suffices:
the compiled geometric normal thinning gives disjoint full frames,
without changing any self-intersection sign or boundary germ. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section BalancedCaps
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Every old upper-cap attaching region is retained exactly. The cap
family is required to be separated across *all* Whitney labels, not
just at each single old grope. These are the remaining geometric
requirements before model-stage realization via A8. -/
structure V3BalancedCoreCaps (Q : P1BGeometricHandoffV3 OG N₀ G_W) where
  cap : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i)
  cap_sub : ∀ k i, range (cap k i).disc.framing ⊆ N₀ k
  cap_open_int : ∀ k i, (cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)
  cap_open_ext : ∀ k i, (cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ
  cap_open_body : ∀ k i l, Disjoint ((cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_foreign_body : ∀ k i l, k ≠ l → Disjoint (range (cap k i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_dual : ∀ k i l, Disjoint (range (cap k i).disc.framing) (range (Q.dual l).framing)
  coreBoundary_pair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
    Disjoint (range (cap j.1 j.2).disc.core ∪ range (height2CapBoundary (G_W j.1) j.2).map)
      (range (cap j'.1 j'.2).disc.core ∪ range (height2CapBoundary (G_W j'.1) j'.2).map))
  cap_sign : ∀ k i (u v : ClosedD2), u ≠ v → (cap k i).disc.core u = (cap k i).disc.core v →
    manifoldTransverseSign4D P.orient (discCoreMap4D (cap k i).disc) (discCoreMap4D (cap k i).disc) u.1 v.1 ≠ 0
  cap_finite : ∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
    (cap k i).disc.core p.1 = (cap k i).disc.core p.2}.Finite
  cap_no_triple : ∀ k i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
    (cap k i).disc.core x = (cap k i).disc.core y → (cap k i).disc.core x ≠ (cap k i).disc.core z
  cap_balance : ∀ k i, discSelfInterSignSum P.orient (cap k i).disc = 0

/-- A family of balanced separated cap cores can be thickened in the
actual manifold. All exact cap boundary maps, the old body and dual
clearance, and the algebraic balance survive. -/
theorem V3BalancedCoreCaps.exists_separatedFrames
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} (B : V3BalancedCoreCaps Q)
    (hLF : LocallyFinite N₀) :
    ∃ E : V3BalancedCoreCaps Q,
      Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)) ∧
      LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) => range (E.cap j.1 j.2).disc.framing) ∧
      (∀ k i, discCoreMap4D (E.cap k i).disc = discCoreMap4D (B.cap k i).disc) := by
  classical
  let J := Σ k, Height2CapIndex (G_W k)
  let b (j : J) := height2CapBoundary (G_W j.1) j.2
  let C (j : J) : SmoothCap4D (b j) := B.cap j.1 j.2
  have hC : LocallyFinite (fun j : J => range (C j).disc.framing) := by
    intro x
    obtain ⟨V,hV,hF⟩ := hLF x
    refine ⟨V,hV,?_⟩
    have hP : (Sigma.fst : J → OG.κ) ⁻¹' {k | (N₀ k ∩ V).Nonempty} |>.Finite := by
      apply hF.preimage'
      intro k _
      apply ((finite_univ : (univ : Set (Height2CapIndex (G_W k))).Finite).image
        (Sigma.mk k)).subset
      rintro ⟨l,i⟩ hl
      change l = k at hl
      subst l
      exact ⟨i,trivial,rfl⟩
    apply hP.subset
    rintro ⟨k,i⟩ ⟨y,hy,hV'⟩
    exact ⟨y,B.cap_sub k i hy,hV'⟩
  obtain ⟨D,hPw,hDlf,hDsub,hDopen,hDmap,hDcore⟩ :=
    exists_separated_caps_of_coreBoundary_disjoint b C hC B.coreBoundary_pair
  let E : V3BalancedCoreCaps Q :=
    { cap := fun k i => D ⟨k,i⟩
      cap_sub := fun k i => (hDsub ⟨k,i⟩).trans (B.cap_sub k i)
      cap_open_int := fun k i => (hDopen ⟨k,i⟩).trans (B.cap_open_int k i)
      cap_open_ext := fun k i => (hDopen ⟨k,i⟩).trans (B.cap_open_ext k i)
      cap_open_body := fun k i l => (B.cap_open_body k i l).mono_left (hDopen ⟨k,i⟩)
      cap_foreign_body := fun k i l h => (B.cap_foreign_body k i l h).mono_left (hDsub ⟨k,i⟩)
      cap_dual := fun k i l => (B.cap_dual k i l).mono_left (hDsub ⟨k,i⟩)
      coreBoundary_pair := by
        intro j j' hj
        change Disjoint (range (D j).disc.core ∪ range (b j).map)
          (range (D j').disc.core ∪ range (b j').map)
        rw [show (⇑(D j).disc.core) = (⇑(C j).disc.core) from funext (hDcore j),
          show (⇑(D j').disc.core) = (⇑(C j').disc.core) from funext (hDcore j')]
        exact B.coreBoundary_pair hj
      cap_sign := by
        intro k i u v huv heq
        change manifoldTransverseSign4D P.orient (discCoreMap4D (D ⟨k,i⟩).disc)
          (discCoreMap4D (D ⟨k,i⟩).disc) u.1 v.1 ≠ 0
        rw [hDmap ⟨k,i⟩]
        rw [hDcore ⟨k,i⟩ u,hDcore ⟨k,i⟩ v] at heq
        exact B.cap_sign k i u v huv heq
      cap_finite := by
        intro k i
        change {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (D ⟨k,i⟩).disc.core p.1 = (D ⟨k,i⟩).disc.core p.2}.Finite
        simp only [hDcore]
        exact B.cap_finite k i
      cap_no_triple := by
        intro k i u v w huv huw hvw heq
        change (D ⟨k,i⟩).disc.core u = (D ⟨k,i⟩).disc.core v at heq
        change (D ⟨k,i⟩).disc.core u ≠ (D ⟨k,i⟩).disc.core w
        simp only [hDcore] at heq ⊢
        exact B.cap_no_triple k i u v w huv huw hvw heq
      cap_balance := by
        intro k i
        have he : (fun u : Euc2 => (D ⟨k,i⟩).disc.extMap (euc2ProdToEuc4 (u,0))) =
            fun u : Euc2 => (C ⟨k,i⟩).disc.extMap (euc2ProdToEuc4 (u,0)) := hDmap ⟨k,i⟩
        change discSelfInterSignSum P.orient (D ⟨k,i⟩).disc = 0
        unfold discSelfInterSignSum selfInterSignSum4D
        rw [he]
        exact B.cap_balance k i }
  exact ⟨E,hPw,hDlf,fun k i => hDmap ⟨k,i⟩⟩

end BalancedCaps

/-- Remaining first-layer geometric theorem. The input is the actual
height-two model with selected V3 geometric spheres, finite
triple-free cap preparations, and already constructed transverse
copies. The output is BKKPR 17.7's balanced separation, globally
relative to the old bodies, exact framed attachments and control. -/
def P1BHeight2CoreCapSeparationV3 : Prop :=
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
      (_hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hNlf : LocallyFinite N₀)
      (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
      (_Ctf : ∀ k, V3PreparedTripleFreeCaps (Cgen k))
      (Ncopy : OG.κ → Set M)
      (_hNcopy_sub : ∀ k, Ncopy k ⊆ N₀ k)
      (_hNcopy_foreign : ∀ k l, k ≠ l → Disjoint (Ncopy k) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hFactory : ∀ k, HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 (Ncopy k)),
      Nonempty (V3BalancedCoreCaps Q)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.V3BalancedCoreCaps.exists_separatedFrames
