import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingPairBookkeeping4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ClearGuidingStrips4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Stable, fixed narrow guide rectangles on the actually selected original
sources, and exact restriction/rebasing of the original paired arc
system on the pending labels of any edited family.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-- The normalized rectangle shrinking theorem applied in the actual
raw horizontal coordinates of the selected arc chart. -/
theorem stage3_exists_raw_rect_around_arc {M : Type*} [TopologicalSpace M]
    {f : Euc 2 → M} (hf : Continuous f) {Z : Set M} (hZ : IsClosed Z)
    (y : ℝ) (h : ∀ t : unitInterval, f (Stage3MixedWhitneyArcs.stripLine y t) ∉ Z) :
    ∃ d > 0, ∀ u : Euc 2, |u 0| ≤ 1/4+d → |u 1-y| ≤ d → f u ∉ Z := by
  let A (q : Euc 2) : Euc 2 := WithLp.toLp 2 ![q 0/4,y+q 1]
  have hA : Continuous A :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.div_const 4
      · exact continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous)
  have haxis (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
      A (WithLp.toLp 2 ![s,(0:ℝ)]) =
        Stage3MixedWhitneyArcs.stripLine y (Stage3MixedWhitneyArcs.stripClock s hs) := by
    ext i
    fin_cases i
    · change s/4 = -(1/4:ℝ)+(s+1)/2/2
      ring
    · simp [A,Stage3MixedWhitneyArcs.stripLine]
  obtain ⟨b,hb,hbcover⟩ := stage3_exists_rect_around_arc (hf.comp hA) hZ
    (fun s hs => by change f (A _) ∉ Z; rw [haxis s hs]; exact h _)
  refine ⟨b/4,by positivity,?_⟩
  intro u hu₀ hu₁
  let q : Euc 2 := WithLp.toLp 2 ![4*u 0,u 1-y]
  have hq₀ : |q 0| ≤ 1+b := by
    change |4*u 0| ≤ _
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  have hq₁ : |q 1| ≤ b := by change |u 1-y| ≤ _; linarith
  have heq : A q = u := by ext j; fin_cases j <;> simp [A,q] <;> ring
  have hh := hbcover q hq₀ hq₁
  change f (A q) ∉ Z at hh
  rwa [heq] at hh

section Rebase
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

/-- Actual source point in the original raw sphere parameter chart. -/
def rawSphereParam (k : D.κ) (u : Euc 2) : SphereS2 :=
  ⟨sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus (D.sphereRadius k • D.sphereMap k u)),
    sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩

theorem rawSphereParam_continuous (k : D.κ) : Continuous (D.rawSphereParam k) := by
  refine Continuous.subtype_mk ?_ _
  have hconst : Continuous (fun _ : Euc 2 => D.sphereRadius k) := continuous_const
  have hmap : Continuous (fun q : Euc 2 => D.sphereMap k q) := (D.sphereMap k).continuous
  have hg : Continuous (fun q : Euc 2 => D.sphereRadius k • D.sphereMap k q) := hconst.smul hmap
  exact (continuous_sphereReflectTo (D.sphereNorth k)).comp
    (contDiff_sphereS2HemispherePlus.continuous.comp hg)

/-- Fix positive widths of the actual source rectangles inside the
prescribed isolated open guide neighborhoods. These widths are chosen
once, before the locally finite iteration. -/
theorem exists_protected_source_margins {N : D.κ → Set M}
    (hN : ∀ k, D.image k ⊆ interior (N k)) :
    ∃ dm gm : D.κ → ℝ,
      (∀ k, 0 < dm k ∧ dm k ≤ D.discMargin k) ∧
      (∀ k, 0 < gm k ∧ gm k ≤ D.sphereMargin k) ∧
      (∀ k (u : Euc 2), |u 0| ≤ 1/4+dm k → |u 1-D.discY k| ≤ dm k →
        discCoreMap4D (S.F₁ (D.pair k).disc) (D.discMap k u) ∈ interior (N k)) ∧
      (∀ k (u : Euc 2), |u 0| ≤ 1/4+gm k → |u 1-D.sphereY k| ≤ gm k →
        (S.G₁ (D.pair k).sphere).core (D.rawSphereParam k u) ∈ interior (N k)) := by
  have hDisc (k : D.κ) : ∃ d > 0, ∀ u : Euc 2, |u 0| ≤ 1/4+d → |u 1-D.discY k| ≤ d →
      discCoreMap4D (S.F₁ (D.pair k).disc) (D.discMap k u) ∈ interior (N k) := by
    let f := discCoreMap4D (S.F₁ (D.pair k).disc) ∘ D.discMap k
    have hf : Continuous f := (S.F₁ (D.pair k).disc).contMDiff_extMap.continuous.comp
      ((continuous_euc2ProdToEuc4.comp ((D.discMap k).continuous.prodMk continuous_const)))
    have hh (t : unitInterval) : f (stripLine (D.discY k) t) ∉ (interior (N k))ᶜ := by
      have he : f (stripLine (D.discY k) t) = D.discArc k t :=
        discCoreMap4D_eq_core _ (D.α k t)
      rw [he]
      exact fun h => h (hN k (Or.inl ⟨t,rfl⟩))
    obtain ⟨d,hd,hf⟩ := stage3_exists_raw_rect_around_arc hf isOpen_interior.isClosed_compl _ hh
    exact ⟨d,hd,fun q h0 h1 => not_not.mp (hf q h0 h1)⟩
  have hSphere (k : D.κ) : ∃ d > 0, ∀ u : Euc 2, |u 0| ≤ 1/4+d → |u 1-D.sphereY k| ≤ d →
      (S.G₁ (D.pair k).sphere).core (D.rawSphereParam k u) ∈ interior (N k) := by
    let f := (S.G₁ (D.pair k).sphere).core ∘ D.rawSphereParam k
    have hf : Continuous f := (S.G₁ (D.pair k).sphere).core.continuous.comp (D.rawSphereParam_continuous k)
    have hh (t : unitInterval) : f (stripLine (D.sphereY k) t) ∉ (interior (N k))ᶜ := by
      change D.sphereArc k t ∉ (interior (N k))ᶜ
      exact fun h => h (hN k (Or.inr ⟨t,rfl⟩))
    obtain ⟨d,hd,hf⟩ := stage3_exists_raw_rect_around_arc hf isOpen_interior.isClosed_compl _ hh
    exact ⟨d,hd,fun q h0 h1 => not_not.mp (hf q h0 h1)⟩
  choose a ha hA using hDisc
  choose b hb hB using hSphere
  let dm k := min (a k) (D.discMargin k)
  let gm k := min (b k) (D.sphereMargin k)
  exact ⟨dm,gm,fun k => ⟨lt_min (ha k) (D.discMargin_pos k),min_le_right _ _⟩,
    fun k => ⟨lt_min (hb k) (D.sphereMargin_pos k),min_le_right _ _⟩,
    fun k u h0 h1 => hA k u (by linarith [min_le_left (a k) (D.discMargin k)]) (h1.trans (min_le_left _ _)),
    fun k u h0 h1 => hB k u (by linarith [min_le_left (b k) (D.sphereMargin k)]) (h1.trans (min_le_left _ _))⟩

/-- On every pending label, preserve its old two source endpoints and
all raw charts. No new pairing is chosen. The new widths may be the
fixed smaller widths of the originally protected rectangles. -/
def rebasePending (V : Stage2BalancedDETData P δ')
    (L : Set D.κ) (dm gm : D.κ → ℝ)
    (hdm : ∀ k, 0 < dm k ∧ dm k ≤ D.discMargin k)
    (hgm : ∀ k, 0 < gm k ∧ gm k ≤ D.sphereMargin k)
    (hdiag : ∀ i, (V.diag_dual_pt i).1 = (S.diag_dual_pt i).1)
    (hexact : ∀ i j, V.excessMixed i j = D.pendingMixed L i j)
    (hSign : ∀ k ∈ L, ∀ s, manifoldTransverseSign4D P.orient
      (discCoreMap4D (V.F₁ (D.pair k).disc))
      (sphereLocalCoreMap4D (V.G₁ (D.pair k).sphere) ((D.pair k).spherePoint s))
      ((D.pair k).discPoint s).1 (sphereLocalCoord4D ((D.pair k).spherePoint s)) = signToInt s)
    (hRectD : ∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+dm k → |u 1-D.discY k| ≤ dm k →
      D.discMap k u ∉ V.discCrossBad (D.pair k).disc)
    (hRectG : ∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+gm k → |u 1-D.sphereY k| ≤ gm k →
      D.rawSphereParam k u ∉ V.sphereCrossBad (D.pair k).sphere) : Stage3MixedWhitneyArcs V := by
  let pair (k : L) : Stage3CrossWhitneyPair V :=
    { disc := (D.pair k.1).disc
      sphere := (D.pair k.1).sphere
      discPoint := (D.pair k.1).discPoint
      spherePoint := (D.pair k.1).spherePoint
      same_image := fun s => by
        have hmem : ((D.pair k.1).discPoint s,(D.pair k.1).spherePoint s) ∈
            V.excessMixed (D.pair k.1).disc (D.pair k.1).sphere := by
          rw [hexact]
          exact ⟨k.1,k.2,rfl,rfl,⟨s,rfl⟩⟩
        exact hmem.1
      signed := hSign k.1 k.2
      disc_interior := (D.pair k.1).disc_interior
      disc_away_diag := fun s => by rw [hdiag]; exact (D.pair k.1).disc_away_diag s
      sphere_away_diag := fun s => by rw [hdiag]; exact (D.pair k.1).sphere_away_diag s }
  refine {
    κ := L
    pair := pair
    covers := ?_
    finiteDisc := fun i => (D.finiteDisc i).preimage Subtype.val_injective.injOn
    finiteSphere := fun i => (D.finiteSphere i).preimage Subtype.val_injective.injOn
    discMap := fun k => D.discMap k.1
    discY := fun k => D.discY k.1
    discMargin := fun k => dm k.1
    discMargin_pos := fun k => (hdm k.1).1
    discSmooth := fun k => D.discSmooth k.1
    discInverseSmooth := fun k => D.discInverseSmooth k.1
    discMap_fix := fun k => D.discMap_fix k.1
    discLo := fun k => D.discLo k.1
    discHi := fun k => D.discHi k.1
    discRect := ?_
    discMap_same := fun k l => D.discMap_same k.1 l.1
    discSep := ?_
    sphereMap := fun k => D.sphereMap k.1
    sphereNorth := fun k => D.sphereNorth k.1
    sphereRadius := fun k => D.sphereRadius k.1
    sphereY := fun k => D.sphereY k.1
    sphereMargin := fun k => gm k.1
    sphereRadius_pos := fun k => D.sphereRadius_pos k.1
    sphereMargin_pos := fun k => (hgm k.1).1
    sphereSmooth := fun k => D.sphereSmooth k.1
    sphereInverseSmooth := fun k => D.sphereInverseSmooth k.1
    sphereMap_fix := fun k => D.sphereMap_fix k.1
    sphereLo := fun k => D.sphereLo k.1
    sphereHi := fun k => D.sphereHi k.1
    sphereRect := fun k => hRectG k.1 k.2
    sphereMap_same := fun k l => D.sphereMap_same k.1 l.1
    sphereSep := ?_ }
  · intro i j x u h hne
    have hp : (x,u) ∈ V.excessMixed i j := ⟨h,hne⟩
    rw [hexact] at hp
    obtain ⟨k,hk,hi,hj,⟨s,hs⟩⟩ := hp
    have hd : (D.pair k).discPoint s = x := congrArg (fun z : ClosedD2 × SphereS2 => z.1) hs
    have hg : (D.pair k).spherePoint s = u := congrArg (fun z : ClosedD2 × SphereS2 => z.2) hs
    exact ⟨⟨k,hk⟩,s,Prod.ext hi hd,Prod.ext hj hg⟩
  · intro k u h0 h1
    exact ⟨(D.discRect k.1 u (by linarith [(hdm k.1).2]) (h1.trans (hdm k.1).2)).1,
      hRectD k.1 k.2 u h0 h1⟩
  · intro k l hne h
    have hne' : k.1 ≠ l.1 := fun he => hne (Subtype.ext he)
    have hh := D.discSep k.1 l.1 hne' h
    linarith [(hdm k.1).2]
  · intro k l hne h
    have hne' : k.1 ≠ l.1 := fun he => hne (Subtype.ext he)
    have hh := D.sphereSep k.1 l.1 hne' h
    linarith [(hgm k.1).2]

end Stage3MixedWhitneyArcs
end Rebase

#print axioms Stage3MixedWhitneyArcs.exists_protected_source_margins
#print axioms Stage3MixedWhitneyArcs.rebasePending

end Poincare4DModern.Core
