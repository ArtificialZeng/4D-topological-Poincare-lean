import BetaCutCapTransport
import RGCBetaDirect

/-! Canonical R4 port of the accepted capped-layer supplier. The round-band,
finite shrinking, and cap transport lemmas are imported unchanged. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped OnePoint ContinuousMap
namespace Poincare4D.R10F
open BetaLocalization BetaCappedLayers ActualBetaDesignR4
/-- The sphere relation on finite points is exactly the β relation. -/
theorem sphereQR4_coe_eq {L : FiniteBranchingPlumbingTower.LevelTree}
    {D : PlacementContractR3.SBDefiningData L} (B : ActualBetaDesignR4.BetaPresentationR4 D)
    (w w' : B.Interior) :
    B.sphereQ (w : OnePoint B.Interior) = B.sphereQ (w' : OnePoint B.Interior) ↔
      B.q w.val = B.q w'.val := by
  constructor
  · intro h
    have he : B.sphereBetaLabel w = B.sphereBetaLabel w' := Quotient.exact h
    exact OnePoint.coe_injective he
  · intro h
    apply Quotient.sound
    change ((B.q w.val : B.Space) : OnePoint B.Space) = (B.q w'.val : OnePoint B.Space)
    rw [h]

/-- The accepted marked-cut construction with the canonical R4 quotient definitions. -/
theorem cappedLayersR4_of_sphereControl
    {L : FiniteBranchingPlumbingTower.LevelTree}
    {D : PlacementContractR3.SBDefiningData L}
    (B : ActualBetaDesignR4.BetaPresentationR4 D) {Y : Type} [MetricSpace Y]
    (r : B.Space ≃ₜ Y) (X : Type) [MetricSpace X] (m : X ≃ₜ D.Retained) (q : C(X,Y))
    (hq : ∀ x, q x = ActualBetaDesignR4.realizedBetaMapR4 B r (m x))
    (hc : InteriorConditions q (m ⁻¹' B.Interior))
    (hB : ActualBetaDesignR4.betaSphereControlTargetR4 B) :
    Nonempty (InteriorLayers q (m ⁻¹' B.Interior) (m ⁻¹' range B.collar)) := by
  classical
  obtain ⟨s,t,hnull,hND,C,hC,hreg,hinf,hcol⟩ := hB
  set F := ActualBetaDesignR4.betaSphereMapR4 B s t with hFdef
  have hFapp : ∀ z, F z = t (B.sphereQ (s.symm z)) := fun _ => rfl
  set U : Set X := m ⁻¹' B.Interior with hUdef
  set ps : DiagramSphere := s ∞ with hps
  set pt : DiagramSphere := F ps with hpt
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨z,rfl⟩ := t.surjective y
    obtain ⟨w,rfl⟩ := Quotient.mk_surjective z
    exact ⟨s w,by simp [hFapp,ActualBetaDesignR4.BetaPresentationR4.sphereQ]⟩
  have hfib0 : ∀ z, F z = pt → z = ps := by
    intro z hz
    rw [hpt,hFapp,hFapp,s.symm_apply_apply] at hz
    have := B.sphere_infty_singleton (t.injective hz)
    rw [hps, ← this, s.apply_symm_apply]
  have hfib : F ⁻¹' {pt}ᶜ = {ps}ᶜ := by
    ext z
    simp only [mem_preimage,mem_compl_iff,mem_singleton_iff]
    exact ⟨fun h hz => h (by rw [hz]),fun h hz => h (hfib0 z hz)⟩
  -- source identification U ≃ S⁴ ∖ {ps}
  let a1 : ↥U ≃ₜ ↥B.Interior := m.subtype (fun _ => Iff.rfl)
  let a2 : ↥B.Interior ≃ₜ ↥({∞}ᶜ : Set (OnePoint B.Interior)) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr OnePoint.compl_infty.symm)
  let a3 : ↥({∞}ᶜ : Set (OnePoint B.Interior)) ≃ₜ ↥({ps}ᶜ : Set DiagramSphere) :=
    s.subtype (fun x => by simp [hps,s.injective.eq_iff])
  let a : ↥U ≃ₜ ↥({ps}ᶜ : Set DiagramSphere) := a1.trans (a2.trans a3)
  have ha : ∀ x : ↥U, (a x : DiagramSphere) =
      s ((⟨m x,x.2⟩ : B.Interior) : OnePoint B.Interior) := fun _ => rfl
  -- target identification via the two quotient maps
  let g := interiorMap q U
  have hg : IsQuotientMap g := interiorMap_quotient q U hc
  have hFq : IsQuotientMap F := F.continuous.isClosedMap.isQuotientMap F.continuous hsurj
  let Fp := fun z : ↥({ps}ᶜ : Set DiagramSphere) =>
      (⟨F z, (hfib.symm ▸ z.2 : (z : DiagramSphere) ∈ F ⁻¹' {pt}ᶜ)⟩ : ↥({pt}ᶜ : Set DiagramSphere))
  have hFp : IsQuotientMap Fp := punctured_quotient F hFq ps pt hfib
  have hh : IsQuotientMap (Fp ∘ a) := hFp.comp a.isQuotientMap
  have hFa : ∀ x : ↥U, F (a x) = t (B.sphereQ ((⟨m x,x.2⟩ : B.Interior) : OnePoint B.Interior)) := by
    intro x; rw [hFapp,ha,s.symm_apply_apply]
  have hqx : ∀ x : ↥U, q x = r (B.q (m x)) := fun x => hq x
  have hfibs : ∀ x y, g x = g y ↔ (Fp ∘ a) x = (Fp ∘ a) y := by
    intro x y
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change q x = q y ↔ F (a x) = F (a y)
    rw [hqx,hqx,hFa,hFa,r.injective.eq_iff,t.injective.eq_iff,sphereQR4_coe_eq]
  obtain ⟨e,he⟩ := quotient_homeomorph g hg (Fp ∘ a) hh hfibs
  have hcomm : ∀ x : ↥U, (e (g x) : DiagramSphere) = F (a x) := fun x => by rw [he x]; rfl
  -- stereographic coordinates at pt
  let φ := stereo pt
  let ψ0 : ↥({pt}ᶜ : Set DiagramSphere) ≃ₜ E4 :=
    (Homeomorph.setCongr (stereographic'_source pt).symm).trans
      (φ.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target pt)).trans (Homeomorph.Set.univ E4)))
  have hψ0 : ∀ z, ψ0 z = φ z := fun _ => rfl
  let ψ : ↥(q '' U) ≃ₜ E4 := e.trans ψ0
  -- regular radii
  let N : Set ℝ := (fun y => ‖φ y‖) '' SingularValues F
  have hN : N.Countable := (BetaSphereBridge.beta_countable_of_finite_large _ hnull).image _
  choose ρ hρN hρ1 hρ2 using exists_radius N hN
  let G := LayerCover.comap (roundCover ρ hρ1 hρ2) ψ
  let js : ↥U → DiagramSphere := fun x => (a x : DiagramSphere)
  let jt : ↥(q '' U) → DiagramSphere := fun y => (e y : DiagramSphere)
  have hjs : IsEmbedding js := IsEmbedding.subtypeVal.comp a.isEmbedding
  have hjt : IsEmbedding jt := IsEmbedding.subtypeVal.comp e.isEmbedding
  have jt_ne : ∀ y, jt y ≠ pt := fun y => (e y).2
  have js_ne : ∀ x, js x ≠ ps := fun x => (a x).2
  have hband : ∀ n y, y ∈ G.band n ↔ jt y ∈ piece pt (closedShell (lo ρ n) (ρ n)) := by
    intro n y
    rw [mem_piece]
    exact ⟨fun h => ⟨jt_ne y,h⟩,fun h => h.2⟩
  have hwall : ∀ n, ∀ y ∈ SingularValues F,
      ‖φ y‖ ≠ lo ρ n ∧ ‖φ y‖ ≠ ρ n := by
    intro n y hy
    have hyN : ‖φ y‖ ∈ N := ⟨y,hy,rfl⟩
    refine ⟨?_,fun h => hρN n (h ▸ hyN)⟩
    cases n with
    | zero => intro h; simp only [lo] at h; linarith [norm_nonneg (φ y)]
    | succ k => intro h; simp only [lo] at h; exact hρN k (h ▸ hyN)
  have layer : ∀ n, CappedLayer F (piece pt (closedShell (lo ρ n) (ρ n))) ∅
      (F ⁻¹' (C ∪ walls pt (lo ρ n) (ρ n))) := fun n =>
    Classical.choice (stereo_band_layer F hsurj hnull hND C hC hreg pt hinf (lo ρ n) (ρ n)
      (lo_lt ρ hρ1 hρ2 n) (by linarith [hρ1 n, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (hwall n))
  refine ⟨⟨G,fun n => capTransport g (G.band n) (G.wall n) (Subtype.val ⁻¹' (m ⁻¹' range B.collar))
    F _ ∅ _ (layer n) js hjs jt hjt hcomm ?_ ?_ ?_⟩⟩
  · ext z
    constructor
    · rintro ⟨y,hy,rfl⟩; exact (hband n y).1 hy
    · intro hz
      have hz' : z ≠ pt := ((mem_piece _ _ _).1 hz).1
      refine ⟨e.symm ⟨z,hz'⟩,?_,?_⟩
      · rw [hband]; change ((e (e.symm ⟨z,hz'⟩)) : DiagramSphere) ∈ _; rw [e.apply_symm_apply]; exact hz
      · change ((e (e.symm ⟨z,hz'⟩)) : DiagramSphere) = z; rw [e.apply_symm_apply]
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change F (a x : DiagramSphere) ∈ piece pt (closedShell (lo ρ n) (ρ n))
      rw [← hcomm]; exact (hband n _).1 hx
    · intro hz
      have hz' : z ≠ ps := by
        intro h; rw [h] at hz; exact ((mem_piece _ _ _).1 hz).1 rfl
      refine ⟨a.symm ⟨z,hz'⟩,?_,?_⟩
      · change g (a.symm ⟨z,hz'⟩) ∈ G.band n
        rw [hband]
        change (e (g (a.symm ⟨z,hz'⟩)) : DiagramSphere) ∈ _
        rw [hcomm,a.apply_symm_apply]; exact hz
      · change ((a (a.symm ⟨z,hz'⟩)) : DiagramSphere) = z; rw [a.apply_symm_apply]
  · intro x _ hx
    left
    change F (a x) ∈ C ∪ walls pt (lo ρ n) (ρ n)
    rcases hx with hx | hx
    · left
      rw [hFa]
      have := hcol ⟨m x,x.2⟩ hx
      rwa [hFapp,s.symm_apply_apply] at this
    · right
      rw [← hcomm]
      apply mem_walls pt _ _ (lo_lt ρ hρ1 hρ2 n) _ (jt_ne _)
      exact hx


theorem betaRecognitionR4_of_sphereControl
    {L : FiniteBranchingPlumbingTower.LevelTree}
    {D : PlacementContractR3.SBDefiningData L}
    (B : BetaPresentationR4 D) {Y : Type} [MetricSpace Y]
    (r : B.Space ≃ₜ Y) (X : Type) [MetricSpace X] (m : X ≃ₜ D.Retained)
    (g : BetaInteriorGeometryR4 B) (hB : betaSphereControlTargetR4 B) :
    actualBetaRecognitionTargetR4 B r := by
  let q : C(X, Y) := (realizedBetaMapR4 B r).comp ⟨m, m.continuous⟩
  have hq : ∀ x, q x = realizedBetaMapR4 B r (m x) := fun _ => rfl
  have hc := (geometry_iff_interiorConditions_r4 B r m q hq).mp g
  obtain ⟨layers⟩ := cappedLayersR4_of_sphereControl B r X m q hq hc hB
  exact actualBetaRecognition_of_layers_r4 B r X m q hq hc layers

end Poincare4D.R10F
