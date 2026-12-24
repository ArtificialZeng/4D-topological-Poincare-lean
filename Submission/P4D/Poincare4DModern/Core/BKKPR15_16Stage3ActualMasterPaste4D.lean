import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualMasterLocal4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AssembleMovingSphere4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PatchTripleAndExternal4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MovingStripOldLabels4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Actual master move to the next balanced state

The selected local full-guide model output contains the exact original
and foreign surface labels. The smooth sphere replacement, all signed
intersection transport, distinguished flags, global triple exclusion,
fixed envelope and exact mixed endpoint deletion are assembled here.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι τ : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S} {k : D.κ} {β : τ → Euc 2 → M}
  {L C₀ : Set M}

/-- Strict rectangle membership gives a genuine open chart neighborhood. -/
private lemma strict_stage3MoveRect_interior {t s : ℝ} {p : Euc 2}
    (h0 : |p 0| < t) (h1 : |p 1| < s) :
    p ∈ interior (stage3MoveRect t s) := by
  let O : Set (Euc 2) := {q | |q 0| < t ∧ |q 1| < s}
  have hO : IsOpen O :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hO.mem_nhds ⟨h0,h1⟩)
    (fun q hq => ⟨hq.1.le,hq.2.le⟩))

set_option maxHeartbeats 1200000 in
/-- The entire actual next-state proof from a constructed local master
output. The still-pending W geometry is dealt with separately, using
the very same foreign source tags. -/
theorem Stage3ActualMasterLocalOutput.exists_next_balanced_state
    (R : Stage3ActualMasterLocalOutput D k β L C₀)
    (E : ι → Set M) (hEsmall : ∀ i, HasControlDiameter r δ (E i))
    (hElf : LocallyFinite E) (hEold : ∀ i, Stage3InitialCarrier S i ⊆ E i)
    (hEcarrier : R.carrier ⊆ E (D.pair k).sphere) :
    let j₀ := (D.pair k).sphere
    let i₀ := (D.pair k).disc
    let a := ((D.pair k).discPoint true,(D.pair k).spherePoint true)
    let b := ((D.pair k).discPoint false,(D.pair k).spherePoint false)
    let PG := stage3MoveRect R.t R.s
    let A := D.sphereStripParam k '' PG
    ∃ (Gm : CInfFramedSphere M K) (V : Stage2BalancedDETData P δ),
      (∀ p ∈ PG, Gm.core (D.sphereStripParam k p) = stage3MovedCore R.moved p) ∧
      (∀ y ∉ A, Gm.core y = (S.G₁ j₀).core y) ∧
      (∀ y ∉ A, sphereLocalCoreMap4D Gm y =ᶠ[𝓝 (sphereLocalCoord4D y)]
        sphereLocalCoreMap4D (S.G₁ j₀) y) ∧
      (∀ i, V.F₁ i = S.F₁ i) ∧ V.G₁ = S.replaceSphereFamily j₀ Gm ∧
      (∀ i, (V.diag_dual_pt i).1 = (S.diag_dual_pt i).1) ∧
      (∀ i j, V.excessMixed i j = S.excessMixed i j \ p1aMixedCut i₀ j₀ i j a b) ∧
      (∀ i, Stage3InitialCarrier V i ⊆ E i) ∧
      ∀ i, CoreEditSupported (S.G₁ i).core (V.G₁ i).core R.carrier := by
  classical
  let j₀ := (D.pair k).sphere
  let i₀ := (D.pair k).disc
  let a := ((D.pair k).discPoint true,(D.pair k).spherePoint true)
  let b := ((D.pair k).discPoint false,(D.pair k).spherePoint false)
  let PG := stage3MoveRect R.t R.s
  let A := D.sphereStripParam k '' PG
  let φ := D.sphereStripHomeomorph k
  let G := S.G₁ j₀
  let f := stage3MovedCore R.moved
  have hφcd : ContDiff ℝ ∞ φ := (D.sphereStripBase_regular k).1
  have hφinv : ContDiff ℝ ∞ φ.symm := D.sphereStripInv_smooth k
  have hφbij : ∀ q, Function.Bijective (fderiv ℝ (φ : Euc 2 → Euc 2) q) :=
    (D.sphereStripBase_regular k).2
  have hflip : flipEuc2 false = id := by funext q; ext i; fin_cases i <;> simp [flipEuc2]
  obtain ⟨Gm,hGb,hGpatch,_,hGcoreoff,hGrange,hGgerm,_⟩ :=
    replaceSphereByMovedPatch4D G (S.G₁_bij j₀) (D.sphereNorth k) φ
      hφcd hφinv R.tPos R.sGt R.etaPos R.etaLe R.UPOpen R.rectSub R.UCOpen R.rectBdrySub
      (R.carrierFixed.mono_right Set.subset_union_left)
      R.HSmooth R.HOne
      (fun a ha z hz => by
        rw [R.HZero a ha z hz]
        simp only [Stage3MixedWhitneyArcs.sphereStripMap,hflip,id_eq,
          euc4ToEuc2Prod_euc2ProdToEuc4]
        rfl)
      (fun a z hz => by
        rw [R.HCollar a z hz]
        simp only [Stage3MixedWhitneyArcs.sphereStripMap,hflip,id_eq,
          euc4ToEuc2Prod_euc2ProdToEuc4]
        rfl)
      R.movedRegular R.movedCarrier
  have hCore (p : Euc 2) (hp : p ∈ PG) : Gm.core (D.sphereStripParam k p) = f p := by
    have he := hGpatch p hp (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2)
    change Gm.core (D.sphereStripParam k p) = _ at he
    have hz : (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (p,0) := by
      ext i; fin_cases i <;> rfl
    exact he.trans (congrArg R.moved hz).symm
  have hOld (x : SphereS2) (hx : x ∉ A) :
      x.1 ∉ (fun p => sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus (φ p))) '' PG := by
    rintro ⟨p,hp,he⟩
    exact hx ⟨p,hp,Subtype.ext he⟩
  have hOut (x : SphereS2) (hx : x ∉ A) : Gm.core x = G.core x := hGcoreoff x (hOld x hx)
  have hGerm (x : SphereS2) (hx : x ∉ A) :
      sphereLocalCoreMap4D Gm x =ᶠ[𝓝 (sphereLocalCoord4D x)] sphereLocalCoreMap4D G x :=
    hGgerm x (hOld x hx)
  let Vg := S.replaceSphereFamily j₀ Gm
  have hVself : Vg j₀ = Gm := S.replaceSphereFamily_self j₀ Gm
  have hStationary (i : ι) (u : SphereS2) (ho : ¬(i = j₀ ∧ u ∈ A)) :
      (Vg i).core u = (S.G₁ i).core u := by
    by_cases hi : i = j₀
    · subst i; rw [hVself]; exact hOut _ (fun h => ho ⟨rfl,h⟩)
    · change (S.replaceSphereFamily j₀ Gm i).core u = _
      rw [S.replaceSphereFamily_ne j₀ Gm i hi]
  have hCore' (p : Euc 2) (hp : p ∈ PG) :
      f p = (Vg j₀).core (p1aSphereStripSource (D.sphereNorth k) φ p) := by
    rw [hVself]
    exact (hCore p hp).symm
  let ext (l : Fin R.nOrig) := R.extSurf (Fin.castAdd R.nForeign l)
  let dom (l : Fin R.nOrig) := R.extDom (Fin.castAdd R.nForeign l)
  have hExtMap (l : Fin R.nOrig) (y : Euc 2) (hy : y ∈ dom l) :
      ext l y = sphereLocalCoreMap4D (Vg (R.index l)) (R.anchor l) y := by
    rw [show ext l = sphereLocalCoreMap4D (S.G₁ (R.index l)) (R.anchor l) from R.origMap l]
    rw [p1aSphereChartSource_core,p1aSphereChartSource_core]
    exact (hStationary (R.index l) _ (R.origStationary l y hy)).symm
  have hExtInt (l : Fin R.nOrig) (p : Euc 2) (hp : p ∈ PG) (y : Euc 2) (hy : y ∈ dom l)
      (he : f p = ext l y) : p ∈ interior PG ∧ y ∈ interior (dom l) := by
    obtain ⟨h0,h1,hyint⟩ := R.extInterior (Fin.castAdd R.nForeign l) p hp y hy he
    exact ⟨strict_stage3MoveRect_interior h0 h1,hyint⟩
  have hNoExt (p : Euc 2) (hp : p ∈ PG) (l l' : Fin R.nOrig)
      (y : Euc 2) (hy : y ∈ dom l) (y' : Euc 2) (hy' : y' ∈ dom l')
      (hne : l ≠ l' ∨ y ≠ y') (he : f p = ext l y) : f p ≠ ext l' y' :=
    R.noExtExt p hp (Fin.castAdd R.nForeign l) (Fin.castAdd R.nForeign l') y hy y' hy'
      (hne.imp (fun h he => h (Fin.ext (congrArg (fun z : Fin (R.nOrig+R.nForeign) => z.val) he))) id) he
  have hBoth : IsAlgebraicallyBalanced (p1aGGMovingBoth Vg j₀ A j₀ j₀)
      (ggLocalSign (P := P) Vg j₀ j₀) :=
    p1a_gg_moving_both_of_model Vg j₀ (D.sphereNorth k) φ φ.injective hφcd hφbij PG f hCore'
      (fun p q hp hq hn he => by
        obtain ⟨hpI,hqI⟩ := R.selfInterior p hp q hq hn he
        exact ⟨strict_stage3MoveRect_interior hpI.1 hpI.2,strict_stage3MoveRect_interior hqI.1 hqI.2⟩)
      R.selfBalance
  have hLeft (j : ι) : IsAlgebraicallyBalanced (p1aGGMovingLeft Vg j₀ A j₀ j)
      (ggLocalSign (P := P) Vg j₀ j) := by
    let J := Finset.univ.filter (fun l : Fin R.nOrig => R.index l = j)
    refine p1a_gg_moving_left_of_model Vg j₀ j (D.sphereNorth k) φ φ.injective hφcd hφbij
      PG f hCore' J R.anchor ext dom ?_ ?_ hExtInt ?_ ?_ hNoExt
    · intro l hl y hy
      have hj := (Finset.mem_filter.mp hl).2
      simpa only [hj] using hExtMap l y hy
    · intro l hl p hp y hy he
      have hj := (Finset.mem_filter.mp hl).2
      change ¬ (j = j₀ ∧ stage3TaggedSphereParam (R.anchor l) y ∈ A)
      rw [← hj]
      exact R.origStationary l y hy
    · intro l
      exact R.externalBalance (Fin.castAdd R.nForeign l)
    · intro z hz
      obtain ⟨p,hp,hpz⟩ := hz.2.1.2
      have he : f p = (Vg j).core z.2 := by
        rw [hCore' p hp,hpz]
        exact hz.1.2
      have he' : f p = (S.G₁ j).core z.2 := he.trans (hStationary j z.2 hz.2.2)
      obtain ⟨l,y,hy,hi,hu,hext⟩ := R.origCover p hp j z.2 hz.2.2 he'
      exact ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ l,hi⟩,p,hp,y,hy,hext,Prod.ext hpz hu⟩
  let moveTag (p : Euc 2) : SheetDom ι := Sum.inr (j₀,D.sphereStripParam k p)
  let liftTag (l : Fin R.nOrig) (y : Euc 2) : SheetDom ι :=
    Sum.inr (R.index l,stage3TaggedSphereParam (R.anchor l) y)
  have hMoveInj : Function.Injective moveTag := by
    intro p q h
    exact p1aSphereStripSource_injective (D.sphereNorth k) φ.injective
      (congrArg Prod.snd (Sum.inr.inj h))
  have hNewEq (p : Euc 2) (hp : p ∈ PG) :
      sheetCore S.F₁ Vg (moveTag p) = f p := (hCore' p hp).symm
  have hOutside (x : SheetDom ι) (hx : x ∉ moveTag '' PG) :
      sheetCore S.F₁ Vg x = sheetCore S.F₁ S.G₁ x := by
    rcases x with ⟨i,p⟩|⟨i,u⟩
    · rfl
    · apply hStationary
      rintro ⟨rfl,⟨q,hq,rfl⟩⟩
      exact hx ⟨q,hq,rfl⟩
  have hCover (p : Euc 2) (hp : p ∈ PG) (x : SheetDom ι) (hx : x ∉ moveTag '' PG)
      (he : sheetCore S.F₁ Vg x = f p) :
      ∃ l y, y ∈ dom l ∧ liftTag l y = x ∧ f p = ext l y := by
    have he' := he.symm.trans (hOutside x hx)
    rcases x with ⟨i,q⟩|⟨i,u⟩
    · exact (R.noF p hp i q he').elim
    · have ho : ¬(i = j₀ ∧ u ∈ A) := by
        rintro ⟨rfl,⟨q,hq,rfl⟩⟩
        exact hx ⟨q,hq,rfl⟩
      obtain ⟨l,y,hy,hi,hu,hext⟩ := R.origCover p hp i u ho he'
      exact ⟨l,y,hy,congrArg Sum.inr (Prod.ext hi hu),hext⟩
  have hTriple := p1a_no_triple_of_exact_patch (sheetCore S.F₁ S.G₁) (sheetCore S.F₁ Vg)
    PG moveTag f hMoveInj hNewEq hOutside S.no_triple ext dom liftTag hCover R.noSelfTriple
    (fun p hp q hq hn he l y hy => R.noSelfExt p hp q hq hn he (Fin.castAdd R.nForeign l) y hy)
    hNoExt
  obtain ⟨ha,hb,haA,hbA,hapos,hbneg,holdFG,holdGG⟩ :=
    D.movingPatch_old_labels k R.tPos R.sGt R.tGuide R.sGuide
  have hNewFG (i : ι) (x : ClosedD2) (u : SphereS2) (hu : u ∈ A) : (S.F₁ i).core x ≠ Gm.core u := by
    obtain ⟨p,hp,rfl⟩ := hu
    rw [hCore p hp]
    exact (R.noF p hp i x).symm
  have hOldCarrier : G.core '' A ⊆ R.carrier := by
    rintro z ⟨u,⟨p,hp,rfl⟩,rfl⟩
    exact R.oldCoreCarrier p hp
  have hNewCarrier : Gm.core '' A ⊆ R.carrier := by
    rintro z ⟨u,⟨p,hp,rfl⟩,rfl⟩
    rw [hCore p hp]
    apply R.movedCarrier
    · exact hp.1
    · exact hp.2
    · have hz : (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (p,0) := by
        ext i; fin_cases i <;> rfl
      rw [hz,euc4ToEuc2Prod_euc2ProdToEuc4]
      simp
  obtain ⟨V,hVF,hVG,hVD,hVX,hVC,hVS⟩ := S.exists_after_moving_sphere_patch j₀ i₀ Gm A a b
    ha hb haA hbA hapos hbneg holdFG hNewFG holdGG hOut hGerm hGb
    R.carrier E (R.carrierFixed.mono_right Set.subset_union_right) hEsmall hElf hEold hEcarrier
    hGrange hOldCarrier hNewCarrier hLeft hBoth hTriple
  exact ⟨Gm,V,hCore,hOut,hGerm,hVF,hVG,hVD,hVX,hVC,hVS⟩

end
#print axioms Stage3ActualMasterLocalOutput.exists_next_balanced_state
end Poincare4DModern.Core
