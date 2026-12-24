import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanActualLocalGuideSources4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyExtraProbes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FullMasterSourceClassification4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ThinCleanSupport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ForeignWhitneyPatches4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WholeBandWhitney4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual post-stationary-F-push local Whitney move. The original
sphere and foreign pending Whitney probes are selected from exact
source hits. A compact, protected-support clean state is formed and the
full-guide master is applied at widths smaller than the fixed broad
guides. Exact source interpretation and all local pair balances are
returned on this one actual selected move. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

def stage3MoveRect (t s : ℝ) : Set (Euc 2) :=
  {p | |p 0| ≤ t ∧ |p 1| ≤ s}

def stage3MovedCore {M : Type} (f : Euc4 → M) (p : Euc 2) : M :=
  f (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0])

section LocalMaster
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S) (k : D.κ)
  {τ : Type} (β : τ → Euc 2 → M)

/-- One fully selected local moved sphere patch, with the exact
original and foreign source charts used by its model move. -/
structure Stage3ActualMasterLocalOutput (L C₀ : Set M) where
  nOrig : ℕ
  nForeign : ℕ
  index : Fin nOrig → ι
  anchor : Fin nOrig → SphereS2
  foreignSource : Fin nForeign → τ × Euc 2
  foreignCenter : Fin nForeign → Euc 2
  foreignRadius : Fin nForeign → ℝ
  extSurf : Fin (nOrig+nForeign) → Euc 2 → M
  extDom : Fin (nOrig+nForeign) → Set (Euc 2)
  extSmooth : ∀ j, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (extSurf j)
  extCompact : ∀ j, IsCompact (extDom j)
  origMap : ∀ j, extSurf (Fin.castAdd nForeign j) =
    sphereLocalCoreMap4D (S.G₁ (index j)) (anchor j)
  foreignDom : ∀ j, extDom (Fin.natAdd nOrig j) = Metric.closedBall (foreignCenter j) (foreignRadius j)
  foreignDomInt : ∀ j, extDom (Fin.natAdd nOrig j) ⊆ parabLensInt2D
  foreignGerm : ∀ j y, y ∈ extDom (Fin.natAdd nOrig j) →
    extSurf (Fin.natAdd nOrig j) =ᶠ[𝓝 y] β (foreignSource j).1
  carrier : Set M
  carrierCompact : IsCompact carrier
  carrierSub : carrier ⊆ C₀
  carrierDisj : Disjoint carrier L
  carrierFixed : Disjoint carrier (K ∪ ⋃ i, Set.range (P.boundary i).map)
  t : ℝ
  s : ℝ
  eta : ℝ
  tPos : 0 < t
  sGt : 1 < s
  tGuide : t ≤ D.stripRadius k
  sGuide : s ≤ 1+D.stripRadius k
  etaPos : 0 < eta
  etaLe : eta ≤ 1
  UP : Set (Euc 2)
  UC : Set (Euc 2)
  UPOpen : IsOpen UP
  rectSub : stage3MoveRect t s ⊆ UP
  UCOpen : IsOpen UC
  rectBdrySub : {p : Euc 2 | (|p 0| = t ∧ |p 1| ≤ s) ∨ (|p 0| ≤ t ∧ |p 1| = s)} ⊆ UC
  moved : Euc4 → M
  H : ℝ → Euc4 → M
  movedSmooth : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ moved
    {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ UP}
  movedRegular : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t →
    |(euc4ToEuc2Prod z).1 1| ≤ s → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
    Function.Bijective (fderiv ℝ (chartAt Euc4 (moved z) ∘ moved) z)
  movedCollar : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ UP ∩ UC →
    moved z = D.sphereStripMap k (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      eta • smoothClamp2DR (3/2) (euc4ToEuc2Prod z).2))
  HSmooth : ContMDiffOn (𝓘(ℝ,ℝ × Euc4)) (𝓘(ℝ,Euc4)) ∞ (fun p : ℝ × Euc4 => H p.1 p.2)
    (Set.univ ×ˢ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ UP})
  HOne : ∀ a : ℝ, 1 ≤ a → ∀ z : Euc4, H a z = moved z
  HZero : ∀ a : ℝ, a ≤ 0 → ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ UP →
    H a z = D.sphereStripMap k (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      eta • smoothClamp2DR (3/2) (euc4ToEuc2Prod z).2))
  HCollar : ∀ a : ℝ, ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ UP ∩ UC →
    H a z = D.sphereStripMap k (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      eta • smoothClamp2DR (3/2) (euc4ToEuc2Prod z).2))
  movedCarrier : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t →
    |(euc4ToEuc2Prod z).1 1| ≤ s → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → moved z ∈ carrier
  oldCoreCarrier : ∀ p ∈ stage3MoveRect t s,
    (S.G₁ (D.pair k).sphere).core (D.sphereStripParam k p) ∈ carrier
  noF : ∀ p ∈ stage3MoveRect t s, ∀ i (x : ClosedD2),
    stage3MovedCore moved p ≠ (S.F₁ i).core x
  origStationary : ∀ j, ∀ y ∈ extDom (Fin.castAdd nForeign j),
    ¬(index j = (D.pair k).sphere ∧
      stage3TaggedSphereParam (anchor j) y ∈ D.sphereStripParam k '' stage3MoveRect t s)
  origCover : ∀ p ∈ stage3MoveRect t s, ∀ i (u : SphereS2),
    ¬(i=(D.pair k).sphere ∧ u∈D.sphereStripParam k '' stage3MoveRect t s) →
    stage3MovedCore moved p = (S.G₁ i).core u →
    ∃ j, ∃ y ∈ extDom (Fin.castAdd nForeign j),
      index j=i ∧ stage3TaggedSphereParam (anchor j) y=u ∧
      stage3MovedCore moved p=extSurf (Fin.castAdd nForeign j) y
  foreignCover : ∀ p ∈ stage3MoveRect t s, ∀ i y, y∈parabLens2D →
    stage3MovedCore moved p=β i y →
    ∃ j, (foreignSource j).1=i ∧ y∈extDom (Fin.natAdd nOrig j) ∧
      stage3MovedCore moved p=extSurf (Fin.natAdd nOrig j) y
  externalBalance : ∀ j,
    IsAlgebraicallyBalanced {py : Euc 2 × Euc 2 | py.1 ∈ stage3MoveRect t s ∧
        py.2∈extDom j ∧ stage3MovedCore moved py.1=extSurf j py.2}
      (fun py => manifoldTransverseSign4D P.orient (stage3MovedCore moved) (extSurf j) py.1 py.2)
  selfBalance :
    IsAlgebraicallyBalanced {pq : Euc 2 × Euc 2 | pq.1∈stage3MoveRect t s ∧
      pq.2∈stage3MoveRect t s ∧ pq.1≠pq.2 ∧ stage3MovedCore moved pq.1=stage3MovedCore moved pq.2}
      (fun pq => manifoldTransverseSign4D P.orient (stage3MovedCore moved) (stage3MovedCore moved) pq.1 pq.2)
  noSelfTriple : ∀ p₁∈stage3MoveRect t s, ∀ p₂∈stage3MoveRect t s, ∀ p₃∈stage3MoveRect t s,
    p₁≠p₂ → p₁≠p₃ → p₂≠p₃ → stage3MovedCore moved p₁=stage3MovedCore moved p₂ →
      stage3MovedCore moved p₁≠stage3MovedCore moved p₃
  noSelfExt : ∀ p₁∈stage3MoveRect t s, ∀ p₂∈stage3MoveRect t s, p₁≠p₂ →
    stage3MovedCore moved p₁=stage3MovedCore moved p₂ →
    ∀ j, ∀ y∈extDom j, stage3MovedCore moved p₁≠extSurf j y
  noExtExt : ∀ p∈stage3MoveRect t s, ∀ j₁ j₂, ∀ y₁∈extDom j₁, ∀ y₂∈extDom j₂,
    (j₁≠j₂ ∨ y₁≠y₂) → stage3MovedCore moved p=extSurf j₁ y₁ →
    stage3MovedCore moved p≠extSurf j₂ y₂
  extInterior : ∀ j p, p∈stage3MoveRect t s → ∀ y∈extDom j,
    stage3MovedCore moved p=extSurf j y → |p 0|<t ∧ |p 1|<s ∧ y∈interior (extDom j)
  selfInterior : ∀ p∈stage3MoveRect t s, ∀ q∈stage3MoveRect t s, p≠q →
    stage3MovedCore moved p=stage3MovedCore moved q →
    (|p 0|<t ∧ |p 1|<s) ∧ (|q 0|<t ∧ |q 1|<s)

/-- Perform the actual local moving-sphere step on a geometrically
prepared active W after its stationary disc hits are cleared. The
choice of ext charts and the control/cancellation widths is internal. -/
theorem exists_stage3_actual_master_local
    (b : Bool) {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1/4)
    (hΦsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D))
    (hΦinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    (hΦbij : ∀ z∈Metric.thickening ρ parabLensBdry4D, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    {d : ℝ} (hd : 0 < d)
    (hF : ∀ q : Euc 2, |q 0| ≤ 1+d/8 → |q 1| ≤ d/8 → Φ (parabSheetF q)=D.clearDiscCore k b q)
    (hG : ∀ q : Euc 2, |q 1| ≤ 1+d/8 → |q 0| ≤ d/8 → Φ (parabSheetG q)=D.sphereStripCore k q)
    (hNoF : ∀ p∈parabLensInt2D, ∀ i (x : ClosedD2), W.wCore p≠(S.F₁ i).core x)
    (htrG : ∀ p∈parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u))
    (hnoDp : ∀ p∈parabLensInt2D, ∀ x y : SheetDom ι, x≠y →
      sheetCore S.F₁ S.G₁ x=sheetCore S.F₁ S.G₁ y → W.wCore p≠sheetCore S.F₁ S.G₁ x)
    (harc : ∀ p∈parabLensInt2D, ∀ l (u : unitInterval),
      W.wCore p≠D.discArc l u ∧ W.wCore p≠D.sphereArc l u)
    (hfinite : {pa : Euc 2 × SheetDom ι | pa.1∈parabLensInt2D ∧
      W.wCore pa.1=sheetCore S.F₁ S.G₁ pa.2}.Finite)
    (U : τ → Set (Euc 2)) (hU : ∀ i, IsOpen (U i)) (hLU : ∀ i, parabLens2D⊆U i)
    (hβ : ∀ i, ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (β i) (U i))
    (hLF : LocallyFinite (fun i => β i '' parabLens2D))
    (htr : ∀ p∈parabLens2D, ∀ i q, q∈parabLens2D → IsManifoldTransverseAt 4 W.wCore (β i) p q)
    (hint : ∀ p∈parabLens2D, ∀ i q, q∈parabLens2D → W.wCore p=β i q →
      p∈parabLensInt2D ∧ q∈parabLensInt2D)
    (hunique : ∀ p∈parabLens2D, ∀ i q j v, q∈parabLens2D → v∈parabLens2D →
      W.wCore p=β i q → W.wCore p=β j v → i=j ∧ q=v)
    (hclear : ∀ p∈parabLens2D, ∀ i q, q∈parabLens2D → W.wCore p=β i q →
      W.wCore p∉stage3CoreUnion S)
    {L : Set M} (hL : IsClosed L) (hLc : Disjoint (W.wCore '' parabLens2D) L) :
    Nonempty (Stage3ActualMasterLocalOutput D k β L W.compactCarrier) := by
  have htrD : ∀ p∈parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1 := by
    intro p hp i x he
    exact (hNoF p hp i x (he.trans (discCoreMap4D_eq_core _ _))).elim
  obtain ⟨n,source,surf,c,rad,Q,a,rW,rt,C,hsrc,hrad,hmap,hc,hdom,hQ,hQK,
    ha,haTop,haStrip,haD,hAF,hAG,hAFdom,hAGdom,hFmodel,hGmodel,hFclear,hGclear,
    hFsep,hGsep,hQF,hQG,hsm,hcenter,hhit,hΨ,himg,hrW,hrt,hcover,_⟩ :=
    D.exists_clean_actual_whitney_state_with_local_guides k W hρ hd hF hG htrD htrG hnoDp harc hfinite
  obtain ⟨idx,anchor,htag⟩ := actual_source_hits_sphere_only W hcenter hhit hNoF
  obtain ⟨Uα,hUα,hLUα,hα⟩ := W.exists_open_smooth_core
  obtain ⟨nf,fsrc,fsurf,fc,fr,Qf,hfsrc,hfc,hfr,hfsm,hfdom,hfeq,hfdis,hfcover,hfexact,
    hftr,hffin,hfno,hQf,hQfdis,hQfcap⟩ :=
    stage3_exists_foreign_whitney_exact_patches hUα hLUα hα β U hU hLU hβ hLF htr hint hunique
      (stage3CoreUnion_closed S) hclear
  let dom := fun j : Fin n => Metric.closedBall (c j) (rad j)
  let fdom := fun j : Fin nf => Metric.closedBall (fc j) (fr j)
  have hCmap : C.coreMap = W.wCore := by unfold CleanWhitneyState.coreMap FramedWhitneyDiscOnCollar4D.wCore; rw [hΨ]
  have hcross : ∀ i j, ∀ x ∈ dom i, ∀ y ∈ fdom j, surf i x≠fsurf j y := by
    intro i j x hx y hy he
    have hh : surf i x ∈ stage3CoreUnion S := by
      rw [stage3_original_ext_sphere_core source surf idx anchor hmap htag i x]
      exact Set.mem_iUnion.mpr ⟨idx i,Or.inr ⟨_,rfl⟩⟩
    exact Set.disjoint_left.mp (hfdis j) ⟨y,hy,rfl⟩ (he ▸ hh)
  have hQfc : ∀ p∈parabLens2D, C.coreMap p∉Qf := by
    rw [hCmap]
    exact fun p hp => Set.disjoint_left.mp hQfdis ⟨p,hp,rfl⟩
  have hfI : ∀ j, ∀ p∈parabLens2D, ∀ y∈fdom j, C.coreMap p=fsurf j y → p∈parabLensInt2D := by
    rw [hCmap]
    exact fun j p hp y hy he => (hfexact j p hp y hy he).1
  have hfDI : ∀ j, ∀ p∈parabLens2D, ∀ y∈fdom j, C.coreMap p=fsurf j y → y∈interior (fdom j) := by
    rw [hCmap]
    intro j p hp y hy he
    rw [(hfexact j p hp y hy he).2]
    exact mem_interior.mpr ⟨Metric.ball (fc j) (fr j),Metric.ball_subset_closedBall,
      Metric.isOpen_ball,Metric.mem_ball_self (hfr j)⟩
  have hfTr : ∀ j, ∀ p∈parabLens2D, ∀ y∈fdom j, IsManifoldTransverseAt 4 C.coreMap (fsurf j) p y := by
    rw [hCmap]; exact hftr
  have hfFin : ∀ j, {py : Euc 2 × Euc 2 |
      py.1∈parabLens2D ∧ py.2∈fdom j ∧ C.coreMap py.1=fsurf j py.2}.Finite := by
    rw [hCmap]; exact hffin
  have hfNo : ∀ j₁ j₂, ∀ y₁∈fdom j₁, ∀ y₂∈fdom j₂, (j₁≠j₂ ∨ y₁≠y₂) →
      fsurf j₁ y₁=fsurf j₂ y₂ → ∀ p∈parabLens2D, C.coreMap p≠fsurf j₁ y₁ := by
    rw [hCmap]; exact hfno
  let Csum := C.add_external_patches hQfc hfI hfDI hfTr hfFin hfNo hcross
  let E : Fin (n+nf) → Euc 2 → M := Fin.addCases surf fsurf
  let J : Fin (n+nf) → Set (Euc 2) := Fin.addCases dom fdom
  have hSumCore : Csum.coreMap=W.wCore := hCmap
  have hSumImg : Csum.img_sub=W.compactCarrier := himg
  have hSumL : ∀ p∈parabLens2D, Csum.coreMap p∉L := by
    rw [hSumCore]
    exact fun p hp => Set.disjoint_left.mp hLc ⟨p,hp,rfl⟩
  obtain ⟨u,Cthin,hu,hurt,hurW,hthinΨ,hthinImg,hthinCpt,hthinSub,hthinDis⟩ :=
    Csum.exists_thin_support hL hSumL
  have hthinCore : Cthin.coreMap=W.wCore := by
    unfold CleanWhitneyState.coreMap
    rw [hthinΨ]
    exact hSumCore
  have hthinSub' : Cthin.img_sub⊆W.compactCarrier := hthinSub.trans (by rw [hSumImg])
  have hthinFixed : Disjoint Cthin.img_sub (K ∪ ⋃ i, Set.range (P.boundary i).map) :=
    W.disj_K.mono_left (hthinSub'.trans W.compactCarrier_sub)
  obtain ⟨hEsm,hJcpt⟩ := stage3_addExternal_smooth_compact hsm
    (fun j => isCompact_closedBall (c j) (rad j)) hfsm (fun j => isCompact_closedBall (fc j) (fr j))
  have huρ : u < ρ/4 := by linarith [hurt,hrt,W.hrtop_le,W.hrW_lt]
  have hFthin : ∀ p∈parabLensInt2D, ∀ q∈stage3GuideFRect a,
      Cthin.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0])≠Φ (parabSheetF q) := by
    intro p hp q hq
    change Cthin.coreMap p≠_
    rw [hthinCore]
    exact hFclear p hp q hq
  have hGthin : ∀ p∈parabLensInt2D, ∀ q∈stage3GuideGRect a,
      Cthin.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0])≠Φ (parabSheetG q) := by
    intro p hp q hq
    change Cthin.coreMap p≠_
    rw [hthinCore]
    exact hGclear p hp q hq
  let t00 := min a u / 8
  let s00 := 1 + t00
  have ht00 : 0 < t00 := div_pos (lt_min ha hu) (by norm_num)
  have hs00 : 1 < s00 := by dsimp [s00]; linarith
  have ht00a : t00≤a/8 := by dsimp [t00]; linarith [min_le_left a u]
  have ht00u : t00≤u/8 := by dsimp [t00]; linarith [min_le_right a u]
  let UB : Set Euc4 := {z | |z 2| < D.stripRadius k ∧ |z 3| < D.stripRadius k}
  have hUB : IsOpen UB :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 4)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3:Fin 4)).continuous.abs continuous_const)
  have hUBbij : ∀ z∈UB, Function.Bijective (fderiv ℝ
      (chartAt Euc4 (D.sphereStripMap k z) ∘ D.sphereStripMap k) z) :=
    fun z hz => D.sphereStripMap_regular k z hz.1 hz.2
  have hPG0 : {z : Euc4 | |z 0|≤t00 ∧ |z 1|≤s00 ∧ z 2=0 ∧ z 3=0}⊆UB := by
    intro z hz
    exact ⟨by rw [hz.2.2.1,abs_zero]; exact D.stripRadius_pos k,
      by rw [hz.2.2.2,abs_zero]; exact D.stripRadius_pos k⟩
  have hfBcore : ∀ t s : ℝ, |t|≤t00 → |s|≤s00 →
      D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])=Φ (parabSheetG (WithLp.toLp 2 ![t,s])) := by
    intro t s ht hs
    exact (hG (WithLp.toLp 2 ![t,s]) (by change |s|≤_; dsimp [s00] at hs; linarith)
      (by change |t|≤_; linarith)).symm
  obtain ⟨t,s,eta,UP,UC,moved,ht,hta,hs,hsa,hepos,hele,hUP,hPGUP,hUC,hBdy,hmovSm,
    hmovBij,hmovCol,⟨H,hHsm,hH1,hH0,hHC⟩,hmovImg,hmoveQ,hmoveF,hmoveG,_,hbal,hself,
    hn1,hn2,hn3,hintExt,hintSelf⟩ :=
    whitney_move_twoScale_core_full_guides_with_homotopy_4d P.orient hρ hρ1 huρ
      hΦsm hΦinj hΦbij (hQ.union hQf) hEsm hJcpt Cthin
      hAF hAG hAFdom hAGdom hFthin hGthin ht00 hs00 hUB
      ((D.sphereStripMap_smooth k).contMDiffOn) hUBbij hPG0 hfBcore
  let PG := stage3MoveRect t s
  let f := stage3MovedCore moved
  have hPGa : PG⊆stage3GuideGRect a := by
    intro p hp
    exact ⟨hp.2.trans (hsa.trans (by dsimp [s00]; linarith)),
      hp.1.trans (hta.trans ht00a)⟩
  have hPGu : ∀ p∈PG, |p 1|≤1+u/8 ∧ |p 0|≤u/8 := by
    intro p hp
    exact ⟨hp.2.trans (hsa.trans (by dsimp [s00]; linarith)),
      hp.1.trans (hta.trans ht00u)⟩
  have hmoveQ₀ : ∀ p∈PG, f p∉Q := fun p hp h => hmoveQ p hp (Or.inl h)
  have hmoveQf : ∀ p∈PG, f p∉Qf := fun p hp h => hmoveQ p hp (Or.inr h)
  have hGsep' : ∀ q∈stage3GuideGRect a, ∀ j, ∀ y∈dom j,
      D.sphereStripMap k (euc2ProdToEuc4 (q,0))≠surf j y := by
    intro q hq j y hy
    have hz : (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0] : Euc4)=euc2ProdToEuc4 (q,0) := by ext i; fin_cases i <;> rfl
    rw [← hz]
    exact hGsep q hq j y hy
  have hNoExt₀ : ∀ p∈PG, ∀ j₁ j₂, ∀ y₁∈dom j₁, ∀ y₂∈dom j₂,
      (j₁≠j₂ ∨ y₁≠y₂) → f p=surf j₁ y₁ → f p≠surf j₂ y₂ := by
    intro p hp j₁ j₂ y₁ hy₁ y₂ hy₂ hne h1 h2
    apply hn3 p hp (Fin.castAdd nf j₁) (Fin.castAdd nf j₂) y₁
      (by simpa only [J,Fin.addCases_left] using hy₁) y₂ (by simpa only [J,Fin.addCases_left] using hy₂)
      (hne.imp (fun h he => h (Fin.ext (congrArg (fun z : Fin (n+nf) => z.val) he))) id)
      (by simpa only [E,f,stage3MovedCore,Fin.addCases_left] using h1)
    simpa only [E,f,stage3MovedCore,Fin.addCases_left] using h2
  obtain ⟨hNoFmove,hStat,hOrigCov,_⟩ := stage3_full_master_actual_source_classification D k b source surf dom
    idx anchor hmap htag hPGa f hFmodel hGmodel hGsep'
    (fun i x hx => (hQF i x hx).imp (fun ⟨hi,q,hq,he,_⟩ => ⟨hi,q,hq,he⟩)
      (fun ⟨j,q,hq,hl⟩ => ⟨j,q,Metric.ball_subset_closedBall hq,hl⟩))
    (fun i x hx => (hQG i x hx).imp id
      (fun ⟨j,q,hq,hl⟩ => ⟨j,q,Metric.ball_subset_closedBall hq,hl⟩))
    hmoveQ₀ hmoveF hmoveG hNoExt₀
  refine ⟨{
    nOrig := n
    nForeign := nf
    index := idx
    anchor := anchor
    foreignSource := fsrc
    foreignCenter := fc
    foreignRadius := fr
    extSurf := E
    extDom := J
    extSmooth := hEsm
    extCompact := hJcpt
    origMap := ?_
    foreignDom := ?_
    foreignDomInt := ?_
    foreignGerm := ?_
    carrier := Cthin.img_sub
    carrierCompact := hthinCpt
    carrierSub := hthinSub'
    carrierDisj := hthinDis
    carrierFixed := hthinFixed
    t := t
    s := s
    eta := eta
    tPos := ht
    sGt := hs
    tGuide := by linarith [hta,ht00a,haStrip]
    sGuide := by dsimp [s00] at hsa; linarith [hsa,ht00a,haStrip]
    etaPos := hepos
    etaLe := hele
    UP := UP
    UC := UC
    UPOpen := hUP
    rectSub := hPGUP
    UCOpen := hUC
    rectBdrySub := hBdy
    moved := moved
    H := H
    movedSmooth := hmovSm
    movedRegular := hmovBij
    movedCollar := hmovCol
    HSmooth := hHsm
    HOne := hH1
    HZero := hH0
    HCollar := hHC
    movedCarrier := hmovImg
    oldCoreCarrier := ?_
    noF := hNoFmove
    origStationary := ?_
    origCover := ?_
    foreignCover := ?_
    externalBalance := hbal
    selfBalance := hself
    noSelfTriple := hn1
    noSelfExt := hn2
    noExtExt := hn3
    extInterior := hintExt
    selfInterior := hintSelf }⟩
  · intro j
    change E (Fin.castAdd nf j) = _
    simp only [E,Fin.addCases_left]
    rw [hmap j,htag j,stage3ActualSourceChartMap_sphere]
  · intro j
    change J (Fin.natAdd n j) = _
    simp only [J,Fin.addCases_right,fdom]
  · intro j
    change J (Fin.natAdd n j) ⊆ _
    simpa only [J,Fin.addCases_right] using hfdom j
  · intro j y hy
    have hy' : y∈fdom j := by
      change y∈J (Fin.natAdd n j) at hy
      simpa only [J,Fin.addCases_right] using hy
    have hball : y∈Metric.ball (fc j) (2*fr j) := Metric.closedBall_subset_ball (by linarith [hfr j]) hy'
    change E (Fin.natAdd n j) =ᶠ[𝓝 y] β (fsrc j).1
    simp only [E,Fin.addCases_right]
    exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hball) (fun z hz => hfeq j hz)
  · intro p hp
    have he := hGmodel p (hPGa hp)
    have hz : (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0] : Euc4)=euc2ProdToEuc4 (p,0) := by ext i; fin_cases i <;> rfl
    rw [← hz] at he
    change Φ (parabSheetG p)=D.sphereStripCore k p at he
    rw [D.sphereStripCore_param] at he
    rw [← he]
    exact Cthin.old_G_guideRect_subset_support p (hPGu p hp).1 (hPGu p hp).2
  · intro j y hy
    apply hStat j y
    change y∈J (Fin.castAdd nf j) at hy
    simpa only [J,Fin.addCases_left] using hy
  · intro p hp i u hu he
    obtain ⟨j,y,hy,hi,hpar,hEq⟩ := (hOrigCov p hp i u hu).mp he
    exact ⟨j,y,by change y∈J (Fin.castAdd nf j); simpa only [J,Fin.addCases_left] using hy,
      hi,hpar,by change f p=E (Fin.castAdd nf j) y; simpa only [E,Fin.addCases_left] using hEq⟩
  · intro p hp i y hy he
    have hy' : β i y∉Qf := by rw [← he]; exact hmoveQf p hp
    obtain ⟨j,hj,hball⟩ := hQfcap i y hy hy'
    have hyDom : y∈fdom j := Metric.ball_subset_closedBall hball
    have hEq : fsurf j y=β i y := by rw [← hj]; exact hfeq j (Metric.ball_subset_ball (by linarith [hfr j]) hball)
    exact ⟨j,hj,by change y∈J (Fin.natAdd n j); simpa only [J,Fin.addCases_right] using hyDom,
      by change f p=E (Fin.natAdd n j) y; simp only [E,Fin.addCases_right,hEq]; exact he⟩

end LocalMaster

#print axioms exists_stage3_actual_master_local
end Poincare4DModern.Core
