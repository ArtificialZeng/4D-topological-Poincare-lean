import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TaggedSourceCover4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TwoScaleMoveFullGuides4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact interpretation of the full-guide Whitney master output on
the actual current source sheets. No original disc can be hit; every
stationary sphere hit has a unique original external chart and exact
source coordinate; no external chart point belongs to the moving
sphere source patch. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-- Actual sphere source point represented by a fixed local source
chart, independent of the ambient sheet map. -/
def stage3TaggedSphereParam (u : SphereS2) (q : Euc 2) : SphereS2 :=
  ⟨sphereLocalParam4D u q,by
    unfold sphereLocalParam4D
    split_ifs
    · exact sphereS2HemispherePlus_mem_sphere _
    · exact sphereS2HemisphereMinusOriented_mem_sphere _⟩

section ActualClassify
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S) (k : D.κ) (b : Bool)
  {n : ℕ} (source : Fin n → SheetDom ι) (surf : Fin n → Euc 2 → M)
  (dom : Fin n → Set (Euc 2)) (idx : Fin n → ι) (anchor : Fin n → SphereS2)
  (hmap : ∀ j, surf j = stage3ActualSourceChartMap S (source j))
  (htag : ∀ j, source j = Sum.inr (idx j,anchor j))
  {A_F A_G PG : Set (Euc 2)} (hPG : PG ⊆ A_G)
  {Φ : Euc4 → M} (f : Euc 2 → M) {Q : Set M}

include hmap htag in
/-- The original-sheet part of the actual exterior family is entirely
sphere source charts after the stationary disc clearing. Their exact
source lift maps to the actual sphere core. -/
lemma stage3_original_ext_sphere_core (j : Fin n) (y : Euc 2) :
    surf j y = (S.G₁ (idx j)).core (stage3TaggedSphereParam (anchor j) y) := by
  rw [hmap j,htag j,stage3ActualSourceChartMap_sphere]
  exact (S.G₁ (idx j)).extMap_eq (stage3TaggedSphereParam (anchor j) y)
    ⟨0,mem_closedBall_self zero_le_one⟩

include htag in
lemma stage3_original_ext_sphere_lift (j : Fin n) (y : Euc 2) :
    stage3ActualSourceChartLift (source j) y =
      Sum.inr (idx j,stage3TaggedSphereParam (anchor j) y) := by
  rw [htag]
  exact stage3ActualSourceChartLift_sphere _ _ _ rfl

include hmap htag hPG in
/-- Interpret the entire final moved model core on the actual sources.
The hypotheses on the guide rectangles and Q are the exact ones
constructed by the tagged source exclusion producer; the three move
clauses are the full-guide master's output. -/
theorem stage3_full_master_actual_source_classification
    (hFmodel : ∀ q ∈ A_F,
      Φ (parabSheetF q) = D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)))
    (hGmodel : ∀ q ∈ A_G,
      Φ (parabSheetG q) = D.sphereStripMap k (euc2ProdToEuc4 (q,0)))
    (hGsep : ∀ q ∈ A_G, ∀ j, ∀ y ∈ dom j,
      D.sphereStripMap k (euc2ProdToEuc4 (q,0)) ≠ surf j y)
    (hQF : ∀ i (x : ClosedD2), (S.F₁ i).core x ∉ Q →
      (i = (D.pair k).disc ∧ ∃ q ∈ A_F,
        D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) = (S.F₁ i).core x) ∨
      ∃ j, ∃ y ∈ dom j, stage3ActualSourceChartLift (source j) y = Sum.inl (i,x))
    (hQG : ∀ i (u : SphereS2), (S.G₁ i).core u ∉ Q →
      (i = (D.pair k).sphere ∧ ∃ q ∈ A_G,
        D.sphereStripMap k (euc2ProdToEuc4 (q,0)) = (S.G₁ i).core u ∧ D.sphereStripParam k q = u) ∨
      ∃ j, ∃ y ∈ dom j, stage3ActualSourceChartLift (source j) y = Sum.inr (i,u))
    (hmoveQ : ∀ p ∈ PG, f p ∉ Q)
    (hmoveF : ∀ p ∈ PG, ∀ q ∈ A_F, f p ≠ Φ (parabSheetF q))
    (hmoveG : ∀ p ∈ PG, ∀ q ∈ A_G, f p = Φ (parabSheetG q) → p = q)
    (hNoExt : ∀ p ∈ PG, ∀ j₁ j₂, ∀ y₁ ∈ dom j₁, ∀ y₂ ∈ dom j₂,
      (j₁ ≠ j₂ ∨ y₁ ≠ y₂) → f p = surf j₁ y₁ → f p ≠ surf j₂ y₂) :
    let movedSource := D.sphereStripParam k '' PG
    (∀ p ∈ PG, ∀ i (x : ClosedD2), f p ≠ (S.F₁ i).core x) ∧
      (∀ j, ∀ y ∈ dom j,
        ¬(idx j = (D.pair k).sphere ∧ stage3TaggedSphereParam (anchor j) y ∈ movedSource)) ∧
      (∀ p ∈ PG, ∀ i (u : SphereS2), ¬(i=(D.pair k).sphere ∧ u∈movedSource) →
        (f p = (S.G₁ i).core u ↔
          ∃ j, ∃ y ∈ dom j, idx j=i ∧ stage3TaggedSphereParam (anchor j) y=u ∧ f p=surf j y)) ∧
      (∀ p ∈ PG, ∀ j₁ j₂, ∀ y₁ ∈ dom j₁, ∀ y₂ ∈ dom j₂,
        f p = surf j₁ y₁ → f p = surf j₂ y₂ → j₁=j₂ ∧ y₁=y₂) := by
  let movedSource := D.sphereStripParam k '' PG
  have hEC (j : Fin n) (y : Euc 2) :=
    stage3_original_ext_sphere_core source surf idx anchor hmap htag j y
  have hEL (j : Fin n) (y : Euc 2) :=
    stage3_original_ext_sphere_lift source idx anchor htag j y
  have hExtStat : ∀ j, ∀ y ∈ dom j,
      ¬(idx j = (D.pair k).sphere ∧ stage3TaggedSphereParam (anchor j) y ∈ movedSource) := by
    intro j y hy ⟨hj,⟨q,hq,he⟩⟩
    have hq0 : (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (q,0) := by
      ext i; fin_cases i <;> rfl
    have hGs : D.sphereStripMap k (euc2ProdToEuc4 (q,0)) =
        (S.G₁ (D.pair k).sphere).core (D.sphereStripParam k q) := by
      rw [← hq0]
      exact D.sphereStripCore_param k q
    apply hGsep q (hPG hq) j y hy
    rw [hGs,he,← hj]
    exact (hEC j y).symm
  refine ⟨?_,hExtStat,?_,?_⟩
  · intro p hp i x h
    have hx : (S.F₁ i).core x ∉ Q := by rw [← h]; exact hmoveQ p hp
    rcases hQF i x hx with ⟨_,q,hq,he⟩|⟨j,y,hy,hL⟩
    · exact hmoveF p hp q hq (h.trans (he.symm.trans (hFmodel q hq).symm))
    · rw [hEL] at hL
      cases hL
  · intro p hp i u hstat
    constructor
    · intro h
      have hu : (S.G₁ i).core u ∉ Q := by rw [← h]; exact hmoveQ p hp
      rcases hQG i u hu with ⟨hi,q,hq,he,hparam⟩|⟨j,y,hy,hL⟩
      · have hpq := hmoveG p hp q hq (h.trans (he.symm.trans (hGmodel q hq).symm))
        exact (hstat ⟨hi,p,hp,by simpa [hpq] using hparam⟩).elim
      · rw [hEL] at hL
        have hpair := Sum.inr.inj hL
        have hi : idx j=i := congrArg Prod.fst hpair
        have hpar : stage3TaggedSphereParam (anchor j) y=u := congrArg Prod.snd hpair
        refine ⟨j,y,hy,hi,hpar,?_⟩
        rw [hEC,hi,hpar]
        exact h
    · rintro ⟨j,y,hy,hi,hpar,he⟩
      rw [hEC,hi,hpar] at he
      exact he
  · intro p hp j l x hx y hy h1 h2
    by_contra h
    push Not at h
    exact hNoExt p hp j l x hx y hy (by tauto) h1 h2


include hmap htag in
/-- The actual stationary-sphere hits partition exactly by the finite
external chart labels. There is no overlap between distinct chart hit
images after the master move. -/
theorem stage3_exterior_sphere_hit_partition
    (hExtStat : ∀ j, ∀ y ∈ dom j,
      ¬(idx j = (D.pair k).sphere ∧ stage3TaggedSphereParam (anchor j) y ∈ D.sphereStripParam k '' PG))
    (hClass : ∀ p ∈ PG, ∀ i (u : SphereS2),
      ¬(i=(D.pair k).sphere ∧ u∈D.sphereStripParam k '' PG) →
        (f p = (S.G₁ i).core u ↔
          ∃ j, ∃ y ∈ dom j, idx j=i ∧ stage3TaggedSphereParam (anchor j) y=u ∧ f p=surf j y))
    (hUnique : ∀ p ∈ PG, ∀ j₁ j₂, ∀ y₁ ∈ dom j₁, ∀ y₂ ∈ dom j₂,
      f p = surf j₁ y₁ → f p = surf j₂ y₂ → j₁=j₂ ∧ y₁=y₂) :
    let H (j : Fin n) : Set (Euc 2 × Euc 2) :=
      {py | py.1 ∈ PG ∧ py.2 ∈ dom j ∧ f py.1 = surf j py.2}
    let Im (j : Fin n) : Set (Euc 2 × SphereS2) :=
      (fun py : Euc 2 × Euc 2 => (py.1,stage3TaggedSphereParam (anchor j) py.2)) '' H j
    (∀ i, {pu : Euc 2 × SphereS2 | pu.1 ∈ PG ∧
        ¬(i=(D.pair k).sphere ∧ pu.2∈D.sphereStripParam k '' PG) ∧ f pu.1=(S.G₁ i).core pu.2} =
      ⋃ j ∈ {j : Fin n | idx j = i}, Im j) ∧
      (∀ j l, j ≠ l → Disjoint (Im j) (Im l)) ∧
      (∀ j, Set.InjOn
        (fun py : Euc 2 × Euc 2 => (py.1,stage3TaggedSphereParam (anchor j) py.2)) (H j)) := by
  let H (j : Fin n) : Set (Euc 2 × Euc 2) :=
    {py | py.1 ∈ PG ∧ py.2 ∈ dom j ∧ f py.1 = surf j py.2}
  let Im (j : Fin n) : Set (Euc 2 × SphereS2) :=
    (fun py : Euc 2 × Euc 2 => (py.1,stage3TaggedSphereParam (anchor j) py.2)) '' H j
  refine ⟨?_,?_,?_⟩
  · intro i
    ext pu
    constructor
    · intro hp
      obtain ⟨j,y,hy,hidx,hpar,hEq⟩ := (hClass pu.1 hp.1 i pu.2 hp.2.1).mp hp.2.2
      exact Set.mem_iUnion₂.mpr ⟨j,hidx,(pu.1,y),⟨hp.1,hy,hEq⟩,Prod.ext rfl hpar⟩
    · intro hp
      obtain ⟨j,hj,py,hpy,he⟩ := Set.mem_iUnion₂.mp hp
      have hidx : idx j=i := hj
      have h1 : py.1 = pu.1 := congrArg Prod.fst he
      have h2 : stage3TaggedSphereParam (anchor j) py.2 = pu.2 := congrArg Prod.snd he
      refine ⟨h1 ▸ hpy.1,?_,?_⟩
      · rw [← hidx,← h2]
        exact hExtStat j py.2 hpy.2.1
      · rw [← h1,← hidx,← h2]
        exact hpy.2.2.trans (stage3_original_ext_sphere_core source surf idx anchor hmap htag j py.2)
  · intro j l hne
    rw [Set.disjoint_left]
    rintro pu ⟨py,hpy,rfl⟩ ⟨qz,hqz,he⟩
    have h1 := congrArg (fun x : Euc 2 × SphereS2 => x.1) he
    change qz.1 = py.1 at h1
    have hl : f py.1 = surf l qz.2 := by rw [← h1]; exact hqz.2.2
    exact hne (hUnique py.1 hpy.1 j l py.2 hpy.2.1 qz.2 hqz.2.1 hpy.2.2 hl).1
  · intro j py hp qz hq he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have hSame : f py.1 = surf j qz.2 := by rw [h1]; exact hq.2.2
    exact Prod.ext h1 (hUnique py.1 hp.1 j j py.2 hp.2.1 qz.2 hq.2.1 hp.2.2 hSame).2

#print axioms stage3_exterior_sphere_hit_partition

end ActualClassify
#print axioms stage3_original_ext_sphere_core
#print axioms stage3_original_ext_sphere_lift
#print axioms stage3_full_master_actual_source_classification
end Poincare4DModern.Core
