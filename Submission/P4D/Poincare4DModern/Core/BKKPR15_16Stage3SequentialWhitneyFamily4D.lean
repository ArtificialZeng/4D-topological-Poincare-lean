import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WholeWhitneyExtra4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SelectedWholeWhitneyFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3NarrowWhitneyFraming4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Countable well-founded selection of the entire actual mixed Whitney
system. Every new Whitney filling includes all previously chosen
Whitney cores in the relative genericity probes, keeps its collar
away from them, and avoids their finitely many strict-interior original
sheet hits. Thus distinct Whitney cores are transverse, and no such
intersection lies on an original sheet. All original control radii
and guide arcs are fixed throughout this construction.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-- Dependent well-founded selection along a natural-number enumeration.
The constructor may rely on compatibility of earlier choices (such as
the finiteness of their pairwise intersections). A seed makes the
choice functional total on arbitrary earlier data, but the actual
recursive run always uses the compatible branch. -/
theorem stage3_exists_ordered_compatible_family
    {κ : Type} (e : κ → ℕ) {A : κ → Type}
    (R : ∀ k l, A k → A l → Prop)
    (R3 : ∀ k l j, A k → A l → A j → Prop)
    (seed : ∀ k, Nonempty (A k))
    (step : ∀ k (prev : ∀ l, e l < e k → A l),
      (∀ l j (hl : e l < e k) (hj : e j < e k), e j < e l →
        R l j (prev l hl) (prev j hj)) →
      ∃ a : A k,
        (∀ l (h : e l < e k), R k l a (prev l h)) ∧
        (∀ l j (hl : e l < e k) (hj : e j < e k), e j < e l →
          R3 k l j a (prev l hl) (prev j hj))) :
    ∃ f : ∀ k, A k,
      (∀ k l, e l < e k → R k l (f k) (f l)) ∧
      (∀ k l j, e l < e k → e j < e l → R3 k l j (f k) (f l) (f j)) := by
  classical
  let OK (k : κ) (prev : ∀ l, e l < e k → A l) : Prop :=
    ∀ l j (hl : e l < e k) (hj : e j < e k), e j < e l →
      R l j (prev l hl) (prev j hj)
  let choose (k : κ) (prev : ∀ l, e l < e k → A l) : A k :=
    if h : OK k prev then (step k prev h).choose else (seed k).some
  let f : ∀ k, A k := (measure e).wf.fix choose
  have hfix (k : κ) : f k = choose k (fun l _ => f l) :=
    (measure e).wf.fix_eq choose k
  have hGood : ∀ k : κ,
      (∀ l, e l < e k → R k l (f k) (f l)) ∧
      (∀ l j, e l < e k → e j < e l → R3 k l j (f k) (f l) (f j)) := by
    intro k
    induction k using (measure e).wf.induction with
    | h k ih =>
      have hOK : OK k (fun l _ => f l) := by
        intro l j hl hj hjl
        exact (ih l hl).1 j hjl
      have heq : f k = (step k (fun l _ => f l) hOK).choose := by
        rw [hfix k]
        exact dif_pos hOK
      rw [heq]
      constructor
      · exact (step k (fun l _ => f l) hOK).choose_spec.1
      · intro l j hl hj
        exact (step k (fun l _ => f l) hOK).choose_spec.2 l j hl (hj.trans hl) hj
  exact ⟨f,fun k => (hGood k).1,fun k => (hGood k).2⟩

section Chosen
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}

/-- Single chosen Whitney filling with its complete verified original-sheet
genericity. This is the dependent type used in the well-founded choice,
not a new residual assumption. -/
structure Stage3ChosenOneMixedWhitney
    (D : Stage3MixedWhitneyArcs S) (δW : ControlRadius) (N : D.κ → Set M) (k : D.κ) where
  flip : Bool
  radius : ℝ
  collar : Euc4 → M
  framed : FramedWhitneyDiscOnCollar4D r δW
    (K ∪ ⋃ i, Set.range (P.boundary i).map) radius collar
  radius_pos : 0 < radius
  radius_lt : radius < 1/4
  collar_smooth : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ collar
    (Metric.thickening radius parabLensBdry4D)
  collar_inj : Set.InjOn collar (Metric.thickening radius parabLensBdry4D)
  collar_regular : ∀ z ∈ Metric.thickening radius parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (collar z) ∘ collar) z)
  collar_sub : collar '' Metric.thickening radius parabLensBdry4D ⊆ interior (N k)
  disc_eq : ∀ s t : ℝ, |s| ≤ 1+radius/4 → |t| < radius/4 →
    collar (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k flip (WithLp.toLp 2 ![s,t,(0:ℝ),0])
  sphere_eq : ∀ t s : ℝ, |s| ≤ 1+radius/4 → |t| < radius/4 →
    collar (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])
  transverseD : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
    IsManifoldTransverseAt 4 framed.wCore (discCoreMap4D (S.F₁ i)) p x.1
  transverseG : ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
    IsManifoldTransverseAt 4 framed.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u)
  noOldDouble : ∀ p ∈ parabLensInt2D, ∀ a d : SheetDom ι, a ≠ d →
    sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d → framed.wCore p ≠ sheetCore S.F₁ S.G₁ a
  guide_avoid : ∀ p ∈ parabLensInt2D, ∀ l (t : unitInterval),
    framed.wCore p ≠ D.discArc l t ∧ framed.wCore p ≠ D.sphereArc l t
  finiteHits : {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
    framed.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite

namespace Stage3ChosenOneMixedWhitney
variable {D : Stage3MixedWhitneyArcs S} {δW : ControlRadius} {N : D.κ → Set M}
  {k : D.κ} (A : Stage3ChosenOneMixedWhitney D δW N k)

def coreCarrier : Set M := A.framed.Ψ_W '' parabLens4D

theorem coreCarrier_compact : IsCompact A.coreCarrier :=
  isCompact_parabLens4D.image_of_continuousOn (A.framed.contMDiffOn_Ψ.continuousOn.mono
    (Metric.self_subset_thickening A.framed.hrW_pos _))

theorem wCore_mem_carrier (p : Euc 2) (hp : p ∈ parabLens2D) :
    A.framed.wCore p ∈ A.coreCarrier :=
  ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],⟨rfl,rfl,hp⟩,rfl⟩

theorem mem_coreCarrier_iff (x : M) :
    x ∈ A.coreCarrier ↔ ∃ p ∈ parabLens2D, A.framed.wCore p = x := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    let p : Euc 2 := WithLp.toLp 2 ![z 1,z 2]
    refine ⟨p,hz.2.2,?_⟩
    unfold FramedWhitneyDiscOnCollar4D.wCore
    congr 1
    ext j; fin_cases j <;> simp [p,hz.1,hz.2.1]
  · rintro ⟨p,hp,rfl⟩
    exact A.wCore_mem_carrier p hp

theorem boundary_in_guide (p : Euc 2) (hp : p ∈ parabLens2D) (hnot : p ∉ parabLensInt2D) :
    A.framed.wCore p ∈ D.image k := by
  let z : Euc4 := WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]
  have hz : z ∈ parabLensBdry4D := ⟨rfl,rfl,hp.1,stage3_closedLens_boundary_eq hp hnot⟩
  have heq : A.framed.Ψ_W z = A.collar z := by
    rw [A.framed.eq_topTwist_near_bdry z (Metric.self_subset_thickening A.framed.hrtop_pos _ hz),
      topTwistDiffeo_fixes_parabLensBdry4D A.framed.m hz]
  change A.framed.Ψ_W z ∈ D.image k
  rw [heq]
  exact D.collar_boundary_in_guide k A.radius_pos A.disc_eq A.sphere_eq ⟨z,hz,rfl⟩

/-- The whole previously chosen Whitney core is disjoint from any
other prescribed original guide loop. -/
theorem foreign_guide_disjoint {l : D.κ} (hne : l ≠ k) :
    Disjoint (D.image l) A.coreCarrier := by
  apply Set.disjoint_left.mpr
  intro x hx hxW
  obtain ⟨z,hz,rfl⟩ := hxW
  let p : Euc 2 := WithLp.toLp 2 ![z 1,z 2]
  have hp : p ∈ parabLens2D := hz.2.2
  have heq : A.framed.wCore p = A.framed.Ψ_W z := by
    unfold FramedWhitneyDiscOnCollar4D.wCore
    congr 1
    ext j; fin_cases j <;> simp [p,hz.1,hz.2.1]
  rw [← heq] at hx
  by_cases hi : p ∈ parabLensInt2D
  · rcases hx with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact (A.guide_avoid p hi l t).1 ht.symm
    · exact (A.guide_avoid p hi l t).2 ht.symm
  · exact Set.disjoint_left.mp (D.image_pairwise_disjoint hne) hx (A.boundary_in_guide p hp hi)

def protectedHits : Set M :=
  ((fun pa : Euc 2 × SheetDom ι => A.framed.wCore pa.1) ''
    {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      A.framed.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}) ∪
  ((fun pq : Euc 2 × Euc 2 => A.framed.wCore pq.1) ''
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
      A.framed.wCore pq.1 = A.framed.wCore pq.2})

theorem protectedHits_finite : A.protectedHits.Finite :=
  (A.finiteHits.image _).union (A.framed.core_finite_dp.image _)

theorem protectedHits_sub : A.protectedHits ⊆ A.coreCarrier := by
  intro x hx
  rcases hx with ⟨⟨p,a⟩,hp,rfl⟩ | ⟨⟨p,q⟩,hp,rfl⟩
  · exact A.wCore_mem_carrier p (parabLensInt2D_subset_parabLens2D hp.1)
  · exact A.wCore_mem_carrier p hp.1

theorem wCore_mem_protectedHits (p : Euc 2) (hp : p ∈ parabLensInt2D)
    (a : SheetDom ι) (he : A.framed.wCore p = sheetCore S.F₁ S.G₁ a) :
    A.framed.wCore p ∈ A.protectedHits :=
  Or.inl ⟨(p,a),⟨hp,he⟩,rfl⟩

theorem selfDP_mem_protectedHits (p q : Euc 2) (hp : p ∈ parabLens2D) (hq : q ∈ parabLens2D)
    (hne : p ≠ q) (he : A.framed.wCore p = A.framed.wCore q) :
    A.framed.wCore p ∈ A.protectedHits :=
  Or.inr ⟨(p,q),⟨hp,hq,hne,he⟩,rfl⟩

end Stage3ChosenOneMixedWhitney

variable {D : Stage3MixedWhitneyArcs S} {δW : ControlRadius} {N : D.κ → Set M}

/-- Compatibility of one new Whitney filling with an older one.
It includes both regular transverse intersections and protection
of the older original-sheet hit points. -/
def stage3ChosenWhitneyCompatible (k l : D.κ)
    (A : Stage3ChosenOneMixedWhitney D δW N k)
    (B : Stage3ChosenOneMixedWhitney D δW N l) : Prop :=
  (∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
    IsManifoldTransverseAt 4 A.framed.wCore B.framed.wCore p q) ∧
  (∀ p ∈ parabLens2D, A.framed.wCore p ∉ B.protectedHits)

/-- The newest Whitney core avoids all intersections of any two
distinct previously chosen cores. -/
def stage3ChosenWhitneyTripleCompatible (k l j : D.κ)
    (A : Stage3ChosenOneMixedWhitney D δW N k)
    (B : Stage3ChosenOneMixedWhitney D δW N l)
    (C : Stage3ChosenOneMixedWhitney D δW N j) : Prop :=
  ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, ∀ u ∈ parabLens2D,
    A.framed.wCore p = B.framed.wCore q → A.framed.wCore p ≠ C.framed.wCore u

/-- Actual compatible pairs have a finite set of ambient intersections. -/
theorem stage3_compatible_coreCarrier_inter_finite
    {k l : D.κ} (A : Stage3ChosenOneMixedWhitney D δW N k)
    (B : Stage3ChosenOneMixedWhitney D δW N l)
    (h : stage3ChosenWhitneyCompatible k l A B) :
    (A.coreCarrier ∩ B.coreCarrier).Finite := by
  obtain ⟨U,hU,hLU,hsm⟩ := A.framed.exists_open_smooth_core
  obtain ⟨V,hV,hLV,hsm'⟩ := B.framed.exists_open_smooth_core
  have hFin : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      A.framed.wCore pq.1 = B.framed.wCore pq.2}.Finite :=
    finite_manifold_transverse_intersections (by norm_num : 2+2=4)
      isCompact_parabLens2D hU hLU hsm isCompact_parabLens2D hV hLV hsm' h.1
  refine (hFin.image (fun pq : Euc 2 × Euc 2 => A.framed.wCore pq.1)).subset ?_
  intro x hx
  obtain ⟨p,hp,he⟩ := (A.mem_coreCarrier_iff x).mp hx.1
  obtain ⟨q,hq,he'⟩ := (B.mem_coreCarrier_iff x).mp hx.2
  exact ⟨(p,q),⟨hp,hq,he.trans he'.symm⟩,he⟩

/-- Given all previous fillings of lower natural-number rank, construct
the next actual filling transverse to every previous one and avoiding
every one of their finite old sheet-hit points. There are only finitely
many earlier slots of an injective enumeration. -/
theorem stage3_choose_next_mixed_whitney
    (e : D.κ → ℕ) (he : Function.Injective e) (k : D.κ)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    (hIN : D.image k ⊆ interior (N k))
    (hNsmall : HasControlDiameter r (stage3WhitneyLoopRadius δW) (N k))
    (hNavoid : Disjoint (N k) (K ∪ ⋃ i, Set.range (P.boundary i).map))
    (prev : ∀ l, e l < e k → Stage3ChosenOneMixedWhitney D δW N l)
    (hprev : ∀ l j (hl : e l < e k) (hj : e j < e k), e j < e l →
      stage3ChosenWhitneyCompatible l j (prev l hl) (prev j hj)) :
    ∃ A : Stage3ChosenOneMixedWhitney D δW N k,
      (∀ l (hl : e l < e k), stage3ChosenWhitneyCompatible k l A (prev l hl)) ∧
      (∀ l j (hl : e l < e k) (hj : e j < e k), e j < e l →
        stage3ChosenWhitneyTripleCompatible k l j A (prev l hl) (prev j hj)) := by
  classical
  let PrevIndex : Type := {l : D.κ // e l < e k}
  let f : PrevIndex → Fin (e k) := fun l => ⟨e l.1,l.2⟩
  letI : Finite PrevIndex := Finite.of_injective f
    (fun x y h => Subtype.ext (he (congrArg Fin.val h)))
  letI : Fintype PrevIndex := Fintype.ofFinite PrevIndex
  let old (l : PrevIndex) := prev l.1 l.2
  let Q := ⋃ l : PrevIndex, (old l).coreCarrier
  have hQc : IsCompact Q := isCompact_iUnion (fun l => (old l).coreCarrier_compact)
  have hguide : Disjoint (D.image k) Q := by
    exact Set.disjoint_iUnion_right.mpr fun l =>
      (old l).foreign_guide_disjoint (fun h => by
        have hl := l.2
        rw [← h] at hl
        exact Nat.lt_irrefl _ hl)
  let Pold := ⋃ l : PrevIndex, (old l).protectedHits
  have hPoldfin : Pold.Finite := Set.finite_iUnion (fun l => (old l).protectedHits_finite)
  have hPoldsub : Pold ⊆ Q := Set.iUnion_mono (fun l => (old l).protectedHits_sub)
  let IPair : Type := {p : PrevIndex × PrevIndex // e p.2.1 < e p.1.1}
  letI : Finite IPair := inferInstance
  letI : Fintype IPair := Fintype.ofFinite IPair
  let Ppair := ⋃ p : IPair, (old p.1.1).coreCarrier ∩ (old p.1.2).coreCarrier
  have hPpairfin : Ppair.Finite := Set.finite_iUnion fun p =>
    stage3_compatible_coreCarrier_inter_finite (old p.1.1) (old p.1.2)
      (hprev p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 p.2)
  have hPpairsub : Ppair ⊆ Q := by
    intro x hx
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨p.1.1,hp.1⟩
  let Pbad := Pold ∪ Ppair
  have hPfin : Pbad.Finite := hPoldfin.union hPpairfin
  have hPsub : Pbad ⊆ Q := union_subset hPoldsub hPpairsub
  choose n surf hs hcov using (fun l : PrevIndex => (old l).framed.exists_finite_core_probes)
  let Probe := Σ l : PrevIndex, Fin (n l)
  let B := Fintype.card Probe
  let enum : Fin B ≃ Probe := (Fintype.equivFin Probe).symm
  let surfAll (j : Fin B) := surf (enum j).1 (enum j).2
  have hsAll : ∀ j, ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (surfAll j) :=
    fun j => hs (enum j).1 (enum j).2
  obtain ⟨b,ρ,Φ,W,hρ,hρlt,hsm,hinj,hreg,hsub,hF,hG,htrD,htrG,hZ,hArc,hProbe,hAvoid,hits⟩ :=
    D.exists_whole_generic_mixed_whitney_with_extra k δW hgeom hIN hNsmall hNavoid
      hQc.isClosed hguide hsAll hPfin hPsub
  let A : Stage3ChosenOneMixedWhitney D δW N k :=
    { flip := b
      radius := ρ
      collar := Φ
      framed := W
      radius_pos := hρ
      radius_lt := hρlt
      collar_smooth := hsm
      collar_inj := hinj
      collar_regular := hreg
      collar_sub := hsub
      disc_eq := hF
      sphere_eq := hG
      transverseD := htrD
      transverseG := htrG
      noOldDouble := hZ
      guide_avoid := hArc
      finiteHits := hits }
  refine ⟨A,?_,?_⟩
  · intro l hl
    let i : PrevIndex := ⟨l,hl⟩
    constructor
    · intro p hp q hq
      obtain ⟨j,v,hv,hval,htr⟩ := hcov i q hq
      let o : Probe := ⟨i,j⟩
      let a := enum.symm o
      have hsurfeq : surfAll a = surf i j := by dsimp [surfAll,a]; rw [enum.apply_symm_apply]
      have hvQ : surfAll a v ∈ Q := by
        rw [hsurfeq,hval]
        exact Set.mem_iUnion.mpr ⟨i,(old i).wCore_mem_carrier q hq⟩
      have ht := hProbe p hp a v hv hvQ
      rw [hsurfeq] at ht
      exact htr W.wCore p ht
    · intro p hp hm
      exact hAvoid p hp (Or.inl (Set.mem_iUnion.mpr ⟨i,hm⟩))
  · intro l j hl hj hjl p hp q hq u hu he ne
    let i : PrevIndex := ⟨l,hl⟩
    let v : PrevIndex := ⟨j,hj⟩
    let ix : IPair := ⟨(i,v),hjl⟩
    have hmemL : W.wCore p ∈ (old i).coreCarrier := by rw [he]; exact (old i).wCore_mem_carrier q hq
    have hmemJ : W.wCore p ∈ (old v).coreCarrier := by rw [ne]; exact (old v).wCore_mem_carrier u hu
    exact hAvoid p hp (Or.inr (Set.mem_iUnion.mpr ⟨ix,hmemL,hmemJ⟩))

private lemma stage3_transverse_symm
    {α β : Euc 2 → M} {p q : Euc 2}
    (h : IsManifoldTransverseAt 4 α β p q) : IsManifoldTransverseAt 4 β α q p := by
  intro hEq
  have h1 := h hEq.symm
  dsimp only [IsManifoldTransverseAt] at h1 ⊢
  rw [hEq,sup_comm]
  exact h1

/-- The actual mixed Whitney family can be chosen simultaneously
whole-generic, with every pair transverse and their intersection
points avoiding every original sheet. The control neighborhoods
are the same disjoint neighborhoods of the original guide circles. -/
theorem exists_stage3_sequential_mixed_whitney_family
    (D : Stage3MixedWhitneyArcs S) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    (hδ : ∀ t, δ t ≤ stage3WhitneySourceRadius δW t) :
    ∃ T : Stage3SelectedMixedWhitneyFamily D δW,
      T.actualWholeGenericity ∧
      (∀ k, {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
        (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite) ∧
      (∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
        IsManifoldTransverseAt 4 (T.framed k).wCore (T.framed l).wCore p q) ∧
      (∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
        (T.framed k).wCore p = (T.framed l).wCore q →
        ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ a) ∧
      (∀ k l j, k ≠ l → k ≠ j → l ≠ j →
        ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, ∀ u ∈ parabLens2D,
        (T.framed k).wCore p = (T.framed l).wCore q →
        (T.framed k).wCore p ≠ (T.framed j).wCore u) := by
  classical
  obtain ⟨N,hNcpt,himage,hNav,hNpw,hNlf,hNsmall⟩ := D.exists_control_neighborhoods δW hδ
  have hnonempty : ∀ k, (D.image k).Nonempty :=
    fun k => ⟨D.discArc k (Stage3MixedWhitneyArcs.endParam false),Or.inl ⟨_,rfl⟩⟩
  letI : Countable D.κ := countable_of_locallyFinite_nonempty D.locallyFinite_image hnonempty
  obtain ⟨e,he⟩ := exists_injective_nat (α := D.κ)
  have seed (k : D.κ) : Nonempty (Stage3ChosenOneMixedWhitney D δW N k) := by
    obtain ⟨b,ρ,Φ,W,hρ,hρlt,hsm,hinj,hreg,hsub,hF,hG,htrD,htrG,hZ,hGuide,_,_,hits⟩ :=
      D.exists_whole_generic_mixed_whitney_with_extra k δW hgeom (himage k)
        (hNsmall k) (hNav k) (Q_extra := ∅) isClosed_empty (disjoint_empty _)
        (B_extra := 0) (surf_extra := fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
        (P_extra := ∅) Set.finite_empty (empty_subset _)
    exact ⟨{ flip := b
             radius := ρ
             collar := Φ
             framed := W
             radius_pos := hρ
             radius_lt := hρlt
             collar_smooth := hsm
             collar_inj := hinj
             collar_regular := hreg
             collar_sub := hsub
             disc_eq := hF
             sphere_eq := hG
             transverseD := htrD
             transverseG := htrG
             noOldDouble := hZ
             guide_avoid := hGuide
             finiteHits := hits }⟩
  obtain ⟨a,ha,ha3⟩ := stage3_exists_ordered_compatible_family e
    (A := fun k => Stage3ChosenOneMixedWhitney D δW N k)
    stage3ChosenWhitneyCompatible stage3ChosenWhitneyTripleCompatible seed
    (fun k prev hp => stage3_choose_next_mixed_whitney e he k hgeom (himage k)
      (hNsmall k) (hNav k) prev hp)
  let T : Stage3SelectedMixedWhitneyFamily D δW :=
    { N := N
      N_cpt := hNcpt
      image_sub := himage
      N_avoid := hNav
      N_pw := hNpw
      N_lf := hNlf
      N_small := hNsmall
      flip := fun k => (a k).flip
      radius := fun k => (a k).radius
      collar := fun k => (a k).collar
      framed := fun k => (a k).framed
      radius_pos := fun k => (a k).radius_pos
      radius_lt := fun k => (a k).radius_lt
      collar_smooth := fun k => (a k).collar_smooth
      collar_inj := fun k => (a k).collar_inj
      collar_regular := fun k => (a k).collar_regular
      collar_sub := fun k => (a k).collar_sub
      disc_eq := fun k => (a k).disc_eq
      sphere_eq := fun k => (a k).sphere_eq }
  have hWhole : T.actualWholeGenericity :=
    ⟨fun k => (a k).transverseD,fun k => (a k).transverseG,
      fun k => (a k).noOldDouble,fun k => (a k).guide_avoid⟩
  refine ⟨T,hWhole,fun k => (a k).finiteHits,?_,?_,?_⟩
  · intro k l hne p hp q hq
    have hen : e k ≠ e l := fun hh => hne (he hh)
    rcases lt_or_gt_of_ne hen with hlt | hgt
    · exact stage3_transverse_symm ((ha l k hlt).1 q hq p hp)
    · exact (ha k l hgt).1 p hp q hq
  · intro k l hne p hp q hq heq u hmem
    change (a k).framed.wCore p = (a l).framed.wCore q at heq
    change (a k).framed.wCore p = sheetCore S.F₁ S.G₁ u at hmem
    have hpi : p ∈ parabLensInt2D := by
      by_contra hn
      exact Set.disjoint_left.mp ((a l).foreign_guide_disjoint hne)
        ((a k).boundary_in_guide p hp hn) (by rw [heq]; exact (a l).wCore_mem_carrier q hq)
    have hqi : q ∈ parabLensInt2D := by
      by_contra hn
      exact Set.disjoint_left.mp ((a k).foreign_guide_disjoint hne.symm)
        ((a l).boundary_in_guide q hq hn) (by rw [← heq]; exact (a k).wCore_mem_carrier p hp)
    have hen : e k ≠ e l := fun hh => hne (he hh)
    rcases lt_or_gt_of_ne hen with hlt | hgt
    · exact (ha l k hlt).2 q hq (by rw [← heq]; exact (a k).wCore_mem_protectedHits p hpi u hmem)
    · have hy : (a l).framed.wCore q = sheetCore S.F₁ S.G₁ u := heq.symm.trans hmem
      exact (ha k l hgt).2 p hp (by rw [heq]; exact (a l).wCore_mem_protectedHits q hqi u hy)
  · intro k l j hkl hkj hlj p hp q hq u hu heq heq'
    have nkl : e k ≠ e l := fun h => hkl (he h)
    have nkj : e k ≠ e j := fun h => hkj (he h)
    have nlj : e l ≠ e j := fun h => hlj (he h)
    change (a k).framed.wCore p = (a l).framed.wCore q at heq
    change (a k).framed.wCore p = (a j).framed.wCore u at heq'
    by_cases hkl' : e k < e l
    · by_cases hlj' : e l < e j
      · exact ha3 j l k hlj' hkl' u hu q hq p hp (heq'.symm.trans heq) heq'.symm
      · have hjl : e j < e l := by omega
        by_cases hkj' : e k < e j
        · exact ha3 l j k hjl hkj' q hq u hu p hp (heq.symm.trans heq') heq.symm
        · have hjk : e j < e k := by omega
          exact ha3 l k j hkl' hjk q hq p hp u hu heq.symm (heq.symm.trans heq')
    · have hlk : e l < e k := by omega
      by_cases hkj' : e k < e j
      · exact ha3 j k l hkj' hlk u hu p hp q hq heq'.symm (heq'.symm.trans heq)
      · have hjk : e j < e k := by omega
        by_cases hlj' : e l < e j
        · exact ha3 k j l hjk hlj' p hp u hu q hq heq' heq
        · have hjl : e j < e l := by omega
          exact ha3 k l j hlk hjl p hp q hq u hu heq heq'

end Chosen

#print axioms stage3_exists_ordered_compatible_family
#print axioms stage3_choose_next_mixed_whitney
#print axioms exists_stage3_sequential_mixed_whitney_family

end Poincare4DModern.Core
