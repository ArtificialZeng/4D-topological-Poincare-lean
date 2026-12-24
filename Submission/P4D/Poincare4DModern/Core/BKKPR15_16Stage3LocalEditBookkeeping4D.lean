import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SignedDeletion4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reconstruction of the Stage 2 invariant after a local geometric
Casson edit. Exact signed deletions/insertions suffice; the move need
not independently certify all global algebraic or control fields. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- The exact finite signed effect of a local regular-homotopy patch:
delete a balanced subset, preserve the signs of retained points, and
insert a disjoint balanced subset. -/
def SignedLocalReplacement {α : Type*} (S T : Set α) (sgn sgn' : α → ℤ) : Prop :=
  ∃ D A : Set α, D ⊆ S ∧ IsAlgebraicallyBalanced D sgn ∧
    IsAlgebraicallyBalanced A sgn' ∧ Disjoint (S \ D) A ∧
    T = (S \ D) ∪ A ∧ ∀ x ∈ S \ D, sgn' x = sgn x

theorem SignedLocalReplacement.balanced {α : Type*} {S T : Set α} {sgn sgn' : α → ℤ}
    (h : SignedLocalReplacement S T sgn sgn') (hS : IsAlgebraicallyBalanced S sgn) :
    IsAlgebraicallyBalanced T sgn' := by
  obtain ⟨D,A,hDS,hD,hA,hdisj,rfl,hstay⟩ := h
  exact hS.replace_balanced hD hDS hA hdisj hstay

/-- Deleting two opposite-sign points from the actual target mixed
coincidence set and preserving the remaining signs is a signed edit. -/
theorem SignedLocalReplacement.delete_pair
    {α : Type*} {S : Set α} {sgn sgn' : α → ℤ} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hp : sgn x = 1) (hn : sgn y = -1)
    (hstay : ∀ p ∈ S \ {x,y}, sgn' p = sgn p) :
    SignedLocalReplacement S (S \ {x,y}) sgn sgn' := by
  have hne : x ≠ y := fun h => by rw [h,hn] at hp; norm_num at hp
  refine ⟨{x,y},∅,?_,IsAlgebraicallyBalanced.of_pair x y sgn hne hp hn,
    IsAlgebraicallyBalanced.empty _,Set.disjoint_empty _,(Set.union_empty _).symm,hstay⟩
  intro z hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

section Framed
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Boundary clearance of a framed disc forces every self-intersection
parameter to be in the open disc (the attaching map is injective). -/
theorem CInfFramedDisc.self_double_open_of_interior_clear
    {b : FramedDiskBoundary M K} (F : CInfFramedDisc b)
    (hclear : Disjoint (F.framing '' handleInterior) (Set.range b.map))
    (x y : ClosedD2) (hne : x ≠ y) (heq : F.core x = F.core y) :
    ‖(x:Euc 2)‖ < 1 ∧ ‖(y:Euc 2)‖ < 1 := by
  let p (u : ClosedD2) : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
  have H (u v : ClosedD2) (hneq : u ≠ v) (hEq : F.core u = F.core v) :
      ‖(u:Euc 2)‖ < 1 := by
    have hu_le : ‖(u:Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    have hv_le : ‖(v:Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    by_contra hu
    push Not at hu
    have hu_eq : ‖(u:Euc 2)‖ = 1 := le_antisymm hu_le hu
    let a : attachingRegion := ⟨p u,mem_sphere_zero_iff_norm.mpr hu_eq⟩
    have hFa : F.core u = b.map a := F.agrees_boundary a
    by_cases hv : ‖(v:Euc 2)‖ < 1
    · have hInt : p v ∈ handleInterior :=
        ⟨mem_ball_zero_iff.mpr hv,mem_ball_zero_iff.mpr (by change ‖(0 : Euc 2)‖ < 1; simp)⟩
      exact Set.disjoint_left.mp hclear ⟨p v,hInt,rfl⟩
        ⟨a,hFa.symm.trans hEq⟩
    · push Not at hv
      have hv_eq : ‖(v:Euc 2)‖ = 1 := le_antisymm hv_le hv
      let a' : attachingRegion := ⟨p v,mem_sphere_zero_iff_norm.mpr hv_eq⟩
      have hFa' : F.core v = b.map a' := F.agrees_boundary a'
      have ha := b.isEmbedding.injective (hFa.symm.trans (hEq.trans hFa'))
      exact hneq (congrArg (fun t : attachingRegion => t.1.1) ha)
  exact ⟨H x y hne heq,H y x hne.symm heq.symm⟩

abbrev FFamily := ∀ i : ι, CInfFramedDisc (P.boundary i)
abbrev GFamily := ι → CInfFramedSphere M K

def ffLocalSet (F : FFamily (P := P)) (i j : ι) : Set (ClosedD2 × ClosedD2) :=
  {p | (i,p.1) ≠ (j,p.2) ∧ (F i).core p.1 = (F j).core p.2}

def ggLocalSet (G : GFamily (M := M) (K := K) (ι := ι)) (i j : ι) :
    Set (SphereS2 × SphereS2) :=
  {p | (i,p.1) ≠ (j,p.2) ∧ (G i).core p.1 = (G j).core p.2}

def fgLocalExcess (F : FFamily (P := P)) (G : GFamily (M := M) (K := K) (ι := ι))
    (d : ι → ClosedD2 × SphereS2) (i j : ι) : Set (ClosedD2 × SphereS2) :=
  {p | (F i).core p.1 = (G j).core p.2 ∧ (i = j → p ≠ d i)}

def ffLocalSign (F : FFamily (P := P)) (i j : ι) (p : ClosedD2 × ClosedD2) : ℤ :=
  manifoldTransverseSign4D P.orient (discCoreMap4D (F i)) (discCoreMap4D (F j)) p.1.1 p.2.1

def ggLocalSign (G : GFamily (M := M) (K := K) (ι := ι)) (i j : ι)
    (p : SphereS2 × SphereS2) : ℤ :=
  manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (G i) p.1)
    (sphereLocalCoreMap4D (G j) p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)

def fgLocalSign (F : FFamily (P := P)) (G : GFamily (M := M) (K := K) (ι := ι))
    (i j : ι) (p : ClosedD2 × SphereS2) : ℤ :=
  manifoldTransverseSign4D P.orient (discCoreMap4D (F i)) (sphereLocalCoreMap4D (G j) p.2)
    p.1.1 (sphereLocalCoord4D p.2)

lemma Stage2BalancedDETData.ffLocalSet_balanced (S : Stage2BalancedDETData P δ) (i j : ι) :
    IsAlgebraicallyBalanced (ffLocalSet S.F₁ i j) (ffLocalSign S.F₁ i j) := by
  by_cases h : i = j
  · subst j
    unfold ffLocalSign
    simpa [ffLocalSet] using S.FF_self_balanced i
  · unfold ffLocalSign
    simpa [ffLocalSet,h] using S.FF_ne_balanced i j h

lemma Stage2BalancedDETData.ggLocalSet_balanced (S : Stage2BalancedDETData P δ) (i j : ι) :
    IsAlgebraicallyBalanced (ggLocalSet S.G₁ i j) (ggLocalSign (P := P) S.G₁ i j) := by
  by_cases h : i = j
  · subst j
    unfold ggLocalSign
    simpa [ggLocalSet] using S.dual_self_balanced i
  · unfold ggLocalSign
    simpa [ggLocalSet,h] using S.dual_off_diag_balanced i j h

lemma Stage2BalancedDETData.fgLocalExcess_balanced (S : Stage2BalancedDETData P δ) (i j : ι) :
    IsAlgebraicallyBalanced (fgLocalExcess S.F₁ S.G₁ (fun i => (S.diag_dual_pt i).1) i j)
      (fgLocalSign S.F₁ S.G₁ i j) := by
  by_cases h : i = j
  · subst j
    have heq : fgLocalExcess S.F₁ S.G₁ (fun i => (S.diag_dual_pt i).1) i i =
        {p : ClosedD2 × SphereS2 | (S.F₁ i).core p.1 = (S.G₁ i).core p.2} \
          {(S.diag_dual_pt i).1} := by ext p; simp [fgLocalExcess]
    rw [heq]
    exact S.diag_rest_balanced i
  · unfold fgLocalSign
    simpa [fgLocalExcess,h] using S.off_diag_balanced i j h

/-- All global invariant fields are recovered from actual sheet maps,
controlled carrier tracking, boundary-safe local edit support, exact
signed coincidence changes and absence of new triple points. -/
def Stage2BalancedDETData.after_signed_local_edit
    (S : Stage2BalancedDETData P δ)
    (F : FFamily (P := P)) (G : GFamily (M := M) (K := K) (ι := ι))
    (U : Set M) (E : ι → Set M)
    (hU : Disjoint U (⋃ i, Set.range (P.boundary i).map))
    (hEsmall : ∀ i, HasControlDiameter r δ (E i)) (hElf : LocallyFinite E)
    (hFcarrier : ∀ i, Set.range (F i).framing ⊆ E i)
    (hGcarrier : ∀ i, Set.range (G i).framing ⊆ E i)
    (hFrange : ∀ i, Set.range (F i).framing ⊆ Set.range (S.F₁ i).framing ∪ U)
    (hFint : ∀ i, (F i).framing '' handleInterior ⊆ (S.F₁ i).framing '' handleInterior ∪ U)
    (hGrange : ∀ i, Set.range (G i).framing ⊆ Set.range (S.G₁ i).framing ∪ U)
    (hFbij : ∀ i (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((F i).extMap (handleToEuc4 p)) ∘ (F i).extMap) (handleToEuc4 p)))
    (hGbij : ∀ i (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G i).framing (x,v)) ∘ sphereLocalFramedMap4D (G i) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (hDiag : ∀ i, (F i).core (S.diag_dual_pt i).1.1 = (G i).core (S.diag_dual_pt i).1.2)
    (hDiagSign : ∀ i, fgLocalSign F G i i (S.diag_dual_pt i).1 = 1)
    (hFF : ∀ i j, SignedLocalReplacement (ffLocalSet S.F₁ i j) (ffLocalSet F i j)
      (ffLocalSign S.F₁ i j) (ffLocalSign F i j))
    (hGG : ∀ i j, SignedLocalReplacement (ggLocalSet S.G₁ i j) (ggLocalSet G i j)
      (ggLocalSign (P := P) S.G₁ i j) (ggLocalSign (P := P) G i j))
    (hFG : ∀ i j, SignedLocalReplacement
      (fgLocalExcess S.F₁ S.G₁ (fun i => (S.diag_dual_pt i).1) i j)
      (fgLocalExcess F G (fun i => (S.diag_dual_pt i).1) i j)
      (fgLocalSign S.F₁ S.G₁ i j) (fgLocalSign F G i j))
    (hNoTriple : ∀ a b c : SheetDom ι, a ≠ b → a ≠ c → b ≠ c →
      sheetCore F G a = sheetCore F G b → sheetCore F G a ≠ sheetCore F G c) :
    Stage2BalancedDETData P δ := by
  have hU_i (i : ι) : Disjoint U (Set.range (P.boundary i).map) :=
    hU.mono_right (Set.subset_iUnion (fun j : ι => Set.range (P.boundary j).map) i)
  have hFin (i : ι) : Disjoint ((F i).framing '' handleInterior) (Set.range (P.boundary i).map) :=
    ((S.F₁_int_disj_bdy i).union_left (hU_i i)).mono_left (hFint i)
  have hFFbal (i j : ι) := (hFF i j).balanced (S.ffLocalSet_balanced i j)
  have hGGbal (i j : ι) := (hGG i j).balanced (S.ggLocalSet_balanced i j)
  have hFGbal (i j : ι) := (hFG i j).balanced (S.fgLocalExcess_balanced i j)
  have hnz (n : ℤ) (h : n = 1 ∨ n = -1) : n ≠ 0 := by omega
  refine {
    F₁ := F, G₁ := G
    F₁_small := fun i => (hEsmall i).mono (hFcarrier i)
    G₁_small := fun i => (hEsmall i).mono (hGcarrier i)
    FG_lf := hElf.subset fun i => Set.union_subset (hFcarrier i) (hGcarrier i)
    F₁_int_disj_bdy := hFin
    F₁_disj_bdy_ne := fun i j hij => ((S.F₁_disj_bdy_ne i j hij).union_left (hU_i j)).mono_left (hFrange i)
    G₁_disj_bdy := fun i j => ((S.G₁_disj_bdy i j).union_left (hU_i j)).mono_left (hGrange i)
    F₁_bij := hFbij
    G₁_bij := hGbij
    F₁_dp_open := fun i => (F i).self_double_open_of_interior_clear (hFin i)
    FG_transv := ?_
    GG_ne_transv := ?_
    GG_self_transv := ?_
    FF_ne_transv := ?_
    FF_self_transv := ?_
    FF_ne_balanced := ?_
    FF_self_balanced := ?_
    diag_dual_pt := fun i => ⟨(S.diag_dual_pt i).1,hDiag i⟩
    diag_dual_pt_pos := hDiagSign
    diag_rest_balanced := ?_
    off_diag_balanced := ?_
    dual_off_diag_balanced := ?_
    dual_self_balanced := ?_
    no_triple := hNoTriple }
  · intro i j x u hEq
    by_cases hij : i = j
    · subst j
      by_cases hp : (x,u) = (S.diag_dual_pt i).1
      · change fgLocalSign F G i i (x,u) ≠ 0
        rw [hp,hDiagSign i]; norm_num
      · exact hnz _ ((hFGbal i i).2.1 (x,u) ⟨hEq,fun _ => hp⟩)
    · exact hnz _ ((hFGbal i j).2.1 (x,u) ⟨hEq,fun h => (hij h).elim⟩)
  · intro i j hij x y hEq
    exact hnz _ ((hGGbal i j).2.1 (x,y) ⟨fun h => hij (congrArg Prod.fst h),hEq⟩)
  · intro i x y hne hEq
    exact hnz _ ((hGGbal i i).2.1 (x,y) ⟨fun h => hne (congrArg Prod.snd h),hEq⟩)
  · intro i j hij x y hEq
    exact hnz _ ((hFFbal i j).2.1 (x,y) ⟨fun h => hij (congrArg Prod.fst h),hEq⟩)
  · intro i x y hne hEq
    exact hnz _ ((hFFbal i i).2.1 (x,y) ⟨fun h => hne (congrArg Prod.snd h),hEq⟩)
  · intro i j hij
    have hh := hFFbal i j
    unfold ffLocalSign at hh
    simpa [ffLocalSet,hij] using hh
  · intro i
    have hh := hFFbal i i
    unfold ffLocalSign at hh
    simpa [ffLocalSet] using hh
  · intro i
    have heq : fgLocalExcess F G (fun i => (S.diag_dual_pt i).1) i i =
        {p : ClosedD2 × SphereS2 | (F i).core p.1 = (G i).core p.2} \
          {(S.diag_dual_pt i).1} := by ext p; simp [fgLocalExcess]
    have h := hFGbal i i
    rw [heq] at h
    exact h
  · intro i j hij
    have hh := hFGbal i j
    unfold fgLocalSign at hh
    simpa [fgLocalExcess,hij] using hh
  · intro i j hij
    have hh := hGGbal i j
    unfold ggLocalSign at hh
    simpa [ggLocalSet,hij] using hh
  · intro i
    have hh := hGGbal i i
    unfold ggLocalSign at hh
    simpa [ggLocalSet] using hh

end Framed

#print axioms SignedLocalReplacement.balanced
#print axioms Stage2BalancedDETData.after_signed_local_edit
end Poincare4DModern.Core
