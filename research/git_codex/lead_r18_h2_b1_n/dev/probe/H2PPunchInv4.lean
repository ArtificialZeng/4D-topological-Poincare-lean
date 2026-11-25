import H2PPunchInv4Excision
import DifferentialGeometry.Topology.Homology.Relative.Basic
import DifferentialGeometry.Topology.Homology.Coproduct

/-! Preservation of H1 invariant `Inv4` (`Subsingleton (integralRelativeHomology 2 ...)`)
when punching out an interior 5-ball `B.openBall` from a closed tail `A` (`B.outerOpen ⊆ interior A`). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem subsingleton_of_relHomology_iso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {n : ℕ}
    (e : SingularPair.relativeHomology SingularPair.integerCoefficients (TopCat.of X) A n ≅
         SingularPair.relativeHomology SingularPair.integerCoefficients (TopCat.of Y) B n)
    (h : Subsingleton (integralRelativeHomology n B)) :
    Subsingleton (integralRelativeHomology n A) := by
  haveI : Subsingleton (SingularPair.relativeHomology SingularPair.integerCoefficients (TopCat.of Y) B n) := h
  exact (ModuleCat.isoToLinearEquiv e).toEquiv.subsingleton

private theorem surj_H1_disjoint_contractible {X : Type} [TopologicalSpace X]
    {E K : Set X} (hE : IsClosed E) (hK : IsClosed K) (hdis : Disjoint E K)
    [ContractibleSpace K] :
    Surjective (integralSingularHomologyMap 1
      (⟨fun x : E => (⟨x.val, Or.inl x.property⟩ : (E ∪ K : Set X)),
        continuous_subtype_val.subtype_mk _⟩ : C(E, (E ∪ K : Set X)))) := by
  classical
  let R : ModuleCat ℤ := integralSingularCoefficients
  let F : TopCat ⥤ ModuleCat ℤ := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj R
  let Fam : Bool → TopCat := fun b => if b then TopCat.of E else TopCat.of K
  let toF : (Σ b : Bool, Fam b) → (E ∪ K : Set X) := fun p => match p with
    | ⟨true, x⟩ => ⟨x.val, Or.inl x.property⟩
    | ⟨false, x⟩ => ⟨x.val, Or.inr x.property⟩
  let invF : (E ∪ K : Set X) → (Σ b : Bool, Fam b) := fun x =>
    if h : x.val ∈ E then ⟨true, ⟨x.val, h⟩⟩ else ⟨false, ⟨x.val, x.property.resolve_left h⟩⟩
  have hleft : LeftInverse invF toF := fun p => match p with
    | ⟨true, x⟩ => by dsimp only [toF, invF]; rw [dif_pos x.property]
    | ⟨false, x⟩ => by dsimp only [toF, invF]; rw [dif_neg (fun h => disjoint_left.1 hdis h x.property)]
  have hright : RightInverse invF toF := fun x => by
    dsimp only [invF]; split_ifs with h <;> rfl
  have hto_cont : Continuous toF := continuous_sigma fun b => by
    cases b <;> exact continuous_subtype_val.subtype_mk _
  have hinv_cont : Continuous invF := by
    rw [continuous_iff_isClosed]
    intro S hS
    let jE : E → (E ∪ K : Set X) := fun x => ⟨x.val, Or.inl x.property⟩
    let jK : K → (E ∪ K : Set X) := fun x => ⟨x.val, Or.inr x.property⟩
    have hjE_cl : IsClosedEmbedding jE :=
      ⟨⟨IsInducing.subtypeVal.of_comp_iff.1 (by simpa [Function.comp_def, jE] using (IsInducing.subtypeVal (p := (· ∈ E)))),
        fun a b h => Subtype.ext (congrArg Subtype.val h)⟩,
        by convert hE.preimage continuous_subtype_val; ext x; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩⟩
    have hjK_cl : IsClosedEmbedding jK :=
      ⟨⟨IsInducing.subtypeVal.of_comp_iff.1 (by simpa [Function.comp_def, jK] using (IsInducing.subtypeVal (p := (· ∈ K)))),
        fun a b h => Subtype.ext (congrArg Subtype.val h)⟩,
        by convert hK.preimage continuous_subtype_val; ext x; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩⟩
    have hpre : invF ⁻¹' S = (jE '' (Sigma.mk true ⁻¹' S)) ∪ (jK '' (Sigma.mk false ⁻¹' S)) := by
      ext x; constructor
      · intro hx
        dsimp only [mem_preimage, invF] at hx
        split_ifs at hx with h
        · exact Or.inl ⟨⟨x.val, h⟩, hx, rfl⟩
        · exact Or.inr ⟨⟨x.val, x.property.resolve_left h⟩, hx, rfl⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · simpa only [mem_preimage, invF, dif_pos y.property] using hy
        · simpa only [mem_preimage, invF, dif_neg (fun h => disjoint_left.1 hdis h y.property)] using hy
    rw [hpre]
    exact (hjE_cl.isClosedMap _ (hS.preimage continuous_sigmaMk)).union
      (hjK_cl.isClosedMap _ (hS.preimage continuous_sigmaMk))
  let eSum : (Σ b : Bool, Fam b) ≃ₜ (E ∪ K : Set X) :=
    { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright,
      continuous_toFun := hto_cont, continuous_invFun := hinv_cont }
  let g : (∐ fun b => F.obj (Fam b)) ⟶ F.obj (Fam true) :=
    Sigma.desc fun b => match b with | true => 𝟙 _ | false => 0
  have hK0 : IsZero (F.obj (Fam false)) :=
    SingularPair.isZero_of_contractible R K 1 (by decide)
  have hgs : g ≫ Sigma.ι (fun b => F.obj (Fam b)) true = 𝟙 _ := by
    apply Sigma.hom_ext; intro b; cases b
    · rw [Category.comp_id]; exact hK0.eq_of_src _ _
    · rw [Sigma.ι_desc_assoc, Category.id_comp, Category.comp_id]
  let incEU : C(E, (E ∪ K : Set X)) :=
    ⟨fun x => ⟨x.val, Or.inl x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let isoSig := DifferentialGeometry.Homology.singularHomologySigmaIso Fam R 1
  have hcomp_top : TopCat.sigmaι Fam true ≫ TopCat.ofHom eSum.toContinuousMap = TopCat.ofHom incEU := rfl
  have hfact : Sigma.ι (fun b => F.obj (Fam b)) true ≫ isoSig.hom ≫ F.map (TopCat.ofHom eSum.toContinuousMap) =
      F.map (TopCat.ofHom incEU) := by
    rw [← Category.assoc, DifferentialGeometry.Homology.singularHomologySigmaIso_ι_hom, ← F.map_comp, hcomp_top]
  let rightInv : F.obj (TopCat.of (E ∪ K : Set X)) ⟶ F.obj (TopCat.of E) :=
    F.map (TopCat.ofHom eSum.symm.toContinuousMap) ≫ isoSig.inv ≫ g
  have hri : rightInv ≫ F.map (TopCat.ofHom incEU) = 𝟙 _ := by
    rw [← hfact, ← Category.assoc, ← Category.assoc]
    calc F.map (TopCat.ofHom eSum.symm.toContinuousMap) ≫ isoSig.inv ≫ g ≫
            Sigma.ι (fun b => F.obj (Fam b)) true ≫ isoSig.hom ≫ F.map (TopCat.ofHom eSum.toContinuousMap)
        = F.map (TopCat.ofHom eSum.symm.toContinuousMap) ≫ isoSig.inv ≫
            (g ≫ Sigma.ι (fun b => F.obj (Fam b)) true) ≫ isoSig.hom ≫ F.map (TopCat.ofHom eSum.toContinuousMap) := by
            simp only [Category.assoc]
      _ = F.map (TopCat.ofHom eSum.symm.toContinuousMap) ≫ isoSig.inv ≫ isoSig.hom ≫
            F.map (TopCat.ofHom eSum.toContinuousMap) := by rw [hgs, Category.id_comp]
      _ = F.map (TopCat.ofHom eSum.symm.toContinuousMap) ≫ F.map (TopCat.ofHom eSum.toContinuousMap) := by
            rw [Iso.inv_hom_id_assoc]
      _ = F.map (TopCat.ofHom eSum.symm.toContinuousMap ≫ TopCat.ofHom eSum.toContinuousMap) := (F.map_comp _ _).symm
      _ = F.map (𝟙 _) := by congr 1; ext x; exact eSum.apply_symm_apply x
      _ = 𝟙 _ := F.map_id _
  intro v
  refine ⟨rightInv v, ?_⟩
  have h1 := congrArg (fun φ : F.obj (TopCat.of (E ∪ K : Set X)) ⟶ F.obj (TopCat.of (E ∪ K : Set X)) => φ v) hri
  exact h1

private theorem subsingleton_H2_union_contractible {X : Type} [TopologicalSpace X]
    {E K : Set X} (hE : IsClosed E) (hK : IsClosed K) (hdis : Disjoint E K)
    [ContractibleSpace K] (h2 : Subsingleton (integralRelativeHomology 2 E)) :
    Subsingleton (integralRelativeHomology 2 (E ∪ K)) := by
  let incEU : C(E, (E ∪ K : Set X)) :=
    ⟨fun x => ⟨x.val, Or.inl x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let incE := singularSubspaceInclusion E
  let incU := singularSubspaceInclusion (E ∪ K)
  have hcomp_eq : incU.comp incEU = incE := rfl
  have hfunc (m : ℕ) (x : integralSingularHomology m E) :
      integralSingularHomologyMap m incU (integralSingularHomologyMap m incEU x) =
        integralSingularHomologyMap m incE x := by
    let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) m).obj integralSingularCoefficients
    have h1 : F.map (TopCat.ofHom incEU) ≫ F.map (TopCat.ofHom incU) = F.map (TopCat.ofHom incE) := by
      rw [← F.map_comp]; congr 1
    exact congrArg (fun φ => φ x) h1
  refine subsingleton_of_forall_eq 0 fun z => ?_
  have h1 : integralSingularHomologyMap 1 incU (integralRelativeConnecting 1 (E ∪ K) z) = 0 :=
    (integralRelative_exact_subspace 1 (E ∪ K)).apply_apply_eq_zero z
  obtain ⟨y, hy⟩ := surj_H1_disjoint_contractible hE hK hdis (integralRelativeConnecting 1 (E ∪ K) z)
  have h2y : integralSingularHomologyMap 1 incE y = 0 := by rw [← hfunc 1 y, hy, h1]
  obtain ⟨w, hw⟩ := (integralRelative_exact_subspace 1 E y).1 h2y
  have hw0 : w = 0 := h2.elim w 0
  have hy0 : y = 0 := by rw [← hw, hw0, map_zero]
  have hdz0 : integralRelativeConnecting 1 (E ∪ K) z = 0 := by rw [← hy, hy0, map_zero]
  obtain ⟨a, ha⟩ := (integralRelative_exact_relative 1 (E ∪ K) z).1 hdz0
  have hja0 : integralAbsoluteToRelative 2 E a = 0 := h2.elim _ 0
  obtain ⟨b, hb⟩ := (integralRelative_exact_absolute 2 E a).1 hja0
  have ha' : integralSingularHomologyMap 2 incU (integralSingularHomologyMap 2 incEU b) = a := by
    rw [hfunc 2 b, hb]
  rw [← ha, ← ha']
  exact (integralRelative_exact_absolute 2 (E ∪ K)).apply_apply_eq_zero _

namespace ShellChartBall

theorem inv4_sdiff_openBall (B : ShellChartBall U) {n : ℕ} {A : Set (W U)}
    (hA : IsClosed A) (hsub : B.outerOpen ⊆ interior A) (h4 : H1.Inv4 n A) :
    H1.Inv4 n (A \ B.openBall) := by
  let endSet : Set (W U) := if n % 2 = 1 then range (top (U : Set P)) else range (bottom (U : Set P))
  have hend_sub : endSet ⊆ cylinderBoundary U := by
    dsimp only [endSet]; split_ifs
    · exact subset_union_right
    · exact subset_union_left
  let E : Set (W U) := frontier A ∪ (A ∩ endSet)
  have hBsub : B.ball ⊆ interior A :=
    (B.ball_subset_midClosed.trans B.midClosed_subset_outerOpen).trans hsub
  have hEA : E ⊆ A := union_subset hA.frontier_subset inter_subset_left
  have hdisB : Disjoint E B.ball := by
    refine disjoint_union_left.2 ⟨?_, ?_⟩
    · exact disjoint_left.2 fun _ hxf hxb => hxf.2 (hBsub hxb)
    · exact (B.outerOpen_off_bdry.symm.mono (inter_subset_right.trans hend_sub)
        (B.ball_subset_midClosed.trans B.midClosed_subset_outerOpen))
  have hset_eq : frontier (A \ B.openBall) ∪ ((A \ B.openBall) ∩ endSet) = E ∪ B.sphere := by
    rw [B.frontier_sdiff_openBall hA hsub]
    have hdisO : Disjoint B.openBall endSet :=
      B.outerOpen_off_bdry.mono ((B.openBall_subset_ball.trans B.ball_subset_midClosed).trans
        B.midClosed_subset_outerOpen) hend_sub
    have hinter : (A \ B.openBall) ∩ endSet = A ∩ endSet := by
      ext x; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun ho => disjoint_left.1 hdisO ho h.2⟩, h.2⟩⟩
    rw [hinter]; dsimp only [E]; ext x; tauto
  have hE_cl : IsClosed E := by
    refine isClosed_frontier.union (hA.inter ?_)
    dsimp only [endSet]; split_ifs
    · have : range (top (U : Set P)) = level U ⁻¹' {1} := by
        ext x; constructor
        · rintro ⟨u, rfl⟩; rfl
        · intro h1; have h1' : (x.val.2 : ℝ) = 1 := h1
          have hxU : x.val.1 ∈ (U : Set P) := x.property.resolve_left (fun hlt => by
            have : (x.val.2 : ℝ) < 1 := hlt; linarith)
          exact ⟨⟨x.val.1, hxU⟩, Subtype.ext (Prod.ext rfl (Subtype.ext h1.symm))⟩
      rw [this]; exact isClosed_singleton.preimage (continuous_level U)
    · have : range (bottom (U : Set P)) = level U ⁻¹' {0} := by
        ext x; constructor
        · rintro ⟨p, rfl⟩; rfl
        · intro h0; exact ⟨x.val.1, Subtype.ext (Prod.ext rfl (Subtype.ext h0.symm))⟩
      rw [this]; exact isClosed_singleton.preimage (continuous_level U)
  let E_A : Set A := Subtype.val ⁻¹' E
  let B_A : Set A := Subtype.val ⁻¹' B.ball
  have hEA_cl : IsClosed E_A := hE_cl.preimage continuous_subtype_val
  have hBA_cl : IsClosed B_A := B.isCompact_ball.isClosed.preimage continuous_subtype_val
  have hdis_A : Disjoint E_A B_A := hdisB.preimage Subtype.val
  have hB_contract : ContractibleSpace B_A := by
    let e1 : Metric.closedBall B.y0 B.radius ≃ₜ B.ball :=
      B.homeoOfSubset (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]))
    let e2 : B.ball ≃ₜ B_A :=
      { toFun := fun x => ⟨⟨x.val, interior_subset (hBsub x.property)⟩, x.property⟩
        invFun := fun x => ⟨x.val.val, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    haveI : ContractibleSpace (Metric.closedBall B.y0 B.radius) :=
      (convex_closedBall B.y0 B.radius).contractibleSpace ⟨B.y0, Metric.mem_closedBall_self B.r_pos.le⟩
    exact (e1.trans e2).symm.toHomotopyEquiv.contractibleSpace
  have hUnion : Subsingleton (integralRelativeHomology 2 (E_A ∪ B_A)) :=
    subsingleton_H2_union_contractible hEA_cl hBA_cl hdis_A h4
  have hpre_eq : (Subtype.val ⁻¹' (E ∪ B.ball) : Set A) = E_A ∪ B_A := rfl
  unfold H1.Inv4
  have htarget_eq : {x : (A \ B.openBall : Set (W U)) | x.val ∈ frontier (A \ B.openBall) ∪
      ((A \ B.openBall) ∩ endSet)} = Subtype.val ⁻¹' (E ∪ B.sphere) := by
    ext x; simp only [mem_setOf_eq, mem_preimage, hset_eq]
  rw [htarget_eq]
  exact subsingleton_of_relHomology_iso (B.relHomologyPunchIso hsub hEA hdisB 2) (hpre_eq ▸ hUnion)

end ShellChartBall

end Poincare4D.H2N
