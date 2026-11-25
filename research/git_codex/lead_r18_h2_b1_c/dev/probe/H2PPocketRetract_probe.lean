import H2PPocketNeat

/-! Strong deformation retraction of `A` onto `A \ P.openPocket`, homotopy equivalence
`↥(A \ P.openPocket) ≃ₕ A`, and preservation of `Inv5` and `Inv1` under pocket carving. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology

section PocketRetract
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def hemiPocketHomeo {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    ( K : PocketInTail R A s lo hi) : Hemi4 ≃ₜ K.hemiPocket := by
  let : CompactSpace Ball4 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euclidean4) 1)
  let : CompactSpace Hemi4 := hemi4Homeo.symm.compactSpace
  let f : Hemi4 → W U := fun q => (K.embHomeo ⟨q.val, hemi4_sub_half5 q.property⟩).val
  have hf_cont : Continuous f := continuous_subtype_val.comp
    (K.embHomeo.continuous.comp ((continuous_subtype_val.comp continuous_id).subtype_mk _))
  have hf_inj : Injective f := fun q₁ q₂ h => Subtype.ext
    (congrArg (Subtype.val : Half5 → Euclidean4 × ℝ) (K.embHomeo.injective (Subtype.ext h)))
  have hf_range : range f = K.hemiPocket := Set.ext fun x =>
    ⟨by rintro ⟨q, rfl⟩; exact (K.emb_hemi_iff ⟨q.val, hemi4_sub_half5 q.property⟩).2 q.property,
     fun hx => by
       let q := K.embHomeo.symm ⟨x, K.hemi_sub_closed hx⟩
       have hqx : (K.embHomeo q).val = x := congrArg Subtype.val (K.embHomeo.apply_symm_apply ⟨x, K.hemi_sub_closed hx⟩)
       have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqx.symm ▸ hx)
       exact ⟨⟨q.val, hqH⟩, hqx⟩⟩
  exact (hf_cont.isClosedEmbedding hf_inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hf_range)

theorem hemiPocket_contractible {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : ContractibleSpace K.hemiPocket := by
  let : ContractibleSpace Hemi4 := hemi4_contractible
  exact (hemiPocketHomeo K).symm.contractibleSpace

private def cpRetRaw {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (z : K.closedPocket) : W U :=
  (K.embHomeo ⟨(half5Ret (K.embHomeo.symm z)).val, hemi4_sub_half5 (half5Ret (K.embHomeo.symm z)).property⟩).val

private theorem cpRet_mem {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (z : K.closedPocket) : cpRetRaw K z ∈ A \ K.openPocket := by
  let rq := half5Ret (K.embHomeo.symm z)
  let w := K.embHomeo ⟨rq.val, hemi4_sub_half5 rq.property⟩
  have hw_hemi : w.val ∈ K.hemiPocket := (K.emb_hemi_iff _).2 rq.property
  have hw_diff : w.val ∈ K.closedPocket \ K.openPocket := K.hemi_eq_diff.symm ▸ hw_hemi
  exact ⟨interior_subset (K.in_interior w.property), hw_diff.2⟩

private def cpRet {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : C(K.closedPocket, ↥(A \ K.openPocket)) where
  toFun z := ⟨cpRetRaw K z, cpRet_mem K z⟩
  continuous_toFun :=
    (continuous_subtype_val.comp (K.embHomeo.continuous.comp
      ((continuous_subtype_val.comp (half5Ret.continuous.comp K.embHomeo.symm.continuous)).subtype_mk
        fun z => hemi4_sub_half5 (half5Ret (K.embHomeo.symm z)).property))).subtype_mk (cpRet_mem K)

private theorem cpRet_fixes {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (z : K.closedPocket) (hz : z.val ∉ K.openPocket) :
    (cpRet K z).val = z.val := by
  have hzH : z.val ∈ K.hemiPocket := K.hemi_eq_diff ▸ ⟨z.property, hz⟩
  let q := K.embHomeo.symm z
  have hqz : (K.embHomeo q).val = z.val := congrArg Subtype.val (K.embHomeo.apply_symm_apply z)
  have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqz.symm ▸ hzH)
  change (K.embHomeo ⟨(half5Ret q).val, _⟩).val = z.val
  have heq : (⟨(half5Ret q).val, hemi4_sub_half5 (half5Ret q).property⟩ : Half5) = q :=
    Subtype.ext (half5Ret_fixes hqH)
  rw [heq]; exact hqz

def retAA' {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : C(A, ↥(A \ K.openPocket)) := by
  classical
  let A' := A \ K.openPocket
  let rfun : A → A' := fun x =>
    if hx : x.val ∈ K.closedPocket then cpRet K ⟨x.val, hx⟩
    else ⟨x.val, x.property, fun hop => hx (K.open_sub_closed hop)⟩
  let SA' : Set A := {x : A | x.val ∈ A'}
  let SCP : Set A := {x : A | x.val ∈ K.closedPocket}
  have hSA' : IsClosed SA' := (hA.inter K.open_isOpen.isClosed_compl).preimage continuous_subtype_val
  have hSCP : IsClosed SCP := K.closed_isCompact.isClosed.preimage continuous_subtype_val
  have hcover : ∀ x : A, x ∈ SA' ∪ SCP := fun x =>
    by_cases (fun h : x.val ∈ K.openPocket => Or.inr (K.open_sub_closed h))
      (fun h => Or.inl ⟨x.property, h⟩)
  have hrA' : Continuous (SA'.domRestrict rfun) := by
    have hc : Continuous (fun z : SA' => (⟨z.val.val, z.property⟩ : A')) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact hc.congr fun z => Subtype.ext (by
      change z.val.val = (rfun z.val).val; dsimp only [rfun]
      by_cases hx : z.val.val ∈ K.closedPocket
      · rw [dite_eq_left hx]; exact (cpRet_fixes K ⟨z.val.val, hx⟩ z.property.2).symm
      · rw [dite_eq_right hx])
  have hrCP : Continuous (SCP.domRestrict rfun) := by
    have hc : Continuous (fun z : SCP => cpRet K ⟨z.val.val, z.property⟩) :=
      (cpRet K).continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact hc.congr fun z => by
      have hz : z.val.val ∈ K.closedPocket := z.property
      change cpRet K ⟨z.val.val, hz⟩ = rfun z.val; dsimp only [rfun]; rw [dite_eq_left hz]
  exact ⟨rfun, continuous_of_closed_cover hSA' hSCP hcover hrA' hrCP⟩

theorem retAA'_fixes {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (x : A) (hx : x.val ∈ A \ K.openPocket) :
    (retAA' hA K x).val = x.val := by
  classical
  change (if h : x.val ∈ K.closedPocket then cpRet K ⟨x.val, h⟩ else _).val = x.val
  by_cases h : x.val ∈ K.closedPocket
  · rw [dite_eq_left h]; exact cpRet_fixes K ⟨x.val, h⟩ hx.2
  · rw [dite_eq_right h]

theorem retAA'_leftInv {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : LeftInverse (retAA' hA K) (inc (A \ K.openPocket) A sdiff_subset) :=
  fun x => Subtype.ext (retAA'_fixes hA K _ x.property)

private def cpDef {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : C(unitInterval × K.closedPocket, A) where
  toFun p :=
    let w := K.embHomeo (half5Deform (p.1, K.embHomeo.symm p.2))
    ⟨w.val, interior_subset (K.in_interior w.property)⟩
  continuous_toFun :=
    (continuous_subtype_val.comp (K.embHomeo.continuous.comp
      (half5Deform.continuous.comp (continuous_fst.prodMk
        (K.embHomeo.symm.continuous.comp continuous_snd))))).subtype_mk _

def defAA' {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : C(unitInterval × A, A) := by
  classical
  let A' := A \ K.openPocket
  let dfun : unitInterval × A → A := fun p =>
    if hx : p.2.val ∈ K.closedPocket then cpDef K (p.1, ⟨p.2.val, hx⟩) else p.2
  let SA' : Set (unitInterval × A) := {p | p.2.val ∈ A'}
  let SCP : Set (unitInterval × A) := {p | p.2.val ∈ K.closedPocket}
  have hSA' : IsClosed SA' := (hA.inter K.open_isOpen.isClosed_compl).preimage (continuous_subtype_val.comp continuous_snd)
  have hSCP : IsClosed SCP := K.closed_isCompact.isClosed.preimage (continuous_subtype_val.comp continuous_snd)
  have hcover : ∀ p : unitInterval × A, p ∈ SA' ∪ SCP := fun p =>
    by_cases (fun h : p.2.val ∈ K.openPocket => Or.inr (K.open_sub_closed h))
      (fun h => Or.inl ⟨p.2.property, h⟩)
  have hdA' : Continuous (SA'.domRestrict dfun) := by
    refine (continuous_snd.comp continuous_subtype_val).congr fun p => Subtype.ext ?_
    change p.val.2.val = (dfun p.val).val; dsimp only [dfun]
    by_cases hx : p.val.2.val ∈ K.closedPocket
    · rw [dite_eq_left hx]
      let z : K.closedPocket := ⟨p.val.2.val, hx⟩
      have hzH : z.val ∈ K.hemiPocket := K.hemi_eq_diff ▸ ⟨hx, p.property.2⟩
      let q := K.embHomeo.symm z
      have hqz : (K.embHomeo q).val = z.val := congrArg Subtype.val (K.embHomeo.apply_symm_apply z)
      have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqz.symm ▸ hzH)
      change z.val = (K.embHomeo (half5Deform (p.val.1, q))).val
      rw [half5Deform_fixes p.val.1 hqH]; exact hqz.symm
    · rw [dite_eq_right hx]
  have hdCP : Continuous (SCP.domRestrict dfun) := by
    have hc : Continuous (fun p : SCP => cpDef K (p.val.1, ⟨p.val.2.val, p.property⟩)) :=
      (cpDef K).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    exact hc.congr fun p => by
      have hz : p.val.2.val ∈ K.closedPocket := p.property
      change cpDef K (p.val.1, ⟨p.val.2.val, hz⟩) = dfun p.val; dsimp only [dfun]; rw [dite_eq_left hz]
  exact ⟨dfun, continuous_of_closed_cover hSA' hSCP hcover hdA' hdCP⟩

theorem defAA'_zero {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (x : A) :
    defAA' hA K (0, x) = inc (A \ K.openPocket) A sdiff_subset (retAA' hA K x) := by
  classical
  apply Subtype.ext
  change (if hx : x.val ∈ K.closedPocket then cpDef K (0, ⟨x.val, hx⟩) else x).val =
    (if hx : x.val ∈ K.closedPocket then cpRet K ⟨x.val, hx⟩ else _).val
  by_cases hx : x.val ∈ K.closedPocket
  · rw [dite_eq_left hx, dite_eq_left hx]
    let q := K.embHomeo.symm ⟨x.val, hx⟩
    change (K.embHomeo (half5Deform (0, q))).val = (K.embHomeo ⟨(half5Ret q).val, _⟩).val
    exact congrArg (fun u : Half5 => (K.embHomeo u).val) (Subtype.ext (half5Deform_zero q))
  · rw [dite_eq_right hx, dite_eq_right hx]

theorem defAA'_one {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (x : A) : defAA' hA K (1, x) = x := by
  classical
  apply Subtype.ext
  change (if hx : x.val ∈ K.closedPocket then cpDef K (1, ⟨x.val, hx⟩) else x).val = x.val
  by_cases hx : x.val ∈ K.closedPocket
  · rw [dite_eq_left hx]
    change (K.embHomeo (half5Deform (1, K.embHomeo.symm ⟨x.val, hx⟩))).val = x.val
    rw [half5Deform_one]; exact congrArg Subtype.val (K.embHomeo.apply_symm_apply ⟨x.val, hx⟩)
  · rw [dite_eq_right hx]

theorem defAA'_fixes {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (t : unitInterval) (x : A) (hx : x.val ∈ A \ K.openPocket) :
    defAA' hA K (t, x) = x := by
  classical
  apply Subtype.ext
  change (if h : x.val ∈ K.closedPocket then cpDef K (t, ⟨x.val, h⟩) else x).val = x.val
  by_cases h : x.val ∈ K.closedPocket
  · rw [dite_eq_left h]
    let z : K.closedPocket := ⟨x.val, h⟩
    have hzH : z.val ∈ K.hemiPocket := K.hemi_eq_diff ▸ ⟨h, hx.2⟩
    let q := K.embHomeo.symm z
    have hqz : (K.embHomeo q).val = z.val := congrArg Subtype.val (K.embHomeo.apply_symm_apply z)
    have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqz.symm ▸ hzH)
    change (K.embHomeo (half5Deform (t, q))).val = x.val
    rw [half5Deform_fixes t hqH]; exact hqz
  · rw [dite_eq_right h]

def pocketHomotopyEquiv {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : ↥(A \ K.openPocket) ≃ₕ A where
  toFun := inc (A \ K.openPocket) A sdiff_subset
  invFun := retAA' hA K
  left_inv := (show (retAA' hA K).comp (inc (A \ K.openPocket) A sdiff_subset) = .id _ from
    ContinuousMap.ext (retAA'_leftInv hA K)) ▸ ContinuousMap.Homotopic.refl _
  right_inv := ⟨{ toFun := defAA' hA K, map_zero_left := defAA'_zero hA K, map_one_left := defAA'_one hA K }⟩

theorem pocket_inv5 {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (h5 : H1.Inv5 A) : H1.Inv5 (A \ K.openPocket) := by
  intro x
  let A' := A \ K.openPocket
  have hxU : x.val ∈ frontier A ∪ K.hemiPocket := K.frontier_eq ▸ x.property
  have hsubA : frontier A ⊆ frontier A' := K.frontier_eq.symm ▸ subset_union_left
  have hsubH : K.hemiPocket ⊆ frontier A' := K.frontier_eq.symm ▸ subset_union_right
  rcases hxU with hxA | hxH
  · have hCl : IsClopen {z : frontier A' | z.val ∈ frontier A} :=
      ⟨isClosed_frontier.preimage continuous_subtype_val, by
        rw [show {z : frontier A' | z.val ∈ frontier A} = {z | z.val ∉ K.hemiPocket} from Set.ext fun z =>
          ⟨fun a b => disjoint_left.1 K.frontier_disjoint a b,
           fun hn => (show z.val ∈ frontier A ∪ K.hemiPocket by rw [← K.frontier_eq]; exact z.property).resolve_right hn⟩]
        exact K.hemi_isCompact.isClosed.isOpen_compl.preimage continuous_subtype_val⟩
    have hbij := clopenSub_pi1_bijective hsubA hCl ⟨x.val, hxA⟩
    have := h5 ⟨x.val, hxA⟩
    have hsub : Subsingleton (FundamentalGroup (frontier A') (inc (frontier A) (frontier A') hsubA ⟨x.val, hxA⟩)) :=
      ⟨fun u v => by obtain ⟨a, rfl⟩ := hbij.2 u; obtain ⟨b, rfl⟩ := hbij.2 v; exact congrArg _ (Subsingleton.elim a b)⟩
    exact (show inc (frontier A) (frontier A') hsubA ⟨x.val, hxA⟩ = x from Subtype.ext rfl) ▸ hsub
  · have hCl : IsClopen {z : frontier A' | z.val ∈ K.hemiPocket} :=
      ⟨K.hemi_isCompact.isClosed.preimage continuous_subtype_val, by
        rw [show {z : frontier A' | z.val ∈ K.hemiPocket} = {z | z.val ∉ frontier A} from Set.ext fun z =>
          ⟨fun b a => disjoint_left.1 K.frontier_disjoint a b,
           fun hn => (show z.val ∈ frontier A ∪ K.hemiPocket by rw [← K.frontier_eq]; exact z.property).resolve_left hn⟩]
        exact isClosed_frontier.isOpen_compl.preimage continuous_subtype_val⟩
    have hbij := clopenSub_pi1_bijective hsubH hCl ⟨x.val, hxH⟩
    let : ContractibleSpace K.hemiPocket := hemiPocket_contractible K
    have hsub : Subsingleton (FundamentalGroup (frontier A') (inc K.hemiPocket (frontier A') hsubH ⟨x.val, hxH⟩)) :=
      ⟨fun u v => by obtain ⟨a, rfl⟩ := hbij.2 u; obtain ⟨b, rfl⟩ := hbij.2 v; exact congrArg _ (Subsingleton.elim a b)⟩
    exact (show inc K.hemiPocket (frontier A') hsubH ⟨x.val, hxH⟩ = x from Subtype.ext rfl) ▸ hsub

theorem pocket_inv1 {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (h1 : H1.Inv1 A) : H1.Inv1 (A \ K.openPocket) := by
  intro x hcomp
  let xA : A := inc (A \ K.openPocket) A sdiff_subset x
  let CA : Set A := connectedComponent xA
  have hret_sub : retAA' hA K '' CA ⊆ connectedComponent x := by
    have hconn : IsConnected (retAA' hA K '' CA) := isConnected_connectedComponent.image _ (retAA' hA K).continuous.continuousOn
    have hx_mem : x ∈ retAA' hA K '' CA := ⟨xA, mem_connectedComponent, retAA'_leftInv hA K x⟩
    exact hconn.isPreconnected.subset_connectedComponent hx_mem
  have hamb_closed : IsClosed ((Subtype.val : A → W U) '' CA) :=
    hA.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hamb_sub : (Subtype.val : A → W U) '' CA ⊆
      ((Subtype.val : ↥(A \ K.openPocket) → W U) '' connectedComponent x) ∪ K.closedPocket := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hcp : y.val ∈ K.closedPocket
    · exact Or.inr hcp
    · have hy' : y.val ∈ A \ K.openPocket := ⟨y.property, fun hop => hcp (K.open_sub_closed hop)⟩
      exact Or.inl ⟨retAA' hA K y, hret_sub ⟨y, hy, rfl⟩, retAA'_fixes hA K y hy'⟩
  have hamb_comp : IsCompact ((Subtype.val : A → W U) '' CA) :=
    ((hcomp.image continuous_subtype_val).union K.closed_isCompact).of_isClosed_subset hamb_closed hamb_sub
  exact h1 xA (Topology.IsInducing.subtypeVal.isCompact_iff.2 hamb_comp)

end PocketRetract
end Poincare4D.H2N
