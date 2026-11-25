import H2PFaceMapsR2

/-! Disjoint-triad `Pi1Data` decomposition and unconditional `Pi1Data` on all short
slabs of `designedFitR2`, reducing `Pi1Data` of `Yplus i` and `Qplus i` on R2 to
`Pi1Data` of the pushed raw chambers `yChamber O i` and `qChamber O i`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff ContinuousMap FundamentalGroupoid

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X DifferentialGeometry.Topology

private theorem pi1_map_injective_of_retract {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (j : C(A, B)) (r : C(B, A)) (hr : LeftInverse r j) (x : A) :
    Injective (FundamentalGroup.map j x) := by
  let back (q : Path.Homotopic.Quotient (j x) (j x)) : Path.Homotopic.Quotient x x :=
    (q.map r).cast (hr x).symm (hr x).symm
  have hret (p : Path.Homotopic.Quotient x x) : back (p.map j) = p := by
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      change Path.Homotopic.Quotient.mk (((p.map j.continuous).map r.continuous).cast (hr x).symm (hr x).symm) = _
      congr 1; ext t; exact hr (p t)
  intro a b hab; apply End.homEquiv.injective
  have h1 : a.toArrow.map j = b.toArrow.map j := congrArg (fun u : FundamentalGroup B (j x) => u.toArrow) hab
  exact (hret a.toArrow).symm.trans ((congrArg back h1).trans (hret b.toArrow))

theorem clopenSub_joined {X : Type} [TopologicalSpace X] {C Y : Set X} (hCY : C ⊆ Y)
    (hCl : IsClopen {z : Y | z.val ∈ C}) (c : C) (u : Y) (hJ : Joined (inc C Y hCY c) u) :
    ∃ hu : u.val ∈ C, Joined c ⟨u.val, hu⟩ := by
  obtain ⟨γ⟩ := hJ
  have hsub : range γ ⊆ {z : Y | z.val ∈ C} :=
    (isPreconnected_range γ.continuous).subset_left_of_subset_union hCl.2 hCl.1.isOpen_compl
      disjoint_compl_right (fun _ _ => em _) ⟨inc C Y hCY c, ⟨0, γ.source⟩, c.property⟩
  have hu : u.val ∈ C := γ.target ▸ hsub (mem_range_self 1)
  exact ⟨hu, ⟨{ toFun := fun t => ⟨(γ t).val, hsub (mem_range_self t)⟩
                continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
                source' := Subtype.ext (congrArg (fun v : Y => v.val) γ.source)
                target' := Subtype.ext (congrArg (fun v : Y => v.val) γ.target) }⟩⟩

theorem clopenSub_pi1_bijective {X : Type} [TopologicalSpace X] {C Y : Set X} (hCY : C ⊆ Y)
    (hCl : IsClopen {z : Y | z.val ∈ C}) (c₀ : C) :
    Bijective (FundamentalGroup.map (inc C Y hCY) c₀) := by
  classical
  let j := inc C Y hCY; let S : Set Y := {z | z.val ∈ C}
  let rfun : Y → C := fun z => if hz : z.val ∈ C then ⟨z.val, hz⟩ else c₀
  have hrS : Continuous (S.domRestrict rfun) := by
    have hc : Continuous (fun z : S => (⟨z.val.val, z.property⟩ : C)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact hc.congr fun z => by
      have hz' : z.val.val ∈ C := z.property
      change (⟨z.val.val, hz'⟩ : C) = rfun z.val; dsimp only [rfun]; rw [dite_eq_left hz']
  have hrSc : Continuous (Sᶜ.domRestrict rfun) :=
    continuous_const.congr fun z => by
      have hz' : z.val.val ∉ C := z.property
      change c₀ = rfun z.val; dsimp only [rfun]; rw [dite_eq_right hz']
  let r : C(Y, C) := ⟨rfun, continuous_of_closed_cover hCl.1 hCl.2.isClosed_compl (fun _ => em _) hrS hrSc⟩
  have hrj : LeftInverse r j := fun x => Subtype.ext (by
    change (if hz : x.val ∈ C then (⟨x.val, hz⟩ : C) else c₀).val = x.val; rw [dite_eq_left x.property])
  refine ⟨pi1_map_injective_of_retract j r hrj c₀, fun u => ?_⟩
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective u.toArrow
  have hsub : range p ⊆ S :=
    (isPreconnected_range p.continuous).subset_left_of_subset_union hCl.2 hCl.1.isOpen_compl
      disjoint_compl_right (fun _ _ => em _) ⟨j c₀, ⟨0, p.source⟩, c₀.property⟩
  let q : Path c₀ c₀ :=
    { toFun := fun t => ⟨(p t).val, hsub (mem_range_self t)⟩
      continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun v : Y => v.val) p.source)
      target' := Subtype.ext (congrArg (fun v : Y => v.val) p.target) }
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q), ?_⟩
  apply End.homEquiv.injective
  change Path.Homotopic.Quotient.mk (q.map j.continuous) = u.toArrow; rw [← hp]; rfl

private theorem bijective_iff_of_comm {α β γ δ : Type*} {f : α → β} {g : γ → δ}
    {i : α → γ} {j : β → δ} (hi : Bijective i) (hj : Bijective j)
    (hcomm : ∀ x, j (f x) = g (i x)) : Bijective f ↔ Bijective g := by
  have hc : j ∘ f = g ∘ i := funext hcomm
  refine ⟨fun hf => ?_, fun hg => ?_⟩
  · have hgi : Bijective (g ∘ i) := hc ▸ hj.comp hf
    exact ⟨fun u v huv => by obtain ⟨a, rfl⟩ := hi.2 u; obtain ⟨b, rfl⟩ := hi.2 v; exact congrArg i (hgi.1 huv),
           fun d => by obtain ⟨a, ha⟩ := hgi.2 d; exact ⟨i a, ha⟩⟩
  · have hjf : Bijective (j ∘ f) := hc.symm ▸ hg.comp hi
    exact ⟨fun a b hab => hjf.1 (congrArg j hab), fun b => by obtain ⟨a, ha⟩ := hjf.2 (j b); exact ⟨a, hj.1 ha⟩⟩

theorem pi1Iso_disjoint_union {X : Type} [TopologicalSpace X] {A₁ A₂ B₁ B₂ : Set X}
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hd : Disjoint B₁ B₂) (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) :
    Pi1Iso (A₁ ∪ A₂) (B₁ ∪ B₂) (union_subset (h₁.trans subset_union_left) (h₂.trans subset_union_right)) ↔
      Pi1Iso A₁ B₁ h₁ ∧ Pi1Iso A₂ B₂ h₂ := by
  let h := union_subset (h₁.trans subset_union_left) (h₂.trans subset_union_right)
  have hClB₁ : IsClopen {z : ↥(B₁ ∪ B₂) | z.val ∈ B₁} := ⟨hB₁.preimage continuous_subtype_val, by
    rw [show {z : ↥(B₁ ∪ B₂) | z.val ∈ B₁} = {z | z.val ∉ B₂} from Set.ext fun z =>
      ⟨fun a b => disjoint_left.1 hd a b, fun hn => z.property.resolve_right hn⟩]
    exact hB₂.isOpen_compl.preimage continuous_subtype_val⟩
  have hClB₂ : IsClopen {z : ↥(B₁ ∪ B₂) | z.val ∈ B₂} := ⟨hB₂.preimage continuous_subtype_val, by
    rw [show {z : ↥(B₁ ∪ B₂) | z.val ∈ B₂} = {z | z.val ∉ B₁} from Set.ext fun z =>
      ⟨fun b a => disjoint_left.1 hd a b, fun hn => z.property.resolve_left hn⟩]
    exact hB₁.isOpen_compl.preimage continuous_subtype_val⟩
  have hClA₁ : IsClopen {z : ↥(A₁ ∪ A₂) | z.val ∈ A₁} :=
    ⟨by rw [show {z : ↥(A₁ ∪ A₂) | z.val ∈ A₁} = {z | z.val ∈ B₁} from Set.ext fun z =>
          ⟨fun a => h₁ a, fun b => z.property.resolve_right fun a2 => disjoint_left.1 hd b (h₂ a2)⟩]
        exact hB₁.preimage continuous_subtype_val,
     by rw [show {z : ↥(A₁ ∪ A₂) | z.val ∈ A₁} = {z | z.val ∉ B₂} from Set.ext fun z =>
          ⟨fun a b => disjoint_left.1 hd (h₁ a) b, fun hn => z.property.resolve_right fun a2 => hn (h₂ a2)⟩]
        exact hB₂.isOpen_compl.preimage continuous_subtype_val⟩
  have hClA₂ : IsClopen {z : ↥(A₁ ∪ A₂) | z.val ∈ A₂} :=
    ⟨by rw [show {z : ↥(A₁ ∪ A₂) | z.val ∈ A₂} = {z | z.val ∈ B₂} from Set.ext fun z =>
          ⟨fun a => h₂ a, fun b => z.property.resolve_left fun a1 => disjoint_left.1 hd (h₁ a1) b⟩]
        exact hB₂.preimage continuous_subtype_val,
     by rw [show {z : ↥(A₁ ∪ A₂) | z.val ∈ A₂} = {z | z.val ∉ B₁} from Set.ext fun z =>
          ⟨fun a b => disjoint_left.1 hd b (h₂ a), fun hn => z.property.resolve_left fun a1 => hn (h₁ a1)⟩]
        exact hB₁.isOpen_compl.preimage continuous_subtype_val⟩
  have hbij₁ (x : A₁) : Bijective (FundamentalGroup.map (inc A₁ B₁ h₁) x) ↔
      Bijective (FundamentalGroup.map (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h) (inc A₁ (A₁ ∪ A₂) subset_union_left x)) :=
    bijective_iff_of_comm (clopenSub_pi1_bijective subset_union_left hClA₁ x)
      (clopenSub_pi1_bijective subset_union_left hClB₁ (inc A₁ B₁ h₁ x)) fun _ => by
        rw [← B1X.pi1_map_comp_apply, ← B1X.pi1_map_comp_apply]; rfl
  have hbij₂ (x : A₂) : Bijective (FundamentalGroup.map (inc A₂ B₂ h₂) x) ↔
      Bijective (FundamentalGroup.map (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h) (inc A₂ (A₁ ∪ A₂) subset_union_right x)) :=
    bijective_iff_of_comm (clopenSub_pi1_bijective subset_union_right hClA₂ x)
      (clopenSub_pi1_bijective subset_union_right hClB₂ (inc A₂ B₂ h₂ x)) fun _ => by
        rw [← B1X.pi1_map_comp_apply, ← B1X.pi1_map_comp_apply]; rfl
  constructor
  · rintro ⟨hsurj, hinj, hbij⟩
    refine ⟨⟨?_, ?_, fun x => (hbij₁ x).2 (hbij _)⟩, ⟨?_, ?_, fun x => (hbij₂ x).2 (hbij _)⟩⟩
    · intro y; obtain ⟨x, hxJ⟩ := hsurj (inc B₁ (B₁ ∪ B₂) subset_union_left y)
      obtain ⟨hxB1, hJy⟩ := clopenSub_joined subset_union_left hClB₁ y (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h x) hxJ.symm
      exact ⟨⟨x.val, x.property.resolve_right fun ha2 => disjoint_left.1 hd hxB1 (h₂ ha2)⟩, hJy.symm⟩
    · intro x y ⟨γ⟩
      exact (clopenSub_joined subset_union_left hClA₁ x (inc A₁ (A₁ ∪ A₂) subset_union_left y)
        (hinj (inc A₁ (A₁ ∪ A₂) subset_union_left x) (inc A₁ (A₁ ∪ A₂) subset_union_left y)
          ⟨γ.map (inc B₁ (B₁ ∪ B₂) subset_union_left).continuous⟩)).2
    · intro y; obtain ⟨x, hxJ⟩ := hsurj (inc B₂ (B₁ ∪ B₂) subset_union_right y)
      obtain ⟨hxB2, hJy⟩ := clopenSub_joined subset_union_right hClB₂ y (inc (A₁ ∪ A₂) (B₁ ∪ B₂) h x) hxJ.symm
      exact ⟨⟨x.val, x.property.resolve_left fun ha1 => disjoint_left.1 hd (h₁ ha1) hxB2⟩, hJy.symm⟩
    · intro x y ⟨γ⟩
      exact (clopenSub_joined subset_union_right hClA₂ x (inc A₂ (A₁ ∪ A₂) subset_union_right y)
        (hinj (inc A₂ (A₁ ∪ A₂) subset_union_right x) (inc A₂ (A₁ ∪ A₂) subset_union_right y)
          ⟨γ.map (inc B₂ (B₁ ∪ B₂) subset_union_right).continuous⟩)).2
  · rintro ⟨⟨hs1, hi1, hb1⟩, ⟨hs2, hi2, hb2⟩⟩
    refine ⟨fun y => ?_, fun x y hJ => ?_, fun x => ?_⟩
    · rcases y.property with hy1 | hy2
      · obtain ⟨x, ⟨γ⟩⟩ := hs1 ⟨y.val, hy1⟩
        exact ⟨inc A₁ (A₁ ∪ A₂) subset_union_left x, ⟨γ.map (inc B₁ (B₁ ∪ B₂) subset_union_left).continuous⟩⟩
      · obtain ⟨x, ⟨γ⟩⟩ := hs2 ⟨y.val, hy2⟩
        exact ⟨inc A₂ (A₁ ∪ A₂) subset_union_right x, ⟨γ.map (inc B₂ (B₁ ∪ B₂) subset_union_right).continuous⟩⟩
    · rcases x.property with hx1 | hx2
      · obtain ⟨hyB1, hJB⟩ := clopenSub_joined subset_union_left hClB₁ (inc A₁ B₁ h₁ ⟨x.val, hx1⟩) _ hJ
        obtain ⟨δ⟩ := hi1 ⟨x.val, hx1⟩ ⟨y.val, y.property.resolve_right fun ha2 => disjoint_left.1 hd hyB1 (h₂ ha2)⟩ hJB
        exact ⟨δ.map (inc A₁ (A₁ ∪ A₂) subset_union_left).continuous⟩
      · obtain ⟨hyB2, hJB⟩ := clopenSub_joined subset_union_right hClB₂ (inc A₂ B₂ h₂ ⟨x.val, hx2⟩) _ hJ
        obtain ⟨δ⟩ := hi2 ⟨x.val, hx2⟩ ⟨y.val, y.property.resolve_left fun ha1 => disjoint_left.1 hd (h₁ ha1) hyB2⟩ hJB
        exact ⟨δ.map (inc A₂ (A₁ ∪ A₂) subset_union_right).continuous⟩
    · exact x.property.elim (fun hx1 => (hbij₁ ⟨x.val, hx1⟩).1 (hb1 ⟨x.val, hx1⟩))
        (fun hx2 => (hbij₂ ⟨x.val, hx2⟩).1 (hb2 ⟨x.val, hx2⟩))

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem pi1Data_disjointTriadUnion (A B : RelTriad U) (hd : Disjoint A.carrier B.carrier) :
    Pi1Data (disjointTriadUnion A B hd) ↔ Pi1Data A ∧ Pi1Data B := by
  constructor
  · intro h
    have hl := (pi1Iso_disjoint_union A.compact.isClosed B.compact.isClosed hd A.lower_in B.lower_in).1 h.lower
    have hu := (pi1Iso_disjoint_union A.compact.isClosed B.compact.isClosed hd A.upper_in B.upper_in).1 h.upper
    exact ⟨B1X.pi1Data_of_face_isos hl.1 hu.1, B1X.pi1Data_of_face_isos hl.2 hu.2⟩
  · rintro ⟨hA, hB⟩
    exact B1X.pi1Data_of_face_isos
      ((pi1Iso_disjoint_union A.compact.isClosed B.compact.isClosed hd A.lower_in B.lower_in).2 ⟨hA.lower, hB.lower⟩)
      ((pi1Iso_disjoint_union A.compact.isClosed B.compact.isClosed hd A.upper_in B.upper_in).2 ⟨hA.upper, hB.upper⟩)

private theorem pi1Data_of_eq {A B : RelTriad U}
    (hC : A.carrier = B.carrier) (hL : A.lower = B.lower) (hU : A.upper = B.upper) (hA : Pi1Data A) : Pi1Data B := by
  refine B1X.pi1Data_of_face_isos ?_ ?_
  · cases A; cases B; dsimp only at hC hL; subst hC; subst hL; exact hA.lower
  · cases A; cases B; dsimp only at hC hU; subst hC; subst hU; exact hA.upper

private theorem pi1Iso_of_simplyConnected {X : Type} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B)
    (hA_ne : Nonempty A) (hA_pc : PathConnectedSpace A) (hB_pc : PathConnectedSpace B)
    (hA_sc : ∀ x : A, Subsingleton (FundamentalGroup A x))
    (hB_sc : ∀ y : B, Subsingleton (FundamentalGroup B y)) : Pi1Iso A B h := by
  obtain ⟨a₀⟩ := hA_ne
  refine ⟨fun y => ⟨a₀, PathConnectedSpace.joined _ _⟩, fun x y _ => PathConnectedSpace.joined x y, fun x => ?_⟩
  have := hA_sc x; have := hB_sc (inc A B h x)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩

private theorem ballSlab_pi1Data (O : AnchoredOutput seed) (i : ℕ)
    (B : H2L.CoordinateFootprint (P ⊕ U)) : Pi1Data (ballSlab O i B) := by
  let b0 : Ball4 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let : ContractibleSpace Ball4 :=
    (convex_closedBall (0 : Euclidean4) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hB4_thin : ∀ x y : Ball4, Subsingleton (Path.Homotopic.Quotient x y) := fun _ _ => inferInstance
  have hI_thin : ∀ x y : unitInterval, Subsingleton (Path.Homotopic.Quotient x y) := fun _ _ => inferInstance
  have hCyl_thin : ∀ x y : BallCyl, Subsingleton (Path.Homotopic.Quotient x y) := fun x y => by
    constructor; intro p q
    rw [← Path.Homotopic.prod_projLeft_projRight p, ← Path.Homotopic.prod_projLeft_projRight q]
    exact congrArg₂ Path.Homotopic.prod ((hB4_thin x.1 y.1).elim _ _) ((hI_thin x.2 y.2).elim _ _)
  let eC := ballSlabHomeo O i B
  have hCar_pc : PathConnectedSpace (ballSlab O i B).carrier := eC.surjective.pathConnectedSpace eC.continuous
  have hCar_sc : ∀ y : (ballSlab O i B).carrier, Subsingleton (FundamentalGroup (ballSlab O i B).carrier y) := fun y => by
    have := B1X.thin_paths_of_retract ⟨eC.symm, eC.symm.continuous⟩ ⟨eC, eC.continuous⟩ eC.apply_symm_apply hCyl_thin y y
    exact End.homEquiv.injective.subsingleton
  have slice_iso (a₀ : WidthTwo) (hsub : (boundaryCollar U).map '' (B.carrier ×ˢ {a₀}) ⊆ (ballSlab O i B).carrier) :
      Pi1Iso ((boundaryCollar U).map '' (B.carrier ×ˢ {a₀})) (ballSlab O i B).carrier hsub := by
    let F := (boundaryCollar U).map '' (B.carrier ×ˢ {a₀})
    let f_raw : Ball4 → W U := fun u => (boundaryCollar U).map ((ballToBaseHomeo B u).val, a₀)
    have hf_cont : Continuous f_raw := (boundaryCollar U).map.continuous.comp
      ((continuous_subtype_val.comp (ballToBaseHomeo B).continuous).prodMk continuous_const)
    have hf_inj : Injective f_raw := fun u v huv =>
      (ballToBaseHomeo B).injective (Subtype.ext (congrArg Prod.fst ((boundaryCollar U).embedding.injective huv)))
    have hf_range : range f_raw = F := Set.ext fun x => ⟨by
      rintro ⟨u, rfl⟩; exact ⟨((ballToBaseHomeo B u).val, a₀), ⟨(ballToBaseHomeo B u).property, rfl⟩, rfl⟩, by
      rintro ⟨⟨p, a⟩, ⟨hp, rfl⟩, rfl⟩; refine ⟨(ballToBaseHomeo B).symm ⟨p, hp⟩, ?_⟩
      change (boundaryCollar U).map ((ballToBaseHomeo B ((ballToBaseHomeo B).symm ⟨p, hp⟩)).val, a) = _
      rw [(ballToBaseHomeo B).apply_symm_apply]⟩
    let eF : Ball4 ≃ₜ F := (hf_cont.isClosedEmbedding hf_inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hf_range)
    have hF_sc : ∀ x : F, Subsingleton (FundamentalGroup F x) := fun x => by
      have := B1X.thin_paths_of_retract ⟨eF.symm, eF.symm.continuous⟩ ⟨eF, eF.continuous⟩ eF.apply_symm_apply hB4_thin x x
      exact End.homEquiv.injective.subsingleton
    exact pi1Iso_of_simplyConnected hsub ⟨eF b0⟩ (eF.surjective.pathConnectedSpace eF.continuous) hCar_pc hF_sc hCar_sc
  exact B1X.pi1Data_of_face_isos (slice_iso collarZero (ballSlab O i B).lower_in)
    (slice_iso (shortDepth O i) (ballSlab O i B).upper_in)

theorem slabTriadR2_pi1Data (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    Pi1Data (slabTriadOf (designedFitR2 O) i j) := by
  let F := designedFitR2 O i
  have single (B : H2L.CoordinateFootprint (P ⊕ U)) (hEq : baseOf (designedFitR2 O) i j = B.carrier) :
      Pi1Data (slabTriadOf (designedFitR2 O) i j) :=
    pi1Data_of_eq (by simp [ballSlab, slabTriadOf, footprintTriad, hEq])
      (by simp [ballSlab, slabTriadOf, footprintTriad, hEq])
      (by simp [ballSlab, slabTriadOf, footprintTriad, hEq]) (ballSlab_pi1Data O i B)
  cases j with
  | yToward => exact single F.upperY F.yt_eq
  | qAway => exact single F.upperQAway F.qa_eq
  | qToward => exact single F.upperQToward F.qt_eq
  | yAway =>
    by_cases hi : i = 0
    · subst hi
      have hEq0 : baseOf (designedFitR2 O) 0 .yAway = (designedFitR2 O 0).bottomResident.carrier := by
        change (designedFitR2 O 0).yAway = _; rw [(designedFitR2 O 0).bottom_eq, designedFitR2_zero_no_extra O]; simp
      exact pi1Data_of_eq (by simp [ballSlab, slabTriadOf, footprintTriad, hEq0])
        (by simp [ballSlab, slabTriadOf, footprintTriad, hEq0])
        (by simp [ballSlab, slabTriadOf, footprintTriad, hEq0]) (ballSlab_pi1Data O 0 (designedFitR2 O 0).bottomResident)
    · obtain ⟨E, hE, hdB⟩ := fit_positive_away_clearance O F (joint_first_pos_of_index_pos O (Nat.pos_of_ne_zero hi))
      have hEq : baseOf (designedFitR2 O) i .yAway = F.bottomResident.carrier ∪ E.carrier := by
        change F.yAway = _; rw [F.bottom_eq, hE]; rfl
      have hdC : Disjoint (ballSlab O i F.bottomResident).carrier (ballSlab O i E).carrier :=
        disjoint_left.2 fun _ ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩ =>
          disjoint_left.1 hdB hp.1 (((boundaryCollar U).embedding.injective (hpx.trans hqx.symm)) ▸ hq.1)
      exact pi1Data_of_eq
        (by change (boundaryCollar U).map '' _ ∪ (boundaryCollar U).map '' _ = (boundaryCollar U).map '' _
            rw [← image_union, ← union_prod, hEq])
        (by change (boundaryCollar U).map '' _ ∪ (boundaryCollar U).map '' _ = (boundaryCollar U).map '' _
            rw [← image_union, ← union_prod, hEq])
        (by change (boundaryCollar U).map '' _ ∪ (boundaryCollar U).map '' _ = (boundaryCollar U).map '' _
            rw [← image_union, ← union_prod, hEq])
        ((pi1Data_disjointTriadUnion _ _ hdC).2 ⟨ballSlab_pi1Data O i F.bottomResident, ballSlab_pi1Data O i E⟩)

theorem ySlabMarksR2_pi1Data (O : AnchoredOutput seed) (i : ℕ) : Pi1Data (ySlabMarksOf (designedFitR2 O) i) :=
  (pi1Data_disjointTriadUnion _ _ _).2 ⟨slabTriadR2_pi1Data O i .yAway, slabTriadR2_pi1Data O i .yToward⟩
theorem qSlabMarksR2_pi1Data (O : AnchoredOutput seed) (i : ℕ) : Pi1Data (qSlabMarksOf (designedFitR2 O) i) :=
  (pi1Data_disjointTriadUnion _ _ _).2 ⟨slabTriadR2_pi1Data O i .qAway, slabTriadR2_pi1Data O i .qToward⟩

theorem yplus_pi1Data_iff_chamber (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Pi1Data ((jointLayoutR2 O B X).Yplus i) ↔ Pi1Data (yChamber O i) :=
  (pi1Data_disjointTriadUnion (yChamber O i) (ySlabMarksOf (designedFitR2 O) i) _).trans (and_iff_left (ySlabMarksR2_pi1Data O i))
theorem qplus_pi1Data_iff_chamber (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Pi1Data ((jointLayoutR2 O B X).Qplus i) ↔ Pi1Data (qChamber O i) :=
  (pi1Data_disjointTriadUnion (qChamber O i) (qSlabMarksOf (designedFitR2 O) i) _).trans (and_iff_left (qSlabMarksR2_pi1Data O i))

end Poincare4D.H2N
