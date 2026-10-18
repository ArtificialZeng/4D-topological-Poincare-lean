import QuotientEnds

/-! Extend the actual complement comparison to the nonshrinking target
DECOMPOSITION QUOTIENT. The original target branch intersections are never
asserted to be points, and no target metric or shrinking certificate is used. -/
noncomputable section
set_option autoImplicit false
namespace CassonDecompositionEnds
open Set Metric Topology Filter Function
universe u v
variable {width : ℕ→ℕ}
variable {parent : ∀ n,Fin (width (n+1))→Fin (width n)}
variable {X : Type u} [MetricSpace X]
variable {H : Type v} [TopologicalSpace H] [T2Space H]
variable (S : ShrinkingEnds.Scheme X parent) (T : Regions parent H)

/-- The end values lie in the genuine target quotient, not in chosen points
of the original handle. Off the limit this is the original d followed by q. -/
def extension (d : (S.limitSetᶜ : Set X)≃ₜ(T.limitSetᶜ : Set H)) (x : X) : T.Space := by
  classical
  exact if hx : x∈S.limitSet then T.endPoint (S.homeomorph.symm ⟨x,hx⟩)
  else T.quotientMap (d ⟨x,hx⟩)

theorem extension_on_end (d : (S.limitSetᶜ : Set X)≃ₜ(T.limitSetᶜ : Set H))
    (b : Branch parent) : extension S T d (S.point b)=T.endPoint b := by
  have hx : S.point b∈S.limitSet := (S.homeomorph b).property
  simp only [extension,dite_eq_left hx]
  change T.endPoint (S.homeomorph.symm (S.homeomorph b))=T.endPoint b
  rw [S.homeomorph.symm_apply_apply]

theorem extension_on_complement (d : (S.limitSetᶜ : Set X)≃ₜ(T.limitSetᶜ : Set H))
    (x : (S.limitSetᶜ : Set X)) : extension S T d x=T.quotientMap (d x) := by
  have hx : x.val∉S.limitSet:=x.property
  simp only [extension,dite_eq_right hx]

theorem endPoint_not_off_limit (b : Branch parent) (x : (T.limitSetᶜ : Set H)) :
    T.endPoint b≠T.quotientMap x := by
  intro he
  have hx : x.val∈T.branchFiber b := (T.related_branchPoint_iff b x).mp
    ((T.quotientMap_eq_iff _ _).mp he)
  exact x.property (T.branchFiber_subset_limit b hx)

theorem extension_injective (d : (S.limitSetᶜ : Set X)≃ₜ(T.limitSetᶜ : Set H)) :
    Injective (extension S T d) := by
  intro x y he
  by_cases hx : x∈S.limitSet
  · by_cases hy : y∈S.limitSet
    · let b:=S.homeomorph.symm ⟨x,hx⟩
      let c:=S.homeomorph.symm ⟨y,hy⟩
      have hb : S.point b=x := congrArg Subtype.val (S.homeomorph.apply_symm_apply ⟨x,hx⟩)
      have hc : S.point c=y := congrArg Subtype.val (S.homeomorph.apply_symm_apply ⟨y,hy⟩)
      rw [←hb,←hc,extension_on_end S T d,extension_on_end S T d] at he
      exact hb.symm.trans ((congrArg S.point (T.injective_endPoint he)).trans hc)
    · have hbe : extension S T d x=T.endPoint (S.homeomorph.symm ⟨x,hx⟩) := by simp [extension,hx]
      exact False.elim (endPoint_not_off_limit T _ (d ⟨y,hy⟩)
        (hbe.symm.trans (he.trans (extension_on_complement S T d ⟨y,hy⟩))))
  · by_cases hy : y∈S.limitSet
    · have hbe : extension S T d y=T.endPoint (S.homeomorph.symm ⟨y,hy⟩) := by simp [extension,hy]
      exact False.elim (endPoint_not_off_limit T _ (d ⟨x,hx⟩)
        (hbe.symm.trans (he.symm.trans (extension_on_complement S T d ⟨x,hx⟩))))
    · rw [show x=(⟨x,hx⟩ : (S.limitSetᶜ : Set X)).val from rfl,
        show y=(⟨y,hy⟩ : (S.limitSetᶜ : Set X)).val from rfl,
        extension_on_complement S T d,extension_on_complement S T d] at he
      have hd : (d ⟨x,hx⟩:H)=(d ⟨y,hy⟩:H) :=
        (T.singleton_off_limit (d ⟨y,hy⟩).property _).mp he
      exact congrArg Subtype.val (d.injective (Subtype.ext hd))

theorem extension_surjective (d : (S.limitSetᶜ : Set X)≃ₜ(T.limitSetᶜ : Set H)) :
    Surjective (extension S T d) := by
  intro q
  obtain ⟨y,rfl⟩:=Quotient.exists_rep q
  by_cases hy : y∈T.limitSet
  · obtain ⟨b,hb,_⟩:=T.exists_unique_branch hy
    refine ⟨S.point b,?_⟩
    rw [extension_on_end S T d]
    exact (T.quotientMap_eq_iff _ _).mpr ((T.related_branchPoint_iff b y).mpr hb)
  · refine ⟨d.symm ⟨y,hy⟩,?_⟩
    rw [extension_on_complement S T d,d.apply_symm_apply]
    rfl

/-- Finite-region compatibility is the concrete input from finite stages. -/
theorem extension_mem_quotient_region
    (d : (S.limitSetᶜ : Set X)≃ₜ(T.limitSetᶜ : Set H))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x:H)∈T.region n i ↔ (x:X)∈S.region n i)
    (x : X) (n : ℕ) (i : Fin (width n)) (hx : x∈S.region n i) :
    extension S T d x∈T.quotientMap '' T.region n i := by
  by_cases hl : x∈S.limitSet
  · let b:=S.homeomorph.symm ⟨x,hl⟩
    have hb : S.point b=x := congrArg Subtype.val (S.homeomorph.apply_symm_apply ⟨x,hl⟩)
    have hi : b.val n=i := (S.point_mem_iff b n i).mp (hb.symm ▸ hx)
    rw [←hb,extension_on_end S T d]
    exact ⟨T.branchPoint b,hi ▸ mem_iInter.mp (T.branchPoint_mem b) n,rfl⟩
  · rw [show x=(⟨x,hl⟩ : (S.limitSetᶜ : Set X)).val from rfl,extension_on_complement S T d]
    exact ⟨d ⟨x,hl⟩,(hmatch ⟨x,hl⟩ n i).mpr hx,rfl⟩

/-- Continuity on the entire source, including approach to ends through the
complement. Target continuity follows from the actual quotient geometry. -/
theorem continuous_extension
    (hstrict : ∀ n i,S.region (n+1) i⊆interior (S.region n (parent n i)))
    (d : (S.limitSetᶜ : Set X)≃ₜ(T.limitSetᶜ : Set H))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x:H)∈T.region n i ↔ (x:X)∈S.region n i) :
    Continuous (extension S T d) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x∈S.limitSet
  · let b:=S.homeomorph.symm ⟨x,hx⟩
    have hb : S.point b=x := congrArg Subtype.val (S.homeomorph.apply_symm_apply ⟨x,hx⟩)
    have he : extension S T d x=T.endPoint b := by rw [←hb,extension_on_end S T d]
    change Tendsto (extension S T d) (𝓝 x) (𝓝 (extension S T d x))
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨V,hVU,hV,hxV⟩:=mem_nhds_iff.mp hU
    rw [he] at hxV
    obtain ⟨n,hn⟩:=T.quotient_region_basis b hV hxV
    have hi : x∈interior (S.region n (b.val n)) := hb ▸ S.point_mem_interior hstrict b n
    filter_upwards [isOpen_interior.mem_nhds hi] with y hy
    exact hVU (hn (extension_mem_quotient_region S T d hmatch y n (b.val n) (interior_subset hy)))
  · have hc : ContinuousOn (extension S T d) S.limitSetᶜ := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have he : S.limitSetᶜ.domRestrict (extension S T d)=
          fun z : (S.limitSetᶜ : Set X)=>T.quotientMap (d z) := by
        funext z
        exact extension_on_complement S T d z
      rw [he]
      exact T.continuous_quotientMap.comp (continuous_subtype_val.comp d.continuous)
    exact hc.continuousAt (S.isClosed_limitSet.isOpen_compl.mem_nhds hx)

/-- The whole compactification comparison to the Shapiro--Bing-style quotient.
The target handle's defining regions may have non-singleton branch intersections. -/
def extensionHomeomorph [CompactSpace X] [CompactSpace H]
    (hstrict : ∀ n i,S.region (n+1) i⊆interior (S.region n (parent n i)))
    (d : (S.limitSetᶜ : Set X)≃ₜ(T.limitSetᶜ : Set H))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x:H)∈T.region n i ↔ (x:X)∈S.region n i) : X≃ₜT.Space :=
  (Equiv.ofBijective (extension S T d) ⟨extension_injective S T d,extension_surjective S T d⟩).toHomeomorphOfContinuousClosed
    (continuous_extension S T hstrict d hmatch) (continuous_extension S T hstrict d hmatch).isClosedMap

theorem extensionHomeomorph_complement [CompactSpace X] [CompactSpace H]
    (hstrict : ∀ n i,S.region (n+1) i⊆interior (S.region n (parent n i)))
    (d : (S.limitSetᶜ : Set X)≃ₜ(T.limitSetᶜ : Set H))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x:H)∈T.region n i ↔ (x:X)∈S.region n i)
    (x : (S.limitSetᶜ : Set X)) :
    extensionHomeomorph S T hstrict d hmatch x=T.quotientMap (d x) :=
  extension_on_complement S T d x

theorem extensionHomeomorph_end [CompactSpace X] [CompactSpace H]
    (hstrict : ∀ n i,S.region (n+1) i⊆interior (S.region n (parent n i)))
    (d : (S.limitSetᶜ : Set X)≃ₜ(T.limitSetᶜ : Set H))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x:H)∈T.region n i ↔ (x:X)∈S.region n i)
    (b : Branch parent) :
    extensionHomeomorph S T hstrict d hmatch (S.point b)=T.endPoint b :=
  extension_on_end S T d b

end CassonDecompositionEnds
