import Poincare4D.Freedman.Casson.TreeRealization.NestedDecomposition

/-! Branch ends of the nonshrinking decomposition quotient. Compactness of
nested regions, not diameter decay in the original handle, supplies the true
quotient neighbourhood control. -/
noncomputable section
set_option autoImplicit false
namespace CassonDecompositionEnds.Regions
open Set Metric Topology Filter Function
universe u
variable {width : ℕ → ℕ}
variable {parent : ∀ n, Fin (width (n+1)) → Fin (width n)}
variable {H : Type u} [TopologicalSpace H] [T2Space H]
variable (S : Regions parent H)

theorem isClosed_limitSet : IsClosed S.limitSet :=
  isClosed_iInter fun n=>(isCompact_iUnion fun v=>S.compact n v).isClosed

omit [T2Space H] in
theorem antitone_branch (b : Branch parent) : Antitone (fun n=>S.region n (b.val n)) :=
  antitone_nat_of_succ_le fun n=>by
    simpa only [b.property n] using S.nested n (b.val (n+1))

/-- Every open neighbourhood of an entire branch intersection contains a
whole finite defining region of that same branch. -/
theorem exists_region_subset_of_open (b : Branch parent) {U : Set H}
    (hU : IsOpen U) (hfiber : S.branchFiber b ⊆ U) :
    ∃ n, S.region n (b.val n) ⊆ U := by
  have hcompact : IsCompact (S.region 0 (b.val 0) ∩ Uᶜ) :=
    (S.compact 0 (b.val 0)).inter_right hU.isClosed_compl
  have hd : Disjoint (S.region 0 (b.val 0) ∩ Uᶜ) (⋂ n,S.region n (b.val n)) := by
    apply disjoint_left.mpr
    intro x hx hf
    exact hx.2 (hfiber hf)
  obtain ⟨n,hn⟩:=hcompact.elim_directed_family_closed
    (fun n=>S.region n (b.val n)) (fun n=>(S.compact n (b.val n)).isClosed) hd
    (S.antitone_branch b).directed_ge
  refine ⟨n,?_⟩
  intro x hx
  by_contra hnot
  exact disjoint_left.mp hn ⟨S.antitone_branch b (Nat.zero_le n) hx,hnot⟩ hx

def endPoint (b : Branch parent) : S.Space := S.quotientMap (S.branchPoint b)

def endSet : Set S.Space := S.quotientMap '' S.limitSet

/-- No continuous choice of representatives in H is asserted or needed. -/
theorem continuous_endPoint : Continuous S.endPoint := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  have hopen : IsOpen (S.quotientMap ⁻¹' U) := hU.preimage S.continuous_quotientMap
  have hfull : S.branchFiber b ⊆ S.quotientMap ⁻¹' U := by
    intro x hx
    have he : S.quotientMap x=S.endPoint b := by
      apply (S.quotientMap_eq_iff _ _).mpr
      exact S.related_symm ((S.related_branchPoint_iff b x).mpr hx)
    change S.quotientMap x∈U
    rw [he]
    exact hb
  obtain ⟨n,hn⟩:=S.exists_region_subset_of_open b hopen hfull
  have hc : Continuous (fun c : Branch parent=>c.val n) :=
    (continuous_apply n).comp continuous_subtype_val
  have hnhds : ∀ᶠ c : Branch parent in 𝓝 b,c.val n=b.val n :=
    (isOpen_discrete {b.val n}).preimage hc |>.mem_nhds rfl
  filter_upwards [hnhds] with c hc
  exact hn (hc ▸ mem_iInter.mp (S.branchPoint_mem c) n)

theorem injective_endPoint : Injective S.endPoint := by
  intro b c he
  have hb : S.branchPoint c∈S.branchFiber b :=
    (S.related_branchPoint_iff b _).mp ((S.quotientMap_eq_iff _ _).mp he)
  apply Subtype.ext
  funext n
  by_contra hne
  exact disjoint_left.mp (S.disjoint n hne) (mem_iInter.mp hb n)
    (mem_iInter.mp (S.branchPoint_mem c) n)

def realization (b : Branch parent) : S.endSet :=
  ⟨S.endPoint b,⟨S.branchPoint b,S.branchFiber_subset_limit b (S.branchPoint_mem b),rfl⟩⟩

theorem surjective_realization : Surjective S.realization := by
  rintro ⟨q,x,hx,rfl⟩
  obtain ⟨b,hb,_⟩:=S.exists_unique_branch hx
  refine ⟨b,Subtype.ext ?_⟩
  exact (S.quotientMap_eq_iff _ _).mpr ((S.related_branchPoint_iff b x).mpr hb)

/-- The branch space is the ACTUAL quotient end set with its induced quotient
topology, even when every branch fiber in H is nondegenerate. -/
def endHomeomorph [CompactSpace H] : Branch parent ≃ₜ S.endSet :=
  (Equiv.ofBijective S.realization
    ⟨fun _ _ h=>S.injective_endPoint (congrArg Subtype.val h),S.surjective_realization⟩).toHomeomorphOfContinuousClosed
      (S.continuous_endPoint.subtype_mk _) (S.continuous_endPoint.subtype_mk _).isClosedMap

/-- A quotient end has arbitrarily small neighbourhoods in the precise
finite-defining-region sense, without a metric on the quotient. -/
theorem quotient_region_basis (b : Branch parent) {U : Set S.Space}
    (hU : IsOpen U) (hb : S.endPoint b∈U) :
    ∃ n, S.quotientMap '' S.region n (b.val n) ⊆ U := by
  obtain ⟨n,hn⟩:=S.exists_region_subset_of_open b (hU.preimage S.continuous_quotientMap) (by
    intro x hx
    have he : S.quotientMap x=S.endPoint b := (S.quotientMap_eq_iff _ _).mpr
      (S.related_symm ((S.related_branchPoint_iff b x).mpr hx))
    change S.quotientMap x∈U
    rw [he]
    exact hb)
  exact ⟨n,by rintro _ ⟨x,hx,rfl⟩;exact hn hx⟩

/-- Strict nesting gives genuine ambient quotient neighbourhoods, not merely
sets open relative to the end set. -/
theorem quotient_region_mem_nhds [CompactSpace H]
    (hstrict : ∀ n v,S.region (n+1) v ⊆ interior (S.region n (parent n v)))
    (b : Branch parent) (n : ℕ) :
    S.quotientMap '' S.region n (b.val n) ∈ 𝓝 (S.endPoint b) := by
  let V := interior (S.region n (b.val n))
  have hclosed : IsClosed (S.quotientMap '' Vᶜ) :=
    (S.continuous_quotientMap.isClosedMap) Vᶜ isOpen_interior.isClosed_compl
  have hnot : S.endPoint b∉S.quotientMap '' Vᶜ := by
    rintro ⟨x,hx,he⟩
    have hb : x∈S.branchFiber b := (S.related_branchPoint_iff b x).mp
      ((S.quotientMap_eq_iff _ _).mp he.symm)
    have hi:=hstrict n (b.val (n+1)) (mem_iInter.mp hb (n+1))
    exact hx (by simpa only [b.property n] using hi)
  apply mem_of_superset (hclosed.isOpen_compl.mem_nhds hnot)
  intro q hq
  obtain ⟨x,rfl⟩:=Quotient.exists_rep q
  have hx : x∈V := by
    by_contra hn
    exact hq ⟨x,hn,rfl⟩
  exact ⟨x,interior_subset hx,rfl⟩

end CassonDecompositionEnds.Regions
