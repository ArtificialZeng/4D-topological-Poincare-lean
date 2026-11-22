import H1I2R3DisjointPaths

noncomputable section
open Set Function Topology
namespace Poincare4D.H1.Handle.H1I2

/-- An interval between two adjacent hits of the old set. -/
def FrontierGap (K : Set ℝ) (a b : K) : Prop :=
  a.val < b.val ∧ Disjoint (Ioo a.val b.val) K

/-- Local constancy on the compact hit set and compatibility across its gaps
force the two extreme hits into the same equivalence class. -/
theorem gap_classes_join {K : Set ℝ} (hK : IsCompact K) (lo hi : K)
    (hlo : ∀ t : K, lo.val ≤ t.val) (hhi : ∀ t : K, t.val ≤ hi.val)
    (r : K → K → Prop) (hr : Equivalence r)
    (hopen : ∀ a : K, IsOpen {b : K | r a b})
    (hgap : ∀ a b : K, FrontierGap K a b → r a b) : r lo hi := by
  classical
  let C : Set K := {b | r lo b}
  have hCopen : IsOpen C := hopen lo
  have hcCompl : Cᶜ = ⋃ b : {b : K // ¬ r lo b}, {t : K | r b.val t} := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq]
    change (¬ r lo x) ↔ ∃ b : {b : K // ¬ r lo b}, r b.val x
    exact ⟨fun h => ⟨⟨x,h⟩,hr.refl x⟩,
      fun ⟨b,hbx⟩ h => b.property (hr.trans h (hr.symm hbx))⟩
  have hCclosed : IsClosed C := isOpen_compl_iff.mp (hcCompl ▸ isOpen_iUnion (fun b => hopen b.val))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  by_contra hnot
  have hCmp : IsCompact ((Subtype.val : K → ℝ) '' Cᶜ) :=
    hCopen.isClosed_compl.isCompact.image continuous_subtype_val
  obtain ⟨b, hb⟩ := hCmp.exists_isLeast ⟨hi.val,hi,hnot,rfl⟩
  obtain ⟨v,hv,hvb⟩ := hb.1
  have hvC : ¬ r lo v := hv
  have hloV : lo.val ≤ v.val := hlo v
  have hReach : IsCompact (((Subtype.val : K → ℝ) '' C) ∩ Iic v.val) :=
    (hCclosed.isCompact.image continuous_subtype_val).inter_right isClosed_Iic
  obtain ⟨a,ha⟩ := hReach.exists_isGreatest ⟨lo.val,⟨lo,hr.refl lo,rfl⟩,hloV⟩
  obtain ⟨⟨u,hu,hua⟩,hale⟩ := ha.1
  have huC : r lo u := hu
  have huv : u.val < v.val := (hua ▸ hale : u.val ≤ v.val).lt_of_ne
    (fun h => hvC ((Subtype.ext h : u = v) ▸ huC))
  have hgapUV : FrontierGap K u v := by
    refine ⟨huv, Set.disjoint_left.mpr ?_⟩
    intro t ht htK
    let z : K := ⟨t,htK⟩
    by_cases hz : r lo z
    · have htA := ha.2 (show t ∈ (((Subtype.val : K → ℝ) '' C) ∩ Iic v.val) from
        ⟨⟨z,hz,rfl⟩,ht.2.le⟩)
      exact (not_lt_of_ge (hua ▸ htA : t ≤ u.val)) ht.1
    · have hbt := hb.2 (show t ∈ (Subtype.val : K → ℝ) '' Cᶜ from ⟨z,hz,rfl⟩)
      exact (not_lt_of_ge (hvb ▸ hbt : v.val ≤ t)) ht.2
  exact hvC (hr.trans huC (hgap u v hgapUV))
end Poincare4D.H1.Handle.H1I2
