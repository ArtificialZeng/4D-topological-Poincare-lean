import DifferentialGeometry.Topology.VanKampen.CoveredPath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H1.Handle.I3C
open DifferentialGeometry.Topology.VanKampen

private def pathToSubtype {Z : Type*} [TopologicalSpace Z] {A : Set Z} {a b : Z}
    (p : _root_.Path a b) (h : ∀ t, p t ∈ A) (ha : a ∈ A) (hb : b ∈ A) :
    _root_.Path (⟨a,ha⟩ : A) ⟨b,hb⟩ where
  toFun := fun t => ⟨p t, h t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem finite_open_path_read {Z : Type*} [TopologicalSpace Z] {ι : Type*}
    {V : ι → Set Z} (hV : ∀ i, IsOpen (V i)) (hCover : ⋃ i, V i = univ)
    {a b : Z} (p : _root_.Path a b) :
    ∃ n : ℕ, 0 < n ∧ ∀ i : Fin n, ∃ j, range (standardSubpath p i) ⊆ V j := by
  let G (i : ι) := p ⁻¹' V i
  have hOpen (i : ι) : IsOpen (G i) := (hV i).preimage p.continuous
  have hc : (univ : Set I) ⊆ ⋃ i, G i := by
    intro t _
    have ht : p t ∈ ⋃ i, V i := hCover.symm ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, hδG⟩ := lebesgue_number_lemma_of_metric isCompact_univ hOpen hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) hδ
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hMesh : 1 / (n:ℝ) < δ := by simpa [n] using hm
  refine ⟨n, hn, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hδG (standardTime n i.castSucc) (mem_univ _)
  refine ⟨j, ?_⟩
  rw [standardSubpath, _root_.Path.range_subpath_of_le _ _ _
    (standardTime_castSucc_le_succ hn i)]
  rintro _ ⟨t, ht, rfl⟩
  apply hj
  rw [mem_ball]
  simpa [dist_comm] using (Path.dist_standardTime_le hn i t ht).trans_lt hMesh

private structure CoverAnchor {Z : Type*} [TopologicalSpace Z] {ι : Type*}
    (A : Set Z) (V : ι → Set Z) (x : Z) where
  target : A
  track : _root_.Path x target.val
  fixed : x ∈ A → target.val = x ∧ ∀ t, track t = x
  inV : ∀ i, x ∈ V i → ∀ t, track t ∈ V i

private theorem exists_coverAnchor {Z : Type*} [TopologicalSpace Z] {ι : Type*}
    {A : Set Z} {V : ι → Set Z} (hCover : A ∪ ⋃ i, V i = univ)
    (hD : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hV : ∀ i, IsPathConnected (V i)) (hInt : ∀ i, (A ∩ V i).Nonempty) (x : Z) :
    Nonempty (CoverAnchor A V x) := by
  by_cases hx : x ∈ A
  · exact ⟨⟨⟨x,hx⟩, _root_.Path.refl x, fun _ => ⟨rfl,fun _ => rfl⟩, fun _ hi _ => hi⟩⟩
  · have h : x ∈ A ∪ ⋃ i, V i := hCover.symm ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h.resolve_left hx)
    obtain ⟨y, hy⟩ := hInt i
    obtain ⟨p, hp⟩ := (hV i).joinedIn x hi y hy.2
    refine ⟨⟨⟨y,hy.1⟩, p, fun h => (hx h).elim, ?_⟩⟩
    intro j hj t
    have he : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (hD hn) hi hj
    exact he ▸ hp t

section

variable {Z : Type*} [TopologicalSpace Z] {ι : Type*} {A : Set Z} {V : ι → Set Z}
  (k : ∀ x, CoverAnchor A V x)

private def Anchored {a b : Z} (p : _root_.Path a b) : Prop :=
  ∃ q : _root_.Path (k a).target (k b).target,
    (p.trans (k b).track).Homotopic ((k a).track.trans (q.map continuous_subtype_val))

private theorem anchored_in_A {a b : Z} (p : _root_.Path a b) (hp : ∀ t, p t ∈ A) :
    Anchored k p := by
  have ha : a ∈ A := p.source ▸ hp 0
  have hb : b ∈ A := p.target ▸ hp 1
  obtain ⟨ha', hka⟩ := (k a).fixed ha
  obtain ⟨hb', hkb⟩ := (k b).fixed hb
  let q := (pathToSubtype p hp ha hb).cast (Subtype.ext ha') (Subtype.ext hb')
  refine ⟨q, ?_⟩
  obtain ⟨H⟩ := (Path.Homotopic.trans_refl p).trans (Path.Homotopic.refl_trans p).symm
  refine ⟨(H.pathCast rfl hb').cast ?_ ?_⟩
  · apply _root_.Path.ext
    funext t
    simp only [_root_.Path.cast_coe, _root_.Path.trans_apply, _root_.Path.refl_apply]
    split_ifs <;> simp only [hkb]
  · apply _root_.Path.ext
    funext t
    simp only [_root_.Path.cast_coe, _root_.Path.trans_apply, _root_.Path.refl_apply]
    split_ifs <;> first | exact (hka _).symm | rfl

private theorem anchored_in_V {i : ι} [SimplyConnectedSpace (V i)]
    (hInt : IsPathConnected (A ∩ V i)) {a b : Z} (p : _root_.Path a b)
    (hp : ∀ t, p t ∈ V i) : Anchored k p := by
  have ha : a ∈ V i := p.source ▸ hp 0
  have hb : b ∈ V i := p.target ▸ hp 1
  have hka := (k a).inV i ha
  have hkb := (k b).inV i hb
  have ha' : (k a).target.val ∈ V i := (k a).track.target ▸ hka 1
  have hb' : (k b).target.val ∈ V i := (k b).track.target ▸ hkb 1
  obtain ⟨w, hw⟩ := hInt.joinedIn _ ⟨(k a).target.property,ha'⟩ _ ⟨(k b).target.property,hb'⟩
  let q : _root_.Path (k a).target (k b).target :=
    pathToSubtype w (fun t => (hw t).1) (k a).target.property (k b).target.property
  let l := p.trans (k b).track
  let r := (k a).track.trans (q.map continuous_subtype_val)
  have hL (t : I) : l t ∈ V i := by
    change (p.trans (k b).track) t ∈ V i
    rw [_root_.Path.trans_apply]
    split_ifs <;> first | apply hp | apply hkb
  have hR (t : I) : r t ∈ V i := by
    change ((k a).track.trans (q.map continuous_subtype_val)) t ∈ V i
    rw [_root_.Path.trans_apply]
    split_ifs
    · apply hka
    · exact (hw _).2
  let l' := pathToSubtype l hL ha hb'
  let r' := pathToSubtype r hR ha hb'
  have h := SimplyConnectedSpace.paths_homotopic l' r'
  exact ⟨q, h.map ⟨Subtype.val,continuous_subtype_val⟩⟩

private theorem anchored_trans {a b c : Z} {p : _root_.Path a b} {q : _root_.Path b c}
    (hp : Anchored k p) (hq : Anchored k q) : Anchored k (p.trans q) := by
  obtain ⟨p', hp'⟩ := hp
  obtain ⟨q', hq'⟩ := hq
  refine ⟨p'.trans q', ?_⟩
  rw [_root_.Path.map_trans p' q' continuous_subtype_val]
  have hP := Path.Homotopic.refl p
  have hQ := Path.Homotopic.refl (q'.map continuous_subtype_val)
  exact (Path.Homotopic.trans_assoc p q _).trans
    ((hP.hcomp hq').trans
      ((Path.Homotopic.trans_assoc p (k b).track _).symm.trans
        ((hp'.hcomp hQ).trans (Path.Homotopic.trans_assoc (k a).track _ _))))

end

/-- Adding disjoint simply connected open pieces, each with path-connected
overlap with the old open set, is surjective on fixed-endpoint path classes. -/
theorem pathLift_star_open_cover {Z : Type*} [TopologicalSpace Z] {ι : Type*}
    {A : Set Z} {V : ι → Set Z} (hA : IsOpen A) (hV : ∀ i, IsOpen (V i))
    (hCover : A ∪ ⋃ i, V i = univ) (hD : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hSimply : ∀ i, SimplyConnectedSpace (V i))
    (hInt : ∀ i, IsPathConnected (A ∩ V i))
    (a b : A) (p : _root_.Path a.val b.val) :
    ∃ q : _root_.Path a b, p.Homotopic (q.map continuous_subtype_val) := by
  classical
  let k := fun x => Classical.choice (exists_coverAnchor hCover hD
    (fun i => by let := hSimply i; exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    (fun i => (hInt i).nonempty) x)
  let G : Option ι → Set Z := fun j => j.elim A V
  have hG (j : Option ι) : IsOpen (G j) := by cases j; exact hA; exact hV _
  have hAll : ⋃ j, G j = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ A ∪ ⋃ i, V i := hCover.symm ▸ mem_univ _
    rcases hx with ha | hv
    · exact mem_iUnion.mpr ⟨none,ha⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      exact mem_iUnion.mpr ⟨some i,hi⟩
  obtain ⟨n, hn, hMesh⟩ := finite_open_path_read hG hAll p
  have hSegment (i : Fin n) : Anchored k (standardSubpath p i) := by
    obtain ⟨j,hj⟩ := hMesh i
    cases j with
    | none => exact anchored_in_A k _ (fun t => hj (mem_range_self t))
    | some j =>
      let := hSimply j
      exact anchored_in_V k (hInt j) _ (fun t => hj (mem_range_self t))
  have hPrefix (i : Fin (n+1)) : Anchored k (p.subpath 0 (standardTime n i)) := by
    induction i using Fin.induction with
    | zero =>
      rw [standardTime_zero, _root_.Path.subpath_self]
      refine ⟨_root_.Path.refl _, ?_⟩
      exact (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _).symm
    | succ i ih =>
      obtain ⟨r, hr⟩ := anchored_trans k ih (hSegment i)
      refine ⟨r, ?_⟩
      have he := Path.Homotopic.subpath_trans_subpath p 0
        (standardTime n i.castSucc) (standardTime n i.succ)
      exact (he.symm.hcomp (Path.Homotopic.refl _)).trans hr
  have hp' : Anchored k (p.cast p.source p.target) := by
    have h := hPrefix (Fin.last n)
    rwa [standardTime_last hn, _root_.Path.subpath_zero_one] at h
  have ha' : p 0 = a.val := p.source
  have hb' : p 1 = b.val := p.target
  obtain ⟨r, hr⟩ := hp'
  have ha : p 0 ∈ A := ha'.symm ▸ a.property
  have hb : p 1 ∈ A := hb'.symm ▸ b.property
  obtain ⟨hka, hkat⟩ := (k (p 0)).fixed ha
  obtain ⟨hkb, hkbt⟩ := (k (p 1)).fixed hb
  let r' := r.cast (Subtype.ext (hka.trans ha').symm) (Subtype.ext (hkb.trans hb').symm)
  refine ⟨r', ?_⟩
  obtain ⟨H⟩ := hr
  have h₁ : ((H.pathCast ha'.symm (hkb.trans hb').symm).eval 0) =
      p.trans (_root_.Path.refl b.val) := by
    apply _root_.Path.ext
    funext t
    simp only [_root_.Path.Homotopy.eval_zero, _root_.Path.cast_coe, _root_.Path.trans_apply,
      _root_.Path.refl_apply]
    split_ifs <;> simp [hkbt, hb']
  have h₂ : ((H.pathCast ha'.symm (hkb.trans hb').symm).eval 1) =
      (_root_.Path.refl a.val).trans (r'.map continuous_subtype_val) := by
    apply _root_.Path.ext
    funext t
    simp only [_root_.Path.Homotopy.eval_one, _root_.Path.cast_coe, _root_.Path.trans_apply,
      _root_.Path.refl_apply]
    split_ifs <;> simp [hkat, ha', r']
  have he := Path.Homotopic.trans_refl p
  have hm := Path.Homotopic.refl_trans (r'.map continuous_subtype_val)
  have hL : (p.trans (_root_.Path.refl b.val)).Homotopic
      ((_root_.Path.refl a.val).trans (r'.map continuous_subtype_val)) := by
    refine ⟨(H.pathCast ha'.symm (hkb.trans hb').symm).cast ?_ ?_⟩
    · simpa only [_root_.Path.Homotopy.eval_zero] using h₁
    · simpa only [_root_.Path.Homotopy.eval_one] using h₂
  exact he.symm.trans (hL.trans hm)

end Poincare4D.H1.Handle.I3C
