import EdgeCalibrationTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.EdgeCalibration
open PlacementContract FiniteBranchingPlumbingTower

def eraseChildren : (Σ _ : Fin 1, Handle 1) ≃ₜ Handle 1 where
  toFun x := x.2
  invFun x := ⟨0,x⟩
  left_inv := by
    rintro ⟨k,x⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_sigma (fun _ => continuous_id)
  continuous_invFun := @continuous_sigmaMk (Fin 1) (fun _ => Handle 1) (fun _ => inferInstance) (0 : Fin 1)

def eraseSource (s σ : Fin 1 → Bool) : NativeSource (oneData s σ) ≃ₜ OneSource s :=
  (Homeomorph.refl _).sumCongr eraseChildren

theorem erase_relation (s σ : Fin 1 → Bool) (x y : NativeSource (oneData s σ))
    (h : nativeRelation (oneData s σ) x y) :
    oneRelation s σ (eraseSource s σ x) (eraseSource s σ y) := by
  dsimp [nativeRelation,oneData] at h
  obtain ⟨k,a,h⟩ := h
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨a,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨a,Or.inr ⟨rfl,rfl⟩⟩

theorem unerase_relation (s σ : Fin 1 → Bool) (x y : OneSource s)
    (h : oneRelation s σ x y) :
    nativeRelation (oneData s σ) ((eraseSource s σ).symm x) ((eraseSource s σ).symm y) := by
  dsimp [nativeRelation,oneData]
  obtain ⟨a,h⟩ := h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0,a,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨0,a,Or.inr ⟨rfl,rfl⟩⟩

def eraseQuotient (s σ : Fin 1 → Bool) : NativeFilled (oneData s σ) ≃ₜ OneOneFilled s σ where
  toFun := Quot.map (eraseSource s σ) (erase_relation s σ)
  invFun := Quot.map (eraseSource s σ).symm (unerase_relation s σ)
  left_inv := by
    intro z
    induction z using Quot.inductionOn with
    | h x => exact congrArg (Quot.mk _) ((eraseSource s σ).symm_apply_apply x)
  right_inv := by
    intro z
    induction z using Quot.inductionOn with
    | h x => exact congrArg (Quot.mk _) ((eraseSource s σ).apply_symm_apply x)
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (eraseSource s σ).continuous)
  continuous_invFun := continuous_quot_lift _
    (continuous_quot_mk.comp (eraseSource s σ).symm.continuous)

theorem eraseQuotient_parent (s σ : Fin 1 → Bool) (x : Block s) :
    eraseQuotient s σ (Quot.mk _ (Sum.inl x)) = Quot.mk _ (Sum.inl x) := rfl

theorem calibrated_of_native (s σ : Fin 1 → Bool) (h : NativeCalibrated (oneData s σ)) :
    Calibrated s σ := by
  obtain ⟨e,he⟩ := h
  refine ⟨(eraseQuotient s σ).symm.trans e, ?_⟩
  intro a
  exact he a

theorem native_of_calibration (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (Z : ZeroFramingCalibration T) : NativeCalibrated (nodeData T d v) :=
  ⟨Z.edgeFill d v,Z.edge_outer_eq d v⟩

theorem specialization_holds : specializationStatement := by
  intro T d v Z s σ hData
  have h := native_of_calibration T d v Z
  rw [hData] at h
  exact calibrated_of_native s σ h

theorem normalization_holds : normalizationStatement := by
  rintro ⟨n,s,c,σ⟩ hn hc
  change n = 1 at hn
  subst n
  have hcount : c = fun _ => 1 := funext hc
  subst c
  refine ⟨s,σ 0,?_⟩
  have hσ : σ = fun _ => σ 0 := by
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  exact congrArg (fun f => (⟨1,s,(fun _ => 1),f⟩ : EdgeData)) hσ


theorem calibration_at_one_one_node (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (Z : ZeroFramingCalibration T) (hn : T.kinkCount d v = 1)
    (hc : ∀ k, childCount T d ⟨v,k⟩ = 1) :
    ∃ s σ : Fin 1 → Bool, nodeData T d v = oneData s σ ∧ Calibrated s σ := by
  obtain ⟨s,σ,he⟩ := normalization_holds (nodeData T d v) hn hc
  exact ⟨s,σ,he,specialization_holds T d v Z s σ he⟩

def unaryTree (s σ : Fin 1 → Bool) : LevelTree where
  width := fun _ => 1
  width_zero := rfl
  kinkCount := fun _ _ => 1
  sign := fun d _ => if d = 0 then s else if d = 1 then σ else (fun _ => false)
  children := fun _ =>
    { toFun := fun _ => ⟨0,0⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := by
        rintro ⟨k,j⟩
        have hk : k = 0 := Subsingleton.elim _ _
        subst k
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl }

theorem unary_nodeData (s σ : Fin 1 → Bool) :
    nodeData (unaryTree s σ) 0 (rootVertex (unaryTree s σ)) = oneData s σ := rfl

theorem target_of_all_calibrations
    (h : ∀ T : LevelTree, Nonempty (ZeroFramingCalibration T)) : edgeCalibrationOneOneTarget := by
  intro s σ
  obtain ⟨Z⟩ := h (unaryTree s σ)
  exact specialization_holds (unaryTree s σ) 0 (rootVertex (unaryTree s σ)) Z s σ (unary_nodeData s σ)

end Poincare4D.EdgeCalibration
