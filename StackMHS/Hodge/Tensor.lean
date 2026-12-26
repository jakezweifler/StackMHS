module

public import StackMHS.Hodge.TensorBaseChange
public import StackMHS.Hodge.Twist
public import StackMHS.Hodge.Isomorphism

/-!
# Tensor products of rational mixed Hodge structures

The underlying space is the rational tensor product. We take the convolution
of the rational weight filtrations and use `tmulC` for the convolution of the
Hodge filtrations. The scalar comparison and conjugation identities give
opposition by the tensor theorem for triples of complex filtrations.

Compare Deligne, *Théorie de Hodge II*, §2.3. This construction adapts the
approach in OpenAI, `lean/OAI/NumberTheory/Transcendence/Groups/Hodge/Tens.lean`,
revision `25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache 2.0), replacing the
coordinate model with arbitrary rational spaces and genuine base change.
The proofs of opposition and compatibility with the Deligne splitting use
the port of the adjacent `Tensor.lean` directly.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open OAI.NumberTheory.Transcendence.Groups

namespace StackMHS.MHS

variable {U V Z U' V' Z' : Type*}
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
  [AddCommGroup U'] [Module ℚ U'] [FiniteDimensional ℚ U']
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup Z'] [Module ℚ Z'] [FiniteDimensional ℚ Z']

section

variable (M : MHS U) (N : MHS V)

/-- Tensor product of rational mixed Hodge structures. -/
def tensor : MHS (U ⊗[ℚ] V) where
  W := convSub (TensorProduct.mk ℚ U V) M.W N.W
  F := convSub (tmulC U V) M.F N.F
  opposed := by
    simp only [baseChange_convSub, conjSub_convSub]
    exact M.opposed.tensor N.opposed (isTensorProduct_tmulC U V)

@[simp] theorem tensor_W (n : ℤ) :
    (M.tensor N).W n = convSub (TensorProduct.mk ℚ U V) M.W N.W n := rfl

theorem tensor_Wℂ (n : ℤ) :
    (M.tensor N).Wℂ n = convSub (tmulC U V) M.Wℂ N.Wℂ n :=
  baseChange_convSub M.W N.W n

@[simp] theorem tensor_F (p : ℤ) :
    (M.tensor N).F p = convSub (tmulC U V) M.F N.F p := rfl

theorem tensor_G (p : ℤ) :
    (M.tensor N).G p = convSub (tmulC U V) M.G N.G p :=
  conjSub_convSub M.F N.F p

/-- Tensor products respect the canonical Deligne bigrading. -/
theorem tensor_piece :
    delignePiece (M.tensor N).Wℂ (M.tensor N).F (M.tensor N).G =
      convSub (tmulC U V) (delignePiece M.Wℂ M.F M.G) (delignePiece N.Wℂ N.F N.G) := by
  rw [funext (M.tensor_Wℂ N), funext (M.tensor_G N)]
  exact M.opposed.tensor_piece N.opposed (isTensorProduct_tmulC U V)

theorem tensor_column :
    deligneColumn (M.tensor N).Wℂ (M.tensor N).F (M.tensor N).G =
      convSub (tmulC U V) (deligneColumn M.Wℂ M.F M.G) (deligneColumn N.Wℂ N.F N.G) := by
  rw [funext (M.tensor_Wℂ N), funext (M.tensor_G N)]
  exact M.opposed.tensor_column N.opposed (isTensorProduct_tmulC U V)

end

variable {M : MHS U} {N : MHS V} {P : MHS Z}
  {M' : MHS U'} {N' : MHS V'} {P' : MHS Z'}

theorem tmul_mem_W {i j : ℤ} {u : U} {v : V} (hu : u ∈ M.W i) (hv : v ∈ N.W j) :
    u ⊗ₜ[ℚ] v ∈ (M.tensor N).W (i + j) :=
  apply_mem_convSub (TensorProduct.mk ℚ U V) (A := M.W) (B := N.W) hu hv

theorem tmulC_mem_F {i j : ℤ} {x : ℂ ⊗[ℚ] U} {y : ℂ ⊗[ℚ] V}
    (hx : x ∈ M.F i) (hy : y ∈ N.F j) :
    tmulC U V x y ∈ (M.tensor N).F (i + j) :=
  apply_mem_convSub (tmulC U V) (A := M.F) (B := N.F) hx hy

/-- Weights of pure structures add under tensor product. -/
theorem IsPure.tensor {m n : ℤ} (hM : M.IsPure m) (hN : N.IsPure n) :
    (M.tensor N).IsPure (m + n) := by
  constructor
  · intro k hk
    apply bot_unique
    refine convSub_le fun i j hij => ?_
    by_cases hi : i < m
    · rw [hM.below i hi, Submodule.map₂_bot_left]
    · rw [hN.below j (by omega), Submodule.map₂_bot_right]
  · intro k hk
    apply top_unique
    have h := le_convSub (TensorProduct.mk ℚ U V) M.W N.W (show m + (k - m) = k by omega)
    rw [hM.above m le_rfl, hN.above (k - m) (by omega),
      map₂_top_of_isTensorProduct (TensorProduct.isTensorProduct ℚ U V)] at h
    exact h

namespace Hom

/-- To prove a map out of a tensor product is an MHS morphism, it suffices
to check both filtrations on tensors of filtered elements. -/
def ofTensor (f : U ⊗[ℚ] V →ₗ[ℚ] Z)
    (hW : ∀ i j u v, u ∈ M.W i → v ∈ N.W j → f (u ⊗ₜ[ℚ] v) ∈ P.W (i + j))
    (hF : ∀ i j x y, x ∈ M.F i → y ∈ N.F j → f.baseChange ℂ (tmulC U V x y) ∈ P.F (i + j)) :
    Hom (M.tensor N) P where
  toLinearMap := f
  mapW k := by
    rw [Submodule.map_le_iff_le_comap]
    refine convSub_le fun i j hij => Submodule.map₂_le.mpr ?_
    subst k
    exact fun u hu v hv => hW i j u v hu hv
  mapF k := by
    rw [Submodule.map_le_iff_le_comap]
    refine convSub_le fun i j hij => Submodule.map₂_le.mpr ?_
    subst k
    exact fun x hx y hy => hF i j x y hx hy

/-- Tensor a pair of mixed Hodge morphisms. -/
def tensor (f : Hom M M') (g : Hom N N') : Hom (M.tensor N) (M'.tensor N') :=
  ofTensor (TensorProduct.map f.toLinearMap g.toLinearMap)
    (fun i j u v hu hv => tmul_mem_W (f.mapW i ⟨u, hu, rfl⟩) (g.mapW j ⟨v, hv, rfl⟩))
    (fun i j x y hx hy => by
      rw [baseChange_map_tmulC]
      exact tmulC_mem_F (f.mapF i ⟨x, hx, rfl⟩) (g.mapF j ⟨y, hy, rfl⟩))

@[simp] theorem tensor_toLinearMap (f : Hom M M') (g : Hom N N') :
    (f.tensor g).toLinearMap = TensorProduct.map f.toLinearMap g.toLinearMap := rfl

@[simp] theorem tensor_tmul (f : Hom M M') (g : Hom N N') (u : U) (v : V) :
    f.tensor g (u ⊗ₜ[ℚ] v) = f u ⊗ₜ[ℚ] g v := rfl

@[simp] theorem tensor_id (M : MHS U) (N : MHS V) :
    (id M).tensor (id N) = id (M.tensor N) :=
  Hom.ext TensorProduct.map_id

theorem tensor_comp (f : Hom M N) (g : Hom M' N') (h : Hom N P) (k : Hom N' P') :
    (h.comp f).tensor (k.comp g) = (h.tensor k).comp (f.tensor g) :=
  Hom.ext (TensorProduct.map_comp ..)

/-- Left tensoring preserves short exact sequences. -/
theorem tensorLeft_shortExact (A : MHS U') (f : Hom M N) (g : Hom N P)
    (hi : Function.Injective f.toLinearMap) (he : Function.Exact f.toLinearMap g.toLinearMap)
    (hs : Function.Surjective g.toLinearMap) :
    Function.Injective ((id A).tensor f).toLinearMap ∧
    Function.Exact ((id A).tensor f).toLinearMap ((id A).tensor g).toLinearMap ∧
    Function.Surjective ((id A).tensor g).toLinearMap :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap (M := U') _ hi,
    Module.Flat.lTensor_exact U' he, LinearMap.lTensor_surjective U' hs⟩

/-- Right tensoring preserves short exact sequences. -/
theorem tensorRight_shortExact (A : MHS U') (f : Hom M N) (g : Hom N P)
    (hi : Function.Injective f.toLinearMap) (he : Function.Exact f.toLinearMap g.toLinearMap)
    (hs : Function.Surjective g.toLinearMap) :
    Function.Injective (f.tensor (id A)).toLinearMap ∧
    Function.Exact (f.tensor (id A)).toLinearMap (g.tensor (id A)).toLinearMap ∧
    Function.Surjective (g.tensor (id A)).toLinearMap :=
  ⟨Module.Flat.rTensor_preserves_injective_linearMap (M := U') _ hi,
    Module.Flat.rTensor_exact U' he, LinearMap.rTensor_surjective U' hs⟩

/-- Symmetry of the tensor product in rational MHS. -/
def tensorComm (M : MHS U) (N : MHS V) : Hom (M.tensor N) (N.tensor M) :=
  ofTensor (TensorProduct.comm ℚ U V).toLinearMap
    (fun i j u v hu hv => by rw [add_comm]; exact tmul_mem_W hv hu)
    (fun i j x y hx hy => by rw [baseChange_comm_tmulC, add_comm]; exact tmulC_mem_F hy hx)

@[simp] theorem tensorComm_tmul (M : MHS U) (N : MHS V) (u : U) (v : V) :
    tensorComm M N (u ⊗ₜ[ℚ] v) = v ⊗ₜ[ℚ] u := rfl

@[simp] theorem tensorComm_comp (M : MHS U) (N : MHS V) :
    (tensorComm N M).comp (tensorComm M N) = id (M.tensor N) :=
  Hom.ext (TensorProduct.ext' fun _ _ => rfl)

theorem tensorComm_natural (f : Hom M M') (g : Hom N N') :
    (tensorComm M' N').comp (f.tensor g) = (g.tensor f).comp (tensorComm M N) :=
  Hom.ext (TensorProduct.ext' fun _ _ => rfl)

/-- Check a linear constraint on the generators of a convolution. -/
theorem map_mem_of_mem_convSub {R X Y T S : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup T] [Module R T] [AddCommGroup S] [Module R S]
    {A : ℤ → Submodule R X} {B : ℤ → Submodule R Y} {k : ℤ}
    {t : X →ₗ[R] Y →ₗ[R] T} {u : T} (hu : u ∈ convSub t A B k)
    (f : T →ₗ[R] S) (L : Submodule R S)
    (h : ∀ i j, i + j = k → ∀ x y, x ∈ A i → y ∈ B j → f (t x y) ∈ L) :
    f u ∈ L :=
  show u ∈ L.comap f from
    (convSub_le fun i j hij => Submodule.map₂_le.mpr
      fun x hx y hy => h i j hij x y hx hy) hu

/-- Reassociation of a triple tensor product in rational MHS. -/
def tensorAssoc (M : MHS U) (N : MHS V) (P : MHS Z) :
    Hom ((M.tensor N).tensor P) (M.tensor (N.tensor P)) := by
  refine ofTensor (TensorProduct.assoc ℚ U V Z).toLinearMap ?_ ?_
  · intro i j t z ht hz
    rw [tensor_W] at ht
    refine map_mem_of_mem_convSub ht ((TensorProduct.assoc ℚ U V Z).toLinearMap.comp
      ((TensorProduct.mk ℚ _ Z).flip z)) ((M.tensor (N.tensor P)).W (i + j)) ?_
    intro a b hab x y hx hy
    rw [← hab, add_assoc]
    exact tmul_mem_W hx (tmul_mem_W hy hz)
  · intro i j t z ht hz
    rw [tensor_F] at ht
    refine map_mem_of_mem_convSub ht (((TensorProduct.assoc ℚ U V Z).toLinearMap.baseChange ℂ).comp
      ((tmulC _ Z).flip z)) ((M.tensor (N.tensor P)).F (i + j)) ?_
    intro a b hab x y hx hy
    rw [LinearMap.comp_apply, LinearMap.flip_apply, baseChange_assoc_tmulC, ← hab, add_assoc]
    exact tmulC_mem_F hx (tmulC_mem_F hy hz)

@[simp] theorem tensorAssoc_tmul (M : MHS U) (N : MHS V) (P : MHS Z)
    (u : U) (v : V) (z : Z) :
    tensorAssoc M N P ((u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] z) = u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] z) := rfl

/-- Use strictness to take the inverse while keeping the specified
linear equivalence as the computational model. -/
def symmOfEquiv (f : Hom M N) (e : U ≃ₗ[ℚ] V) (he : f.toLinearMap = e.toLinearMap) :
    Hom N M := by
  have hf : Function.Bijective f.toLinearMap := he.symm ▸ e.bijective
  have hg : (f.inverse hf).toLinearMap = e.symm.toLinearMap := by
    apply LinearMap.ext
    intro v
    apply e.injective
    change e.toLinearMap _ = e (e.symm v)
    rw [← he, e.apply_symm_apply]
    exact congrArg (fun a : Hom N N => a v) (f.comp_inverse hf)
  refine ⟨e.symm.toLinearMap, fun n => ?_, fun p => ?_⟩
  · rw [← hg]
    exact (f.inverse hf).mapW n
  · rw [← hg]
    exact (f.inverse hf).mapF p

/-- The inverse associator. -/
def tensorAssocInv (M : MHS U) (N : MHS V) (P : MHS Z) :
    Hom (M.tensor (N.tensor P)) ((M.tensor N).tensor P) :=
  symmOfEquiv (tensorAssoc M N P) (TensorProduct.assoc ℚ U V Z) rfl

@[simp] theorem tensorAssocInv_tmul (M : MHS U) (N : MHS V) (P : MHS Z)
    (u : U) (v : V) (z : Z) :
    tensorAssocInv M N P (u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] z)) = (u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] z := rfl

@[simp] theorem tensorAssocInv_comp (M : MHS U) (N : MHS V) (P : MHS Z) :
    (tensorAssocInv M N P).comp (tensorAssoc M N P) = id ((M.tensor N).tensor P) :=
  Hom.ext (LinearMap.ext (TensorProduct.assoc ℚ U V Z).symm_apply_apply)

@[simp] theorem tensorAssoc_comp (M : MHS U) (N : MHS V) (P : MHS Z) :
    (tensorAssoc M N P).comp (tensorAssocInv M N P) = id (M.tensor (N.tensor P)) :=
  Hom.ext (LinearMap.ext (TensorProduct.assoc ℚ U V Z).apply_symm_apply)

theorem tensorAssoc_natural (f : Hom M M') (g : Hom N N') (h : Hom P P') :
    (tensorAssoc M' N' P').comp ((f.tensor g).tensor h) =
      (f.tensor (g.tensor h)).comp (tensorAssoc M N P) := by
  apply Hom.ext
  refine TensorProduct.ext' fun t z => ?_
  induction t using TensorProduct.inductionOn with
  | tmul u v => rfl
  | add t t' ht ht' => simp only [TensorProduct.add_tmul, map_add, ht, ht']

/-- Tensor with a rational Tate generator, allowing any propositionally
equal presentation of the target so the underlying map stays definitional. -/
def tateRid (M T : MHS U) (m : ℤ) (h : T = M.twist m) :
    Hom (M.tensor (tate m)) T := by
  refine ofTensor (TensorProduct.rid ℚ U).toLinearMap ?_ ?_
  · intro i j x y hx hy
    rw [h, twist_W, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    by_cases hj : -2 * m ≤ j
    · exact (M.W _).smul_mem y (M.monoW (by omega) hx)
    · simp only [tate_W, ite_eq_right hj, Submodule.mem_bot] at hy
      simp [hy]
  · intro i j x y hx hy
    rw [h, twist_F, baseChange_rid_tmulC]
    by_cases hj : j ≤ -m
    · exact (M.F _).smul_mem _ (M.antiF (by omega) hx)
    · simp only [tate_F, ite_eq_right hj, Submodule.mem_bot] at hy
      simp [hy]

/-- Tensor with the Tate line ℚ(m) is the Tate twist by m. -/
def tensorTate (M : MHS U) (m : ℤ) : Hom (M.tensor (tate m)) (M.twist m) :=
  tateRid M (M.twist m) m rfl

/-- Inserting the rational Tate generator realizes the inverse twist comparison. -/
def tensorTateInv (M : MHS U) (m : ℤ) : Hom (M.twist m) (M.tensor (tate m)) :=
  symmOfEquiv (tensorTate M m) (TensorProduct.rid ℚ U) rfl

@[simp] theorem tensorTate_tmul (M : MHS U) (m : ℤ) (x : U) (q : ℚ) :
    tensorTate M m (x ⊗ₜ[ℚ] q) = q • x := rfl

@[simp] theorem tensorTateInv_apply (M : MHS U) (m : ℤ) (x : U) :
    tensorTateInv M m x = x ⊗ₜ[ℚ] (1 : ℚ) := rfl

@[simp] theorem tensorTateInv_comp (M : MHS U) (m : ℤ) :
    (tensorTateInv M m).comp (tensorTate M m) = id (M.tensor (tate m)) :=
  Hom.ext (LinearMap.ext (TensorProduct.rid ℚ U).symm_apply_apply)

@[simp] theorem tensorTate_comp (M : MHS U) (m : ℤ) :
    (tensorTate M m).comp (tensorTateInv M m) = id (M.twist m) :=
  Hom.ext (LinearMap.ext (TensorProduct.rid ℚ U).apply_symm_apply)

theorem tensorTate_natural (f : Hom M N) (m : ℤ) :
    (tensorTate N m).comp (f.tensor (id (tate m))) =
      (f.twist m).comp (tensorTate M m) := by
  apply Hom.ext
  exact TensorProduct.ext' fun u q => (map_smul f.toLinearMap q u).symm

/-- Right unit for the tensor structure, with unit ℚ(0). -/
def tensorUnitRight (M : MHS U) : Hom (M.tensor (tate 0)) M :=
  tateRid M M 0 M.twist_zero.symm

def tensorUnitRightInv (M : MHS U) : Hom M (M.tensor (tate 0)) :=
  symmOfEquiv (tensorUnitRight M) (TensorProduct.rid ℚ U) rfl

@[simp] theorem tensorUnitRight_tmul (M : MHS U) (x : U) (q : ℚ) :
    tensorUnitRight M (x ⊗ₜ[ℚ] q) = q • x := rfl

@[simp] theorem tensorUnitRightInv_apply (M : MHS U) (x : U) :
    tensorUnitRightInv M x = x ⊗ₜ[ℚ] (1 : ℚ) := rfl

@[simp] theorem tensorUnitRightInv_comp (M : MHS U) :
    (tensorUnitRightInv M).comp (tensorUnitRight M) = id (M.tensor (tate 0)) :=
  Hom.ext (LinearMap.ext (TensorProduct.rid ℚ U).symm_apply_apply)

@[simp] theorem tensorUnitRight_comp (M : MHS U) :
    (tensorUnitRight M).comp (tensorUnitRightInv M) = id M :=
  Hom.ext (LinearMap.ext (TensorProduct.rid ℚ U).apply_symm_apply)

theorem tensorUnitRight_natural (f : Hom M N) :
    (tensorUnitRight N).comp (f.tensor (id (tate 0))) = f.comp (tensorUnitRight M) :=
  Hom.ext (TensorProduct.ext' fun u q => (map_smul f.toLinearMap q u).symm)

/-- Left unit for the tensor structure, with unit ℚ(0). -/
def tensorUnitLeft (M : MHS U) : Hom ((tate 0).tensor M) M :=
  (tensorUnitRight M).comp (tensorComm (tate 0) M)

def tensorUnitLeftInv (M : MHS U) : Hom M ((tate 0).tensor M) :=
  (tensorComm M (tate 0)).comp (tensorUnitRightInv M)

@[simp] theorem tensorUnitLeft_tmul (M : MHS U) (q : ℚ) (x : U) :
    tensorUnitLeft M (q ⊗ₜ[ℚ] x) = q • x := rfl

@[simp] theorem tensorUnitLeftInv_apply (M : MHS U) (x : U) :
    tensorUnitLeftInv M x = (1 : ℚ) ⊗ₜ[ℚ] x := rfl

@[simp] theorem tensorUnitLeftInv_comp (M : MHS U) :
    (tensorUnitLeftInv M).comp (tensorUnitLeft M) = id ((tate 0).tensor M) := by
  simp only [tensorUnitLeft, tensorUnitLeftInv, comp_assoc,
    ← comp_assoc (tensorUnitRightInv M), tensorUnitRightInv_comp, id_comp, tensorComm_comp]

@[simp] theorem tensorUnitLeft_comp (M : MHS U) :
    (tensorUnitLeft M).comp (tensorUnitLeftInv M) = id M := by
  simp only [tensorUnitLeft, tensorUnitLeftInv, comp_assoc,
    ← comp_assoc (tensorComm (tate 0) M), tensorComm_comp, id_comp, tensorUnitRight_comp]

theorem tensorUnitLeft_natural (f : Hom M N) :
    (tensorUnitLeft N).comp ((id (tate 0)).tensor f) = f.comp (tensorUnitLeft M) :=
  Hom.ext (TensorProduct.ext' fun q u => (map_smul f.toLinearMap q u).symm)

end Hom

end StackMHS.MHS
