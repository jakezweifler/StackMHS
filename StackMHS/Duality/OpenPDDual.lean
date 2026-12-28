module

public import StackMHS.Hodge.Cx.TermBC
public import StackMHS.Hodge.Cx.Exact
public import StackMHS.Hodge.Cx.Pairing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Shifted algebraic duals of cochain complexes

The sign in degree `i` is `(-1)^(i+1)`. Thus the adjoint of a cup product
against a closed functional of degree `n` is a cochain map. Over a field,
cohomology of this dual computes the dual of cohomology in complementary
degree, without a finiteness assumption.
-/

@[expose] public section
noncomputable section

open Function Module
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable (X : Cx.{u}) (K : Type) [Field K] [X.Scalar K] (n : ℤ)

/-- The algebraic dual with complement degree `n`. -/
def dual : Cx.{u} where
  E i := AddCommGrpCat.of (Dual K (X.E (n-i)))
  d {i j} h := (sign j • (X.dLinear K (show n-j+1=n-i by omega)).dualMap).toAddMonoidHom
  d_d {i j k} h g φ := by
    apply LinearMap.ext
    intro x
    change sign k • sign j • (φ : Dual K (X.E (n-i)))
      (X.d (show n-j+1=n-i by omega) (X.d (show n-k+1=n-j by omega) x)) = 0
    rw [d_d, map_zero, smul_zero, smul_zero]

namespace dual

instance scalar : (X.dual K n).Scalar K where
  inst i := inferInstanceAs (Module K (Dual K (X.E (n-i))))
  d_smul {i j} h r φ :=
    (sign j • (X.dLinear K (show n-j+1=n-i by omega)).dualMap).map_smul r φ

variable {X K n} {i j k : ℤ} {Y : Cx.{v}} [Y.Scalar K] {Z : Cx.{w}} [Z.Scalar K]

/-- Evaluate a dual cochain on an ordinary cochain. -/
abbrev ev (φ : (X.dual K n).E i) : Dual K (X.E (n-i)) := φ

lemma d_apply (h : i+1=j) (φ : (X.dual K n).E i) (x : X.E (n-j)) :
    ev ((X.dual K n).d h φ) x =
      sign j • ev φ (X.d (show n-j+1=n-i by omega) x) := rfl

/-- Dual of a cochain map. -/
def map (n : ℤ) (f : X ⟶ₖ Y) (hf : f.Linear K) : Y.dual K n ⟶ₖ X.dual K n where
  f i := (f.fLinear hf (n-i)).dualMap.toAddMonoidHom
  comm {i j} h φ := by
    apply LinearMap.ext
    intro x
    change sign j • ev φ (f.f _ (X.d (show n-j+1=n-i by omega) x)) =
      sign j • ev φ (Y.d (show n-j+1=n-i by omega) (f.f _ x))
    rw [f.comm]

lemma map_apply (f : X ⟶ₖ Y) (hf : f.Linear K) (φ : (Y.dual K n).E i) (x : X.E (n-i)) :
    ev ((map n f hf).f i φ) x = ev φ (f.f _ x) := rfl

lemma linear_map (n : ℤ) (f : X ⟶ₖ Y) (hf : f.Linear K) : (map n f hf).Linear K :=
  fun {i} r φ => (f.fLinear hf (n-i)).dualMap.map_smul r φ

lemma cycle_iff (φ : (X.dual K n).E i) :
    (X.dual K n).Cycle φ ↔ ∀ x, X.Bdry x → ev φ x = 0 := by
  constructor
  · intro hφ x hx
    obtain ⟨y,rfl⟩ := hx.exists_d_eq (show n-(i+1)+1=n-i by omega)
    apply (sign_smul_eq_zero (i+1) _).mp
    rw [← d_apply rfl, hφ.d_zero]
    rfl
  · intro hφ
    apply LinearMap.ext
    intro x
    rw [show (X.dual K n).d rfl φ = ev ((X.dual K n).d rfl φ) from rfl]
    rw [d_apply, hφ _ (bdry_d _ _), smul_zero]
    rfl

lemma bdry_iff (φ : (X.dual K n).E i) :
    (X.dual K n).Bdry φ ↔ ∀ x, X.Cycle x → ev φ x = 0 := by
  constructor
  · rintro ⟨ψ,rfl⟩ x hx
    rw [d_apply, hx.d_zero, map_zero, smul_zero]
  · intro hφ
    let d := X.dLinear K (show n-i+1=n-(i-1) by omega)
    have hm : ev φ ∈ LinearMap.range d.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
      exact fun x hx => hφ x ((Cx.cycle_iff (show n-i+1=n-(i-1) by omega) x).mpr hx)
    obtain ⟨ψ,hψ⟩ := hm
    refine ⟨sign i • ψ, ?_⟩
    apply LinearMap.ext
    intro x
    change sign i • sign i • d.dualMap ψ x = ev φ x
    rw [sign_smul_sign_smul, hψ]

/-- A lift of a functional on cohomology to a functional on all cochains. -/
def lift {i : ℤ} (τ : Dual K (X.H i)) : Dual K (X.E i) :=
  ((LinearMap.dualMap_surjective_of_injective (X.cycleSub K i).injective_subtype)
    (τ.comp (X.clLinear K i))).choose

lemma lift_cl (τ : Dual K (X.H i)) {x : X.E i} (hx : X.Cycle x) :
    lift τ x = τ (X.cl x) :=
  DFunLike.congr_fun
    (((LinearMap.dualMap_surjective_of_injective (X.cycleSub K i).injective_subtype)
      (τ.comp (X.clLinear K i))).choose_spec) ⟨x,hx⟩

lemma lift_d (τ : Dual K (X.H j)) (h : i+1=j) (x : X.E i) :
    lift τ (X.d h x) = 0 := by rw [lift_cl _ (cycle_d _ _), cl_d, map_zero]

lemma cycle_lift (τ : Dual K (X.H (n-i))) :
    (X.dual K n).Cycle (i := i) (lift τ) := by
  apply (cycle_iff _).mpr
  rintro _ ⟨x,rfl⟩
  exact lift_d _ _ _

lemma cl_eq_iff {φ ψ : (X.dual K n).E i} (hφ : (X.dual K n).Cycle φ)
    (hψ : (X.dual K n).Cycle ψ) :
    (X.dual K n).cl φ = (X.dual K n).cl ψ ↔
      ∀ x, X.Cycle x → ev φ x = ev ψ x := by
  rw [cl_eq_cl hφ hψ, bdry_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => sub_eq_zero

def ofH (X : Cx.{u}) (K : Type) [Field K] [X.Scalar K] (n i : ℤ) :
    Dual K (X.H (n-i)) →ₗ[K] (X.dual K n).H i where
  toFun τ := (X.dual K n).cl (i := i) (lift τ)
  map_add' τ σ := by
    rw [← cl_add (cycle_lift τ) (cycle_lift σ)]
    apply (cl_eq_iff (cycle_lift _) ((cycle_lift τ).add (cycle_lift σ))).mpr
    intro x hx
    change lift (τ+σ) x = lift τ x + lift σ x
    rw [lift_cl _ hx, lift_cl _ hx, lift_cl _ hx]
    rfl
  map_smul' r τ := by
    rw [RingHom.id_apply, ← cl_smul r (cycle_lift τ)]
    apply (cl_eq_iff (cycle_lift _) ((cycle_lift τ).smul r)).mpr
    intro x hx
    change lift (r • τ) x = r • lift τ x
    rw [lift_cl _ hx, lift_cl _ hx]
    rfl

lemma bijective_ofH (X : Cx.{u}) (K : Type) [Field K] [X.Scalar K] (n i : ℤ) :
    Bijective (ofH X K n i) := by
  constructor
  · intro τ σ e
    have h := (cl_eq_iff (cycle_lift τ) (cycle_lift σ)).mp e
    ext a
    obtain ⟨x,hx,rfl⟩ := cl_surj a
    exact (lift_cl τ hx).symm.trans ((h x hx).trans (lift_cl σ hx))
  · intro a
    obtain ⟨φ,hφ,rfl⟩ := cl_surj a
    let f := X.desc (ev φ) (fun x y _ _ => map_add _ x y) ((cycle_iff _).mp hφ)
    let τ : Dual K (X.H (n-i)) := {
      __ := f
      map_smul' r y := by
        obtain ⟨x,hx,rfl⟩ := cl_surj y
        rw [← cl_smul _ hx]
        change f (X.cl (r • x)) = r • f (X.cl x)
        dsimp only [f]
        rw [desc_cl _ _ _ (hx.smul _), desc_cl _ _ _ hx, map_smul] }
    refine ⟨τ,(cl_eq_iff (cycle_lift τ) hφ).mpr fun x hx => ?_⟩
    exact (lift_cl τ hx).trans (desc_cl _ _ _ hx)

/-- Duality for cohomology of vector space complexes. -/
def equiv (X : Cx.{u}) (K : Type) [Field K] [X.Scalar K] (h : i+k=n) :
    (X.dual K n).H i ≃ₗ[K] Dual K (X.H k) := by
  obtain rfl : k = n-i := by omega
  exact (LinearEquiv.ofBijective _ (bijective_ofH X K n i)).symm

lemma equiv_cl {φ : (X.dual K n).E i} (hφ : (X.dual K n).Cycle φ)
    {x : X.E (n-i)} (hx : X.Cycle x) :
    equiv X K (show i+(n-i)=n by omega) ((X.dual K n).cl φ) (X.cl x) = ev φ x := by
  let τ := equiv X K (show i+(n-i)=n by omega) ((X.dual K n).cl φ)
  have ht : ofH X K n i τ = (X.dual K n).cl φ :=
    (LinearEquiv.ofBijective _ (bijective_ofH X K n i)).apply_symm_apply _
  exact (lift_cl τ hx).symm.trans ((cl_eq_iff (cycle_lift τ) hφ).mp ht x hx)

lemma equiv_map (h : i+k=n) (f : X ⟶ₖ Y) (hf : f.Linear K)
    (a : (Y.dual K n).H i) (x : X.H k) :
    equiv X K h ((map n f hf).H i a) x = equiv Y K h a (f.H k x) := by
  obtain rfl : k = n-i := by omega
  obtain ⟨φ,hφ,rfl⟩ := cl_surj a
  obtain ⟨z,hz,rfl⟩ := cl_surj x
  rw [Hom.H_cl _ hφ, Hom.H_cl _ hz, equiv_cl (hφ.map _) hz, equiv_cl hφ (hz.map _)]
  rfl

/-- Cochain adjoint of a pairing against a fixed top functional. -/
def cup (p : Pairing X Y Z) (hp : p.Bilinear K) (τ : Dual K (Z.H n)) :
    X ⟶ₖ Y.dual K n where
  f i := ((p.fLinear hp (show i+(n-i)=n by omega)).compr₂ (lift τ)).toAddMonoidHom
  comm {i j} h x := by
    apply LinearMap.ext
    intro y
    have hle := congrArg (lift τ) (p.leibniz (show i+(n-j)=n-1 by omega) h
      (show n-j+1=n-i by omega) (sub_add_cancel n 1) x y)
    rw [lift_d, map_add, map_zsmul] at hle
    change sign j • lift τ (p.f _ x (Y.d (show n-j+1=n-i by omega) y)) =
      lift τ (p.f _ (X.d h x) y)
    rw [show sign j = -sign i by rw [← h, sign_add_one], neg_smul]
    exact (eq_neg_of_add_eq_zero_left hle.symm).symm

lemma linear_cup (p : Pairing X Y Z) (hp : p.Bilinear K) (τ : Dual K (Z.H n)) :
    (cup p hp τ).Linear K :=
  fun i r x => ((p.fLinear hp (show i+(n-i)=n by omega)).compr₂ (lift τ)).map_smul r x

lemma cup_apply (p : Pairing X Y Z) (hp : p.Bilinear K) (τ : Dual K (Z.H n))
    (x : X.E i) (y : Y.E (n-i)) :
    ev ((cup p hp τ).f i x) y = lift τ (p.f (show i+(n-i)=n by omega) x y) := rfl

lemma equiv_cup (h : i+k=n) (p : Pairing X Y Z) (hp : p.Bilinear K)
    (τ : Dual K (Z.H n)) (x : X.H i) (y : Y.H k) :
    equiv Y K h ((cup p hp τ).H i x) y = τ (p.H h x y) := by
  obtain rfl : k = n-i := by omega
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  rw [Hom.H_cl _ hx, equiv_cl (hx.map _) hy, cup_apply, lift_cl _ (p.cycle _ hx hy),
    p.H_cl _ hx hy]

lemma shortExact (n : ℤ) {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} (h : ShortExact f g)
    (hf : f.Linear K) (hg : g.Linear K) : ShortExact (map n g hg) (map n f hf) where
  inj i := by
    intro φ ψ e
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := h.surj (n-i) z
    exact DFunLike.congr_fun (congrArg ev e) y
  exact i ψ := by
    change (f.fLinear hf (n-i)).dualMap (ev ψ) = 0 ↔
      ev ψ ∈ LinearMap.range (g.fLinear hg (n-i)).dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    constructor
    · intro e y hy
      obtain ⟨x,rfl⟩ := (h.exact (n-i) y).mp hy
      exact DFunLike.congr_fun e x
    · intro hm
      exact LinearMap.ext fun x => hm _ (h.exact (n-i) (f.f _ x) |>.mpr ⟨x,rfl⟩)
  surj i := LinearMap.dualMap_surjective_of_injective
    (f := f.fLinear hf (n-i)) (h.inj (n-i))

lemma qiso (n : ℤ) (f : X ⟶ₖ Y) (hf : f.Linear K) (h : f.Qiso) :
    (map n f hf).Qiso := by
  intro i
  let e : i+(n-i)=n := by omega
  have hh : Bijective (f.HLinear hf (n-i)) := h _
  have hb := LinearMap.dualMap_bijective_iff.mpr hh
  rw [← (equiv X K e).bijective.of_comp_iff']
  convert hb.comp (equiv Y K e).bijective using 1
  exact funext fun a => LinearMap.ext (equiv_map e f hf a)

lemma bijective_cup_iff (h : i+k=n) (p : Pairing X Y Z) (hp : p.Bilinear K)
    (τ : Dual K (Z.H n)) :
    Bijective ((cup p hp τ).H i) ↔ Bijective ((p.HLinear hp h).compr₂ τ) := by
  rw [← (equiv Y K h).bijective.of_comp_iff']
  have e : (equiv Y K h) ∘ (cup p hp τ).H i = ⇑((p.HLinear hp h).compr₂ τ) :=
    funext fun x => LinearMap.ext (equiv_cup h p hp τ x)
  rw [e]

end dual
end OAI.NumberTheory.Transcendence.Cx
