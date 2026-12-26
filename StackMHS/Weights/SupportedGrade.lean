module

public import StackMHS.Weights.SupportedProper
public import StackMHS.Weights.Purity

/-!
# Kernels and upper weight grades in exact sequences

Suppose A → B → C is exact at B and Wₙ A = A. When the kernel on A is
Wₙ₋₁ A, the first arrow identifies grᵂₙ A with the actual kernel on B.
The comparison commutes with maps of exact sequences. This applies to
a projection from relative cohomology to a pure ambient group.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace StackMHS.MHS.Hom

variable {U V Z : Type u}
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
    {A : MHS U} {B : MHS V} {C : MHS Z} (f : Hom A B) (g : Hom B C)

/-- For an exact pair with one arrow injective, identify its source
with the induced Hodge structure on the actual rational kernel. -/
def exactKernelIso (hi : Function.Injective f.toLinearMap)
    (he : Function.Exact f.toLinearMap g.toLinearMap) :
    MHSCat.of A ≅ MHSCat.of g.kernel := by
  let l := f.liftSub g.isSub_ker he.linearMap_ker_eq.ge
  have : IsIso (MHSCat.ofHom l) := by
    refine (MHSCat.isIso_iff_bijective _).mpr ⟨?_,?_⟩
    · intro x y h
      exact hi (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx⟩ := (he y).mp y.property
      exact ⟨x,Subtype.ext hx⟩
  exact asIso (MHSCat.ofHom l)

@[reassoc, simp]
theorem exactKernelIso_ι (hi : Function.Injective f.toLinearMap)
    (he : Function.Exact f.toLinearMap g.toLinearMap) :
    (f.exactKernelIso g hi he).hom ≫ MHSCat.ofHom g.isSub_ker.inclusion = MHSCat.ofHom f :=
  inclusion_liftSub f g.isSub_ker he.linearMap_ker_eq.ge

/-- A bound on the first and a lower bound on the last term determine
the kernel of the second arrow, without assumptions on the middle. -/
theorem ker_eq_weight_of_exact (he : Function.Exact f.toLinearMap g.toLinearMap)
    {w : ℤ} (ha : A.W w = ⊤) (hc : C.W w = ⊥) :
    LinearMap.ker g.toLinearMap = B.W w := by
  apply le_antisymm
  · rw [he.linearMap_ker_eq, ← Submodule.map_top, ← ha]
    exact f.mapW _
  · rw [← Submodule.comap_bot, ← hc, ← Submodule.map_le_iff_le_comap]
    exact g.mapW _

/-- An upper bound on the first term makes the second map injective on
all higher graded pieces. -/
theorem grWeight_injective_of_exact (he : Function.Exact f.toLinearMap g.toLinearMap)
    {w : ℤ} (ha : A.W (w - 1) = ⊤) : Function.Injective (g.grWeightMap w) := by
  apply LinearMap.ker_eq_bot.mp
  rw [(grWeight_exact f g he w).linearMap_ker_eq]
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (Filtered.previous A.W w).mkQ_surjective x
  have hz : (Filtered.previous A.W w).mkQ y = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact show (y : U) ∈ A.W (w - 1) from ha.symm ▸ Submodule.mem_top
  rw [hz, map_zero, map_zero]

variable (n : ℤ) (hk : LinearMap.ker f.toLinearMap = A.W (n - 1))

/-- The factorization of f through the indicated graded piece. -/
def descendGrade : Hom (A.grWeight n) B :=
  (f.comp (A.isSub_W n).inclusion).descQuotient (A.isSub_previous n) (by
    change Filtered.previous A.W n ≤ LinearMap.ker (f.toLinearMap.comp (A.W n).subtype)
    rw [LinearMap.ker_comp, hk]
    exact le_rfl)

@[simp] theorem descendGrade_mk (x : A.W n) :
    (f.descendGrade n hk).toLinearMap ((Filtered.previous A.W n).mkQ x) = f.toLinearMap x :=
  rfl

theorem descendGrade_injective : Function.Injective (f.descendGrade n hk).toLinearMap := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  obtain ⟨y,rfl⟩ := (Filtered.previous A.W n).mkQ_surjective x
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (y : U) ∈ A.W (n - 1)
  rw [← hk]
  exact hx

theorem descendGrade_exact (ht : A.W n = ⊤)
    (he : Function.Exact f.toLinearMap g.toLinearMap) :
    Function.Exact (f.descendGrade n hk).toLinearMap g.toLinearMap := by
  intro y
  rw [he y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(Filtered.previous A.W n).mkQ ⟨x,ht.symm ▸ Submodule.mem_top⟩,rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨v,rfl⟩ := (Filtered.previous A.W n).mkQ_surjective x
    exact ⟨v,rfl⟩

/-- Identification of the highest grade with the kernel of g. -/
def topKernelIso (ht : A.W n = ⊤) (he : Function.Exact f.toLinearMap g.toLinearMap) :
    MHSCat.of (A.grWeight n) ≅ MHSCat.of g.kernel :=
  (f.descendGrade n hk).exactKernelIso g (f.descendGrade_injective n hk)
    (f.descendGrade_exact g n hk ht he)

@[reassoc]
theorem topKernelIso_ι (ht : A.W n = ⊤) (he : Function.Exact f.toLinearMap g.toLinearMap) :
    (MHSCat.grWeightπ n).app (MHSCat.of A) ≫
      (f.topKernelIso g n hk ht he).hom ≫ MHSCat.ofHom g.isSub_ker.inclusion =
        (MHSCat.weightι n).app (MHSCat.of A) ≫ MHSCat.ofHom f := by
  apply MHSCat.hom_ext
  exact LinearMap.ext fun _ => rfl

end StackMHS.MHS.Hom

namespace StackMHS.MHSCat

variable {A A' B B' : MHSCat.{u}} {n : ℤ}

/-- The compatibility with a square on the original objects determines
the square on the highest grade, by naturality of the quotient map. -/
theorem topGrade_natural (f : A ⟶ B) (f' : A' ⟶ B')
    (u : A ⟶ A') (v : B ⟶ B') (e : u ≫ f' = f ≫ v)
    (a : (grWeight n).obj A ⟶ B) (a' : (grWeight n).obj A' ⟶ B')
    (h : (grWeightπ n).app A ≫ a = (weightι n).app A ≫ f)
    (h' : (grWeightπ n).app A' ≫ a' = (weightι n).app A' ≫ f') :
    (grWeight n).map u ≫ a' = a ≫ v := by
  apply (cancel_epi ((grWeightπ n).app A)).mp
  rw [← Category.assoc, ← (grWeightπ n).naturality, Category.assoc, h',
    ← Category.assoc, (weightι n).naturality, Functor.id_map, Category.assoc,
    e, ← Category.assoc, ← h, Category.assoc]

end StackMHS.MHSCat
