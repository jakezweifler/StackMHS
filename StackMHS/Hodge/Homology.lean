module

public import StackMHS.Hodge.ExactFunctor
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Homology and quasi-isomorphisms of complexes of rational MHS

An exact functor commutes naturally with homology. In particular, the rational
realization detects quasi-isomorphisms, and all weight graded functors together
detect them too. The latter assertion uses the finiteness of the weight
filtration and strictness, without choosing a splitting over the rationals.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS

section Comparison

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {ι : Type*} {c : ComplexShape ι} (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- Compare homology after applying an exact functor with applying it to homology. -/
def mapHomologyIso (K : HomologicalComplex C c) (i : ι) :
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) :=
  (K.sc i).mapHomologyIso F

@[reassoc]
theorem mapHomologyIso_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L) (i : ι) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map φ) i ≫
      (mapHomologyIso F L i).hom =
    (mapHomologyIso F K i).hom ≫ F.map (HomologicalComplex.homologyMap φ i) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor C c i).map φ) F

/-- Naturality in all complexes of the given shape. -/
def mapHomologyNatIso (c : ComplexShape ι) (i : ι) :
    F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ≅
      HomologicalComplex.homologyFunctor C c i ⋙ F :=
  NatIso.ofComponents (fun K => mapHomologyIso F K i) (fun φ => mapHomologyIso_naturality F φ i)

/-- Compatibility with natural transformations, e.g. the maps between weight steps. -/
theorem mapHomologyIso_naturality_functor {F G : C ⥤ D}
    [F.Additive] [G.Additive] [F.PreservesHomology] [G.PreservesHomology]
    (τ : F ⟶ G) (K : HomologicalComplex C c) (i : ι) :
    HomologicalComplex.homologyMap ((τ.mapHomologicalComplex c).app K) i =
      (mapHomologyIso F K i).hom ≫ τ.app (K.homology i) ≫ (mapHomologyIso G K i).inv :=
  ShortComplex.homologyMap_mapNatTrans (K.sc i) τ

end Comparison

namespace MHSCat

section Detection

variable {X Y : MHSCat.{u}}

/-- A morphism whose maps on every graded piece vanish is zero.

Its images of the weight steps form a decreasing family by strictness and
the vanishing hypothesis. Since they also form an increasing family, the
range at the top step agrees with the zero image at the bottom step. -/
theorem eq_zero_of_grWeight_map_eq_zero (f : X ⟶ Y)
    (h : ∀ n, (grWeight n).map f = 0) : f = 0 := by
  let A (n : ℤ) := (X.str.W n).map (hom f).toLinearMap
  have hm : Monotone A := fun _ _ hij => Submodule.map_mono (X.str.monoW hij)
  have ha : Antitone A := by
    apply antitone_int_of_succ_le
    intro n
    unfold A
    rw [(hom f).strictW n]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨LinearMap.mem_range_self _ x, ?_⟩
    let y : X.str.W (n + 1) := ⟨x, hx⟩
    have hy := congrArg (fun k => (hom k).toLinearMap
      ((Filtered.previous X.str.W (n + 1)).mkQ y)) (h (n + 1))
    change (Filtered.previous Y.str.W (n + 1)).mkQ ((hom f).weightMap (n + 1) y) = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    change (hom f).toLinearMap x ∈ Y.str.W (n + 1 - 1) at hy
    simpa using hy
  obtain ⟨l, hl⟩ := X.str.botW
  obtain ⟨r, hr⟩ := X.str.topW
  have hle : A r ≤ A l := (le_total r l).elim (fun e => hm e) (fun e => ha e)
  apply hom_ext
  change (hom f).toLinearMap = 0
  apply LinearMap.range_eq_bot.mp
  simpa [A, hr, hl] using hle

/-- Weight graded functors are jointly faithful. -/
theorem grWeight_jointlyFaithful :
    JointlyFaithful (D := fun _ : ℤ => MHSCat.{u}) grWeight.{u} where
  map_injective {X Y} f g h := by
    apply sub_eq_zero.mp
    apply eq_zero_of_grWeight_map_eq_zero
    intro n
    rw [Functor.map_sub, h, sub_self]

/-- Isomorphisms can be tested on all the pure graded pieces. -/
theorem grWeight_jointlyReflectIsomorphisms :
    JointlyReflectIsomorphisms (D := fun _ : ℤ => MHSCat.{u}) grWeight.{u} :=
  grWeight_jointlyFaithful.jointlyReflectsIsomorphisms

theorem shortExact_iff_grWeight (S : ShortComplex MHSCat.{u}) :
    S.ShortExact ↔ ∀ n, (S.map (grWeight n)).ShortExact :=
  grWeight_jointlyReflectIsomorphisms.shortExact_iff S

theorem exact_iff_grWeight (S : ShortComplex MHSCat.{u}) :
    S.Exact ↔ ∀ n, (S.map (grWeight n)).Exact :=
  grWeight_jointlyReflectIsomorphisms.exact_iff S

end Detection

section Complexes

variable {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex MHSCat.{u} c} (φ : K ⟶ L)

/-- A map of complexes is a quasi-isomorphism iff it is one after forgetting to ℚ. -/
theorem quasiIso_iff_forget :
    QuasiIso φ ↔ QuasiIso ((forget.mapHomologicalComplex c).map φ) :=
  (HomologicalComplex.quasiIso_map_iff_of_preservesHomology φ forget).symm

/-- Quasi-isomorphisms can equally be tested on weight graded complexes. -/
theorem quasiIso_iff_grWeight :
    QuasiIso φ ↔ ∀ n, QuasiIso (((grWeight n).mapHomologicalComplex c).map φ) :=
  grWeight_jointlyReflectIsomorphisms.quasiIso_iff φ

/-- Degreewise test for a quasi-isomorphism. -/
theorem quasiIsoAt_iff_grWeight (i : ι) :
    QuasiIsoAt φ i ↔ ∀ n, QuasiIsoAt (((grWeight n).mapHomologicalComplex c).map φ) i :=
  grWeight_jointlyReflectIsomorphisms.quasiIsoAt_iff φ i

end Complexes

end MHSCat

end StackMHS
