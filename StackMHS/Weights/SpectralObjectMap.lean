module

public import Mathlib.Algebra.Homology.SpectralObject.FirstPage

/-!
# Maps of spectral objects on the page terms

The homology defining a page term is functorial both in a morphism of
spectral objects and in a morphism of triples of arrows. Prove the
interchange law and compatibility with the differentials, opcycles and
the first-page comparison. The construction works in any abelian category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ComposableArrows

namespace StackMHS.Weights.SpectralMap

variable {C I : Type*} [Category* C] [Abelian C] [Category* I]
  {X Y Z : SpectralObject C I} (φ : X ⟶ Y)

section Opcycles

variable {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (n : ℤ)

/-- A map of spectral objects acts on the cokernel of a connecting map. -/
def opcycles : X.opcycles f g n ⟶ Y.opcycles f g n :=
  X.descOpcycles f g (n - 1) n (by omega)
    ((φ.hom n).app (mk₁ f) ≫ Y.pOpcycles f g n) (by
      rw [SpectralObject.Hom.comm_assoc, Y.δ_pOpcycles .., comp_zero])

@[reassoc (attr := simp)]
theorem p_opcycles : X.pOpcycles f g n ≫ opcycles φ f g n =
    (φ.hom n).app (mk₁ f) ≫ Y.pOpcycles f g n :=
  X.p_descOpcycles _ _ _ _ _ _ _

@[reassoc]
theorem opcycles_from (fg : i ⟶ k) (h : f ≫ g = fg) :
    opcycles φ f g n ≫ Y.fromOpcycles f g fg h n =
      X.fromOpcycles f g fg h n ≫ (φ.hom n).app (mk₁ fg) := by
  rw [← cancel_epi (X.pOpcycles f g n), p_opcycles_assoc,
    Y.p_fromOpcycles, X.p_fromOpcycles_assoc, NatTrans.naturality]

end Opcycles

section Terms

variable {i j k l : I} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l)
  (a b c : ℤ)

/-- Map between the three-term complexes used to define E. -/
@[simps, implicit_reducible]
def sc (hab : a + 1 = b := by omega) (hbc : b + 1 = c := by omega) :
    X.shortComplex f g h a b c hab hbc ⟶ Y.shortComplex f g h a b c hab hbc where
  τ₁ := (φ.hom a).app (mk₁ h)
  τ₂ := (φ.hom b).app (mk₁ g)
  τ₃ := (φ.hom c).app (mk₁ f)
  comm₁₂ := (φ.comm _ _ hab g h).symm
  comm₂₃ := (φ.comm _ _ hbc f g).symm

/-- Action on a page term. -/
def term (hab : a + 1 = b := by omega) (hbc : b + 1 = c := by omega) :
    X.E f g h a b c hab hbc ⟶ Y.E f g h a b c hab hbc :=
  ShortComplex.homologyMap (sc φ f g h a b c hab hbc)

@[simp]
theorem term_id (hab : a + 1 = b := by omega) (hbc : b + 1 = c := by omega) :
    term (𝟙 X) f g h a b c hab hbc = 𝟙 _ :=
  ShortComplex.homologyMap_id _

@[reassoc]
theorem term_comp (ψ : Y ⟶ Z) (hab : a + 1 = b := by omega)
    (hbc : b + 1 = c := by omega) :
    term (φ ≫ ψ) f g h a b c hab hbc =
      term φ f g h a b c hab hbc ≫ term ψ f g h a b c hab hbc :=
  ShortComplex.homologyMap_comp (sc φ f g h a b c hab hbc) (sc ψ f g h a b c hab hbc)

/-- Naturality under a simultaneous change of the three arrows. -/
@[reassoc]
theorem term_map {i' j' k' l' : I} (f' : i' ⟶ j') (g' : j' ⟶ k') (h' : k' ⟶ l')
    (α : mk₃ f g h ⟶ mk₃ f' g' h') (hab : a + 1 = b := by omega)
    (hbc : b + 1 = c := by omega) :
    term φ f g h a b c hab hbc ≫ Y.map f g h f' g' h' α a b c hab hbc =
      X.map f g h f' g' h' α a b c hab hbc ≫ term φ f' g' h' a b c hab hbc := by
  unfold term SpectralObject.map
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  congr 1
  ext <;> exact ((φ.hom _).naturality _).symm

@[reassoc]
theorem term_ι (hab : a + 1 = b := by omega) (hbc : b + 1 = c := by omega) :
    term φ f g h a b c hab hbc ≫ Y.ιE f g h a b c hab hbc =
      X.ιE f g h a b c hab hbc ≫ opcycles φ g h b := by
  unfold term SpectralObject.ιE
  rw [ShortComplex.homologyι_naturality_assoc, Category.assoc]
  congr 1
  rw [← cancel_epi (X.shortComplex f g h a b c hab hbc).pOpcycles,
    ShortComplex.p_opcyclesMap_assoc, Y.p_opcyclesIso_hom ..,
    X.p_opcyclesIso_hom_assoc .., p_opcycles, sc_τ₂ ..]

@[reassoc]
theorem toCycles_π_term (fg : i ⟶ k) (hfg : f ≫ g = fg)
    (hab : a + 1 = b := by omega) (hbc : b + 1 = c := by omega) :
    X.toCycles f g fg hfg b ≫ X.πE f g h a b c hab hbc ≫ term φ f g h a b c hab hbc =
      (φ.hom b).app (mk₁ fg) ≫ Y.toCycles f g fg hfg b ≫ Y.πE f g h a b c hab hbc := by
  rw [← cancel_mono (Y.ιE f g h a b c hab hbc)]
  simp only [Category.assoc, term_ι, SpectralObject.πE_ιE_assoc, SpectralObject.πE_ιE,
    p_opcycles, SpectralObject.toCycles_i_assoc, NatTrans.naturality_assoc]

@[reassoc]
theorem opcyclesToE_term (fg : i ⟶ k) (hfg : f ≫ g = fg)
    (hab : a + 1 = b := by omega) (hbc : b + 1 = c := by omega) :
    X.opcyclesToE f g h fg hfg a b c hab hbc ≫ term φ f g h a b c hab hbc =
      opcycles φ fg h b ≫ Y.opcyclesToE f g h fg hfg a b c hab hbc := by
  rw [← cancel_epi (X.pOpcycles fg h b), X.p_opcyclesToE_assoc ..,
    p_opcycles_assoc, Y.p_opcyclesToE .., toCycles_π_term ..]

@[reassoc]
theorem term_EIsoH (hab : a + 1 = b := by omega) (hbc : b + 1 = c := by omega) :
    term φ (𝟙 _) g (𝟙 _) a b c hab hbc ≫ (Y.EIsoH g a b c hab hbc).hom =
      (X.EIsoH g a b c hab hbc).hom ≫ (φ.hom b).app (mk₁ g) :=
  (ShortComplex.LeftHomologyMapData.ofZeros
    (sc φ _ _ _ _ _ _ hab hbc) ..).homologyMap_comm

end Terms

/-- Differential compatibility follows from the connecting-map square on a
surjection onto the source term. -/
@[reassoc]
theorem term_d {i₀ i₁ i₂ i₃ i₄ i₅ : I} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂)
    (f₃ : i₂ ⟶ i₃) (f₄ : i₃ ⟶ i₄) (f₅ : i₄ ⟶ i₅) (a b c d : ℤ)
    (hab : a + 1 = b := by omega) (hbc : b + 1 = c := by omega)
    (hcd : c + 1 = d := by omega) :
    term φ f₃ f₄ f₅ a b c hab hbc ≫ Y.d f₁ f₂ f₃ f₄ f₅ a b c d hab hbc hcd =
      X.d f₁ f₂ f₃ f₄ f₅ a b c d hab hbc hcd ≫ term φ f₁ f₂ f₃ b c d hbc hcd := by
  rw [← cancel_epi (X.πE f₃ f₄ f₅ a b c hab hbc),
    ← cancel_epi (X.toCycles f₃ f₄ _ rfl b), toCycles_π_term_assoc ..,
    Y.toCycles_πE_d _ _ _ _ _ _ rfl _ rfl a b c d hab hbc hcd,
    X.toCycles_πE_d_assoc _ _ _ _ _ _ rfl _ rfl a b c d hab hbc hcd,
    toCycles_π_term .., SpectralObject.Hom.comm_assoc]

end StackMHS.Weights.SpectralMap
