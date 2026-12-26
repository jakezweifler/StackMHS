module

public import Mathlib.Algebra.Homology.SpectralObject.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# Constructing a spectral object from a tower of cochain complexes

For a tower with monic transition maps, the interval i → j is represented by
the cokernel of the transition map. Three nested steps give a short exact
sequence of these interval complexes. Its cohomology long exact sequence and
naturality give the connecting maps and axioms of an abelian spectral object.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace StackMHS.Weights.CochainTower

variable {C I : Type*} [Category* C] [Abelian C] [Category* I]

section Cokernel

variable {A B D : C} {f : A ⟶ B} {g : B ⟶ D} {fg : A ⟶ D}
  {α : cokernel f ⟶ cokernel fg} {β : cokernel fg ⟶ cokernel g}

theorem quotient_zero
    (ha : cokernel.π f ≫ α = g ≫ cokernel.π fg)
    (hb : cokernel.π fg ≫ β = cokernel.π g) : α ≫ β = 0 := by
  rw [← cancel_epi (cokernel.π f), ← Category.assoc, ha, Category.assoc, hb,
    cokernel.condition, comp_zero]

/-- Exactness of B/A ⟶ D/A ⟶ D/B for composable maps A ⟶ B ⟶ D
when the second map is mono. -/
private theorem quotient_shortExact [Mono g] (h : f ≫ g = fg)
    (ha : cokernel.π f ≫ α = g ≫ cokernel.π fg)
    (hb : cokernel.π fg ≫ β = cokernel.π g) :
    (ShortComplex.mk α β (quotient_zero ha hb)).ShortExact := by
  have ma : Mono α := by
    have sq : IsPullback f (𝟙 _) g fg :=
      IsPullback.of_vert_isIso_mono ⟨by rw [h, Category.id_comp]⟩
    have he : α = cokernel.map f fg (𝟙 _) g sq.w.symm := by
      rw [← cancel_epi (cokernel.π f), ha, cokernel.π_desc]
    rw [he]
    exact Abelian.mono_cokernel_map_of_isPullback sq
  have eb : Epi β := epi_of_epi_fac hb
  refine ShortComplex.ShortExact.mk' ?_ ma eb
  apply ShortComplex.exact_of_g_is_cokernel
  refine CokernelCofork.IsColimit.ofπ' _ _ fun {Z} k hk => ?_
  refine ⟨cokernel.desc g (cokernel.π fg ≫ k) ?_, ?_⟩
  · rw [← Category.assoc, ← ha, Category.assoc, hk, comp_zero]
  · rw [← cancel_epi (cokernel.π fg), ← Category.assoc, hb, cokernel.π_desc]

end Cokernel

section Interval

variable (T : I ⥤ C)

/-- The interval functor sends i → j to the quotient T(j)/T(i). -/
def interval : ComposableArrows I 1 ⥤ C where
  obj D := cokernel (T.map (D.map' 0 1))
  map {D D'} φ := cokernel.map _ _ (T.map (app' φ 0)) (T.map (app' φ 1))
    (by rw [← T.map_comp, ← T.map_comp, naturality' φ 0 1])
  map_id D := by
    rw [← cancel_epi (cokernel.π _), cokernel.π_desc, Category.comp_id]
    change T.map (𝟙 _) ≫ _ = _
    rw [T.map_id, Category.id_comp]
  map_comp {D D' D''} φ ψ := by
    rw [← cancel_epi (cokernel.π _), cokernel.π_desc, ← Category.assoc,
      cokernel.π_desc, Category.assoc, cokernel.π_desc]
    change T.map (app' φ 1 ≫ app' ψ 1) ≫ _ = _
    rw [T.map_comp, Category.assoc]

abbrev leftMap (D : ComposableArrows I 2) :=
  (interval T).map ((mapFunctorArrows I 0 1 0 2 2).app D)

abbrev rightMap (D : ComposableArrows I 2) :=
  (interval T).map ((mapFunctorArrows I 0 2 1 2 2).app D)

theorem π_leftMap (D : ComposableArrows I 2) :
    cokernel.π (T.map (D.map' 0 1)) ≫ leftMap T D =
      T.map (D.map' 1 2) ≫ cokernel.π (T.map (D.map' 0 2)) :=
  cokernel.π_desc ..

theorem π_rightMap (D : ComposableArrows I 2) :
    cokernel.π (T.map (D.map' 0 2)) ≫ rightMap T D =
      cokernel.π (T.map (D.map' 1 2)) := by
  have h : cokernel.π (T.map (D.map' 0 2)) ≫ rightMap T D =
      T.map (D.map' 2 2) ≫ cokernel.π (T.map (D.map' 1 2)) := cokernel.π_desc ..
  rw [D.map'_self 2, T.map_id, Category.id_comp] at h
  exact h

/-- The interval sequence for a composable pair of transitions. -/
abbrev intervalSequence (D : ComposableArrows I 2) : ShortComplex C :=
  ShortComplex.mk (leftMap T D) (rightMap T D) (quotient_zero (π_leftMap T D) (π_rightMap T D))

theorem intervalSequence_shortExact
    (mono : ∀ ⦃i j⦄ (f : i ⟶ j), Mono (T.map f)) (D : ComposableArrows I 2) :
    (intervalSequence T D).ShortExact := by
  have := mono (D.map' 1 2)
  have h : T.map (D.map' 0 1) ≫ T.map (D.map' 1 2) = T.map (D.map' 0 2) := by
    rw [← T.map_comp, ← D.map'_comp 0 1 2]
  exact quotient_shortExact h (π_leftMap T D) (π_rightMap T D)

/-- The induced map of interval sequences. -/
def intervalSequenceMap {D D' : ComposableArrows I 2} (φ : D ⟶ D') :
    intervalSequence T D ⟶ intervalSequence T D' where
  τ₁ := (interval T).map ((functorArrows I 0 1 2).map φ)
  τ₂ := (interval T).map ((functorArrows I 0 2 2).map φ)
  τ₃ := (interval T).map ((functorArrows I 1 2 2).map φ)
  comm₁₂ := by
    change _ ≫ leftMap T D' = leftMap T D ≫ _
    unfold leftMap
    rw [← (interval T).map_comp, ← (interval T).map_comp,
      (mapFunctorArrows I 0 1 0 2 2).naturality]
  comm₂₃ := by
    change _ ≫ rightMap T D' = rightMap T D ≫ _
    unfold rightMap
    rw [← (interval T).map_comp, ← (interval T).map_comp,
      (mapFunctorArrows I 0 2 1 2 2).naturality]

variable {T} {T' T'' : I ⥤ C}

/-- A map of towers acts naturally on all interval quotients. -/
def intervalMap (α : T ⟶ T') : interval T ⟶ interval T' where
  app D := cokernel.map _ _ (α.app _) (α.app _) (α.naturality (D.map' 0 1)).symm
  naturality D D' φ := by
    dsimp only [interval]
    rw [← cancel_epi (cokernel.π (T.map (D.map' 0 1))), ← Category.assoc, cokernel.π_desc, Category.assoc,
      cokernel.π_desc, ← Category.assoc (cokernel.π _), cokernel.π_desc, Category.assoc,
      cokernel.π_desc, ← Category.assoc, α.naturality, Category.assoc]

@[reassoc]
theorem π_intervalMap (α : T ⟶ T') (D : ComposableArrows I 1) :
    cokernel.π (T.map (D.map' 0 1)) ≫ (intervalMap α).app D =
      α.app _ ≫ cokernel.π (T'.map (D.map' 0 1)) :=
  cokernel.π_desc ..

@[simp]
theorem intervalMap_id (T : I ⥤ C) : intervalMap (𝟙 T) = 𝟙 (interval T) := by
  ext D
  dsimp only [intervalMap, NatTrans.id_app, interval]
  rw [← cancel_epi (cokernel.π _), cokernel.π_desc, Category.id_comp, Category.comp_id]

@[simp]
theorem intervalMap_comp (α : T ⟶ T') (β : T' ⟶ T'') :
    intervalMap (α ≫ β) = intervalMap α ≫ intervalMap β := by
  ext D
  dsimp only [intervalMap, NatTrans.comp_app, interval]
  rw [← cancel_epi (cokernel.π _), cokernel.π_desc, ← Category.assoc (cokernel.π _),
    cokernel.π_desc, Category.assoc, Category.assoc, cokernel.π_desc]

/-- Functoriality of the short exact sequences in the tower. -/
def mapIntervalSequence (α : T ⟶ T') (D : ComposableArrows I 2) :
    intervalSequence T D ⟶ intervalSequence T' D where
  τ₁ := (intervalMap α).app _
  τ₂ := (intervalMap α).app _
  τ₃ := (intervalMap α).app _
  comm₁₂ := ((intervalMap α).naturality ((mapFunctorArrows I 0 1 0 2 2).app D)).symm
  comm₂₃ := ((intervalMap α).naturality ((mapFunctorArrows I 0 2 1 2 2).app D)).symm

end Interval

section SpectralObject

variable (T : I ⥤ CochainComplex C ℤ) (mono : ∀ ⦃i j⦄ (f : i ⟶ j), Mono (T.map f))

/-- The spectral object of a tower of complexes. The only assumption on
transitions is that they are monomorphisms of complexes. -/
def spectralObject : Abelian.SpectralObject C I where
  H n := interval T ⋙ HomologicalComplex.homologyFunctor C _ n
  δ' n m h :=
    { app D := (intervalSequence_shortExact T mono D).δ n m h
      naturality D D' φ :=
        (HomologicalComplex.HomologySequence.δ_naturality (intervalSequenceMap T φ)
          (intervalSequence_shortExact T mono D) (intervalSequence_shortExact T mono D')
          n m h).symm }
  exact₁' n m h D :=
    ((intervalSequence_shortExact T mono D).homology_exact₁ n m h).exact_toComposableArrows
  exact₂' n D :=
    ((intervalSequence_shortExact T mono D).homology_exact₂ n).exact_toComposableArrows
  exact₃' n m h D :=
    ((intervalSequence_shortExact T mono D).homology_exact₃ n m h).exact_toComposableArrows

/-- The connecting morphism is the one from the actual short exact sequence of complexes. -/
theorem spectralObject_δ {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (n m : ℤ) (h : n + 1 = m) :
    (spectralObject T mono).δ f g n m h =
      (intervalSequence_shortExact T mono (mk₂ f g)).δ n m h := rfl

variable {T} {T' T'' : I ⥤ CochainComplex C ℤ}
  (mono' : ∀ ⦃i j⦄ (f : i ⟶ j), Mono (T'.map f))
  (mono'' : ∀ ⦃i j⦄ (f : i ⟶ j), Mono (T''.map f))

/-- Every map of monic towers induces a map of spectral objects. -/
def spectralObjectMap (α : T ⟶ T') :
    spectralObject T mono ⟶ spectralObject T' mono' where
  hom n := Functor.whiskerRight (intervalMap α) (HomologicalComplex.homologyFunctor C _ n)
  comm n m h _ _ _ f g :=
    HomologicalComplex.HomologySequence.δ_naturality (mapIntervalSequence α (mk₂ f g))
      (intervalSequence_shortExact T mono _) (intervalSequence_shortExact T' mono' _) n m h

@[simp]
theorem spectralObjectMap_id :
    spectralObjectMap mono mono (𝟙 T) = 𝟙 (spectralObject T mono) := by
  apply Abelian.SpectralObject.Hom.ext
  funext n
  dsimp [spectralObjectMap]
  rw [intervalMap_id]
  exact Functor.whiskerRight_id' _

@[simp]
theorem spectralObjectMap_comp (α : T ⟶ T') (β : T' ⟶ T'') :
    spectralObjectMap mono mono'' (α ≫ β) =
      spectralObjectMap mono mono' α ≫ spectralObjectMap mono' mono'' β := by
  apply Abelian.SpectralObject.Hom.ext
  funext n
  dsimp [spectralObjectMap]
  rw [intervalMap_comp]
  exact Functor.whiskerRight_comp _ _ _

end SpectralObject

end StackMHS.Weights.CochainTower
