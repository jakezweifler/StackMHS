module

public import StackMHS.Geometry.SmoothCoproduct

/-!
# Products of finite covers

For gluing the transition maps on the Čech relation, the products over
the base of two coproducts in SFT can be checked on each ordered pair
of summands. The same statement remains true after postcomposition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StackMHS.Descent.Groupoid.OrbitTest

variable {S T : Scheme.{0}} {ι : Type} [Finite ι]

/-- Product over S with a fixed right factor. -/
def mulR (B : SFT S) : SFT S ⥤ SFT S where
  obj A := A.prod B
  map f := SFT.prodMap f (𝟙 B)
  map_id _ := SFT.prodMap_id ..
  map_comp _ _ := by rw [← SFT.prodMap_comp, Category.id_comp]

/-- Product over S with a fixed left factor. -/
def mulL (A : SFT S) : SFT S ⥤ SFT S where
  obj B := A.prod B
  map g := SFT.prodMap (𝟙 A) g
  map_id _ := SFT.prodMap_id ..
  map_comp _ _ := by rw [← SFT.prodMap_comp, Category.id_comp]

private def rightIso (B : SFT S) :
    SFT.baseChangeFunctor B.π ⋙ SFT.postFunctor B.π ≅ mulR B :=
  NatIso.ofComponents (fun A =>
    { hom := ⟨𝟙 _, by erw [Category.id_comp]; exact (SFT.prod_pb A B).w⟩
      inv := ⟨𝟙 _, by erw [Category.id_comp]; exact (SFT.prod_pb A B).w.symm⟩
      hom_inv_id := SFT.Hom.ext (Category.id_comp _)
      inv_hom_id := SFT.Hom.ext (Category.id_comp _) }) (by
    intro A C f
    apply SFT.Hom.ext
    change (f.baseChange B.π).hom ≫ 𝟙 _ = 𝟙 _ ≫ (SFT.prodMap f (𝟙 B)).hom
    erw [Category.id_comp, Category.comp_id]
    apply (SFT.prod_pb C B).hom_ext
    · erw [← SFT.comp_hom (SFT.prodMap f (𝟙 B)), SFT.prodMap_fst]
    · erw [← SFT.comp_hom (SFT.prodMap f (𝟙 B)), SFT.prodMap_snd, Category.comp_id])

private def swap (A B : SFT S) : A.prod B ⟶ B.prod A :=
  SFT.pair (SFT.snd A B) (SFT.fst A B)

private theorem swap_swap (A B : SFT S) : swap A B ≫ swap B A = 𝟙 _ := by
  apply SFT.prod_ext <;> simp [swap]

private def leftIso (B : SFT S) : mulR B ≅ mulL B :=
  NatIso.ofComponents (fun A => ⟨swap A B, swap B A, swap_swap _ _, swap_swap _ _⟩)
    (by
      intro A C f
      change SFT.prodMap f (𝟙 B) ≫ swap C B = swap A B ≫ SFT.prodMap (𝟙 B) f
      apply SFT.prod_ext <;> simp [swap])

instance (B : SFT S) : PreservesColimitsOfShape (Discrete ι) (mulR B) :=
  preservesColimitsOfShape_of_natIso (rightIso B)

instance (B : SFT S) : PreservesColimitsOfShape (Discrete ι) (mulL B) :=
  preservesColimitsOfShape_of_natIso (leftIso B)

variable (V : ι → SFT S) (F : SFT S ⥤ SFT T)
    [PreservesColimitsOfShape (Discrete ι) F] {D : SFT T}

def assemble (u : ∀ i, F.obj (V i) ⟶ D) : F.obj (∐ V) ⟶ D :=
  inv (sigmaComparison F V) ≫ Sigma.desc u

@[reassoc (attr := simp)]
theorem assemble_fac (u : ∀ i, F.obj (V i) ⟶ D) (i : ι) :
    F.map (Sigma.ι V i) ≫ assemble V F u = u i := by
  rw [assemble, map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_comp_desc]

theorem sum_ext {f g : F.obj (∐ V) ⟶ D}
    (e : ∀ i, F.map (Sigma.ι V i) ≫ f = F.map (Sigma.ι V i) ≫ g) : f = g := by
  rw [← cancel_epi (sigmaComparison F V)]
  apply Sigma.hom_ext
  intro i
  rw [ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison_assoc, e]

abbrev pairIn (i j : ι) : (V i).prod (V j) ⟶ (∐ V).prod (∐ V) :=
  SFT.prodMap (Sigma.ι V i) (Sigma.ι V j)

private theorem pairIn_eq (i j : ι) :
    pairIn V i j = (mulL (V i)).map (Sigma.ι V j) ≫ (mulR (∐ V)).map (Sigma.ι V i) := by
  change _ = SFT.prodMap (𝟙 _) _ ≫ SFT.prodMap _ (𝟙 _)
  rw [← SFT.prodMap_comp, Category.id_comp, Category.comp_id]

def assemblePair (u : ∀ i j, F.obj ((V i).prod (V j)) ⟶ D) :
    F.obj ((∐ V).prod (∐ V)) ⟶ D :=
  assemble V (mulR (∐ V) ⋙ F) fun i => assemble V (mulL (V i) ⋙ F) (u i)

@[reassoc (attr := simp)]
theorem assemblePair_fac (u : ∀ i j, F.obj ((V i).prod (V j)) ⟶ D) (i j : ι) :
    F.map (pairIn V i j) ≫ assemblePair V F u = u i j := by
  erw [pairIn_eq, F.map_comp, Category.assoc]
  exact (congrArg (((mulL (V i) ⋙ F).map (Sigma.ι V j)) ≫ ·)
    (assemble_fac V (mulR (∐ V) ⋙ F)
      (fun i => assemble V (mulL (V i) ⋙ F) (u i)) i)).trans
      (assemble_fac V (mulL (V i) ⋙ F) (u i) j)

theorem pair_ext {f g : F.obj ((∐ V).prod (∐ V)) ⟶ D}
    (e : ∀ i j, F.map (pairIn V i j) ≫ f = F.map (pairIn V i j) ≫ g) : f = g := by
  apply sum_ext V (mulR (∐ V) ⋙ F)
  intro i
  apply sum_ext V (mulL (V i) ⋙ F)
  intro j
  have h := e i j
  erw [pairIn_eq, F.map_comp, Category.assoc, Category.assoc] at h
  exact h

abbrev tripleIn (i j k : ι) :
    (V i).prod ((V j).prod (V k)) ⟶ (∐ V).prod ((∐ V).prod (∐ V)) :=
  SFT.prodMap (Sigma.ι V i) (pairIn V j k)

theorem triple_ext {f g : F.obj ((∐ V).prod ((∐ V).prod (∐ V))) ⟶ D}
    (e : ∀ i j k, F.map (tripleIn V i j k) ≫ f = F.map (tripleIn V i j k) ≫ g) :
    f = g := by
  apply sum_ext V (mulR ((∐ V).prod (∐ V)) ⋙ F)
  intro i
  apply pair_ext V (mulL (V i) ⋙ F)
  intro j k
  have h := e i j k
  have eq : tripleIn V i j k = (mulL (V i)).map (pairIn V j k) ≫
      (mulR ((∐ V).prod (∐ V))).map (Sigma.ι V i) := by
    change _ = SFT.prodMap (𝟙 _) _ ≫ SFT.prodMap _ (𝟙 _)
    rw [← SFT.prodMap_comp, Category.id_comp, Category.comp_id]
  erw [eq, F.map_comp, Category.assoc, Category.assoc] at h
  exact h

end StackMHS.Descent.Groupoid.OrbitTest
