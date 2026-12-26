module

public import StackMHS.Hodge.LocalizationNatural
public import StackMHS.Hodge.ForgetSupport

/-!
# Localization in a proper pair

For any open part of a proper scheme with any closed complement,
the localization sequence identifies with the actual long exact
sequence of the pair. In particular extension by zero becomes
projection and the connecting map becomes the singular coboundary.
The comparison works even when the open is not dense and the
complement is not reduced.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

namespace StackMHS

open Betti Compactification

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
    {U X Z : SchFT K}

namespace Compactification.Localization

variable (A : Compactification X) (z : Z ⟶ X) [IsClosedImmersion z.hom]

/-- Map the original closed part into the enlarged boundary. -/
def closedIn : Z ⟶ union A z := (closedModel A z).j ≫ side A z

omit [Geo.Mixed] in
@[reassoc] theorem closedIn_outer : closedIn A z ≫ outer A z = z ≫ A.j := by
  rw [closedIn, Category.assoc, side_outer]
  exact (extension A z).comm

omit [Geo.Mixed] in
private theorem closed_aux {A B C D E F : MHSCat.{0}}
    (x : A ≅ B) (y : C ≅ B) (p : C ⟶ D) (q : B ⟶ E) (v : D ⟶ E) (w : E ⟶ F)
    (u : D ⟶ F) (h : y.hom ≫ q = p ≫ v) (k : u = v ≫ w) :
    (x.hom ≫ y.inv) ≫ p ≫ u = x.hom ≫ q ≫ w := by
  rw [k, ← Category.assoc p, ← h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Restriction from the enlarged boundary recovers the map forgetting
supports on the original closed part. -/
@[reassoc] theorem closedIso_forget [Nonempty (Compactification Z)] (i : ℤ) :
    (closedIso s A z i).hom ≫ MHSCat.ofHom (relativeProjection s i (inner A z)) ≫
      MHSCat.ofHom (singularPull s i (closedIn A z)) = forgetSupport s i Z := by
  rw [← forgetSupport_model s i (closedModel A z)]
  exact closed_aux (compactSupportIso s i Z (closedModel A z)) (excisionIso s A z i)
    (MHSCat.ofHom (relativeProjection s i (inner A z)))
    (MHSCat.ofHom (relativeProjection s i (closedModel A z).inclusion))
    (MHSCat.ofHom (singularPull s i (side A z)))
    (MHSCat.ofHom (singularPull s i (closedModel A z).j))
    (MHSCat.ofHom (singularPull s i (closedIn A z)))
    (relativeProjection_natural s i _ _ _ _ (square A z))
    (singularPull_comp s i _ _)

end Compactification.Localization

namespace ProperPair

open Compactification.Localization

variable (P : ProperPair U) (A : Compactification P.ambient)

/-- Compare the given proper pair with the first term in the triple for
localization attached to any compactification of its ambient scheme. -/
def enlarge : P.arrow ⟶ (openModel A P.inclusion P.j P.complement).arrow :=
  Arrow.homMk (closedIn A P.inclusion) A.j (closedIn_outer A P.inclusion)

def enlargePull (i : ℤ) :
    relativeObj s (outer A P.inclusion) i ⟶ P.cohomology s i :=
  (relativeFunctor s i).map (X := op (openModel A P.inclusion P.j P.complement).arrow)
    (Y := op P.arrow) (P.enlarge A).op

variable [Nonempty (Compactification U)]

@[reassoc] theorem openIso_enlarge (i : ℤ) :
    (openIso s A P.inclusion P.j P.complement i).hom ≫
      P.enlargePull s A i = (P.supportIso s i).hom :=
  supportIso_compare s i P (openModel A P.inclusion P.j P.complement) (P.enlarge A) rfl

variable [Nonempty (Compactification P.ambient)]

omit [Geo.Mixed] in
private theorem projection_aux {A B C D E F G : MHSCat.{0}}
    (u : A ⟶ B) (x : B ≅ C) (y : A ≅ D) (z : A ≅ E) (r : D ⟶ E)
    (v : D ⟶ C) (w : C ⟶ F) (k : D ⟶ F) (t : F ⟶ G) (q : E ⟶ G)
    (h₁ : u ≫ x.hom = y.hom ≫ v) (h₂ : v ≫ w = k)
    (h₃ : r ≫ q = k ≫ t) (h₄ : y.hom ≫ r = z.hom) :
    u ≫ x.hom ≫ w ≫ t = z.hom ≫ q := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc v, h₂, ← h₃,
    ← Category.assoc, h₄]

/-- On a proper ambient, extending by zero is the relative projection
after the canonical support comparison. -/
@[reassoc] theorem openPush_forget (i : ℤ) :
    openPush s i P.j ≫ forgetSupport s i P.ambient =
      (P.supportIso s i).hom ≫ MHSCat.ofHom (relativeProjection s i P.inclusion) := by
  let B := Classical.arbitrary (Compactification P.ambient)
  let v := Triple.first s (inner B P.inclusion) (outer B P.inclusion)
    B.inclusion (triangle B P.inclusion) i
  let k := MHSCat.ofHom (relativeProjection s i (outer B P.inclusion))
  have h : v ≫ MHSCat.ofHom (relativeProjection s i B.inclusion) = k := by
    have e : v ≫ MHSCat.ofHom (relativeProjection s i B.inclusion) =
        k ≫ MHSCat.ofHom (singularPull s i (𝟙 B.ambient)) :=
      relativeProjection_natural s i B.inclusion (outer B P.inclusion)
        (𝟙 B.ambient) (inner B P.inclusion) ((triangle B P.inclusion).trans (Category.comp_id _).symm)
    rw [e, singularPull_id]
    exact Category.comp_id k
  rw [← forgetSupport_model s i B]
  exact projection_aux (openPush s i P.j) (compactSupportIso s i P.ambient B)
    (openIso s B P.inclusion P.j P.complement i) (P.supportIso s i)
    (P.enlargePull s B i) v
    (MHSCat.ofHom (relativeProjection s i B.inclusion)) k
    (MHSCat.ofHom (singularPull s i B.j)) (MHSCat.ofHom (relativeProjection s i P.inclusion))
    (openPush_openIso s B P.inclusion P.j P.complement i) h
    (relativeProjection_natural s i P.inclusion (outer B P.inclusion)
      B.j (closedIn B P.inclusion) (closedIn_outer B P.inclusion))
    (P.openIso_enlarge s B i)

omit [Geo.Mixed] in
private theorem delta_aux {A B C D E F G : MHSCat.{0}}
    (δ : A ⟶ B) (x : A ≅ C) (y : B ≅ D) (z : B ≅ E) (r : D ⟶ E)
    (p : C ⟶ F) (v : F ⟶ D) (w : G ⟶ E) (t : F ⟶ G) (q : A ⟶ G)
    (h₁ : δ ≫ y.hom = x.hom ≫ p ≫ v)
    (h₂ : v ≫ r = t ≫ w) (h₃ : x.hom ≫ p ≫ t = q) (h₄ : y.hom ≫ r = z.hom) :
    δ ≫ z.hom = q ≫ w := by
  rw [← h₄, ← Category.assoc, h₁, Category.assoc, Category.assoc, h₂, ← h₃,
    Category.assoc, Category.assoc]

variable [Nonempty (Compactification P.boundary)]

/-- The sign of the localization coboundary agrees with the sign in the
long exact sequence of this very pair. -/
@[reassoc] theorem localizationDelta_supportIso {i j : ℤ} (e : i + 1 = j) :
    localizationDelta s P.j P.inclusion P.complement e ≫ (P.supportIso s j).hom =
      forgetSupport s i P.boundary ≫ MHSCat.ofHom (relativeDelta s i P.inclusion e) := by
  let B := Classical.arbitrary (Compactification P.ambient)
  exact delta_aux (localizationDelta s P.j P.inclusion P.complement e)
    (closedIso s B P.inclusion i) (openIso s B P.inclusion P.j P.complement j)
    (P.supportIso s j) (P.enlargePull s B j)
    (MHSCat.ofHom (relativeProjection s i (inner B P.inclusion)))
    (MHSCat.ofHom (relativeDelta s i (outer B P.inclusion) e))
    (MHSCat.ofHom (relativeDelta s i P.inclusion e))
    (MHSCat.ofHom (singularPull s i (closedIn B P.inclusion)))
    (forgetSupport s i P.boundary)
    (connecting_openIso s B P.inclusion P.j P.complement e)
    (relativeDelta_natural s i P.inclusion (outer B P.inclusion)
      B.j (closedIn B P.inclusion) (closedIn_outer B P.inclusion) e)
    (closedIso_forget s B P.inclusion i)
    (P.openIso_enlarge s B j)

omit [Nonempty (Compactification P.ambient)] [Nonempty (Compactification P.boundary)] in
/-- Forgetting supports on any proper pair projects, then restricts to
the prescribed open part. -/
@[reassoc] theorem supportIso_forget (i : ℤ) :
    (P.supportIso s i).hom ≫ MHSCat.ofHom (relativeProjection s i P.inclusion) ≫
      MHSCat.ofHom (singularPull s i P.j) = forgetSupport s i U := by
  have h : MHSCat.ofHom (singularPull s i P.j) =
      MHSCat.ofHom (singularPull s i P.embedding) ≫ MHSCat.ofHom (singularPull s i P.dense.j) :=
    (congrArg (fun f : U ⟶ P.ambient => MHSCat.ofHom (singularPull s i f))
      P.dense_embedding.symm).trans (singularPull_comp s i P.dense.j P.embedding)
  rw [← forgetSupport_model s i P.dense]
  exact closed_aux (compactSupportIso s i U P.dense) (P.denseIso s i)
    (MHSCat.ofHom (relativeProjection s i P.inclusion))
    (MHSCat.ofHom (relativeProjection s i P.dense.inclusion))
    (MHSCat.ofHom (singularPull s i P.embedding))
    (MHSCat.ofHom (singularPull s i P.dense.j))
    (MHSCat.ofHom (singularPull s i P.j))
    (relativeProjection_natural s i P.dense.inclusion P.inclusion P.embedding
      P.denseMap.left P.denseMap.w) h

omit [Nonempty (Compactification P.boundary)] in
theorem openPush_restrict (i : ℤ) :
    openPush s i P.j ≫ forgetSupport s i P.ambient ≫ MHSCat.ofHom (singularPull s i P.j) =
      forgetSupport s i U := by
  rw [P.openPush_forget_assoc s i]
  exact (Category.assoc (P.supportIso s i).hom (MHSCat.ofHom (relativeProjection s i P.inclusion))
    (MHSCat.ofHom (singularPull s i P.j))).trans (P.supportIso_forget s i)

end ProperPair

namespace Betti

variable [Nonempty (Compactification U)] [Nonempty (Compactification X)]

open scoped ProperPair

/-- Extension by zero to any open ambient followed by restriction to
the original open recovers forgetting supports. -/
@[reassoc] theorem openPush_restrict (i : ℤ) (u : U ⟶ X) [IsOpenImmersion u.hom] :
    openPush s i u ≫ forgetSupport s i X ≫ MHSCat.ofHom (singularPull s i u) =
      forgetSupport s i U := by
  let A := Classical.arbitrary (Compactification X)
  let : Nonempty (Compactification A.ambient) := ⟨identity A.ambient⟩
  have h : openPush s i A.j ≫ forgetSupport s i A.ambient ≫
      MHSCat.ofHom (singularPull s i A.j) = forgetSupport s i X :=
    (ProperPair.fromOpen A.j).openPush_restrict s i
  have k : openPush s i (u ≫ A.j) ≫ forgetSupport s i A.ambient ≫
      MHSCat.ofHom (singularPull s i (u ≫ A.j)) = forgetSupport s i U :=
    (ProperPair.fromOpen (u ≫ A.j)).openPush_restrict s i
  have w : MHSCat.ofHom (singularPull s i (u ≫ A.j)) =
      MHSCat.ofHom (singularPull s i A.j) ≫ MHSCat.ofHom (singularPull s i u) :=
    singularPull_comp s i u A.j
  rw [← h, Category.assoc, Category.assoc]
  rw [w, openPush_comp, Category.assoc] at k
  exact k

end Betti

namespace Compactification

variable [Nonempty (Compactification U)] (A : Compactification U)
    [Nonempty (Compactification A.ambient)]

@[reassoc] theorem openPush_forget (i : ℤ) :
    openPush s i A.j ≫ forgetSupport s i A.ambient =
      (compactSupportIso s i U A).hom ≫ MHSCat.ofHom (relativeProjection s i A.inclusion) := by
  let : Nonempty (Compactification A.pair.ambient) := ⟨identity A.pair.ambient⟩
  have h := A.pair.openPush_forget s i
  rw [ProperPair.supportIso_pair] at h
  exact h

@[reassoc] theorem localizationDelta_compactSupportIso [Nonempty (Compactification A.boundary)]
    {i j : ℤ} (e : i + 1 = j) :
    localizationDelta s A.j A.inclusion A.range_inclusion e ≫ (compactSupportIso s j U A).hom =
      forgetSupport s i A.boundary ≫ MHSCat.ofHom (relativeDelta s i A.inclusion e) := by
  let : Nonempty (Compactification A.pair.ambient) := ⟨identity A.pair.ambient⟩
  let : Nonempty (Compactification A.pair.boundary) := ⟨identity A.boundary⟩
  have h := A.pair.localizationDelta_supportIso s e
  rw [ProperPair.supportIso_pair] at h
  exact h

end Compactification

end StackMHS
