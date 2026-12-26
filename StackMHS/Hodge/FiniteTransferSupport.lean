module

public import StackMHS.Hodge.FiniteTransferRelative
public import StackMHS.Hodge.LocalizationProper

/-!
# Transfer with compact supports for a proper étale extension of pairs

Take a proper pair for the target and pull it back to a proper étale
cover of the ambient scheme. The transfer of the resulting pair gives
a map on compactly supported cohomology. It intertwines forgetting supports
and, for surjective ambient covers, splits proper pullback.

The proper étale extension is part of the input. This construction alone
does not provide such an extension across a ramified boundary, or prove
independence from an arbitrary change of extension.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace StackMHS.ProperPair

section Geometry

variable {S : Scheme.{0}} {E X D V : SFT S}

/-- Underlying range of the pullback of a subscheme. -/
theorem range_first (p : E ⟶ X) (u : D ⟶ X) :
    Set.range (pullback.fst p u).hom = p.hom ⁻¹' Set.range u.hom := by
  have h := SFT.pullback_hom p u
  rw [← Scheme.Pullback.range_fst, ← h.isoPullback_hom_fst, Scheme.Hom.comp_base,
    TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr h.isoPullback.hom.surjective,
    Set.image_univ]

variable (N : ProperPair V) (p : E ⟶ N.ambient) [IsProper p.hom]

/-- The proper pair obtained by pulling back both the open and its
closed complement. The boundary retains its scheme structure. -/
abbrev pullPair : ProperPair (pullback p N.j) where
  ambient := E
  proper := by rw [← p.over]; infer_instance
  j := pullback.fst p N.j
  isOpen := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (SFT.pullback_hom p N.j).flip inferInstance
  boundary := pullback p N.inclusion
  inclusion := pullback.fst p N.inclusion
  isClosed := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (SFT.pullback_hom p N.inclusion).flip inferInstance
  complement := by rw [range_first, range_first, N.complement]; rfl

end Geometry

open Betti Betti.FiniteTransfer

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    {U V : SchFT K} {M : ProperPair U} {N : ProperPair V}
    {p : M.ambient ⟶ N.ambient} {q : M.boundary ⟶ N.boundary}
    [IsProper p.hom] [Etale p.hom] (sq : IsPullback M.inclusion q p N.inclusion)

/-- Transfer on proper-pair models. -/
abbrev pairTransfer : M.cohomology s i ⟶ N.cohomology s i :=
  relativeMorphism s sq i

/-- The underlying square gives the pullback between the same models. -/
abbrev arrowOfSquare : M.arrow ⟶ N.arrow := Arrow.homMk q p sq.w.symm

@[reassoc] theorem pull_transfer [Surjective p.hom] :
    (relativeFunctor s i).map (arrowOfSquare sq).op ≫ pairTransfer s i sq = 𝟙 _ :=
  relativeMorphism_pull s sq i

@[reassoc] theorem pairTransfer_projection :
    pairTransfer s i sq ≫ MHSCat.ofHom (relativeProjection s i N.inclusion) =
      MHSCat.ofHom (relativeProjection s i M.inclusion) ≫ MHSCat.ofHom (morphism s p i) :=
  relativeMorphism_projection s sq i

variable [Nonempty (Compactification U)] [Nonempty (Compactification V)]

/-- Transfer for a fixed proper étale extension of proper pairs. -/
def supportTransfer : compactSupport s i U ⟶ compactSupport s i V :=
  (M.supportIso s i).hom ≫ pairTransfer s i sq ≫ (N.supportIso s i).inv

@[reassoc] theorem supportTransfer_model :
    supportTransfer s i sq ≫ (N.supportIso s i).hom =
      (M.supportIso s i).hom ≫ pairTransfer s i sq := by
  rw [supportTransfer, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {g : U ⟶ V} [IsProper g.hom]

/-- A proper étale surjection of the ambient schemes gives a split injection
on compactly supported cohomology of the opens. -/
@[reassoc] theorem properPull_transfer [Surjective p.hom]
    (e : M.j ≫ p = g ≫ N.j) :
    properPull s i g ≫ supportTransfer s i sq = 𝟙 _ := by
  have h : properPull s i g ≫ (M.supportIso s i).hom =
      (N.supportIso s i).hom ≫ (relativeFunctor s i).map (arrowOfSquare sq).op :=
    supportIso_natural s i g (arrowOfSquare sq) e
  rw [supportTransfer, ← Category.assoc, h, Category.assoc, pull_transfer_assoc,
    Iso.hom_inv_id]

private theorem paste {A B C D E F G : MHSCat.{0}}
    (f : A ⟶ B) (a : B ⟶ C) (b : D ⟶ E) (c : F ⟶ G)
    (u : B ⟶ D) (v : C ⟶ E) (w : D ⟶ F) (z : E ⟶ G)
    (h : a ≫ v = u ≫ b) (k : b ≫ z = w ≫ c) :
    f ≫ a ≫ v ≫ z = (f ≫ u ≫ w) ≫ c := by
  rw [← Category.assoc a, h, Category.assoc u, k, Category.assoc, Category.assoc]

/-- Compatibility with the absolute transfer after forgetting support. -/
@[reassoc] theorem supportTransfer_forget [Etale g.hom] (ho : IsPullback M.j g p N.j) :
    supportTransfer s i sq ≫ forgetSupport s i V =
      forgetSupport s i U ≫ MHSCat.ofHom (morphism s g i) := by
  have h : MHSCat.ofHom (morphism s p i) ≫ MHSCat.ofHom (singularPull s i N.j) =
      MHSCat.ofHom (singularPull s i M.j) ≫ MHSCat.ofHom (morphism s g i) :=
    (morphism_baseChange s p i ho).symm
  rw [← N.supportIso_forget s i, ← M.supportIso_forget s i, supportTransfer_model_assoc]
  exact paste (M.supportIso s i).hom _ _ _ _ _ _ _ (pairTransfer_projection s i sq) h

private theorem projection_square {A B C D E F G H : MHSCat.{0}}
    (t : A ⟶ B) (a : A ⟶ C) (b : B ⟶ D) (k : C ⟶ D)
    (u : C ⟶ E) (v : D ⟶ F) (f : E ⟶ F)
    (x : A ⟶ G) (p : G ⟶ E) (y : B ⟶ H) (q : H ⟶ F)
    (ht : t ≫ b = a ≫ k) (hk : k ≫ v = u ≫ f)
    (hx : x ≫ p = a ≫ u) (hy : y ≫ q = b ≫ v) :
    t ≫ y ≫ q = x ≫ p ≫ f := by
  rw [hy, ← Category.assoc t, ht, Category.assoc, hk, ← Category.assoc x, hx, Category.assoc]

private theorem boundary_square {A B C D E F G : MHSCat.{0}}
    (d : A ⟶ B) (t : B ⟶ C) (a : B ⟶ D) (b : C ⟶ E)
    (f : A ⟶ F) (k : F ⟶ G) (v : G ⟶ E) (w : F ⟶ D) (r : D ⟶ E)
    (ht : t ≫ b = a ≫ r) (hd : d ≫ a = f ≫ w) (hw : w ≫ r = k ≫ v) :
    d ≫ t ≫ b = f ≫ k ≫ v := by
  rw [ht, ← Category.assoc d, hd, Category.assoc, hw]

section Localization

variable [Nonempty (Compactification M.ambient)] [Nonempty (Compactification N.ambient)]

/-- Under the proper identifications on ambient cohomology, extension by
zero commutes with transfer. -/
theorem supportTransfer_openPush :
    supportTransfer s i sq ≫ openPush s i N.j ≫ forgetSupport s i N.ambient =
      openPush s i M.j ≫ forgetSupport s i M.ambient ≫ MHSCat.ofHom (morphism s p i) := by
  exact projection_square _ _ _ _ _ _ _ _ _ _ _
    (supportTransfer_model s i sq) (pairTransfer_projection s i sq)
    (M.openPush_forget s i) (N.openPush_forget s i)

variable [IsProper q.hom] [Etale q.hom]
    [Nonempty (Compactification M.boundary)]

omit [Nonempty (Compactification N.ambient)] in
/-- The localization coboundary commutes with these transfers, using the
ordinary transfer on the proper boundary. -/
theorem supportTransfer_localization {j : ℤ} (h : i+1=j) :
    localizationDelta s M.j M.inclusion M.complement h ≫
        supportTransfer s j sq ≫ (N.supportIso s j).hom =
      forgetSupport s i M.boundary ≫ MHSCat.ofHom (morphism s q i) ≫
        MHSCat.ofHom (relativeDelta s i N.inclusion h) := by
  exact boundary_square _ _ _ _ _ _ _ _ _
    (supportTransfer_model s j sq) (M.localizationDelta_supportIso s h)
    (relativeMorphism_delta s sq i h)

end Localization

section BaseChange

variable {U' V' : SchFT K} [Nonempty (Compactification U')] [Nonempty (Compactification V')]
    {M' : ProperPair U'} {N' : ProperPair V'}
    {p' : M'.ambient ⟶ N'.ambient} {q' : M'.boundary ⟶ N'.boundary}
    [IsProper p'.hom] [Etale p'.hom] (sq' : IsPullback M'.inclusion q' p' N'.inclusion)
    (a : M'.arrow ⟶ M.arrow) (b : N'.arrow ⟶ N.arrow)
    (outer : IsPullback a.right p' p b.right) (inner : IsPullback a.left q' q b.left)

include outer inner in
/-- The chosen extension can be changed by a cartesian morphism of
proper pairs, compatibly with proper pullbacks of the open schemes. -/
theorem supportTransfer_baseChange (k : U' ⟶ U) (l : V' ⟶ V)
    [IsProper k.hom] [IsProper l.hom] (hk : M'.j ≫ a.right = k ≫ M.j)
    (hl : N'.j ≫ b.right = l ≫ N.j) :
    properPull s i k ≫ supportTransfer s i sq' =
      supportTransfer s i sq ≫ properPull s i l := by
  have h : (relativeFunctor s i).map a.op ≫ pairTransfer s i sq' =
      pairTransfer s i sq ≫ (relativeFunctor s i).map b.op :=
    relativeMorphism_baseChange s sq i sq' a.w b.w outer inner
  rw [← cancel_mono (N'.supportIso s i).hom, Category.assoc, supportTransfer_model,
    ← Category.assoc, supportIso_natural s i k a hk, Category.assoc, h, Category.assoc,
    supportIso_natural s i l b hl, supportTransfer_model_assoc]

/-- In particular the transfer is unchanged by a cartesian refinement
inducing identity maps of the opens. -/
theorem supportTransfer_refinement {M' : ProperPair U} {N' : ProperPair V}
    {p' : M'.ambient ⟶ N'.ambient} {q' : M'.boundary ⟶ N'.boundary}
    [IsProper p'.hom] [Etale p'.hom] (t : IsPullback M'.inclusion q' p' N'.inclusion)
    (f : M'.arrow ⟶ M.arrow) (r : N'.arrow ⟶ N.arrow)
    (h₁ : IsPullback f.right p' p r.right) (h₂ : IsPullback f.left q' q r.left)
    (e : M'.j ≫ f.right = M.j) (d : N'.j ≫ r.right = N.j) :
    supportTransfer s i t = supportTransfer s i sq := by
  simpa only [properPull_id, Category.id_comp, Category.comp_id] using
    supportTransfer_baseChange s i sq t f r h₁ h₂ (𝟙 U) (𝟙 V)
      (e.trans (Category.id_comp _).symm) (d.trans (Category.id_comp _).symm)

end BaseChange

end StackMHS.ProperPair
