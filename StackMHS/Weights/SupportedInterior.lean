module

public import StackMHS.Weights.SupportedKernel
public import StackMHS.Weights.ProjectiveRestriction

/-!
# Interior cohomology as a subquotient of a compactification

For a proper pair (X,D) presenting U, write K for the kernel of
restriction from X to D in degree i, and L for the kernel of restriction
to U. The image of forgetting supports is K/(K ∩ L), with its induced
mixed Hodge structure. For a good compactification the map on grᵂᵢ is
the composite of the inclusion of K and the projection modulo L.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

universe u

namespace StackMHS.MHSCat

variable {A B C : MHSCat.{u}}

/-- Compute the grade of a composite from a lift of the first arrow out
of the grade and a lift of the second arrow into the weight level. -/
theorem grWeight_map_factor (n : ℤ) (p : A ⟶ B) (q : B ⟶ C)
    (l : (grWeight n).obj A ⟶ B) (r : B ⟶ (weight n).obj C)
    (hl : (grWeightπ n).app A ≫ l = (weightι n).app A ≫ p)
    (hr : r ≫ (weightι n).app C = q) :
    (grWeight n).map (p ≫ q) = l ≫ r ≫ (grWeightπ n).app C := by
  have e : (weight n).map (p ≫ q) = ((weightι n).app A ≫ p) ≫ r := by
    apply (cancel_mono ((weightι n).app C)).mp
    rw [(weightι n).naturality, Functor.id_map, Category.assoc, hr, Category.assoc]
  apply (cancel_epi ((grWeightπ n).app A)).mp
  rw [← (grWeightπ n).naturality, e, ← hl]
  simp only [Category.assoc]

/-- The coimage of f identifies with any other image having the same
underlying subspace. -/
def coimageRangeIso (f : A ⟶ C) (g : B ⟶ C)
    (h : LinearMap.range (hom f).toLinearMap = LinearMap.range (hom g).toLinearMap) :
    of (hom f).coimage ≅ of (hom g).image := by
  let d := ((hom f).liftSub (hom g).isSub_range h.le).descQuotient (hom f).isSub_ker (by
    intro x hx
    exact Subtype.ext (show (hom f).toLinearMap x = 0 from hx))
  have : IsIso (ofHom d) := by
    refine (isIso_iff_bijective _).mpr ⟨?_,?_⟩
    · intro x y eq
      obtain ⟨x,rfl⟩ := (LinearMap.ker (hom f).toLinearMap).mkQ_surjective x
      obtain ⟨y,rfl⟩ := (LinearMap.ker (hom f).toLinearMap).mkQ_surjective y
      apply (hom f).coimageToImage_bijective.injective
      exact Subtype.ext (congrArg (fun z : LinearMap.range (hom g).toLinearMap => z.val) eq)
    · intro y
      obtain ⟨x,hx⟩ := h.ge y.property
      exact ⟨(LinearMap.ker (hom f).toLinearMap).mkQ x, Subtype.ext hx⟩
  exact @asIso _ _ _ _ (ofHom d) this

@[reassoc]
theorem coimageRangeIso_ι (f : A ⟶ C) (g : B ⟶ C)
    (h : LinearMap.range (hom f).toLinearMap = LinearMap.range (hom g).toLinearMap) :
    ofHom (hom f).isSub_ker.projection ≫ (coimageRangeIso f g h).hom ≫
      ofHom (hom g).isSub_range.inclusion = f :=
  hom_ext (LinearMap.ext fun _ => rfl)

variable {A' B' : MHSCat.{u}} {f : A ⟶ B} {g : A' ⟶ B'}

/-- Map on actual images induced by a commutative square. -/
def rangeMap (v : A ⟶ A') (w : B ⟶ B') (e : v ≫ g = f ≫ w) :
    of (hom f).image ⟶ of (hom g).image :=
  ofHom (((hom w).comp (hom f).isSub_range.inclusion).liftSub (hom g).isSub_range (by
    rintro _ ⟨⟨x,a,rfl⟩,rfl⟩
    exact ⟨(hom v).toLinearMap a, congrArg (fun k : A ⟶ B' => (hom k).toLinearMap a) e⟩))

@[reassoc]
theorem rangeMap_ι (v : A ⟶ A') (w : B ⟶ B') (e : v ≫ g = f ≫ w) :
    rangeMap v w e ≫ ofHom (hom g).isSub_range.inclusion =
      ofHom (hom f).isSub_range.inclusion ≫ w :=
  hom_ext (LinearMap.ext fun _ => rfl)

end StackMHS.MHSCat

namespace StackMHS.Betti

open MHSCat
open scoped Compactification.Extension

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {U V : SchFT K}
    [Nonempty (Compactification U)] [Nonempty (Compactification V)] (A : ProperPair U)

/-- Computing the map that forgets support on a proper pair, without
any density or reducedness condition. -/
theorem forgetSupport_pair :
    (A.supportIso s i).hom ≫ ofHom (relativeProjection s i A.inclusion) ≫
        ofHom (schemePull s i A.j) = forgetSupport s i U := by
  have e : (relativeFunctor s i).map A.denseMap.op ≫
        ofHom (relativeProjection s i A.dense.inclusion) =
      ofHom (relativeProjection s i A.inclusion) ≫ ofHom (schemePull s i A.embedding) :=
    relativeProjection_natural s i _ _ A.embedding A.denseMap.left A.denseMap.w
  have d : ofHom (schemePull s i A.embedding) ≫ ofHom (schemePull s i A.dense.j) =
      ofHom (schemePull s i A.j) :=
    (singularPull_comp s i A.dense.j A.embedding).symm.trans
      (congrArg (singularPull s i) A.dense_embedding)
  have k := (Category.assoc ((relativeFunctor s i).map A.denseMap.op)
    (ofHom (relativeProjection s i A.dense.inclusion)) (ofHom (schemePull s i A.dense.j))).symm.trans
    ((congrArg (· ≫ ofHom (schemePull s i A.dense.j)) e).trans
      ((Category.assoc _ _ _).trans (congrArg (ofHom (relativeProjection s i A.inclusion) ≫ ·) d)))
  have m := congrArg (· ≫ A.dense.forget s i) (A.supportIso_denseMap s i)
  exact (congrArg ((A.supportIso s i).hom ≫ ·) k.symm).trans
    ((Category.assoc (A.supportIso s i).hom ((relativeFunctor s i).map A.denseMap.op)
      (A.dense.forget s i)).symm.trans (m.trans (forgetSupport_model s i A.dense)))

/-- Restriction to the open part, on the kernel of restriction to D. -/
abbrev interiorMap : MHS.Hom (schemePull s i A.inclusion).kernel (schemeMHS s i U) :=
  (schemePull s i A.j).comp (schemePull s i A.inclusion).isSub_ker.inclusion

omit [Nonempty (Compactification U)] in
theorem interiorMap_ker :
    LinearMap.ker (interiorMap s i A).toLinearMap =
      (LinearMap.ker (schemePull s i A.j).toLinearMap).comap
        (LinearMap.ker (schemePull s i A.inclusion).toLinearMap).subtype :=
  LinearMap.ker_comp _ _

theorem interiorMap_range :
    LinearMap.range (interiorMap s i A).toLinearMap =
      LinearMap.range (hom (forgetSupport s i U)).toLinearMap := by
  rw [← forgetSupport_pair s i A]
  have eq := (relative_exact s i A.inclusion rfl).1.linearMap_ker_eq
  have surj := ((isIso_iff_bijective (A.supportIso s i).hom).mp inferInstance).surjective
  change LinearMap.range ((schemePull s i A.j).toLinearMap.comp
    (LinearMap.ker (schemePull s i A.inclusion).toLinearMap).subtype) =
    LinearMap.range (((schemePull s i A.j).toLinearMap.comp
      (relativeProjection s i A.inclusion).toLinearMap).comp (hom (A.supportIso s i).hom).toLinearMap)
  erw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr surj, Submodule.map_top, LinearMap.range_comp]
  exact congrArg (Submodule.map (schemePull s i A.j).toLinearMap) eq

/-- The subquotient description of the image, for every proper pair. -/
def interiorIso : of (interiorMap s i A).coimage ≅ of (hom (forgetSupport s i U)).image :=
  coimageRangeIso (ofHom (interiorMap s i A)) (forgetSupport s i U) (interiorMap_range s i A)

@[reassoc]
theorem interiorIso_ι :
    ofHom (interiorMap s i A).isSub_ker.projection ≫ (interiorIso s i A).hom ≫
        ofHom (hom (forgetSupport s i U)).isSub_range.inclusion =
      ofHom (interiorMap s i A) :=
  hom_ext (LinearMap.ext fun _ => rfl)

/-- The model-independent image of the support-forgetting map. For quasi-projective
U its underlying structure is `interior`. -/
abbrev interiorObj (U : SchFT K) [Nonempty (Compactification U)] : MHSCat :=
  of (hom (forgetSupport s i U)).image

/-- Pullback on the image for a proper morphism. -/
def interiorPull (f : U ⟶ V) [IsProper f.hom] : interiorObj s i V ⟶ interiorObj s i U :=
  rangeMap (properPull s i f) (ofHom (schemePull s i f)) (forgetSupport_natural s i f)

@[reassoc]
theorem interiorPull_ι (f : U ⟶ V) [IsProper f.hom] :
    interiorPull s i f ≫ ofHom (hom (forgetSupport s i U)).isSub_range.inclusion =
      ofHom (hom (forgetSupport s i V)).isSub_range.inclusion ≫ ofHom (schemePull s i f) :=
  rangeMap_ι _ _ (forgetSupport_natural s i f)

@[simp] theorem interiorPull_id :
    interiorPull s i (𝟙 U) = 𝟙 (interiorObj s i U) := by
  apply hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact congrArg (fun k : MHS.Hom (schemeMHS s i U) (schemeMHS s i U) => k.toLinearMap x.val)
    (singularPull_id s i U)

theorem interiorPull_comp {W : SchFT K} [Nonempty (Compactification W)]
    (f : U ⟶ V) (g : V ⟶ W) [IsProper f.hom] [IsProper g.hom] :
    interiorPull s i (f ≫ g) = interiorPull s i g ≫ interiorPull s i f := by
  apply hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact congrArg (fun k : MHS.Hom (schemeMHS s i W) (schemeMHS s i U) => k.toLinearMap x.val)
    (singularPull_comp s i f g)

/-- With smooth quasi-projective U, even a singular model presents a pure subquotient. -/
theorem interiorMap_coimage_pure [Smooth U.π] [IsQuasiProjective U.π] :
    (interiorMap s i A).coimage.IsPure i :=
  isPure_of_iso (interiorIso s i A).symm (interior_pure s i U)

section GoodPair

variable (B : SNC K) {D : SchFT K} (z : D ⟶ B.bar) [IsClosedImmersion z.hom]
    (h : Set.range z.hom = (Set.range B.j.hom)ᶜ)

/-- A good pair and any closed subscheme structure on its complement. -/
abbrev sncProperPair : ProperPair B.U where
  ambient := B.bar
  j := B.j
  boundary := D
  inclusion := z
  complement := h

variable [Nonempty (Compactification B.U)]

/-- Forgetting supports on weight i is precisely K ↪ Hⁱ(X) ↠ Hⁱ(X)/L. -/
theorem snc_grWeight_forgetSupport :
    (grWeight i).map (forgetSupport s i B.U) =
      compactSupportTopι s i (sncProperPair B z h) ≫ sncGrWeightProjection s i B := by
  have : IsProper D.π := by rw [← z.over]; infer_instance
  have e := grWeight_map_factor i (ofHom (relativeProjection s i z))
    (ofHom (schemePull s i B.j)) (relativeTopι s i z) (sncWeightProjection s i B)
    (relativeTopι_projection s i z) (sncWeightProjection_ι s i B)
  rw [← sncGrWeightProjection_eq] at e
  rw [← forgetSupport_pair s i (sncProperPair B z h), Functor.map_comp]
  exact (congrArg ((grWeight i).map ((sncProperPair B z h).supportIso s i).hom ≫ ·) e).trans
    (Category.assoc _ _ _).symm

end GoodPair

end StackMHS.Betti
