module

public import StackMHS.Geometry.OrbitTestCech

/-!
# Smooth projective scheme tests for compact étale groupoids

Starting with a smooth quasi-projective étale groupoid with proper joint
endpoints and compact analytic orbit space, we obtain a smooth projective
scheme of the same dimension, an étale cover, and an actual homomorphism
of its Čech groupoid to the original presentation. The resulting map
on objects is étale with dense image above a dense open of the model.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids

namespace StackMHS.Descent.Groupoid

local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {G : GroupoidScheme (Sp ℂ)} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

namespace OrbitTest

theorem Listing.transition_identity (E : Listing G) (i : E.index) :
    E.transition i i = E.point i ≫ identity G :=
  SFT.Hom.ext (congrArg (fun h : E.obj i ⟶ E.obj i => h.arrow.left) (E.edgeTo_self i))

theorem Listing.transition_comp (E : Listing G) (i j k : E.index) :
    comp (E.transition j k) (E.transition i j)
      (by rw [E.transition_source, E.transition_target]) = E.transition i k :=
  SFT.Hom.ext (congrArg (fun h : E.obj i ⟶ E.obj k => h.arrow.left) (E.edgeTo_comp i j k))

namespace Model

open CechMap

variable {E : Listing G} (M : Model E)

private theorem prod_etale {Y : Scheme.{0}} (A B : SFT Y) [Etale A.π] [Etale B.π] :
    Etale (A.prod B).π :=
  inferInstanceAs (Etale (pullback.fst A.π B.π ≫ A.π))

attribute [local instance] prod_etale

@[reassoc (attr := simp)]
theorem post_proj {A B : SFT M.Y.X} (g : A ⟶ B) :
    g.post M.Y.π ≫ M.proj B = M.proj A := SFT.Hom.ext g.over

variable [IsProper (endpoints G).hom]

theorem on_parts (i j : E.index) :
    ∃ c : M.push ((M.part i).prod (M.part j)) ⟶ arrows G,
      c ≫ M.Q.j = M.proj _ ≫ M.r i j ∧
      c ≫ source G = (SFT.fst _ _).post M.Y.π ≫ M.coord i ∧
      c ≫ target G = (SFT.snd _ _).post M.Y.π ≫ M.coord j := by
  apply M.extend_transition _ i j
  · rw [Category.assoc, M.coord_fac, M.post_proj_assoc]
  · rw [Category.assoc, M.coord_fac, M.post_proj_assoc]

/-- Arrows of the test on the relative product of the covering scheme. -/
def rel : M.push (M.V.prod M.V) ⟶ arrows G :=
  assemblePair M.part (SFT.postFunctor M.Y.π) fun i j => (M.on_parts i j).choose

@[reassoc]
theorem pairIn_rel (i j : E.index) :
    (pairIn M.part i j).post M.Y.π ≫ M.rel = (M.on_parts i j).choose :=
  assemblePair_fac M.part (SFT.postFunctor M.Y.π) (fun i j => (M.on_parts i j).choose) i j

theorem rel_src : M.rel ≫ source G = (SFT.fst M.V M.V).post M.Y.π ≫ M.q := by
  apply pair_ext M.part (SFT.postFunctor M.Y.π)
  intro i j
  change (pairIn M.part i j).post M.Y.π ≫ _ = (pairIn M.part i j).post M.Y.π ≫ _
  rw [← Category.assoc, M.pairIn_rel, (M.on_parts i j).choose_spec.2.1,
    ← Category.assoc _ _ M.q, ← SFT.post_comp, SFT.prodMap_fst, SFT.post_comp,
    Category.assoc, M.inc_q]

theorem rel_tgt : M.rel ≫ target G = (SFT.snd M.V M.V).post M.Y.π ≫ M.q := by
  apply pair_ext M.part (SFT.postFunctor M.Y.π)
  intro i j
  change (pairIn M.part i j).post M.Y.π ≫ _ = (pairIn M.part i j).post M.Y.π ≫ _
  rw [← Category.assoc, M.pairIn_rel, (M.on_parts i j).choose_spec.2.2,
    ← Category.assoc _ _ M.q, ← SFT.post_comp, SFT.prodMap_snd, SFT.post_comp,
    Category.assoc, M.inc_q]

private theorem rel_on {Z : SFT M.Y.X} (u : Z ⟶ M.V.prod M.V)
    (i j : E.index) (a : Z ⟶ M.part i) (b : Z ⟶ M.part j)
    (ha : u ≫ SFT.fst _ _ = a ≫ M.inc i) (hb : u ≫ SFT.snd _ _ = b ≫ M.inc j) :
    M.importOpen Z ≫ u.post M.Y.π ≫ M.rel = M.localMap Z ≫ E.transition i j := by
  apply M.on_transition _ i j
  have e : u = SFT.pair a b ≫ pairIn M.part i j := by
    apply SFT.prod_ext
    · rw [ha, Category.assoc, SFT.prodMap_fst, SFT.pair_fst_assoc]
    · rw [hb, Category.assoc, SFT.prodMap_snd, SFT.pair_snd_assoc]
  rw [e, SFT.post_comp, Category.assoc _ _ M.rel, M.pairIn_rel, Category.assoc,
    (M.on_parts i j).choose_spec.1, M.post_proj_assoc]

theorem rel_identity : (CechMap.diag M.V).post M.Y.π ≫ M.rel = M.q ≫ identity G := by
  apply sum_ext M.part (SFT.postFunctor M.Y.π)
  intro i
  change (M.inc i).post M.Y.π ≫ _ = (M.inc i).post M.Y.π ≫ _
  rw [← Category.assoc, ← SFT.post_comp, ← Category.assoc _ M.q, M.inc_q]
  apply M.ext_dense (M.part i)
  have he := M.rel_on (M.inc i ≫ CechMap.diag M.V) i i (𝟙 _) (𝟙 _)
    (by simp [CechMap.diag]) (by simp [CechMap.diag])
  rw [he, E.transition_identity, ← Category.assoc _ (M.coord i),
    M.on_point _ i _ (M.coord_fac i), Category.assoc]

theorem rel_mid : ((yz M.V).post M.Y.π ≫ M.rel) ≫ source G =
    ((xy M.V).post M.Y.π ≫ M.rel) ≫ target G := by
  rw [Category.assoc, M.rel_src, Category.assoc _ M.rel, M.rel_tgt,
    ← Category.assoc, ← Category.assoc _ _ M.q, ← SFT.post_comp, ← SFT.post_comp,
    xy, SFT.pair_snd]
  rfl

set_option maxHeartbeats 500000 in
theorem rel_comp :
    comp ((yz M.V).post M.Y.π ≫ M.rel) ((xy M.V).post M.Y.π ≫ M.rel) M.rel_mid =
      (xz M.V).post M.Y.π ≫ M.rel := by
  apply triple_ext M.part (SFT.postFunctor M.Y.π)
  intro i j k
  let Z := (M.part i).prod ((M.part j).prod (M.part k))
  let a : Z ⟶ M.part i := SFT.fst _ _
  let b : Z ⟶ M.part j := SFT.snd _ _ ≫ SFT.fst _ _
  let c : Z ⟶ M.part k := SFT.snd _ _ ≫ SFT.snd _ _
  let u := tripleIn M.part i j k
  have e₁ := M.rel_on (u ≫ xy M.V) i j a b
    (by simp [u, tripleIn, xy, a, inc]) (by simp [u, tripleIn, pairIn, xy, b, inc])
  have e₂ := M.rel_on (u ≫ yz M.V) j k b c
    (by simp [u, tripleIn, pairIn, yz, b, inc]) (by simp [u, tripleIn, pairIn, yz, c, inc])
  have e₃ := M.rel_on (u ≫ xz M.V) i k a c
    (by simp [u, tripleIn, xz, a, inc]) (by simp [u, tripleIn, pairIn, xz, c, inc])
  simp only [SFT.post_comp, Category.assoc] at e₁ e₂ e₃
  change u.post M.Y.π ≫ _ = u.post M.Y.π ≫ _
  apply M.ext_dense Z
  rw [pre_comp, pre_comp, e₃, ← E.transition_comp i j k, pre_comp]
  exact comp_congr e₂ e₁

/-- Actual homomorphism from the Čech presentation of the smooth projective test. -/
def hom : GroupoidScheme.Hom (cechGroupoid (overMap M.p)) G :=
  CechMap.hom M.Y M.V M.q M.rel M.rel_src M.rel_tgt M.rel_identity M.rel_mid M.rel_comp

end Model

end OrbitTest

/-- A smooth projective scheme testing a dense étale locus in a compact
proper étale groupoid. The covering scheme need not be proper. -/
theorem exists_orbitTest (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Etale (source G).hom] [IsProper (endpoints G).hom] [CompactSpace (Orbit G s₀)]
    [IsQuasiProjective (objects G).π] [IsQuasiProjective (arrows G).π]
    [Smooth (objects G).π] {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d) :
    ∃ (Y V : SchFT ℂ) (p : V ⟶ Y) (T : Y.X.Opens)
      (H : GroupoidScheme.Hom (cechGroupoid (OrbitTest.overMap p)) G),
      IsProjective Y.π ∧ Smooth Y.π ∧ (∀ y, Y.π.rdim y = d) ∧ Etale p.hom ∧
      Surjective p.hom ∧ Dense (T : Set Y.X) ∧ Etale ((p.hom ⁻¹ᵁ T).ι ≫ H.mapObjects.left) ∧
      Dense (H.mapObjects.left '' (p.hom ⁻¹' (T : Set Y.X))) := by
  obtain ⟨E⟩ := OrbitTest.exists_listing G
  obtain ⟨M⟩ := OrbitTest.exists_model E
  exact ⟨M.Y, M.push M.V, M.p, M.good, M.hom, M.projective, M.smooth, M.rdim hd,
    inferInstance, inferInstance, M.dense_good, M.etale_good, M.dense_image⟩

end StackMHS.Descent.Groupoid
