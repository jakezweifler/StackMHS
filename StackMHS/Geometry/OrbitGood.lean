module

public import StackMHS.Geometry.ProperOrbit
public import StackMHS.Geometry.GenericEtaleImage
public import StackMHS.Geometry.DenseGroupoid
public import StackMHS.Betti.DenseAnalytic
public import StackMHS.Betti.Point.Sub
public import StackMHS.Betti.Point.Residue
public import StackMHS.Descent.Scheme

/-!
# A dense analytic locus of good orbits for scheme tests

Remove the closure of the non-étale image, then shrink inside the image
of the étale open to a dense invariant open. Analytic fibers there are
finite and nonempty, and every lift of the orbit lies in the étale open.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids Set Topology
open OAI.NumberTheory.Transcendence.Analytic
open StackMHS.Geometry StackMHS.Betti

namespace StackMHS.Descent.Groupoid

local notation "b" => Sp.pt (RingHom.id ℂ)

section Scheme

variable {V X : SchFT ℂ} (q : V ⟶ X)

/-- Quasi-finite maps have finite fibers on rational points over ℂ. -/
theorem finite_analytic_preimage [LocallyQuasiFinite q.hom] {Z : Set (X.pt b)}
    (hZ : Z.Finite) : ((q.an b) ⁻¹' Z).Finite := by
  have inj : Function.Injective (fun v : V.pt b => v.val.support) :=
    fun a c h => Subtype.ext (Scheme.pt.rational_ext V.π a.property c.property h)
  have h := q.hom.finite_preimage (hZ.image (fun x : X.pt b => x.val.support))
  refine (h.preimage inj.injOn).subset ?_
  intro a ha
  exact ⟨q.pt a,ha,Scheme.pt.support_pt _ _⟩

variable (A : V.X.Opens)

theorem isOpen_image_of_etale [Etale (A.ι ≫ q.hom)] :
    IsOpen (q.hom '' (A : Set V.X)) := by
  rw [← Scheme.Opens.range_ι A,← Set.range_comp]
  exact (A.ι ≫ q.hom).isOpenMap.isOpen_range

theorem lift_of_mem_open_image [Etale (A.ι ≫ q.hom)] (x : X.pt b)
    (hx : x.val.support ∈ q.hom '' (A : Set V.X)) :
    ∃ v : V.pt b, q.pt v = x := by
  let D : X.X.Opens := ⟨_,isOpen_image_of_etale q A⟩
  have h : A ≤ q.hom ⁻¹ᵁ D := fun _ hv => mem_image_of_mem _ hv
  let g := q.openSub A D h
  have eg : g ≫ X.openImm D = V.openImm A ≫ q := q.openSub_imm A D h
  have : Surjective g.hom := by
    constructor
    intro y
    obtain ⟨v,hv,ev⟩ := (show y.val ∈ q.hom '' (A : Set V.X) from y.property)
    refine ⟨⟨v,hv⟩,D.ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun k : V.openSub A ⟶ X => k.hom ⟨v,hv⟩) eg).trans ev
  have hx' : x ∈ range ((X.openImm D).pt) := by
    rw [(X.openImm D).mem_range_analytic_pt,SFT.openImm_hom,Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y,rfl⟩ := hx'
  obtain ⟨a,ha⟩ := SchemeDescent.an_surjective b g y
  refine ⟨(V.openImm A).pt a, ?_⟩
  exact (congrArg (fun k : V.openSub A ⟶ X => k.pt a) eg.symm).trans
    (congrArg (X.openImm D).pt ha)

theorem holIsoAt_of_mem_open [Etale (A.ι ≫ q.hom)] (v : V.pt b)
    (hv : v.val.support ∈ A) : HolIsoAt (q.an b) v := by
  have hv' : v ∈ range ((V.openImm A).pt) := by
    rw [(V.openImm A).mem_range_analytic_pt,SFT.openImm_hom,Scheme.Opens.range_ι]
    exact hv
  obtain ⟨a,rfl⟩ := hv'
  have h : HolIsoAt ((V.openImm A).an b) a :=
    (V.openImm A).hom.holIsoAt_an (V.openImm A).over _
  have : Etale (V.openImm A ≫ q).hom := ‹Etale (A.ι ≫ q.hom)›
  exact (h.comp_iff (g := q.an b)).mp
    ((V.openImm A ≫ q).hom.holIsoAt_an (V.openImm A ≫ q).over _)

end Scheme

variable (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Etale (source G).hom]

theorem finite_analytic_orbit (x : (objects G).pt b) :
    {y | orbit G b y = orbit G b x}.Finite := by
  have : LocallyQuasiFinite (source G).hom := (locallyQuasiFinite_of_etale _).2
  refine ((finite_analytic_preimage (source G) (finite_singleton x)).image (target G).pt).subset ?_
  intro y hy
  obtain ⟨a,ha,h⟩ := (orbit_eq_iff G b).mp (Eq.symm hy)
  exact ⟨a,ha,h⟩

variable {V Y : SchFT ℂ} (p : V ⟶ Y) (q : V ⟶ objects G) (A : V.X.Opens)
    [Etale (A.ι ≫ q.hom)]

/-- A good orbit has only finitely many lifts in the entire chart. -/
theorem finite_orbit_lifts (x : (objects G).pt b)
    (h : ∀ v : V.pt b, orbit G b (q.pt v) = orbit G b x → v.val.support ∈ A) :
    {v : V.pt b | orbit G b (q.pt v) = orbit G b x}.Finite := by
  let f := V.openImm A ≫ q
  have : Etale f.hom := ‹Etale (A.ι ≫ q.hom)›
  have : LocallyQuasiFinite f.hom := (locallyQuasiFinite_of_etale _).2
  refine ((finite_analytic_preimage f (finite_analytic_orbit G x)).image (V.openImm A).pt).subset ?_
  intro v hv
  have hv' : v ∈ range ((V.openImm A).pt) := by
    rw [(V.openImm A).mem_range_analytic_pt,SFT.openImm_hom,Scheme.Opens.range_ι]
    exact h v hv
  obtain ⟨u,rfl⟩ := hv'
  exact ⟨u,hv,rfl⟩

theorem exists_good_open (hd : Dense (A : Set V.X)) (ha : Dense (q.hom '' (A : Set V.X))) :
    ∃ D : (objects G).X.Opens, Dense (D : Set (objects G).X) ∧
      (source G).hom ⁻¹ᵁ D = (target G).hom ⁻¹ᵁ D ∧
      (D : Set (objects G).X) ⊆ q.hom '' (A : Set V.X) ∧ q.hom ⁻¹ᵁ D ≤ A := by
  have : LocallyQuasiFinite (A.ι ≫ q.hom) := (locallyQuasiFinite_of_etale _).2
  have hbad := nowhereDense_image_of_generically_quasiFinite q.hom A hd
  let M := (closure (q.hom '' (A : Set V.X)ᶜ))ᶜ
  have hm : Dense M := interior_eq_empty_iff_dense_compl.mp hbad
  let N : (objects G).X.Opens := ⟨q.hom '' (A : Set V.X) ∩ M,
    (isOpen_image_of_etale q A).inter isClosed_closure.isOpen_compl⟩
  have : Etale G.source.left := ‹Etale (source G).hom›
  have := isSFT_left G.source
  obtain ⟨D,hD,hi,hN⟩ := exists_dense_invariant_le G N
    (ha.inter_of_isOpen_left hm (isOpen_image_of_etale q A))
  refine ⟨D,hD,hi,fun _ hx => (hN hx).1,?_⟩
  intro v hv
  by_contra hn
  have hv' : q.hom v ∈ D := hv
  exact (hN hv').2 (subset_closure (mem_image_of_mem _ hn))

omit [Etale (source G).hom] in
theorem mem_open_of_eq_orbit (D : (objects G).X.Opens)
    (hi : (source G).hom ⁻¹ᵁ D = (target G).hom ⁻¹ᵁ D)
    (x y : (objects G).pt b) (hx : x.val.support ∈ D) (he : orbit G b y = orbit G b x) :
    y.val.support ∈ D := by
  obtain ⟨r,rfl,rfl⟩ := (orbit_eq_iff G b).mp he
  change r.val.support ∈ (source G).hom ⁻¹ᵁ D
  rw [hi]
  exact hx

variable [Smooth (objects G).π]

/-- A dense set of analytic objects has finite nonempty inverse image in
the testing space, with étale coordinate maps above the whole orbit. -/
theorem exists_good_orbits (hd : Dense (A : Set V.X)) (ha : Dense (q.hom '' (A : Set V.X))) :
    ∃ T : Set ((objects G).pt b), Dense T ∧
      (∀ x ∈ T, {y | ∃ v, p.an b v = y ∧ orbit G b (q.an b v) = orbit G b x}.Finite) ∧
      (∀ x ∈ T, {y | ∃ v, p.an b v = y ∧ orbit G b (q.an b v) = orbit G b x}.Nonempty) ∧
      (∀ x ∈ T, ∀ v, orbit G b (q.an b v) = orbit G b x → HolIsoAt (q.an b) v) := by
  obtain ⟨D,hD,hi,hI,hA⟩ := exists_good_open G q A hd ha
  let T : Set ((objects G).pt b) := {x | x.val.support ∈ D}
  have ht : Dense T := dense_open_analytic (objects G).π b D.isOpen hD
  have good (x : (objects G).pt b) (hx : x ∈ T) (v : V.pt b)
      (hv : orbit G b (q.pt v) = orbit G b x) : v.val.support ∈ A :=
    hA (show v.val.support ∈ q.hom ⁻¹ᵁ D from mem_open_of_eq_orbit G D hi x (q.pt v) hx hv)
  refine ⟨T,ht,?_,?_,fun x hx v hv => holIsoAt_of_mem_open q A v (good x hx v hv)⟩
  · intro x hx
    refine ((finite_orbit_lifts G q A x (good x hx)).image p.pt).subset ?_
    rintro _ ⟨v,rfl,hv⟩
    exact ⟨v,hv,rfl⟩
  · intro x hx
    obtain ⟨v,hv⟩ := lift_of_mem_open_image q A x (hI hx)
    exact ⟨p.pt v,v,rfl,congrArg (orbit G b) hv⟩

end StackMHS.Descent.Groupoid
