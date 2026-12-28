module

public import StackMHS.Duality.OrbitSliceCharts

/-!
# Making the bisections into a finite action

For each pair of isotropy elements, the product of the corresponding
sections belongs to the chart of their product on a neighborhood of the
center. Uniqueness in that chart proves the multiplication identity.
After intersecting these finitely many neighborhoods, keep the points all
of whose translates are still inside. The multiplication identity makes
this smaller open invariant under the local action.
-/

@[expose] public noncomputable section

open Set Topology

namespace StackMHS.Betti.OrbitSlice

variable {X R Γ : Type*} [TopologicalSpace X] [TopologicalSpace R]

/-- Composable pairs, with the first arrow applied last. -/
abbrev Pairs (s t : R → X) := {p : R × R // s p.1 = t p.2}

/-- A group action presenting the full restriction of an étale groupoid
to an open neighborhood of the specified point. -/
structure Chart (s t : R → X) [Group Γ] (x : X) (j : Γ → R) (m : Pairs s t → R) where
  domain : Set X
  isOpen : IsOpen domain
  mem : x ∈ domain
  action : Γ →* (domain ≃ₜ domain)
  branch : Γ → C(domain, R)
  center (g : Γ) : branch g ⟨x, mem⟩ = j g
  source (g : Γ) (y : domain) : s (branch g y) = y.val
  target (g : Γ) (y : domain) : t (branch g y) = (action g y).val
  fixed (g : Γ) : action g ⟨x, mem⟩ = ⟨x, mem⟩
  open_range (g : Γ) : IsOpen (range (branch g))
  enumerate (r : R) : s r ∈ domain → t r ∈ domain → ∃! g, r ∈ range (branch g)
  comp (g h : Γ) (y : domain) :
    m ⟨(branch g (action h y), branch h y), (source g _).trans (target h y).symm⟩ =
      branch (g * h) y

variable {s t : R → X} {x : X} {j : Γ → R} {m : Pairs s t → R}

namespace Bisections

variable (B : Bisections s t x j)

def translate (g : Γ) : X → X := t ∘ B.lift g

theorem continuous_translate (ht : Continuous t) (g : Γ) :
    ContinuousOn (B.translate g) B.domain :=
  ht.comp_continuousOn (B.continuous g)

theorem translate_inj (g : Γ) : InjOn (B.translate g) B.domain := by
  intro a ha b hb h
  calc
    a = s (B.lift g a) := (B.source g ha).symm
    _ = s (B.lift g b) := congrArg s (B.target_inj g (B.inside g ha) (B.inside g hb) h)
    _ = b := B.source g hb

variable (hj : range j = {r | s r = x ∧ t r = x})

include hj in
theorem lift_center (g : Γ) : B.lift g x = j g :=
  B.source_inj g (B.inside g B.mem) (B.center g)
    ((B.source g B.mem).trans (show s (j g) = x from (hj.subset (mem_range_self g)).1).symm)

include hj in
theorem translate_center (g : Γ) : B.translate g x = x := by
  rw [translate, Function.comp_apply, B.lift_center hj]
  exact (hj.subset (mem_range_self g)).2

variable [Group Γ]
  (ht : Continuous t) (hm : Continuous m)
  (ms : ∀ p : Pairs s t, s (m p) = s p.val.2)
  (mt : ∀ p : Pairs s t, t (m p) = t p.val.1)
  (hjmul : ∀ (g h : Γ) (w : s (j g) = t (j h)), m ⟨(j g, j h), w⟩ = j (g*h))

include ht hm ms hj hjmul in
/-- Multiplication agrees with the product label in a neighborhood of x. -/
theorem exists_product_open (g h : Γ) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∃ h' : B.translate h y ∈ B.domain,
        m ⟨(B.lift g (B.translate h y), B.lift h y), B.source g h'⟩ = B.lift (g*h) y := by
  let D := B.domain ∩ B.translate h ⁻¹' B.domain
  have hD : IsOpen D := (B.continuous_translate ht h).isOpen_inter_preimage B.isOpen B.isOpen
  have hx : x ∈ D := ⟨B.mem, show B.translate h x ∈ B.domain by
    rw [B.translate_center hj]
    exact B.mem⟩
  let p (y : D) : Pairs s t :=
    ⟨(B.lift g (B.translate h y.val), B.lift h y.val), B.source g y.property.2⟩
  have cp : Continuous p := by
    have ch : Continuous (fun y : D => B.translate h y.val) :=
      (B.continuous_translate ht h).comp_continuous continuous_subtypeVal fun y => y.property.1
    exact ((show Continuous (fun y : D => B.lift g (B.translate h y.val)) from
      (B.continuous g).comp_continuous ch fun y => y.property.2).prodMk
      (show Continuous (fun y : D => B.lift h y.val) from
        (B.continuous h).comp_continuous continuous_subtypeVal fun y => y.property.1)).subtype_mk _
  let T := (m ∘ p) ⁻¹' B.chart (g*h)
  have hT : IsOpen T := (B.open_chart _).preimage (hm.comp cp)
  refine ⟨_, hD.isOpenMap_subtypeVal T hT, ⟨⟨x,hx⟩, ?_, rfl⟩, ?_⟩
  · have hx' : s (j g) = t (j h) :=
      (show s (j g) = x from (hj.subset (mem_range_self g)).1).trans
        (show t (j h) = x from (hj.subset (mem_range_self h)).2).symm
    have e : p ⟨x,hx⟩ = ⟨(j g, j h), hx'⟩ := by
      apply Subtype.ext
      change (B.lift g (B.translate h x), B.lift h x) = _
      rw [B.translate_center hj, B.lift_center hj, B.lift_center hj]
    change m (p ⟨x,hx⟩) ∈ B.chart (g*h)
    rw [e, hjmul]
    exact B.center _
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨y.property.2, B.source_inj (g*h) (show m (p y) ∈ B.chart (g*h) from hy) (B.inside (g*h) y.property.1) ?_⟩
    exact (ms _).trans ((B.source h y.property.1).trans (B.source (g*h) y.property.1).symm)

include hj ht mt in
/-- Restrict bisections on an invariant open and package their actual action. -/
theorem chart_of_products (hs : Continuous s) {V : Set X} (ho : IsOpen V) (hx : x ∈ V) (hV : V ⊆ B.domain)
    (ha : ∀ g, MapsTo (B.translate g) V V)
    (hc : ∀ (g h : Γ) (y : V),
      m ⟨(B.lift g (B.translate h y.val), B.lift h y.val),
        B.source g (hV (ha h y.property))⟩ = B.lift (g*h) y.val) :
    ∃ A : Chart s t x j m, A.domain = V := by
  let a (g : Γ) (y : V) : V := ⟨B.translate g y.val, ha g y.property⟩
  have ca (g : Γ) : Continuous (a g) :=
    ((B.continuous_translate ht g).comp_continuous continuous_subtypeVal
      (fun y : V => hV y.property)).subtype_mk _
  have mul (g h : Γ) (y : V) : a (g*h) y = a g (a h y) := by
    apply Subtype.ext
    change t (B.lift (g*h) y.val) = _
    rw [← hc g h y, mt]
    rfl
  have one (y : V) : a 1 y = y := by
    apply Subtype.ext
    apply B.translate_inj 1 (hV (a 1 y).property) (hV y.property)
    exact congrArg Subtype.val ((mul 1 1 y).symm.trans (by rw [one_mul]))
  let action : Γ →* (V ≃ₜ V) :=
    { toFun g := ⟨⟨a g, a g⁻¹, fun y => by rw [← mul, inv_mul_cancel, one],
          fun y => by rw [← mul, mul_inv_cancel, one]⟩, ca _, ca _⟩
      map_one' := Homeomorph.ext one
      map_mul' g h := Homeomorph.ext (mul g h) }
  let b (g : Γ) : C(V, R) := ⟨fun y => B.lift g y.val,
    (B.continuous g).comp_continuous continuous_subtypeVal fun y => hV y.property⟩
  have image (g : Γ) : range (b g) = B.chart g ∩ s ⁻¹' V := by
    ext r
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨B.inside _ (hV y.property), ?_⟩
      change s (B.lift g y.val) ∈ V
      rw [B.source _ (hV y.property)]
      exact y.property
    · rintro ⟨hr, hs⟩
      exact ⟨⟨s r, hs⟩, B.source_inj _ (B.inside _ (hV hs)) hr (B.source g (hV hs))⟩
  refine ⟨⟨V, ho, hx, action, b, B.lift_center hj, fun g y => B.source g (hV y.property),
    fun _ _ => rfl, fun g => Subtype.ext (B.translate_center hj g), ?_, ?_, hc⟩, rfl⟩
  · intro g
    rw [image]
    exact (B.open_chart g).inter (ho.preimage hs)
  · intro r hs ht
    obtain ⟨g, hg⟩ := B.covers r (hV hs) (hV ht)
    refine ⟨g, (image g).superset ⟨hg, hs⟩, ?_⟩
    intro k hk
    by_contra hne
    rw [image] at hk
    exact disjoint_left.mp (B.disjoint hne) hk.1 hg

end Bisections

/-- A proper étale groupoid has a chart, arbitrarily small around the
chosen object, with the actual isotropy group acting by homeomorphisms. -/
theorem exists_chart [T2Space R] [Group Γ] (hs : IsLocalHomeomorph s)
    (ht : IsLocalHomeomorph t) (hp : IsProperMap (fun r => (s r, t r)))
    (hj : Function.Injective j) (h : range j = {r | s r = x ∧ t r = x})
    (hm : Continuous m) (ms : ∀ p : Pairs s t, s (m p) = s p.val.2)
    (mt : ∀ p : Pairs s t, t (m p) = t p.val.1)
    (hjmul : ∀ (g h : Γ) (w : s (j g) = t (j h)), m ⟨(j g, j h), w⟩ = j (g*h))
    {O : Set X} (hO : O ∈ 𝓝 x) :
    ∃ A : Chart s t x j m, A.domain ⊆ O := by
  have : Finite Γ := finite_labels hs hp hj h
  obtain ⟨B⟩ := exists_bisections hs ht hp hj h
  choose T ho hx hc using B.exists_product_open h ht.continuous hm ms hjmul
  let U := (interior O ∩ B.domain) ∩ ⋂ g, ⋂ k, T g k
  have hU : IsOpen U := (isOpen_interior.inter B.isOpen).inter
    (isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite (ho g))
  have ux : x ∈ U := ⟨⟨mem_interior_iff_mem_nhds.mpr hO, B.mem⟩,
    mem_iInter.mpr fun g => mem_iInter.mpr (hx g)⟩
  have sub : U ⊆ B.domain := fun _ hy => hy.1.2
  let V := U ∩ ⋂ g, U ∩ B.translate g ⁻¹' U
  have hv : IsOpen V := hU.inter (isOpen_iInter_of_finite fun g =>
    ((B.continuous_translate ht.continuous g).mono sub).isOpen_inter_preimage hU hU)
  have vx : x ∈ V := ⟨ux, mem_iInter.mpr fun g =>
    ⟨ux, show B.translate g x ∈ U by rw [B.translate_center h]; exact ux⟩⟩
  have ha (g : Γ) : MapsTo (B.translate g) V V := by
    intro y hy
    have h₁ : B.translate g y ∈ U := (mem_iInter.mp hy.2 g).2
    refine ⟨h₁, mem_iInter.mpr fun k => ⟨h₁, ?_⟩⟩
    obtain ⟨w, he⟩ := hc k g y (mem_iInter.mp (mem_iInter.mp hy.1.2 k) g)
    change t (B.lift k (B.translate g y)) ∈ U
    have e : B.translate (k*g) y = t (B.lift k (B.translate g y)) :=
      (congrArg t he.symm).trans (mt _)
    rw [← e]
    exact (mem_iInter.mp hy.2 (k*g)).2
  obtain ⟨A, he⟩ := B.chart_of_products h ht.continuous mt hs.continuous hv vx
    (inter_subset_left.trans sub) ha
    (fun g k y => (hc g k y.val (mem_iInter.mp (mem_iInter.mp y.property.1.2 g) k)).choose_spec)
  exact ⟨A, he.subset.trans fun _ hy => interior_subset hy.1.1.1⟩

end StackMHS.Betti.OrbitSlice
