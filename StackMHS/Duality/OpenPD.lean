module

public import StackMHS.Duality.OpenPDConvex
public import StackMHS.Betti.Singular.ZonePurity

/-!
# Poincaré duality on arbitrary open sets of a complex manifold chart

The given compactification serves only to model compact supports for the
whole chart. No extension of the boundary or finiteness property of the
individual open is needed. In particular, duality is in the direction from
ordinary cohomology to the algebraic dual of compactly supported cohomology.
-/

@[expose] public section
noncomputable section

open Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open Betti Zone Zone.Supp Analytic

namespace StackMHS.Betti.OpenPD

attribute [local instance] Purity.assemblyStep

variable {X D U : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
  [Plots U] {b : C(D, X)} {j : C(U, X)} {d : ℕ} (p : CompactPair b j d)
  (K : Type) [Field K] {S T : Set X} {V W : Set U} {i k n : ℤ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The trace normalized by the complex orientation at each point. -/
def trace (p : CompactPair b j d) (K : Type) [Field K] :
    L K (range j) (2*d) →ₗ[K] K := (p.good K).trace

lemma trace_gen (x : U) (hx : j x ∈ S) (h : S ⊆ range j) :
    trace p K (send h ((p.seeds K).gen x hx)) = 1 := by
  rw [trace,Seeds.send_gen,Seeds.Good.trace_gen]

/-- The unit along an arbitrary open. -/
def one (K : Type) [Field K] (S : Set X) : H K (ord S) 0 :=
  relaxH (show (1 : Zone X) ≤ ord S from ord_le_ord (subset_univ S)) (unitZ K X)

lemma read_one (S : Set X) : readOrd (one K S) = constClass S 1 := by
  erw [one,readOrd,readAbs_relax,readAbs_unit]

lemma pair_one (τ : L K T n →ₗ[K] K) (h : S ⊆ T) (z : L K S n) :
    pair τ h (zero_add n) (one K S) z = τ (send h z) := by
  rw [pair_apply,one,cup_relaxH_left,unit_cupZH]

lemma pair_zero_bijective [PathConnectedSpace S] (o : IsOpen S) (h : S ⊆ range j)
    {x : U} (hx : j x ∈ S) (g : (p.seeds K).Good S) :
    Bijective (pair (trace p K) h (zero_add (2*(d : ℤ)))) := by
  let a := (p.seeds K).gen x hx
  have left (u : H K (ord S) 0) : ∃ r : K, u = r • one K S := by
    obtain ⟨r,hr⟩ := constClass_bijective.surjective (readOrd u)
    refine ⟨r,(bijective_readOrd (.sub_open o) _).injective ?_⟩
    rw [map_smul,read_one,← constClass_smul,smul_eq_mul,mul_one,hr]
  let tr := (trace p K).comp (send h)
  have ta : tr a = 1 := trace_gen p K x hx h
  have right (z : L K S (2*d)) : z = tr z • a := by
    apply g.span (LinearMap.id.eqLocus (tr.smulRight a)) _ z
    intro y hy
    change (p.seeds K).gen y hy = tr ((p.seeds K).gen y hy) • a
    have conn : IsPathConnected (j ⁻¹' S) := by
      rw [p.openEmbedding.isInducing.isPathConnected_iff,image_preimage_eq_of_subset h]
      exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    rw [p.gen_joined K hy hx (conn.joinedIn y hy x hx)]
    exact (show a = tr a • a by rw [ta,one_smul])
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨r,rfl⟩ := left u
    have e := DFunLike.congr_fun hu a
    rw [map_smul,LinearMap.smul_apply,pair_one,LinearMap.zero_apply,
      show trace p K (send h a) = 1 from ta,smul_eq_mul,mul_one] at e
    rw [e,zero_smul]
  · intro φ
    refine ⟨φ a • one K S,LinearMap.ext fun z => ?_⟩
    rw [right z,map_smul,map_smul,LinearMap.smul_apply,map_smul,pair_one,
      show trace p K (send h a) = 1 from ta,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

theorem perfect_convex (e : OpenPartialHomeomorph X E) (s : S ⊆ e.source)
    (o : IsOpen S) (cv : Convex ℝ (e '' S)) : Perfect (trace p K) S := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact perfect_empty _
  intro h
  have := contractible_in_chart e s cv ne
  obtain ⟨y,hy⟩ := ne
  obtain ⟨x,rfl⟩ := h hy
  apply (perfect_iff (trace p K) h).mpr _ h
  intro i k hk
  by_cases hi : i = 0
  · subst i
    rw [zero_add] at hk
    subst k
    exact pair_zero_bijective p K o h hy (p.good_chart K e h s o)
  · have : Subsingleton (cohom K S i) := cohom_subsingleton_contractible hi
    have hs := (bijective_readOrd (A := K) (.sub_open o) i).injective.subsingleton
    have := convex_vanish (K := K) (k := k) p e s o cv hy (by omega)
    exact ⟨fun _ _ _ => hs.elim ..,fun φ => ⟨0,by
      rw [map_zero]
      ext z
      rw [Subsingleton.elim z 0,map_zero,map_zero]⟩⟩

theorem perfect_chart (e : OpenPartialHomeomorph X E) (s : S ⊆ e.source)
    (o : IsOpen S) : Perfect (trace p K) S := by
  have := p.regular.metrizable
  have := p.compact
  refine (perfect_gluing (trace p K)).cover (B := fun V =>
      IsOpen V ∧ V ⊆ e.source ∧ Convex ℝ (e '' V)) o
    (fun _ h => h.1) ?_ (fun _ h => perfect_convex p K e h.2.1 h.1 h.2.2) ?_
  · rintro V W ⟨v,v',a⟩ ⟨w,w',b⟩
    rw [e.injOn.image_inter v' w']
    exact ⟨v.inter w,inter_subset_left.trans v',a.inter b⟩
  · intro x hx W ow hw
    obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp
      (e.image_mem_nhds (s hx) ((o.inter ow).mem_nhds ⟨hx,hw⟩))
    have ht := he.trans (image_subset_iff.mpr fun _ hz => e.map_source (s hz.1))
    have l : LeftInvOn e.symm e (S ∩ W) := fun _ hz => e.left_inv (s hz.1)
    have l' := (show LeftInvOn e e.symm e.target from fun _ => e.right_inv).mono ht
    have sub := (image_mono he).trans l.image_image.le
    refine ⟨_,⟨e.isOpen_image_symm_of_subset_target Metric.isOpen_ball ht,
      sub.trans (inter_subset_left.trans s),?_⟩,
      ⟨e x,Metric.mem_ball_self hr,e.left_inv (s hx)⟩,sub.trans inter_subset_right⟩
    rw [l'.image_image]
    exact convex_ball ..

/-- Local Poincaré duality, on cochains, for every open in the compactified chart. -/
theorem chain_qiso (o : IsOpen S) (h : S ⊆ range j) : (chain (trace p K) h).Qiso := by
  have := p.regular.metrizable
  have := p.compact
  apply (perfect_gluing (trace p K)).of_local o _ h
  intro y hy
  obtain ⟨x,rfl⟩ := h hy
  have : Nonempty U := ⟨x⟩
  let u := p.openEmbedding.toOpenPartialHomeomorph j
  obtain ⟨c,hx⟩ := p.dim x
  let e := u.symm.trans c.toOpenPartialHomeomorph
  refine ⟨e.source,?_,fun _ w s => perfect_chart p K e s w⟩
  rw [e.open_source.interior_eq,show e.source = _ from u.symm.trans_source _]
  refine ⟨u.map_source (show x ∈ _ from trivial),?_⟩
  change u.symm (u x) ∈ c.source
  rwa [u.left_inv trivial]

/-- Ordinary cohomology of germs is dual to cohomology with compact supports. -/
def equiv (o : IsOpen S) (h : S ⊆ range j) (e : i+k=2*d) :
    H K (ord S) i ≃ₗ[K] Module.Dual K (L K S k) :=
  LinearEquiv.ofBijective _ ((bijective_pair_iff (trace p K) h e).mpr (chain_qiso p K o h i))

lemma equiv_apply (o : IsOpen S) (h : S ⊆ range j) (e : i+k=2*d)
    (x : H K (ord S) i) (y : L K S k) :
    equiv p K o h e x y = pair (trace p K) h e x y := rfl

lemma equiv_natural (o : IsOpen S) (q : IsOpen T) (h : T ⊆ range j) (u : S ⊆ T)
    (e : i+k=2*d) (x : H K (ord T) i) (y : L K S k) :
    equiv p K o (u.trans h) e (relaxH (ord_le_ord u) x) y =
      equiv p K q h e x (send u y) :=
  pair_natural (trace p K) (u.trans h) h u e x y

include p in
/-- The embedding of any analytic open of the chart into its compactification. -/
lemma model (o : IsOpen V) : Models (j.comp (subVal V)) (j '' V) :=
  .of_open _ (p.openEmbedding.comp o.isOpenEmbedding_subtypeVal)
    (by rw [ContinuousMap.coe_comp,range_comp,show range (subVal V) = _ from Subtype.range_val])

/-- Ordinary singular cohomology of an arbitrary open in the manifold chart. -/
def read (o : IsOpen V) (i : ℤ) : H K (ord (j '' V)) i ≃ₗ[K] cohom K V i :=
  LinearEquiv.ofBijective _ ((model p o).bijective i)

/-- Poincaré duality on an arbitrary open, with supports in the given compactification. -/
def openEquiv (o : IsOpen V) (e : i+k=2*d) :
    cohom K V i ≃ₗ[K] Module.Dual K (L K (j '' V) k) :=
  (read p K o i).symm.trans
    (equiv p K (p.openEmbedding.isOpenMap _ o) (image_subset_range ..) e)

lemma openEquiv_natural (o : IsOpen V) (q : IsOpen W) (v : V ⊆ W) (e : i+k=2*d)
    (x : cohom K W i) (y : L K (j '' V) k) :
    openEquiv p K o e (pullH K (subIncl v) i x) y =
      openEquiv p K q e x (send (image_mono v) y) := by
  obtain ⟨a,rfl⟩ := (read p K q i).surjective x
  have eq : pullH K (subIncl v) i (read p K q i a) =
      read p K o i (relaxH (ord_le_ord (image_mono v)) a) := by
    change pullH K _ _ (readAbs _ _ (model p q).mem _) = readAbs _ _ (model p o).mem _
    rw [pullH_readAbs,readAbs_relax]
    rfl
  rw [eq,openEquiv,openEquiv,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact equiv_natural _ _ _ _ _ _ _ _ _

end StackMHS.Betti.OpenPD
