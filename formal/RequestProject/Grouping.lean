import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Independence of functions of disjoint groups of coordinates

Mathlib knows that the *coordinates* of a product measure are mutually independent
(`ProbabilityTheory.iIndepFun_pi`), and that a *pair* of disjoint groups of coordinates is
independent (`ProbabilityTheory.iIndepFun.indepFun_finset`).  It does **not** know that a whole
*family* of functions, each depending on its own group of coordinates, with the groups pairwise
disjoint, is mutually independent.  That is what this file supplies.

The clean way to say "pairwise disjoint groups" is to give an *owner map* `owner : ι → κ`: the
group owned by `k` is the fibre `owner ⁻¹' {k}`, and fibres of a function are automatically
pairwise disjoint and exhaustive.  A family `f k : (ι → α) → β k` such that `f k ω` depends only
on the coordinates `ω i` with `owner i = k` is then mutually independent under `Measure.pi`.

Main results:

* `ProbabilityTheory.iIndepFun_comp_measurePreserving` — independence transports backwards along a
  measure-preserving map;
* `ProbabilityTheory.measurePreserving_byOwner` — regrouping `ι → α` as `∀ k, fibre k → α` is
  measure preserving (`Measure.pi ν ↦ Measure.pi fun k ↦ Measure.pi ν`);
* `ProbabilityTheory.iIndepFun_of_owner` — **the disjoint-family grouping lemma**.

A family indexed by *some* of the groups is recovered with `iIndepFun.precomp` along an injection
into `κ` (e.g. `Option.some`, taking `κ = Option _` with the leftover coordinates owned by `none`).
-/

open MeasureTheory Measure Set Function
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Transport of independence along a measure-preserving map -/

/-- If `Ψ` is measure preserving and the family `G` is mutually independent downstream, then the
pulled-back family `G ∘ Ψ` is mutually independent upstream. -/
theorem iIndepFun_comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {κ : Type*} {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {Ψ : Ω → Ω'} (hΨ : MeasurePreserving Ψ μ μ') {G : ∀ k, Ω' → β k}
    (hG : ∀ k, Measurable (G k)) (h : iIndepFun G μ') :
    iIndepFun (fun k => G k ∘ Ψ) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hmeas : MeasurableSet (⋂ i ∈ S, G i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi => (hG i) (hsets i hi)
  have hpre : (⋂ i ∈ S, (fun k => G k ∘ Ψ) i ⁻¹' sets i)
      = Ψ ⁻¹' (⋂ i ∈ S, G i ⁻¹' sets i) := by
    simp only [Set.preimage_iInter, Function.comp_def]
    rfl
  rw [hpre, hΨ.measure_preimage hmeas.nullMeasurableSet, h S hsets]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [show ((fun k => G k ∘ Ψ) i ⁻¹' sets i) = Ψ ⁻¹' (G i ⁻¹' sets i) from rfl,
    hΨ.measure_preimage ((hG i) (hsets i hi)).nullMeasurableSet]

/-! ### Regrouping the coordinates of a product measure along an owner map -/

section Owner

variable {ι κ : Type*} {α : Type*} [MeasurableSpace α]

variable (owner : ι → κ)

/-- Regroup a configuration `ω : ι → α` into its owner-fibres. -/
def byOwner (ω : ι → α) : ∀ k : κ, {i : ι // owner i = k} → α := fun _ j => ω j.val

/-- Reassemble a fibre-indexed configuration into a configuration on `ι`. -/
def ofOwner (x : ∀ k : κ, {i : ι // owner i = k} → α) : ι → α := fun i => x (owner i) ⟨i, rfl⟩

theorem measurable_byOwner : Measurable (byOwner (α := α) owner) :=
  measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun j => measurable_pi_apply j.val

theorem measurable_ofOwner : Measurable (ofOwner (α := α) owner) :=
  measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (⟨i, rfl⟩ : {j : ι // owner j = owner i})).comp
      (measurable_pi_apply (owner i))

omit [MeasurableSpace α] in
theorem ofOwner_byOwner (ω : ι → α) : ofOwner owner (byOwner owner ω) = ω := rfl

omit [MeasurableSpace α] in
theorem byOwner_ofOwner (x : ∀ k : κ, {i : ι // owner i = k} → α) :
    byOwner owner (ofOwner owner x) = x := by
  funext k j
  obtain ⟨i, hi⟩ := j
  subst hi
  rfl

/-- Regrouping `ι → α` by owner-fibres, as a measurable equivalence. -/
def ownerEquiv : (ι → α) ≃ᵐ (∀ k : κ, {i : ι // owner i = k} → α) where
  toEquiv :=
    { toFun := byOwner owner
      invFun := ofOwner owner
      left_inv := ofOwner_byOwner owner
      right_inv := byOwner_ofOwner owner }
  measurable_toFun := measurable_byOwner owner
  measurable_invFun := measurable_ofOwner owner

/-! ### Viewing a group-local function as a function of its fibre alone -/

section Fiber

variable [DecidableEq κ] [Nonempty α]

/-- Extend a fibre-indexed configuration to a full configuration, with junk values off the
fibre.  Only used to view `f k` as a function of the fibre `owner ⁻¹' {k}` alone. -/
noncomputable def fiberExtend (k : κ) (x : {i : ι // owner i = k} → α) : ι → α :=
  fun i => if h : owner i = k then x ⟨i, h⟩ else Classical.arbitrary α

theorem measurable_fiberExtend (k : κ) : Measurable (fiberExtend (α := α) owner k) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : owner i = k
  · simp only [fiberExtend, dif_pos h]
    exact measurable_pi_apply _
  · simp only [fiberExtend, dif_neg h]
    exact measurable_const

omit [MeasurableSpace α] in
theorem fiberExtend_byOwner (k : κ) (ω : ι → α) (i : ι) (hi : owner i = k) :
    fiberExtend owner k (byOwner owner ω k) i = ω i := by
  simp only [fiberExtend, byOwner, dif_pos hi]

end Fiber

/-! ### Regrouping the coordinates of a product measure is measure preserving -/

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {ν : Measure α} [IsProbabilityMeasure ν]

/-- Reassembling the owner-fibres of a product measure recovers the product measure. -/
theorem measurePreserving_ofOwner :
    MeasurePreserving (ofOwner (α := α) owner)
      (Measure.pi fun k : κ => Measure.pi fun _ : {i : ι // owner i = k} => ν)
      (Measure.pi fun _ : ι => ν) := by
  refine ⟨measurable_ofOwner owner, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : ι => ν) fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_ofOwner owner) (MeasurableSet.univ_pi hs)]
  have hpre : (ofOwner (α := α) owner) ⁻¹' (Set.univ.pi s)
      = Set.univ.pi fun k : κ => Set.univ.pi fun j : {i : ι // owner i = k} => s j.val := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, ofOwner]
    constructor
    · intro h k j
      obtain ⟨i, hi⟩ := j
      subst hi
      exact h i
    · intro h i
      exact h (owner i) ⟨i, rfl⟩
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← (Equiv.sigmaFiberEquiv owner).prod_comp (fun i => ν (s i)), ← Finset.univ_sigma_univ,
    Finset.prod_sigma]
  rfl

/-- Regrouping the coordinates of a product measure by owner-fibres is measure preserving. -/
theorem measurePreserving_byOwner :
    MeasurePreserving (byOwner (α := α) owner) (Measure.pi fun _ : ι => ν)
      (Measure.pi fun k : κ => Measure.pi fun _ : {i : ι // owner i = k} => ν) := by
  have h : MeasurePreserving (⇑(ownerEquiv (α := α) owner).symm)
      (Measure.pi fun k : κ => Measure.pi fun _ : {i : ι // owner i = k} => ν)
      (Measure.pi fun _ : ι => ν) := measurePreserving_ofOwner owner
  simpa using h.symm (ownerEquiv (α := α) owner).symm

/-! ### The disjoint-family grouping lemma -/

variable [Nonempty α]

/-- **Disjoint-family grouping.**  Let `owner : ι → κ` assign each coordinate to a group.  If
`f k ω` depends only on the coordinates owned by `k`, then the family `f` is mutually independent
under the product measure `Measure.pi (fun _ : ι => ν)`.

This is the tool mathlib lacks: `iIndepFun_pi` handles single coordinates and
`iIndepFun.indepFun_finset` handles two groups, but neither gives mutual independence of an
arbitrary family of coordinate groups. -/
theorem iIndepFun_of_owner {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    (f : ∀ k : κ, (ι → α) → β k) (hmeas : ∀ k, Measurable (f k))
    (hdep : ∀ (k : κ) (ω ω' : ι → α), (∀ i, owner i = k → ω i = ω' i) → f k ω = f k ω') :
    iIndepFun f (Measure.pi fun _ : ι => ν) := by
  classical
  -- `f k`, seen as a function of the fibre owned by `k` alone
  set g : ∀ k : κ, ({i : ι // owner i = k} → α) → β k :=
    fun k x => f k (fiberExtend owner k x) with hgdef
  have hgmeas : ∀ k, Measurable (g k) := fun k => (hmeas k).comp (measurable_fiberExtend owner k)
  have hkey : ∀ (k : κ) (ω : ι → α), g k (byOwner owner ω k) = f k ω := by
    intro k ω
    refine hdep k _ ω fun i hi => ?_
    exact fiberExtend_byOwner owner k ω i hi
  -- the fibre-indexed coordinates are mutually independent on the regrouped product measure
  have hind : iIndepFun (fun k (x : ∀ k : κ, {i : ι // owner i = k} → α) => g k (x k))
      (Measure.pi fun k : κ => Measure.pi fun _ : {i : ι // owner i = k} => ν) :=
    iIndepFun_pi fun k => (hgmeas k).aemeasurable
  -- pull back along the (measure-preserving) regrouping
  have hfun : f = fun k =>
      (fun (x : ∀ k : κ, {i : ι // owner i = k} → α) => g k (x k)) ∘ (byOwner owner) := by
    funext k ω
    exact (hkey k ω).symm
  rw [hfun]
  exact iIndepFun_comp_measurePreserving (measurePreserving_byOwner (ν := ν) owner)
    (fun k => (hgmeas k).comp (measurable_pi_apply k)) hind

end Owner

end ProbabilityTheory
