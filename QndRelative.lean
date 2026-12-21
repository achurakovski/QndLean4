module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Relative cohomology and descent

Take a chain complex in degrees 2, 1, 0 over a possibly noncommutative ring.
The boundary `d₂` has codomain `ker d₁`. The hypotheses on `q` express the
presentation of first homology as the quotient of cycles by boundaries.
The first boundary is onto and its target is projective.

In the application to framed racks the ring is the integral group ring.
The relative cellular complex has a long exact sequence containing
`0 → H → E → T`, with `E = ℤ[C]`, `T = ℤ`, and `ε` the augmentation.
Its kernel is the augmentation ideal of the quandle of labels.
Apply `eq_of_agree_pair` with `D = Δ(X)`, `A` its right annihilator and
`V = ℤ[Y]`. Vanishing of relative cohomology is a geometric input.
-/

@[expose] public section
noncomputable section

namespace Reconstruction.Relative

variable {R : Type*} [Ring R]
variable {C₀ C₁ C₂ H V : Type*}
  [AddCommGroup C₀] [Module R C₀]
  [AddCommGroup C₁] [Module R C₁]
  [AddCommGroup C₂] [Module R C₂]
  [AddCommGroup H] [Module R H]
  [AddCommGroup V] [Module R V]

section Descent

variable {i : C₂ →ₗ[R] C₁} {π : C₁ →ₗ[R] H}
  (he : Function.Exact i π) (hs : Function.Surjective π)

/-- A linear map which vanishes on the image of i factors through π. -/
def factor (u : C₁ →ₗ[R] V) (hu : ∀ z, u (i z) = 0)
    (he : Function.Exact i π) (hs : Function.Surjective π) : H →ₗ[R] V :=
  LinearMap.liftOfSurjective hs ⟨u, fun x hx =>
    let ⟨z, hz⟩ := (he x).mp (LinearMap.mem_ker.mp hx)
    LinearMap.mem_ker.mpr ((congrArg u hz.symm).trans (hu z))⟩

theorem factor_apply (u : C₁ →ₗ[R] V) (hu : ∀ z, u (i z) = 0)
    (x : C₁) : factor u hu he hs (π x) = u x :=
  LinearMap.equivOfSurjective_apply hs _

/-- Agreement on the image of i gives a unique factorization of the difference. -/
theorem factor_difference (f F : C₁ →ₗ[R] V) (h : ∀ z, F (i z) = f (i z))
    (he : Function.Exact i π) (hs : Function.Surjective π) :
    ∃! g : H →ₗ[R] V, g.comp π = F - f :=
  let hu : ∀ z, (F - f) (i z) = 0 := fun z => sub_eq_zero.mpr (h z)
  let g := factor (F - f) hu he hs
  let hg : g.comp π = F - f := LinearMap.ext (factor_apply he hs (F - f) hu)
  ⟨g, hg, fun _ hk => (LinearMap.cancel_right hs).mp (hk.trans hg.symm)⟩

end Descent

section Cohomology

variable (d₁ : C₁ →ₗ[R] C₀) (d₂ : C₂ →ₗ[R] LinearMap.ker d₁)
  (V : Type*) [AddCommGroup V] [Module R V]

/-- Degree one cocycles. The second boundary takes values in the cycles by construction. -/
def cocycles : AddSubgroup (C₁ →ₗ[R] V) where
  carrier := {u | ∀ z, u (d₂ z).val = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {_ _} hf hg z => (congrArg₂ (· + ·) (hf z) (hg z)).trans (zero_add _)
  neg_mem' := fun {_} hf z => (congrArg Neg.neg (hf z)).trans neg_zero

/-- Precomposition with the first boundary, with codomain restricted to cocycles. -/
def coboundary : (C₀ →ₗ[R] V) →+ cocycles d₁ d₂ V where
  toFun g := ⟨g.comp d₁, fun z =>
    (congrArg g (LinearMap.mem_ker.mp (d₂ z).property)).trans (map_zero g)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- First cohomology with coefficients in a left R-module. -/
abbrev FirstCohomology := (cocycles d₁ d₂ V) ⧸ (coboundary d₁ d₂ V).range

end Cohomology

variable {d₁ : C₁ →ₗ[R] C₀} {d₂ : C₂ →ₗ[R] LinearMap.ker d₁}
  {q : LinearMap.ker d₁ →ₗ[R] H}
  (he : Function.Exact d₂ q) (hq : Function.Surjective q)

/-- Restrict a cocycle to cycles and descend to the homology module. -/
def evaluate (u : cocycles d₁ d₂ V) : H →ₗ[R] V :=
  factor (u.val.comp d₁.ker.subtype) u.property he hq

theorem evaluate_cycle (u : cocycles d₁ d₂ V) (x : LinearMap.ker d₁) :
    evaluate he hq u (q x) = u.val x.val :=
  factor_apply he hq (u.val.comp d₁.ker.subtype) u.property x

/-- Restriction is additive in the cocycle. -/
def restriction (V : Type*) [AddCommGroup V] [Module R V] :
    cocycles d₁ d₂ V →+ (H →ₗ[R] V) where
  toFun := evaluate he hq
  map_zero' := LinearMap.ext <| hq.forall.mpr fun x => evaluate_cycle he hq 0 x
  map_add' u v := LinearMap.ext <| hq.forall.mpr fun x =>
    (evaluate_cycle he hq (u + v) x).trans
      (congrArg₂ (· + ·) (evaluate_cycle he hq u x).symm (evaluate_cycle he hq v x).symm)

variable [Module.Projective R C₀] (hd : Function.Surjective d₁)

include hd in
theorem restriction_surjective (V : Type*) [AddCommGroup V] [Module R V] :
    Function.Surjective (restriction he hq V) :=
  fun g =>
    let ⟨s, hs⟩ := Module.projective_lifting_property d₁ LinearMap.id hd
    let p : C₁ →ₗ[R] d₁.ker := LinearMap.codRestrict d₁.ker (LinearMap.id - s.comp d₁)
      fun x => LinearMap.mem_ker.mpr <| (map_sub d₁ x (s (d₁ x))).trans
        (sub_eq_zero.mpr (LinearMap.congr_fun hs (d₁ x)).symm)
    let hp : ∀ x : d₁.ker, p x.val = x := fun x => Subtype.ext <|
      calc
        x.val - s (d₁ x.val) = x.val - s 0 :=
          congrArg (fun y => x.val - s y) (LinearMap.mem_ker.mp x.property)
        _ = x.val - 0 := congrArg (x.val - ·) (map_zero s)
        _ = x.val := sub_zero _
    let u : cocycles d₁ d₂ V := ⟨g.comp (q.comp p), fun z =>
      (congrArg (fun x => g (q x)) (hp (d₂ z))).trans
        ((congrArg g (he.apply_apply_eq_zero z)).trans (map_zero g))⟩
    ⟨u, LinearMap.ext <| hq.forall.mpr fun x =>
      (evaluate_cycle he hq u x).trans (congrArg (fun y => g (q y)) (hp x))⟩

omit [Module.Projective R C₀] in
include hd in
theorem restriction_kernel (V : Type*) [AddCommGroup V] [Module R V] :
    (coboundary d₁ d₂ V).range = (restriction he hq V).ker :=
  AddSubgroup.ext fun u =>
    ⟨fun ⟨g, hg⟩ => AddMonoidHom.mem_ker.mpr <| LinearMap.ext <| hq.forall.mpr fun x =>
        calc
          evaluate he hq u (q x) = u.val x.val := evaluate_cycle he hq u x
          _ = g (d₁ x.val) := congrArg (fun w : cocycles d₁ d₂ V => w.val x.val) hg.symm
          _ = g 0 := congrArg g (LinearMap.mem_ker.mp x.property)
          _ = 0 := map_zero g,
     fun hu =>
       let ht : ∀ z : d₁.ker, u.val (d₁.ker.subtype z) = 0 := fun z =>
         (evaluate_cycle he hq u z).symm.trans
           (LinearMap.congr_fun (AddMonoidHom.mem_ker.mp hu) (q z))
       let g := factor u.val ht (LinearMap.exact_subtype_ker_map d₁) hd
       ⟨g, Subtype.ext <| LinearMap.ext (factor_apply (LinearMap.exact_subtype_ker_map d₁)
         hd u.val ht)⟩⟩

/-- Universal coefficients in degree one, assuming surjective d₁ with projective target. -/
def cohomologyEquiv (hd : Function.Surjective d₁) (V : Type*) [AddCommGroup V] [Module R V] :
    FirstCohomology d₁ d₂ V ≃+ (H →ₗ[R] V) :=
  (QuotientAddGroup.quotientAddEquivOfEq (restriction_kernel he hq hd V)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (restriction he hq V)
      (restriction_surjective he hq hd V))

include he hq hd in
/-- If the first cohomology vanishes, every map from first homology is zero. -/
theorem hom_eq_zero (h : Subsingleton (FirstCohomology d₁ d₂ V)) (g : H →ₗ[R] V) : g = 0 :=
  let e := cohomologyEquiv he hq hd V
  e.symm.injective (h.elim _ _)

include he hq hd in
theorem eq_of_agree {A D : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup D] [Module R D] {i : A →ₗ[R] D} {π : D →ₗ[R] H}
    (hi : Function.Exact i π) (hs : Function.Surjective π)
    (h : Subsingleton (FirstCohomology d₁ d₂ V))
    (f F : D →ₗ[R] V) (hA : ∀ z, F (i z) = f (i z)) : F = f :=
  let ⟨g, hg, _⟩ := factor_difference f F hA hi hs
  sub_eq_zero.mp <| hg.symm.trans <| (congrArg (fun m : H →ₗ[R] V => m.comp π)
    (hom_eq_zero he hq hd h g)).trans rfl

section Pair

variable {E T : Type*} [AddCommGroup E] [Module R E] [AddCommGroup T] [Module R T]
  {j : H →ₗ[R] E} {ε : E →ₗ[R] T}

/-- The exact segment 0 → H → E → T identifies H with the kernel of ε. -/
def pairEquiv (hj : Function.Injective j) (hε : Function.Exact j ε) :
    H ≃ₗ[R] LinearMap.ker ε :=
  (LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _ hε.linearMap_ker_eq.symm)

include he hq hd in
theorem pair_hom_eq_zero (hj : Function.Injective j) (hε : Function.Exact j ε)
    (h : Subsingleton (FirstCohomology d₁ d₂ V)) (g : LinearMap.ker ε →ₗ[R] V) :
    g = 0 :=
  let e := pairEquiv hj hε
  (LinearMap.cancel_right (show Function.Surjective e.toLinearMap from e.surjective)).mp
    (hom_eq_zero he hq hd h (g.comp e.toLinearMap))

include he hq hd in
/-- Uniqueness for the two extensions to D in the relative construction. -/
theorem eq_of_agree_pair {A D : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup D] [Module R D] {i : A →ₗ[R] D} {π : D →ₗ[R] LinearMap.ker ε}
    (hj : Function.Injective j) (hε : Function.Exact j ε)
    (hi : Function.Exact i π) (hs : Function.Surjective π)
    (h : Subsingleton (FirstCohomology d₁ d₂ V))
    (f F : D →ₗ[R] V) (hA : ∀ z, F (i z) = f (i z)) : F = f :=
  let ⟨g, hg, _⟩ := factor_difference f F hA hi hs
  sub_eq_zero.mp <| hg.symm.trans <| (congrArg (fun m : ε.ker →ₗ[R] V => m.comp π)
    (pair_hom_eq_zero he hq hd hj hε h g)).trans rfl

end Pair

end Reconstruction.Relative
