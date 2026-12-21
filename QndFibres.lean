module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.Int.Init

/-! # The short exact sequence of free kink orbits

For a rack with a map `c : X → B`, the fibre hypothesis says that the kink
permutes each fibre as the successor map permutes the integers. This file
works with the underlying permutation modules. It uses no ring product.

The maps `homotopy` and `origin` give an explicit contraction over the integers.
Only the difference map is asserted to be natural for maps commuting with the kink.
-/

@[expose] public section
noncomputable section

namespace Reconstruction.Fibres

universe u

variable {B : Type u}

open Finsupp

variable (B) in
/-- The kink permutation in fibre coordinates. -/
def shift : (B × ℤ →₀ ℤ) →ₗ[ℤ] (B × ℤ →₀ ℤ) :=
  lmapDomain ℤ ℤ fun p => (p.1, p.2 + 1)

variable (B) in
/-- The difference of the kink and the identity. -/
def boundary : (B × ℤ →₀ ℤ) →ₗ[ℤ] (B × ℤ →₀ ℤ) :=
  shift B - LinearMap.id

variable (B) in
/-- Sum the coefficients in each fibre. -/
def project : (B × ℤ →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ) :=
  lmapDomain ℤ ℤ Prod.fst

variable (B) in
/-- Choose the origin in each fibre. -/
def origin : (B →₀ ℤ) →ₗ[ℤ] (B × ℤ →₀ ℤ) :=
  lmapDomain ℤ ℤ fun b => (b, 0)

/-- The oriented segment from the origin to coordinate n in the fibre b. -/
def segment (b : B) (n : ℤ) : B × ℤ →₀ ℤ :=
  Int.inductionOn' (motive := fun _ => B × ℤ →₀ ℤ) n 0 0
    (fun k _ w => w + single (b, k) 1)
    (fun k _ w => w - single (b, k - 1) 1)

variable (B) in
/-- Extend the assignment of segments by linearity. -/
def homotopy : (B × ℤ →₀ ℤ) →ₗ[ℤ] (B × ℤ →₀ ℤ) :=
  Finsupp.lift _ ℤ _ fun p => segment p.1 p.2

private theorem onBasis {X Y : Type u}
    {f g : (X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ)}
    (h : ∀ x, f (single x 1) = g (single x 1)) : f = g :=
  (Finsupp.lift _ ℤ _).symm.injective (funext h)

theorem homotopy_single (b : B) (n : ℤ) :
    homotopy B (single (b, n) 1) = segment b n :=
  congrFun ((Finsupp.lift (B × ℤ →₀ ℤ) ℤ (B × ℤ)).symm_apply_apply
    (fun p => segment p.1 p.2)) (b, n)

theorem boundary_single (b : B) (n : ℤ) :
    boundary B (single (b, n) 1) = single (b, n + 1) 1 - single (b, n) 1 :=
  congrArg (· - single (b, n) 1)
    (Finsupp.mapDomain_single (f := fun p : B × ℤ => (p.1, p.2 + 1)) (a := (b, n)) (b := (1 : ℤ)))

theorem segment_zero (b : B) : segment b 0 = 0 :=
  Int.inductionOn'_self

theorem segment_succ_nonneg (b : B) {k : ℤ} (h : 0 ≤ k) :
    segment b (k + 1) = segment b k + single (b, k) 1 :=
  Int.inductionOn'_add_one h

theorem segment_pred_nonpos (b : B) {k : ℤ} (h : k ≤ 0) :
    segment b (k - 1) = segment b k - single (b, k - 1) 1 :=
  Int.inductionOn'_sub_one h

theorem boundary_segment (b : B) (n : ℤ) :
    boundary B (segment b n) = single (b, n) 1 - single (b, 0) 1 := by
  induction n using Int.inductionOn' with
  | b => exact 0
  | zero => rw [segment_zero, map_zero, sub_self]
  | succ k h ih =>
      rw [segment_succ_nonneg b h, map_add, ih, boundary_single, add_comm, sub_add_sub_cancel]
  | pred k h ih =>
      rw [segment_pred_nonpos b h, map_sub, ih, boundary_single, Int.sub_add_cancel,
        sub_sub_sub_cancel_left]

theorem segment_step (b : B) (k : ℤ) :
    segment b (k + 1) = segment b k + single (b, k) 1 :=
  (le_or_gt 0 k).elim (segment_succ_nonneg b) fun h =>
    let hp : segment b k = segment b (k + 1) - single (b, k) 1 := by
      simpa only [Int.add_sub_cancel] using segment_pred_nonpos b (Int.add_one_le_of_lt h)
    (sub_add_cancel _ _).symm.trans (congrArg (· + single (b, k) 1) hp.symm)

theorem homotopy_boundary (B : Type u) :
    (homotopy B).comp (boundary B) = LinearMap.id :=
  onBasis fun ⟨b, n⟩ => by
    rw [LinearMap.comp_apply, boundary_single, map_sub, homotopy_single, homotopy_single,
      segment_step b n, add_sub_cancel_left, LinearMap.id_apply]

/-- Telescoping along each orbit gives the identity minus the projection onto origins. -/
theorem boundary_homotopy (B : Type u) :
    (boundary B).comp (homotopy B) = LinearMap.id - (origin B).comp (project B) :=
  onBasis fun ⟨b, n⟩ => by
    simp [homotopy_single, boundary_segment, origin, project, lmapDomain_apply]

theorem project_origin (B : Type u) :
    (project B).comp (origin B) = LinearMap.id :=
  onBasis fun b => by simp [project, origin, lmapDomain_apply]

theorem project_single (b : B) (n : ℤ) :
    project B (single (b, n) 1) = single b 1 :=
  Finsupp.mapDomain_single (f := @Prod.fst B ℤ) (a := (b, n)) (b := (1 : ℤ))

theorem project_boundary (B : Type u) :
    (project B).comp (boundary B) = 0 :=
  onBasis fun ⟨b, n⟩ => by simp [boundary_single, project_single]

/-- Split exactness over the integers in fibre coordinates. -/
theorem shortExact (B : Type u) :
    Function.Injective (boundary B) ∧ Function.Exact (boundary B) (project B) ∧
    Function.Surjective (project B) :=
  ⟨Function.LeftInverse.injective (g := homotopy B)
      (fun x => LinearMap.congr_fun (homotopy_boundary B) x),
   fun x => ⟨fun hx => ⟨homotopy B x, calc
       boundary B (homotopy B x) = x - origin B (project B x) :=
         LinearMap.congr_fun (boundary_homotopy B) x
       _ = x - origin B 0 := congrArg (fun y => x - origin B y) hx
       _ = x - 0 := congrArg (x - ·) (map_zero (origin B))
       _ = x := sub_zero x⟩,
     fun ⟨u, h⟩ => (congrArg (project B) h.symm).trans
       (LinearMap.congr_fun (project_boundary B) u)⟩,
   fun y => ⟨origin B y, LinearMap.congr_fun (project_origin B) y⟩⟩

universe v

variable {X : Type v}

/-- Difference map for an arbitrary indexing set. -/
def difference (κ : X → X) : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ) :=
  lmapDomain ℤ ℤ κ - LinearMap.id

/-- Every map intertwining the two kinks commutes with the difference maps. -/
theorem difference_natural {Y : Type u} {κ : X → X} {κ' : Y → Y}
    {f : X → Y} (h : Function.Semiconj f κ κ') :
    (difference κ').comp (lmapDomain ℤ ℤ f) =
      (lmapDomain ℤ ℤ f).comp (difference κ) := by
  rw [difference, difference, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
    LinearMap.comp_id, ← lmapDomain_comp, ← lmapDomain_comp,
    show κ' ∘ f = f ∘ κ from (funext h).symm]

/-- Each fibre has an integral coordinate advanced by κ. -/
def FreeFibres (κ : X → X) (c : X → B) : Prop :=
  ∀ b, ∃ t : ℤ ≃ {x // c x = b}, ∀ n : ℤ, (t (n + 1)).val = κ (t n).val

private theorem transport (d : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)) (p : (X →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (e : (B × ℤ →₀ ℤ) ≃ₗ[ℤ] (X →₀ ℤ))
    (hd : ∀ u, d (e u) = e (boundary B u))
    (hp : ∀ u, p (e u) = project B u) :
    Function.Injective d ∧ Function.Exact d p ∧ Function.Surjective p :=
  let hs := shortExact B
  ⟨fun {x y} h =>
     let u := e.symm x
     let v := e.symm y
     let hu : d x = e (boundary B u) := (congrArg d (e.apply_symm_apply x).symm).trans (hd u)
     let hv : d y = e (boundary B v) := (congrArg d (e.apply_symm_apply y).symm).trans (hd v)
     let huv : u = v := hs.1 (e.injective (hu.symm.trans (h.trans hv)))
     e.symm.injective huv,
   e.surjective.forall.mpr fun x =>
     ⟨fun hx =>
        let h0 : project B x = 0 := (hp x).symm.trans hx
        let ⟨u, hu⟩ := (hs.2.1 x).mp h0
        ⟨e u, (hd u).trans (congrArg e hu)⟩,
      fun ⟨y, hy⟩ =>
        let ⟨u, hu⟩ := e.surjective y
        let hux : boundary B u = x := e.injective
          ((hd u).symm.trans ((congrArg d hu).trans hy))
        (hp x).trans ((hs.2.1 x).mpr ⟨u, hux⟩)⟩,
   fun y =>
     let ⟨u, hu⟩ := hs.2.2 y
     ⟨e u, (hp u).trans hu⟩⟩

/-- The short exact sequence in arbitrary coordinates. -/
theorem shortExact_of_freeFibres {κ : X → X} {c : X → B} (h : FreeFibres κ c) :
    Function.Injective (difference κ) ∧ Function.Exact (difference κ) (lmapDomain ℤ ℤ c) ∧
    Function.Surjective (lmapDomain ℤ ℤ c) :=
  let t (b : B) : ℤ ≃ {x // c x = b} := (h b).choose
  let e : B × ℤ ≃ X :=
    (Equiv.sigmaEquivProd B ℤ).symm.trans
      ((Equiv.sigmaCongrRight (β₁ := fun _ => ℤ) t).trans (Equiv.sigmaFiberEquiv c))
  let hs : Function.Semiconj e (fun p : B × ℤ => (p.1, p.2 + 1)) κ :=
    fun p => (h p.1).choose_spec p.2
  let hc : c ∘ e = Prod.fst := funext fun p => (t p.1 p.2).property
  let he : ∀ u : B × ℤ →₀ ℤ, Finsupp.domLCongr (R := ℤ) e u = lmapDomain ℤ ℤ e u :=
    fun u => equivMapDomain_eq_mapDomain e u
  transport _ _ (Finsupp.domLCongr e)
    (fun u => (congrArg (difference κ) (he u)).trans
      ((LinearMap.congr_fun (difference_natural hs) u).trans (he (boundary B u)).symm))
    (fun u => (congrArg (lmapDomain ℤ ℤ c) (he u)).trans
      (LinearMap.congr_fun ((lmapDomain_comp ℤ ℤ e c).symm.trans
        (congrArg (lmapDomain ℤ ℤ) hc)) u))

/-- The canonical identification with the kernel of fibrewise summation. -/
def kerEquiv {κ : X → X} {c : X → B} (h : FreeFibres κ c) :
    (X →₀ ℤ) ≃ₗ[ℤ] LinearMap.ker (lmapDomain ℤ ℤ c) :=
  let hs := shortExact_of_freeFibres h
  (LinearEquiv.ofInjective (difference κ) hs.1).trans
    (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hs.2.1).symm)

theorem kerEquiv_apply {κ : X → X} {c : X → B} (h : FreeFibres κ c) (u : X →₀ ℤ) :
    (kerEquiv h u).val = difference κ u := rfl

theorem kerEquiv_single {κ : X → X} {c : X → B} (h : FreeFibres κ c) (x : X) :
    (kerEquiv h (single x 1)).val = single (κ x) 1 - single x 1 :=
  congrArg (· - single x 1)
    (Finsupp.mapDomain_single (f := κ) (a := x) (b := (1 : ℤ)))

end Reconstruction.Fibres
