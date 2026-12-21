module

public import Reconstruction.RackRing
public import Reconstruction.GroupRingOperators

@[expose] public section

/-!
# Recognition for labelled racks

This combines the group-ring operator argument and descent on the
actual integral augmentation ideal. The input data isolate the group
action and the separation and vanishing statements used in the paper.
The theorem for bijections is conditional on precisely these inputs.
-/

namespace Reconstruction.Labelled

noncomputable section

open Recognition Operators Function MonoidAlgebra TensorProduct

variable {X Y G : Type*} [Mul X] [Mul Y] [RightRack X] [RightRack Y] [Group G]

/-- The label `tag x` acts by right translation. For knot quandles it
is the inverse of the conjugate meridian. -/
structure Data (X G : Type*) [Mul X] [RightRack X] [Group G] where
  tag : X → G
  act : ℤ[G] →+* AddMonoid.End (Δ X)
  shift_eq : ∀ x, act (single (tag x) 1) = (R x).toAddMonoidHom
  mul : ∀ g : G, ∀ p q, act (single g 1) (p * q) =
      act (single g 1) p * act (single g 1) q
  Φ : ℤ[G] ⊗[ℤ] ℤ[G] →+ (Δ X → Δ X → Δ X)
  inj : Injective Φ
  eval : ∀ u v : ℤ[G], ∀ p q, Φ (u ⊗ₜ[ℤ] v) p q = act u p * act v q
  H : Subgroup G
  large : ∀ K : Subgroup H, IsCyclic K → ¬Finite (H ⧸ K)
  h : H
  inf : ¬ IsOfFinOrder (h : G)
  fixed : ∀ x : Δ X, (∀ k : H, act (single (k : G) 1) x = x) → x = 0
  left : ∀ k : H, act (δ (k : G)) ∈ leftProducts act.range
  right : ∀ k : H, act (δ (k : G)) ∈ rightProducts act.range

variable (D : Data X G)

/-- The extension of the label map is an additive map of permutation modules. -/
def project : ZR X →+ ℤ[G] where
  toFun := mapDomain D.tag
  map_zero' := mapDomain_zero D.tag
  map_add' := mapDomain_add D.tag

/-- On the augmentation ideal the label map represents right multiplication. -/
theorem represents (v : Δ X) : D.act (project D v.val) = rho v :=
  let F : Δ X →+ AddMonoid.End (Δ X) :=
    (D.act.toAddMonoidHom.comp (project D)).comp (delta X).toAddSubgroup.subtype
  have eq : ∀ i j, F (d i j) = rho (d i j) := fun i j =>
    have onBasis : ∀ x : X, D.act (project D (a x)) = (R x).toAddMonoidHom := fun x =>
      (congrArg D.act (mapDomain_single (f := D.tag) (a := x) (r := (1 : ℤ)))).trans
        (D.shift_eq x)
    have step : D.act (project D (a i - a j)) =
        D.act (project D (a i)) - D.act (project D (a j)) :=
      map_sub (D.act.toAddMonoidHom.comp (project D)) _ _
    step.trans ((congrArg₂ (· - ·) (onBasis i) (onBasis j)).trans
      (AddMonoidHom.ext (R_diff i j)))
  AddMonoidHom.eqOn_closure (f := F) (g := AddMonoidHom.mul.flip)
    (s := {z : Δ X | ∃ i j, d i j = z})
    (fun {_} hz => Exists.elim hz fun i hi => Exists.elim hi fun j hj => hj ▸ eq i j)
    ((span_d (X := X)).symm ▸ AddSubgroup.mem_top v)

theorem Data.expand (v : Δ X) : ∃ b : ℤ[G], rho v = D.act b ∧
    ∀ g, b.coeff g ≠ 0 → g ∈ Set.range D.tag :=
  ⟨project D v.val, (represents D v).symm, fun g ne =>
    Classical.byContradiction fun h =>
      ne (Finsupp.mapDomain_of_notMem_range v.val.coeff g h)⟩

include D in
/-- The left annihilator condition follows from the vanishing of invariants. -/
theorem regular : Descent.LeftRegularSquare (Δ X) :=
  fun b hb => D.fixed b fun k =>
    have zero : ∀ a ∈ leftProducts D.act.range, a b = 0 := fun _ ha =>
      AddSubgroup.closure_induction
        (k := {u | ∃ a ∈ D.act.range, ∃ q v : Δ X, u = a * rho (q * v)}) (p := fun a _ => a b = 0)
        (fun _ ⟨a, _, q, v, e⟩ =>
          (congrArg (fun z : AddMonoid.End (Δ X) => z b) e).trans
            ((congrArg a (hb q v)).trans (map_zero a)))
        rfl
        (fun _ _ _ _ hx hy => (congrArg₂ (· + ·) hx hy).trans (zero_add _))
        (fun _ _ hx => (congrArg Neg.neg hx).trans neg_zero) ha
    have e : D.act (δ (k : G)) = D.act (single (k : G) 1) - 1 :=
      (map_sub D.act _ _).trans (congrArg (D.act (single (k : G) 1) - ·) (map_one D.act))
    sub_eq_zero.mp ((DFunLike.congr_fun e.symm b).trans (zero _ (D.left k)))

omit [RightRack X] in
/-- Fixing the second index still gives a spanning family after descent. -/
theorem span (f : Δ Y →ₙ+* Δ X) (hf : Surjective f) (j : Y) :
    ∀ v, v ∈ AddSubgroup.closure (Set.range fun i => f (d i j)) :=
  let L := AddSubgroup.closure (Set.range fun i => f (d i j))
  have mem : ∀ i, f (d i j) ∈ L := fun i =>
    AddSubgroup.subset_closure (Set.mem_range_self i)
  have gen : AddSubgroup.closure {z : Δ Y | ∃ i k, d i k = z} ≤
      L.comap f.toAddMonoidHom :=
    (AddSubgroup.closure_le _).mpr fun _ ⟨i, k, e⟩ =>
      have sub : d i k = d i j - d k j :=
        Subtype.ext (sub_sub_sub_cancel_right _ _ _).symm
      show f _ ∈ L from (e.symm.trans sub) ▸
        (show f (d i j - d k j) ∈ L from (map_sub f _ _).symm ▸ L.sub_mem (mem i) (mem k))
  hf.forall.mpr fun x => gen ((span_d (X := Y)).symm ▸ AddSubgroup.mem_top x)

/-- A nonconstant label family gives a nonzero right multiplication. -/
theorem witness (ht : ∃ x y, D.tag x ≠ D.tag y) : ∃ p v : Δ X, p * v ≠ 0 :=
  Exists.elim ht fun x hx => Exists.elim hx fun y hxy =>
    have ne : (R x).toAddMonoidHom ≠ (R y).toAddMonoidHom := fun e =>
      hxy (single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0)
        (Operators.faithful D.act D.Φ D.inj D.eval
          ((D.shift_eq x).trans (e.trans (D.shift_eq y).symm))))
    Classical.byContradiction fun h => ne (AddMonoidHom.ext fun p =>
      sub_eq_zero.mp ((R_diff x y p).trans
        (Classical.byContradiction fun hn => h ⟨p, d x y, hn⟩)))

omit [RightRack X] in
theorem different (f : Δ Y →ₙ+* Δ X) (hf : Surjective f)
    (T : Y → Δ X →ₙ+* Δ X)
    (e : ∀ i j p, T i p - T j p = p * f (d i j))
    (nz : ∃ p v : Δ X, p * v ≠ 0) :
    ∀ i, ∃ j, (T i).toAddMonoidHom ≠ (T j).toAddMonoidHom :=
  fun i => Classical.byContradiction fun h =>
    Exists.elim nz fun p hp => Exists.elim hp fun v hv =>
      have gen : AddSubgroup.closure (Set.range fun j => f (d j i)) ≤
          (AddMonoidHom.mulLeft p).ker :=
        (AddSubgroup.closure_le _).mpr fun _ ⟨j, eq⟩ =>
          have he : (T j).toAddMonoidHom = (T i).toAddMonoidHom :=
            Classical.byContradiction fun nn => h ⟨j, Ne.symm nn⟩
          (congrArg (p * ·) eq.symm).trans
            ((e j i p).symm.trans (sub_eq_zero.mpr (DFunLike.congr_fun he p)))
      hv (gen (span f hf i v))

/-- Recognition for a labelled rack, even when several elements have
the same label. The source of the surjection is arbitrary. -/
theorem recognized (ht : ∃ x y, D.tag x ≠ D.tag y) : Recognized X Y :=
  fun f hf T hT =>
    let U : Y → AddMonoid.End (Δ X) := fun i => (T i).toAddMonoidHom
    have nz := witness D ht
    have diff : ∀ i j, U i - U j = rho (f (d i j)) :=
      fun i j => AddMonoidHom.ext (hT.diff i j)
    have pert : ∀ i j, U j + rho (f (d i j)) = U i := fun i j =>
      (congrArg (U j + ·) (diff i j).symm).trans (add_sub_cancel _ _)
    have ne : ∀ i, U i ≠ 0 := fun i h0 =>
      Exists.elim nz fun p hp => Exists.elim hp fun v hv =>
        Exists.elim (hT.onto i (p * v)) fun a he =>
          hv (he.symm.trans (DFunLike.congr_fun h0 a))
    have range : ∀ v, rho v ∈ D.act.range := fun v =>
      Exists.elim (D.expand v) fun b hb => ⟨b, hb.1.symm⟩
    have basis : ∀ j, ∃ g : G, U j = D.act (single g 1) := fun j =>
      Operators.recognizeOperator D.H D.large D.h D.inf D.act D.fixed D.left D.right
        D.mul D.Φ D.inj D.eval (U j) (ne j) _ (span f hf j) range (map_mul (T j))
          (fun _ ⟨i, e⟩ =>
            have u : U j + rho _ = U i := e ▸ pert i j
            u.symm ▸ (show ∀ x y, U i (x * y) = U i x * U i y from map_mul (T i)))
    have supp : ∀ i j, ∃ v, U i - U j = D.act v ∧ ∀ g, v.coeff g ≠ 0 → g ∈ Set.range D.tag :=
      fun i j => Exists.elim (D.expand (f (d i j))) fun v hv =>
        ⟨v, (diff i j).trans hv.1, hv.2⟩
    fun i =>
      Exists.elim (Operators.recognizeTranslations D.act (Operators.faithful D.act D.Φ D.inj D.eval)
        (Set.range D.tag) U basis (different f hf T hT.diff nz) supp i) fun _ hg =>
          Exists.elim hg.1 fun x hx =>
            ⟨x, NonUnitalRingHom.ext fun p => DFunLike.congr_fun
              (hg.2.trans ((congrArg (fun z => D.act (single z 1)) hx.symm).trans (D.shift_eq x))) p⟩

theorem rightRegular (ht : Injective D.tag) : RightRegular X :=
  fun v hv =>
    have zero : D.act (project D v.val) = 0 :=
      (represents D v).trans (AddMonoidHom.ext hv)
    have hz : project D v.val = project D 0 :=
      Operators.faithful D.act D.Φ D.inj D.eval
        (zero.trans (map_zero (D.act.toAddMonoidHom.comp (project D))).symm)
    Subtype.ext (mapDomain_injective ht hz)

/-- The map on ring isomorphisms is recovered from the action data. -/
theorem reconstruction (ht : Injective D.tag) (hne : ∃ x y, D.tag x ≠ D.tag y) :
    (Bijective (extendSurj (Y := Y) (X := X)) ∧ Bijective (restrictSurj (Y := Y) (X := X))) ∧
    (Bijective (extendIso (Y := Y) (X := X)) ∧ Bijective (restrictIso (Y := Y) (X := X))) :=
  ⟨surjections (regular D) (rightRegular D ht) (recognized D hne),
   isomorphisms (regular D) (rightRegular D ht) (recognized D hne)⟩

end
end Reconstruction.Labelled
