module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section

/-!
# The third derived subgroup and the square of the augmentation ideal

The group acts on the additive group of the rack ring. A label denotes
the group element acting as a right translation, so the labels in the
conjugation quandle are inverses of the elements of the class.
-/

namespace Reconstruction.Derived

open MonoidAlgebra Subgroup
open scoped commutatorElement

variable {G X : Type*} [Group G]

section Commutators

variable {B : Type*} [Group B]

/-- It suffices to check commutation on the generating labels. -/
theorem commuteLabels (tag : X → G) (gen : closure (Set.range tag) = ⊤)
    (f : G →* B) (b : B) (tested : ∀ x, Commute b (f (tag x))) (g : G) :
    Commute b (f g) :=
  have member : g ∈ closure (Set.range tag) := gen.symm ▸ (mem_top g)
  Subgroup.closure_induction (k := Set.range tag) (p := fun y _ => Commute b (f y))
    (fun _ ⟨x, e⟩ => e ▸ tested x)
    ((map_one f).symm ▸ Commute.one_right b)
    (fun a c _ _ p q => (map_mul f a c).symm ▸ p.mul_right q)
    (fun a _ p => (map_inv f a).symm ▸ p.inv_right)
    member

/-- All labels have the same image on the first augmentation quotient.
Thus the commutator subgroup acts trivially there. -/
theorem firstLayer (tag : X → G) (gen : closure (Set.range tag) = ⊤)
    (f : G →* B) (same : ∀ x y, f (tag x) = f (tag y)) :
    Subgroup.derivedSeries G 1 ≤ f.ker :=
  have commute : ∀ g h : G, Commute (f g) (f h) := fun g h =>
    commuteLabels tag gen f (f g)
      (fun x => (commuteLabels tag gen f (f (tag x))
        (fun y => (same x y) ▸ Commute.refl (f (tag x))) g).symm) h
  Subgroup.commutator_le.mpr fun g _ h _ => MonoidHom.mem_ker.mpr
    ((map_commutatorElement f g h).trans (commute g h).commutator_eq)

/-- Vanishing of an additive character of a subgroup on its derived subgroup. -/
private theorem hom_vanish {M : Type*} [AddCommGroup M]
    (H : Subgroup G) (d : G → M) (unit : d 1 = 0)
    (mul : ∀ g ∈ H, ∀ h ∈ H, d (g * h) = d g + d h) :
    ∀ g ∈ ⁅H, H⁆, d g = 0 :=
  let f : H →* Multiplicative M :=
    { toFun := fun g => Multiplicative.ofAdd (d g)
      map_one' := congrArg Multiplicative.ofAdd unit
      map_mul' := fun g h => congrArg Multiplicative.ofAdd (mul g g.property h h.property) }
  have le : ⁅H, H⁆ ≤ f.ker.map H.subtype := Subgroup.commutator_le.mpr fun g hg h hh =>
    let a : H := ⟨g, hg⟩
    let b : H := ⟨h, hh⟩
    Subgroup.mem_map.mpr ⟨⁅a, b⁆,
      MonoidHom.mem_ker.mpr ((map_commutatorElement f a b).trans
        (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _))),
      map_commutatorElement H.subtype a b⟩
  fun _ hg => Exists.elim (Subgroup.mem_map.mp (le hg)) fun _ e =>
    (congrArg d e.2.symm).trans (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp e.1))

end Commutators

section Ideal

variable {U B : Type*} [AddCommGroup U] [DistribMulAction G U] [Group B]

/-- Difference of two products in the action, before passing to the quotient. -/
private theorem action_diff (g h : G) (a : U) :
    (g * h) • a - a = (g • a - a) + (h • a - a) +
      (g • (h • a - a) - (h • a - a)) := by
  rw [mul_smul, smul_sub, add_assoc, add_sub_cancel, add_comm, sub_add_sub_cancel]

/-- Let `Δ` and `S` model the augmentation ideal and its square.
The action on the first quotient is `first`. Its kernel acts trivially
modulo `S` on `Δ`, and the images of the generating labels agree.
Every ideal `J` containing the image of `S` under `ρ` contains `n - 1`
for every element of the third derived subgroup. -/
theorem thirdDerived (tag : X → G) (gen : closure (Set.range tag) = ⊤)
    (a : X → U) (Δ S : AddSubgroup U)
    (difference : ∀ g : G, ∀ x, g • a x - a x ∈ Δ)
    (first : G →* B) (same : ∀ x y, first (tag x) = first (tag y))
    (kernel : ∀ g ∈ first.ker, ∀ v ∈ Δ, g • v - v ∈ S)
    (ρ : U →+ ℤ[G])
    (labels : ∀ x, ρ (a x) = single (tag x) 1)
    (equiv : ∀ g : G, ∀ x, ρ (g • a x) = single (g * tag x * g⁻¹) 1)
    (J : Ideal ℤ[G]) [J.IsTwoSided] (contains : ∀ v ∈ S, ρ v ∈ J) :
    ∀ n ∈ Subgroup.derivedSeries G 3, single n 1 - 1 ∈ J :=
  let π := Ideal.Quotient.mk J
  let f := (π.toMonoidHom.comp (MonoidAlgebra.of ℤ G)).toHomUnits
  let r := π.toAddMonoidHom.comp ρ
  have vanish : ∀ x : X, ∀ g ∈ Subgroup.derivedSeries G 2,
      r (g • a x - a x) = 0 := fun x =>
    hom_vanish (Subgroup.derivedSeries G 1) (fun g => r (g • a x - a x))
      (by simp)
      (fun g hg h _ =>
        have step : r (g • (h • a x - a x) - (h • a x - a x)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (contains _ (kernel g (firstLayer tag gen first same hg) _ (difference h x)))
        (congrArg r (action_diff g h (a x))).trans
          ((map_add r _ _).trans ((congrArg₂ (· + ·) (map_add r _ _) step).trans
            (add_zero _))))
  have central : ∀ g ∈ Subgroup.derivedSeries G 2, ∀ y, Commute (f g) (f y) :=
    fun g hg => commuteLabels tag gen f (f g) fun x =>
      have equal : r (g • a x) = r (a x) :=
        sub_eq_zero.mp ((map_sub r _ _).symm.trans (vanish x g hg))
      have conjugate : f (g * tag x * g⁻¹) = f (tag x) :=
        Units.ext ((congrArg π (equiv g x).symm).trans
          (equal.trans (congrArg π (labels x))))
      have eq : f g * f (tag x) * (f g)⁻¹ = f (tag x) := by
        simpa only [map_mul, map_inv] using conjugate
      mul_inv_eq_iff_eq_mul.mp eq
  have le : Subgroup.derivedSeries G 3 ≤ f.ker :=
    Subgroup.commutator_le.mpr fun g hg h _ => MonoidHom.mem_ker.mpr
      ((map_commutatorElement f g h).trans (central g hg h).commutator_eq)
  fun n hn => (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp
    (congrArg Units.val (MonoidHom.mem_ker.mp (le hn)))

/-- The version using the actual additive quotient `Δ / (Δ ∩ S)`.
For augmentation ideals `S = Δ²` is contained in `Δ`. -/
theorem thirdDerivedOfSquare (tag : X → G) (gen : closure (Set.range tag) = ⊤)
    (a : X → U) (Δ S : AddSubgroup U)
    (difference : ∀ g : G, ∀ x, g • a x - a x ∈ Δ)
    (stable : ∀ g : G, ∀ v ∈ Δ, g • v ∈ Δ)
    (stableS : ∀ g : G, ∀ v ∈ S, g • v ∈ S)
    (same : ∀ x y, ∀ v ∈ Δ, tag x • v - tag y • v ∈ S)
    (ρ : U →+ ℤ[G])
    (labels : ∀ x, ρ (a x) = single (tag x) 1)
    (equiv : ∀ g : G, ∀ x, ρ (g • a x) = single (g * tag x * g⁻¹) 1)
    (J : Ideal ℤ[G]) [J.IsTwoSided] (contains : ∀ v ∈ S, ρ v ∈ J) :
    ∀ n ∈ Subgroup.derivedSeries G 3, single n 1 - 1 ∈ J :=
  let N := S.comap Δ.subtype
  let act : G → (Δ →+ Δ) := fun g =>
    { toFun := fun v => ⟨g • v.val, stable g _ v.property⟩
      map_zero' := Subtype.ext (smul_zero g)
      map_add' := fun x y => Subtype.ext (smul_add g x.val y.val) }
  let onQ : G → (Δ ⧸ N →+ Δ ⧸ N) := fun g =>
    QuotientAddGroup.map N N (act g) (fun v hv => stableS g v.val hv)
  have oneQ : ∀ v, onQ 1 v = v := fun v => QuotientAddGroup.induction_on v fun x =>
    congrArg (QuotientAddGroup.mk (s := N))
      (show act 1 x = x from Subtype.ext (one_smul G x.val))
  have mulQ : ∀ g h : G, ∀ v, onQ (g * h) v = onQ g (onQ h v) :=
    fun g h v => QuotientAddGroup.induction_on v fun x =>
      congrArg (QuotientAddGroup.mk (s := N))
        (show act (g * h) x = act g (act h x) from Subtype.ext (mul_smul g h x.val))
  let perm : G → Equiv.Perm (Δ ⧸ N) := fun g =>
    { toFun := onQ g
      invFun := onQ g⁻¹
      left_inv := fun v => (mulQ g⁻¹ g v).symm.trans
        ((congrArg (fun k => onQ k v) (inv_mul_cancel g)).trans (oneQ v))
      right_inv := fun v => (mulQ g g⁻¹ v).symm.trans
        ((congrArg (fun k => onQ k v) (mul_inv_cancel g)).trans (oneQ v)) }
  let first : G →* Equiv.Perm (Δ ⧸ N) :=
    { toFun := perm
      map_one' := Equiv.Perm.ext oneQ
      map_mul' := fun g h => Equiv.Perm.ext (mulQ g h) }
  have agree : ∀ x y, first (tag x) = first (tag y) :=
    fun x y => Equiv.Perm.ext fun v => QuotientAddGroup.induction_on v fun w =>
      (QuotientAddGroup.eq_iff_sub_mem (N := N)
        (x := act (tag x) w) (y := act (tag y) w)).mpr (same x y w.val w.property)
  have kernel : ∀ g ∈ first.ker, ∀ v ∈ Δ, g • v - v ∈ S :=
    fun g hg v hv =>
      let w : Δ := ⟨v, hv⟩
      (QuotientAddGroup.eq_iff_sub_mem (N := N) (x := act g w) (y := w)).mp
        (Equiv.congr_fun (MonoidHom.mem_ker.mp hg) (QuotientAddGroup.mk (s := N) w))
  thirdDerived tag gen a Δ S difference first agree kernel ρ labels equiv J contains

end Ideal

section Orbits

variable [MulAction G X]

/-- Every orbit is infinite. We use the consequence of no mixed
identities that two nonidentity elements have noncommuting conjugates.
With an infinite-order element already in the normal subgroup, this
avoids introducing a separate derived word in eight variables. -/
theorem infiniteOrbits (H : Subgroup G) [H.Normal]
    (h : H) (inf : ¬ IsOfFinOrder (h : G))
    (separate : ∀ a b : G, a ≠ 1 → b ≠ 1 → ∃ g, ¬ Commute (g * b * g⁻¹) a)
    (tag : X → G) (nontrivial : ∀ x, tag x ≠ 1)
    (equiv : ∀ g : G, ∀ x, tag (g • x) = g * tag x * g⁻¹) (x : X) :
    Infinite (MulAction.orbit H x) :=
  not_finite_iff_infinite.mp fun _fin =>
    let Ω := MulAction.orbit H x
    let d := Nat.card (Equiv.Perm Ω)
    let f := MulAction.toPermHom H Ω
    have pos : 0 < d := Nat.card_pos
    have fixed : ∀ k : H, ((k : G) ^ d) • x = x := fun k =>
      have perm : f (k ^ d) = 1 := (map_pow f k d).trans pow_card_eq_one'
      let z : Ω := ⟨x, MulAction.mem_orbit_self x⟩
      have fix : ((↑(k ^ d) : G) • x) = x :=
        congrArg Subtype.val (Equiv.congr_fun perm z)
      (congrArg (· • x) (map_pow H.subtype k d).symm).trans fix
    have ne : (h : G) ^ d ≠ 1 := fun e => inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, pos, e⟩)
    Exists.elim (separate (tag x) ((h : G) ^ d) (nontrivial x) ne) fun g bad =>
      let k : H := ⟨g * (h : G) * g⁻¹, Subgroup.Normal.conj_mem _ h.property g⟩
      have power : g * (h : G) ^ d * g⁻¹ = (k : G) ^ d :=
        map_pow (MulAut.conj g) (h : G) d
      have same : (g * (h : G) ^ d * g⁻¹) • x = x :=
        (congrArg (· • x) power).trans (fixed k)
      bad (mul_inv_eq_iff_eq_mul.mp ((equiv _ x).symm.trans (congrArg tag same)))

/-- A fixed finite sum is zero for an action with infinite orbits. -/
theorem fixedZero (H : Subgroup G)
    (large : ∀ x : X, Infinite (MulAction.orbit H x))
    (v : X →₀ ℤ) (fixed : ∀ k : H, Finsupp.mapDomain (k • ·) v = v) : v = 0 :=
  Finsupp.ext fun x => Classical.byContradiction fun ne =>
    have inside : MulAction.orbit H x ⊆ (↑v.support : Set X) :=
      fun y e => Exists.elim (MulAction.mem_orbit_iff.mp e) fun k ek =>
        have same : v y = v x :=
          (congrArg v ek.symm).trans
            ((DFunLike.congr_fun (fixed k).symm (k • x)).trans
              (Finsupp.mapDomain_apply_of_injective (MulAction.injective k) v x))
        Finsupp.mem_support_iff.mpr (fun zero => ne (same.symm.trans zero))
    (not_finite_iff_infinite.mpr (large x)) (v.support.finite_toSet.subset inside).to_subtype

end Orbits

section TwoSided

/-- Stability under conjugation makes the left ideal generated by a
set of group-ring elements into a two-sided ideal. -/
theorem spanTwoSided (S : Set ℤ[G])
    (stable : ∀ g : G, ∀ a ∈ S, single g 1 * a * single g⁻¹ 1 ∈ S) :
    (Ideal.span S).IsTwoSided :=
  let J := Ideal.span S
  have move : ∀ a ∈ S, ∀ b : ℤ[G], a * b ∈ J := fun a ha b =>
    MonoidAlgebra.induction_linear (motive := fun c => a * c ∈ J) b
      ((mul_zero a).symm ▸ J.zero_mem)
      (fun x y p q => (mul_add a x y).symm ▸ J.add_mem p q)
      (fun g r =>
        let w := single g⁻¹ 1 * a * single g 1
        have hw : w ∈ S := by simpa only [inv_inv] using stable g⁻¹ a ha
        have cancel : single g (1 : ℤ) * single g⁻¹ 1 = 1 :=
          ((map_mul (MonoidAlgebra.of ℤ G) g g⁻¹).symm.trans
            ((congrArg (MonoidAlgebra.of ℤ G) (mul_inv_cancel g)).trans (map_one _)))
        have moveOne : single g 1 * w = a * single g 1 :=
          calc
            _ = single g 1 * (single g⁻¹ 1 * a) * single g 1 :=
              (mul_assoc _ _ _).symm
            _ = _ := by rw [← mul_assoc, cancel, one_mul]
        have basis : single g r = r • single g (1 : ℤ) := by
          simp [MonoidAlgebra.smul_single]
        have equal : single g r * w = a * single g r :=
          calc
            _ = (r • single g (1 : ℤ)) * w := congrArg (· * w) basis
            _ = r • (single g (1 : ℤ) * w) :=
              map_zsmul (AddMonoidHom.mulRight w) r _
            _ = r • (a * single g 1) := congrArg (r • ·) moveOne
            _ = a * (r • single g (1 : ℤ)) :=
              (map_zsmul (AddMonoidHom.mulLeft a) r _).symm
            _ = _ := congrArg (a * ·) basis.symm
        equal ▸ J.mul_mem_left (single g r) (Ideal.subset_span hw))
  ⟨fun {_} b member =>
    Submodule.span_induction (R := ℤ[G]) (s := S) (p := fun v _ => v * b ∈ J)
      (fun a ha => move a ha b)
      ((zero_mul b).symm ▸ J.zero_mem)
      (fun a c _ _ p q => (add_mul a c b).symm ▸ J.add_mem p q)
      (fun a c _ p => show (a * c) * b ∈ J from
        (mul_assoc a c b).symm ▸ J.mul_mem_left a p) member⟩

end TwoSided

section MixedIdentities

universe u

/-- One-variable words with constants in a group. -/
inductive Word (A : Type u) where
  | variableLetter : Word A
  | constant : A → Word A
  | product : Word A → Word A → Word A
  | inverse : Word A → Word A

/-- Evaluate a word after mapping its constants to a group `B`. -/
def Word.eval {A B : Type u} [Group A] [Group B] (f : A →* B) (b : B) : Word A → B
  | .variableLetter => b
  | .constant a => f a
  | .product x y => x.eval f b * y.eval f b
  | .inverse x => (x.eval f b)⁻¹

/-- The universal-property formulation of the absence of one-variable
mixed identities. A word valid at all substitutions in `A` is valid
after any homomorphism on the constants and any substitution. -/
def NoMixedIdentities (A : Type u) [Group A] : Prop :=
  ∀ w : Word A, (∀ a, w.eval (MonoidHom.id A) a = 1) →
    ∀ (B : Type u) [Group B] (f : A →* B) (b : B), w.eval f b = 1

variable {A : Type u} [Group A]

/-- Adjoin a fixed element to the regular permutation action. -/
private def extended (A : Type u) [Group A] : A →* Equiv.Perm (Option A) where
  toFun g := (Equiv.mulLeft g).optionCongr
  map_one' := Equiv.ext fun
    | none => rfl
    | some a => congrArg some (one_mul a)
  map_mul' g h := Equiv.ext fun
    | none => rfl
    | some a => congrArg some (mul_assoc g h a)

open scoped Classical in
private theorem swapWitness (a b : A) (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ t : Equiv.Perm (Option A), ¬ Commute (t * extended A b * t⁻¹) (extended A a) :=
  let t := Equiv.swap (none : Option A) (some 1)
  let s := t * extended A b * t⁻¹
  have act : s none = some b :=
    have first : t⁻¹ none = some 1 := (Equiv.congr_fun (Equiv.swap_inv _ _) none).trans
      (Equiv.swap_apply_left _ _)
    have second : extended A b (some 1) = some b := congrArg some (mul_one b)
    have last : t (some b) = some b :=
      Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none b) (fun e => hb (Option.some.inj e))
    (congrArg (fun x => t (extended A b x)) first).trans ((congrArg t second).trans last)
  ⟨t, fun comm =>
    have eq : s none = extended A a (s none) := Equiv.congr_fun comm.eq none
    have e : some b = some (a * b) :=
      act.symm.trans (eq.trans (congrArg (extended A a) act))
    ha (mul_right_cancel ((Option.some.inj e).symm.trans (one_mul b).symm))⟩

/-- The only one-variable mixed identity needed for the orbit argument
would say that every conjugate of one constant commutes with the other. -/
theorem separate (free : NoMixedIdentities A) (a b : A) (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ g, ¬ Commute (g * b * g⁻¹) a :=
  Classical.byContradiction fun no =>
    let z := Word.variableLetter (A := A)
    let c := Word.product (.product z (.constant b)) (.inverse z)
    let w := Word.product (.product (.product c (.constant a)) (.inverse c))
      (.inverse (.constant a))
    have valid : ∀ g, w.eval (MonoidHom.id A) g = 1 := fun g =>
      (show Commute (g * b * g⁻¹) a from Classical.byContradiction fun bad =>
        no ⟨g, bad⟩).commutator_eq
    Exists.elim (swapWitness a b ha hb) fun t bad =>
      bad (commutatorElement_eq_one_iff_commute.mp
        (free w valid (Equiv.Perm (Option A)) (extended A) t))

end MixedIdentities

section Consequences

variable {U : Type*} [AddCommGroup U]

/-- Membership of `n - 1` in the left ideal generated by the image of
the square, with two-sidedness deduced from equivariance. -/
theorem differenceInSpan [DistribMulAction G U]
    (tag : X → G) (gen : closure (Set.range tag) = ⊤)
    (a : X → U) (Δ S : AddSubgroup U)
    (difference : ∀ g : G, ∀ x, g • a x - a x ∈ Δ)
    (stable : ∀ g : G, ∀ v ∈ Δ, g • v ∈ Δ)
    (stableS : ∀ g : G, ∀ v ∈ S, g • v ∈ S)
    (same : ∀ x y, ∀ v ∈ Δ, tag x • v - tag y • v ∈ S)
    (ρ : U →+ ℤ[G]) (labels : ∀ x, ρ (a x) = single (tag x) 1)
    (conjugate : ∀ g : G, ∀ v, ρ (g • v) = single g 1 * ρ v * single g⁻¹ 1) :
    ∀ n ∈ Subgroup.derivedSeries G 3, single n 1 - 1 ∈ Ideal.span (ρ '' (S : Set U)) :=
  have _two : (Ideal.span (ρ '' (S : Set U))).IsTwoSided :=
    spanTwoSided _ fun g _ ⟨v, hv, e⟩ =>
      ⟨g • v, stableS g v hv, (conjugate g v).trans
        (congrArg (fun z => single g 1 * z * single g⁻¹ 1) e)⟩
  have equiv : ∀ g : G, ∀ x, ρ (g • a x) = single (g * tag x * g⁻¹) 1 :=
    fun g x => by rw [conjugate, labels, single_mul_single, single_mul_single, one_mul, one_mul]
  thirdDerivedOfSquare tag gen a Δ S difference stable stableS same ρ labels equiv
    (Ideal.span (ρ '' (S : Set U))) (fun v hv => Ideal.subset_span ⟨v, hv, rfl⟩)

/-- A vector killed by the given operators is killed by the entire
left ideal that they generate. -/
theorem killedBySpan (act : ℤ[G] →+* AddMonoid.End U)
    (S : Set ℤ[G]) (u : U) (zero : ∀ a ∈ S, act a u = 0)
    (v : ℤ[G]) (mem : v ∈ Ideal.span S) : act v u = 0 :=
  Submodule.span_induction (R := ℤ[G]) (s := S) (p := fun a _ => act a u = 0)
    zero (DFunLike.congr_fun (map_zero act) u)
    (fun x y _ _ p q => (DFunLike.congr_fun (map_add act x y) u).trans
      ((congrArg₂ (· + ·) p q).trans (zero_add _)))
    (fun x y _ p => (DFunLike.congr_fun (map_mul act x y) u).trans
      ((congrArg (act x) p).trans (map_zero _))) mem

/-- The left annihilator step. The additive embedding `coeff` records
the coefficients of vectors on the original basis. -/
theorem annihilatorZero [MulAction G X] (free : NoMixedIdentities G)
    (h : Subgroup.derivedSeries G 3) (inf : ¬ IsOfFinOrder (h : G))
    (tag : X → G) (nontrivial : ∀ x, tag x ≠ 1)
    (equiv : ∀ g : G, ∀ x, tag (g • x) = g * tag x * g⁻¹)
    (act : ℤ[G] →+* AddMonoid.End U)
    (coeff : U →+ (X →₀ ℤ)) (inj : Function.Injective coeff)
    (permute : ∀ g : G, ∀ v, coeff (act (single g 1) v) =
      Finsupp.mapDomain (g • ·) (coeff v))
    (S : Set ℤ[G])
    (derived : ∀ n ∈ Subgroup.derivedSeries G 3, single n 1 - 1 ∈ Ideal.span S)
    (u : U) (zero : ∀ a ∈ S, act a u = 0) : u = 0 :=
  have fixed : ∀ k : Subgroup.derivedSeries G 3,
      Finsupp.mapDomain (k • ·) (coeff u) = coeff u := fun k =>
    have op : act (single (k : G) 1 - 1) = act (single (k : G) 1) - 1 :=
      (map_sub act _ _).trans (congrArg (act (single (k : G) 1) - ·) (map_one act))
    have fix : act (single (k : G) 1) u = u :=
      sub_eq_zero.mp ((DFunLike.congr_fun op.symm u).trans
        (killedBySpan act S u zero _ (derived k k.property)))
    (permute k u).symm.trans (congrArg coeff fix)
  inj ((fixedZero _ (infiniteOrbits _ h inf (separate free) tag nontrivial equiv)
    (coeff u) fixed).trans (map_zero coeff).symm)

end Consequences

end Reconstruction.Derived
