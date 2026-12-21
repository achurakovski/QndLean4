module

public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.Perm.Option

@[expose] public section

/-!
# Products in two variables

For an equivariantly labelled rack, write `x * y = tag y • x`. We
separate all four products attached to each pair of group elements in
a finite family, then evaluate the tensor action on differences.
The witnesses are explicit permutations. The group-theoretic hypothesis
is the universal-property form of the absence of mixed identities.
-/

open MonoidAlgebra
open scoped TensorProduct

namespace Reconstruction.Separation

noncomputable section

open scoped Classical
universe u

section Words

/-- A group word with constants in `G` and variables indexed by `V`. -/
inductive Word (G : Type u) (V : Type) where
  | constant : G → Word G V
  | letter : V → Word G V
  | product : Word G V → Word G V → Word G V
  | inverse : Word G V → Word G V

variable {G : Type u} [Group G] {V : Type} {A : Type u} [Group A]

/-- Evaluation allows the constants to act in another group. -/
def Word.eval (c : G →* A) (f : V → A) : Word G V → A
  | .constant g => c g
  | .letter i => f i
  | .product a b => a.eval c f * b.eval c f
  | .inverse a => (a.eval c f)⁻¹

/-- Semantic statement of the absence of nontrivial mixed identities.
The auxiliary group gives a witness that a word is nontrivial. -/
def NoMixedIdentities (G : Type u) [Group G] : Prop :=
  ∀ (V : Type) [Finite V] (w : Word G V) (A : Type u) [Group A] (c : G →* A)
    (f : V → A), w.eval c f ≠ 1 → ∃ d : V → G, w.eval (MonoidHom.id G) d ≠ 1

private def conjWord (z a : Word G V) : Word G V :=
  .product (.product z a) (.inverse z)

private def part (m g : G) (v : V) : Word G V :=
  conjWord (.constant g) (conjWord (.letter v) (.constant m))

private def productWord (m : G) (p : G × G) (i j : Bool) : Word G (Bool ⊕ Bool) :=
  conjWord (part m p.2 (.inr j)) (part m p.1 (.inl i))

end Words

section Witness

/-- The two last coordinates of an output record the two constants
from the operator pair. The first two coordinates record the choices
of terms of the two differences. -/
private inductive Probe (G : Type u) where
  | origin
  | middle (i : Bool) (x : G)
  | output (i j : Bool) (x y : G)

open Probe

variable {G : Type u} [Group G]

private def shift (g : G) : Probe G → Probe G
  | .origin => .origin
  | .middle i x => .middle i (g * x)
  | .output i j x y => .output i j x (g * y)

private def constants (G : Type u) [Group G] : G →* Equiv.Perm (Probe G) where
  toFun g := {
    toFun := shift g
    invFun := shift g⁻¹
    left_inv := fun z => by cases z <;> simp [shift]
    right_inv := fun z => by cases z <;> simp [shift] }
  map_one' := Equiv.ext fun z => by
    change shift (1 : G) z = z
    cases z <;> simp [shift]
  map_mul' g h := Equiv.ext fun z => by
    change shift (g * h) z = shift g (shift h z)
    cases z <;> simp [shift, mul_assoc]

private def first (i : Bool) : Equiv.Perm (Probe G) :=
  Equiv.swap .origin (.middle i 1)

private def switch (j : Bool) : Probe G → Probe G
  | .origin => .origin
  | .middle i x => .output i j x 1
  | .output i k x y => if k = j ∧ y = 1 then .middle i x else .output i k x y

private theorem switch_twice (j : Bool) : Function.Involutive (switch (G := G) j)
  | .origin => rfl
  | .middle i x => by simp [switch]
  | .output i k x y =>
    if h : k = j ∧ y = 1 then by simp [switch, h.1, h.2]
    else by simp [switch, h]

private def second (j : Bool) : Equiv.Perm (Probe G) :=
  ⟨switch j, switch j, switch_twice j, switch_twice j⟩

private def assignment : Bool ⊕ Bool → Equiv.Perm (Probe G) := Sum.elim first second

private theorem first_value (m : G) (hm : m ≠ 1) (g : G) (i : Bool) :
    (part m g (Sum.inl (β := Bool) i)).eval (constants G) assignment origin =
      middle i (g * m) := by
  change shift g (first i (shift m ((first i)⁻¹ (shift g⁻¹ origin)))) = _
  simp [first, Equiv.Perm.inv_def, Equiv.symm_swap, shift, Equiv.swap_apply_def, hm]

private theorem second_origin (m h : G) (j : Bool) :
    (part m h (Sum.inr (α := Bool) j)).eval (constants G) assignment origin = origin := rfl

private theorem second_value (m : G) (hm : m ≠ 1) (h : G) (i j : Bool) (x : G) :
    (part m h (Sum.inr (α := Bool) j)).eval (constants G) assignment (middle i x) =
      output i j (h⁻¹ * x) (h * m) := by
  change shift h (switch j (shift m (switch j (shift h⁻¹ (middle i x))))) = _
  simp [shift, switch, hm]

private theorem product_value (m : G) (hm : m ≠ 1) (p : G × G) (i j : Bool) :
    (productWord m p i j).eval (constants G) assignment origin =
      output i j (p.2⁻¹ * (p.1 * m)) (p.2 * m) :=
  let u := (part m p.2 (Sum.inr (α := Bool) j)).eval (constants G) assignment
  let v := (part m p.1 (Sum.inl (β := Bool) i)).eval (constants G) assignment
  have inv : u⁻¹ origin = origin :=
    (congrArg (fun z => u⁻¹ z) (second_origin m p.2 j).symm).trans (u.symm_apply_apply _)
  show u (v (u⁻¹ origin)) = _ from
    (congrArg (fun z => u (v z)) inv).trans ((congrArg u (first_value m hm p.1 i)).trans
      (second_value m hm p.2 i j (p.1 * m)))

private theorem product_distinct (m : G) (hm : m ≠ 1) (p q : G × G) (i j k l : Bool)
    (e : (productWord m p i j).eval (constants G) assignment =
      (productWord m q k l).eval (constants G) assignment) :
    p = q ∧ i = k ∧ j = l :=
  have test := (product_value m hm p i j).symm.trans
    ((congrArg (fun u : Equiv.Perm (Probe G) => u origin) e).trans
      (product_value m hm q k l))
  have eq := Probe.output.inj test
  have snd : p.2 = q.2 := mul_right_cancel eq.2.2.2
  have fst : p.1 = q.1 := mul_right_cancel (mul_left_cancel
    ((congrArg (fun h => h⁻¹ * (p.1 * m)) snd.symm).trans eq.2.2.1))
  ⟨Prod.ext fst snd, eq.1, eq.2.1⟩

end Witness

section Simultaneous

/-- Finite systems of inequations in the same variables. -/
def Simultaneous (G : Type u) [Group G] : Prop :=
  ∀ (I : Type u) (P : Finset I) (V : Type) [Finite V] (w : I → Word G V)
    (A : Type u) [Group A] (c : G →* A) (f : V → A),
    (∀ i ∈ P, (w i).eval c f ≠ 1) →
    ∃ d : V → G, ∀ i ∈ P, (w i).eval (MonoidHom.id G) d ≠ 1

variable {G : Type u} [Group G] {V : Type} {A : Type u} [Group A]

private def liftWord : Word G V → Word G (Option V)
  | .constant g => .constant g
  | .letter i => .letter (some i)
  | .product a b => .product (liftWord a) (liftWord b)
  | .inverse a => .inverse (liftWord a)

private theorem liftEval {B : Type u} [Group B] (c : G →* A) (f : V → A)
    (r : A →* B) (e : Option V → B) (h : ∀ i, e (some i) = r (f i)) :
    ∀ w : Word G V, (liftWord w).eval (r.comp c) e = r (w.eval c f)
  | .constant _ => rfl
  | .letter i => h i
  | .product a b => (congrArg₂ (· * ·) (liftEval c f r e h a) (liftEval c f r e h b)).trans
      (map_mul r _ _).symm
  | .inverse a => (congrArg Inv.inv (liftEval c f r e h a)).trans (map_inv r _).symm

private def combine (a b : Word G V) : Word G (Option V) :=
  let v := conjWord (.letter none) (liftWord b)
  .product (.product v (liftWord a)) (.inverse (.product (liftWord a) v))

private theorem combineEval (a b : Word G V) (c : G →* A) (f : Option V → A) :
    (combine a b).eval c f ≠ 1 ↔
    (f none * (liftWord b).eval c f * (f none)⁻¹) * (liftWord a).eval c f ≠
      (liftWord a).eval c f * (f none * (liftWord b).eval c f * (f none)⁻¹) :=
  not_congr mul_inv_eq_one

private theorem combineElim (a b : Word G V) (f : Option V → G)
    (ne : (combine a b).eval (MonoidHom.id G) f ≠ 1) :
    a.eval (MonoidHom.id G) (f ∘ some) ≠ 1 ∧ b.eval (MonoidHom.id G) (f ∘ some) ≠ 1 :=
  have eval : ∀ w : Word G V, (liftWord w).eval (MonoidHom.id G) f =
      w.eval (MonoidHom.id G) (f ∘ some) :=
    liftEval (MonoidHom.id G) (f ∘ some) (MonoidHom.id G) f (fun _ => rfl)
  have diff := (combineEval a b _ f).mp ne
  ⟨fun e => diff (by simp [eval, e]), fun e => diff (by simp [eval, e])⟩

private def extend (A : Type u) [Group A] : A →* Equiv.Perm (Option A) where
  toFun g := (Equiv.mulLeft g).optionCongr
  map_one' := Equiv.ext fun
    | none => rfl
    | some a => congrArg some (one_mul a)
  map_mul' g h := Equiv.ext fun
    | none => rfl
    | some a => congrArg some (mul_assoc g h a)

private theorem extend_nontrivial {x : A} (h : x ≠ 1) : extend A x ≠ 1 := fun e =>
  h ((mul_one x).symm.trans (Option.some.inj (Equiv.congr_fun e (some 1))))

private theorem swap_diff (a b : A) (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ t : Equiv.Perm (Option A),
      (t * extend A b * t⁻¹) * extend A a ≠ extend A a * (t * extend A b * t⁻¹) :=
  let t := Equiv.swap (none : Option A) (some 1)
  let s := t * extend A b * t⁻¹
  have act : s none = some b :=
    have first : t⁻¹ none = some 1 := (Equiv.congr_fun (Equiv.swap_inv _ _) none).trans
      (Equiv.swap_apply_left _ _)
    have second : extend A b (some 1) = some b := congrArg some (mul_one b)
    have last : t (some b) = some b :=
      Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none b) (fun e => hb (Option.some.inj e))
    (congrArg (fun x => t (extend A b x)) first).trans ((congrArg t second).trans last)
  ⟨t, fun comm =>
    have eq : s none = extend A a (s none) := Equiv.congr_fun comm none
    have e : some b = some (a * b) :=
      act.symm.trans (eq.trans (congrArg (extend A a) act))
    ha (mul_right_cancel ((Option.some.inj e).symm.trans (one_mul b).symm))⟩

/-- Adjoining a fresh variable and taking a commutator allows one
inequality to encode two. Iteration leaves a single mixed word. -/
theorem simultaneous (free : NoMixedIdentities G) : Simultaneous G :=
  fun I P => Finset.induction_on
    (motive := fun Q => ∀ (V : Type) [Finite V] (w : I → Word G V)
      (A : Type u) [Group A] (c : G →* A) (f : V → A),
      (∀ i ∈ Q, (w i).eval c f ≠ 1) →
      ∃ d : V → G, ∀ i ∈ Q, (w i).eval (MonoidHom.id G) d ≠ 1) P
    (fun _ _ _ _ _ _ _ _ => ⟨fun _ => 1, fun i h => (Finset.notMem_empty i h).elim⟩)
    (fun a Q _ ih V fin w A inst c f ne =>
      have ha := ne a (Finset.mem_insert_self _ _)
      have rest : ∀ i ∈ Q, (w i).eval c f ≠ 1 :=
        fun i h => ne i (Finset.mem_insert_of_mem h)
      if nonempty : Q.Nonempty then
        Exists.elim nonempty fun b hb =>
          Exists.elim (swap_diff _ _ ha (rest b hb)) fun t diff =>
            let e : Option V → Equiv.Perm (Option A)
              | none => t
              | some i => extend A (f i)
            let v := fun i => if i = b then combine (w a) (w b) else liftWord (w i)
            have lift := liftEval c f (extend A) e (fun _ => rfl)
            have valid : ∀ i ∈ Q, (v i).eval ((extend A).comp c) e ≠ 1 :=
              fun i hi =>
                if h : i = b then
                  have eq : v i = combine (w a) (w b) := ite_eq_left h
                  eq.symm ▸ (combineEval (w a) (w b) _ e).mpr (by rw [lift, lift]; exact diff)
                else
                  have eq : v i = liftWord (w i) := ite_eq_right h
                  eq.symm ▸ fun z => extend_nontrivial (rest i hi) ((lift (w i)).symm.trans z)
            let _ := Fintype.ofFinite V
            Exists.elim (ih (Option V) v _ ((extend A).comp c) e valid) fun d good =>
              have both := combineElim (w a) (w b) d
                ((show v b = combine (w a) (w b) from ite_eq_left rfl) ▸ good b hb)
              ⟨d ∘ some, fun i hi => (Finset.mem_insert.mp hi).elim
                (fun h => h.symm ▸ both.1)
                (fun h => if j : i = b then j.symm ▸ both.2 else
                  have eq : v i = liftWord (w i) := ite_eq_right j
                  have lift' : (liftWord (w i)).eval (MonoidHom.id G) d =
                      (w i).eval (MonoidHom.id G) (d ∘ some) :=
                    liftEval (MonoidHom.id G) (d ∘ some) (MonoidHom.id G) d
                      (fun _ => rfl) (w i)
                  fun z => good i h ((congrArg (fun u : Word G (Option V) =>
                    u.eval (MonoidHom.id G) d) eq).trans (lift'.trans z)))⟩
      else
        Exists.elim (free V (w a) A c f ha) fun d good =>
          ⟨d, fun i hi => (Finset.mem_insert.mp hi).elim
            (fun h => h.symm ▸ good) (fun h => (nonempty ⟨i, h⟩).elim)⟩)

private theorem specialize (free : Simultaneous G)
    {I : Type u} [Fintype I] [Finite V] (w : I → Word G V)
    (c : G →* A) (f : V → A) (inj : Function.Injective fun i => (w i).eval c f) :
    ∃ d : V → G, Function.Injective fun i => (w i).eval (MonoidHom.id G) d :=
  let J := {z : I × I // z.1 ≠ z.2}
  let _ := Fintype.ofFinite J
  let v : J → Word G V := fun z => .product (w z.val.1) (.inverse (w z.val.2))
  have distinct : ∀ i ∈ (Finset.univ : Finset J), (v i).eval c f ≠ 1 :=
    fun i _ e => i.property (inj (mul_inv_eq_one.mp e))
  Exists.elim (free J Finset.univ V v A c f distinct) fun d ne =>
    ⟨d, fun i j e => Classical.byContradiction fun diff =>
      ne ⟨(i,j), diff⟩ (Finset.mem_univ _) (mul_inv_eq_one.mpr e)⟩

end Simultaneous

variable {G : Type u} {X : Type*} [Group G] [MulAction G X]

/-- Separation of the four products for every pair in a prescribed
finite family. The label of a right factor acts on the left factor. -/
def SeparatesPairs (tag : X → G) : Prop :=
  ∀ P : Finset (G × G), ∃ b c : Bool → X, ∀ p ∈ P, ∀ q ∈ P,
    ∀ i j k l, tag (p.2 • c j) • (p.1 • b i) = tag (q.2 • c l) • (q.1 • b k) →
      p = q ∧ i = k ∧ j = l

/-- Separation for a rack with equivariant group labels. No injectivity
of the label map is required. -/
theorem separatesPairs (free : NoMixedIdentities G) (tag : X → G)
    (equiv : ∀ g : G, ∀ x, tag (g • x) = g * tag x * g⁻¹)
    (o : X) (nontrivial : tag o ≠ 1) : SeparatesPairs tag :=
  fun P =>
    let I := ↥P × Bool × Bool
    let w : I → Word G (Bool ⊕ Bool) := fun z => productWord (tag o) z.1.val z.2.1 z.2.2
    have inj : Function.Injective fun i => (w i).eval (constants G) assignment :=
      fun x y e =>
        have distinct := product_distinct (tag o) nontrivial x.1.val y.1.val
          x.2.1 x.2.2 y.2.1 y.2.2 e
        Prod.ext (Subtype.ext distinct.1) (Prod.ext distinct.2.1 distinct.2.2)
    Exists.elim (specialize (simultaneous free) w (constants G) assignment inj) fun d one =>
      let b := fun i => d (.inl i) • o
      let c := fun j => d (.inr j) • o
      have value : ∀ z : I, (w z).eval (MonoidHom.id G) d =
          tag (tag (z.1.val.2 • c z.2.2) • (z.1.val.1 • b z.2.1)) :=
        fun z => by simp only [equiv, b, c]; rfl
      ⟨b, c, fun p hp q hq i j k l e =>
        let x : I := (⟨p,hp⟩,i,j)
        let y : I := (⟨q,hq⟩,k,l)
        have eq : x = y := one ((value x).trans ((congrArg tag e).trans (value y).symm))
        ⟨congrArg (fun z : I => z.1.val) eq, congrArg (fun z : I => z.2.1) eq,
          congrArg (fun z : I => z.2.2) eq⟩⟩

section Tensor

omit [Group G] in
private def pairTensor (p : G × G) : ℤ[G] ⊗[ℤ] ℤ[G] :=
  single p.1 1 ⊗ₜ[ℤ] single p.2 1

omit [Group G] in
private def fromPairs : ((G × G) →₀ ℤ) →+ (ℤ[G] ⊗[ℤ] ℤ[G]) :=
  Finsupp.liftAddHom fun p => zmultiplesHom _ (pairTensor p)

omit [Group G] in
private theorem fromPairs_apply (v : (G × G) →₀ ℤ) :
    fromPairs v = ∑ p ∈ v.support, v p • pairTensor p := rfl

omit [Group G] in
private theorem pair_mem (p : G × G) : pairTensor p ∈ fromPairs.range :=
  AddMonoidHom.mem_range.mpr ⟨Finsupp.single p 1,
    (Finsupp.liftAddHom_apply_single (fun q => zmultiplesHom _ (pairTensor q)) p 1).trans
      (one_zsmul (pairTensor p))⟩

omit [Group G] in
private theorem fromPairs_surjective :
    Function.Surjective (fromPairs (G := G)) := fun t =>
  AddMonoidHom.mem_range.mp (TensorProduct.inductionOn
    (motive := fun u => u ∈ fromPairs.range) t
    (fun x y => MonoidAlgebra.induction_linear
      (motive := fun z : ℤ[G] => z ⊗ₜ[ℤ] y ∈ fromPairs.range) x
      (by simp only [TensorProduct.zero_tmul, AddSubgroup.zero_mem])
      (fun a b ha hb => (TensorProduct.add_tmul (R := ℤ) a b y).symm ▸ fromPairs.range.add_mem ha hb)
      (fun g r => MonoidAlgebra.induction_linear
        (motive := fun z : ℤ[G] => single g r ⊗ₜ[ℤ] z ∈ fromPairs.range) y
        (by simp only [TensorProduct.tmul_zero, AddSubgroup.zero_mem])
        (fun a b ha hb =>
          (TensorProduct.tmul_add (R := ℤ) (single g r) a b).symm ▸ fromPairs.range.add_mem ha hb)
        (fun h s =>
          have eq : single g r ⊗ₜ[ℤ] single h s = r • s • pairTensor (g,h) := by
            rw [pairTensor, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            simp [MonoidAlgebra.smul_single]
          eq.symm ▸ fromPairs.range.zsmul_mem (fromPairs.range.zsmul_mem
            (pair_mem (g,h)) s) r)))
    (fun _ _ => fromPairs.range.add_mem))

omit [Group G] in
private theorem readCoefficient (v : (G × G) →₀ ℤ) (p : G × G) (hp : p ∈ v.support)
    (read : (ℤ[G] ⊗[ℤ] ℤ[G]) →+ ℤ) (hit : read (pairTensor p) = 1)
    (miss : ∀ q ∈ v.support, q ≠ p → read (pairTensor q) = 0) :
    read (fromPairs v) = v p :=
  calc
    _ = ∑ q ∈ v.support, read (v q • pairTensor q) :=
      (congrArg read (fromPairs_apply v)).trans (map_sum _ _ _)
    _ = read (v p • pairTensor p) :=
      Finset.sum_eq_single_of_mem p hp fun q hq neq =>
        (map_zsmul _ _ _).trans ((congrArg (v q • ·) (miss q hq neq)).trans (smul_zero _))
    _ = _ := by simp [map_zsmul, hit]

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- Injectivity on the tensor square of the integral group ring.
The additive map `coeff` reads the coefficients on the original rack.
The element `d x y` represents the difference of the two basis elements. -/
theorem tensorInjective (tag : X → G) (sep : SeparatesPairs tag)
    (d : X → X → R) (coeff : R →+ (X →₀ ℤ))
    (product : ∀ x y z w, coeff (d x y * d z w) =
      Finsupp.single (tag z • x) 1 - Finsupp.single (tag z • y) 1 -
      (Finsupp.single (tag w • x) 1 - Finsupp.single (tag w • y) 1))
    (act : ℤ[G] →+* AddMonoid.End R)
    (move : ∀ (g : G) x y, act (single g 1) (d x y) = d (g • x) (g • y))
    (Φ : ℤ[G] ⊗[ℤ] ℤ[G] →+ (R → R → R))
    (eval : ∀ a b : ℤ[G], ∀ x y, Φ (a ⊗ₜ[ℤ] b) x y = act a x * act b y) :
    Function.Injective Φ :=
  injective_iff_map_eq_zero Φ |>.mpr fun t ht =>
    Exists.elim (fromPairs_surjective t) fun v hv =>
      Exists.elim (sep v.support) fun b next =>
        Exists.elim next fun c distinguish =>
          have zero : v = 0 := Finsupp.ext fun p => Classical.byContradiction fun ne =>
            have hp := Finsupp.mem_support_iff.mpr ne
            let atPair := fun q : G × G => fun i j =>
              tag (q.2 • c j) • (q.1 • b i)
            let x := d (b true) (b false)
            let y := d (c true) (c false)
            let read : ℤ[G] ⊗[ℤ] ℤ[G] →+ ℤ :=
              (Finsupp.applyAddHom (atPair p true true)).comp
                (coeff.comp ((Pi.evalAddMonoidHom (fun _ : R => R) y).comp
                  ((Pi.evalAddMonoidHom (fun _ : R => R → R) x).comp Φ)))
            have values : ∀ q ∈ v.support, read (pairTensor q) =
                (Finsupp.single (atPair q true true) (1 : ℤ)) (atPair p true true) :=
              fun q hq =>
                have first : ∀ j, atPair q false j ≠ atPair p true true :=
                  fun j e => Bool.false_ne_true (distinguish q hq p hp false j true true e).2.1
                have last : ∀ i, atPair q i false ≠ atPair p true true :=
                  fun i e => Bool.false_ne_true (distinguish q hq p hp i false true true e).2.2
                show coeff (Φ (single q.1 1 ⊗ₜ[ℤ] single q.2 1) x y) (atPair p true true) = _
                  from by
                    rw [eval, move, move, product]
                    rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.sub_apply,
                      Finsupp.single_eq_of_ne (first true).symm,
                      Finsupp.single_eq_of_ne (last true).symm,
                      Finsupp.single_eq_of_ne (first false).symm, sub_zero, sub_zero, sub_zero]
            have hit : read (pairTensor p) = 1 := (values p hp).trans Finsupp.single_eq_same
            have miss : ∀ q ∈ v.support, q ≠ p → read (pairTensor q) = 0 :=
              fun q hq neq => (values q hq).trans (Finsupp.single_eq_of_ne fun e =>
                neq (distinguish q hq p hp true true true true e.symm).1)
            have vanish : read (fromPairs v) = 0 :=
              (congrArg read hv).trans
                (congrArg (fun f : R → R → R => coeff (f x y) (atPair p true true)) ht |>.trans
                  (congrArg (fun z : X →₀ ℤ => z (atPair p true true)) (map_zero coeff)))
            ne ((readCoefficient v p hp read hit miss).symm.trans vanish)
          hv.symm.trans ((congrArg fromPairs zero).trans (map_zero fromPairs))

/-- The tensor action is recorded by its values on pairs of inputs.
This is the convention used by `Reconstruction.Operators.recognizeBasis`. -/
def tensorAction (act : ℤ[G] →+* AddMonoid.End R) :
    ℤ[G] ⊗[ℤ] ℤ[G] →+ (R → R → R) :=
  (TensorProduct.lift (LinearMap.mk₂ ℤ
    (fun a b : ℤ[G] => fun x y : R => act a x * act b y)
    (fun a b c => funext fun x => funext fun y =>
      (congrArg (· * act c y) (DFunLike.congr_fun (map_add act a b) x)).trans
        (add_mul (act a x) (act b x) (act c y)))
    (fun r a b => funext fun x => funext fun y =>
      (congrArg (· * act b y) (DFunLike.congr_fun (map_zsmul act r a) x)).trans
        (map_zsmul (AddMonoidHom.mulRight (act b y)) r (act a x)))
    (fun a b c => funext fun x => funext fun y =>
      (congrArg (act a x * ·) (DFunLike.congr_fun (map_add act b c) y)).trans
        (mul_add (act a x) (act b y) (act c y)))
    (fun r a b => funext fun x => funext fun y =>
      (congrArg (act a x * ·) (DFunLike.congr_fun (map_zsmul act r b) y)).trans
        (map_zsmul (AddMonoidHom.mulLeft (act a x)) r (act b y))))).toAddMonoidHom

theorem tensorAction_tmul (act : ℤ[G] →+* AddMonoid.End R)
    (a b : ℤ[G]) (x y : R) :
    tensorAction act (a ⊗ₜ[ℤ] b) x y = act a x * act b y := rfl

/-- All the separation hypotheses are discharged for a labelled rack
over a group with no nontrivial mixed identities. -/
theorem tensorAction_injective (free : NoMixedIdentities G) (tag : X → G)
    (equiv : ∀ g : G, ∀ x, tag (g • x) = g * tag x * g⁻¹)
    (o : X) (nontrivial : tag o ≠ 1)
    (d : X → X → R) (coeff : R →+ (X →₀ ℤ))
    (product : ∀ x y z w, coeff (d x y * d z w) =
      Finsupp.single (tag z • x) 1 - Finsupp.single (tag z • y) 1 -
      (Finsupp.single (tag w • x) 1 - Finsupp.single (tag w • y) 1))
    (act : ℤ[G] →+* AddMonoid.End R)
    (move : ∀ (g : G) x y, act (single g 1) (d x y) = d (g • x) (g • y)) :
    Function.Injective (tensorAction act) :=
  tensorInjective tag (separatesPairs free tag equiv o nontrivial)
    d coeff product act move _ (tensorAction_tmul act)

end Tensor

end
end Reconstruction.Separation
