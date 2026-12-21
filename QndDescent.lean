module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

/-!
# Descent along a surjection of augmentation ideals

In the application, the source is the nonunital, nonassociative ring
`A = Δ(Y)`, the indices belong to `Y`, and `d i j = aᵢ - aⱼ`.
Only the hypotheses listed in `Translations` are needed.  The target
`B` need not have chosen generators.
-/

namespace Reconstruction.Descent

open Function

variable {Y A B : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]

/-- The identities on the source ideal used for descent. -/
structure Translations (Y A : Type*) [NonUnitalNonAssocRing A] where
  op : Y → Y → Y
  R : Y → A →ₙ+* A
  d : Y → Y → A
  onto : ∀ i, Surjective (R i)
  diff : ∀ i j x, R i x - R j x = x * d i j
  rack : ∀ i j x, R i (R j x) = R (op j i) (R i x)
  span : AddSubgroup.closure {z | ∃ i j, d i j = z} = ⊤

/-- Annihilating all products on the left implies vanishing. -/
def LeftRegularSquare (B : Type*) [NonUnitalNonAssocRing B] : Prop :=
  ∀ b : B, (∀ x y : B, b * (x * y) = 0) → b = 0

variable (D : Translations Y A) (f : A →ₙ+* B)

/-- A family with the required semiconjugacy and descended identities. -/
structure IsDescent (T : Y → B →ₙ+* B) : Prop where
  lift : ∀ i x, T i (f x) = f (D.R i x)
  onto : ∀ i, Surjective (T i)
  diff : ∀ i j x, T i x - T j x = x * f (D.d i j)
  rack : ∀ i j x, T i (T j x) = T (D.op j i) (T i x)
  kei : ∀ i, Involutive (D.R i) → Involutive (T i)

theorem image_diff (i j : Y) (x : A) :
    f (D.R i x) - f (D.R j x) = f x * f (D.d i j) :=
  calc
    _ = f (D.R i x - D.R j x) := (map_sub f _ _).symm
    _ = f (x * D.d i j) := congrArg f (D.diff i j x)
    _ = f x * f (D.d i j) := map_mul f _ _

/-- On the kernel, all indices give the same image. -/
theorem independent {k : A} (hk : f k = 0) (i j : Y) :
    f (D.R i k) = f (D.R j k) :=
  sub_eq_zero.mp <|
    (image_diff D f i j k).trans (hk ▸ zero_mul (f (D.d i j)))

theorem common_product {k : A} (hk : f k = 0) (i j : Y) (v : A) :
    f (D.R i k) * f (D.R j v) = f (D.R i (k * v)) :=
  calc
    _ = f (D.R j k) * f (D.R j v) :=
      congrArg (· * f (D.R j v)) (independent D f hk i j)
    _ = f (D.R j k * D.R j v) := (map_mul f _ _).symm
    _ = f (D.R j (k * v)) := congrArg f (map_mul (D.R j) k v).symm
    _ = f (D.R i (k * v)) := independent D f
      ((map_mul f k v).trans (hk ▸ zero_mul (f v))) j i

/-- The possible obstruction annihilates products with each generator. -/
theorem kills_generators {k : A} (hk : f k = 0) (i : Y) (v : A) (j l : Y) :
    f (D.R i k) * (f v * f (D.d j l)) = 0 :=
  calc
    _ = f (D.R i k) * (f (D.R j v) - f (D.R l v)) :=
      congrArg (f (D.R i k) * ·) (image_diff D f j l v).symm
    _ = f (D.R i k) * f (D.R j v) - f (D.R i k) * f (D.R l v) := mul_sub _ _ _
    _ = 0 := sub_eq_zero.mpr <|
      (common_product D f hk i j v).trans (common_product D f hk i l v).symm

/-- The kernel of a surjection is forward invariant under every translation. -/
theorem kernel_invariant (hf : Surjective f) (hB : LeftRegularSquare B)
    {k : A} (hk : f k = 0) (i : Y) : f (D.R i k) = 0 :=
  hB _ (hf.forall₂.mpr fun v w =>
    let φ := (AddMonoidHom.mulLeft (f (D.R i k))).comp
      ((AddMonoidHom.mulLeft (f v)).comp f.toAddMonoidHom)
    have h : AddSubgroup.closure {z | ∃ j l, D.d j l = z} ≤ φ.ker :=
      (AddSubgroup.closure_le _).mpr fun _ hz =>
        Exists.elim hz fun j hj => Exists.elim hj fun l hl =>
          hl ▸ AddMonoidHom.mem_ker.mpr (kills_generators D f hk i v j l)
    AddMonoidHom.mem_ker.mp (h (D.span.symm ▸ AddSubgroup.mem_top w)))

theorem unique (hf : Surjective f) {S T : Y → B →ₙ+* B}
    (hS : ∀ i x, S i (f x) = f (D.R i x))
    (hT : ∀ i x, T i (f x) = f (D.R i x)) : S = T :=
  funext fun i => NonUnitalRingHom.ext
    (hf.forall.mpr fun x => (hS i x).trans (hT i x).symm)

/-- The factorisation transports all the identities. No inverse of a
descended map is needed, even for the rack law. -/
theorem of_lift (hf : Surjective f) {T : Y → B →ₙ+* B}
    (lift : ∀ i x, T i (f x) = f (D.R i x)) : IsDescent D f T where
  lift := lift
  onto i y :=
    (hf.comp (D.onto i) y).elim fun x hx => ⟨f x, (lift i x).trans hx⟩
  diff i j := hf.forall.mpr fun x =>
    calc
      T i (f x) - T j (f x) = f (D.R i x) - f (D.R j x) :=
        congrArg₂ (· - ·) (lift i x) (lift j x)
      _ = f x * f (D.d i j) := image_diff D f i j x
  rack i j := hf.forall.mpr fun x =>
    calc
      T i (T j (f x)) = T i (f (D.R j x)) := congrArg (T i) (lift j x)
      _ = f (D.R i (D.R j x)) := lift i _
      _ = f (D.R (D.op j i) (D.R i x)) := congrArg f (D.rack i j x)
      _ = T (D.op j i) (f (D.R i x)) := (lift _ _).symm
      _ = T (D.op j i) (T i (f x)) := congrArg (T _) (lift i x).symm
  kei i hi := hf.forall.mpr fun x =>
    calc
      T i (T i (f x)) = T i (f (D.R i x)) := congrArg (T i) (lift i x)
      _ = f (D.R i (D.R i x)) := lift i _
      _ = f x := congrArg f (hi x)

/-- The factor on the quotient is represented using any lift. -/
noncomputable def liftFun (hf : Surjective f) (i : Y) (b : B) : B :=
  f (D.R i (surjInv hf b))

theorem liftFun_spec (hf : Surjective f) (hB : LeftRegularSquare B)
    (i : Y) (x : A) : liftFun D f hf i (f x) = f (D.R i x) :=
  let y := surjInv hf (f x)
  have he : f (y - x) = 0 := (map_sub f y x).trans (sub_eq_zero.mpr (surjInv_eq hf (f x)))
  sub_eq_zero.mp <|
    calc
      _ = f (D.R i y - D.R i x) := (map_sub f _ _).symm
      _ = f (D.R i (y - x)) := congrArg f (map_sub (D.R i) y x).symm
      _ = 0 := kernel_invariant D f hf hB he i

/-- Descended endomorphisms of the target ring. -/
noncomputable def induced (hf : Surjective f) (hB : LeftRegularSquare B)
    (i : Y) : B →ₙ+* B where
  toFun := liftFun D f hf i
  map_zero' :=
    calc
      _ = liftFun D f hf i (f 0) := congrArg _ (map_zero f).symm
      _ = f (D.R i 0) := liftFun_spec D f hf hB i _
      _ = f 0 := congrArg f (map_zero _)
      _ = 0 := map_zero f
  map_add' := hf.forall₂.mpr fun x y =>
    calc
      _ = liftFun D f hf i (f (x + y)) := congrArg _ (map_add f x y).symm
      _ = f (D.R i (x + y)) := liftFun_spec D f hf hB i _
      _ = f (D.R i x) + f (D.R i y) := map_add (f.comp (D.R i)) x y
      _ = _ := congrArg₂ (· + ·) (liftFun_spec D f hf hB i x).symm
        (liftFun_spec D f hf hB i y).symm
  map_mul' := hf.forall₂.mpr fun x y =>
    calc
      _ = liftFun D f hf i (f (x * y)) := congrArg _ (map_mul f x y).symm
      _ = f (D.R i (x * y)) := liftFun_spec D f hf hB i _
      _ = f (D.R i x) * f (D.R i y) := map_mul (f.comp (D.R i)) x y
      _ = _ := congrArg₂ (· * ·) (liftFun_spec D f hf hB i x).symm
        (liftFun_spec D f hf hB i y).symm

theorem induced_spec (hf : Surjective f) (hB : LeftRegularSquare B) :
    IsDescent D f (induced D f hf hB) :=
  of_lift D f hf (liftFun_spec D f hf hB)

/-- The descent lemma. Uniqueness already follows from the lift identity. -/
theorem descent (hf : Surjective f) (hB : LeftRegularSquare B) :
    ∃! T : Y → B →ₙ+* B, IsDescent D f T :=
  ⟨induced D f hf hB, induced_spec D f hf hB,
    fun _ h => unique D f hf h.lift (induced_spec D f hf hB).lift⟩

end Reconstruction.Descent
