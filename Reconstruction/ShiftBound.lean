module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs

@[expose] public section

/-!
# An integral bound for the image of a difference

The two translates of a vector pair trivially with it. When a descended
involution preserves the pairing against their second difference,
positivity bounds the square length of the vector by a strict inequality.
-/
namespace Reconstruction.Energy

variable {B : Type*} [NonUnitalNonAssocRing B]

theorem zero (P : B →+ B →+ ℤ) (pos : ∀ a, P a a = 0 → a = 0)
    (p l r : B) (ol : P p l = 0) (orr : P p r = 0)
    (eq : l + r - (p + p) = 0) : p = 0 :=
  have e : P p (l + r - (p + p)) = 0 := (congrArg (P p) eq).trans (map_zero _)
  have f : P p l + P p r - (P p p + P p p) = 0 :=
    (congrArg₂ (· - ·) (map_add (P p) l r) (map_add (P p) p p)).symm.trans
      ((map_sub (P p) _ _).symm.trans e)
  pos p (by omega)

theorem small (P : B →+ B →+ ℤ) (sym : ∀ a b, P a b = P b a)
    (pos : ∀ a, P a a = 0 → a = 0) (nn : ∀ a, 0 ≤ P a a)
    (T : B →ₙ+* B) (inv : Function.Involutive T) (p l r : B)
    (norm : P (T p) (T p) = 2) (nl : P l l = P p p) (nr : P r r = P p p)
    (ol : P p l = 0) (orr : P p r = 0)
    (van : ∀ a, P (T a) (T (l+r-(p+p))) = P a (l+r-(p+p))) :
    P p p < 4 :=
  let u := p + p + (l + r)
  have he : u ≠ 0 :=
    fun hu =>
      have e : P p (p + p + (l + r)) = 0 := (congrArg (P p) hu).trans (map_zero _)
      have k : P p p + P p p + (P p l + P p r) = 0 :=
        (congrArg₂ (· + ·) (map_add (P p) p p) (map_add (P p) l r)).symm.trans
          ((map_add (P p) _ _).symm.trans e)
      have hp := pos p (by omega)
      have ht : T p = 0 := (congrArg T hp).trans (map_zero _)
      have hn : P (T p) (T p) = 0 := (congrArg (P (T p)) ht).trans (map_zero _)
      (by omega)
  have nz : P (T u) (T u) ≠ 0 := fun h =>
    he (inv.injective ((pos _ h).trans (map_zero T).symm))
  have a := nn (T u)
  have b := nn (l - r)
  have c := van p
  have e := van (l + r)
  have sl := sym l p
  have sr := sym r p
  have tl := sym (T l) (T p)
  have tr := sym (T r) (T p)
  show P p p < 4 from by
    simp only [u, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply] at a b c e nz
    omega

end Reconstruction.Energy
