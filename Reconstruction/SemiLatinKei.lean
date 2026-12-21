module

public import Mathlib.Data.Set.Finite.Lattice
public import Reconstruction.KeiRecognition
public import Reconstruction.IntegralPairing
public import Reconstruction.ShiftBound

@[expose] public section

/-!
# Reconstruction for semi-Latin keis

A double shift separates the indices of a finite integral sum from
their images. The second difference belongs to the right-nested third
product, which controls the change of the integral pairing.
-/

namespace Reconstruction.SemiLatin

noncomputable section

open Function MonoidAlgebra Recognition Kei Pairing Descent

variable {X Y : Type*} [Mul X] [Mul Y] [SemiLatinKei X] [RightRack Y]


private def word (x y z : X) := z * y * x * y * x

private theorem varying (y z : X) : Injective (fun x => word x y z) :=
  have e : ∀ x : X, word x y z = (z * y) * (y * x) :=
    fun x => (RightRack.dist (z * y * x) y x).trans <|
      congrArg (· * (y * x)) (SemiLatinKei.inv x (z * y))
  fun {x u} h => SemiLatinKei.left y <|
    SemiLatinKei.left (z * y) <| (e x).symm.trans (h.trans (e u))

private theorem cancel_word (x y z : X) : word y x (word x y z) = z := by
  simp only [word, SemiLatinKei.inv]

private theorem read_shift (x : X) (p : Δ X) (z : X) :
    (R x p).val.coeff z = p.val.coeff (z * x) :=
  have h : (R x p).val.coeff (z * x * x) = p.val.coeff (z * x) :=
    Finsupp.mapDomain_apply_of_injective (RightRack.bij x).1 p.val.coeff (z * x)
  (congrArg (R x p).val.coeff (SemiLatinKei.inv x z).symm).trans h

private theorem read_double (x y : X) (p : Δ X) (z : X) :
    (doubleShift x y p).val.coeff z = p.val.coeff (word y x z) := by
  simp only [doubleShift, read_shift, word]

/-- The excluded indices are contained in a finite union of preimages
under injective maps. The inverse word then works at the same time. -/
private theorem separate [Infinite X] (p : Δ X) :
    ∃ x y : X,
      (∀ z, p.val.coeff z ≠ 0 → (doubleShift x y p).val.coeff z = 0) ∧
      (∀ z, p.val.coeff z ≠ 0 → (doubleShift y x p).val.coeff z = 0) :=
  (RightRack.inhabited (X := X)).elim fun y =>
    let S : Set X := p.val.coeff.support
    have hs : S.Finite := Finset.finite_toSet _
    have fin : (⋃ z ∈ S, (fun x => word x y z) ⁻¹' S).Finite :=
      hs.biUnion fun z _ => hs.preimage (varying y z).injOn
    fin.exists_notMem.elim fun x hx =>
      have avoid : ∀ z ∈ S, word x y z ∉ S :=
        fun _ hz h => hx (Set.mem_biUnion hz h)
      have rev : ∀ z ∈ S, word y x z ∉ S :=
        fun z hz h => avoid _ h ((cancel_word y x z).symm ▸ hz)
      ⟨x, y,
        fun z hz => (read_double x y p z).trans <|
          Finsupp.notMem_support_iff.mp (rev z (Finsupp.mem_support_iff.mpr hz)),
        fun z hz => (read_double y x p z).trans <|
          Finsupp.notMem_support_iff.mp (avoid z (Finsupp.mem_support_iff.mpr hz))⟩

private theorem shift_annihilates (p : Δ X) (hp : ∀ a b, p * (a * b) = 0)
    (i : X) (a b : Δ X) : R i p * (a * b) = 0 :=
  have inv := R_involutive i (SemiLatinKei.inv i)
  calc
    _ = R i p * R i (R i a * R i b) :=
      congrArg (R i p * ·) ((map_mul (R i) _ _).trans
        (congrArg₂ (· * ·) (inv a) (inv b))).symm
    _ = R i (p * (R i a * R i b)) := (map_mul (R i) _ _).symm
    _ = 0 := (congrArg (R i) (hp _ _)).trans (map_zero _)

private theorem second_difference (p : Δ X) (hp : ∀ a b, p * (a * b) = 0)
    (x y : X) : doubleShift x y p + doubleShift y x p - (p + p) = 0 :=
  (shift_identity (fun u v => SemiLatinKei.inv v u) SemiLatinKei.idem x y p).trans <|
    (mul_neg _ _).trans <| Eq.trans (congrArg Neg.neg <|
      (add_mul _ _ _).trans <| Eq.trans (congrArg₂ (· + ·)
        (shift_annihilates p hp y _ _) (shift_annihilates p hp x _ _)) (zero_add _)) neg_zero

open Integral

private theorem orthogonal_shifts [Infinite X] (p : Δ X) :
    ∃ x y : X, pairing p (doubleShift x y p) = 0 ∧ pairing p (doubleShift y x p) = 0 :=
  (separate p).elim fun x hx => hx.elim fun y h =>
    ⟨x, y, orthogonal p _ h.1, orthogonal p _ h.2⟩

private theorem shift_norm (x y : X) (p : Δ X) :
    pairing (doubleShift x y p) (doubleShift x y p) = pairing p p := by
  simp only [doubleShift, Integral.isometry]

/-- The left annihilator of the square of the augmentation ideal vanishes. -/
theorem left_regular [Infinite X] : LeftRegularSquare (Δ X) :=
  fun p hp => (orthogonal_shifts p).elim fun x hx => hx.elim fun y h =>
    Energy.zero pairing positive p _ _ h.1 h.2 (second_difference p hp x y)

/-- Each descended right translation takes a difference of two basis
elements to a difference. The integral pairing is used on the ideal. -/
theorem difference_hypothesis [Infinite X] : DifferenceHypothesis X :=
  fun _ hf T hT i x y =>
    Classical.byCases
      (fun he : x = y =>
        have hz : d x y = 0 := Subtype.ext (sub_eq_zero.mpr (congrArg a he))
        ⟨x, y, (congrArg (T i) hz).trans ((map_zero _).trans hz.symm)⟩)
      (fun hn =>
        let p := T i (d x y)
        have hk : ∀ j, Involutive ((translations X).R j) :=
          fun j => R_involutive j (SemiLatinKei.inv j)
        have inv := hT.kei i (hk i)
        have ne : p ≠ 0 :=
          fun h => hn (d_eq_zero (inv.injective (h.trans (map_zero (T i)).symm)))
        have norm : pairing (T i p) (T i p) = 2 :=
          (congrArg₂ (fun u v => pairing u v) (inv (d x y)) (inv (d x y))).trans
            (norm_d x y hn)
        (orthogonal_shifts p).elim fun u hu => hu.elim fun v h =>
          Integral.small p ne <|
            Energy.small pairing Integral.symm positive nonneg (T i) inv p _ _ norm
              (shift_norm u v p) (shift_norm v u p) h.1 h.2 fun b =>
                shift_pairing balanced hT hk hf (fun z w => SemiLatinKei.inv w z)
                  SemiLatinKei.idem i b u v p)

/-- Reconstruction for any nonempty semi-Latin kei and any source rack.
In the finite case left injectivity supplies a single edge between any
two elements. For infinite keis one can separate finite sets instead. -/
theorem reconstruction :
    (Bijective (extendSurj (Y := Y) (X := X)) ∧
     Bijective (restrictSurj (Y := Y) (X := X))) ∧
    (Bijective (extendIso (Y := Y) (X := X)) ∧
     Bijective (restrictIso (Y := Y) (X := X))) :=
  (finite_or_infinite X).elim
    (fun hf =>
      letI : Finite X := hf
      have hc : Connected X := fun x z => Relation.ReflTransGen.single <|
        (Finite.injective_iff_surjective.mp (SemiLatinKei.left x)) z
      Integral.connected_reconstruction hc)
    (fun hi =>
      letI : Infinite X := hi
      Kei.reconstruction left_regular difference_hypothesis)

end

end Reconstruction.SemiLatin
