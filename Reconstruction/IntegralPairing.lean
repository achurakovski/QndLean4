module

public import Reconstruction.KeiRecognition
public import Reconstruction.PairingDefect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# The integral pairing on the augmentation ideal

Right multiplication is symmetric for the coefficient pairing of a kei.
A nonzero element of the augmentation ideal with square length less than
four is a difference of two basis elements. This observation gives the
connected case of reconstruction and is used again for infinite keis.
-/

namespace Reconstruction.Integral

noncomputable section

open Function MonoidAlgebra Recognition Kei Pairing
open scoped BigOperators

variable {X Y : Type*} [Mul X] [Mul Y]

/-- The coefficient pairing on the entire free abelian group. -/
def dot : ZR X →+ ZR X →+ ℤ :=
  let read : X → ZR X →+ ℤ := fun i =>
    (Finsupp.applyAddHom i).comp coeffAddEquiv.toAddMonoidHom
  (Finsupp.liftAddHom (fun i =>
    AddMonoidHom.compHom.flip (read i) |>.comp AddMonoidHom.mul)).comp
      coeffAddEquiv.toAddMonoidHom

/-- The ordinary integral pairing, restricted to the augmentation ideal. -/
def pairing : Form (Δ X) :=
  let ι := (delta X).toAddSubgroup.subtype
  (AddMonoidHom.compHom.flip ι).comp (dot.comp ι)

omit [Mul X] in
theorem dot_single (x : X) (n : ℤ) (q : ZR X) :
    dot (single x n) q = n * q.coeff x :=
  DFunLike.congr_fun (Finsupp.liftAddHom_apply_single
    (fun i : X => AddMonoidHom.compHom.flip
      ((Finsupp.applyAddHom i).comp
        (coeffAddEquiv (R := ℤ) (M := X)).toAddMonoidHom) |>.comp AddMonoidHom.mul)
    x n) q

omit [Mul X] in
theorem dot_a (x : X) (q : ZR X) : dot (a x) q = q.coeff x :=
  (dot_single x 1 q).trans (one_mul _)

omit [Mul X] in
theorem dot_symm (p q : ZR X) : dot p q = dot q p :=
  have basis : ∀ x y : X, dot (a x) (a y) = dot (a y) (a x) := fun x y =>
    (dot_a x (a y)).trans <|
      Eq.trans
        (Classical.byCases (fun h : x = y => h ▸ (rfl : (a y).coeff y = (a y).coeff y))
          (fun h => Finsupp.single_eq_of_ne h |>.trans (Finsupp.single_eq_of_ne (Ne.symm h)).symm))
        (dot_a y (a x)).symm
  have eq : dot (X := X) = dot.flip := basis_ext fun x => basis_ext (basis x)
  DFunLike.congr_fun (DFunLike.congr_fun eq p) q

theorem symm (p q : Δ X) : pairing p q = pairing q p :=
  dot_symm p.val q.val

theorem pairing_sum (p q : Δ X) : pairing p q =
    ∑ i ∈ p.val.coeff.support, p.val.coeff i * q.val.coeff i :=
  let φ : ZR X →+ ℤ := dot.flip q.val
  have he : φ p.val = p.val.coeff.sum fun i n => φ (single i n) :=
    (congrArg φ (sum_coeff_single p.val).symm).trans (map_finsuppSum φ p.val.coeff single)
  have he' : (fun i n => φ (single i n)) = fun i n => n * q.val.coeff i :=
    funext fun i => funext fun n => dot_single i n q.val
  he.trans (congrArg p.val.coeff.sum he')

theorem orthogonal (p q : Δ X) (h : ∀ x, p.val.coeff x ≠ 0 → q.val.coeff x = 0) :
    pairing p q = 0 :=
  (pairing_sum p q).trans (Finset.sum_eq_zero fun i hi =>
    (congrArg (p.val.coeff i * ·) (h i (Finsupp.mem_support_iff.mp hi))).trans (mul_zero _))

theorem nonneg (p : Δ X) : 0 ≤ pairing p p :=
  (pairing_sum p p).symm ▸ (Finset.sum_nonneg fun i _ => mul_self_nonneg (p.val.coeff i))

theorem positive (p : Δ X) (hp : pairing p p = 0) : p = 0 :=
  have h : ∀ i ∈ p.val.coeff.support, p.val.coeff i * p.val.coeff i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (p.val.coeff i)).mp
      ((pairing_sum p p).symm.trans hp)
  Subtype.ext (MonoidAlgebra.ext (Finsupp.ext fun i =>
    Classical.byCases (fun hi : i ∈ p.val.coeff.support =>
      mul_self_eq_zero.mp (h i hi))
      (fun hi => Finsupp.notMem_support_iff.mp hi)))

theorem difference (x y : X) (p : Δ X) :
    pairing (d x y) p = p.val.coeff x - p.val.coeff y :=
  (map_sub (dot.flip p.val) (a x) (a y)).trans
    (congrArg₂ (· - ·) (dot_a x p.val) (dot_a y p.val))

theorem norm_d (x y : X) (h : x ≠ y) : pairing (d x y) (d x y) = 2 :=
  have ex : (d x y).val.coeff x = 1 - 0 :=
    congrArg₂ (· - ·) (show (a x).coeff x = 1 from Finsupp.single_eq_same)
      (show (a y).coeff x = 0 from Finsupp.single_eq_of_ne h)
  have ey : (d x y).val.coeff y = 0 - 1 :=
    congrArg₂ (· - ·) (show (a x).coeff y = 0 from Finsupp.single_eq_of_ne (Ne.symm h))
      (show (a y).coeff y = 1 from Finsupp.single_eq_same)
  (difference x y (d x y)).trans ((congrArg₂ (· - ·) ex ey).trans (by decide))

private theorem sum_zero (p : Δ X) :
    ∑ i ∈ p.val.coeff.support, p.val.coeff i = 0 :=
  let φ : ZR X →+ ℤ := aug.toAddMonoidHom
  have he : φ p.val = p.val.coeff.sum fun i n => φ (single i n) :=
    (congrArg φ (sum_coeff_single p.val).symm).trans (map_finsuppSum φ p.val.coeff single)
  have he' : (fun i n => φ (single i n)) = fun _ n => n :=
    funext fun i => funext fun n => DFunLike.congr_fun
      (AddMonoidHom.ext_int (f := φ.comp (singleAddHom i)) (g := AddMonoidHom.id ℤ)
        (aug_a i)) n
  (he.trans (congrArg p.val.coeff.sum he')).symm.trans p.property

private theorem exists_pos (p : Δ X) (hp : p ≠ 0) : ∃ x, 0 < p.val.coeff x :=
  Classical.byContradiction fun h =>
    have h' : ∀ i ∈ p.val.coeff.support, p.val.coeff i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos fun i _ =>
        le_of_not_gt (fun hi => h ⟨i, hi⟩)).mp (sum_zero p)
    hp (Subtype.ext (MonoidAlgebra.ext (Finsupp.ext fun i =>
      Classical.byCases (h' i) (fun hi => Finsupp.notMem_support_iff.mp hi))))

private theorem sub_norm (p q : Δ X) : pairing (p - q) (p - q) =
    pairing p p - pairing p q - (pairing q p - pairing q q) :=
  (map_sub (pairing.flip (p - q)) p q).trans
    (congrArg₂ (· - ·) (map_sub (pairing p) p q) (map_sub (pairing q) p q))

/-- Subtracting a suitable elementary difference decreases the squared norm by at least two. -/
private theorem decrease (p : Δ X) (hp : p ≠ 0) :
    ∃ x y, pairing (p - d x y) (p - d x y) + 2 ≤ pairing p p :=
  let ⟨x, hx⟩ := exists_pos p hp
  let ⟨y, hy⟩ := exists_pos (-p) (neg_ne_zero.mpr hp)
  have hy' : p.val.coeff y < 0 := neg_pos.mp hy
  have hxy : x ≠ y := fun e => (not_lt.mpr hx.le) (e.symm ▸ hy')
  have e₁ := sub_norm p (d x y)
  have e₂ := symm p (d x y)
  have e₃ := difference x y p
  have e₄ := norm_d x y hxy
  ⟨x, y, by omega⟩

private theorem least_norm (p : Δ X) (hp : p ≠ 0) : 2 ≤ pairing p p :=
  let ⟨x, y, h⟩ := decrease p hp
  le_trans (le_add_of_nonneg_left (nonneg (p - d x y))) h

/-- Every nonzero element of squared norm less than four is an elementary difference. -/
theorem small (p : Δ X) (hp : p ≠ 0) (h : pairing p p < 4) : ∃ x y, p = d x y :=
  let ⟨x, y, hd⟩ := decrease p hp
  ⟨x, y, sub_eq_zero.mp <| Classical.byContradiction fun hn =>
    have h' := least_norm (p - d x y) hn
    by omega⟩

theorem two (p : Δ X) (h : pairing p p = 2) : ∃ x y, p = d x y :=
  have hp : p ≠ 0 := fun h0 =>
    have e : pairing p p = 0 := (congrArg (pairing p) h0).trans (map_zero _)
    (show (2 : ℤ) ≠ 0 from two_ne_zero) (h.symm.trans e)
  small p hp (by omega)

variable [SemiLatinKei X]

private theorem balanced_basis (x y z : X) :
    dot (a x * a y) (a z) = dot (a x) (a z * a y) :=
  have inv : Involutive (· * y) := SemiLatinKei.inv y
  have coeff : (a z).coeff (x * y) = (a (z * y)).coeff x :=
    Classical.byCases (fun e : x * y = z =>
      (congrArg (a z).coeff e).trans <|
        Finsupp.single_eq_same.trans <|
          Finsupp.single_eq_same.symm.trans
            (congrArg (a (z * y)).coeff (inv.eq_iff.mp e).symm))
      (fun e => (Finsupp.single_eq_of_ne e).trans
        (Finsupp.single_eq_of_ne (mt inv.eq_iff.mpr e)).symm)
  (congrArg (dot.flip (a z)) (a_mul x y)).trans <|
    (dot_a (x * y) (a z)).trans <| coeff.trans <|
      (dot_a x (a (z * y))).symm.trans (congrArg (dot (a x)) (a_mul z y).symm)

omit [Mul X] [SemiLatinKei X] in
private theorem basis {F G : ZR X →+ ℤ} (h : ∀ i, F (a i) = G (a i)) (p : ZR X) :
    F p = G p :=
  DFunLike.congr_fun (basis_ext h) p

theorem dot_mul (p q r : ZR X) : dot (p * q) r = dot p (r * q) :=
  have hz : ∀ x y, dot (a x * a y) r = dot (a x) (r * a y) := fun x y =>
    basis (F := dot (a x * a y))
      (G := (dot (a x)).comp (AddMonoidHom.mulRight (a y))) (balanced_basis x y) r
  have hy : ∀ x, dot (a x * q) r = dot (a x) (r * q) := fun x =>
    basis (F := (dot.flip r).comp (AddMonoidHom.mulLeft (a x)))
      (G := (dot (a x)).comp (AddMonoidHom.mulLeft r)) (hz x) q
  basis (F := (dot.flip r).comp (AddMonoidHom.mulRight q)) (G := dot.flip (r * q)) hy p

theorem balanced : Balanced (pairing (X := X)) :=
  fun p q r => dot_mul p.val q.val r.val

theorem isometry (x : X) (p q : Δ X) : pairing (R x p) (R x q) = pairing p q :=
  have h : (R x q).val * a x = q.val :=
    (val_R x (R x q)).symm.trans (congrArg Subtype.val (R_involutive x (SemiLatinKei.inv x) q))
  (congrArg (dot.flip (R x q).val) (val_R x p)).trans <|
    (dot_mul p.val (a x) (R x q).val).trans (congrArg (dot p.val) h)

theorem connected_differences (hc : Connected X) : DifferenceHypothesis X :=
  fun _ hf T hT i x y =>
    Classical.byCases (fun he : x = y =>
      have hd : d x y = 0 := Subtype.ext ((congrArg (· - a y) (congrArg a he)).trans (sub_self _))
      ⟨x, y, (congrArg (T i) hd).trans ((map_zero _).trans hd.symm)⟩)
    (fun hn => two _ <|
      (connected_isometry (fun x y => SemiLatinKei.inv y x) SemiLatinKei.idem hc balanced hT
        (fun j => R_involutive j (SemiLatinKei.inv j)) hf i (d x y) (d x y)).trans
        (norm_d x y hn))

/-- Reconstruction from the integral ring or its augmentation ideal
for a connected semi-Latin kei, with no finiteness hypothesis. -/
theorem connected_reconstruction [RightRack Y] (hc : Connected X) :
    (Bijective (extendSurj (Y := Y) (X := X)) ∧
     Bijective (restrictSurj (Y := Y) (X := X))) ∧
    (Bijective (extendIso (Y := Y) (X := X)) ∧
     Bijective (restrictIso (Y := Y) (X := X))) :=
  Kei.reconstruction
    (connected_left (fun x y => SemiLatinKei.inv y x) SemiLatinKei.idem hc balanced positive)
    (connected_differences hc)

end

end Reconstruction.Integral
