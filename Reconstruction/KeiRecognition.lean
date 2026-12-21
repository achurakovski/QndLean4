module

public import Reconstruction.RackRing
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Recognition for semi-Latin keis from preservation of differences

On a semi-Latin involutory target, suppose that the left annihilator
of the square vanishes and that the involutions obtained by descent
from the target to itself carry basis differences to basis differences.
We prove the two bijections for arbitrary rack sources. No injectivity
of a left translation is assumed for the source.
-/

namespace Reconstruction.Kei

noncomputable section

open Function MonoidAlgebra Recognition
open scoped BigOperators

variable {X Y : Type*} [Mul X] [Mul Y]

/-- The extra identities required of the target. -/
class SemiLatinKei (X : Type*) [Mul X] : Prop extends RightRack X where
  idem : ∀ i : X, i * i = i
  inv : ∀ i x : X, x * i * i = x
  left : ∀ z : X, Injective (fun i => z * i)

omit [Mul X] in
private theorem read_a {x z : X} (h : x ≠ z) : (a x).coeff z = 0 :=
  Finsupp.single_eq_of_ne h.symm

omit [Mul X] in
private theorem read_self (x : X) : (a x).coeff x = 1 :=
  Finsupp.single_eq_same

omit [Mul X] in
private theorem a_bounds (x z : X) : 0 ≤ (a x).coeff z ∧ (a x).coeff z ≤ 1 :=
  Classical.byCases (fun hx : x = z => hx.symm ▸
    (read_self z).symm ▸ And.intro zero_le_one (le_refl (1 : ℤ)))
    (fun hx => (read_a hx).symm ▸ And.intro (le_refl (0 : ℤ)) zero_le_one)

omit [Mul X] in
private theorem read_pos {x y z : X} (h : 0 < (a x - a y).coeff z) : x = z :=
  Classical.byContradiction fun hn =>
    not_lt_of_ge (sub_nonpos.mpr ((read_a hn).symm ▸ (a_bounds y z).1)) h

omit [Mul X] in
private theorem read_one {x y : X} (h : x ≠ y) : (a x - a y).coeff x = 1 :=
  (congrArg₂ (· - ·) (read_self x) (read_a h.symm)).trans (sub_zero _)

private theorem d_self (x : X) : d x x = 0 := Subtype.ext (sub_self _)

private theorem d_sub (x y o : X) : d x o - d y o = d x y :=
  Subtype.ext (sub_sub_sub_cancel_right _ _ _)

private theorem d_reverse (x y : X) : d y x = -d x y :=
  Subtype.ext (neg_sub _ _).symm

section Columns
variable [RightRack X]

omit [Mul X] [RightRack X] in
private theorem sum_surj [Fintype X] (s : X → X) (hs : Surjective s) :
    ∑ z, a (s z) = ∑ z : X, a z :=
  (Equiv.ofBijective s ⟨Finite.injective_iff_surjective.mpr hs, hs⟩).sum_comp a

private theorem sum_shift [Fintype X] (b : Δ X) :
    (∑ z : X, a z) * b.val = 0 :=
  let v : ZR X := ∑ z : X, a z
  have he : AddMonoidHom.mulLeft v = (zmultiplesHom (ZR X) v).comp aug.toAddMonoidHom :=
    basis_ext fun x =>
      calc
        v * a x = ∑ z, a z * a x := Finset.sum_mul _ _ _
        _ = ∑ z, a (z * x) := Finset.sum_congr rfl fun z _ => a_mul z x
        _ = v := sum_surj _ (RightRack.bij x).2
        _ = (1 : ℤ) • v := (one_zsmul v).symm
        _ = aug (a x) • v := congrArg (· • v) (aug_a x).symm
  (DFunLike.congr_fun he b.val).trans
    ((congrArg (fun n : ℤ => n • v) (show aug b.val = 0 from b.property)).trans (zero_zsmul v))

private theorem finite_column [Finite X] (s t r : X → X)
    (hs : Surjective s) (ht : Surjective t) (hr : Surjective r) (b : Δ X) (v : ZR X)
    (h : ∀ z, a (s z) - a (t z) - a (r z) * b.val = v) : v = 0 :=
  letI : Fintype X := Fintype.ofFinite X
  letI : Nonempty X := RightRack.inhabited
  have hsum : Fintype.card X • v = 0 :=
    calc
      _ = ∑ _z : X, v := (Finset.sum_const v).symm
      _ = ∑ z, (a (s z) - a (t z) - a (r z) * b.val) :=
        Finset.sum_congr rfl fun z _ => (h z).symm
      _ = (∑ z, (a (s z) - a (t z))) - (∑ z, a (r z) * b.val) :=
        Finset.sum_sub_distrib _ _
      _ = ((∑ z, a (s z)) - ∑ z, a (t z)) - (∑ z, a (r z)) * b.val :=
        congrArg₂ (· - ·) (Finset.sum_sub_distrib _ _) (Finset.sum_mul _ _ _).symm
      _ = 0 - 0 := congrArg₂ (· - ·)
        (sub_eq_zero.mpr ((sum_surj s hs).trans (sum_surj t ht).symm))
        ((congrArg (· * b.val) (sum_surj r hr)).trans (sum_shift b))
      _ = 0 := sub_self _
  coeff_injective <| Finsupp.ext fun w =>
    have hz : (Fintype.card X : ℤ) * v.coeff w = 0 :=
      (Int.nsmul_eq_mul _ _).symm.trans (congrArg (fun u : ZR X => u.coeff w) hsum)
    (Int.mul_eq_zero.mp hz).resolve_left (Int.ofNat_ne_zero.mpr Fintype.card_pos.ne')

private theorem finite_exceptions (b : ZR X) (w : X) :
    ∃ S : Set X, S.Finite ∧ ∀ z, z ∉ S → (a z * b).coeff w = 0 :=
  induction_linear (motive := fun v =>
    ∃ S : Set X, S.Finite ∧ ∀ z, z ∉ S → (a z * v).coeff w = 0) b
    ⟨∅, Set.finite_empty, fun z _ => congrArg (fun u : ZR X => u.coeff w) (mul_zero (a z))⟩
    (fun p q hp hq =>
      hp.elim fun S hS => hq.elim fun T hT =>
        ⟨S ∪ T, hS.1.union hT.1, fun z hz =>
          calc
            _ = (a z * p).coeff w + (a z * q).coeff w :=
              congrArg (fun u : ZR X => u.coeff w) (mul_add (a z) p q)
            _ = 0 + 0 := congrArg₂ (· + ·)
              (hS.2 z (fun h => hz (.inl h))) (hT.2 z (fun h => hz (.inr h)))
            _ = 0 := zero_add _⟩)
    (fun i n =>
      ⟨(fun z => z * i) ⁻¹' {w}, (Set.finite_singleton w).preimage (RightRack.bij i).1.injOn,
       fun z hz =>
        (congrArg (fun u : ZR X => u.coeff w) (single_mul_single z i 1 n)).trans
          (Finsupp.single_eq_of_ne (fun he => hz he.symm))⟩)

omit [Mul X] [RightRack X] in
private theorem avoid [Infinite X] (w : X) {S : Set X} (hS : S.Finite)
    {s : X → X} (hs : Surjective s) : ∃ z, z ∉ S ∧ s z ≠ w :=
  ((hS.image s).union (Set.finite_singleton w)).exists_notMem.elim fun x hx =>
    (hs x).elim fun z hz =>
      ⟨z, fun h => hx (.inl ⟨z, h, hz⟩), fun e => hx (.inr (hz.symm.trans e))⟩

private theorem infinite_column [Infinite X] (s t r : X → X)
    (hs : Surjective s) (ht : Surjective t) (hr : Injective r) (b : Δ X) (v : ZR X)
    (h : ∀ z, a (s z) - a (t z) - a (r z) * b.val = v) : v = 0 :=
  coeff_injective <| Finsupp.ext fun w =>
    (finite_exceptions b.val w).elim fun S hS =>
      have hfin : (r ⁻¹' S).Finite := hS.1.preimage hr.injOn
      have read : ∀ z, z ∉ r ⁻¹' S → v.coeff w = (a (s z)).coeff w - (a (t z)).coeff w :=
        fun z hz =>
          calc
            _ = ((a (s z)).coeff w - (a (t z)).coeff w) - (a (r z) * b.val).coeff w :=
              congrArg (fun u : ZR X => u.coeff w) (h z).symm
            _ = _ := sub_eq_self.mpr (hS.2 (r z) hz)
      le_antisymm
        ((avoid w hfin hs).elim fun z hz =>
          (read z hz.1).trans_le (sub_nonpos.mpr <|
            (read_a hz.2).trans_le (a_bounds (t z) w).1))
        ((avoid w hfin ht).elim fun z hz =>
          (read z hz.1).ge.trans' (sub_nonneg.mpr <|
            (read_a hz.2).trans_le (a_bounds (s z) w).1))

/-- The column lemma for the combinations of permutations that occur
in recognition. The last column may be reindexed by a bijection. -/
theorem columns (s t r : X → X) (hs : Surjective s) (ht : Surjective t) (hr : Bijective r)
    (b : Δ X)
    (h : ∀ z w, (a (s z) - a (s w)) - (a (t z) - a (t w)) =
       (a (r z) - a (r w)) * b.val) (z : X) :
    a (s z) - a (t z) = a (r z) * b.val :=
  let v := a (s z) - a (t z) - a (r z) * b.val
  have he : ∀ w, a (s w) - a (t w) - a (r w) * b.val = v := fun w =>
    sub_eq_zero.mp <|
      calc
        _ = ((a (s w) - a (t w)) - (a (s z) - a (t z))) -
              (a (r w) * b.val - a (r z) * b.val) := sub_sub_sub_comm _ _ _ _
        _ = 0 := sub_eq_zero.mpr <|
          (sub_sub_sub_comm _ _ _ _).trans ((h w z).trans (sub_mul _ _ _))
  sub_eq_zero.mp <| (finite_or_infinite X).elim
    (fun hfin => letI := hfin; finite_column s t r hs ht hr.2 b v he)
    (fun hinf => letI := hinf; infinite_column s t r hs ht hr.1 b v he)

end Columns

section SemiLatin
variable [SemiLatinKei X]

omit [SemiLatinKei X] in
private theorem left_map (z : X) (b : ZR X) :
    a z * b = mapDomain (fun i => z * i) b :=
  let F : ZR X →+ ZR X :=
    ⟨⟨mapDomain (fun i => z * i), mapDomain_zero _⟩, mapDomain_add _⟩
  have h : AddMonoidHom.mulLeft (a z) = F :=
    basis_ext fun x => (a_mul z x).trans mapDomain_single.symm
  DFunLike.congr_fun h b

private theorem left_injective (z : X) : Injective (fun b : ZR X => a z * b) :=
  fun p q h => mapDomain_injective (SemiLatinKei.left z)
    ((left_map z p).symm.trans (h.trans (left_map z q)))

theorem right_regular : RightRegular X :=
  fun b hb => RightRack.inhabited.elim fun z : X =>
    have h : ∀ v w : X, (a v - a w) - (a v - a w) = (a v - a w) * b.val :=
      fun v w => (sub_self _).trans (congrArg Subtype.val (hb (d v w))).symm
    Subtype.ext <| left_injective z <|
      (columns id id id surjective_id surjective_id bijective_id b h z).symm.trans
        ((sub_self _).trans (mul_zero _).symm)

/-- A fixed positive coefficient is read back in every column. -/
private theorem right_shift (s t : X → X) (b : Δ X) (hb : b ≠ 0)
    (h : ∀ z, a (s z) - a (t z) = a z * b.val) :
    ∃ x : X, ∀ z, s z = z * x :=
  RightRack.inhabited.elim fun o : X =>
    have ne : s o ≠ t o := fun e => hb <| Subtype.ext <| left_injective o <|
      (h o).symm.trans ((sub_eq_zero.mpr (congrArg a e)).trans (mul_zero _).symm)
    have read : ∀ z w, (a (s z) - a (t z)).coeff w =
        (Finsupp.mapDomain (fun i => z * i) b.val.coeff) w :=
      fun z w => congrArg (fun u : ZR X => u.coeff w) ((h z).trans (left_map z b.val))
    have hw : (Finsupp.mapDomain (fun i => o * i) b.val.coeff) (s o) = 1 :=
      (read o _).symm.trans (read_one ne)
    have hm : s o ∈ Set.range (fun i => o * i) := Classical.byContradiction fun hn =>
      one_ne_zero (hw.symm.trans (Finsupp.mapDomain_of_notMem_range b.val.coeff _ hn))
    hm.elim fun x hx =>
      have key : b.val.coeff x = 1 :=
        (Finsupp.mapDomain_apply_of_injective (SemiLatinKei.left o) b.val.coeff x).symm.trans
          ((congrArg (Finsupp.mapDomain (fun i => o * i) b.val.coeff) hx).trans hw)
      ⟨x, fun z => read_pos <| lt_of_lt_of_eq (zero_lt_one : (0 : ℤ) < 1) <|
        ((read z (z * x)).trans
          ((Finsupp.mapDomain_apply_of_injective (SemiLatinKei.left z) b.val.coeff x).trans
            key)).symm⟩

/-- Preservation of the differences by a surjective underlying map. -/
def ComesFromMap (T : Δ X →ₙ+* Δ X) : Prop :=
  ∃ t : X → X, Surjective t ∧ ∀ z w, T (d z w) = d (t z) (t w)

variable [RightRack Y]

/-- Recognition once the operators come from self-maps. The self-maps
need not be known to preserve the operation. -/
theorem recognize_maps (f : Δ Y →ₙ+* Δ X) (hf : Surjective f)
    (T : Y → Δ X →ₙ+* Δ X) (hT : Descent.IsDescent (translations Y) f T)
    (H : ∀ i, ComesFromMap (T i)) (i : Y) : ∃ x, T i = R x :=
  Classical.byCases
    (fun hex : ∃ j, f (d i j) ≠ 0 =>
      hex.elim fun j hj => (H i).elim fun s hs => (H j).elim fun t ht =>
        have cols : ∀ z w, (a (s z) - a (s w)) - (a (t z) - a (t w)) =
            (a z - a w) * (f (d i j)).val :=
          fun z w => congrArg Subtype.val
            ((congrArg₂ (· - ·) (hs.2 z w).symm (ht.2 z w).symm).trans
              (hT.diff i j (d z w)))
        (right_shift s t _ hj
          (columns s t id hs.1 ht.1 bijective_id (f (d i j)) cols)).elim fun x hx =>
            ⟨x, delta_ext fun z w => (hs.2 z w).trans <|
              (congrArg₂ d (hx z) (hx w)).trans (R_d _ _ _).symm⟩)
    (fun hnone =>
      have hz : ∀ j, f (d i j) = 0 := fun j => Classical.byContradiction fun n => hnone ⟨j, n⟩
      have fe : f = 0 := delta_ext fun j k =>
        calc
          f (d j k) = f (d i k - d i j) :=
            congrArg f (Subtype.ext (sub_sub_sub_cancel_left _ _ _).symm)
          _ = f (d i k) - f (d i j) := map_sub _ _ _
          _ = 0 := sub_eq_zero.mpr ((hz k).trans (hz j).symm)
      have all : ∀ p : Δ X, p = 0 := hf.forall.mpr fun p => DFunLike.congr_fun fe p
      RightRack.inhabited.elim fun x : X =>
        ⟨x, NonUnitalRingHom.ext fun _ => (all _).trans (all _).symm⟩)

end SemiLatin

section Differences

/-- Preservation of basis differences, without a prescribed ordering. -/
def PreservesDifferences (T : Δ X →ₙ+* Δ X) : Prop :=
  ∀ x y, ∃ u v, T (d x y) = d u v

private theorem read_d_neg {z w : X} (h : z ≠ w) : (d z w).val.coeff w = -1 :=
  (congrArg₂ (· - ·) (read_a h) (read_self w)).trans (zero_sub _)

private theorem read_d_le (x y z : X) : (d x y).val.coeff z ≤ 1 :=
  (sub_le_self _ (a_bounds y z).1).trans (a_bounds x z).2

/-- If the difference of two nonzero differences is a difference, then
the first or the second indices coincide. -/
theorem shared_index {x y z w s t : X} (hxy : x ≠ y) (hzw : z ≠ w)
    (e : d x y - d z w = d s t) : x = z ∨ y = w :=
  or_iff_not_imp_left.mpr fun hx => Classical.byContradiction fun hy =>
    have read : ∀ i, (d s t).val.coeff i = (d x y).val.coeff i - (d z w).val.coeff i :=
      fun i => congrArg (fun u : Δ X => u.val.coeff i) e.symm
    have nz : (d z w).val.coeff x ≤ 0 :=
      sub_nonpos.mpr ((read_a (Ne.symm hx)).trans_le (a_bounds w x).1)
    have pos : 0 ≤ (d x y).val.coeff w :=
      sub_nonneg.mpr ((read_a hy).trans_le (a_bounds x w).1)
    have hsx : s = x := read_pos <| lt_of_lt_of_eq
      (sub_pos.mpr <| lt_of_le_of_lt nz <| lt_of_lt_of_eq zero_lt_one (read_one hxy).symm)
      (read x).symm
    have hsw : s = w := read_pos <| lt_of_lt_of_eq
      (sub_pos.mpr <| lt_of_lt_of_le ((read_d_neg hzw).trans_lt (neg_lt_zero.mpr zero_lt_one)) pos)
      (read w).symm
    have ew : x = w := hsx.symm.trans hsw
    have hbad : (1 : ℤ) - -1 ≤ 1 :=
      ((read x).trans (congrArg₂ (· - ·) (read_one hxy)
        ((congrArg (d z w).val.coeff ew).trans (read_d_neg hzw)))).symm.trans_le
        (read_d_le s t x)
    (not_le_of_gt (show (1 : ℤ) < 1 - -1 from by decide)) hbad

omit [Mul X] in
private theorem common_index (u v : X → X) (o : X)
    (h : ∀ i j, i ≠ o → j ≠ o → u i = u j ∨ v i = v j) :
    (∃ c, ∀ i, i ≠ o → u i = c) ∨ ∃ c, ∀ i, i ≠ o → v i = c :=
  Classical.byCases
    (fun hex : ∃ i j, i ≠ o ∧ j ≠ o ∧ u i ≠ u j =>
      hex.elim fun i hi => hi.elim fun j hj =>
        have e := (h i j hj.1 hj.2.1).resolve_left hj.2.2
        Or.inr ⟨v i, fun k hk =>
          (h k i hk hj.1).elim
            (fun he => ((h k j hk hj.2.1).resolve_left
              (fun hkj => hj.2.2 (he.symm.trans hkj))).trans e.symm) id⟩)
    (fun hnone =>
      Classical.byCases
        (fun hex : ∃ i, i ≠ o => hex.elim fun i hi =>
          Or.inl ⟨u i, fun j hj => Classical.byContradiction fun hn =>
            hnone ⟨j, i, hj, hi, hn⟩⟩)
        (fun hempty => Or.inl ⟨o, fun i hi => False.elim (hempty ⟨i, hi⟩)⟩))

end Differences

section Signed

variable [SemiLatinKei X]

/-- Every involution carrying differences to differences is induced,
on differences, by a single map with a common choice of sign. -/
theorem signed_map (T : Δ X →ₙ+* Δ X) (hT : Involutive T) (h : PreservesDifferences T) :
    ∃ t : X → X, (∀ x y, T (d x y) = d (t x) (t y)) ∨
      (∀ x y, T (d x y) = d (t y) (t x)) :=
  RightRack.inhabited.elim fun o : X =>
    letI := Classical.typeDecidableEq X
    let u := fun x => (h x o).choose
    let v := fun x => (h x o).choose_spec.choose
    have e : ∀ x, T (d x o) = d (u x) (v x) :=
      fun x => (h x o).choose_spec.choose_spec
    have he : ∀ x y, T (d x y) = T (d x o) - T (d y o) :=
      fun x y => (congrArg T (d_sub x y o).symm).trans (map_sub T _ _)
    have hne : ∀ x, x ≠ o → u x ≠ v x :=
      fun x hx huv => hx <| d_eq_zero <| hT.injective <|
        (e x).trans ((congrArg (d (u x)) huv.symm).trans
          ((d_self _).trans (map_zero T).symm))
    have pair : ∀ x y, x ≠ o → y ≠ o → u x = u y ∨ v x = v y :=
      fun x y hx hy => (h x y).elim fun _ hs => hs.elim fun _ hr =>
        shared_index (hne x hx) (hne y hy) <|
          (congrArg₂ (· - ·) (e x).symm (e y).symm).trans ((he x y).symm.trans hr)
    (common_index u v o pair).elim
      (fun hleft => hleft.elim fun c hc =>
        let t := fun x => if x = o then c else v x
        have spec : ∀ x, T (d x o) = d c (t x) :=
          fun x => if hx : x = o then
            (congrArg (fun z => T (d z o)) hx).trans <|
              (congrArg T (d_self o)).trans <| (map_zero T).trans <|
              (d_self c).symm.trans <| congrArg (d c) (ite_eq_left hx).symm
          else (e x).trans (congrArg₂ d (hc x hx) (ite_eq_right hx).symm)
        ⟨t, .inr fun x y => (he x y).trans <|
          (congrArg₂ (· - ·) (spec x) (spec y)).trans <|
            Subtype.ext (sub_sub_sub_cancel_left _ _ _)⟩)
      (fun hright => hright.elim fun c hc =>
        let t := fun x => if x = o then c else u x
        have spec : ∀ x, T (d x o) = d (t x) c :=
          fun x => if hx : x = o then
            (congrArg (fun z => T (d z o)) hx).trans <|
              (congrArg T (d_self o)).trans <| (map_zero T).trans <|
              (d_self c).symm.trans <| congrArg (fun z => d z c) (ite_eq_left hx).symm
          else (e x).trans (congrArg₂ d (ite_eq_right hx).symm (hc x hx))
        ⟨t, .inl fun x y => (he x y).trans <|
          (congrArg₂ (· - ·) (spec x) (spec y)).trans (d_sub _ _ _)⟩)

omit [SemiLatinKei X] in
private theorem map_involutive (t : X → X)
    (e : ∀ x y, d (t (t x)) (t (t y)) = d x y) : Involutive t :=
  fun x => Classical.byContradiction fun hn =>
    hn <| read_pos (y := t (t (t (t x)))) <| lt_of_lt_of_eq (zero_lt_one : (0 : ℤ) < 1) <|
      ((congrArg (fun z : Δ X => z.val.coeff x) (e x (t (t x)))).trans
        (read_one (Ne.symm hn))).symm

private theorem mul_d_d (z w x y : X) :
    d (z * x) (w * x) - d (z * y) (w * y) = d z w * d x y :=
  (congrArg₂ (· - ·) (R_d x z w).symm (R_d y z w).symm).trans (R_diff _ _ _)

/-- The negative sign would force all products with fixed first index
to agree. This can happen here only for the one-element kei. -/
theorem negative_trivial (T : Δ X →ₙ+* Δ X) (t : X → X) (bt : Bijective t)
    (e : ∀ x y, T (d x y) = d (t y) (t x)) (x y : X) : x = y :=
  have spec : ∀ z w, T (d z w) = -d (t z) (t w) :=
    fun z w => (e z w).trans (d_reverse _ _)
  have he : ∀ z w,
      d (t (z * y)) (t (w * y)) - d (t (z * x)) (t (w * x)) = d (t z) (t w) * d (t x) (t y) :=
    fun z w =>
      calc
        _ = -d (t (z * x)) (t (w * x)) - -d (t (z * y)) (t (w * y)) :=
          (neg_sub_neg _ _).symm
        _ = T (d (z * x) (w * x)) - T (d (z * y) (w * y)) :=
          congrArg₂ (· - ·) (spec _ _).symm (spec _ _).symm
        _ = T (d z w * d x y) := (map_sub T _ _).symm.trans (congrArg T (mul_d_d _ _ _ _))
        _ = T (d z w) * T (d x y) := map_mul T _ _
        _ = -d (t z) (t w) * -d (t x) (t y) := congrArg₂ (· * ·) (spec _ _) (spec _ _)
        _ = _ := neg_mul_neg _ _
  have col : a (t y) - a (t (y * x)) = a (t y * t x) - a (t y) :=
    calc
      _ = a (t (y * y)) - a (t (y * x)) :=
        congrArg (fun z => a (t z) - a (t (y * x))) (SemiLatinKei.idem y).symm
      _ = a (t y) * (d (t x) (t y)).val :=
        columns (fun z => t (z * y)) (fun z => t (z * x)) t
          (bt.2.comp (RightRack.bij y).2) (bt.2.comp (RightRack.bij x).2)
          bt _ (fun z w => congrArg Subtype.val (he z w)) y
      _ = a (t y) * a (t x) - a (t y) * a (t y) := mul_sub _ _ _
      _ = _ := congrArg₂ (· - ·) (a_mul _ _)
        ((a_mul _ _).trans (congrArg a (SemiLatinKei.idem _)))
  Classical.byContradiction fun hn =>
    have ne : t y ≠ t (y * x) := fun h =>
      hn (SemiLatinKei.left y ((bt.1 h).symm.trans (SemiLatinKei.idem y).symm))
    have equal : t y * t x = t y := read_pos (y := t y) <| lt_of_lt_of_eq zero_lt_one
      ((read_one ne).symm.trans (congrArg (fun u : ZR X => u.coeff (t y)) col))
    hn (bt.1 (SemiLatinKei.left (t y) (equal.trans (SemiLatinKei.idem _).symm)))

/-- Reconstruct the underlying permutation. The proof uses the actual
basis-difference equations, without any finiteness hypothesis. -/
theorem permutation (T : Δ X →ₙ+* Δ X) (hT : Involutive T) (h : PreservesDifferences T) :
    ∃ t : X → X, Involutive t ∧ ∀ x y, T (d x y) = d (t x) (t y) :=
  (signed_map T hT h).elim fun t ht =>
    ht.elim
      (fun e =>
        have inv := map_involutive t fun x y =>
          (e (t x) (t y)).symm.trans ((congrArg T (e x y).symm).trans (hT _))
        ⟨t, inv, e⟩)
      (fun e =>
        have inv := map_involutive t fun x y =>
          (e (t y) (t x)).symm.trans ((congrArg T (e x y).symm).trans (hT _))
        ⟨t, inv, fun x y => (e x y).trans
          (congrArg₂ d (negative_trivial T t inv.bijective e (t y) (t x))
            (negative_trivial T t inv.bijective e (t x) (t y)))⟩)

end Signed

section Reconstruction

/-- Only self-surjections are relevant to the hypothesis on differences. -/
def DifferenceHypothesis (X : Type*) [Mul X] [RightRack X] : Prop :=
  ∀ (f : Δ X →ₙ+* Δ X), Surjective f → ∀ T : X → Δ X →ₙ+* Δ X,
    Descent.IsDescent (translations X) f T → ∀ i, PreservesDifferences (T i)

variable [SemiLatinKei X] [RightRack Y]

theorem recognized_self (hD : DifferenceHypothesis X) : Recognized X X :=
  fun f hf T hT => recognize_maps f hf T hT fun i =>
    have inv : Involutive (T i) := hT.kei i (R_involutive i (SemiLatinKei.inv i))
    (permutation _ inv (hD f hf T hT i)).elim fun t ht => ⟨t, ht.1.surjective, ht.2⟩

/-- Apply the self case to each descended endomorphism. The new source
is an arbitrary rack. Its own translations need not be involutions. -/
theorem recognized (hL : Descent.LeftRegularSquare (Δ X)) (hD : DifferenceHypothesis X) :
    Recognized X Y :=
  fun f hf T hT => recognize_maps f hf T hT fun i =>
    (reconstruct hL right_regular (recognized_self hD) (T i) (hT.onto i)).exists.elim
      fun t ht => ⟨t, ht.1, fun z w =>
        (DFunLike.congr_fun ht.2.symm (d z w)).trans (idealMap_d t _ _)⟩

/-- The isomorphism and surjection conclusions for a semi-Latin kei,
conditional on the left annihilator and difference hypotheses. -/
theorem reconstruction (hL : Descent.LeftRegularSquare (Δ X)) (hD : DifferenceHypothesis X) :
    (Bijective (extendSurj (Y := Y) (X := X)) ∧
     Bijective (restrictSurj (Y := Y) (X := X))) ∧
    (Bijective (extendIso (Y := Y) (X := X)) ∧
     Bijective (restrictIso (Y := Y) (X := X))) :=
  ⟨surjections hL right_regular (recognized hL hD),
   isomorphisms hL right_regular (recognized hL hD)⟩

end Reconstruction

end
end Reconstruction.Kei
