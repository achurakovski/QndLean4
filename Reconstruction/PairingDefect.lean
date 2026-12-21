module

public import Reconstruction.RackRing
public import Mathlib.Tactic.Abel

@[expose] public section

/-! # The defect of a descended involution

This file uses `Recognition.Δ` and the descended family of `Descent`.
The pairing is an integer-valued biadditive form with the identity
`P (p * q) r = P p (r * q)`.  The connected argument proves the needed
vanishing directly on maps to the integers.  First apply it to maps
killing all products, then to maps killing products of the form `r * (q * w)`.
-/

noncomputable section

namespace Reconstruction.Pairing

open Function Reconstruction.Recognition Reconstruction.Descent

variable {X Y A B : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]

abbrev Form (B : Type*) [AddCommGroup B] := B →+ B →+ ℤ

def Balanced (P : Form B) : Prop := ∀ p q r : B, P (p * q) r = P p (r * q)

def defect (P : Form B) (t : B →ₙ+* B) (p : B) : B →+ ℤ :=
  P (t p) - (P p).comp t.toAddMonoidHom

section Defect

variable {P : Form B} (hP : Balanced P) {D : Translations Y A}
  {f : A →ₙ+* B} {T : Y → B →ₙ+* B}
  (hT : IsDescent D f T) (hk : ∀ i, Involutive (D.R i))

include hP hT in
theorem defect_independent (i j : Y) (p r : B) :
    defect P (T i) p r = defect P (T j) p r :=
  have h : P (T i p) r - P (T j p) r = P p (T i r) - P p (T j r) :=
    calc
      _ = P (T i p - T j p) r := (DFunLike.congr_fun (map_sub P _ _) r).symm
      _ = P (p * f (D.d i j)) r := congrArg (fun z => P z r) (hT.diff i j p)
      _ = P p (r * f (D.d i j)) := hP _ _ _
      _ = P p (T i r - T j r) := congrArg (P p) (hT.diff i j r).symm
      _ = _ := map_sub _ _ _
  sub_eq_sub_iff_add_eq_add.mpr ((sub_eq_sub_iff_add_eq_add.mp h).trans (add_comm _ _))

include hP hT hk in
theorem defect_move (i : Y) (p q r : B) :
    defect P (T i) (p * q) r = defect P (T i) p (r * T i q) :=
  have h : T i (r * T i q) = T i r * q :=
    (map_mul (T i) _ _).trans (congrArg (T i r * ·) (hT.kei i (hk i) q))
  congrArg₂ (· - ·)
    ((congrArg (fun z => P z r) (map_mul (T i) p q)).trans (hP _ _ _))
    ((hP p q (T i r)).trans (congrArg (P p) h.symm))

include hP hT hk in
/-- The defect kills the right-nested third product. -/
theorem defect_vanishes (hf : Surjective f) (i : Y) (p r q w : B) :
    defect P (T i) p (r * (q * w)) = 0 :=
  let u := defect P (T i) p
  let g := u.comp <| (AddMonoidHom.mulLeft r).comp <|
    (AddMonoidHom.mulLeft q).comp f.toAddMonoidHom
  have move : ∀ j, u (r * T j q) = defect P (T i) (p * q) r := fun j =>
    (defect_independent hP hT i j p _).trans <|
      (defect_move hP hT hk j p q r).symm.trans <| defect_independent hP hT j i _ _
  have aux : ∀ j k, g (D.d j k) = 0 := fun j k =>
    calc
      _ = u (r * (T j q - T k q)) := congrArg (fun z => u (r * z)) (hT.diff j k q).symm
      _ = u (r * T j q - r * T k q) := congrArg u (mul_sub _ _ _)
      _ = u (r * T j q) - u (r * T k q) := map_sub _ _ _
      _ = 0 := sub_eq_zero.mpr ((move j).trans (move k).symm)
  have incl : AddSubgroup.closure {z | ∃ j k, D.d j k = z} ≤ g.ker :=
    (AddSubgroup.closure_le _).mpr fun _ hz =>
      Exists.elim hz fun j hj => Exists.elim hj fun k e =>
        e ▸ AddMonoidHom.mem_ker.mpr (aux j k)
  (hf w).elim fun a ha =>
    (congrArg (fun z => u (r * (q * z))) ha.symm).trans
      (AddMonoidHom.mem_ker.mp (incl (D.span.symm ▸ AddSubgroup.mem_top a)))

end Defect


section Connected

variable [Mul X] [RightRack X]

/-- Every pair is joined by a path of right translations.
In a kei, paths already allow inverses. -/
def Connected (X : Type*) [Mul X] : Prop :=
  ∀ x z : X, Relation.ReflTransGen (fun u v => ∃ y, u * y = v) x z

def edge (x y : X) := d (x * y) x

theorem edge_span (hc : Connected X) :
    AddSubgroup.closure {z : Δ X | ∃ x y, edge x y = z} = ⊤ :=
  let S := AddSubgroup.closure {z : Δ X | ∃ x y, edge x y = z}
  have aux : ∀ x z, d z x ∈ S := fun x z =>
    Relation.ReflTransGen.rec (motive := fun w _ => d w x ∈ S)
      ((show d x x = 0 from Subtype.ext (sub_self (a x))).symm ▸ S.zero_mem)
      (fun {b c} _ he ih => he.elim fun y hy =>
        have e : d c b + d b x = d c x := Subtype.ext (sub_add_sub_cancel _ _ _)
        have h : d c b ∈ S := AddSubgroup.subset_closure ⟨b, y, congrArg (d · b) hy⟩
        e ▸ S.add_mem h ih)
      (hc x z)
  have incl : AddSubgroup.closure {w : Δ X | ∃ i j, d i j = w} ≤ S :=
    (AddSubgroup.closure_le _).mpr fun _ hw =>
      hw.elim fun i hi => hi.elim fun j e => e ▸ aux j i
  S.eq_top_iff'.mpr fun p => incl ((span_d (X := X)).symm ▸ AddSubgroup.mem_top p)

variable (hk : ∀ x y : X, x * y * y = x) (hi : ∀ y : X, y * y = y)
  (hc : Connected X)

include hk in
theorem edge_neg (x y : X) : R y (edge x y) = -edge x y :=
  (R_d _ _ _).trans <| (congrArg (d · (x * y)) (hk x y)).trans <|
    Subtype.ext (neg_sub (a (x * y)) (a x)).symm

include hk hc in
theorem sign_of_kills_square (φ : Δ X →+ ℤ) (h : ∀ u v, φ (u * v) = 0)
    (i : X) (p : Δ X) : φ (R i p) = -φ p :=
  let g := φ.comp (R i).toAddMonoidHom
  have he : ∀ x y, g (edge x y) = -φ (edge x y) := fun x y =>
    calc
      _ = φ (R y (edge x y)) := sub_eq_zero.mp <|
        (map_sub φ _ _).symm.trans <| (congrArg φ (R_diff i y _)).trans (h _ _)
      _ = φ (-edge x y) := congrArg φ (edge_neg hk x y)
      _ = _ := map_neg φ _
  AddMonoidHom.eqOn_closure (f := g) (g := -φ) (s := {z | ∃ x y, edge x y = z})
    (fun {_} hz => hz.elim fun x hx => hx.elim fun y e => e ▸ he x y)
    ((edge_span hc).symm ▸ AddSubgroup.mem_top p)

include hi in
theorem edge_eq (x y : X) : R y (d x y) - d x y = edge x y :=
  have hh : R y (d x y) = d (x * y) y :=
    (R_d y x y).trans (congrArg (d (x * y)) (hi y))
  (congrArg (· - d x y) hh).trans (Subtype.ext (sub_sub_sub_cancel_right _ _ _))

include hk hi hc in
/-- Every functional killing the square has 2-divisible image. -/
theorem image_halves (φ : Δ X →+ ℤ) (h : ∀ u v, φ (u * v) = 0)
    (p : Δ X) : ∃ q, φ p = φ q + φ q :=
  have he : ∀ x y, φ (edge x y) = φ (-d x y) + φ (-d x y) := fun x y =>
    calc
      _ = φ (R y (d x y) - d x y) := congrArg φ (edge_eq hi x y).symm
      _ = φ (R y (d x y)) - φ (d x y) := map_sub φ _ _
      _ = -φ (d x y) - φ (d x y) :=
        congrArg (· - φ (d x y)) (sign_of_kills_square hk hc φ h y _)
      _ = _ := (sub_eq_add_neg _ _).trans <|
        congrArg₂ (· + ·) (map_neg φ _).symm (map_neg φ _).symm
  AddSubgroup.closure_induction (k := {z : Δ X | ∃ x y, edge x y = z})
    (p := fun z _ => ∃ q, φ z = φ q + φ q)
    (fun _ hz => hz.elim fun x hx => hx.elim fun y e => ⟨-d x y, e ▸ he x y⟩)
    ⟨0, (congrArg (φ 0 + ·) (map_zero φ)).trans (add_zero _) |>.symm⟩
    (fun x y _ _ hx hy =>
      let ⟨u, hu⟩ := hx
      let ⟨v, hv⟩ := hy
      ⟨u + v, calc
         φ (x + y) = φ x + φ y := map_add φ _ _
         _ = (φ u + φ u) + (φ v + φ v) := congrArg₂ (· + ·) hu hv
         _ = (φ u + φ v) + (φ u + φ v) := add_add_add_comm _ _ _ _
         _ = _ := congrArg₂ (· + ·) (map_add φ _ _).symm (map_add φ _ _).symm⟩)
    (fun x _ hx =>
      let ⟨u, hu⟩ := hx
      ⟨-u, calc
         φ (-x) = -φ x := map_neg φ _
         _ = -(φ u + φ u) := congrArg Neg.neg hu
         _ = -φ u + -φ u := neg_add_rev _ _
         _ = _ := congrArg₂ (· + ·) (map_neg φ _).symm (map_neg φ _).symm⟩)
    ((edge_span hc).symm ▸ AddSubgroup.mem_top p)

/-- The only subgroup of the integers on which doubling is onto is zero. -/
theorem zero_of_halves {S : Type*} (φ : S → ℤ)
    (half : ∀ p : S, ∃ q, φ p = φ q + φ q) (p : S) : φ p = 0 :=
  have hz : ∀ n : ℕ, ∀ x : S, (φ x).natAbs = n → φ x = 0 :=
    fun n => Nat.strongRecOn (motive := fun n => ∀ x : S, (φ x).natAbs = n → φ x = 0)
      n fun n ih x hn =>
        let ⟨y, hy⟩ := half x
        have en : n = (φ y).natAbs + (φ y).natAbs :=
          calc
            _ = (φ x).natAbs := hn.symm
            _ = (2 * φ y).natAbs := congrArg Int.natAbs (hy.trans (two_mul _).symm)
            _ = (2 : ℕ) * (φ y).natAbs := Int.natAbs_mul _ _
            _ = _ := two_mul _
        have h0 : φ y = 0 := Classical.byContradiction fun h =>
            have lt : (φ y).natAbs < n := en.symm ▸ Nat.lt_add_of_pos_right (Int.natAbs_pos.mpr h)
            h (ih _ lt y rfl)
        hy.trans ((congrArg₂ (· + ·) h0 h0).trans (zero_add _))
  hz _ p rfl

include hk hi hc in
theorem vanish_on_square (φ : Δ X →+ ℤ) (h : ∀ p q, φ (p * q) = 0)
    (z : Δ X) : φ z = 0 :=
  zero_of_halves φ (image_halves hk hi hc φ h) z

variable {P : Form (Δ X)} (hP : Balanced P)

include hk hi hc hP in
theorem connected_left (hpos : ∀ p : Δ X, P p p = 0 → p = 0) :
    LeftRegularSquare (Δ X) :=
  fun b h =>
    have hz : ∀ z, b * z = 0 := fun z =>
      let ψ := (P (b * z)).comp (AddMonoidHom.mulLeft b)
      have hh : ∀ x y, ψ (x * y) = 0 := fun x y =>
        (congrArg (P (b * z)) (h x y)).trans (map_zero _)
      hpos _ (vanish_on_square hk hi hc ψ hh z)
    have hh : ∀ x y, P b (x * y) = 0 := fun x y =>
      (hP b y x).symm.trans <| (DFunLike.congr_fun (congrArg P (hz y)) x).trans <|
        DFunLike.congr_fun (map_zero P) x
    hpos b (vanish_on_square hk hi hc (P b) hh b)

variable {D : Translations Y A} {f : A →ₙ+* Δ X} {T : Y → Δ X →ₙ+* Δ X}
  (hT : IsDescent D f T) (hkY : ∀ i, Involutive (D.R i)) (hf : Surjective f)

include hk hi hc hP hT hkY hf in
theorem connected_defect (i : Y) (p r : Δ X) : defect P (T i) p r = 0 :=
  vanish_on_square hk hi hc (defect P (T i) p) (fun u v =>
    vanish_on_square hk hi hc ((defect P (T i) p).comp (AddMonoidHom.mulLeft u))
      (defect_vanishes hP hT hkY hf i p u) v) r

include hk hi hc hP hT hkY hf in
theorem connected_isometry (i : Y) (p r : Δ X) :
    P (T i p) (T i r) = P p r :=
  have hh : P (T i p) (T i r) = P p (T i (T i r)) :=
    sub_eq_zero.mp (connected_defect hk hi hc hP hT hkY hf i p (T i r))
  hh.trans (congrArg (P p) (hT.kei i (hkY i) r))

end Connected

section Shift

variable [Mul X] [RightRack X]
  (hk : ∀ x y : X, x * y * y = x) (hi : ∀ y : X, y * y = y)

include hi in
theorem neg_square (x y : X) :
    -(d x y * d x y) = d (x * y) x + d (y * x) y := by
  rw [← R_diff, R_d, R_d, hi x, hi y]
  apply Subtype.ext
  change -((a x - a (y * x)) - (a (x * y) - a y)) =
    a (x * y) - a x + (a (y * x) - a y)
  abel

include hk in
theorem conjugate (x y : X) (p : Δ X) : R (x * y) p = R y (R x (R y p)) :=
  (congrArg (R (x * y)) (R_involutive y (fun z => hk z y) p).symm).trans
    (R_rack y x (R y p)).symm

/-- The square of the product of two right translations. -/
def doubleShift (x y : X) (p : Δ X) := R x (R y (R x (R y p)))

include hk hi in
theorem shift_identity (x y : X) (p : Δ X) :
    doubleShift x y p + doubleShift y x p - (p + p) =
      (R y p + R x p) * -(d x y * d x y) := by
  rw [neg_square hi, mul_add, ← R_diff, ← R_diff]
  simp only [conjugate hk, map_add, R_involutive x (fun z => hk z x) p,
    R_involutive y (fun z => hk z y) p, doubleShift]
  abel

include hk hi in
theorem shift_mod_nested (φ : Δ X →+ ℤ) (h : ∀ r q w, φ (r * (q * w)) = 0)
    (x y : X) (p : Δ X) :
    φ (doubleShift x y p + doubleShift y x p) = φ (p + p) :=
  sub_eq_zero.mp <|
    calc
      _ = φ (doubleShift x y p + doubleShift y x p - (p + p)) := (map_sub φ _ _).symm
      _ = φ ((R y p + R x p) * -(d x y * d x y)) := congrArg φ (shift_identity hk hi _ _ _)
      _ = φ (-((R y p + R x p) * (d x y * d x y))) := congrArg φ (mul_neg _ _)
      _ = 0 := (map_neg φ _).trans ((congrArg Neg.neg (h _ _ _)).trans neg_zero)

end Shift

section Change

variable [Mul X]

variable {P : Form (Δ X)} (hP : Balanced P) (hs : ∀ u v, P u v = P v u)
  {D : Translations Y A} {f : A →ₙ+* Δ X} {T : Y → Δ X →ₙ+* Δ X}
  (hT : IsDescent D f T) (hkY : ∀ i, Involutive (D.R i)) (hf : Surjective f)

def change (P : Form (Δ X)) (t : Δ X →ₙ+* Δ X) (p : Δ X) : Δ X →+ ℤ :=
  (defect P t p).comp t.toAddMonoidHom

include hT hkY in
theorem change_apply (P : Form (Δ X)) (i : Y) (p r : Δ X) :
    change P (T i) p r = P (T i p) (T i r) - P p r :=
  congrArg (P (T i p) (T i r) - ·) (congrArg (P p) (hT.kei i (hkY i) r))

include hT hkY hs in
theorem change_symm (i : Y) (p r : Δ X) :
    change P (T i) p r = change P (T i) r p :=
  (change_apply hT hkY P i _ _).trans <|
    (congrArg₂ (· - ·) (hs _ _) (hs _ _)).trans (change_apply hT hkY P i _ _).symm

include hP hT hkY hf in
theorem change_vanishes (i : Y) (p r q w : Δ X) :
    change P (T i) p (r * (q * w)) = 0 := by
  simp only [change, AddMonoidHom.comp_apply, NonUnitalRingHom.coe_toAddMonoidHom,
    map_mul, defect_vanishes hP hT hkY hf]

variable [RightRack X] (hk : ∀ x y : X, x * y * y = x) (hi : ∀ y : X, y * y = y)

include hP hT hkY hf hk hi in
/-- The descended involution preserves pairings against a second difference. -/
theorem shift_pairing (i : Y) (a : Δ X) (x y : X) (p : Δ X) :
    let b := doubleShift x y p + doubleShift y x p - (p + p)
    P (T i a) (T i b) = P a b :=
  let b := doubleShift x y p + doubleShift y x p - (p + p)
  sub_eq_zero.mp <|
    calc
      _ = change P (T i) a b := (change_apply hT hkY P i a b).symm
      _ = _ := map_sub (change P (T i) a) _ _
      _ = 0 := sub_eq_zero.mpr <| shift_mod_nested hk hi _
        (change_vanishes hP hT hkY hf i a) x y p

end Change

end Reconstruction.Pairing
