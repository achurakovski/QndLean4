module

public import Reconstruction.TranslationDescent
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.NonUnitalSubring.Basic

@[expose] public section

/-!
# Rack rings, the augmentation ideal and recognition

`MonoidAlgebra ℤ X` is the free abelian group on `X`, with its
usual multiplication on singletons. Only a binary operation on `X`
is required for the nonunital, nonassociative ring structure.
Here multiplication on `X` means the right rack operation.
-/

namespace Reconstruction.Recognition

noncomputable section

open Function MonoidAlgebra

variable {X Y : Type*} [Mul X] [Mul Y]

/-- Right rack conventions, including nonemptiness. -/
class RightRack (X : Type*) [Mul X] : Prop where
  inhabited : Nonempty X
  bij : ∀ i : X, Bijective (fun x => x * i)
  dist : ∀ x y i : X, (x * y) * i = (x * i) * (y * i)

/-- The integral ring, with coefficients in `X →₀ ℤ`. -/
abbrev ZR (X : Type*) := MonoidAlgebra ℤ X

section Additive

omit [Mul X] in
def a (x : X) : ZR X := single x 1

omit [Mul X] in
theorem a_inj : Injective (a (X := X)) := single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0)

omit [Mul X] in
theorem basis_ext {C : Type*} [AddMonoid C] {F G : ZR X →+ C}
    (h : ∀ x, F (a x) = G (a x)) : F = G :=
  addHom_ext' fun x => AddMonoidHom.ext_int (h x)

end Additive

theorem a_mul (x y : X) : a x * a y = a (x * y) :=
  (single_mul_single x y (1 : ℤ) 1).trans (congrArg (single (x * y)) (one_mul _))

def ones (X : Type*) [Mul X] : X →ₙ* ℤ where
  toFun := fun _ => 1
  map_mul' := fun _ _ => (one_mul _).symm

/-- Augmentation is multiplicative without an associativity hypothesis. -/
def aug : ZR X →ₙ+* ℤ where
  toAddMonoidHom := liftNC (RingHom.id ℤ).toAddMonoidHom (ones X)
  map_mul' := fun u v => liftNC_mul (RingHom.id ℤ) (ones X) u v
    (fun {_ _} _ => Commute.one_right _)

theorem aug_a (x : X) : aug (a x) = 1 :=
  (liftNC_single (RingHom.id ℤ).toAddMonoidHom (ones X) x 1).trans (one_mul _)

/-- The augmentation ideal with the inherited nonassociative product. -/
def delta (X : Type*) [Mul X] : NonUnitalSubring (ZR X) where
  toAddSubgroup := (aug (X := X)).toAddMonoidHom.ker
  mul_mem' {x y} hx _ := (map_mul aug x y).trans
    ((show aug x = 0 from hx) ▸ zero_mul (aug y))

abbrev Δ (X : Type*) [Mul X] := ↥(delta X)

def d (x y : X) : Δ X :=
  ⟨a x - a y, (map_sub aug (a x) (a y)).trans (sub_eq_zero.mpr ((aug_a x).trans (aug_a y).symm))⟩

theorem d_eq_zero {x y : X} (h : d x y = 0) : x = y :=
  a_inj (sub_eq_zero.mp (congrArg Subtype.val h))

/-- Extension by the basis rule `a i ↦ a (φ i)`. -/
def extend (φ : Y →ₙ* X) : ZR Y →ₙ+* ZR X :=
  mapDomainNonUnitalRingHom ℤ φ

theorem extend_a (φ : Y →ₙ* X) (i : Y) : extend φ (a i) = a (φ i) :=
  mapDomain_single

theorem extend_onto (φ : Y →ₙ* X) (hφ : Surjective φ) : Surjective (extend φ) :=
  fun x => (Finsupp.mapDomain_surjective hφ x.coeff).elim fun y hy =>
    ⟨ofCoeff y, (congrArg ofCoeff hy).trans (ofCoeff_coeff x)⟩

theorem extend_inj (φ : Y →ₙ* X) (hφ : Injective φ) : Injective (extend φ) :=
  mapDomain_injective hφ

theorem extend_unique : Injective (extend (Y := Y) (X := X)) :=
  fun φ ψ e => MulHom.ext fun i => a_inj <|
    (extend_a φ i).symm.trans ((congrArg (fun F : ZR Y →ₙ+* ZR X => F (a i)) e).trans
      (extend_a ψ i))

theorem aug_extend (φ : Y →ₙ* X) (x : ZR Y) : aug (extend φ x) = aug x :=
  have h : (aug.comp (extend φ)).toAddMonoidHom = (aug (X := Y)).toAddMonoidHom :=
    basis_ext fun i => (congrArg aug (extend_a φ i)).trans ((aug_a _).trans (aug_a i).symm)
  DFunLike.congr_fun h x

/-- All right translations are unchanged after applying the kink to the index. -/
theorem kink [RightRack Y] (z i : Y) : z * (i * i) = z * i :=
  ((RightRack.bij i).2 z).elim fun w hw =>
    calc
      _ = (w * i) * (i * i) := congrArg (· * (i * i)) hw.symm
      _ = (w * i) * i := (RightRack.dist w i i).symm
      _ = _ := congrArg (· * i) hw

/-- Every nonzero multiplicative integer-valued additive map is the augmentation. -/
theorem aug_unique [RightRack Y] (g : ZR Y →ₙ+* ℤ)
    (nonzero : ∃ w, g w ≠ 0) (x : ZR Y) : g x = aug x :=
  have nz : ∀ i, g (a i) ≠ 0 := fun i hi =>
    have zero : g.toAddMonoidHom = 0 :=
      basis_ext fun j => ((RightRack.bij i).2 j).elim fun k hk =>
        calc
          g (a j) = g (a k * a i) := congrArg g ((congrArg a hk.symm).trans (a_mul k i).symm)
          _ = g (a k) * g (a i) := map_mul _ _ _
          _ = 0 := (congrArg (g (a k) * ·) hi).trans (mul_zero _)
    nonzero.elim fun w hw => hw (DFunLike.congr_fun zero w)
  have he : g.toAddMonoidHom = (aug (X := Y)).toAddMonoidHom :=
    basis_ext fun i =>
      have h : g (a (i * i)) = g (a i) :=
        mul_left_cancel₀ (nz i) <|
          calc
            _ = g (a i * a (i * i)) := (map_mul g _ _).symm
            _ = g (a (i * (i * i))) := congrArg g (a_mul _ _)
            _ = g (a (i * i)) := congrArg (fun j => g (a j)) (kink i i)
            _ = g (a i * a i) := congrArg g (a_mul _ _).symm
            _ = _ := map_mul g _ _
      calc
        g (a i) = 1 := mul_left_cancel₀ (nz i) <|
          (map_mul g _ _).symm.trans ((congrArg g (a_mul i i)).trans (h.trans (mul_one _).symm))
        _ = aug (a i) := (aug_a _).symm
  DFunLike.congr_fun he x

theorem preserves_aug [RightRack Y] [RightRack X]
    (F : ZR Y →ₙ+* ZR X) (hF : Surjective F) (x : ZR Y) : aug (F x) = aug x :=
  aug_unique (aug.comp F)
    (RightRack.inhabited.elim fun i : X => (hF (a i)).elim fun w hw =>
      ⟨w, ne_of_eq_of_ne ((congrArg aug hw).trans (aug_a i)) one_ne_zero⟩) x

/-- Restrict an augmentation-preserving homomorphism to the ideal. -/
def restrict (F : ZR Y →ₙ+* ZR X) (h : ∀ x, aug (F x) = aug x) : Δ Y →ₙ+* Δ X :=
  NonUnitalRingHom.codRestrict (F.comp (NonUnitalSubringClass.subtype (delta Y))) (delta X)
    (fun u => (h u.val).trans u.property)

theorem restrict_onto (F : ZR Y →ₙ+* ZR X) (h : ∀ x, aug (F x) = aug x)
    (hF : Surjective F) : Surjective (restrict F h) :=
  fun x => (hF x.val).elim fun y hy =>
    ⟨⟨y, (h y).symm.trans ((congrArg aug hy).trans x.property)⟩, Subtype.ext hy⟩

theorem restrict_inj_iff (F : ZR Y →ₙ+* ZR X) (h : ∀ x, aug (F x) = aug x) :
    Injective (restrict F h) ↔ Injective F :=
  ⟨fun inj x y e =>
    let z : Δ Y := ⟨x - y, (map_sub aug x y).trans
      (sub_eq_zero.mpr ((h x).symm.trans ((congrArg aug e).trans (h y))))⟩
    have hz : restrict F h z = restrict F h 0 :=
      Subtype.ext (((map_sub F x y).trans (sub_eq_zero.mpr e)).trans (map_zero F).symm)
    sub_eq_zero.mp (congrArg Subtype.val (inj hz)),
   fun inj _ _ e => Subtype.ext (inj (congrArg Subtype.val e))⟩

def idealMap (φ : Y →ₙ* X) : Δ Y →ₙ+* Δ X := restrict (extend φ) (aug_extend φ)

theorem idealMap_d (φ : Y →ₙ* X) (i j : Y) :
    idealMap φ (d i j) = d (φ i) (φ j) :=
  Subtype.ext ((map_sub (extend φ) (a i) (a j)).trans
    (congrArg₂ (· - ·) (extend_a φ i) (extend_a φ j)))

theorem idealMap_onto (φ : Y →ₙ* X) (hφ : Surjective φ) : Surjective (idealMap φ) :=
  restrict_onto _ _ (extend_onto φ hφ)

/-- A missing index gives a coefficient that vanishes on the whole image. -/
theorem onto_of_idealMap_onto [RightRack Y]
    (φ : Y →ₙ* X) (hφ : Surjective (idealMap φ)) : Surjective φ :=
  fun x => Classical.byContradiction fun hx : x ∉ Set.range φ =>
    RightRack.inhabited.elim fun i : Y =>
      (hφ (d x (φ i))).elim fun v hv =>
        have h₀ : (idealMap φ v).val.coeff x = 0 :=
          Finsupp.mapDomain_of_notMem_range v.val.coeff x hx
        have h₁ : (d x (φ i)).val.coeff x = 1 :=
          calc
            _ = (Finsupp.single x (1 : ℤ)) x - (Finsupp.single (φ i) (1 : ℤ)) x := rfl
            _ = 1 - 0 := congrArg₂ (· - ·) Finsupp.single_eq_same
              (Finsupp.single_eq_of_ne (fun h => hx ⟨i, h.symm⟩))
            _ = 1 := sub_zero _
        one_ne_zero (h₁.symm.trans ((congrArg (fun z : Δ X => z.val.coeff x) hv.symm).trans h₀))

/-- Splitting the augmentation at a basis vector. -/
private def reduce (o : X) : ZR X →+ Δ X :=
  (AddMonoidHom.id (ZR X) - (singleAddHom o).comp aug.toAddMonoidHom).codRestrict
    (delta X) fun x =>
    (map_sub aug x (single o (aug x))).trans (sub_eq_zero.mpr
      (((liftNC_single (RingHom.id ℤ).toAddMonoidHom (ones X) o (aug x)).trans
        (mul_one (aug x))).symm))

private theorem reduce_d (o x : X) : reduce o (a x) = d x o :=
  Subtype.ext (congrArg (fun z => a x - single o z) (aug_a x))

private theorem reduce_id (o : X) (v : Δ X) : reduce o v.val = v :=
  Subtype.ext <|
    calc
      v.val - single o (aug v.val) = v.val - single o 0 :=
        congrArg (fun z => v.val - single o z) (show aug v.val = 0 from v.property)
      _ = v.val - 0 := congrArg (v.val - ·) (single_zero o)
      _ = v.val := sub_zero _

theorem span_d [RightRack X] :
    AddSubgroup.closure {z : Δ X | ∃ i j, d i j = z} = ⊤ :=
  RightRack.inhabited.elim fun o : X =>
    let S := AddSubgroup.closure {z : Δ X | ∃ i j, d i j = z}
    have h : ∀ u : ZR X, reduce o u ∈ S := fun u =>
      induction_linear (motive := fun w => reduce o w ∈ S) u
        ((map_zero (reduce o)).symm ▸ S.zero_mem)
        (fun v w hv hw => (map_add (reduce o) v w).symm ▸ S.add_mem hv hw)
        (fun x n =>
          have he : n • a x = single x n :=
            (smul_single n x (1 : ℤ)).trans (congrArg (single x) (mul_one n))
          have hmem : reduce o (a x) ∈ S :=
            AddSubgroup.subset_closure ⟨x, o, (reduce_d o x).symm⟩
          he ▸ (map_zsmul (reduce o) n (a x)).symm ▸ S.zsmul_mem hmem n)
    (S.eq_top_iff').mpr fun v => reduce_id o v ▸ h v.val

theorem delta_ext [RightRack Y] {f g : Δ Y →ₙ+* Δ X}
    (h : ∀ i j, f (d i j) = g (d i j)) : f = g :=
  NonUnitalRingHom.ext fun v =>
    AddMonoidHom.eqOn_closure (f := f.toAddMonoidHom) (g := g.toAddMonoidHom)
      (s := {z | ∃ i j, d i j = z})
      (fun {_} hz => Exists.elim hz fun i hi => Exists.elim hi fun j hj => hj ▸ h i j)
      ((span_d (X := Y)).symm ▸ AddSubgroup.mem_top v)

section Rack

variable [RightRack X] [RightRack Y]

def shift (i : X) : X →ₙ* X where
  toFun x := x * i
  map_mul' x y := RightRack.dist x y i

/-- Translations restrict to endomorphisms of the integral ideal. -/
def R (i : X) : Δ X →ₙ+* Δ X := idealMap (shift i)

theorem val_R (i : X) (p : Δ X) : (R i p).val = p.val * a i :=
  have h : (extend (shift i)).toAddMonoidHom = AddMonoidHom.mulRight (a i) :=
    basis_ext fun x => (extend_a (shift i) x).trans (a_mul x i).symm
  DFunLike.congr_fun h p.val

theorem R_diff (i j : X) (p : Δ X) : R i p - R j p = p * d i j :=
  Subtype.ext <| (congrArg₂ (· - ·) (val_R i p) (val_R j p)).trans
    (mul_sub p.val (a i) (a j)).symm

theorem R_d (i x y : X) : R i (d x y) = d (x * i) (y * i) :=
  idealMap_d _ _ _

theorem R_rack (i j : X) (p : Δ X) : R i (R j p) = R (j * i) (R i p) :=
  have h : (R i).comp (R j) = (R (j * i)).comp (R i) :=
    delta_ext fun x y =>
      calc
        R i (R j (d x y)) = R i (d (x * j) (y * j)) := congrArg _ (R_d _ _ _)
        _ = d ((x * j) * i) ((y * j) * i) := R_d _ _ _
        _ = d ((x * i) * (j * i)) ((y * i) * (j * i)) :=
          congrArg₂ d (RightRack.dist _ _ _) (RightRack.dist _ _ _)
        _ = R (j * i) (d (x * i) (y * i)) := (R_d _ _ _).symm
        _ = R (j * i) (R i (d x y)) := congrArg _ (R_d _ _ _).symm
  DFunLike.congr_fun h p

theorem R_involutive (i : X) (hi : ∀ x : X, x * i * i = x) : Involutive (R i) :=
  have h : (R i).comp (R i) = NonUnitalRingHom.id (Δ X) :=
    delta_ext fun x y =>
      calc
        R i (R i (d x y)) = R i (d (x * i) (y * i)) := congrArg _ (R_d _ _ _)
        _ = d (x * i * i) (y * i * i) := R_d _ _ _
        _ = d x y := congrArg₂ d (hi x) (hi y)
  fun p => DFunLike.congr_fun h p

/-- The actual integral ideal supplies all source data of the descent lemma. -/
def translations (X : Type*) [Mul X] [RightRack X] : Descent.Translations X (Δ X) where
  op := (· * ·)
  R := R
  d := d
  onto i := idealMap_onto (shift i) (RightRack.bij i).2
  diff := R_diff
  rack := R_rack
  span := span_d

/-- The right annihilator of the target augmentation ideal is zero. -/
def RightRegular (X : Type*) [Mul X] : Prop :=
  ∀ b : Δ X, (∀ p : Δ X, p * b = 0) → b = 0

theorem R_injective (hR : RightRegular X) : Injective (R (X := X)) :=
  fun i j he => d_eq_zero <| hR _ fun p =>
    (R_diff i j p).symm.trans (sub_eq_zero.mpr (DFunLike.congr_fun he p))

omit [RightRack X] [RightRack Y] in
/-- If two maps on the full ring restrict to the same surjection on
the ideals, they agree. The argument works on every element, not only
on the chosen basis. -/
theorem restrict_unique (hR : RightRegular X)
    (F G : ZR Y →ₙ+* ZR X) (hF : ∀ x, aug (F x) = aug x)
    (hG : ∀ x, aug (G x) = aug x) (onto : Surjective (restrict F hF))
    (e : restrict F hF = restrict G hG) : F = G :=
  have agree : ∀ p : Δ Y, F p.val = G p.val := fun p =>
    congrArg Subtype.val (DFunLike.congr_fun e p)
  NonUnitalRingHom.ext fun x =>
    let b : Δ X := ⟨F x - G x, (map_sub aug (F x) (G x)).trans
      (sub_eq_zero.mpr ((hF x).trans (hG x).symm))⟩
    have hb : b = 0 := hR b (onto.forall.mpr fun p =>
      let q : Δ Y := ⟨p.val * x, (map_mul aug p.val x).trans
        ((congrArg (· * aug x) (show aug p.val = 0 from p.property)).trans (zero_mul _))⟩
      Subtype.ext <|
        calc
          F p.val * (F x - G x) = F p.val * F x - F p.val * G x := mul_sub _ _ _
          _ = 0 := sub_eq_zero.mpr <|
            (map_mul F p.val x).symm.trans <| (agree q).trans <|
              (map_mul G p.val x).trans (congrArg (· * G x) (agree p).symm))
    sub_eq_zero.mp (congrArg Subtype.val hb)

/-- For each translation of the source there is a translated operator
on the target. Existence of the descended family itself is automatic
under the separate left annihilator condition. -/
def Recognized (X Y : Type*) [Mul X] [Mul Y] [RightRack X] [RightRack Y] : Prop :=
  ∀ (f : Δ Y →ₙ+* Δ X), Surjective f → ∀ T : Y → Δ X →ₙ+* Δ X,
    Descent.IsDescent (translations Y) f T → ∀ i, ∃ x, T i = R x

private theorem preserve_op (hR : RightRegular X)
    {f : Δ Y →ₙ+* Δ X} {T : Y → Δ X →ₙ+* Δ X}
    (hT : Descent.IsDescent (translations Y) f T)
    (φ : Y → X) (e : ∀ i, T i = R (φ i)) (j i : Y) :
    φ (j * i) = φ j * φ i :=
  R_injective hR <| NonUnitalRingHom.ext <| (hT.onto i).forall.mpr fun p =>
    calc
      R (φ (j * i)) (T i p) = T (j * i) (T i p) := DFunLike.congr_fun (e _).symm _
      _ = T i (T j p) := (hT.rack i j p).symm
      _ = R (φ i) (R (φ j) p) := congrArg₂
        (fun S : Δ X →ₙ+* Δ X => fun u => S u) (e i) (DFunLike.congr_fun (e j) p)
      _ = R (φ j * φ i) (R (φ i) p) := R_rack _ _ _
      _ = R (φ j * φ i) (T i p) := congrArg _ (DFunLike.congr_fun (e i).symm p)

private theorem preserve_d (hR : RightRegular X)
    {f : Δ Y →ₙ+* Δ X} {T : Y → Δ X →ₙ+* Δ X}
    (hT : Descent.IsDescent (translations Y) f T)
    (φ : Y → X) (e : ∀ i, T i = R (φ i)) (i j : Y) :
    d (φ i) (φ j) = f (d i j) :=
  sub_eq_zero.mp <| hR _ fun p =>
    (mul_sub _ _ _).trans <| sub_eq_zero.mpr <|
      calc
        _ = R (φ i) p - R (φ j) p := (R_diff _ _ _).symm
        _ = T i p - T j p :=
          congrArg₂ (· - ·) (DFunLike.congr_fun (e i).symm p) (DFunLike.congr_fun (e j).symm p)
        _ = p * f (d i j) := hT.diff i j p

/-- Recover the unique source map directly from a surjection of ideals. -/
theorem reconstruct (hL : Descent.LeftRegularSquare (Δ X)) (hR : RightRegular X)
    (h : Recognized X Y) (f : Δ Y →ₙ+* Δ X) (hf : Surjective f) :
    ∃! φ : Y →ₙ* X, Surjective φ ∧ idealMap φ = f :=
  (Descent.descent (translations Y) f hf hL).exists.elim fun T hT =>
    let φ := fun i => Classical.choose (h f hf T hT i)
    have e : ∀ i, T i = R (φ i) := fun i => Classical.choose_spec (h f hf T hT i)
    let ψ : Y →ₙ* X := ⟨φ, preserve_op hR hT φ e⟩
    have eq : idealMap ψ = f :=
      delta_ext fun i j => (idealMap_d ψ i j).trans (preserve_d hR hT φ e i j)
    have onto : Surjective (idealMap ψ) := eq.symm ▸ hf
    ⟨ψ, ⟨onto_of_idealMap_onto ψ onto, eq⟩, fun χ hχ =>
      extend_unique (restrict_unique hR (extend χ) (extend ψ)
        (aug_extend χ) (aug_extend ψ) (idealMap_onto χ hχ.1) (hχ.2.trans eq.symm))⟩

/-- Morphisms with the indicated underlying map properties. -/
abbrev SurjRack (Y X : Type*) [Mul Y] [Mul X] :=
  {φ : Y →ₙ* X // Surjective φ}

abbrev SurjRing (A B : Type*) [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] :=
  {F : A →ₙ+* B // Surjective F}

abbrev IsoRack (Y X : Type*) [Mul Y] [Mul X] :=
  {φ : Y →ₙ* X // Bijective φ}

abbrev IsoRing (A B : Type*) [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] :=
  {F : A →ₙ+* B // Bijective F}

def extendSurj (φ : SurjRack Y X) : SurjRing (ZR Y) (ZR X) :=
  ⟨extend φ.val, extend_onto φ.val φ.property⟩

def restrictSurj (F : SurjRing (ZR Y) (ZR X)) : SurjRing (Δ Y) (Δ X) :=
  ⟨restrict F.val (preserves_aug F.val F.property), restrict_onto F.val _ F.property⟩

theorem restrictSurj_inj (hR : RightRegular X) :
    Injective (restrictSurj (Y := Y) (X := X)) :=
  fun F G eq => Subtype.ext (restrict_unique hR F.val G.val
    (preserves_aug F.val F.property) (preserves_aug G.val G.property) (restrictSurj F).property
    (congrArg Subtype.val eq))

/-- The extension and restriction maps on surjections are bijective. -/
theorem surjections (hL : Descent.LeftRegularSquare (Δ X)) (hR : RightRegular X)
    (h : Recognized X Y) :
    Bijective (extendSurj (Y := Y) (X := X)) ∧
    Bijective (restrictSurj (Y := Y) (X := X)) :=
  have onto : Surjective (restrictSurj (Y := Y) (X := X) ∘ extendSurj) :=
    fun f => (reconstruct hL hR h f.val f.property).exists.elim fun φ hφ =>
      ⟨⟨φ, hφ.1⟩, Subtype.ext hφ.2⟩
  have inj := restrictSurj_inj (Y := Y) hR
  ⟨⟨fun _ _ e => Subtype.ext (extend_unique (congrArg Subtype.val e)),
    fun F => (onto (restrictSurj F)).elim fun φ he => ⟨φ, inj he⟩⟩,
   ⟨inj, onto.of_comp⟩⟩

def extendIso (φ : IsoRack Y X) : IsoRing (ZR Y) (ZR X) :=
  ⟨extend φ.val, extend_inj φ.val φ.property.1, extend_onto φ.val φ.property.2⟩

def restrictIso (F : IsoRing (ZR Y) (ZR X)) : IsoRing (Δ Y) (Δ X) :=
  let h := preserves_aug F.val F.property.2
  ⟨restrict F.val h, (restrict_inj_iff _ _).mpr F.property.1, restrict_onto F.val h F.property.2⟩

/-- The extension and restriction maps on isomorphisms are bijective. -/
theorem isomorphisms (hL : Descent.LeftRegularSquare (Δ X)) (hR : RightRegular X)
    (h : Recognized X Y) :
    Bijective (extendIso (Y := Y) (X := X)) ∧
    Bijective (restrictIso (Y := Y) (X := X)) :=
  have onto : Surjective (restrictIso (Y := Y) (X := X) ∘ extendIso) :=
    fun f => (reconstruct hL hR h f.val f.property.2).exists.elim fun φ hφ =>
      have inj : Injective (extend φ) :=
        (restrict_inj_iff (extend φ) (aug_extend φ)).mp
          (show Injective (idealMap φ) from hφ.2.symm ▸ f.property.1)
      have hi : Injective φ := fun i j he => a_inj <| inj <|
        (extend_a φ i).trans ((congrArg a he).trans (extend_a φ j).symm)
      ⟨⟨φ, hi, hφ.1⟩, Subtype.ext hφ.2⟩
  have inj : Injective (restrictIso (Y := Y) (X := X)) :=
    fun F G eq => Subtype.ext <| restrict_unique hR F.val G.val
      (preserves_aug F.val F.property.2) (preserves_aug G.val G.property.2)
      (restrictIso F).property.2 (congrArg Subtype.val eq)
  ⟨⟨fun _ _ e => Subtype.ext (extend_unique (congrArg Subtype.val e)),
    fun F => (onto (restrictIso F)).elim fun φ he => ⟨φ, inj he⟩⟩,
   ⟨inj, onto.of_comp⟩⟩

end Rack

end
end Reconstruction.Recognition
