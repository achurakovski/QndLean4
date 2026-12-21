module

public import Reconstruction.LabelledRacks
public import Reconstruction.DerivedSeries
public import Reconstruction.TensorSeparation
public import Mathlib.Algebra.MonoidAlgebra.Lift

@[expose] public section

/-!
# Equivariant labels and conjugacy classes

The only action data are equivariant generating labels and the identity
`x * y = tag y • x`. The two-sided operator bounds and the injectivity
on tensors are consequences of these data and the group hypotheses.
-/

namespace Reconstruction.Action

noncomputable section

open Recognition Operators MonoidAlgebra

universe u
variable {G : Type u} [Group G] {X Y : Type*} [Mul X] [Mul Y] [MulAction G X]

/-- Equivariant labels acting as the right translations of the rack. -/
structure Labels (X G : Type*) [Mul X] [Group G] [MulAction G X] where
  tag : X → G
  equiv : ∀ g : G, ∀ x, tag (g • x) = g * tag x * g⁻¹
  shift_eq : ∀ x y, x * y = tag y • x
  gen : Subgroup.closure (Set.range tag) = ⊤
  nontrivial : ∀ x, tag x ≠ 1

def word : Derived.Word G → Separation.Word G Unit
  | .variableLetter => .letter ()
  | .constant g => .constant g
  | .product a b => .product (word a) (word b)
  | .inverse a => .inverse (word a)

theorem word_eval {B : Type u} [Group B] (f : G →* B) (b : Unit → B) :
    ∀ w : Derived.Word G, (word w).eval f b = w.eval f (b ())
  | .variableLetter => rfl
  | .constant _ => rfl
  | .product a c => congrArg₂ (· * ·) (word_eval f b a) (word_eval f b c)
  | .inverse a => congrArg Inv.inv (word_eval f b a)

theorem oneVariable (free : Separation.NoMixedIdentities G) : Derived.NoMixedIdentities G :=
  fun w hw B _ f b => Classical.byContradiction fun ne =>
    Exists.elim (free Unit (word w) B f (fun _ => b) fun e =>
      ne ((word_eval f (fun _ => b) w).symm.trans e)) fun d hd =>
        hd ((word_eval _ d w).trans (hw (d ())))

variable (L : Labels X G)

def translate (g : G) : X →ₙ* X where
  toFun := (g • ·)
  map_mul' x y := by
    rw [L.shift_eq, L.shift_eq, L.equiv, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

@[instance_reducible] def onRing : DistribMulAction G (ZR X) where
  smul g := extend (translate L g)
  one_smul v := DFunLike.congr_fun
    (basis_ext (F := (extend (translate L 1)).toAddMonoidHom) (G := AddMonoidHom.id _)
      fun i => (extend_a _ _).trans (congrArg a (one_smul G i))) v
  mul_smul g h v := DFunLike.congr_fun
    (basis_ext (F := (extend (translate L (g * h))).toAddMonoidHom)
      (G := (extend (translate L g)).toAddMonoidHom.comp
        (extend (translate L h)).toAddMonoidHom)
      fun i => by
        change extend _ (a i) = extend _ (extend _ (a i))
        rw [extend_a, extend_a, extend_a]
        exact congrArg a (mul_smul g h i)) v
  smul_add g := map_add (extend (translate L g))
  smul_zero g := map_zero (extend (translate L g))

def onIdeal : G →* AddMonoid.End (Δ X) :=
  letI := onRing L
  { toFun := fun g => (idealMap (translate L g)).toAddMonoidHom
    map_one' := AddMonoidHom.ext fun v => Subtype.ext (one_smul G v.val)
    map_mul' := fun g h => AddMonoidHom.ext fun v => Subtype.ext (mul_smul g h v.val) }

/-- The integral group ring acts on the augmentation ideal. -/
def act : ℤ[G] →+* AddMonoid.End (Δ X) :=
  liftNCRingHom (Int.castRingHom _) (onIdeal L) (fun n g => Int.cast_commute n (onIdeal L g))

theorem act_single (g : G) : act L (single g 1) = (idealMap (translate L g)).toAddMonoidHom := by
  rw [act, liftNCRingHom_single, map_one, one_mul]
  rfl

theorem act_mul (g : G) (v w : Δ X) :
    act L (single g 1) (v * w) = act L (single g 1) v * act L (single g 1) w := by
  rw [act_single]
  exact map_mul (idealMap (translate L g)) v w

theorem move (g : G) (i j : X) : act L (single g 1) (d i j) = d (g • i) (g • j) :=
  (DFunLike.congr_fun (act_single L g) _).trans (idealMap_d _ _ _)

theorem act_tag [RightRack X] (x : X) : act L (single (L.tag x) 1) = (R x).toAddMonoidHom :=
  have eq : translate L (L.tag x) = shift x := MulHom.ext fun i => (L.shift_eq i x).symm
  (act_single L _).trans (congrArg (fun f => (idealMap f).toAddMonoidHom) eq)

def project : ZR X →+ ℤ[G] where
  toFun := mapDomain L.tag
  map_zero' := mapDomain_zero L.tag
  map_add' := mapDomain_add L.tag

theorem project_a (x : X) : project L (a x) = single (L.tag x) 1 :=
  mapDomain_single

theorem conjugate (g : G) (v : ZR X) :
    project L (extend (translate L g) v) = single g 1 * project L v * single g⁻¹ 1 :=
  DFunLike.congr_fun
    (basis_ext (F := (project L).comp (extend (translate L g)).toAddMonoidHom)
      (G := (AddMonoidHom.mulRight (single g⁻¹ 1)).comp
        ((AddMonoidHom.mulLeft (single g 1)).comp (project L)))
      fun i => by
        change project L (extend _ (a i)) = single g 1 * project L (a i) * single g⁻¹ 1
        rw [extend_a, project_a, project_a, single_mul_single, single_mul_single, one_mul, one_mul]
        exact congrArg (fun z => single z 1) (L.equiv g i)) v

/-- The additive square of the augmentation ideal inside the rack ring. -/
def square (X : Type*) [Mul X] : AddSubgroup (ZR X) :=
  AddSubgroup.closure {z | ∃ p q : Δ X, z = (p * q).val}

theorem stable (g : G) : ∀ v ∈ square X, extend (translate L g) v ∈ square X :=
  have bound : square X ≤ (square X).comap (extend (translate L g)).toAddMonoidHom :=
    (AddSubgroup.closure_le _).mpr fun _ ⟨p, q, e⟩ =>
      e.symm ▸ AddSubgroup.subset_closure
        (show extend (translate L g) (p * q).val ∈ {z | ∃ v w : Δ X, z = (v * w).val}
          from ⟨idealMap (translate L g) p, idealMap (translate L g) q, map_mul _ p.val q.val⟩)
  fun _ h => bound h

variable [RightRack X]

theorem represents (v : Δ X) : act L (project L v.val) = rho v :=
  let F : Δ X →+ AddMonoid.End (Δ X) :=
    ((act L).toAddMonoidHom.comp (project L)).comp (delta X).toAddSubgroup.subtype
  have eq : ∀ i j, F (d i j) = rho (d i j) := fun i j =>
    have onBasis : ∀ x : X, act L (project L (a x)) = (R x).toAddMonoidHom := fun x =>
      (congrArg (act L) (project_a L x)).trans (act_tag L x)
    have step : act L (project L (a i - a j)) =
        act L (project L (a i)) - act L (project L (a j)) :=
      map_sub ((act L).toAddMonoidHom.comp (project L)) _ _
    step.trans ((congrArg₂ (· - ·) (onBasis i) (onBasis j)).trans
      (AddMonoidHom.ext (R_diff i j)))
  AddMonoidHom.eqOn_closure (f := F) (g := AddMonoidHom.mul.flip)
    (s := {z : Δ X | ∃ i j, d i j = z})
    (fun {_} hz => Exists.elim hz fun i hi => Exists.elim hi fun j hj => hj ▸ eq i j)
    ((span_d (X := X)).symm ▸ AddSubgroup.mem_top v)

theorem difference (k : Subgroup.derivedSeries G 3) :
    δ (k : G) ∈ Ideal.span (project L '' (square X : Set (ZR X))) :=
  letI := onRing L
  have same : ∀ x y, ∀ v ∈ (delta X).toAddSubgroup, L.tag x • v - L.tag y • v ∈ square X :=
    fun x y v hv =>
      let p : Δ X := ⟨v, hv⟩
      have moveTag : ∀ z, L.tag z • v = (R z p).val := fun z =>
        congrArg Subtype.val (DFunLike.congr_fun
          ((act_single L _).symm.trans (act_tag L z)) p)
      AddSubgroup.subset_closure ⟨p, d x y, (congrArg₂ (· - ·) (moveTag x) (moveTag y)).trans
        (congrArg Subtype.val (R_diff x y p))⟩
  Derived.differenceInSpan L.tag L.gen a (delta X).toAddSubgroup (square X)
    (fun g x => by
      change extend (translate L g) (a x) - a x ∈ (delta X).toAddSubgroup
      rw [extend_a]
      exact (d _ _).property)
    (fun g v hv => (idealMap (translate L g) ⟨v, hv⟩).property)
    (stable L) same (project L) (project_a L) (conjugate L) k k.property

omit [RightRack X] in
/-- Multiplication by a basis element of the group ring transports a product
operator to another product operator, giving both orientations at once. -/
theorem transport (g : G) (p q : Δ X) :
    act L (single g 1) * rho (p * q) ∈
      leftProducts (act L).range ⊓ rightProducts (act L).range :=
  let T := act L (single g 1)
  have mem : T ∈ (act L).range := ⟨single g 1, rfl⟩
  have eq : T * rho (p * q) = rho (T p * T q) * T :=
    AddMonoidHom.ext fun v =>
      (act_mul L g v (p * q)).trans (congrArg (T v * ·) (act_mul L g p q))
  ⟨AddSubgroup.subset_closure ⟨T, mem, p, q, rfl⟩,
   AddSubgroup.subset_closure ⟨T, mem, T p, T q, eq⟩⟩

theorem products (k : Subgroup.derivedSeries G 3) :
    act L (δ (k : G)) ∈ leftProducts (act L).range ⊓ rightProducts (act L).range :=
  let K := leftProducts (act L).range ⊓ rightProducts (act L).range
  have base : ∀ b : ℤ[G], ∀ p q : Δ X, act L b * rho (p * q) ∈ K := fun b p q =>
    let F := (AddMonoidHom.mulRight (rho (p * q))).comp (act L).toAddMonoidHom
    MonoidAlgebra.induction_linear (motive := fun v => F v ∈ K) b
      ((map_zero F).symm ▸ K.zero_mem)
      (fun x y hx hy => (map_add F x y).symm ▸ K.add_mem hx hy)
      (fun g r =>
        have eq : F (r • single g 1) = F (single g r) :=
          congrArg F ((smul_single r g (1 : ℤ)).trans
            (congrArg (single g) ((Int.smul_one_eq_cast r).trans Int.cast_id)))
        eq ▸ (map_zsmul F r (single g 1)).symm ▸ K.zsmul_mem (transport L g p q) r)
  have bound : ∀ b : ℤ[G], square X ≤ K.comap
      ((AddMonoidHom.mulLeft (act L b)).comp ((act L).toAddMonoidHom.comp (project L))) :=
    fun b => (AddSubgroup.closure_le _).mpr fun _ ⟨p, q, e⟩ => e.symm ▸
      (show act L b * act L (project L (p * q).val) ∈ K from
        (represents L (p * q)).symm ▸ base b p q)
  have mem : ∀ b : ℤ[G], act L b * act L (δ (k : G)) ∈ K :=
    Submodule.span_induction (R := ℤ[G]) (s := project L '' (square X : Set (ZR X)))
      (p := fun v _ => ∀ b : ℤ[G], act L b * act L v ∈ K)
      (fun _ ⟨v, hv, e⟩ b => e ▸ bound b hv)
      (fun b => by rw [map_zero, mul_zero]; exact K.zero_mem)
      (fun v w _ _ hv hw b => by
        rw [map_add, mul_add]
        exact K.add_mem (hv b) (hw b))
      (fun r v _ hv b => by
        change act L b * act L (r * v) ∈ K
        rw [map_mul, ← mul_assoc, ← map_mul]
        exact hv (b * r)) (difference L k)
  (show act L (δ (k : G)) ∈ K from by simpa only [map_one, one_mul] using mem 1)

def readCoeffs : Δ X →+ (X →₀ ℤ) :=
  coeffAddEquiv.toAddMonoidHom.comp (delta X).toAddSubgroup.subtype

theorem product (x y z w : X) :
    readCoeffs (d x y * d z w) =
      Finsupp.single (L.tag z • x) 1 - Finsupp.single (L.tag z • y) 1 -
      (Finsupp.single (L.tag w • x) 1 - Finsupp.single (L.tag w • y) 1) := by
  rw [← R_diff, R_d, R_d, L.shift_eq, L.shift_eq, L.shift_eq, L.shift_eq]
  rfl

variable (free : Separation.NoMixedIdentities G)
  (large : ∀ K : Subgroup (Subgroup.derivedSeries G 3), IsCyclic K →
    ¬ Finite (Subgroup.derivedSeries G 3 ⧸ K))
  (h : Subgroup.derivedSeries G 3) (inf : ¬ IsOfFinOrder (h : G))

/-- The operator hypotheses follow from the labelled action and the three
group conditions. In particular no condition on the ring is assumed. -/
def data : Labelled.Data X G where
  tag := L.tag
  act := act L
  shift_eq := act_tag L
  mul := act_mul L
  Φ := Separation.tensorAction (act L)
  inj := Separation.tensorAction_injective free L.tag L.equiv
    (Classical.choice RightRack.inhabited) (L.nontrivial _) d readCoeffs (product L) (act L) (move L)
  eval := Separation.tensorAction_tmul (act L)
  H := Subgroup.derivedSeries G 3
  large := large
  h := h
  inf := inf
  fixed v fixed := Subtype.ext (MonoidAlgebra.ext
    (Derived.fixedZero (Subgroup.derivedSeries G 3)
      (Derived.infiniteOrbits _ h inf (Derived.separate (oneVariable free))
        L.tag L.nontrivial L.equiv)
      v.val.coeff fun k => congrArg (fun z : Δ X => z.val.coeff)
        ((DFunLike.congr_fun (act_single L (k : G)).symm v).trans (fixed k))))
  left k := (products L k).1
  right k := (products L k).2

open Function

include free large h inf in
/-- Surjections and isomorphisms into a rack with injective labels are
recovered from its integral ring or from its augmentation ideal. -/
theorem reconstruction [RightRack Y] (ht : Injective L.tag) :
    (Bijective (extendSurj (Y := Y) (X := X)) ∧ Bijective (restrictSurj (Y := Y) (X := X))) ∧
    (Bijective (extendIso (Y := Y) (X := X)) ∧ Bijective (restrictIso (Y := Y) (X := X))) :=
  let x : X := Classical.choice RightRack.inhabited
  Exists.elim (Derived.separate (oneVariable free) (L.tag x) (L.tag x)
      (L.nontrivial x) (L.nontrivial x)) fun g hg =>
    Labelled.reconstruction (data L free large h inf) ht
      ⟨g • x, x, fun e => hg (((L.equiv g x).symm.trans e).symm ▸ Commute.refl (L.tag x))⟩

/-- Conjugates of a fixed element, equipped with the convention
`x * y = y⁻¹ * x * y` for the quandle operation. -/
structure Conjugates (m : G) where
  val : G
  mem : ∃ g : G, val = g * m * g⁻¹

namespace Conjugates

variable {m : G}

theorem ext {x y : Conjugates m} (e : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance : MulAction G (Conjugates m) where
  smul g x := ⟨g * x.val * g⁻¹, Exists.elim x.mem fun k hk =>
    ⟨g * k, by rw [hk, mul_inv_rev]; simp only [mul_assoc]⟩⟩
  one_smul x := ext (by change 1 * x.val * (1 : G)⁻¹ = x.val; simp)
  mul_smul g k x := ext (by
    change g * k * x.val * (g * k)⁻¹ = g * (k * x.val * k⁻¹) * g⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc])

instance : Mul (Conjugates m) := ⟨fun x y => y.val⁻¹ • x⟩

theorem equiv (g : G) (x : Conjugates m) : (g • x).val⁻¹ = g * x.val⁻¹ * g⁻¹ := by
  change (g * x.val * g⁻¹)⁻¹ = _
  rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

instance : RightRack (Conjugates m) where
  inhabited := ⟨⟨m, 1, by simp⟩⟩
  bij i := MulAction.bijective i.val⁻¹
  dist x y i := by
    change i.val⁻¹ • y.val⁻¹ • x = (i.val⁻¹ • y).val⁻¹ • i.val⁻¹ • x
    rw [equiv, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

/-- Every element is idempotent. -/
theorem idem (x : Conjugates m) : x * x = x :=
  ext (show x.val⁻¹ * x.val * x.val⁻¹⁻¹ = x.val from by simp)

def labels (nz : m ≠ 1)
    (gen : Subgroup.closure {x | ∃ g : G, x = g * m * g⁻¹} = ⊤) :
    Labels (Conjugates m) G where
  tag x := x.val⁻¹
  equiv := equiv
  shift_eq _ _ := rfl
  gen := by
    apply top_unique
    rw [← gen]
    apply (Subgroup.closure_le _).mpr
    intro a ha
    apply inv_mem_iff.mp
    exact Subgroup.subset_closure ⟨⟨a, ha⟩, rfl⟩
  nontrivial x := inv_ne_one.mpr (fun e => Exists.elim x.mem fun g he =>
    nz (mul_left_cancel (a := g) ((mul_inv_eq_one.mp (he.symm.trans e)).trans (mul_one g).symm)))

include free large h inf in
/-- The isomorphism and surjection correspondences for the quandle of a
nonidentity element whose conjugates generate the ambient group. -/
theorem reconstruction [RightRack Y] (nz : m ≠ 1)
    (gen : Subgroup.closure {x | ∃ g : G, x = g * m * g⁻¹} = ⊤) :
    (Bijective (extendSurj (Y := Y) (X := Conjugates m)) ∧
     Bijective (restrictSurj (Y := Y) (X := Conjugates m))) ∧
    (Bijective (extendIso (Y := Y) (X := Conjugates m)) ∧
     Bijective (restrictIso (Y := Y) (X := Conjugates m))) :=
  Action.reconstruction (labels nz gen) free large h inf
    (fun _ _ e => ext (inv_injective e))

end Conjugates

end
end Reconstruction.Action
