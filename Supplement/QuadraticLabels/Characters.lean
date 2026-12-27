import Supplement.Amplification.Shears

/-!
# Normalizing one restriction of a central character

For a nonzero additive character of a finite field the scalar
translates already account for every character with values in
the same group of prime order. No choice of a trace is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.QuadraticLabels
open Amplification Index Multiplicative
universe v t u w
variable {F A G : Type v} [Field F] [AddCommGroup A] [Group G]
  {ι : Multiplicative A →* G} {Z : Type t} [CommGroup Z]
  {χ ψ : Multiplicative A →* Z}

def value (χ : Multiplicative A →* Z) (x : A) := χ (ofAdd x)

theorem add (χ : Multiplicative A →* Z) (x y : A) :
    value χ (x+y) = value χ x * value χ y := by
  rw [value,value,value,←map_mul]
  rfl

theorem additive (χ : Multiplicative A →* Z) (Y : F →+ A) :
    AdditiveLabel (fun x => value χ (Y x)) := by
  intro x y
  simp only [map_add,add]

def lift (Y : F →+ A) := AddMonoidHom.toMultiplicative Y

theorem active (χ : Multiplicative A →* Z) (Y : F →+ A) :
    χ.comp (lift Y) ≠ 1 ↔ ∃ x, value χ (Y x) ≠ 1 := by
  constructor
  · intro h
    by_contra! t
    exact h (MonoidHom.ext (fun y => t y.toAdd))
  rintro ⟨x,n⟩ b
  exact n (DFunLike.congr_fun b (ofAdd x))

def multiple (χ : Multiplicative A →* Z) (Y : F →+ A) (a : F) :
    Multiplicative F →* Z where
  toFun y := value χ (Y (a*y.toAdd))
  map_one' := by
    change value χ (Y (a*0)) = 1
    rw [mul_zero,map_zero,value]
    exact map_one χ
  map_mul' x y := by
    change value χ (Y (a*(x.toAdd + y.toAdd))) = _
    rw [mul_add,map_add,add]

theorem cancel [Finite F] [Finite Z] (c : PrimeLine Z) {Y : F →+ A}
    (h : ∃ x, value χ (Y x) ≠ 1) (U : F →+ A) :
    ∃ a : F, ∀ x, value χ (U x) * value χ (Y (a*x)) = 1 := by
  letI : Finite (Multiplicative F →* Z) := Index.finiteHom
  have i : Function.Injective (multiple χ Y) := by
    intro a b e
    apply Index.separates (additive χ Y) h
    exact fun x => DFunLike.congr_fun e (ofAdd x)
  have l := (Shears.labelling c (Multiplicative F)).trans_eq
    (Nat.card_congr (toAdd : Multiplicative F ≃ F))
  have s := ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨i,(Nat.card_le_card_of_injective _ i).antisymm l⟩).2
  obtain ⟨a,p⟩ := s (χ.comp (lift U))⁻¹
  refine ⟨a,fun x => ?_⟩
  have e : value χ (Y (a*x)) = (value χ (U x))⁻¹ := DFunLike.congr_fun p (ofAdd x)
  rw [e,mul_inv_cancel]

theorem squares [Finite F] [CharP F 2] : Function.Surjective (fun x : F => x^2) := by
  apply Finite.surjective_of_injective
  intro x y h
  have e : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  change x^2 = y^2 at h
  have k : (x-y)^2 = 0 := by
    rw [sub_sq,e,zero_mul,zero_mul,sub_zero,h,←two_mul,e,zero_mul]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp k)

end QIso.Supplement.QuadraticLabels
