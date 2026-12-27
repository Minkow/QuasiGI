import Supplement.SmallDegree.Labels

/-!
# Distinguishing characters on different residual directions

Two distinct hyperplanes span the residual space. A character
agreeing with a fixed one over both inverse images agrees on the
whole translation group. Each new character thus accounts for
at most one projective direction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

theorem cut {x y : V} (n : y ≠ 0) (k : x ∉ K ∙ y) (a : K) :
    ∃ w : V, O.B x w = a ∧ O.B y w = 0 := by
  have g : ∃ v : V, O.B y v = 0 ∧ O.B x v ≠ 0 := by
    by_contra! h
    obtain ⟨z,r⟩ := O.unit n
    have j : O.B y z ≠ 0 := fun e => one_ne_zero (r.symm.trans (O.B.flip_zero e))
    let u := (O.B y z)⁻¹ • z
    have p : O.B y u = 1 := by rw [O.B.scale,mul_comm]; exact mul_inv_cancel₀ j
    apply k
    refine mem_span_singleton.mpr ⟨O.B.σ.symm (O.B x u),sub_eq_zero.mp (O.B.reg _ ?_)⟩
    intro w
    have m := h (w-(O.B y w)•u) (by rw [O.B.sub_right,O.B.scale,p,mul_one,sub_self])
    rw [O.B.sub_right,O.B.scale] at m
    rw [O.B.sub_left,O.B.scale_left,O.B.σ.apply_symm_apply,mul_comm]
    exact sub_eq_zero.mpr (sub_eq_zero.mp m).symm
  obtain ⟨v,b,c⟩ := g
  exact ⟨(a/O.B x v) • v,by rw [O.B.scale,div_mul_cancel₀ _ c],by rw [O.B.scale,b,mul_zero]⟩

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite K] [Finite V] {Z : Type u} [CommGroup Z]

def OnPerp (χ ψ : group P →* Z) (u : R) : Prop :=
  ∀ g : group P, O.B u.val (param P g).val = 0 → ψ g = χ g

theorem one_direction (hi : PolarRange O) {χ ψ : group P →* Z} (k : ψ ≠ χ)
    {x y : R} (n : y ≠ 0) (a : OnPerp P χ ψ x) (b : OnPerp P χ ψ y) :
    x ∈ K ∙ y := by
  by_contra l
  apply k
  ext g
  obtain ⟨w,u,v⟩ := cut (O := P.residual) n l (O.B x.val (param P g).val)
  obtain ⟨f,t⟩ := exists_param_range P hi w
  have r := unique P (spec P f) t
  have e := b f (by rw [r]; exact v)
  have j := a (g*f⁻¹) (by
    have p : param P g = param P (g*f⁻¹) + param P f := by
      rw [←param_add,inv_mul_cancel_right]
    have m : param P (g*f⁻¹) = param P g - w := eq_sub_of_add_eq (by rw [←r]; exact p.symm)
    rw [m,Submodule.coe_sub,O.B.sub_right,sub_eq_zero]
    exact u.symm)
  rw [map_mul,map_mul,map_inv,map_inv,e] at j
  exact mul_right_cancel j

variable {X : Type w} [MulAction (Recognition.Derived O) X] [Finite X] [Finite Z]

abbrev Family (χ : Support (group P) X Z) :=
  {ψ : Support (group P) X Z //
    ψ.val ≠ χ.val ∧ ∃ u : R, u ≠ 0 ∧ OnPerp P χ.val ψ.val u}

omit [Finite X] in
theorem family_size (hi : PolarRange O) (χ : Support (group P) X Z)
    (a : ∀ u : R, u ≠ 0 → ∃ ψ : Support (group P) X Z,
      ψ.val ≠ χ.val ∧ OnPerp P χ.val ψ.val u) :
    Nat.card R ≤ 1 + (Nat.card K-1)*Nat.card (Family P χ) := by
  letI := Implementer.finiteLinear K V
  letI : Finite (group P →* Z) := Index.finiteHom
  let A := Family P χ
  choose y m b using fun ψ : A => ψ.property.2
  let f : Unit ⊕ (Kˣ × A) → R := Sum.elim (fun _ => 0) (fun z => z.1.val • y z.2)
  have s : Function.Surjective f := by
    intro u
    by_cases n : u = 0
    · exact ⟨Sum.inl (),n.symm⟩
    obtain ⟨ψ,k,r⟩ := a u n
    let z : A := ⟨ψ,k,u,n,r⟩
    obtain ⟨d,e⟩ := mem_span_singleton.mp (one_direction P hi k (m z) r (b z))
    have t : d ≠ 0 := fun v => n (e.symm.trans (by rw [v,zero_smul]))
    exact ⟨Sum.inr (Units.mk0 d t,z),e⟩
  have l := Nat.card_le_card_of_surjective f s
  rw [Nat.card_sum,Nat.card_prod,Nat.card_units,show Nat.card Unit = 1 from Nat.card_unique] at l
  exact l

theorem direction_count (hi : 5 ≤ finrank K V) (c : PrimeLine Z) (χ : Support (group P) X Z)
    (a : ∀ u : R, u ≠ 0 → ∃ ψ : Support (group P) X Z,
      ψ.val ≠ χ.val ∧ OnPerp P χ.val ψ.val u) :
    Nat.card R ≤ 1 + (Nat.card K-1)*Nat.card X := by
  letI := Implementer.finiteLinear K V
  letI : Finite (group P →* Z) := Index.finiteHom
  have l := family_size P (.inl hi) χ a
  have j : Nat.card (Family P χ) ≤ Nat.card (Support (group P) X Z) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  exact l.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (j.trans (support_bound _ _ c))) _)

end QIso.Supplement.SmallDegree
