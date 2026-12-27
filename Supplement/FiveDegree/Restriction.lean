import Supplement.FiveDegree.Pivots

/-!
# Restriction to a stabilizer

Compare two labels through their restrictions to the same
subgroup. Its character count bounds the number of restrictions.
The resulting annihilator estimate uses additive groups only.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FiveDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index SmallDegree

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V] {Z : Type u} [CommGroup Z] {f : K → Z}
  (l : AdditiveLabel f)
variable [Finite K] [Finite Z]

theorem compare_restrictions {M G : Type v} [AddCommGroup M] [Finite M] [Group G] [Finite G]
    (c : PrimeLine Z) (r : M → (G →* Z)) (U : AddSubgroup M)
    (e : ∀ x y, r x = r y → -y+x ∈ U) :
    Nat.card M ≤ Nat.card G * Nat.card U := by
  letI : Finite (G →* Z) := Index.finiteHom
  let j (z : M) : Characters Z (⊥ : Subgroup G) := ⟨r z,bot_le⟩
  have h := character_count c (⊥ : Subgroup G)
  rw [Subgroup.index_bot] at h
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  exact Index.difference_count Multiplicative.ofAdd Multiplicative.ofAdd.injective j
    (fun z => z.toAdd ∈ U) (fun x y b => e x y (congrArg Subtype.val b))

theorem restrictions (c : PrimeLine Z) (A : Subgroup (group P)) :
    A.index ≤ Nat.card (vanishing P l A) * width O := by
  letI := Implementer.finiteLinear K V
  have t : Nat.card R ≤ Nat.card A * Nat.card (vanishing P l A) := by
    apply compare_restrictions c (fun z => (weight P l z).comp A.subtype)
    intro x y e g m
    have b : f (O.B x.val (param P g).val) = f (O.B y.val (param P g).val) :=
      DFunLike.congr_fun (e) (⟨g,m⟩ : A)
    change f (O.B (-y+x).val (param P g).val) = 1
    rw [Submodule.coe_add,O.B.add_left,l,b,←l,←O.B.add_left,←Submodule.coe_add,
      neg_add_cancel,Submodule.coe_zero,O.B.zero_left,at_zero l]
  have k := (size P).trans (Nat.mul_le_mul_right _ t)
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := A))
  rw [A.card_mul_index,←mul_assoc]
  exact k

theorem supported_label {X : Type w} [MulAction (Recognition.Derived O) X]
    (hi : 5 ≤ finrank K V) (a : ¬ Flat O)
    (χ : Support (group P) X Z) (c : PrimeLine Z) (n : χ.val ≠ 1) :
    ∃ f : K → Z, ∃ l : AdditiveLabel f, (∃ a, f a ≠ 1) ∧
      ∃ z ∈ labels P l X, z ≠ 0 := by
  obtain ⟨f,k,b,z,m,t⟩ := vector P (.inl hi) χ.val (constant P (.inl hi) (Or.inl a) _) c n
  obtain ⟨x,h⟩ := χ.property
  refine ⟨f,k,b,z,⟨x,?_⟩,m⟩
  intro g r
  exact (t g _ (spec P g)).symm.trans (MonoidHom.mem_ker.mp (h r))

end QIso.Supplement.FiveDegree
