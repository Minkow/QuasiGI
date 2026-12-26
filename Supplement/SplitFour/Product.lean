import Supplement.SplitFour.Swap
import Supplement.SplitFour.Solvability

/-!
# Two commuting copies of the special linear group

Conjugating the linear block by the exchange supplies the
two other short root groups. Their product is solvable over
fields of order at most three. No long parameter is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SplitFour
open Module Submodule Subgroup Isometry PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
open Recognition Trim LowPolar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {H : Subgroup (V ≃ₗ[K] V)}
  {x y z : V} {g : V ≃ₗ[K] V} {T : Type v} [Group T]
open FixedPair
variable (C : Chart O 2)
local notation "S" => SpecialLinearGroup (Fin 2) K

def other : S →* (V ≃ₗ[K] V) :=
  (MulAut.conj (exchangeAt C)).toMonoidHom.comp (linear C)

theorem other_in (A : S) : other C A ∈ fullGroup O :=
  (fullGroup O).mul_mem ((fullGroup O).mul_mem (isometry C) (linear_iso _ _))
    ((fullGroup O).inv_mem (isometry C))

theorem positive (z : NoLong O) (t : K) :
    PolarPair.Short O (E C 1) (t • E C 0)
      (other C (BlockTest.move K (by decide : (0 : Fin 2) ≠ 1) t)) := by
  have h := (elementary_step C (by decide : (0 : Fin 2) ≠ 1) t).conj (isometry C)
  rw [flip_second C z,map_smul,fix_first] at h
  exact h

theorem negative (t : K) :
    PolarPair.Short O (F C 0) (t • F C 1)
      (other C (BlockTest.move K (by decide : (1 : Fin 2) ≠ 0) t)) := by
  have h := (elementary_step C (by decide : (1 : Fin 2) ≠ 0) t).conj (isometry C)
  rw [fix_second,map_smul,flip_first] at h
  exact h

theorem commute (z : NoLong O) (A B : S) :
    other C B * linear C A = linear C A * other C B := by
  have h : (centralizer {linear C A}).comap (other C) = ⊤ := by
    apply BlockTest.generated
    intro i j k t
    apply mem_centralizer_singleton_iff.mpr
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (FixedPair.commutes C z (by decide : (1 : Fin 2) ≠ 0) (Or.inl (positive C z t))
        (other_in C _) A).symm
    exact (FixedPair.commutes C z (by decide : (0 : Fin 2) ≠ 1) (Or.inr (negative C t))
      (other_in C _) A).symm
  exact mem_centralizer_singleton_iff.mp (show B ∈ (centralizer {linear C A}).comap (other C)
    by rw [h]; trivial)

def product (z : NoLong O) : S × S →* (V ≃ₗ[K] V) where
  toFun p := linear C p.1 * other C p.2
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    rw [mul_assoc,←mul_assoc (linear C b.1),←commute C z]
    simp only [mul_assoc]

variable (z : NoLong O)

theorem in_full : (product C z).range ≤ fullGroup O := by
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact (fullGroup O).mul_mem (linear_iso _ _) (other_in _ _)

theorem first_in : ContainsLinear C (product C z).range := by
  intro A
  exact ⟨(A,1),by change linear C A * other C 1 = _; rw [map_one,mul_one]⟩

theorem second_in (B : S) : other C B ∈ (product C z).range :=
  ⟨(1,B),by change linear C 1 * other C B = _; rw [map_one,one_mul]⟩

theorem edges : Packet.Edges C (product C z).range := by
  have p : Roots (product C z).range O (E C 1) (E C 0) :=
    fun t => ⟨_,second_in C z _,positive C z t⟩
  have n : Roots (product C z).range O (F C 0) (F C 1) :=
    fun t => ⟨_,second_in C z _,negative C t⟩
  constructor
  · intro i j ne
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p.symm
    exact p
  intro i j ne
  rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact n
  exact n.symm

theorem solvable [Finite K] (q : Nat.card K ≤ 3) : IsSolvable (product C z).range := by
  letI := special q
  exact solvable_of_surjective (f := (product C z).rangeRestrict)
    (product C z).rangeRestrict_surjective

end QIso.Supplement.SplitFour
