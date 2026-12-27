import Supplement.TableWeight.Pieces
import Supplement.JointWeight.Degree

/-!
# A partition into alternating groups on five through nine letters

If ten letters remain, split off five. The last block can have a
different size. The embeddings use disjoint sets of letters and
their simple factors and weights are recorded independently.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Factors Diagonal Overlap JointWeight Primitive
universe u

theorem letters_log {m : ℕ} (h : 5 ≤ m) : lg m + 2 ≤ m := by
  have a : m * 4 ≤ 2^m := by
    induction m, h using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      omega
  have hm : 0 < m := by omega
  have h₁ := monotone (by positivity) a
  rw [lg_mul hm (by decide),lg_pow,show lg 4 = 2 by
    rw [show 4 = 2^2 by decide,lg_pow]
    norm_num [lg],show lg 2 = 1 by simp [lg],mul_one] at h₁
  exact h₁

theorem short_log {m : ℕ} (lo : 5 ≤ m) (hi : m ≤ 9) : (m:ℝ) ≤ 3 * lg m := by
  by_cases a : m ≤ 6
  · have k := floor_bits (k := 2) (n := m) (by omega)
    have b : (m:ℝ) ≤ 6 := by exact_mod_cast a
    norm_num at k
    linarith
  by_cases b : m ≤ 7
  · have k := floor_bits (k := 7) (n := m^3)
      (le_trans (by decide : 2^7 ≤ (7:ℕ)^3) (Nat.pow_le_pow_left (by omega) _))
    rw [lg_pow] at k
    have le : (m:ℝ) ≤ 7 := by exact_mod_cast b
    norm_num at k
    linarith
  have k := floor_bits (k := 3) (n := m) (by omega)
  have le : (m:ℝ) ≤ 9 := by exact_mod_cast hi
  norm_num at k
  linarith

theorem short_value {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]
    {m : ℕ} (alt : Factors.Alternating T m) (hi : m ≤ 9) : (m:ℝ) ≤ value T := by
  refine le_min ?_ ?_
  · obtain ⟨e⟩ := alt.2
    have b := factorial_cost alt.1
    rw [←alt_order alt.1,←Nat.card_congr e.toEquiv] at b
    exact floor_bits (by omega : 2^m ≤ Nat.card T)
  rw [alternating_degree alt]
  exact short_log alt.1 hi

theorem small_piece {m : ℕ} (lo : 5 ≤ m) (hi : m ≤ 9) :
    ∃ A : Pieces.{u,0} (Alt m), (m:ℝ) ≤ A.price := by
  have h : 5 ≤ Fintype.card (Fin m) := by rwa [Fintype.card_fin]
  letI := alt_simple h
  let B := ULift.{u} (Alt m)
  let e : B ≃* Alt m := MulEquiv.ulift
  letI : IsSimpleGroup B := e.isSimpleGroup
  have na : Nonabelian B := by
    obtain ⟨x,y,ne⟩ := alt_nonab h
    exact ⟨e.symm x,e.symm y,fun eq => ne (e.symm.injective (by rw [map_mul,map_mul,eq]))⟩
  let A : Piece.{u} := { T := B, nonab := na }
  refine ⟨Pieces.single A e.toMonoidHom e.injective,?_⟩
  rw [Pieces.single_price]
  exact short_value (T := B) ⟨lo,⟨e⟩⟩ hi

theorem letters (m : ℕ) (lo : 5 ≤ m) :
    ∃ A : Pieces.{u,0} (Alt m), (m:ℝ) ≤ A.price := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hi : m ≤ 9
    · exact small_piece lo hi
    obtain ⟨A,hA⟩ := small_piece.{u} (m := 5) le_rfl (by decide)
    obtain ⟨B,hB⟩ := ih (m-5) (by omega) (by omega)
    obtain ⟨f,hf⟩ := join_alt (l := 5) (k := m-5) (m := m) (by omega)
    refine ⟨(A.pair B).post f hf,?_⟩
    change (m:ℝ) ≤ (A.pair B).price
    rw [Pieces.pair_price]
    rw [Nat.cast_sub lo] at hB
    linarith

end QIso.Supplement.TableWeight
