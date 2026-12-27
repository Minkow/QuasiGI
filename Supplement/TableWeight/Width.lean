import Supplement.TableWeight.Socle
import Supplement.Primitive.Diagonal

/-!
# Space for the simple factors of a primitive action

Let M be a nonabelian minimal normal subgroup transitive on X.
In a proper projection each row costs a full least index in the
degree product. In a full projection two directions give a square
bound. The latter requires at least two rows.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Equiv Factors Diagonal Subgroup Overlap Primitive MulAction Soluble
universe u

theorem row_room {d r : ℕ} (large : 2 ≤ d) (many : 2 ≤ r) :
    (r*d)^2 ≤ (2*d)^r := by
  induction r, many using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    calc
      _ ≤ (2*(n*d))^2 := Nat.pow_le_pow_left (by nlinarith) _
      _ = 4*(n*d)^2 := by ring
      _ ≤ (2*d) * (2*d)^n := Nat.mul_le_mul (by omega) ih
      _ = _ := (pow_succ' _ _).symm

variable {G X T : Type u} [Group G] [Group T] [MulAction G X] {M : Subgroup G} [M.Normal]
    {q : M →* T} {x : X} (D : Rows q x) [IsPretransitive M X]

theorem full_many [IsSimpleGroup T] (k : Function.Injective (toPermHom G X))
    (full : viewed q x = ⊤) : 2 ≤ D.r := by
  by_contra! single
  let i : Fin D.r := ⟨0,D.pos⟩
  apply D.absent k i
  intro a
  obtain ⟨y,hy,e⟩ := mem_map.mp
    (show a ∈ D.point.map (Pi.evalMonoidHom (fun _ => T) i) by
      rw [D.coordinates,full]; trivial)
  have eq : y = Pi.mulSingle i a := by
    funext j
    have t : j = i := Fin.ext (by omega)
    rw [t,Pi.mulSingle_eq_same]
    exact e
  exact eq ▸ hy

theorem width [IsSimpleGroup T] [Finite T]
    (k : Function.Injective (toPermHom G X)) (high : 7 ≤ Nat.card X) :
    D.r * max 7 (leastIndex T) ≤ Nat.card X := by
  let d := max 7 (leastIndex T)
  have m := JointWeight.least_five D.na
  have pos := D.pos
  have base : 7 ≤ d := le_max_left _ _
  by_cases many : 2 ≤ D.r
  · have h : (2*d)^D.r ≤ Nat.card X ^ 2 := by
      by_cases f : viewed q x = ⊤
      · have a : 2*d ≤ Nat.card T := by
          unfold d
          have := fifteen D.na
          have := double_index D.na
          omega
        exact (Nat.pow_le_pow_left a _).trans (D.diagonal k f)
      have a := leastIndex_le f
      have b : 2*d ≤ (viewed q x).index ^ 2 := by
        have p : d ≤ (viewed q x).index + 2 := by unfold d; omega
        nlinarith
      refine (Nat.pow_le_pow_left b D.r).trans ?_
      rw [←pow_mul,mul_comm 2,pow_mul]
      exact Nat.pow_le_pow_left (D.bound.trans_eq D.degree_eq) _
    have z := (row_room (show 2 ≤ d by omega) many).trans h
    change D.r * d ≤ _
    nlinarith
  have one : D.r = 1 := by omega
  have f : viewed q x ≠ ⊤ := fun e => many (full_many D k e)
  have a := D.bound.trans_eq D.degree_eq
  rw [one,pow_one] at a
  rw [one,one_mul]
  exact max_le high ((leastIndex_le f).trans a)

end QIso.Supplement.TableWeight
