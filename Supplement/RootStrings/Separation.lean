import Supplement.Chamber.Sylow

/-!
# Opposite unipotents cannot share a p-subgroup

Pull back to the embedded special linear group. The natural
two-space has a nonzero fixed vector by the orbit congruence.
A nonidentity lower translation forces its first coordinate
to vanish. The other coordinate rules out every nonidentity
upper translation, including in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]
open MulAction

namespace Axis
open _root_.Matrix
variable (R : Axis K G)

theorem fixed_vector [Finite K] (p : ℕ) [CharP K p] {H : Subgroup G} (h : IsPGroup p H) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g : SL(2,K), R.j g ∈ H → g.val.mulVec v = v := by
  let M := H.comap R.j
  have y : IsPGroup p M :=
    h.of_injective (R.j.subgroupComap H)
      (fun _ _ e => Subtype.ext (R.faithful (congrArg Subtype.val e)))
  let f : M →* (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := _root_.Matrix.SpecialLinearGroup.toLin'.comp M.subtype
  letI := MulAction.compHom (Fin 2 → K) f
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have z : (0 : Fin 2 → K) ∈ fixedPoints M (Fin 2 → K) := by
    rw [mem_fixedPoints]
    intro g
    exact (f g).map_zero
  have m : p ∣ Nat.card (Fin 2 → K) := by
    obtain ⟨n,s,r⟩ := Recognition.field_power (K := K) p
    rw [Nat.card_fun,r,←pow_mul]
    exact dvd_pow_self _ (Nat.mul_pos s Nat.card_pos).ne'
  obtain ⟨v,u,n⟩ := y.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ m z
  exact ⟨v,Ne.symm n,fun g b => mem_fixedPoints.mp u ⟨g,b⟩⟩

theorem separate [Finite K] (p : ℕ) [CharP K p] {H : Subgroup G}
    (h : IsPGroup p H) (b : R.negRoot ≤ H) : R.pos ⊓ H = ⊥ := by
  obtain ⟨v,n,f⟩ := R.fixed_vector p h
  have t := congrFun (f (lower 1) (b (R.Y_mem 1))) 1
  have u : v 0 = 0 := by
    simpa [lower,mulVec,dotProduct,Fin.sum_univ_two] using t
  have r : v 1 ≠ 0 := by
    intro e
    exact n (funext (Fin.forall_fin_two.mpr ⟨u,e⟩))
  apply eq_bot_iff.mpr
  rintro x ⟨⟨a,rfl⟩,hx⟩
  have k := congrFun (f (upper a) hx) 0
  have l : a = 0 := by simpa [upper,mulVec,dotProduct,Fin.sum_univ_two,u,r] using k
  simp [l]

end Axis

end QIso.Supplement.Hexagon
