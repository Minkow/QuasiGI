import Supplement.Inner.Permute
import Supplement.ComponentDimension

/-!
# Counting the conjugations realized on a lifted section

Separate cosets of the centralizer by recording the destination and
one algebra element per component. This works both for a simple section
and for a product of permuted simple factors.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Socle Diagonal Index Clifford
universe v
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} {A : Frame P K} {f : P →* F} {S : Subgroup F}
namespace Projection

variable (B : Projection A f) [Finite K] [Finite V] [Nontrivial V] [Finite F]
  (irr : (motion P.subtype ⊤).Irreducible) (prim : (motion P.subtype ⊤).Primitive)
  (a : Atom S) (na : Nonabelian S) (sub : S.comap f ≤ A.H)
include B irr prim a na sub

theorem action_bound {Y : Subgroup P} (le : Y ≤ A.H) :
    Nat.card Y ≤ Nat.card K ^ (6 * A.width (S.comap f)) * Nat.card (cut Y (S.comap f)) ∧
    (¬IsSimpleGroup S →
      Nat.card Y ≤ Nat.card K ^ (24 * finrank K V) * Nat.card (cut Y (S.comap f))) := by
  obtain ⟨b⟩ := Component.nonempty a
  choose c sep using fun i : Component S => B.piece_labels irr prim a na sub le i b
  let code (x : Y) (i : Component S) := c i x
  have k (x y : Y) (e : code x = code y) : y.val⁻¹ * x.val ∈ cut Y (S.comap f) := by
    refine ⟨Y.mul_mem (Y.inv_mem y.property) x.property,mem_centralizer_iff.mpr ?_⟩
    let d (g : Y) := (MulAut.conj g.val).toMonoidHom
    have all : S.comap f ≤ (d x).eqLocus (d y) :=
      generate a B.onto b _ (fun i t ht => sep i x y (congrFun e i) t ht)
    intro t ht
    have u : x.val*t*x.val⁻¹ = y.val*t*y.val⁻¹ := all ht
    calc
      _ = y.val⁻¹*(y.val*t*y.val⁻¹)*x.val := by group
      _ = _ := by rw [←u]; group
  have count := Index.label_count _ Y.subtype Y.subtype_injective code k
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fin] at count
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have h := B.total_product irr prim a na sub b
  have lo := B.piece_two sub b
  have one : 1 ≤ Nat.card (Component S) := @Nat.card_pos _ ⟨b⟩ _
  exact ⟨count.trans (Nat.mul_le_mul_right _ (many_small hq le_rfl lo one h)),fun ns =>
    count.trans (Nat.mul_le_mul_right _
      (many_large hq le_rfl lo (Component.multiple a ns) (h.trans (A.width_le _))))⟩

end Projection
end QIso.Supplement.Matrix.Frame
