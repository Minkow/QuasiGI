import Supplement.TableWeight.InnerImage
import Supplement.JointWeight.Bounds
import Supplement.Threshold.Central
import Supplement.Normalizer.LargeSection
import Quasigroup.PrimeBridgePull

/-!
# The nonabelian cost of a primitive group with a large section

Conjugate the quasisimple subgroup R and pass to its central
quotient T. The three parts cost at most 2, 3 and 1 times
the logarithm of the permutation degree. The third estimate
uses only the nonabelian composition weight of Out(T).
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Diagonal Primitive Factors Overlap Subgroup Moving Equiv
universe u
variable {G P : Type u} [Group G] [Group P]

def quotientAction (G : Type u) [Group G] :
    MulAut G →* MulAut (G ⧸ center G) where
  toFun x := QIso.Supplement.centralQuotient x
  map_one' := by
    apply MulEquiv.ext
    intro t
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ t
    rfl
  map_mul' x y := by
    apply MulEquiv.ext
    intro t
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ t
    rfl

variable (R : Subgroup P) [R.Normal]

def onSimple : P →* MulAut (R ⧸ center R) :=
  (quotientAction R).comp MulAut.conjNormal

theorem contains_inner : ContainsInner (onSimple R).range := by
  intro a
  obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective (center R) a
  refine ⟨r.val,?_⟩
  apply MulEquiv.ext
  intro t
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center R) t
  rfl

theorem quotient_kernel (q : Quasi R) : (onSimple R).ker ≤ centralizer (R : Set P) := by
  intro g hg
  have h : quotientAction R (MulAut.conjNormal g) = quotientAction R 1 :=
    (MonoidHom.mem_ker.mp hg).trans (map_one (quotientAction R)).symm
  have c : (MulAut.conjNormal g : MulAut R) = 1 := Threshold.faithful q h
  refine mem_centralizer_iff.mpr fun x hx => ?_
  have e : g*x*g⁻¹ = x := congrArg Subtype.val (DFunLike.congr_fun c (⟨x,hx⟩ : R))
  exact (mul_inv_eq_iff_eq_mul.mp e).symm

/-- With the full outer order bound, the same argument also
prices the index. This stronger input is not needed for the
composition weights. -/
theorem index_cube [Finite P] (q : Quasi R) {X : Type u} [Finite X]
    (out : JointWeight.OuterOrder.{u}) (ρ : P →* Perm X) (inj : Function.Injective ρ)
    (c : Nat.card (centralizer (R : Set P)) ≤ Nat.card X ^ 2) :
    R.index ≤ Nat.card X ^ 3 := by
  letI := q.simple
  let T := ↥R ⧸ center R
  have na : Nonabelian T := PrimeBridge.nonabelian q
  have d := central_degree (ρ.comp R.subtype) (inj.comp R.subtype_injective) na
  have o := (out T na).trans d
  have inner : Nat.card (inners T) ≤ Nat.card R :=
    (Nat.card_le_card_of_surjective _
      (MulAut.conj : T →* MulAut T).rangeRestrict_surjective).trans
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (center R)))
  have order : Nat.card (MulAut T) ≤ Nat.card X * Nat.card R := by
    rw [←(inners T).index_mul_card,index_eq_card]
    exact Nat.mul_le_mul o inner
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := R))
  rw [index_mul_card]
  exact (Threshold.ambient R q).trans ((Nat.mul_le_mul order c).trans_eq (by ring))

theorem large_section_cost [Finite P] {X : Type u} [Finite X] [Nonempty X]
    (out : JointWeight.OuterMass.{u}) (ρ : P →* Perm X) (inj : Function.Injective ρ)
    (large : LargeSection P (Nat.card X)) :
    weight.total P ≤ 6 * lg (Nat.card X) := by
  obtain ⟨U,normal,q,c⟩ := large
  letI := q.simple
  let T := ↥U ⧸ center U
  have na : Nonabelian T := PrimeBridge.nonabelian q
  have d := central_degree (ρ.comp U.subtype) (inj.comp U.subtype_injective) na
  have lo : lg (leastIndex T) ≤ lg (Nat.card X) := monotone (leastIndex_pos _) d
  have kernel : weight.total (onSimple U).ker ≤ 2 * lg (Nat.card X) := by
    have b := mass_bits.trans (monotone Nat.card_pos
      ((card_le_of_le (quotient_kernel U q)).trans c))
    rw [lg_pow] at b
    simpa using b
  obtain ⟨A,e⟩ := inner_image weight na _ (contains_inner U)
  have a : weight.total A ≤ lg (leastIndex T) :=
    compare_mass.2.1.trans ((xi_subgroup A).trans (out T na))
  rw [weight.image (onSimple U),e,simple na]
  have v : value T ≤ 3 * lg (leastIndex T) := min_le_right _ _
  linarith

end QIso.Supplement.TableWeight
