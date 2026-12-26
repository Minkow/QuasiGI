import Supplement.RankOne.Stabilizers

/-!
# A trivial two-vector stabilizer in dimension three

Fixing a hyperbolic pair leaves a scalar on the perpendicular line.
In the derived subgroup the determinant forces this scalar to be
one. The assertion is made before passage to the central quotient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.RankOne
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]
open LowPolar SmallRank Recognition Trim Hyperbolic
variable {H : Subgroup (V ≃ₗ[K] V)} {P : Pair O}
  {w : V} {a d : K}

variable (P : Pair O) {g : V ≃ₗ[K] V}

theorem fixes_put (m : g ∈ both P) (w : K × K) : g (P.part.put w) = P.part.put w := by
  change g (w.1 • P.u + w.2 • P.v) = _
  rw [map_add,map_smul,map_smul,m.1.2,show g P.v = P.v from m.2.2]
  rfl

theorem residual (m : g ∈ both P) (w : P.part.rest) : g w.val ∈ P.part.rest := by
  apply (P.part.orth _).mpr
  intro y
  have l := (Recognition.inside O m.1.1).1 (P.part.put y) w.val
  rw [fixes_put P m] at l
  exact l.trans ((P.part.orth _).mp w.property y)

variable [Finite V]

theorem scalar (m : g ∈ both P) (r : finrank K P.part.rest = 1) :
    ∃ a : K, ∀ w : P.part.rest, g w.val = a • w.val := by
  letI : FiniteDimensional K P.part.rest := Module.Finite.of_finite
  haveI := finrank_pos_iff.mp (show 0 < finrank K P.part.rest by omega)
  obtain ⟨x,n⟩ := exists_ne (0 : P.part.rest)
  have t : (K ∙ x) = ⊤ := Submodule.eq_top_of_finrank_eq ((finrank_span_singleton n).trans r.symm)
  let y : P.part.rest := ⟨g x.val,residual P m x⟩
  obtain ⟨a,b⟩ := mem_span_singleton.mp (show y ∈ (K ∙ x) by rw [t]; trivial)
  have v : g x.val = a • x.val := congrArg Subtype.val b.symm
  refine ⟨a,fun z => ?_⟩
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp (show z ∈ (K ∙ x) by rw [t]; trivial)
  rw [Submodule.coe_smul_of_tower,map_smul,v,smul_comm]

omit [Finite V] in
theorem det_one (m : g ∈ both P) : LinearMap.det g.toLinearMap = 1 := by
  have k : Recognition.Derived O ≤ LinearEquiv.det.ker := by
    apply commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  rw [←LinearEquiv.coe_det,MonoidHom.mem_ker.mp (k m.1.1),Units.val_one]

theorem line (h : finrank K V = 3) (m : g ∈ both P) : g = 1 := by
  letI : FiniteDimensional K P.part.rest := Module.Finite.of_finite
  have r : finrank K P.part.rest = 1 := by have := P.rank; omega
  obtain ⟨a,k⟩ := scalar P m r
  let f := (LinearMap.id (R := K) (M := K × K)).prodMap
    (a • (LinearMap.id (R := K) (M := P.part.rest)))
  have b : (P.part.split : _ →ₗ[K] V) ∘ₗ f ∘ₗ P.part.split.symm.toLinearMap = g.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨w,v⟩,rfl⟩ := P.part.split.surjective x
    change P.part.split (f (P.part.split.symm _)) = g (P.part.split (w,v))
    rw [P.part.split.symm_apply_apply]
    change P.part.split (w,a • v) = _
    rw [P.part.apply,P.part.apply,map_add,fixes_put P m,k]
    rfl
  have j := LinearMap.det_conj f P.part.split
  rw [b,det_one P m] at j
  unfold f at j
  rw [LinearMap.det_prodMap,LinearMap.det_id,LinearMap.det_smul,LinearMap.det_id,
    r,pow_one,mul_one,one_mul] at j
  apply LinearEquiv.ext
  intro v
  obtain ⟨⟨x,z⟩,rfl⟩ := P.part.split.surjective v
  change g (P.part.split (x,z)) = P.part.split (x,z)
  rw [P.part.apply,map_add,fixes_put P m,k,←j,one_smul]

theorem small_plane (h : finrank K V = 3) : Nat.card (both P) = 1 := by
  haveI : Subsingleton (both P) := ⟨fun a b => Subtype.ext
    ((line P h a.property).trans (line P h b.property).symm)⟩
  exact Nat.card_unique

end QIso.Supplement.RankOne
