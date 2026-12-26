import Supplement.SmallRank.Difference
import Supplement.Recognition.Opposite

/-!
# The three eigenvalues on two lines and their complement

Preserving the two lines of a hyperbolic pair leaves a scalar
on the perpendicular line. In the derived subgroup the product of
the three scalars is one. The assertion is made before passage to the central quotient.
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

def point (P : Pair O) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | g ∈ Recognition.Derived O ∧ g P.u = P.u}
  one_mem' := ⟨(Recognition.Derived O).one_mem,rfl⟩
  mul_mem' {g h} r s := ⟨(Recognition.Derived O).mul_mem r.1 s.1,by
    rw [LinearEquiv.mul_apply,s.2,r.2]⟩
  inv_mem' {g} r := ⟨(Recognition.Derived O).inv_mem r.1,g.symm_apply_eq.mpr r.2.symm⟩

def both (P : Pair O) : Subgroup (V ≃ₗ[K] V) :=
  point P ⊓ point (reverse P)

variable (P : Pair O) {g : V ≃ₗ[K] V}

variable {b c : K}

theorem residual (m : g ∈ Recognition.Derived O) (p : g P.u = b • P.u)
    (q : g P.v = c • P.v) (w : P.part.rest) : g w.val ∈ P.part.rest := by
  apply (P.part.orth _).mpr
  intro y
  have t (x : V) (a : K) (n : x ≠ 0) (e : g x = a • x) (h : O.B x w.val = 0) :
      O.B x (g w.val) = 0 := by
    have k := ((Recognition.inside O m).1 x w.val).trans h
    have v : a ≠ 0 := by
      rintro rfl
      exact (g.map_ne_zero_iff.mpr n) (e.trans (zero_smul _ _))
    rw [e,O.B.scale_left] at k
    exact (mul_eq_zero.mp k).resolve_left ((map_ne_zero _).mpr v)
  have u := t _ _ (pair_nz P).1 p (by
    have z := (P.part.orth _).mp w.property (1,0)
    change O.B ((1 : K) • P.u + (0 : K) • P.v) w = 0 at z
    rwa [one_smul,zero_smul,add_zero] at z)
  have v := t _ _ (pair_nz P).2 q (by
    have z := (P.part.orth _).mp w.property (0,1)
    change O.B ((0 : K) • P.u + (1 : K) • P.v) w = 0 at z
    rwa [one_smul,zero_smul,zero_add] at z)
  change O.B (y.1 • P.u + y.2 • P.v) _ = 0
  rw [O.B.add_left,O.B.scale_left,O.B.scale_left,u,v,mul_zero,mul_zero,zero_add]

variable [Finite V]

theorem scalar (m : ∀ w : P.part.rest, g w.val ∈ P.part.rest) (r : finrank K P.part.rest = 1) :
    ∃ a : K, ∀ w : P.part.rest, g w.val = a • w.val := by
  letI : FiniteDimensional K P.part.rest := Module.Finite.of_finite
  haveI := finrank_pos_iff.mp (show 0 < finrank K P.part.rest by omega)
  obtain ⟨x,n⟩ := exists_ne (0 : P.part.rest)
  have t : (K ∙ x) = ⊤ := Submodule.eq_top_of_finrank_eq ((finrank_span_singleton n).trans r.symm)
  let y : P.part.rest := ⟨g x.val,m x⟩
  obtain ⟨a,b⟩ := mem_span_singleton.mp (show y ∈ (K ∙ x) by rw [t]; trivial)
  have v : g x.val = a • x.val := congrArg Subtype.val b.symm
  refine ⟨a,fun z => ?_⟩
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp (show z ∈ (K ∙ x) by rw [t]; trivial)
  rw [Submodule.coe_smul_of_tower,map_smul,v,smul_comm]

omit [Finite V] in
theorem det_one (m : g ∈ Recognition.Derived O) : LinearMap.det g.toLinearMap = 1 := by
  have k : Recognition.Derived O ≤ LinearEquiv.det.ker := by
    apply commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  rw [←LinearEquiv.coe_det,MonoidHom.mem_ker.mp (k m),Units.val_one]

theorem third (h : finrank K V = 3) (m : g ∈ Recognition.Derived O) (p : g P.u = b • P.u)
    (q : g P.v = c • P.v) : ∃ a : K, 1 = b*c*a ∧ ∀ w : P.part.rest, g w.val = a • w.val := by
  letI : FiniteDimensional K P.part.rest := Module.Finite.of_finite
  have r : finrank K P.part.rest = 1 := by have := P.rank; omega
  obtain ⟨a,k⟩ := scalar P (residual P m p q) r
  refine ⟨a,?_,k⟩
  let f := ((b • (LinearMap.id (R := K) (M := K))).prodMap
    (c • (LinearMap.id (R := K) (M := K)))).prodMap
    (a • (LinearMap.id (R := K) (M := P.part.rest)))
  have z : (P.part.split : _ →ₗ[K] V) ∘ₗ f ∘ₗ P.part.split.symm.toLinearMap = g.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨w,v⟩,rfl⟩ := P.part.split.surjective x
    change P.part.split (f (P.part.split.symm _)) = g (P.part.split (w,v))
    rw [P.part.split.symm_apply_apply]
    change P.part.split ((b*w.1,c*w.2),a • v) = _
    rw [P.part.apply,P.part.apply,map_add,k]
    change (b*w.1) • P.u + (c*w.2) • P.v + _ = g (w.1 • P.u + w.2 • P.v) + _
    rw [map_add,map_smul,map_smul,p,q,smul_smul,smul_smul,mul_comm b,mul_comm c]
    rfl
  have j := LinearMap.det_conj f P.part.split
  rw [z,det_one m] at j
  simpa only [f,LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_id,finrank_self,
    r,pow_one,mul_one] using j

theorem line (h : finrank K V = 3) (m : g ∈ both P) : g = 1 := by
  have u : g P.u = (1 : K) • P.u := by rw [one_smul]; exact m.1.2
  have v : g P.v = (1 : K) • P.v := by rw [one_smul]; exact m.2.2
  obtain ⟨a,t,k⟩ := third P h m.1.1 u v
  rw [one_mul,one_mul] at t
  apply LinearEquiv.ext
  intro w
  obtain ⟨⟨x,z⟩,rfl⟩ := P.part.split.surjective w
  change g (P.part.split (x,z)) = P.part.split (x,z)
  rw [P.part.apply,map_add,k,←t,one_smul]
  change g (x.1 • P.u + x.2 • P.v) + _ = x.1 • P.u + x.2 • P.v + _
  rw [map_add,map_smul,map_smul,u,v,one_smul,one_smul]

end QIso.Supplement.RankOne
