import Supplement.RankOne.Coordinates
import Supplement.SmallRank.Ready
import Supplement.PolarPair.Span
import Supplement.LinearPair.Quotients

/-!
# The split plane is covered by the fixed-field special linear group

A nontrivial involution need not be identified with Frobenius.
The upper shears give all central parameters. A lower shear
moves the singular pivot to a nonorthogonal vector.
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

variable [Finite V] [Finite K] [IsSimpleGroup T]

omit [Finite K] in
theorem linear_cover {F : Type v} [Field F] [Finite F]
    (r : SmallRank.Room O) (e : T ≃* Projectivization (fullGroup O))
    (f : _root_.Matrix.SpecialLinearGroup (Fin 2) F →* (V ≃ₗ[K] V))
    (h : ∀ A, f A ∈ Recognition.Derived O) (a : Ready f.range O) : SLImage T := by
  let D := Recognition.Derived O
  let π := e.symm.toMonoidHom.comp (QuotientGroup.mk' (center D))
  let j := π.comp (f.codRestrict D h)
  refine ⟨F,inferInstance,inferInstance,2,j,MonoidHom.range_eq_top.mp ?_⟩
  apply SmallRank.cover r e
  let H := (j.range.comap π).map D.subtype
  have l : f.range ≤ H := by
    rintro _ ⟨g,rfl⟩
    exact ⟨⟨_,h g⟩,show π ⟨_,h g⟩ ∈ j.range from ⟨g,rfl⟩,rfl⟩
  obtain ⟨x,v,g,m,p⟩ := a
  refine ⟨x,⟨v.nz,v.sing,?_,?_⟩,g,l m,p⟩
  · intro t k
    obtain ⟨u,b,c⟩ := v.long t k
    exact ⟨u,l b,c⟩
  intro w k
  refine ⟨k,fun t => ?_⟩
  obtain ⟨u,b,c⟩ := (v.all w k).2 t
  exact ⟨u,l b,c⟩

omit [Finite V] [Finite K] in
theorem lower_coeff (m : PolarPair.Admits O d) :
    PolarPair.Admits O (d * -O.s.η)⁻¹ := by
  rw [mul_neg,←m.equation,inv_neg]
  refine ⟨?_,fun k => by rw [m.marked k,map_zero,inv_zero,neg_zero]⟩
  rw [map_neg,map_inv₀,O.s.invol,m.equation,mul_inv_rev,neg_mul,neg_inj,
    mul_comm _ d⁻¹,mul_assoc,inv_mul_cancel₀ (eta_ne O),mul_one]

open _root_.Matrix (SpecialLinearGroup)
variable (b : V ≃ₗ[K] (Fin 2 → K))
local notation "R" => Ground O.s
local notation "φ" => Subfield.subtype (Ground O.s)

theorem inside_plane (r : FixedPair.Enough O.s)
    (h : ∀ x, b x = coords P d x) (n : d ≠ 0) (m : PolarPair.Admits O d)
    (A : SpecialLinearGroup (Fin 2) R) :
    transport φ b A ∈ Recognition.Derived O := by
  have e : (Recognition.Derived O).comap (transport φ b) = ⊤ := by
    apply BlockTest.generated
    intro i j k a
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (long_at P r (times m a.property)).mem (transport_upper φ b h a)
    exact (long_at (reverse P) r (times (lower_coeff m) a.property)).mem (transport_lower φ b h n a)
  exact (show A ∈ (Recognition.Derived O).comap (transport φ b) by rw [e]; trivial)

theorem plane (dim : finrank K V = 2) (s : SplitCase O) (r : FixedPair.Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) : SLImage T := by
  obtain ⟨C⟩ := full_chart s 1 (by omega)
  let P := planePair C 0
  obtain ⟨d,n,m⟩ := direction P s
  let b := LinearEquiv.ofBijective (coords P d) (bijective dim P n)
  have h : ∀ x, b x = coords P d x := fun _ => rfl
  let f := transport φ b
  apply linear_cover (Or.inr ⟨d,n,m⟩) e f (inside_plane b r h n m)
  have v : FullAt f.range O (E C 0) := by
    refine ⟨nzE _ _,singE _ _,?_,?_⟩
    · intro t k
      let a : R := ⟨t/d,ratio m k⟩
      have z := transport_upper φ b h a
      rw [show φ a = t/d from rfl,mul_div_cancel₀ _ n] at z
      exact ⟨_,⟨_,rfl⟩,z⟩
    apply perpendicular C
    · intro j
      rw [Subsingleton.elim j 0]
      exact own _ _
    · exact fun j e => (e (Subsingleton.elim 0 j)).elim
    intro u
    haveI : Subsingleton C.W := finrank_zero_iff.mp
      (show finrank K C.W = 0 by have := C.rank; omega)
    rw [Subsingleton.elim u 0,map_zero]
    exact Submodule.zero_mem _
  let A := BlockTest.move R (by decide : (1 : Fin 2) ≠ 0) 1
  have u : Long O P.v ((d * -O.s.η)⁻¹*φ 1) (f A) := transport_lower φ b h n 1
  refine ⟨_,v,f A,⟨A,rfl⟩,?_⟩
  change O.B P.u (f A P.u) ≠ 0
  rw [u,P.vu,map_one,mul_one,mul_one,O.B.add,P.uu,zero_add,O.B.scale,P.uv]
  have y := neg_ne_zero.mpr (eta_ne O)
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero n y)) y

end QIso.Supplement.RankOne
