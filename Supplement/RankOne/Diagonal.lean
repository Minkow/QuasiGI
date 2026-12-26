import Supplement.RankOne.Determinant
import Supplement.RankOne.Scales
import Supplement.FixedPair.Axis

/-!
# A cyclic two-line stabilizer in dimension three

Record the scalar on the first line as well as the transformation.
The second scalar is forced by the form, and an element fixing
both vectors has determinant one on the remaining line.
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

variable {g h : V ≃ₗ[K] V} {x y z : V} {b c : K} {k : Kˣ}

structure Weights (P : Pair O) (g : V ≃ₗ[K] V) (a : K) : Prop where
  mem : g ∈ Recognition.Derived O
  nz : a ≠ 0
  left : g P.u = a • P.u
  right : g P.v = (O.s.σ a)⁻¹ • P.v

theorem weights (m : g ∈ Recognition.Derived O) (u : g P.u = a • P.u)
    (v : g P.v = b • P.v) : Weights P g a := by
  have e := (Recognition.inside O m).1 P.v P.u
  rw [u,v,O.B.scale,O.B.scale_left,P.vu,mul_one,O.twist] at e
  have l := congrArg O.s.σ e
  rw [map_mul,O.s.invol,map_one] at l
  exact ⟨m,left_ne_zero_of_mul_eq_one e,u,by rw [v,inv_eq_of_mul_eq_one_right l]⟩

theorem Weights.prod (m : Weights P g a) (n : Weights P h b) :
    Weights P (g*h) (a*b) := by
  apply weights (mul_mem m.mem n.mem) _ (b := (O.s.σ b)⁻¹ * (O.s.σ a)⁻¹)
  · rw [LinearEquiv.mul_apply,n.right,map_smul,m.right,smul_smul]
  rw [LinearEquiv.mul_apply,n.left,map_smul,m.left,smul_smul,mul_comm]

theorem Weights.inv (m : Weights P g a) : Weights P g⁻¹ a⁻¹ := by
  apply weights (inv_mem m.mem) _ (b := O.s.σ a)
  · apply g.injective
    rw [←LinearEquiv.mul_apply,mul_inv_cancel,map_smul,m.right,
      smul_inv_smul₀ ((map_ne_zero _).mpr m.nz)]
    rfl
  apply g.injective
  rw [←LinearEquiv.mul_apply,mul_inv_cancel,map_smul,m.left,
    inv_smul_smul₀ m.nz]
  rfl

def torus (P : Pair O) : Subgroup (Kˣ × (V ≃ₗ[K] V)) where
  carrier := {x | Weights P x.2 (x.1 : K)}
  one_mem' := show Weights P 1 1 from ⟨one_mem _,one_ne_zero,by simp,by simp⟩
  mul_mem' {g h} i j := (show Weights P g.2 (g.1 : K) from i).prod j
  inv_mem' {g} i := by
    change Weights P g.2⁻¹ ((g.1⁻¹ : Kˣ) : K)
    rw [Units.val_inv_eq_inv_val]
    exact (show Weights P g.2 (g.1 : K) from i).inv

variable [Finite V] [Finite K]

omit [Finite K] in
theorem torus_injective (P : Pair O) (dim : finrank K V = 3) :
    Function.Injective ((MonoidHom.fst Kˣ (V ≃ₗ[K] V)).comp (torus P).subtype) := by
  let f := (MonoidHom.fst Kˣ (V ≃ₗ[K] V)).comp (torus P).subtype
  apply (MonoidHom.ker_eq_bot_iff f).mp
  apply bot_unique
  rintro ⟨⟨t,g⟩,u⟩ m
  have b : t = 1 := MonoidHom.mem_ker.mp m
  subst t
  change Weights P g 1 at u
  have e := line P dim (g := g) ⟨⟨u.mem,by rw [u.left,one_smul]⟩,
    ⟨u.mem,by change g P.v = P.v; rw [u.right,map_one,inv_one,one_smul]⟩⟩
  subst g
  exact Subgroup.mem_bot.mpr rfl

theorem cyclic (P : Pair O) (dim : finrank K V = 3) : IsCyclic (torus P) :=
  isCyclic_of_injective _ (torus_injective P dim)

def AllWeights (P : Pair O) (H : Subgroup (V ≃ₗ[K] V)) :=
  ∀ (g : V ≃ₗ[K] V) (a : K), Weights P g a → g ∈ H

theorem single (P : Pair O) (dim : finrank K V = 3) :
    ∃ t : Recognition.Derived O, ∀ H : Subgroup (V ≃ₗ[K] V), t.val ∈ H → AllWeights P H := by
  letI := Implementer.finiteLinear K V
  letI := cyclic P dim
  obtain ⟨a,n⟩ := IsCyclic.exists_monoid_generator (α := torus P)
  have m : Weights P a.val.2 (a.val.1 : K) := a.property
  refine ⟨⟨_,m.mem⟩,fun H j g k v => ?_⟩
  let x : torus P := ⟨(Units.mk0 k v.nz,g),v⟩
  obtain ⟨l,r⟩ := (Submonoid.mem_powers_iff _ _).mp (n x)
  let π := (MonoidHom.snd Kˣ (V ≃ₗ[K] V)).comp (torus P).subtype
  have h : a.val.2 ^ l = g := by
    change (π a)^l = π x
    rw [←map_pow,r]
  exact h ▸ H.pow_mem j l

omit [Finite K] [Finite V] in
theorem AllWeights.axes (m : AllWeights P H) : Axes P H := by
  intro t e
  apply m _ _ (weights (LowPolar.derived P t e) (LowPolar.first _ _) (LowPolar.second _ _))

omit [Finite K] [Finite V] in
theorem compare (m : Flips P g b) (n : Flips P h c) (l : b = a*c) :
    Weights P (h⁻¹*g) a := by
  obtain ⟨r,_,p,x,_,q⟩ := m
  obtain ⟨s,_,v,y,j,k⟩ := n
  apply weights (mul_mem (inv_mem s) r) _ (b := x/y)
  · apply h.injective
    rw [←LinearEquiv.mul_apply,mul_inv_cancel_left,q,map_smul,k,smul_smul,div_mul_cancel₀ _ j]
  apply h.injective
  rw [←LinearEquiv.mul_apply,mul_inv_cancel_left,p,map_smul,v,smul_smul,l]

variable (C : Chart O 1)
local notation "P₀" => planePair C 0
local notation "L" => E C 0
local notation "R" => F C 0

theorem nonfixed (p : 0 < finrank K C.W) (b : Anisotropic C) (r : ParametersAt O)
    (t : O.s.σ a ≠ a) : ∃ g, Weights P₀ g a := by
  obtain ⟨z,h⟩ := exchange_family C p b r
  obtain ⟨d,n,m⟩ := direction P₀ (Or.inl ⟨a,t⟩)
  obtain ⟨x,y,k,j,q⟩ := prescribe_ratio t n m z
  obtain ⟨f,u⟩ := h x k
  obtain ⟨g,v⟩ := h y j
  exact ⟨_,compare u v q⟩

end QIso.Supplement.RankOne
