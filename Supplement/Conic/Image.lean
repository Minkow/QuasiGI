import Supplement.Conic.Action

/-!
# All translations at one endpoint

The off-axis parameters run through the entire perpendicular
summand. The opposite elementary group moves the chosen endpoint,
so the image contains the root groups at every singular line.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Conic
open Module Submodule Subgroup Polar Isometry PolarPair
open Recognition SmallRank Hyperbolic
open _root_.Matrix (SpecialLinearGroup)
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O}
  {F : Type v} [Field F] [Algebra K F]

namespace Data
variable (D : Data P F)

variable [Finite V]

include D in
theorem no_long (a : K) (r : PolarPair.Admits O a) : a = 0 := by
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  have t : Singular O P.v := ⟨P.vv,P.qv⟩
  obtain ⟨g,m,l⟩ := r.realize s
  have h : g P.v = P.v := by
    apply D.unique s (t.image m) t (by rw [D.uv]; exact one_ne_zero)
    rw [l,add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (mem_span_singleton_self _)
  rw [l,D.uv,mul_one,add_eq_left] at h
  exact (smul_eq_zero.mp h).resolve_right (pair_nz P).1

omit [Finite V] in
theorem fill {H : Subgroup (V ≃ₗ[K] V)} (s : Singular O P.u)
    (u : ∀ x, HasSlide H O P.u (D.off x)) (w : V) (p : O.B P.u w = 0) :
    w ∈ growth H s := by
  have m : w - O.B P.v w • P.u ∈ P.part.rest := by
    apply (P.part.orth _).mpr
    intro y
    change O.B (y.1 • P.u + y.2 • P.v) _ = 0
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,O.B.sub_right,O.B.sub_right,
      O.B.scale,O.B.scale,p,P.uu,P.vu,mul_zero,mul_one,sub_self,sub_self,
      mul_zero,mul_zero,zero_add]
  obtain ⟨x,k⟩ := D.i.surjective ⟨_,m⟩
  have j : D.off x = w - O.B P.v w • P.u := congrArg Subtype.val k
  have r : D.off x ∈ growth H s := ⟨D.first x,fun a => by rw [←map_smul]; exact u _⟩
  rw [j] at r
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (own H s))).mp r

local notation "S" => SpecialLinearGroup (Fin 2) F
local notation "G" => V ≃ₗ[K] V

theorem all {H : Subgroup (V ≃ₗ[K] V)} (k : H ≤ fullGroup O)
    (u : ∀ t, HasSlide H O P.u (D.off t)) (l : ∀ t, HasSlide H O P.v (D.down t)) :
    ∃ f : S →* G, f.range ≤ H ∧ Ready f.range O := by
  have r : D.lifts H = ⊤ := by
    apply BlockTest.generated
    intro i j v a
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨g,m,_,b⟩ := u a
      exact ⟨g,m,D.acts_upper (k m) a b⟩
    obtain ⟨g,m,_,b⟩ := l a
    exact ⟨g,m,D.acts_lower (k m) a b⟩
  obtain ⟨f,n,z⟩ := D.represent r
  have j : f.range ≤ H := by rintro _ ⟨a,rfl⟩; exact n _
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  have a : FullAt f.range O P.u := by
    refine ⟨(pair_nz P).1,s,?_,D.fill s ?_⟩
    · intro t h
      rw [D.no_long t h]
      exact ⟨1,f.range.one_mem,zero_long _ _⟩
    intro t
    obtain ⟨g,m,c,b⟩ := u t
    exact ⟨g,⟨_,D.equal (z _) (D.acts_upper (k m) t b)⟩,c,b⟩
  obtain ⟨g,m,c,b⟩ := l 1
  refine ⟨f,j,P.u,a,g,⟨_,D.equal (z _) (D.acts_lower (k m) 1 b)⟩,?_⟩
  have t := congrArg (O.B P.u) (D.lower (k m) 1 b 1 0)
  rw [D.left,one_mul,zero_add,map_one,vec,D.origin,map_one,mul_one,map_zero,mul_zero,map_zero,
    zero_smul,add_zero,add_zero,map_smul,O.B.scale] at t
  intro y
  rw [y,mul_zero] at t
  exact zero_ne_one t

end Data
end QIso.Supplement.Conic
