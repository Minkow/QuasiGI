import Supplement.Pivot.Difference
import Supplement.Pivot.Multiples
import Supplement.FixedPair.Conclusion
import Supplement.FixedPair.Commuting

/-!
# Two generators from a single full pivot

The first generator supplies a linear action and all the long
roots at the pivot. The second generator moves the pivot. It is
enough to recover the perpendicular translation parameters.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Pivot
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y w u v' : V} {t d c : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

def Centered (H : Subgroup (V ≃ₗ[K] V)) (O : Model K V) (x : V) : Prop :=
  ∀ c, PolarPair.Admits O c → HasLong H O x c

def Packed (O : Model K V) (x : V) (h : V ≃ₗ[K] V) : Prop :=
  ∃ b ∈ Recognition.Derived O, ∀ H : Subgroup (V ≃ₗ[K] V), b ∈ H →
    h ∈ H ∧ Centered H O x

theorem empty (z : FixedPair.NoLong O) (m : h ∈ Recognition.Derived O) (x : V) :
    Packed O x h := by
  refine ⟨_,m,fun H b => ⟨b,fun t u => ?_⟩⟩
  rw [z t u]
  exact ⟨1,H.one_mem,zero_long _ _⟩

theorem pack [Fintype K] [Finite V] (hi : PolarRange O)
    (s : Singular O x) (m : h ∈ Recognition.Derived O) (k : h x = x)
    (u : h^(Fintype.card K ^ 2) = h) (a : PolarPair.Admits O d)
    (b : ∀ t, PolarPair.Admits O t → ∃ n : ℕ, (n : K)*d = t) :
    Packed O x h := by
  obtain ⟨g,l,v⟩ := Simplicity.long hi s a
  have p := v.slide.power s (O.B.zero_right _)
  have c := v.slide.commutes (inside O m) k (map_zero _)
  refine ⟨g*h,(Recognition.Derived O).mul_mem l m,fun H r => ?_⟩
  have y := H.pow_mem r (Fintype.card K ^ 2)
  rw [c.symm.mul_pow,p,u,one_mul] at y
  refine ⟨y,fun t a => ?_⟩
  obtain ⟨n,rfl⟩ := b t a
  exact long_sum s ⟨_,(H.mul_mem_cancel_right y).mp r,v⟩ n

theorem pair [Finite V] [Finite K] {T : Type v} [Group T] [IsSimpleGroup T]
    (hi : PolarRange O) (s : Singular O x) (p : O.B x w = 0)
    (b : Packed O x h) (m : j ∈ Recognition.Derived O) (n : O.B x (j x) ≠ 0)
    (e : T ≃* Projectivization (fullGroup O))
    (get : ∀ (H : Subgroup (V ≃ₗ[K] V)), H ≤ fullGroup O → h ∈ H → Centered H O x →
      ∀ (g : V ≃ₗ[K] V) (t : K), g ∈ fullGroup O → Slide O x w t g → g*j ∈ H →
        ∀ y, O.B x y = 0 → y ∈ growth H s) :
    ∃ a b : T, Subgroup.closure {a,b} = ⊤ := by
  obtain ⟨a,l,y⟩ := b
  obtain ⟨g,k,t,u⟩ := residual_slide hi s p
  have z := u.fixes s.1 (O.B.flip_zero p)
  have v : O.B x ((g*j) x) ≠ 0 := by
    have q := (inside O k).1 x (j x)
    rw [z] at q
    rwa [LinearEquiv.mul_apply,q]
  have r : x ≠ 0 := fun e => n (by rw [e,O.B.zero_left])
  apply FixedPair.pair_of_two
  apply SmallRank.generates (Or.inl (by have := hi.dim; omega)) e
    [⟨a,l⟩,⟨g*j,(Recognition.Derived O).mul_mem k m⟩]
  intro H i c
  obtain ⟨d,w'⟩ := y H (c _ List.mem_cons_self)
  have f := c _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨x,⟨r,s,w',get H (i.trans (inside O)) d w' _ _ (inside O k) u f⟩,_,f,v⟩

end QIso.Supplement.Pivot
