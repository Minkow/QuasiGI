import Supplement.RankOne.Diagonal
import Supplement.RankOne.Recover
import Supplement.PolarPair.Central

/-!
# Both parameter directions from one translation

The scalar on the complementary line is determined by the
determinant. A nonfixed cube on the first line makes the action
on translations nonfixed as well.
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

variable {g h : V ≃ₗ[K] V} {c : K}

theorem independent (n : a ≠ 0) (m : O.s.σ (a^3) ≠ a^3)
    (t : 1 = a*(O.s.σ a)⁻¹*c) : O.s.σ (O.s.σ a * c) ≠ O.s.σ a * c := by
  have k := (map_ne_zero O.s.σ).mpr n
  have b : c = O.s.σ a / a := by
    field_simp at t ⊢
    exact t.symm
  intro e
  apply m
  rw [map_pow]
  rw [b,map_mul,map_div₀,O.s.invol] at e
  field_simp at e
  linear_combination -e

theorem along (l : Weights P g a) (j : g ∈ H) (h : g w = c • w)
    (b : HasSlide H O P.u w) :
    HasSlide H O P.u ((O.s.σ a * c) • w) := by
  obtain ⟨f,m,d,t⟩ := b.conj j (Recognition.inside O l.mem)
  rw [l.left,h] at t
  rw [mul_smul]
  exact ⟨_,m,_,t.scale⟩

variable (C : Chart O 1)
local notation "P₀" => planePair C 0
local notation "L" => E C 0
local notation "R" => F C 0
theorem central (p : 0 < finrank K C.W) (f : finrank K C.W ≤ 2) (b : Anisotropic C)
    (l : ∀ v, tail C v ∈ growth H (singE C 0)) (t : K) (m : PolarPair.Admits O t) :
    HasLong H O L t := by
  have u : ¬ FullDegree.Flat O := fun h => p.ne' (b.empty h)
  obtain ⟨a,r⟩ := FullDegree.coefficient m (Or.inl u)
  obtain ⟨y,z,d,_⟩ := paired_parameters C f p b
  obtain ⟨g,i,c,k⟩ := available (l y)
  obtain ⟨h,j,e,q⟩ := (l z).2 (a / O.B (tail C y) (tail C z))
  exact ⟨_,closed i j,FullDegree.scalar_formula (singE _ _) (E_tail _ _ _)
    (by rw [O.B.scale,E_tail,mul_zero]) k q (by rw [O.B.scale,div_mul_cancel₀ _ d]) r⟩

theorem full (p : 0 < finrank K C.W) (f : finrank K C.W ≤ 2) (b : Anisotropic C)
    (l : ∀ v, tail C v ∈ growth H (singE C 0)) : FullAt H O L := by
  refine ⟨nzE _ _,singE _ _,central C p f b l,perpendicular C 0 ?_ ?_ l⟩
  · intro j
    rw [Subsingleton.elim j 0]
    exact own _ _
  exact fun j h => (h (Subsingleton.elim 0 j)).elim

variable [Finite V] [Finite K]

theorem one_line (dim : finrank K V = 3) (b : Anisotropic C)
    (r : FixedPair.Enough O.s) (k : AllWeights P₀ H) {z : C.W} (n : z ≠ 0)
    (m : HasSlide H O L (tail C z)) : FullAt H O L := by
  have d : finrank K C.W = 1 := by have := C.rank; omega
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  have w : (K ∙ z) = ⊤ := Submodule.eq_top_of_finrank_eq ((finrank_span_singleton n).trans d.symm)
  let U := growth H (singE C 0)
  suffices h : tail C z ∈ U by
    apply full C (by omega) (by omega) b
    intro y
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp (show y ∈ K ∙ z by rw [w]; trivial)
    rw [map_smul]
    exact U.smul_mem c h
  refine ⟨E_tail C 0 z,fun c => ?_⟩
  have l := k.axes
  by_cases t : Twisted O.s
  swap
  · exact l.multiply (E_tail C 0 z) (F_tail C 0 z) m (by_contradiction fun j => t ⟨c,j⟩)
  obtain ⟨a,p⟩ := FixedPair.cube t r
  have e : O.s.σ a ≠ a := fun h => p (by rw [map_pow,h])
  obtain ⟨g,s⟩ := nonfixed C (by omega) b r e
  obtain ⟨v,u,h⟩ := third P₀ dim s.mem s.left s.right
  have i : tail C z ∈ (P₀).part.rest := by
    apply ((P₀).part.orth _).mpr
    intro y
    change O.B (y.1 • L + y.2 • R) _ = 0
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,E_tail,F_tail,mul_zero,zero_add,mul_zero]
  have j := along s (k _ _ s) (show g (tail C z) = v • tail C z from h ⟨_,i⟩) m
  obtain ⟨x,y,f,q,a'⟩ := decompose O.s.invol (independent s.nz p u) c
  have o := l.multiply (E_tail C 0 z) (F_tail C 0 z) m f
  have o' := l.multiply (by change O.B L _ = _; rw [O.B.scale,E_tail,mul_zero])
    (by change O.B R _ = _; rw [O.B.scale,F_tail,mul_zero]) j q
  rw [←a',add_smul,←smul_smul]
  exact o.add o' (singE C 0) (by simp only [planePair,O.B.scale,E_tail,mul_zero])
    (by simp only [planePair,O.B.scale,E_tail,mul_zero])

theorem combine [IsSimpleGroup T] (p : 0 < finrank K C.W) (b : Anisotropic C)
    (r : FixedPair.Enough O.s) (e : T ≃* Projectivization (fullGroup O))
    (z : C.W) (u : Recognition.Derived O)
    (a : ∀ H : Subgroup (V ≃ₗ[K] V), u.val ∈ H →
      Axes P₀ H ∧ (HasSlide H O L (tail C z) → FullAt H O L)) : Generated T 2 := by
  obtain ⟨g,d,x⟩ := exchange_point C p b r
  obtain ⟨h,j,t,s⟩ := SmallRank.slide (planePair C 0) (lt_trans (by decide) r)
    (E_tail C 0 z) (F_tail C 0 z)
  let y : Recognition.Derived O := ⟨h*g,mul_mem j x.1⟩
  apply generates (Or.inl (by have := C.rank; omega)) e [u,y]
  intro H _ l
  have w := a H (l _ List.mem_cons_self)
  have q : h*g ∈ H := l y (List.mem_cons_of_mem _ List.mem_cons_self)
  have i := x.recover r q s (E_tail C 0 z) (F_tail C 0 z) w.1
  exact ⟨_,w.2 i,_,q,x.moves s (E_tail C 0 z)⟩

theorem three [IsSimpleGroup T] (dim : finrank K V = 3) (r : FixedPair.Enough O.s)
    (e : T ≃* Projectivization (fullGroup O)) : Generated T 2 := by
  obtain ⟨n,B,f,b⟩ := maximal_chart O
  have k := B.rank
  have v : n = 1 := by omega
  subst n
  have p : 0 < finrank K B.W := by omega
  letI := finrank_pos_iff.mp p
  obtain ⟨z,m⟩ := exists_ne (0 : B.W)
  obtain ⟨u,a⟩ := single (planePair B 0) dim
  apply combine B p b r e z u
  intro H l
  exact ⟨(a H l).axes,one_line B dim b r (a H l) m⟩

end QIso.Supplement.RankOne
