import Supplement.RankOne.Span
import Supplement.PolarPair.Central

/-!
# Four generators with a nonempty anisotropic complement

Use the fixed diagonal, two translations at the positive point
and one at the opposite point. The last translation moves the
positive point to a nonorthogonal point. The commutator formula
gives the whole center before we divide by it.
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

variable (C : Chart O 1)
local notation "P₀" => planePair C 0
local notation "L" => E C 0
local notation "R" => F C 0

theorem central (p : 0 < finrank K C.W) (f : finrank K C.W ≤ 2) (b : Anisotropic C)
    (l : ∀ v, tail C v ∈ growth H (singE C 0)) (t : K) (m : PolarPair.Admits O t) :
    HasLong H O L t := by
  have u : ¬ FullDegree.Flat O := fun h => p.ne' (b.empty h)
  obtain ⟨a,r⟩ := FullDegree.coefficient m u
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

theorem away (p : 0 < finrank K C.W) (b : Anisotropic C)
    (large : 4 < Nat.card K) : ∃ g : Recognition.Derived O, O.B L (g.val L) ≠ 0 := by
  letI := finrank_pos_iff.mp p
  obtain ⟨c,n⟩ := exists_ne (0 : C.W)
  obtain ⟨g,m,t,r⟩ := SmallRank.slide (reverse P₀) (fixed_room O large) (F_tail C 0 c)
    (show O.B ((-O.s.η) • L) (tail C c) = 0 by rw [O.B.scale_left,E_tail,mul_zero])
  have u : Slide O R (tail C c) t g := r
  have d := tail_coefficient b n (singE C 0) (by rw [FE,if_pos rfl]; exact one_ne_zero)
    (E_tail C 0 c) u m
  refine ⟨⟨_,m⟩,?_⟩
  change O.B L (g L) ≠ 0
  rw [u,Recognition.step,FE,if_pos rfl,one_smul,O.B.flip_zero (E_tail C 0 c),mul_zero,zero_smul,
    add_zero,O.B.add,O.B.add,EE,E_tail,zero_add,zero_add,O.B.scale,EF,if_pos rfl,mul_one]
  exact mul_ne_zero d (neg_ne_zero.mpr (eta_ne O))

theorem generators [IsSimpleGroup T]
    (p : 0 < finrank K C.W) (f : finrank K C.W ≤ 2) (b : Anisotropic C)
    (tight : Twisted O.s → finrank K C.W = 1) (large : 4 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) : Generated T 4 := by
  obtain ⟨t,a⟩ := axes P₀
  obtain ⟨u,v,l⟩ := fills C f tight
  obtain ⟨g,mg,c,q⟩ := SmallRank.slide P₀ (fixed_room O large) (E_tail C 0 u) (F_tail C 0 u)
  obtain ⟨h,mh,d,r⟩ := SmallRank.slide P₀ (fixed_room O large) (E_tail C 0 v) (F_tail C 0 v)
  obtain ⟨w,s⟩ := away C p b large
  apply generates (Or.inl (by have := C.rank; omega)) e [t,⟨g,mg⟩,⟨h,mh⟩,w]
  intro H _ m
  have z := l H (a H (m _ List.mem_cons_self))
    ⟨g,m ⟨g,mg⟩ (by simp),c,q⟩ ⟨h,m ⟨h,mh⟩ (by simp),d,r⟩
  exact ⟨_,full C p f b z,_,m w (by simp),s⟩

end QIso.Supplement.RankOne
