import Supplement.AffinePolar.Frame

/-!
# Recovering the scalars from singular directions

An additive endomorphism preserving each singular line and its
perpendicular hyperplane is scalar. One nonzero vector off a
hyperbolic pair suffices, even if its complement is anisotropic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AffinePolar
open Module Submodule Recognition Isometry
open Polar hiding step
universe v u
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {O : Model K V} {D : Model K W} {x y z : V} {a b c : K}

structure Fixed (O : Model K V) (f : V →+ V) : Prop where
  dir : ∀ x, Singular O x → ∃ c : K, f x = c • x
  perp : ∀ x, Singular O x → ∀ v, O.B x v = 0 → O.B x (f v) = 0

variable {f : V →+ V}

theorem Fixed.along (h : Fixed O f) (s : Singular O x) (t : Singular O y)
    (p : O.B y x ≠ 0) (u : O.B x z = 0) (v : O.B y z = 0) (e : f y = a • y) :
    f z = a • z := by
  let b := (O.B y x)⁻¹
  have k : O.B y (b • x) = 1 := by rw [O.B.scale,inv_mul_cancel₀ p]
  let P : Pair O := ⟨b • x,y,(s.scale b).1,t.1,k,(s.scale b).2,t.2⟩
  have m : O.B P.u z = 0 := by
    change O.B (b • x) z = 0
    rw [O.B.scale_left,u,mul_zero]
  obtain ⟨c,l⟩ := chart_exists P (O.B.flip_zero m) (O.B.flip_zero v)
  obtain ⟨d,j⟩ := h.dir _ l
  have i : Singular O (c • P.u) := (s.scale _).scale _
  obtain ⟨r,w⟩ := h.dir _ i
  change f (z+(y+c • P.u)) = d • (z+(y+c • P.u)) at j
  rw [map_add,map_add,w,e,smul_add,smul_add] at j
  have n : O.B P.u y ≠ 0 := fun p => one_ne_zero (k.symm.trans (O.B.flip_zero p))
  have x0 := P.uu
  have m' := h.perp _ (show Singular O P.u from s.scale _) _ m
  have ad : a = d := by
    have q := congrArg (fun r => O.B P.u r) j
    simp only [O.B.add,O.B.scale,m,m',x0,mul_zero,add_zero,zero_add] at q
    exact mul_right_cancel₀ n q
  subst d
  have rc : r*c = a*c := by
    have q := congrArg (fun r => O.B y r) j
    have j' := h.perp _ t _ v
    have b : O.B y P.u = 1 := k
    simp only [O.B.add,O.B.scale,v,j',t.1,b,mul_zero,mul_one,zero_add] at q
    exact q
  rw [smul_smul r c,smul_smul a c,rc] at j
  exact add_right_cancel j

theorem Fixed.line (h : Fixed O f) (s : Singular O x) (t : Singular O y)
    (p : O.B y x ≠ 0) (u : O.B x z = 0) (v : O.B y z = 0) (n : z ≠ 0) (e : f z = a • z)
    (c : K) : f (c • y) = a • (c • y) := by
  by_cases k : c = 0
  · rw [k,zero_smul,map_zero,smul_zero]
  obtain ⟨r,m⟩ := h.dir _ (t.scale c)
  have l := h.along s (t.scale c) (by rw [O.B.scale_left]; exact mul_ne_zero ((map_ne_zero _).mpr k) p) u (by rw [O.B.scale_left,v,mul_zero]) m
  rw [smul_left_injective K n (l.symm.trans e)] at m
  exact m

theorem Fixed.scalar [Finite V] [Finite K] (h : Fixed O f) (d : 3 ≤ finrank K V) :
    ∃ a : K, ∀ x, f x = a • x := by
  obtain ⟨P⟩ := PolarIndex.pair O d
  have s : Singular O P.u := ⟨P.uu,P.qu⟩
  have t : Singular O P.v := ⟨P.vv,P.qv⟩
  have n : O.B P.v P.u ≠ 0 := P.vu.trans_ne one_ne_zero
  obtain ⟨a,m⟩ := h.dir _ t
  have p (z : P.part.rest) : f z.val = a • z.val :=
    h.along s t n (FullDegree.left P z) (FullDegree.right P z) m
  letI : FiniteDimensional K P.part.rest := Module.Finite.of_finite
  letI : Nontrivial P.part.rest := finrank_pos_iff.mp (show 0 < finrank K P.part.rest by rw [P.rank] at d; omega)
  obtain ⟨w,b⟩ := exists_ne (0 : P.part.rest)
  have l : w.val ≠ 0 := fun t => b (Subtype.ext t)
  have i := h.line s t n (FullDegree.left P w) (FullDegree.right P w) l (p w)
  have j := h.line t s (fun a => n (O.B.flip_zero a))
    (FullDegree.right P w) (FullDegree.left P w) l (p w)
  refine ⟨a,fun v => ?_⟩
  obtain ⟨x,rfl⟩ := P.part.split.surjective v
  rw [P.part.apply]
  change f (x.1.1 • P.u + x.1.2 • P.v + x.2.val) = a • (x.1.1 • P.u + x.1.2 • P.v + x.2.val)
  rw [map_add,map_add,j,i,p,smul_add,smul_add]

end QIso.Supplement.AffinePolar
