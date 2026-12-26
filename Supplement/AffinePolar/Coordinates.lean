import Supplement.AffinePolar.Intercept

/-!
# Extending the calibrated map to the whole space

On the first endpoint the extension uses the multiplier. The
second endpoint stays normalized. The two chart formulas cover
all singular points, including the point at infinity.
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

variable {e : PolarPoint O ≃ PolarPoint D} {P : Pair O} {Q : Pair D}
  {v z : P.part.rest} {w t : Q.part.rest}

variable {A : P.part.rest ≃+ Q.part.rest} {τ : K ≃+* K}

variable (l : Calibrated e P Q A τ c)

include l in
theorem Calibrated.extend :
    ∃ C : Coordinates K V K W, C.field = τ ∧ ∀ a b : K, ∀ z : P.part.rest,
      C.e (P.part.split ((a,b),z)) = Q.part.split ((c * τ a,τ b),A z) := by
  let T : K ≃ₗ[K] K := LinearEquiv.smulOfUnit (Units.mk0 c l.nz)
  let U := τ.toAddEquiv.trans T.toAddEquiv
  let M := (U.prodCongr τ.toAddEquiv).prodCongr A
  let F := P.part.split.symm.toAddEquiv.trans (M.trans Q.part.split.toAddEquiv)
  have b (a b : K) (z : P.part.rest) :
      F (P.part.split ((a,b),z)) = Q.part.split ((c * τ a,τ b),A z) := by
    change Q.part.split (M (P.part.split.symm (P.part.split _))) = _
    rw [P.part.split.symm_apply_apply]
    rfl
  refine ⟨⟨τ,F,?_⟩,rfl,b⟩
  intro d x
  obtain ⟨⟨⟨u,v⟩,z⟩,rfl⟩ := P.part.split.surjective x
  rw [←map_smul P.part.split,b u v z,←map_smul Q.part.split]
  change F (P.part.split ((d*u,d*v),d • z)) =
    Q.part.split ((τ d * (c * τ u),τ d * τ v),τ d • A z)
  rw [b,map_mul,map_mul,l.scale,mul_left_comm c]

theorem split_edge (P : Pair O) (v : P.part.rest) (a : K) :
    P.part.split ((a,0),v) = edge P v a := by
  rw [P.part.apply]
  change a • P.u + (0:K) • P.v + v.val = _
  rw [zero_smul,add_zero,edge,add_comm]

theorem split_chart (P : Pair O) (v : P.part.rest) (a : K) :
    P.part.split ((a,1),v) = chart P v.val a := by
  rw [P.part.apply]
  change a • P.u + (1:K) • P.v + v.val = _
  rw [one_smul,chart]
  abel

include l in
theorem Calibrated.coordinates [Finite K] [Finite V] [Finite W] :
    ∃ C : Coordinates K V K W, ∀ x, x ≠ 0 → Singular O x → Link e x (C.e x) := by
  obtain ⟨C,h,b⟩ := l.extend
  have u (z : P.part.rest) (a : K) :
      C.e (chart P z.val a) = chart Q (A z).val (c * τ a) := by
    rw [←split_chart,b,map_one,split_chart]
  have j (z : P.part.rest) (a : K) :
      C.e (edge P z a) = edge Q (A z) (c * τ a) := by
    rw [←split_edge,b,map_zero,split_edge]
  refine ⟨C,fun x n s => ?_⟩
  by_cases k : O.B x P.u = 0
  · have d := O.B.flip_zero k
    have p : Singular P.residual (P.project x) :=
      ⟨(P.restrict_form _ _ d d).trans s.1,(P.restrict_q _ d).trans s.2⟩
    have r := boundary P d
    have a := l.at_edge (a := O.B P.v x) p (r.trans_ne n)
    rw [←j,r] at a
    exact a
  let t := O.B.σ.symm (O.B x P.u)⁻¹
  have m : t ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero k)
  have a : O.B (t • x) P.u = 1 := by
    rw [O.B.scale_left,show O.B.σ t = _ from O.B.σ.apply_symm_apply _,inv_mul_cancel₀ k]
  obtain ⟨z,i,r⟩ := normalized P a
  have q := l.open_chart (a := i) (z := z) (r.symm ▸ s.scale t)
  rw [←u,r,C.scale] at q
  have t := (q.left (inv_ne_zero m)).right (inv_ne_zero ((map_ne_zero C.field).mpr m))
  rwa [inv_smul_smul₀ m,inv_smul_smul₀ ((map_ne_zero C.field).mpr m)] at t

theorem coordinates [Finite K] [Finite V] [Finite W] (h : Based e P Q)
    (d : 5 ≤ finrank K V) (r : 5 ≤ finrank K W) (a : Translates e P) :
    ∃ C : Coordinates K V K W, ∀ x, x ≠ 0 → Singular O x → Link e x (C.e x) := by
  rw [P.rank] at d
  rw [Q.rank] at r
  have i : 3 ≤ finrank K P.part.rest := by omega
  have j : 3 ≤ finrank K Q.part.rest := by omega
  obtain ⟨F,g⟩ := h.additive a i j
  have b := rays h j g
  obtain ⟨σ,t⟩ := b.field i
  obtain ⟨c,n,v⟩ := b.multiplier i t
  exact (show Calibrated e P Q F σ c from ⟨h,g,i,j,t,n,v⟩).coordinates

theorem matched [Finite K] [Finite V] [Finite W] {G : Type u} [Group G]
    {C : Cover (Recognition.Derived O) G} {E : Cover (Recognition.Derived D) G}
    (lo : 5 ≤ finrank K V) (hi : 5 ≤ finrank K W)
    (m : Matches (polarAction C) (polarAction E) e) (t : Collineation e) :
    ∃ A : Coordinates K V K W, ∀ x, x ≠ 0 → Singular O x → Link e x (A.e x) := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  obtain ⟨Q,h⟩ := choose_base t P
  exact coordinates h lo hi (translates lo P m)

end QIso.Supplement.AffinePolar
